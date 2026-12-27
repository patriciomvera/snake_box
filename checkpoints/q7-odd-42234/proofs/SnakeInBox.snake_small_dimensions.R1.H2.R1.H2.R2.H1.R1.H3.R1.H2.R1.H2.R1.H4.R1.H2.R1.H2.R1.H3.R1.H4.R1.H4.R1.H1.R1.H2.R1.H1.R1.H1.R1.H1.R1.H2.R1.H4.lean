import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523735103) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 10201653272) (lf 12148121765) (lf 12148121765)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 100065759117336) (lf 15906250925) (lf 15906250925)) (lf 12101532530700077023240) (lf 1013431976714764448)) (node (node (lf 87421443301523) (lf 3211601) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796951) (lf 116561655005256) (lf 31339772796951) (lf 31339772796951)) (lf 13893198023) (lf 1908967)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 123709622509781) (lf 16040943823))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 14630838362) (lf 15503646887) (lf 15503646887)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 12886376500) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 59930162520133)) (node (node (lf 31337759301653) (lf 3391835) (lf 31337759301653) (lf 31337759301653)) (node (lf 855785096552431766) (lf 136353669906516) (lf 855785096552431766) (lf 855785096552431766)) (lf 15101206733) (lf 61030211084363)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 136904298930377) (lf 16040927409))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 15637880997) (lf 10201735192) (lf 15637880997) (lf 15637880997)) (lf 8412670172896167501956) (lf 123710025162911)) (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 7969714099905612644488) (lf 3506533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 138553095848026) (lf 16711622839) (lf 16711622839)) (lf 46734814781461) (lf 59930565189677)) (node (node (lf 123705863954585) (lf 12214255621) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 12765570287955625001034) (lf 8121032761))) (node (node (node (lf 1417361) (lf 3178773) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 6510338129)) (node (node (lf 117110136348821) (lf 3424579) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (lf 15906480325) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115755) (lf 139653412798566) (lf 34638576115755) (lf 34638576115755)) (lf 990910679573102740) (lf 16980484269)) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 106115691389105) (lf 68725718605853) (lf 1925339)))) (node (node (node (node (lf 548899) (lf 17114718431) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 12214919222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 1433759) (lf 3424547) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (lf 16040714439) (lf 16712016101)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 123709622509769) (lf 16040911023))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 15301927012) (lf 127005875364007) (lf 127005875364007)) (lf 117111478853827) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3309875) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 13134568226422340206660)) (node (node (lf 10330428900450345598996) (lf 3195229) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 6107603027) (lf 59930564976683)) (node (node (lf 10671579287) (lf 57349) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 9150593986187843240088) (lf 15638077617))) (node (node (node (lf 13490135177) (lf 3195149) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 12215001142) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 126456051843126) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 57731273252903)) (node (node (lf 7969822190145161560200) (lf 3424615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 128657893703776) (lf 12416622745) (lf 12416622745)) (lf 1531270608053633044) (lf 68726792429613)) (node (node (lf 123708011454621) (lf 1572869) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 12765570287405265141786) (lf 16712007864))) (node (node (node (lf 1679493) (lf 3211543) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 15302008932) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 7822230220957885309060) (lf 3342663) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363446580124630417428) (lf 139650460008506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (node (lf 11584834534455804051498) (lf 138555109113976) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 106115557171361) (lf 68725718556749) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1572999) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 111063963566275) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 125354526933016) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 7181492323)) (node (node (lf 118209782145171) (lf 3539285) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437233557518980268054) (lf 138551887888456) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 12396644407632502292496) (lf 16712016101)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 119311441666201) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 11208532105) (lf 15704580202) (lf 11208532105) (lf 11208532105)) (lf 117111747322053) (lf 105784551419033653416149022)) (node (node (lf 82814444134824463330082835) (lf 3473717) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460911) (lf 128654940913716) (lf 12953460911) (lf 12953460911)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (lf 5839151171) (lf 13355938164705535279146)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 1794139) (lf 130857723101360))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 1573009) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (node (lf 92484965266054652776169490) (lf 139650191573046) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 100344827939109294114947140) (lf 13208364209916567371814)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 126459138850916) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237781) (lf 15906726117)) (node (node (lf 2617548835) (lf 14227767301) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 53332555817045) (lf 136904768684216))) (node (node (node (lf 918828892453732484) (lf 3408153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 15704662122) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 123710025179297)) (node (node (lf 30238650343447) (lf 3490121) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 14631305306) (lf 103916265447573) (lf 103916265447573)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 69826438324303)) (node (node (lf 10773132750418740527108) (lf 16912449541) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 869299194305118384) (lf 105181121531399715324264476) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 8389599329) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 14228185172) (lf 12282290339) (lf 12282290339)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 7896026202252887867526) (lf 3473751) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (lf 14027448521) (lf 1908937)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 123709622493337) (lf 16040960233))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 16912539772) (lf 12416508041) (lf 12416508041)) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 84672462880915) (lf 3408183) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450157) (lf 102266795671606) (lf 1450157) (lf 1450157)) (lf 1053955576194228418) (lf 129757943210180)) (node (node (lf 119309428007063) (lf 3375461) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526455) (lf 125358956118106) (lf 12953526455) (lf 12953526455)) (lf 102157552558725185994768402) (lf 1071986469458493610)) (node (node (lf 10625756950164884652048) (lf 10200743941) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11732696719070832476190) (lf 52232909905995) (lf 811059))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 117110136283283) (lf 3309887) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 117660227125306) (lf 31339638579221) (lf 31339638579221)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (lf 990910679573102740) (lf 16980484325)) (node (node (lf 3422871587) (lf 14630469637) (lf 3422871587) (lf 3422871587)) (lf 9371806279240076607646) (lf 51133398294605) (lf 2072763))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023300) (lf 123709890896033)) (node (node (lf 47832447049751) (lf 3293515) (lf 47832447049751) (lf 47832447049751)) (node (lf 101167217803412) (lf 15705047146) (lf 101167217803412) (lf 101167217803412)) (lf 14027448523) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 122060287959190) (lf 13503584176538449985582)) (node (node (lf 15369281699) (lf 139271) (lf 15369281699) (lf 15369281699)) (lf 869298094524989600) (lf 123709890977949) (lf 139104127525053))))) (node (node (node (node (node (lf 286725) (lf 8523604031) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 12080021511) (lf 15369347237) (lf 15369347237)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 1302663) (lf 3178785) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077006856) (lf 1013431976714698912)) (node (node (lf 100615582834835) (lf 3342673) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638441930775) (lf 117661166649416) (lf 34638441930775) (lf 34638441930775)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 119311441764553) (lf 16040943791))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 15033171975) (lf 100617059360931) (lf 100617059360931)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (lf 58829174317131) (lf 59930162520101)) (node (node (lf 31338296188951) (lf 3440987) (lf 31338296188951) (lf 31338296188951)) (node (lf 104465886920854) (lf 138552693194836) (lf 104465886920854) (lf 104465886920854)) (lf 15101206729) (lf 61030211084331)) (node (node (lf 10805829783) (lf 3178881) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697948) (lf 123709622395033) (lf 16040730801))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 12080021521) (lf 12416589961) (lf 12416589961)) (lf 1630279) (lf 140202833862863)) (node (node (lf 29139004497941) (lf 3178809) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 3539301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526453) (lf 139652607492186) (lf 12953526453) (lf 12953526453)) (lf 51132995510293) (lf 68726792478797)) (node (node (lf 123708011454623) (lf 12214902838) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 12765570287955625000986) (lf 206716307046456))) (node (node (node (lf 1679505) (lf 3195157) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 6510321745)) (node (node (lf 6641530511650192507012) (lf 3457347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 128655343566906) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576115739) (lf 136355146301546) (lf 34638576115739) (lf 34638576115739)) (lf 1761367) (lf 139104127590605)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 106115691389089) (lf 53332555767885) (lf 1925307)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 118209782161559) (lf 3424597) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (lf 16040845519) (lf 15638241481)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 136904298930391) (lf 17114718415))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907571876035) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 123157382692916) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 13134568226422340206628)) (node (node (lf 10330428896601853558792) (lf 3277149) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 125358687682646) (lf 66524279136281) (lf 66524279136281)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 12819095707) (lf 1105925) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 9150562459341049888920) (lf 130857723298000))) (node (node (node (lf 7379382255801213173892) (lf 3244301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 12482723857) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 128655075131446) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 56631493189671)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (lf 12544200348022960848916) (lf 13429720636300764741676)) (node (node (lf 123708011454617) (lf 1572997) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 14967087323) (lf 16711876792))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 1237015) (lf 3375433) (lf 1237015) (lf 1237015)) (node (lf 11363464594523139899412) (lf 13423345736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 1908841)) (node (node (lf 6241361947) (lf 3391859) (lf 6241361947) (lf 6241361947)) (node (lf 11584834534455804051482) (lf 139654620758136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1540282755446358038) (lf 69826438324327)) (node (node (lf 29140078338083) (lf 15704563818) (lf 29140078338083) (lf 29140078338083)) (lf 106115557105825) (lf 68725718556701) (lf 8389501021)))) (node (node (node (node (lf 1204359) (lf 8523849849) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 13422362631) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 126454038577176) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 118209782210711) (lf 3359063) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835849238) (lf 139651399532616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 114912858317001) (lf 15638241481)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 136903762043033) (lf 140203773452495))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 16643981319) (lf 15637733541) (lf 15637733541)) (lf 125907840344261) (lf 105785658228184424664121374)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 136351522422836) (lf 1450159) (lf 1450159)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 3408225) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (lf 5839151123) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 52233044189211) (lf 130857454665904))) (node (node (node (lf 237573) (lf 3162383) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 117108257235091) (lf 3195197) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 12886425658) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 108202919607636519910162470)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 128658162139236) (lf 16711622809) (lf 16711622809)) (lf 119311307415701) (lf 16980484331)) (node (node (lf 2885984291) (lf 14228168788) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 53332555817037) (lf 2089213))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 16643981329) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 123710025113761)) (node (node (lf 47830836387863) (lf 3162443) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 15033958496) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 66527500738633)) (node (node (lf 6241361941) (lf 3539315) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 122610110881991) (lf 69826438324271)) (node (node (lf 10773348923200854310916) (lf 16912523388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 869299194305118368) (lf 123709890978005) (lf 16980484317)))) (node (node (node (node (lf 1597587) (lf 211114689232992) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 14362001415) (lf 15503515811) (lf 15503515811)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 1319057) (lf 3260711) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 106993846205060452603936802)) (node (node (lf 7896026205551489900678) (lf 3490135) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104465954168998) (lf 125358553464916) (lf 104465954168998) (lf 104465954168998)) (lf 15101206735) (lf 16712016073)) (node (node (lf 4228112407) (lf 3408255) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 136903762026697) (lf 16040960209))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 15637880999) (lf 17046683655) (lf 15637880999) (lf 15637880999)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 12886392886) (lf 12953460909) (lf 12953460909)) (lf 1053962173398221003) (lf 129757943210148)) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 126458467762266) (lf 106115288719513) (lf 106115288719513)) (lf 1744981) (lf 1941613)) (node (node (lf 106113677910173) (lf 10201636888) (lf 106113677910173) (lf 106113677910173)) (lf 11732696719070564040734) (lf 52232909905947) (lf 679987))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834789) (lf 119859250413626) (lf 33538661834789) (lf 33538661834789)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064487979) (lf 128658296356966) (lf 33539064487979) (lf 33539064487979)) (lf 120960776315028) (lf 15906676941)) (node (node (lf 3422904355) (lf 14630821978) (lf 3422904355) (lf 3422904355)) (lf 106115691421881) (lf 68725718605909) (lf 2089195))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 12101424440460528091144) (lf 123709622460577)) (node (node (lf 84022336846697872777953286) (lf 3342667) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241058964) (lf 16644571256) (lf 103366241058964) (lf 103366241058964)) (lf 14027448519) (lf 15638257893)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 118761685827734) (lf 13503584176538181550126)) (node (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 121510733455565) (lf 139104060407996))))) (node (node (node (node (node (lf 548869) (lf 69826438225983) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 12080701492) (lf 15369412773) (lf 15369412773)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 12886147096) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 1013431976446263456)) (node (node (lf 118207768879251) (lf 3342675) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 119860189937736) (lf 31339772698647) (lf 31339772698647)) (lf 16040714443) (lf 16712016103)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 11658900734477227884572) (lf 136903762043093) (lf 17114718439))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 57731139018789)) (node (node (lf 31337759301641) (lf 3490139) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 59930565173323)) (node (node (lf 12819112095) (lf 3211649) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401632412) (lf 136904298930329) (lf 15906709713))) (node (node (node (lf 9739988966106397196292) (lf 3326217) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 12080783412) (lf 828759099600830600) (lf 828759099600830600)) (lf 43435608825923) (lf 140202833862815)) (node (node (lf 46731190542357) (lf 3211577) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 123157516910646) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 57731273482311)) (node (node (lf 7969822186296669536392) (lf 3359079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 125359358771296) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456545771588) (lf 68726792478765)) (node (node (lf 106113677893785) (lf 12482723845) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 12765570287955624935450) (lf 136904835801273))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 6510223393)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 127558852591782)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 138554169589866) (lf 34638576050203) (lf 34638576050203)) (lf 52232641470487) (lf 139104127590573)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 106115691323553) (lf 68725987057749) (lf 1794235)))) (node (node (node (node (lf 1204357) (lf 17114587327) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (lf 128107668906183) (lf 6778806339)) (node (node (lf 100615985488019) (lf 3473749) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8781650092566125297862) (lf 1908965)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 123709622509721) (lf 17114718383))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 11879637157) (lf 15436144742) (lf 11879637157) (lf 11879637157)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 5570224147) (lf 3391797) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 13134550210374361710628)) (node (node (lf 10330428900450345598984) (lf 3342685) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (lf 5704933395) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 1089543) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 9150593986187843141784) (lf 130857723297968))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 1044936280432230536) (lf 12483436602) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 83418980732527781374738436) (lf 3473723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 136351656640566) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 61029808136231)) (node (node (lf 32437539397651) (lf 3506535) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526425) (lf 138553498501216) (lf 12953526425) (lf 12953526425)) (lf 1531274456545656852) (lf 13429788191944845393964)) (node (node (lf 7084274890716363292816) (lf 13422362629) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117023) (lf 999920078253801626) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 123710025212065)) (node (node (lf 30238247673875) (lf 3408201) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608667668) (lf 14228652116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 66527500755045)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455803985946) (lf 139654889193596) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540278906820018198) (lf 61030076833871)) (node (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 106115288670369) (lf 105180088500219139439820828) (lf 8389500989)))) (node (node (node (node (lf 1335431) (lf 8523849825) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 13422878792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 128653061865496) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 6715326495144419672198) (lf 3408215) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 117661971955796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123709085573325) (lf 16712016073)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 139101174472885) (lf 123709622493385) (lf 140203773452463))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 16644104312) (lf 12416589991) (lf 12416589991)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 138550545711156) (lf 12953460911) (lf 12953460911)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 139652339056726) (lf 101717107974297) (lf 101717107974297)) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 51133398278219) (lf 129757943038128))) (node (node (node (lf 368645) (lf 3211535) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 9371954918371161194654)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286643) (lf 109963645616186) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9150449853405433594008) (lf 136354743648356) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510330671253) (lf 15906726093)) (node (node (lf 6644080675) (lf 14362001413) (lf 6644080675) (lf 6644080675)) (lf 7084410014100092207262) (lf 68725987057755) (lf 2072811))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 57729259986953) (lf 123709890961617)) (node (node (lf 47832447000599) (lf 3195211) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366442524836) (lf 15302393956) (lf 103366442524836) (lf 103366442524836)) (lf 7449731143) (lf 15638257893)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 122609976533143) (lf 69826438291535)) (node (node (lf 11611185315) (lf 17046683653) (lf 11611185315) (lf 11611185315)) (lf 869299194305052832) (lf 123709890977997) (lf 16980484285)))) (node (node (node (node (lf 1597603) (lf 211114555015264) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 14362402902) (lf 12282355879) (lf 12282355879)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 7896026205551422750854) (lf 3539287) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465954168982) (lf 126458065109076) (lf 104465954168982) (lf 104465954168982)) (lf 123709085556937) (lf 1925227)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 119311307448473) (lf 16040960177))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 15637733513) (lf 17046757502) (lf 15637733513) (lf 15637733513)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 29138736029715) (lf 3473719) (lf 29138736029715) (lf 29138736029715)) (node (lf 1581233) (lf 109963377180726) (lf 1581233) (lf 1581233)) (lf 1053962173263995074) (lf 127558718357668)) (node (node (lf 119307817394325) (lf 3424613) (lf 119307817394325) (lf 119307817394325)) (node (lf 136902151184567) (lf 128657491050586) (lf 136902151184567) (lf 136902151184567)) (lf 51132995625029) (lf 68726792478821)) (node (node (lf 123705863954589) (lf 12080021509) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 52232909840411) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 14362484822) (lf 102816082665643) (lf 102816082665643)) (lf 118211393167559) (lf 1843297)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064487963) (lf 136354877866086) (lf 33539064487963) (lf 33539064487963)) (lf 118761551593620) (lf 15906676909)) (node (node (lf 6644129827) (lf 15033171973) (lf 6644129827) (lf 6644129827)) (lf 106115691421873) (lf 51133398294557) (lf 2089179))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 99135754491495030974873608) (lf 1013431976714764496)) (node (node (lf 84023517438318590189256710) (lf 3490125) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 16913006716) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 16712016103)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 999917878962077846) (lf 16040943847)) (node (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 139103053766869) (lf 2089087))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 1695879) (lf 3244321) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 1013430876934635680)) (node (node (lf 100615985504407) (lf 3375445) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (lf 14966972615) (lf 15638257865)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 119311441764505) (lf 16040911055))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 15301640199) (lf 127005875298467) (lf 127005875298467)) (lf 112713432342723) (lf 52232909938719)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 50033081278531) (lf 59930162274341)) (node (node (lf 10330320810210796666888) (lf 3539291) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 5839167571) (lf 59930565173291)) (node (node (lf 14966595743) (lf 3244417) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 136903761928345) (lf 15906513073))) (node (node (node (lf 9740205138888510980100) (lf 3178765) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230564) (lf 12214255633) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 61029942616103)) (node (node (lf 7969822190145161576584) (lf 3408231) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184565) (lf 126458870415456) (lf 136902151184565) (lf 136902151184565)) (lf 1531274456545771540) (lf 68726792429645)) (node (node (lf 123705863938201) (lf 12483338298) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 12765561280206010400794) (lf 16712007896))) (node (node (node (lf 1417349) (lf 3162391) (lf 1417349) (lf 1417349)) (node (lf 1053944578930204834) (lf 15301640209) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (node (lf 32439015923739) (lf 139653681234026) (lf 32439015923739) (lf 32439015923739)) (lf 1540282755446358086) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171377) (lf 53332555767837) (lf 1144052859522465978)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1572871) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 123155503644696) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3490133) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437260579666835947542) (lf 136352864600136) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712209) (lf 136904835899593)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 136903762043081) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 12416508069) (lf 15704342535) (lf 12416508069) (lf 12416508069)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 5570256915) (lf 3424565) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 126455917625396) (lf 11879702701) (lf 11879702701)) (lf 12175328513094859710530) (lf 13134568224772871192612)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1405189058262908952) (lf 128657222615126) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 6107619411) (lf 13355938164705535475754)) (node (node (lf 12819095703) (lf 1106053) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 9150593986187708924056) (lf 1071986469257216176))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 1044936280432214152) (lf 1572881) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 86321931657363) (lf 3506491) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840787) (lf 138550679928886) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 13208364209916567371846)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (lf 121510599237829) (lf 13429788191944442740780)) (node (node (lf 8264866511433774596240) (lf 13422862408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3375385) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 8486466157489704943750) (lf 123710025179345)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 14362869846) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 57731273498697)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 61030076833839)) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 7121298999747529801888) (lf 105181121531399715726917660) (lf 8389369917)))) (node (node (node (node (lf 1597575) (lf 8523817057) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 14227767303) (lf 11745419427) (lf 11745419427)) (lf 55530236715075) (lf 1826911)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 123709085573321) (lf 2040041)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 136904298930389) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 16912449543) (lf 15637815463) (lf 15637815463)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 139650057355316) (lf 12953460909) (lf 12953460909)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 3342691) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614297269) (lf 123159932829786) (lf 136901614297269) (lf 136901614297269)) (lf 6107586579) (lf 16040960235)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 51133398278171) (lf 811091))) (node (node (node (lf 630789) (lf 3244303) (lf 630789) (lf 630789)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 113812943986883) (lf 9371954918371161129118)) (node (node (lf 117108525670547) (lf 3277119) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 116560715481146) (lf 31339638579237) (lf 31339638579237)) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 15906726061)) (node (node (lf 2886000675) (lf 14362386518) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 53332555816989) (lf 2072795))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 57729259970569) (lf 123709890961569)) (node (node (lf 47832446984211) (lf 3244363) (lf 47832446984211) (lf 47832446984211)) (node (lf 103366442524820) (lf 15436611686) (lf 103366442524820) (lf 103366442524820)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 85837127663781805736280084) (lf 3375481) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504365) (lf 122060287959238) (lf 69826438291503)) (node (node (lf 12148056227) (lf 17046741118) (lf 12148056227) (lf 12148056227)) (lf 869299194036617376) (lf 139103322218715) (lf 16980353213)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 14630469639) (lf 15503581351) (lf 15503581351)) (lf 55530505183301) (lf 53332690034719)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 57731139264549)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 101167352037526) (lf 128657088397396) (lf 101167352037526) (lf 101167352037526)) (lf 14027432137) (lf 61030211084387)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 136903762026649) (lf 16040927441))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 10200743953) (lf 12416589989) (lf 12416589989)) (lf 8412670172895966150788) (lf 140202833862871)) (node (node (lf 46730922074131) (lf 3506487) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 129757741613220)) (node (node (lf 6789122479188201341064) (lf 3457381) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 136354072559706) (lf 12416639129) (lf 12416639129)) (lf 51132995624981) (lf 59930565189709)) (node (node (lf 106113677910169) (lf 12080685108) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 50033349713947) (lf 2039929))) (node (node (node (lf 1286289) (lf 3490067) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 14630469649) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 6510338141)) (node (node (lf 117110136316053) (lf 3359043) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 125356808634426) (lf 29140480991253) (lf 29140480991253)) (lf 14832738501) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064422427) (lf 138553901154406) (lf 33539064422427) (lf 33539064422427)) (lf 120960574849172) (lf 16980484301)) (node (node (lf 87650737709102135901454371) (lf 15033475168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421857) (lf 68725718605901) (lf 2089147))) (node (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 12101532526851584983048) (lf 8302034753247350751392)) (node (node (lf 84023517546408279781031942) (lf 3178833) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 17047224446) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 15638257865)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 122060220711062) (lf 17114718443)) (node (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 121510733455517) (lf 8523735135))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26f417488b31072243c63d89f5075e204c4e289f1071a31f615e83f498f71f744ec8bf313a2309463cc9dd1032313a63bc339063931c663889c898eb0af41f74c71875231c2639c7df138931c61a181b717ad31be4c6898a98db201c1af88aa8007000c6224c6b8b0a1f32634c5850f95319e1e4831c98cb088418f4bf3805200945f94c638c8215e2630c5850f8d317e37e87c698bb1bdc3e64c1d869e0b8e38b87c8800727540018123032e03ac00089a905c6270407f88671042220c60e4c598c2e15e2619c331063930962c0863f0af130760db8053136227240dc8339102e27d4600c3c917af0af41fb48b58c9615fa171c1b705c60afc16389bd138a27241a18387113520ee4e48343070e2f443768c2485c706dc18688b7107a22ac4bb82e3107627944e4821f004e009417489bd068621544fa881313e20e5444dc2bd07f121564d989ab10aa1934327808e90ab26cc4d5857f08d21b7404783cd102120ee3e186eb036e1bb437889e1139a272415e8c4713ba009c01282e9137a20641a18bd685c71f0c37582e3180120ae3b486e085c71f0c3758027004a1bb44f089c9057a2152001c0eb000603d44e0820b063e0ce44e44215907622d2001c197000600044d489d505c61bac61989c101fe21b4415889b042a314c60e89ec98670b8c4ea81230612316461989ec98b70d3c5f74c338dd630ca62cc6eb0416314c600c9e51392315c4f086f31801315e3758029004e009401186e50dc2110c23089cd057a1e1436589f5137a0ba4456883311da204c23d89f10a1e31563ac87b498a71bac0db86ed0de227844e689c9057a311c628c9dd102e20644fa8c4f8fa627c2626c39700e1311e4d989ab0042162429187b30d0a1a1c3da863d0c821d6c3ae808f00e20aac0c583f485c7082c091819701d6014c00089a905c6270407f8869104a21ec0aa830b137a0b0462389ed18972724624c7171831311e01380250f8625e44c688ad05d10c2e199831e85c7048c0cb80eb06120c2c1718c4593da1c5c6194c438a92310641c890e987f1ab461ec549187724fc4b3890c98730ba461bc90f186b24d44594c33939230c61a787c8985f26344844bd3974622c2452c58b0f8d0b8e08f82e290ab0ba44de86cb86860814123435f9332265a171c9c913aa082c0298027004a000417189c502aa21ec412885506be1b2c4f287c3114a25e44f08833115a0ba44de88c786860e1c44c435f841626c44d48bd30e0201ec10789e485c727244ea820b004e0094171835f0d9627943e1897712f220f441988c7115a0da41748375137a0d0c4528bd191322782452c6891849226610282f48d9700a40118bd1139a1f0c4bf883711de2fdc23f435f8052008c38089e50f8625fc41b88ef0e32273423f86cb184a1c344f042e39392275410580551362000c4d4828d06be0b8c4de8343114a01ec42a8857104a20a4450889904b6084c3488c2513c208143868c2d857a091a615cbcd12ed309601480270d5a30865da87c2914b2f9c4cb894513920b8c4de8343051a082c02a80531362000c0008bd3185630944108883037230844ec815710fe20ac452825b0d221db4367844309e615fc403864913e9308661089e90faa20644f84c2b9392082c4d989ab004227945e8804b17df0af41264bd397de2f4c4f24c29889a1b3a5e9c029004e1f0c4bc897f106620dc49d88ef17a6273438989e1184f1a243564c2580aa014c001800110f2227c0ab8c2104b52fbe5e88bee984723bc4b3897e98431db4348894512d21b3c221844d139a2fc45e189d0983f146c3414c1d9832272260dc9751131306619e87c8982f301c3e44c158e121f22609c83d118d30461608c0f804e00941744c0d867a1f2a605c46117e1302621a849e980f0d1c17489bc97c71bdc3e348f1907223c25e8c029004e00945e8846112f22fc441989d1121224ec2a487b70d5a2f8a602c4530ace13dc3674c03868e1f22600c9cd17f711843724bd197a22fea5ffc6910f792ff6297862308a6159a5fdc7c313d92fe61988bda97ef110c3724bf597a627325f9c5290a912fc62c1857a97df27345e98bed91de20dc5f5c97f0f852fa63ac87fa97cf20f45f2c9770f852f8e4f086f90dc92f863c287b297bf162431f868485c7009c01282e30f862f765d988ac97a700a40118bd297b70e541fc4bd9866e0c7a5ebc3f917ab0e544f84bd388fe13ac2414bd188c21c0c3724bcf85820dec1724bcd933225125e5c4210d592f2634486aa978f16943e54bc5872201c25e1c5290f792f0635e86bb09c21d740384bbf8d7a1aec2708438977314245dc4bbd8d161cf43964bbb933225425dcc2ab011d2ede3458734976b24ec5d9c98d12f12ec607c80f7174d2ebe54780c715552eb618686d1175722f45d4c96712952e9e106820f17032e040054ba588361aa25d1c837127d2e8607a830e973f10842a24b999732244a5cec833115a0b9a5cdc545173320f44834b8d801607bc5c64b97930e22125cac8551093017441288489727207c0054b9181922e3e0058b8d80ba207c4c288469717266445b4b898ec201c25c3c83d089e25143674b8588c215da5c1c421160d2e0603d8823130e21525bfc85500f52df641a898e96f725a44cc897696f3042c2bd4b7784421b925bac0df05f12dce10286bc96e32aec5b7c3291541) (q (ReplayFast.packedGroup 6 0x1bac42a89e510760ea45fac34317ad21563c288110796215437046c7984a274431f8029004a008c4bc897f106620dc48488ef19561b1a41dc1b7065620ec5fa87c30de22734629c52317bd2fd619589b1135225dc4bc897f107a20cc41b88b7121223bc18686c718a6083c2c48bf500f532be4388833121231ea624c66513da26f44e4832b13aa00940118c49025e06dc40989f1072a32b61a1889a989321c441989091026205c4f889dd072a32b44e88bf3189132b64d980210b02180c2ad87fb01c22e22655c5890a9a27342e7857f0d0632a6221850f08f5329e1c382f490770cac3dc82c71076271263ac34318e9312e2a68bf30bdd2176498883180f620c442e46c7984a1b1a603c37b06d5199633280f518962702333c52f0c32170a332c66713aa329c2c589dd0b0a27442c789cd139200a40128023195632a4332854d1212243c419883911da22cc24186eb0f92301c19e834713820afc4de4cab80520094011812f10e220cc484854d195317942e88c4913e1329e64989c8994b102c2364bd58eb601c20aac35f1271001661e8bca8007000c075800501ea27040aa8bd513d9309e0148027184d328e21a86b897ab27245ea8325065a26f4650c9b313560084619830b078a0f241e389f5011e204c40b89f113ba0af41ca8c910a360bd40e48233040201c464fc75f0f6932163ad87b497ab27241acc023004a04bc43a8839130221c441988ad06720d644de8c1110f627125c4c75f17110d6619c8c3306161f0c1e4822113ea27944098bd506b1305e1e48c3297b32df4457493396fa242a0aac0eb0006001407a89c10cce055247fc6890d9d21ce34486d489d332244e84155804600940978873106e23bc0aa89bd09d221c441988ad004e272419e887b138a0d74174487b877a0c7232fc2210dc10556014802317b20cdc3e486eb0e3632144e640058006065c0758053000226a44ea865f05fe03fc43388691042209447f887b02aa00144d989ab12660c9419689bd13920c2c10e8c3307920f1c4fa808f1026205c4f889dd072a18f428d82bd05ea15fc1198bd18a121eca499c025004604bc4388873106620dc45688ef182226f44e48c33079227d440b89dd136626ac02b89b10052008c61983c5078e023c273863d0a2215fc221845d08f62732414c4610dbd0d663768bd0800b014c0cb80011352197c17f80ff10d2209443d8155000603ac4f6800507520d6463889bd09d2199e19282e289d3009c0128023025e0bb462b8870800b27b40298197000226a432f82ff01fe21a4412887b02ae0554435882910ae23d44ea800301d600a40128c17064a27243e5858b0b0a27744e885d10a5215344838909107a20cc48f89971266001463389f4800b015c4d88005135218742e0866709d201ec2578773100d325e153808e982f00a40128023025e21c441988ad121230444de8c170b1616144ee89d10ba2153263cc6290ee2201a60bc3370f95197e4ea800301d6009401189c11392197c1818307182e27b409788711066242463c8c9598f627d263cc3af192d305e4e48025004604bc4388833115a305a62bc98d1159197e00180eb004a008c64a820b060a0c24097886f10e221cc43a883d106620dc41c8997115a242447789810cbe27d460b89ed18f218fc62b89cd0b1215e260bc717180f009c0128c168cbf197c60389ec99371bc43e14c078416301c4e68c578f861bc437989e518ae2782603c81713ba162464d86c793a22fcc4ec86638c6a15e232fc20b005200940118c9d139a301c2c5858513ba27442a686630cbe1c5c241847b100e1b1c22187690dce2792603c027004a301c3e54c9d8b1e322a64dc9b3135600845f885790a0e190404782b1102627c430185230e321a1c2ab87b5039210c45c44c9580063254192832b05c627b264cc98d127532560148025004604bc4378871107a20cc45b8909061a1eec1638549138a274464a89ed19321f7c4fa4c9980460094097886f107a22dc18682c7192f271440987d913e132562c28c93869e1f2a647c981191b24d443a4c8b8e2a1f1a643c76b0db13206218855692f720d44bd4879930a21e2628c7170f8d31263eb89d88007065c0758123000603d44e489c1190e277462883c913ea205c62489ec98a327244e08c51190227b2643c9c9138206dc02989b1000219740dc8883104221e40aa81570a5e323c1e489f50c4a32344f68c9313e2009c6458c87179e26f2649c027004a32444de82c119160ba2646c3c913ea323440989f0991b06dc1e489f50752009c0128c8d19230e5419883f905ea08b418f4c8f938231de63b89c8991b26f416082e9115622b441e8833122625a44cb89790ace1ef440387c308861b143b486eb0dbe2792645c8b31072243c64489d10b2e0d043e54c89805200946414c87805200940118bd9066e1f2c3e485970b421bac4e889cd0a4e1524484883311da321623f844f04422792641c5270a9131c619b831c8ecb1ef4455899912d110b6216855686c71d940384003800631c41b14c81867a0c7263fc705186131c61d489c9036e0d3c5eb436380060ea44ea8123032e03ac02989b1004e009400089a913da272463889c101fe30cc4338869137a2084412888310f606e40aa836305d222cc41c890f18f6205c4fa4c7181d60c1c4f689c9075206dc013802518e2) (ReplayFast.packedGroup 6 0x2e3a68ec34714a1346e53c8d19813e0274040807f0f6a1ec43e986fd0f2d343616387bc832707a404e8099032629b46868a750e0a093c68bc34f14a1344e2c7858514aa108452c4d0d832629b44b5893b03d229c4345809d0132344c3808249044229241278be114fa205c5288a65068633a452286a9057e1bcc3de8a550b1216546864ce9813e027467444738ada11cc0954823930e208a5cacb9500f5344e0f4819314da104c35286a71a25345607a856c9a2724ec538868b013e027404c87010f6609241278be10416088436e832514fa292424c881714aa1f0c5288a6519f225dc1a1834d14b220f45228a410b0222dc15f8a5d01ea0c42688c2bf061d21d639a872f098a12b20c9c6c3121229c404f809d010201fc43a81930e761cf43d88a790fa61e5a687c39514a1343652c852714b9342e04e809b065233ac5284c8381860b9a43ac1e9013a026437586ed0dde1a941278a7514aa0d2c2cd858f0b4e291452c8a5d14821b4e0638c82832724ec0f48a710d16027404d86a90826342c52a842114b21b4c53a8193064a21d46868a45065a2904528859907ee29941e4881714f93436192809d01360bd452883f7072a0f2453c8b75902629f243ac32514920ca41958a4516ea29020c9ca710d1607a42098d0b14aa108452c86d314ea1a7404f809d0132018c03087c312ee20f44a28193048a082c68686d0832729c434581e90826342c52a842114b21b4c53a87c3130220e443a8977107a251445b84170d3a027c04e806300c2064c686c7690ed61ec453e87d30ecd064e36786d1089e11cc2268a5d0b0e29040c98a49067229420c9cd0d032629141a18a509a1b27ec4d9809101da03c45d34193857e27ec4d98091061e04b40958193017a2e9a369c09f013a02642c2859f0e2e297452087b30492093c227876904160c941a0834b0da62924522894b057e03d441b88bd0621342e361809f013a0264040807f13fa1c643d982490932093c3b4820b08860c943698945107a25dc3e18a750682163c115801d08dd2f8604f809d17c134263cb87b09a0f1c1c36f4d05908e0172681c09f013a340637587b499ff185c3414cfd8a4e33ee063854699f31bcc67bc4210d5133d661e86a899e7159c2a48cf18886104c24c4cef94aa2e4e3788be114d920864108b9299db113c2b34ceb99c22922671cce3130133a639d87b499cf1bac672c09d1981338e620854699c30f241fb4cdf813a026c52887f110260dd41bd8a7d07ea0f0c5264cdd818e0b9a66dc4210d5230ec2a24cd984a6095c2e185c1029e054c25584a5171d23ce4c288f28747103426a843e87430e8c03583a099af1a243458b5d0efa2d8a642c5211909335619c8cd384420932626c3991899334626e84d90d7108963c482250dc1333e19c831a999b07243048680984f11a46134ccb89c601c430487669993137c21c4cc789be10fa662c7890f65330e04d809f14ba29942c5868499830184031809f0ece1ed265fc2bf05822ae43ef8ad0997b1f4c3eb8b6b0c3a2cfa65dc1a3035e0fd265cc50509f21eca2dcc7f1131220f44a889690e5a16e43de4cb78f1614643d94cb5869a072c0a34cb38b461a12658c39505ed32be22f86de99571e1436f4ca98b0e15ea5d9cbb30f85328631e867c992b11842bd4c918dfe1b8244dc1cb1135322610282f898f70af41f84c77843e093414f86e098e707dc627c2170495312e10c831e9893259c4774c478c7a11742be4c278f0e1b7a608c7010dc12e5e10586e8938b1e1437049ab985e25e24d4c839130124a610586e091a7243c35788391281219e617854c904b082c18f44e9864a1f220c8c9ed000226e443389d5104a1f243e581910b3e13a2433c0011372164c3e5800106a626e242ac7150f9920961a889c88d8f25f448b46659732159a2f8c999122506464868837127e06421accbcd1271064637586fd0e12000e0c889e4800303ac33289ed000203d44e08003065a26f44e483251941064661389e080ab0814029c70d0d75000e00080f5138219944f680f3000603ac02989c1139227d41e48c7680a7272402a80531362009c0128023102e204c4f88191137a0d644e88c891212243c419883910e222cc09782ed182206e41c28885130e234a1acc9f100ae014c4d88025004614ec3eb87d913b227142978625182222ac456883d1066247c43885c3025e17c40dc8b971251064664881b706b103fe22786ce8003275433289ed01d61b1c196800113ea31ec487883911663044639400181d619944f689d50d8e20944e089c9065a014c4d88025004600044d48855106621c40978191102e03fa42ac8ad1822271441dc33910f5209633289ed065a009c0128023057e0ba445688b3106620e443888ed12f2243c09787c30cca27b407880eb192a27240db805700a626c401480251026205c4f889dd0372221441289291076279442a8c4b13a1215601480230b02180c605857b0d0e32a44e6483b8dd61bb437889e1139a0af462346c78cca27b436389c1139203ac4de89d518660f244fa89b313560f1c1e2808f06620c7c409881713e2277428d82bd072a18f417a857f04662ee43d940ff81fe06e4433898511051b1e075866513da26f40788c4913ea313c4e4832b13aa014c4d88025004632bc09781b7103227740dc863f1106208442986c70f86))) (q (ReplayFast.packedGroup 6 0x20f44a2879899e3064c538868b0fa629e439e86ab127220f44a28cf099e718e43414cf18e2a352c52a4be18a4e151249dc93b0e2a33cc678893b0b362964293819314e21a2c04f809d013233a43558939127e20f441b8945121a1524209849908862f843d98a6d1a371da43674cf19276168453286eb19e633c430c8d4c99e31bac678893a9a2f17c44554cf3927616845328a7d0c4233c62cd8a590a4e064c538868b013e02646748cf3120e243441e8837122624fc2b38cf10d5d33ce2cd8a590b42299469985e50ba2346a41ac527013e02644cb899d107a20d4483891719e524ee49d8a55115a14bc5308a7103261a2c68b8d190d5624e441e89450fae352a68bca55115a14bc6a648ad94e2064c4568a591276165c532819314e21a2c6808d1714fa34643558939107a25143cc87c89a33027c04e808100fe1cec67486fd1a11345e2cb8a651a02064c53887c90dfa29b4689883d12722f2439e8d309a2725143e98d4a9a03064c538868b013e02743e28ce90f661aac3b48939107a244c4a28969132e339c53e8be11a1d339e31087bd100e15ac1838c3d94a20cf4524493b8dd6345c3e448ad8d1630f22a8c19314e21a2c05d8551148224ec52c88ad0b26169c52e8a55187b149c2108549121a20dc49f86af1a6a2f2a456ca7103261544520893b14b202ec3458a75115a29942c685a314ba295429386f308420012456ca7514e2064c2a88a41017622b46968a78927702ec4568a790b3e16646a88a74915b1a2c39e88ad14b2167c2cc8a7511a7206453248ad915a29d440c8a650b1a168c52e8a550a4e30f2456cd191a26169c5328a5d14aa179421088d31a6515460c9869d115a34042a8893b19ce29d26a7c34b0f9134ce29385469a27346453285851a26296435785e51a65352e03180610d3a1d9c538868b013e027466087b10dfa1da4687c0ff14d9339e04e809b14a20fe43e28cc092771a74538868b013a026c6738a510d560fe449d8325176523ce4bc87c2908f017425688f3108d15463e9855096f71bb44a8c7bd16f61f0a3ccc6eb0dfa355c53645518122027404f89b313f629c40c980bb1a0229f4345811f115a154453287d714c2187468787d9149a352c52c85530ff6020403184bb1a9e24e441e891312a225a44cb879914ba16146968a748f3329c453e89fd136e14bc2b387bd1a1a110c1608a490822291406c801f1ab61e646ae8a6d0ed6354c3974d5d844e1ba26adc09f013a020403f87b30f2e356611386e49a9f027404f8a7103261a2c040807f0d561bac3d98d4f0f2d354e1b088069a9f35446a78a749aa334b45324d4b8d1614a42e88547120e243441e8837123e254449f8cd90d561cbc37587690f65343e031805f1a1d34ce61d854c8aa334cc04f809b010201f42d88d4b0aa2160432d86829a9716c453e80bb1a3229d434e809f01360264040807d00c6017c4db8a5901ca14a400d8c3d087e29542c48a5d0cb6189434185cf0a8e241c486883d106e244c49f85670d56110c37584989a33162c6a58a5c9a1f15443074d01915a1cec538873d14f21f4c08f809f013a020403f806300be26dc67487b10ff61e5c3eb85510dfe1bf436d860f01ca16ac33480b30afd22b65388d190e7a29e46878d191a0229d41ba80bb0326291419682ed115a20cc4bc87c31a6b1bac6744d199a0229d41ba811f0176064c538868b00be26dc68c8a4501d20cb417688b1106e24fc35586eb0dda1bcc5368a5517c2165453e881714c934661ba8a710d160bcc1788d190d5624f441a898f1a1e34d453c85cf0fe1346604e80990dd6093a61eccf9084230f2680c0bb032629c43458d0114ba162c2c28d1314ca296468c86af127e20dc48685490a9a14a42f28d1b94c21f5c53c4d199a3629c2680c3751a02354439d8d189aa3047c1ba8d01032629c43458d510dd61aac49c883d128a1c5452a8d530dfa29b26a9c6eb089e1b3c3b58d2a9aa3017c4db8d5114aa166c07482f10f9135460c98a710d163544355893f106e22c46a987c89aaf113c6aac76b0d9d354e1ba80bb064a0bc41768a449aa31bbc5368d4f98fe2942680c0bb032629c4345869d013e0274031806114f21d9c39e8d4b14ca353c4c78835127a34043554d4f8e7a1fc440a85d514fa35363ee8a609a9716842cb8a5514b2149c2108d49987a1aba0c9c19314a1340e49987f08327064c53a834f03d2064c6818a749a8f03d4163830e9a07027404c8717049d2df63f88b7d1279064e0c9883312f2251c45c8d0314a1351622786d49a0707a45388d030d16027404d80991a8a0c941a183390f86291452486eb0dda0afc1248a6d04162f841868a7d07520ebc1fa838d1499351604e809b01320914127820b0dd61f0c1fc8395148a0ca46858a4914fa08845368d438ed61b426a0c33107f1340e0f48a710d161a7403180610ece340c04f809d01321f0c1928245049e082c38087b114da1da43684d3f883e1aa269ec73d0fe134ee04f809b010201f43418d398fa634de3eb865a9a6b1a7404f809d0136018c0308a790ece20644098a6514a229f434183f7101e1ec2699c7d714c134c63e98a789a5f104c2af4d2d902e34ae3e98a7c9a5314ac2968b8e9a4f1a2c39f84230d51349637e87c89a4722dc4cc886e9a371cec39e8d1a9a4302ec17c4d1f93f626cc04880bf018a) (q (ReplayFast.packedGroup 6 0x241c4cc8913132e1f4c53e86251ac229b46bf88ad8ed231c452280c70efa22b25fccd67061d2f6e3fc8a7500c6017c3cc85970c2616945208a5914c214bc2e78bf914fa18946778a4517b62942677c0c71a66353448389991226345c5248d310f912fe63cc87f914ea018c02f859717f12f6e04e809b068e2f6a45bc0f5018e0afc699830f1716241a3fcca6100be018c3fc862514fa22dc5fcc7d30c252e4e38587b493fb1a2c355494b861e2ec4186485790ae01ea45bca610ff2189453e87990b96027c04e85950b32180c52a8a411b26294445b89178dd62e4a45bc7c312fe25dc4b38999129622dc48b88110ed21e146c78d0e922f0ea41e483c31492351c526483981ea20d6227856c8ff31e64530852f19de29f46b4856300fa27f42e7881314a229e43018a591072168c52087f90dd61f0c6718d5b148a2fe408d47f9813e027404d87b51b021fe43b483f50752201c4ce883512fa031c48b8a451a2e2fe4524483994b21efc2b185cf14aa16ac41c897912ee26344cc8909122615142b384130842113c5348a6d0eb235c637a86b89ad333bc53e8799013e027404d85cf064a355c3018a591aba29042d18a5514a20fe43fc87b50e1a1c046b44d5d86560cb45288a4917f22912677c799013e027402f80631ae236343758d5d0c2616546774d71864a342c5228d711b271e6402f80630c2616645288ceb148136363cc8a610a5e172c02f80630f8625dc4cc89130ace1f4c30985950b32294452a8a41089e345c5368a490f0a26861e488108f33298402f80630c1e1844532809f013a354453a859b0b0a295452e852f0c321f4c3cc86fd0fe61ed23ccca7d013e0274536844f0ace246448d8967126a252c4d08d8d1b021ec4384875314d229c434487989b1b29f404f809d013601fc04087690f2e201c3a983a90f6a29443e283f69b1714bc30c8d169abb027c04e8d5c9b0f205c53a4be797ce22da66fc0eb061d20f60f486aa906714bc68b465387ea19263ef83a68b97194c53c8d870c9229742e586170b9e027404d806100be362c53a881914a229942f98a611b1a337c41e883314920f241fa87df06620e9a419c52f1066364a66fc325013e02744bb89890686291466f873b0f6a365637587c29b2725a43de82c71b231f7c5264833864a027c04e8d8f0f6620cc37589a89b1f1e143bf8a6d0d2229c2419c325013e02743d987b10dd61cec3e18d1712f2290441983451316337c5224d8d813a026c40683f69b17361c32485cb010201f462885971b15194e32485cb010201f42fe86030ca5362e3ee86529b0f19242e5808100fa19642f9865a8c93172c3248a7d1b0e29e440a881314ca29d46c4c59718a1361e2e5808100fa17f430186569b0b1a443674d838886346a34fc0bb0d3d357e0858ca88d3f104c2ae464980c6192402f863f0fa618422e5c06300be357c2e5863f0c92183a2e5c06300be1a7c2e5860e9b03027c04e87b29aff027c04e8d7d8dfa1eca6bdc73b0d5135ce2c787cc9adf031c174469f8cd21a7c6288a749adb267445dc97d117531564ce894992fa252234fca7d1abe18d45308a590a5219a46b68617013e02746b98a4514a235bc52482bf0d3e25dc41e89690f7a35ec5368d7d14e21a2c53486f518a935f63ea8d6c9af71a443ea8a708d3f173c52c8d6d14fa357c31a8a610a5235cc52286170cd229446b78a4906520afc34f8839148135de3a987969073027c04e809b0f861bac3da87f9069a0fe234fc09f013a031c67185470dd6241c487883d107225a445987bd05d21a7c62a8a689adf173c04f809d013635bc6bb8a41018e338c2a386eb120e20f44cb87b50f661fe43b483f51af30ea44034d77813602646bac10b0676051a671c0c719c61f0a6b7c09b01320c941968d6e9ae735b43fb87d914a2027404d807f00fa2fe41ec83f49ae3027404d832517b629426b7ca410216051a5fcc09d01362fe26b6cd5f00c6017c30a86350c2535ae3ac86ba9ad329a46b08a6c9acf246c49a88be9acb24544c6896a9ac70cdc5224cf18dd633c26b0c527089e10842b38b990a8924ee37587c9127e0d4c1a5893b1482031c5224d5f810201f4031805f0b96184c3e9865a9abb1bac3d987b50f0a1d6453686ed14d1356e293809d013625dc4bc883d1066244c4848d171a6629240638a450662305c1fc8a7d072a355e4098a7899d7027404d8325065633aa6a9c38707b13536293870f0dee2954536844f0ccb19946994d4b8ca61f7432c4d359a3a2912698c33d14a134b62f889769a2f03d42b549a9923626a43e14d01920e03d4674c83d122615aa673cd1705cd24fe04f809d0efe1d4c3d8483799e20c1c34e809d0fa63302183ccf11276064c538868b14fa339c53285a50b42165c5208a5514b2031c29384211796291449c893f107a20dc4898969132e24343de85450b9e0c1a638c56b100e03ac07a83a918e10c1e04f809d01361ecc34187690c2e201c2b583a9060e03ac638cc711491339e53e8a7119e2064c345809f013a33a43558939107a244c4b489970f6634043b48a550b361f2452c852719cd3406538868b032633c453e862119d21aac49f8837116224e441e8997013e027404d87b30ed2201c1d487c914a20c94680834707ea1eec5228d1986ea0b92678c19314e21a2c6788a7d0e2a346452a86ab1272) (ReplayFast.packedGroup 6 0x77e4be81de91c726346bf48e1931a2482464c98d119122064cc888090b3266442c48dd9332247a428c8dd10a1234646e88d090ef237443b44d1926a13420bbc93502ed02c649a80b091bf24d449248a9926a246a204c96708111ef64b987bc911725c43de488992da1ef2440c9690f79217e4b787bc8d3724dc34d4539920a14e2268c8fd09a11026471840890b72384204485991be1022168c8a905a1077e44481de90a3222c0ef4177910205da058c85f016101ee42d807a909b216403d405d90a20172425c84b00b920be426805c801720bc005482d905a002a413c827001522b629388ac9c031a2c5e1493b8d1224ea66dc6ef19b52ec601a8bb0974f00dc5d34ce3865a338a40fc027103d321e3488c869bff0d4c38d4dfd8e2230c26cec33b1b39342e1928d0a81fb00d407e41b9812a06e2066c025019907c601381f083e7009c0f94213806e084a108c0370421115601c8454884b00a4212404580460112288c0970a21011e0118046819700940654dc384f2370a6cbc09f1b2d32960208ca4999300c46644cc78062331a237c04108dd11ae020846a88db0104236443d806210f2292c09f0a49038e01680e281cb00b407240e7805a039a0e6c09b0399012e01d804a839f026c0e74bb980822ee208ac03d0229045e01e8116823700f408d4119807a046208ec03d023910e6018843881d300b4074422b807e08aa21fc031087d10ee018843a888300c42204209805e082249fc4d5127d36666cd8d98874700c41d1481f8d121a4c34a800b03e6207c4c2888c9bf701240a34bff8d0619f40e585aa92d726344b58bfe9bf307241fc4df7838a0fe26fac50b09fa1eca6f9c7ad09fe1ed26f8c049093937be021824c9bdb0c9c5d0495792ce255a6f5c4610b12125a118c231093137a602481489bc7080c12748af92fa22ba4a9c98d12a536de60e8b211b6e204c6f14de78a5e2c526f2c5210d05378e3ec8b229bc31d543ab807090a7214c03d4d85889e36126efc297052a0c326eec0b505ed376e061838305cd213e02e892f109d37663128dd78a5e159a6eac1890cfd374e2ea8b169ba319ec3da4dcf8f5a13743d94dcd834e0fda6e5c1c907e937262308d069047208c0054dc786ea371605d82e68e371c6c2d387d09b7307a46dc4dc383c608226e0c049027d36fe22186de9b7b07a410582469b77083434a86d09ae71c6c6b94db9841609126dbc7df164936d62978b169b67148c3d94db18a3212626d7c4330d7136b610580eb06412f563ae8bd49b57088418d4da9858e0ebc1b54da7844e0c8a6d2c45f0dc9368e306860b00e13686303860900e10e7e036806f073d367e17c82f5030e03926cec3c7020e0c726cdc7dd0fca2ba26cccb430fbe2b6a5dfcbbf00621af26cbc4dd0a49336e3448cda9b271c5c6a74d8d931a14a46bfc96b0f792eb63488bac9acb07e435d4c97807e325a6abc2b30f1a1eca69ac02d00621572698c529173d20de21088369a3f09fc1cf4d139422023a686c2c1057e2ae261ec5850ab52f0e2108bc30d522e8c4b74b9b835e15fa4c5c6890d162d6a4a2cd0d1aca345a429c98510a524fe20684b892771b3c1ac86a892131ef46b2856690db00b4018855e81f701ec07d885912c221b245bc2c105c920de2a28c3b0d5918563cc86150bfa2964661899714d222dc49f8909127620da45bc7990c2a17f452c899714d2330c2fb8a65116e29b42e78a7d1a62188438a8d6114a924263cc86150bfa29644cb8a691986149c2e787c70dd61c5452a84211736344a30ac79914f218542f98d8d14c9185653c8cc3116e172c04f809b00be018c2e78a590c2a1a142d285a1148229545368527089e2514534809f013a1c243da87b30e761d443b48a710d221f24484898d122a15b407a8c3c921324244c5895312d615142a387f10e5e1ef420e841503b609bc68f4945813e027434484210dde15144838999128a1b3c3b487170f6522de45b87e10f3133c63be86de97b7166c5ed4cef92661512485c97d121522de37e88b6998330ec35448b78f8e330c6788d7f116d24f64be893c916f1f246618799013e02742e78cc10f661e1453e8d5714ca17cc2d28a59148233bc192880314a20cf41a38a49116e2912677c52719de34d26abc81514f133c637b8cf114d1330e3cc87d71aae29d43cc85cb14f2330c6c6c8150fba29f26abcd7714fa35fc6ab4d818b062e126bfc7d70f31230646e88c09aef1f743cc4d6981d615fa6adc33907f135461058cce98130d341f747998b96027c04d805f00c61e6460486850c1d35362278d478ace1b3c684cba9123130266848a751812180c6a84d09981234ac60487990ffa1f543f9809f013a01fc0408c5f1a1134c604f809d00fe02046c08d770f69343e10d86e09813172c3cc805f00c63022477c96711de11fa604c09f01361a143084bdb8e1e027c04c8c0897671c2c65149978eb21fe604f809d0e121ed23ccca610b96017c03185cf0f3219743fc8a5d198616042c4858d14ea29643098a55148214a46ae899714d22f6c5d94c35840a1bec35e490f921e30d41734c71882615125edc09f013a01fc04087d30faa1fcc3cb86f50f692ece3ac809f013a1ec24cbc6f308421514489cbb312111fe63cc8a6100be018c2e7852f0ff229d42cb85a50b4229643098a4114aa2f6c53484210a8a)))) (q (q (ReplayFast.packedGroup 6 0xa4c18844478a62111c2b64f2984420d041254f27817a0b141734bc594622f12792c7131e47012424d4f2188623b3a78fc015002e00f278ec77d0dc13c6e29788809e3307a45e74f178a36328278ac7e1127e1732789c509194930362cb8c0c9e23104c2ab4f0f882635c2786c4371ae13c2e29086869e1314a42e14f078166038a782c2bb0f612f765ee82e69e07074c136825a9e03323c0944e9d83aa07ca607c0c70255064601280230322303c74e89b89dff21dc48e4e5383960cec7294efd8a923bee620888a9df3072c3404ef78912102c21d485d8be6156a0b7c16f037118c642e86309deb30dc2a44ef38c8218f47324ef19746217a661c581199a3b9c2bc811101c51d8e04d809f19861a0a1b1c76306c53bbe0e5833b07e53ba620e84788b97172c7744eed805a00c44e986030ac1172e04d809f0b961a1a775c1cb0b1a35d2774c09b013e1a12773c6030ab53b9601c80350ad93a5616083791d291a6e005869a9dc716243018e9a970b16245c24ee18d9e1edc2b34edf8dfa1f3276ec40d09aa10ea76dc6f919453b6622784789087210c4254ed78a52151276ac697104d3b4e2238eca9da302ec2af4ecf8b06155a766c5870ab525ce2d389728e1f1aec35f870f08713b2e29885669d931f8457c4ec78b261f32762c5270acd3b0e28084b89d831d4435c4ebf83d235ae37a8d6a9d77175c75d4ebd96c61a2c5aa4ebb829e170a75cc2290dd1088e111831a9d6f05ec05a80e29d6b1be44144eb38fae28da641c2c106f2320a758c3b307622dfa717c2c71c5d3abe07585789d5b134c2924eab948a004c00b80151241374e2f28dd2880f13c42038b809257065c05581568bdb17b4417892a9d53005449b4ea7814614cc2b54ea585761ed2751c76b16b93a8621a86c09d3f042c0a24e9d916632340954e9b886a155a74cc42f0aad3a5e3f08b629d2b03241754e938a5a03042a34e919752217a3e7c5a70e061f3a747c4f50acd3a363458ab09d17108423f4e898d1e1a344114e878c4239b2742c76b169107960f2826298b303ac62c4e838a4e2cd2740c90f1a6539fe44089390d5539f61708bca992b164464a4227844e11a473244038806238a73dc58f1c2939e63458b2e9cef031c73ac4210a9939ce4eb8e0b137539c63ac89e29cdf14ac34b88889cdb149c2b54e6b8a4e2222734c2c106f203241734e67834e0fd2732c017002600fa262c72f098a1cd2731c7511cc31bd435d4e218d161dcc7104e5f88422a8a72ec5d91c09396e3ac86be8a830ba43db85410d5939665e982e89caf242c2a24c39818e30e467d4e558a5614b44104e0b8b26382a5cfc5290ba22e7a729c10b0285394629b88269c9f29ac5158b948d3f326462b86ad0d3e0ba2726c5871c97042c2bc4e498d2e391e29a88e29c8b161c2ab4e438eb21eaa720ccd10a4938fe085831c9c7b14dc29a8151170138ee1ba87fa9c731c2460c4e379196248c66c83689c6b1524174841303d21af2719c0c70ba2151a718c3510fa138be1d7830e9c5b14242354e2b8dee1b7a714c7090d75389e37a86de9c4b159c37a8dbe9c4713ec2924e218d562dfc39f88489c3f0ecc1d88b949c3b1a2c4714e1b82a62e3a70cc4cf1a09385e3ea8af89c2b1c0c3e34e138faa2d9a708cb451656186459c4a6194c2005c009801511b5383e212800b11c9383616088e29c170d443e54e0991ba2eec66c872e9c0f209c43e4e0588461512701c7d31569370e34488e29aff35fc6e18b370c4a2ca26e1c61d0c422c9a6bfcb4f166a18645a14cbd997a2d2a6a1c2c7061928f65a585d5167d28e627e8507093928d624884950f5d28c6070839305ed28b607a856e94532b2c39e8ac6944b069c0e74a2197aa01c421b86be943b0a9415481e68a07141c2818410943301a4032861110d92856020803d0af5046e0d8811a94231a446a14a0d9692175459e4a09875e2aea500ca01140b2d9c39e8b5894032d9c4ed8b588aa3154453449f393161cf435449db8d161aa232ac02f005a0be2328c655011619424dbc1b1022d26be6b3831093332a3407a8ac2931b15740c48556930f044418e498591b617544b0497d80da05824bac041007e1ba24b9c70f0f99007e4eb801e92df274c4b7496d939625b24b4c9c312d1259e4f9896692c3277c4b0493793de24da49ac9f7126924be4f5892e924b273c4924921937e248248fc9bb123d246e4f3891a920b278c48248fd938e23f246dc9db11b5023e4db808e807700ac01d4971805e370a025c02b009501160498044808f024c023404580660112023c033008d023e4d7808e802f005c0474015802a023a009c013011d007e50e801e92df286400f496d9422007a4b4ca09003d259e51c801e92c3289400f4937946a007a49aca3d003d24be518801e924b285400f4921940a007a48fca01003d246e516801e920b28a400f48fd941a007a46dca21003d0216042801e8107020c00f40418082007a01fc03f003d00ee01d801e810f021c00f403d807a007a02ec8db00b9002e46d800a908b236c422407b925e01ea416c92f105923e649788f8909b2584426482f92c220ba413c975104d22464ba889090d725d4435486592ea2192421c975108523d64c388f49143261c450488f930e223a431c98710c5227e4c2889e912b261444a488992fa222242dc97d10b5) (q (ReplayFast.packedGroup 6 0x3e744908329075e0b1c016802b061e03ac1a6813e80630034008800f12de166477640218022003c006893712ce00844b783ff13be180c436402193ee0034007801112ce24dc1958f9d12420ebc1638031005e031c0b1830d0042396c4f144078e1a1b020b1c011001e003445c8c2f18ae0b9c1ba881713be3e4c3eb87fb11b61f543ac852913d638744f14021805600bc105802105d2315c4bc87c30dd6058a010c20b136a26b40158011001e0084006802f03a207bc15e82490dd61c6438087c3139e246c4bc84210d1232646178c570a9215343548e691caa38621ffc81713ed01a6006800f00220f9c4b389c7023227dc4e18f9d12420ffc4ef8e0b00d20c9c4d7801f080e25bc2c28d34880f0c9c30e83af058e26d44d680210ba214a467d8c39120e0d7c5c588dd1102201c18785c103aa377c07880ed080d01a608c89f713860034007801107ce259c1ff89df1c161874034802f137639cc1a886690b4e167c4e789d30ba21f244df89e70e1e278a705c00d001e00441f38f5912cd275e3448908937f18844f38e70935f271c1d782c70c423d6a334c02d005600341a88e0b029205140df811c87ff003c00680111f3a24847b48c931eb2271c1d782c70022003c006858b0b4a275c48f86251eb50f9e4e383e7138604641ff89bf097b00b4017834305f10ffe4fb8011001e00341ff8813126d0ffe7b4837b13ee0ebc1638011001e0034628858b0b2e16944eb89d3123e03d40638f4287cf04644fb881513bd046625e880d0231099e17c83db05f504e61ff84ac8233270c008800f001a046425e87d3027224dc7cd861700ce00b401787df0fb61f744e3826711b60b1c33489bf05f20bec1a283e7123e3db4321863f0c8a023c4eb82ad0a5e03d468b820b135d3db6006800f00223db44b3466993860044007800d097a1f4c09c893712ce19a47b6c81913bd19a63ef806700ca1f4c16983a7138e0034007801112ce0dec4e182c7097a04e449b8f9b0c2e190c31f8645011e275c33489d319ce26ec0e58a19856a0fd2334c031005a157c3348d3482730034007801112ce185c09c87df1242271c3ee82bf06f63e6450c863f178e275c48f8ce71eda25ba50cc00d0022003c46d81391242259c50c89d30b5226ec1a882e297f303d45fc8d16897b04644e18011001e003425e87d312cd12f6007800d00223e544908f8b13be12f47b4c329064e27bc5e389ba897b3e2c4ef87e910220f2c1e6808f0786271c1d4800f001a00447ca892100ca01a43ed87dd097a236c7b489bb03963e9460f4f69857e3da42d489d29ed300c4016855f1a6a16044eb86750a5e03d4286830f08863da445f45a98a5216a25e3c351178d3e2e007800d00223e544908f991f163e5a7ccc32506520b8c4f74f978cba1fa440883c3138e0ea4007800d00223e5449082bf103227bc3ed87dd13d6236c50c89d30a520dec4da89ad0022003c010800d1e5a031c4dd8e7306a218643e587c91c6e169c37e86c7139e33b448d4f95805a00bc17c82fb07b620424c2c7c312ee2e2c1884163857a092208ccf951ec60f344e180650022003c00687d30fbe1f744048967138e058c46d82c71f42277c50c898513a604642b1881913de39cc09c8921064e16a60638f2c827300b40178f9682330034007801112ce274c4ef89c3005a00ac4eb8619027216a40da811902920d4440c89368b5300b4008800f001a00bc0df891f1ebe26fc17c83e905f504e64eb800d001e00444e989c3005a00bc09c81bf123e16a47af8f988273019c032800d036a046409c8655074e0fca7d0c7dd00ca00343ef816310121f4c7b183cd138601a40e181b51f4204647d18fa58c26166469a4fa38d061a0409c87a307ed3e863ef89c7058e0034008800f0fba236c3ed89eb0fa6259c4048065006201a40178fa113a6184c34186810b16162449b89cf0f0a1e6c48d86bf0d221bc44f1873d17853e56008800f001a1f4c3ee88db0a5e14a47ca801e9f43160469a4f9f910225da7cac96f1f2a34d27cec02d005e0e5417d4f9b864a0ca432a89be9f3326fc7cbc34705f13e562c08a189f270044007800d0b9e17dc46d8f918a52151a7c7c4c709922f827c6c21d078a0c827c5c011001e00342e785e510da25ba7c4c77d1b911a8661788e30d4215127c3c1cb07ed3e163c386e09f0700ac0178f6e9f0319140474f638f1a3d8a7bfc88d03e13df6346868f10413dee43b812e9ef3219c4a34f778fa627da7bac90f0a993a7e016802b1d3d3dce3db85489ee31a343478b8e9edf0af41274eff9dfe04aa7b6c5971a693dae4458f6991523452673c527018e339c68b4f678b42322a4f3cd6113cd3d9634889089ec71e2c04749e78dfa279a7b0c42308362e3a7afc5271ebb345c5cc8cfa9eb70044007800d01ea0c3c45f88a91a2e14bc7acc7d711b53d5e2c0855a93fb07bc4fe4f5581be0bda7a9c06d00d61d9a7a8c56d1e9f342436a4f4d88a2114c5c04f4b87360e740384f4991821ef2719c5291c653d1e29380c7121e15227a2c40b08dd3d0e1878f41973a22e279fc34f15fd3cf614681d704b13cee10286ba9e7324f44578f378d563cd63dc82e4834f069c0e64f339de21aa24b0ca65002a004c4b04b8d83da2e32798c68f0586238a797c0f1174d3cb61bd85db186f0b9c61b85469e5706a408a4293861e) (ReplayFast.packedGroup 6 0x27c3da86eb0b9634ec3eb87d50b0229c452c868b013e026c7e386830b9601fc03e808114c2196c2c68a411aba3c027e3c5f70f313f1617c80b3171108ee191823b06393f0e39e86aa9f8301fc03e80810bca176c532863914c13efe2938d4c9f7b162c2e54fbb976a33e23b1ca5d0c7e1d8a7dcc8e311722e827dbc3f707860e9a7d1c9151a2d3e7623586de9f37104c35c4f8381be156a7bbc49d1e8a127a7b6c33105ed3d8e15e87ac9eb3006c0724f1f85f20bd40c38f1e9e970be417a86bb0d7a061c2708f1f850e01c2770cbcd0be23b82728c4e3031601c24b4c5351ca105e62e687e5034205e40b046e78a461bfc52484610b1237ac7a58f591e3e25a421f83a309c21b9c7b18e5b0c8219fc0d1857c9ec71e1c31e850c8dcf1e24373829b0f5d25a652486ff08c2162478f8f59181636040d8863d1cb608944b480b30ab53d667a58a490dfe11842c485231bd63c7c26f8cc70c0a302c6c08071036218f472d82af19893d2e52486ff08c216242918f1f093a3ad461386e50f12396c320857d021e086c01d4f1f803a1b7c2bb86e50f12332a780c52912a13bce2af86b705f53bbe49e88af1e6a1ab2765c5230b2a19f274fc5810aed39c63808e65843e1b8269fc7471a7d396e52480150026005c4b44de1857a1ed26d1c5f31ead368657e8d9f90262bfa69ac5230d0d26e64dc8a3f109d247e5208015002e004c48f49d7857e275a664c495199133fe2108cf4978b0ff4765400d801a2f12679c00d1e95332e0068ef29987003478f4363801a0d8a113c00d044d31360068e64944300345104085801a0212041c00d010500f6006803c810f0034043403f801a00fa50ac00d14290106006804092eb00344ba4c39801a368a5eac00d17a92f060068da0971b00346f04b89801a367a4fbc00d199527be0068b8893c7003462649df801a2f02038c00d00e1274e04f809b19e5273e270843a9397135425b427982fa0582131c27904c521b61ca83e310d9271e0c083f4926f1f4c3ec83d8924306140e7486d83020bda38ac42308362e32334c77d0dc519562b684f30ad51926079856b032a04a21ffc56b19fe04a2047c3391f3500ae0f682c305d100861e4801186720c82007c0f502510036006800f00220084015896d06723e8a032c715183100c62d08e148057272c010802b067a0cec047402b801a0044007802b12de01941ff80311eda277c32a893687ff003c006801107fe24dc3df808f80ca0034008800f005625bc04785631a6a21b430185ac8057273c73889e30022003c0068649126e1bcc04784210a4e0194010802b064a1f0c4bc8c2f0a9225b47ce833b1cb62482015c9cb0022003c0068649126e195473889e30de6023c210852700ca3e74490802b123e0cb4063802f8f8600b64d585488057277c016802b039604fc010802b005e0af4122831907ed19564e980648c93008425ec34105c501964e5800d001e00444b3802100ca27dc409864880cf168442a4065804212f419c865513be00841e4808f0ac6019c032800d063a1f7c1d383f31dde068c08b465580420034007801112ce2064324c9c713dd023e010806700ca0044007800d003e023c4ef866912ce206440a89ef12da27dc19e83c90caa3a7c7db81cf0c920fca334c9cb001a0044007801f011e277c334893713a7205c7bb49c7867a0ffa047ce7113c600840158011001e0034017896d1dd6247c19c82bd07fe3e0c12289370dd61c0410e891b0d123edc047863d18720ef41e489c713ee204c4b38f9d198624844e9832d0f860b044bc88e30a523d6261cc00f002200344b6802106723edc015802f057a091410e83ff126e3c044b3881313ee3d8c61c4f01801e0044006896d00420ce415e83f7036e0c74075802b005e091410e8fb7011e18f41ff89371f061bac775891f1f3a330c49089d3065a1f0c0638f009f6f00841e3811306393ed60d481169f671e6c3414fb18e02197a7d7c5a10f8d3eb60f782ec9f57113c7d4c52f0c32159a7d3c113064539ce1608e729f4b0e0c06182ec9f471c647c14fa183860fda7cdc3bd1b553e562978f949f331f5c4b34f97882e1a343564f958c4a15aa7c9c51b0f553e2e41f80449f0303ac1d4831c9ee714bc30c856a9edb167c69a4e9f8042164c74f4f298e0a3ca27b4c5270ad921ee19d810b10f53d6e085858d0cc53bb60e686849ce71f7c47e4e718022003c006896d00420ce43868f829cb7031c48f4e1d83b2074417240218042272a70ccd670ad90b2e165852d11c513ae27585109c1710847b98cf8987330e44084d0181ea39b267fc1b719fd30e63218f8093d714a42ed854693cf161c2ae49c3909626fe44881f29377173c34049b58c5a112c2b349af92ee17c44bf8c49089e33b423c86170a1e19f2239c0c70a4e3d1c17388ab116617c46468472921f031c4878cfc935b14a467e86251a01236e0958d2306211c6e38486bc8e1f0d4438d4021804227bc334c34f07ff1c5c7c1426584ca1e2415086e087cf1dc44294119876e03c418740218042046440989f680430084008800f001a1f644b3416391161ef44718c41042a25e42a482e90d4a1f0a034c385105e2352010c9c30232271c1f38069004226ec4fb8011001e003449b89671f3a2484194881713be058c46089830f861bac1a68f8282c7072c007800d0022))) (q (q (ReplayFast.packedGroup 6 0x5c00989669b2311bc6c7c49b093a136421f4d87835e2ee26aac049049d3476024824c9a270aa45204d0b822615e2520c05f148132be2948cae99230afc64849f38e3a27ca4fec74113f91c56013871499cf00e47a64caf85823cb264bc6f11a9916a616085a899230c9c6734c4d93ca393a5edc75b1e1929f63488d5494f31e24738435b86723e32150c5811dcd079615081e484c714041ad41e383c6098a53ac0b71e5529c6209849694db126c27d849e9237017c00a8013002e246a534c05f1a252996657897494bb117c6834a59816e3ed24bac05f0026005c00a897494a308845ae4a4d80be325a520c0151899234e43b8910901f07a420986c08ff30b1c188409f86620f2418d409d858e25aa040c3af1a8501fe478847880bf017c03f880f0ff229a203fcd0b14f21f4c02f8a79101e29a404f809d00fe02043d88fc90f691e666178be08e37042c19a831e81370064071405f901e29a439d875900be29e203ec591093d017e528805f101e29a44698a7500c71c24601405f80fa294419287e900c6299440a805f14f901f603e8a4d00c629943ef8d8681331c243e3407d91a629d4040807f00fa3aac3cc8a5900c629942f2809b01320dec16087f1131e242c45782e70176031c520871b0a4e29742c9835302911c6e5e781e900c629942f2880f14d21514209871a94ab031c19382e68f33018c532880f14d2234c53a8bdb14aa020403f807d1a3a3aac3888c9114da1e6463087dd0fbe1f6c52e8a61149a29c4227852f0c320b047b24d87902a29f268ec80f1a3935f606f834905f132463cc880f14d21bec65587991afa1b746484d7d901e29a44e2c6fb13891e663cc8a7c9aef0d0c17a47cd86a61f326b1c6f50dc120ae105882a9abb3234097406186a60b8a02fc09d0136018402f8fb707f134ee10c831a9a7300640734d2b8692167406f8de899cb326462b8f36901f018c532880f14f2206453a871719c9203e4078d2a99cb203c53e869d013e02743d9877f19c9342e53a88d380c6234a5c4c01903c22e2267bc2bf062133ae68280ed1041324604f809d0e021eca524c68f03a21aaa522c3c9199d27ee380824c93a7082c4d9c7851921203e0318a65101e361a498c38d0ff5245e15f8dec91f3006c07148ad8b363852407c07f00fa29443cc8a790ffa027404d834f07ee0fe41c684bd07b11e66031881514c91d8e2cf8ede8ca71a24368461581ea26743638e6c8b97093c12681e104110d6e207846c860f18845d083019ace28b20c9c29516fd0246297862519d9018e183806314b2064c53c809f013601fc03e80810b96165c2cc85810b2a29d45208a5d14aa204c53e8a5119d602443e189770be2274c3418a610c2e14bc180430780c629642f987988603027404d806100be345c2b58a4901d60f2460b86528123027c04e891680c7064c53c809100c629f440985cb0b4a29d2168c19b0ad5076e2f4841d0a89018e0c9809f013a018403181db05a229b43c286f50f621f6c3b342d183b60c1c04885cb0b4629543b182d106010c1e0c98a79013e026c2e78fc10d050c0604e809f0f621cec2938cdb0e1a29a2168c0910b96168c52a8763089e076c37585a514ea149c04f809b01321da46c78d470d9e185c4a3894d17521a0c61788a912fe173c2b687c30a8e03ac19280bb027d076e3b180910b96169453a85a314aa149c0c98a79013e027404d87b50f661cec3b487850efe363c5368a71089e1bc46a386cf0c2e251c4a68ba90d0630bc637895312d622a44bf85cf0f321514397872d0ada1f0c2a387f10b62107420a81db06b613bc25680a31a160c0447c82d081230c1c456853b0b96158c2d58719032629e41838a75102629f404f809b1262064c53c830714ea204c53e809d0a76172c45685630b5629446d9877f14e2027c3da873b1b1e1da429389fb0136024403f807d1366020430b86391f82203c53083f506ea1fc44c48e091b210c1e2e588ad0a4e29040c98a79013e027404d807f010218542d0868314aa185c5228a510e2e1ed43d9873b060e29b43cb8ced0ea224545348c990d121bbc67b4307813a027c3d987b50efa37f41834a458c2e149c7e08d391492345c48a8c2f0a8a33f42108a451a3b29a43848d1d0f9134e62938d3914da35846768a69122a1c2461787c919fa358a69cc09f013a1e146be4d378dee1f22498cd770d0518ce41889310c6533a6079862f0ad52dde19c8daa96eb13dc74748ad94ba22b47de8a74926724cc4f548ad832629e43b18b748aa307a45e441939f8e027c04d80990b961a0c30b8d390e7622b453a8b77064a3574520858d0b46166452e8a5514b2149c3ac875314d2064c2a884210de604fc35880eb19d224e25bbc8ad14ea34e439d85cb16ee29a469b8a5d0b02162452c8a5508421bcc3e18979193234ea69bc09f01363f1c34187d3010201f42b18d369a771ac43a9819296ef1d6469c49978df62dda456c7d30b96165c52c858b14ba169452085a114aa34e404f809b1f8e1a0c30b89970ea60c1e534842114fa1cec04f809d14e2064c183868b0d5e1bac37789390f6629b41af85f1115934e604f809b1f8e1a0c2e5807d010234ec53a858b1a7134ee04f809d00fe02043e987b10f6a34ec5348fc98dea1f543cb4d3b810201fc03e8fc70ff61f4c52883951d560e3452682c1013a) (ReplayFast.packedGroup 6 0x1aa435681ed0f861cfc6758976a18f204c8634ed992822e8c478897f0f862c3c5988ed916b943ee1d1808921c2156c14e82ab011a1f7487a8597201943e65b2876b16bd43d63d8849321df136429243a38fca0e8a4becb7115f50e8e3eb83a3035625f21d1d0ef0746173438b90f4a1ef0b042278f8ea1eb1f740d990f5002e1c6421e50f58c6e433a870c0b521c143ce60390f191a21ef2877c2ab053a43ac3d8497d8e3225f2876ca0116d925f621e8441003625f2875c49309b21102872c29d0556439482150e980da01bc1d245738ae611aa78ac1b303563c52873c29d05561ec2872c4d90f61438e5b68b59164a281467a41fba1ae03840fd8070a1c305ec0b050df8e2e433a6a2cb3516c2351458950cfa192433a86ec2c1180d436e34886d0a1b32c7c3488b1ca1af410c86ac33105e9434e56c852715ad432686990c916d1434e4098817169943461a28f54a01b427c80650cf96d62db440c8b4ea19b2ed45004ea39d462d8a865cb530ed62d42864c8151695431e5b189f316a9431636b8b0d089e2cba861c98b16a61a445a850c1966218845a550bf856e0a220aac1550d5142f615f830ca177124485cc4d9087142de26185eca16b2e9c18650b396be176c59d4cab8dfa32aa858c44f0a4e11e4478888aa15f01b403783a6a15b0eac1d68b7ea15708141a182fca1530cb464d50a78c8218f449ac0151269429626c84df0d0d428e15883c507ed27ee15e89fa9723108464c8c2f1a4e2f2c749854d17221512850c3f107ea0cec0e7509f9b3e2bea84ecbe10a8a14a4593504780e2410c823509b83ee3f4a84cc37f0fe132ce2918cb2a12f1c3480c5095859e2202849c6fb212307e45df508f84020bf246cc5770af211a40848e8e877701ec46c83baa11b037c4f34e1b829e386a845c1312025422608590878b1a15e2842c5831ff5420e025824481c715744c680e2a1030ac412250258f26409283fc107064141f63c28c10a0f7031c5698caf15f941e62338040a0ef1bec372507588ce1ba2839c33918c941be11083390e0241ba838c9e30ff541be6c38b76a0db06040e749358026005c49a506b878e293419883c51d1e0c7a834c7870f123a3a833c9ef0ff54196448884aa0c71e144085061866636aa82fc46708d2004c020505d8306073200fc0170026005400f42278452089c2bf505b8f16344a82cc393039d330e3c6878b198513ae23f84eb0905415e1998e4ea0ab01c421b855694cb1b841148a64a0a713ec23550518b32403c2ad504f84520f4418d504d869a072c0a140699ebe35bc64885e50bce178c0f78068a0971bb419487c29f1f149c48443e78ee60f9a774cf8f1dd141263808de0992f1dac3488c96a08f036c17b50458bb6171a821c393072201c2820c0dd00e140fe1998f1ea07b2a141958aba834f1a1c0d3867c9917166c6454ceb858e304c5c58371061e094c675436d86e20db416682cf06fe40ee1be8b8ea07307e435e50378c0a2e3281ac1f705e938b63708e2d0dc9097e12f8014a0670e2c1c48070a0630afc4b5502f8df22992816c4a5172940ae1de831a9ca318946a6405f80be394278fc05f1e3d3d2e02f8f4a99e7017c6794ccb80be332a661c05f19850d8e02f8362844f017c1134a2180be288200ac05f0029004e02f8012802f017c00b4c3980be30e25eac05f17a92f0602f8bc0971b017c5c649f780be27da4f7c05f13dd278e02f89e293bf017c4ef404b80be012a5dcc05f177101c602f8070a05314ac2968ba6a04f1bb40f78bc904ee0b926d2c6ff1b49409622f86e293671e144d986df08be2932811c6890dda1aa2810c05f0b460d2469580df0aba071c17c855b09be0804038400d81be003280fc7d30fae2d0a7e1c68b1f8540761418208a0370cfc71f4ea980be005c754501980be08147a5400d80be3d5417c800d0506062c1d2501781b60d1417b4d8780be0c7c3728d870dc140562bc901381660452808c55b0abe165421d500f80be1804302807091fb017c00a8013002e23f2806cda116d1402e40987d51569402602f84351d361ae435e898d09c60a140384d099a1215ba803c501081e12da5fdc70717f540160888322943b07e450e50038036045a76fc1a91dbd40063448cf89fff06040e64ffd8de6108423c4ffb88ba15da7fcc2b904993fde38c849c9feb1c6451c4d1d8e3234727f9c32b15393fc615e8df49fdf0b1c6c64fed841a07c27f5c1cb0d093fa644f8d049fcf1c643da42af855e1ec27f2c3cd07963aaa7f1c2bb07f13f8616389509fbf017c3d687ab057614845e089e30ff5043e08780829d5b1cec28787aa89f313e47564fdd875e0b1c18a4fdb836206cc18e4fd980be19cc0e48b8d0f613f5e10e8cce9fab242c76b4fd38436092a79bc4211e6d01fe287807f12813f4611486e09f9f0ebc7e6c8e31f97266c4034fc98a0e29327e3c44f0ed624ea7e0c4210a4e1a246768fb712293ef621085270d12113c3778fb7122a251c67687ff0d9d3ede64c8c2f0d521fac2a24fb5889e1cf449d4f8d8b423d961a788549e9b10847a0c44f1e6f1bbc49d4f2d8a4e336a795ca9f058e2a72786c1af07a93b7e05b81609d1f017c0098cc29ba7374c58c85db166d2e4629581ed172139c608485789c9f087418d494b8a4e24243de845308a223044a54e159e822e826f6c05f002a)) (q (ReplayFast.packedGroup 6 0x463e0ce918ea32706e4097519186f60b041b4518f832a04b2263c47f0902131c288518d8c5e201a8c5c5f322c9462625f80709b5b0ea46d65187985636128c2cb11089e2cca8c1c78b0f6146063c58810a25711345d35047868a411a754c0131d5144462938834a21f17d489550fd8b1a3faa50cc3bf143143ae3b58d469f6b163477c45fd96ba29f45b1407f80fe137c2fe870d221d3b665048afe970f36745c34d098cf20fd22fec7170bf9303634480fe8bfb1f742fe48b5808200f42be45fd8bfa01fa13ccd85089e34220d4c1cb1535068612e807082c3444457f407f8e2e0684206807f0fae1f743f087e50b9a006c0bc840b02c2104c867900d09261a0c3408fb50a1e1ea413c83f7035222d438690eb0b321c04192900d0dd6430c76c8c0d0672431c87e87ff175545fe19982f6a20f0af419c83ee9f6b0fd43d4868280ff1f5c3f281a10e32185c3ee87e1219e18d4386863b0c6e005c0b084130e0240343758fd721fa2db45898b3516c228047da844f00fd43f68618fc710262d945af876b21f93efe8838b631f7e2d728becb210a4e2cc28bdcafb22f32bfc40b8af2a2ef03d467b51759a022a128b9c52719d913f627e850b0f6145c65658b2f19222a528b7c78d226945b68a98ac083431f940d0516b95ea1cf457c41a18e2e06828b4d11915a5459e07a8e2ea2cb16647c14fbf961e2c84598876b0d223efa1d1c6350b020e8c49f85010aed068638681a0835306c40d450c1a1822daa0d4c1a90b993a0e7418b24a2c719cc1fa5161831a01c28afc0dd20a1457601e803f0021456e19982f4a2b30ce4009821d06b60ac40819082a2af2cb468b8a9284b70dbc1b5828f04b545563bf8810a2a72af46768ac8a2a320646f6514f889e1a448a6c2c71211271e0c389c6a29722ec4655149a0ca07c28a3c2c7159902ce059803ca28b0ca41968a80a2872ccc5918ab50da62a620afc15f0105450610082f4a27f08ec199831b0466086401f80b3224544f6282893e83431f840d0513b838634d289bc37b06dd44562bd80b31429442e5998b5f19da2c42795cd0d1e5506863eb81a097d70ebc55f41a18e3206825c3ce8f063906863ee81a10cc618d431b863b0c2e058420986eb087613645f5870121863ed480682bd0f621da487e8813218e2c3c5ae8b31170e24e287ecb1116be2ccc21e80ff18ab31544034fb5a21624d43b482b30f612fae31b863b04763a3c10e8ccf2019198e3ee90ce887b2b9c1d78ace8343068426f9114834343f43ee816108261bac86784931dba10ec21e91370b9a01b426c8edf0342198c2cc84950e020af486187b10ed22eac4098b5516c62c3c5988fb516b92eae5738b1116be2da45678b3315320b1c1d780ff06562eac5d0449596d62b448768a9b17460cac5f54493892a124c33e5139958e2b2c51489da8343173433f81a10745198e2c08662a26f3b7421d85cd00da3b7c11d5135856a1ec214ec2a3053a0a22899cac706522ab288ac70d222939e673c8b2aa25f44bc57e513196662ad45678917153144be57d881915e544b60d78e8e9993153c664512b8bf201c2894cb230a4e2cca893cb2115ca2d8c5988b5d1566149c5f0869105823bea5eec81315d22d8454d8ab716262c94063832d17ba42a2892c18903160bea889c08b2225448e19982f882c31c340b0512181ea2a0a855d0432155447e1f18684a23b244c5f0511b866a0be288cc37b1541445e82182f682c31c5c0b0511195fa205457941618fba058488885fd8bfa17cc86751158e3210ea889c08d07b144460b084df221f1c6422041618fc205825eec2c117b94436563832b1521441e4098b6516462ccc5af8b110a4e325a882c4d5081a10e2880c579220a15da87fd04305f543d677d8be0a1cb2b9455982c106d505863868160a1bf02341ea41618fca0582603c76b100d05863eb816092eb160488343a3980e17320b0c71707463c543ee897507b2023415582a702c2437c14e90fb0c6a44043d8849321ea19cc28786170752104c375885d017644341fc837521ca443c87f8fc796aa2d8c5b48b0f16622d7439e8fc6a1ff204c5738b65159e2ad45998b5f16220b1c194876b089e43fc173510f96d6368c606510d864a0d0c1a68c0d22123b64863510996ca2b3c55a8b3316be2a643b589171ada201a6d1cad106522ada606ced921d9301e870855a92eb437c88087dd07463c541e28c0d12ea18dc49a80131bda204c75449758746440486f8c0d078a1f7478a83a908261bac7658edd0b9a052c870885d1b4616644ba82bd0672442434187b102f20f7c3b480b705ee0c7c105910b180e2d5c55a8b6916be2a645888653185642a2603c813218e2b9455989390582304c603510b96b22db459a8b13140a2d84227893aa213136428d8017087525d64ba868302f20f9400987870f6125d63cf851b12e9437e3ee90dea20f15e42bb8e8f220b04442318040a2071a2c57151018e2e43f287fcee1115543f63ee900ca1f719bc3d850f58dfe43d278ac08b1e290586046893f02c2173287ac6e919d7102c235416187460224870855b092a052c14e82a7055602343ee83a908261bac87d83c521ea165c2c087b10b32143c26c867b0876006c1fd840b02c21ba40b2817d21860fe465683251db243b48638ae716ae27c451b8a7716ca2b3c55a8b691532) (ReplayFast.packedGroup 6 0x1c64587844f0fc22d8c7e385fd0e7a1dac20b8947175232644a9899f1f861cbc40381e904da074c1d4830315ca0ebc566833922b208741ad83f7048a04d44db4303946627b41ab838704b22acc453882d0a660b1442f43018582220213cc0b706ea01fc5b4900d219e1c345aa8b5d0d1229cc4f686eb0b621c6458787e116c61cf43b5827903861f945728301164217cc1d18b311f8e361420989470abe254c8708302908f2eec396427980fe2d743f08b630ed61c345aa8b690e7a433c80680b70e322c3c1ba868914e627b437585b104f22b941808b210be60e8c341868116623f1c29085991b0a104c82189470abe254c75b83038e5a12842e643018ed61cf434484211e6e431c226844912722e8c5dd89910e5a1cbc3f882530bd617a44234279871240cc8878de4816f4034867807f16ba1bac05b86170c6a18dc31d8b311d520ad438c8b0f238a113c0258a9706022d8c3b5827901d603d41ad8acc860318ec31b8ea9056a471454b86351662185c1818d2915660fe41fa833907522b3418089169a530ad43c18fd8816f433c05b85f300fe2da4806870d16aa2d7437591ad161e0af48e287e116c61dac3f283a316623f1c6c28413128e157c4a98bbd0942173487091c11d6d02de86786eb0fc202dc30b86351a5102de03f8b5d0fc22d8c3b5870d16aa2da439e8b21201a433c3758719161e0af48e284211e6e012c54b90c71f8e110c49c8941179a2eec6208a11177a082c25090010b9a15fc05b8cbb022a05e46ad50018b9e443c2a691dd018e2aca5d5c0bb1a652e7645c830c86070af425a91d5195a470452681c923ba01c203fc7d710261bac867900d16be1c64588807f0c2e18d431b863b166637b422787e116ca43e46c282791dc22ea40758977133e0d6c3e1880706062b3a03fcb9d201a204c867807f0e1a2d5c38c8b110be62d7c37587e116ca43e43f28bab156a0e8c5998d85175225fc8548a991df3166477c43a38be616042bc868103460e8a5d5cb1116be1a242f986eb2316410c29086830cfa070c1ef858116662eac6c28947193246dc8d18fbf822e08ea5cec813201a433c386807f16ae1c6415e91c515322c445af86890be61bac3f090f90fca2e7455a90a912f225fc64c8ba9236e03fc8d48b32973b43e45b282bd238a2c445af86890be61bac1a18cad23820fc40e483a316662eac6c2915b078a251c0f482011bda32645e480710a3646dc39d84b109c90e8e2f985810746155a03fc7d700fe185c37590cf0c6a2e74694c7191f7d2e76806807f219e18dc409863b1bda0ad459186351666149c3868b5716be1a2430b84b50f063f647bc8ae70e322c4422789090582402c8218cac97232eec49c429d8ec20e5c3fd407f8fae2e443868813219e40345af8b5716461a243f28ae7053a1f845b290f90e322c445ce8d2900da42bc2908bff0d063ed40e183df00962a6403f873b09ae3cdc2e684431dbe15fa03fc3430a421c6458882bd0dd601fc27287b1096212cc689824503d207dc5e589671746261c4bf8acf06561f0a694c4210d1229dc51b89f10dd601c482181c9156a1a0c1608d290a1e42c454c8fb516652e7638c8b11057a2d945738b230e1a2d5c5af8a77146e27c437591c515322e740e480711bba2ad4694cd2921522ed44fe4ddd857a0d0c1f8900109ae17346ee8178a003148403f84e50f62439c2588796973b0af48e28a9915ce29dc51b89f107f232b41928339156a1f0c7958d29018e25e41bb8b9c853b204c3f28ae70e1a2d5c5af8689164629dc51b89f1201a433c5c886eb04d601bc3f08b650e322c44210829d20862ad41608d2915323ed4599835997fe143c858429d96222d9415d826b15ce2c8c5af8a77146e27c48e2804b153234a455a91c123ba0a74105873b14220d648004d298d120b0406390a9065a058c4bc8c9918ae349c734802b1a510a7615d806f23a208048ee829d07b20a2410c826892c3005c4b04f79a0660efc1fa4b918fae1c3438c85cf10261bac867900d13e228dc53b8b5f16ae2c4459185f5221e0af4344842104d61f845b290f91ef2410c55a886715322e444a3897901fe412c5998f5b159d3de658891c500962a644338ab5068608048ee82fd041602ec7bc8a108a83326462b854111c5477e00c80e490cf42a4063886712f147761a182010489471e42091c6a3b30ea41d78afb23b22b328aec3391a76261c8ae51db95ba0b0455551d993c60ce463d474d8d5a13343a64ffd812e024c52d844f090113d62278a2c89db13d42768ffca3af0b7c2a451d5896a47428e7c2b9239d474e1d491d1857a0d0c82183f0896b148425a51cf86860e441f851cd9b6e2bb28e5c54d0a8a0324694438f871e45028e4c2bd0f6113ae4208901008a13aa8e3c045090547161a691c383960fe28e0c1c3195940065af8b1120022c8a8dfc1830d0546f63ba84530d9d46ee3c182b5077e3f641fa44b58eaa01fc3aa84b50bea13928dcc039006e1b528dbc6eb082635ec03f51b588461d1c35451b38fae2d7a8d8c1cb196546be29185890cf946b62f98ecaa357150c17651a98b02155a8d3c459008141ae835831ca07f40fc874915aa34b2b843b58ae2a34703642af51a1903e238a8cfc1030079467606d82fca3371a4c3675199889a29f28cbcaa506522afa8cacbe71a85131e4188903098d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b54367856d01e6064a6aac34d1aa948463b7820f21b5455e8ab8ac882f71f5c0bd520f8f6a37cc29251ff85ce0c04455417ba30e05ec45291fea41b07fc102824f04960ac4115520b84ae21d20ffc1ff1e9529c62218a70a22f445c5924e15818e0c9c70a51179e562c744e88a57142e2a9455f8beb163e445c544837b122e0c9c45c88bb18ae23244b5899d1e4e2f3c8c88531100e074c12a862d0c5e2e02858cb25102a2c620bdd0b102f548261a887c89ed722e448b417b82f62bf23e6c5a50f9905ee0bd8f6b230e481e102834b1e9547b6127824b056608aa7b5cf6b097a461c7d791ed15dd48163ae86b8a3db3cac3e487c7064a16945698aed150a2bac55d8aa1223247b27b5c7dd02c125ce1a989729d23149c3448e909d5b16947184a09858e0dec1938f4682f705ec1a791ff230e22940bd834115a62bdc57a8a09230e1f1a504d1ff02f6481c8c38aef0b4216949028689064a1f747b58a091d5a0d2c7954ead8a4e1a2447188b9128e2e847568abca40f0d3c5764dd1857a093412781e1203a08241fc82851ba1481654082c724093dae7418b13166a2a6c568844f1ed548163448a871516149c748ce911d59480e1938a84a3ff1f748ff520196362ef458f50f1a1e236a28ffc16121630d3c0bd4ead8a4e1a2442f8ba308421bbc60690b10d521da475651fd864e252a0bdd1870f9102d605a817b01c947ee3f08ae2a3f300741044e7795d639dc54251f78d1210848f951f589c6136c3da51f39df615128f8c28505e947be74880fea3db03d423951eb93121fc28f4c2a704553b867708a98a3cf0aac1ec51e58be6165c2ab51e388422c4a6a2c0131a8947861638aba9a4307a46904f6b858e3daa8eac8a91115001621082f705ea02ec0f48004a317078401f51878e2e36e28b2c01b02292fae5f58ad6a2b32cd43b58b2ea27f2c343b58b12a197432c5ac5117963e1dac592510184fa0a0c1fa4913922634ca87acb3310322ca2876cacf10322b12871cae710322b7286fcb4710322d7a869c5210bea2ffa863c52120853d0e07b80c11e854256465836aa1030f2c1e68ea89cd739ac598500b840e1afa800caed154235bc5424ffd8116437a7ecc20122b53f5e0d281af028d3f1e795896a9f7f0d0c88b4fb587960f346f64f5b856e0fba770cb23166633f455a4ddd8f1a0f2c4084db98fba01fa6adca6b1ffa294a6a2c015002e2412688cd1116110c2636a8309110134465a88b1b22e62caa5eecae115b22b548698cec9763022c046878b07aa204254fc1c90d0524b61a683f6914f041401e484586ea0e3417382c115d120f63448bc90e2a1aa22f7c84511c9156654f832d15050e8e141827f04890ab62d1834901b6071c6f44279842e4202130c05d125a17ba0d4c3291a2105e60c0818305ed01fe3eb90cf00fe1c645898b6d02f2185c3868b5916d62d8437586350c6e18ec59a89351f822c941308ae904f20ab43e183250ab22adc6d183a30352428a2acc5f30c6e18ec49a916515360cac5688495878a3f5a156c5f30c6e18ec49a82b30e322c4c5b08635166a113c30b86890dd625e44bb8c9918ae17c477091b719da15bc3b487bb01d612541ad8ab71b460dec1d182e7153602ec2cc904c84c301fc0bc86370c7624d4159871916d618d430b870d16b22d8434486eb04f20efc13087c3064a0fdc1f881cb070e2a6c1968ab684c30efc5898b61166a113c4fa8a7b12fe25dc5d485f11dc23514769856f0ed2082c07582ad002209845688b670eda2ec224acb3522ca155c54d804b21f603d439d8ad1066612520bcc7d702f112d63fd83f9038a27ba0bcc179219d0d661c8914082f305e403f87e515d22db413c870d16b22dac2f991ad16260d6455b83a31df22a6a1d1c2c106f617cc5b08689147627d453d86eb065a1f0c4bc8c9918ae238c8db8d3f204e3c9c6418bcf05ce34140f680bb10421564298858116690d6615e91ad0be62db45ac86eb23160d0c54d804b06b2410c3f08521140a0e8c34181c307be12543e1832b15a23efc00d913e892b2d84344897912fe32645d486ab1b7235121acd18b15360d0c15e85f30dd6470465683f103920d645d1897f0f860cac56883c522820bdc49a807121c212c42e6435996b22d8434486eb0fc20bd4502883c82f3433c453807f164a1f945748b6d04f21c345ac8b610d122dac3758719162610840bc8ab7058212547da8359166912565748ab706f62f720bcc07f164a1c345ac8279114e1c64589842116d61bac1a18d5b174625fc3e18ddd208612d4290868317fe072c0e183df092a261c0bc8ccf20ae12c45204ddd84f20af403f8b6b195a47140e48a9b06562b443f08ddd1ccf01c410090d69ab72c945ac87191626108437587e121d9229e03f8b250fca2ba43868b5916c21a245b585cf114e2adc1608719162610844338a9b1ab6433c5ac8b610dd63d6c3f08ad121da2ed48254d5b964a2cd474190f4914f229c86749b79caa425441048a780fe2c9413c870d16b22d8434486eb0bf217d4887904305761c648e08343195a08048e28b130cee0bf421080bb01ca1f8424a90e3003245648808e828bfb461c85443038842219a13ccaff00ff1f5c03f413587523f3205bc1b31ccd01fe386807f16aa2d7434486eb219e40345b480b704f2185c31a86370c762cc4754828b056a) (q (ReplayFast.packedGroup 6 0x12c124496592ca1de2930c1fd0d75497e37686f1161145468a88960a4bb0ae412782850f5d496e1a49018a4b3308c2414c09837e302292bcb6316aa1cf45b45255843e358a929c21f0dc5494620786dea2432b648908ab88f231e44732524f84420d04926cd871b5545d68ba8aec8f271e4c23286dea497089400a52498ce63de2923c5070a161b7a14fc29f05361b82922cb35156e2b4448b8a9aa4532c949148b348dbb1b743d75243a47229345dc86e0a48300fc02086e4a47f005c91ec015244d48ee55682bf158d48e63728d130dbd140628285010dbd275e22789d6a27f44fc58552378e2e1f3291ac6910e5d45d65779175157548ce6e58bd490ab1c5c42a87cd009509fe13f87b4a4630a14104522f8096093a52ac2bf14a9374615a83c51ba148b64f48a2f14de2e52915c9e1144e299c5ca5227808200f42bf5223956a2b3c15f8ab5159e2a6490fc3271add481e15991fb843a09328b8cb5f16ae1a248b8417b8fca05ea8d9c73d1561466e0898e8ea2e31bbc5e54e779cee2bd2893c20b03d2092288bc3531d8d434e44681f281d306240744faf86823052764c0c711b5393e10186ba9897042c625444189c211026e8c3f707e2060c0e74dcd9df633ea034c2bf0a4e345c48a8c5700d1199629386649a231d6c6d74c9180d6081c4ef4c6d8a3e126247ec451233517be02385ef084921863848ec08cc70afc4444659807200d401b8f508c7317ac69940cb8e12481a055c861019501fe39d87ac80cb02ac0328b2116ba2b94331863b0c6e18e4754807f0cb223f4344869116aa2d8c5e3c2b50ea21e0c3d648fd8c7201fc1608b3116ba39ac4aa898f0fae18e45b5863b0c6e3aa430b8b6906f6149c706891522e62c3c4cd8947051628cc53989ed056a148c6d987b50ed21e0c39d880716c61fc439783af0bd217ac1298257109e387c44e845304221b62331c0650cc5196657d80658156019432c88fd15c21a448fd48fd8c7218dc31d861711fa1f5c6368b5f06f6246c5968b1d0c2e2f1c15a8a9319222b2419e8e39078a430c69483f698db1f5c16986911f5e3e345e38dcd00960b4c6e848fd95ee1a44764465980ca196457b91b3163a2cb42938ae105822204455888b18820dec5e38f8d15262c2c06386d305ce10841928c1516a1196605580650c6e18ec30b865915a62b5c47e8ad905a63e3456a844f1f1e3cac19e83c51c9d19663eb82c10156019431c861705a619647d78c6d1666149c44588a922e63e345884c6d8c72185c16986591f5e2f1c38b837b05823e348698d11166a2a2c5958e390fc22b048ac83af18da2952688c52711162424454844f1a2239b45438e3901ea2af2869c04b05a61a7442a4faf96462c547d78b1b1c721c243f08ead222d3ebe7c68bc70d3a012c6e8c71710ab0d3c6e88c928cb32bb457786590a4e0b0444588a922e62bd43848faf15d5196632c8afd1f82434a32ccafd0a4e0b041bd8fc1110222ac5758a850b42031c173832510a9019605580650fae19645a38b5f0fba20545b046598d121f7489387d722e21c2432c517196ae2d6440a8b449b9b38e43f08b6506f645c232cc34f057a37d432c81b31b9947f63d98d979b2e1eb2032c065168e1f745b087d7102a2d7a032c0ab224e1f5c0328ae715ba1f7440a8ae880cb01941a887dd057a1c5c6fa86590366488a032c7d70c2e1f7490f91fd244e38e416086170a4e01945118a63151e2d345a280c71c1a0dec3de8881122a08544838e6d05d61b4c67e80ef0bd61c52032c2c10c2e48ac7c7844f00ca2c42915c527058217944408815120e48a667e8a9aa3fb47f4913cb351652205459951fda3fa2a3c5a68ac506f632428fec2c1244e27c453b8a3716da2a6421e91fd159d489e29382c111c6205448a92259536345c568521fa1622c8a492c013002e0054492518786a63052893c7dd0fae0582887ce931079434e6ff8aea938714c42288908815705ec5ae92270fae05ec0558b68824f0adc1018d5481571f84912921f02f62c8457282c11662149c4718915111225543de88d1110222ac483812716aa2d745198a7313da2d8c3ee8b6b0ed6443c4e18a97039646c43418b0f21a6146c2279173136a15b4401862f21ba46440a580ab04ae09542e6885709720fec41349c386f60b040638cfd05d61fac2f485eb0e5e09b412b89c2a21f489490f817b16422cc48c382d30b9e17e48878cfd17aa0aec54b8df30f5a072c3cb91270556104c1fa82830d81049e90f922502f62b948c387d7024d064e4ab885e824f0b045ae8b6906f62c84598852711c6245442f8ba9110221bc45589071d222c3c8d88523152e031c3698cfd05ce0bac21185cf0bd60c940f486a503260af434180ef049e06dc02181269be3168c2918df0a44f1a4474b522582f6198e3eb8662993f147c64f5223837e0fda910c0c90a8d487e0bd8afa9f831bbc7e04e15857e385280bc393202d30363778c0ca08b14a482250b5861e03e407b90b480d30c9c0344e218ee23882849c01d212526ce37f89b2a3bb0adc8ee521d8ec23c1289bc2c1226d486e19c90a2a4331bb43e14e538b1a394a90bc63f21114856169897ca4270cc465845738a0e15ca853c63f214d04e62608138939710344e5405f850e017a0c9cc0514e628cc4f681e903da07bc4248d05057a20846aa8451152e) (ReplayFast.packedGroup 6 0x1c208ad013022a156c00d860b087531b660e8afe847f08fc3e44c4f8eb22eca604c449089a2e021fec3fd08a92fbe6e98b41169a17445914a3586520afc45ac6f31e0120a634c88e28dbb25a442b465f8e0a493a28fcd210a9112e6243843908d6154c7ab448d881e10fe28084b883ff197c4cb83c71771040603883631b5d0346024834d25e60af44fd8d55148206fc068828307f10346024803f057a0d344fd8d55043603440df807125620fe40d78187027d0346036806f0a3e08242198bd50dba126201fc34d0092040445a81ff0e0e4bcc84d843f00e20af44fd8d55091a29040df813f01a200fc22d918a891b147c96b878725d107fe2138395116a07fc2ce85a3069a0af438c87d713de12d46f084db0c1d122e15e8d1c884f07fc2d185a70202109c246848b057a433c60b8d570935109e21380d1116a0d340248719057a09346aa81e1007d109e45a8829084e0d3402492e10e320af428992dd093122d6080834d01b607146e04829820201241a681bf027e022438c82bd1aaa126c17983c71811126e1a692a0884f0d34024842701a2004c97082b10e320934689851f25d5109e38c8049069a28d401fc34d00924994038834d00920af428f8d1d0932109c01f41ff82020d34024814503fe37ec06881bf10522fbc51a88b5189e126c6278bef020237ec0df8049069a051406f870725864bcc00b8d8e89371c647bb849b09b249940384c4f8e3204046fd8049069a051406881ff10522fbc0df8a35116a010422d801706b63ddc8f682010a3e01c245ac57d08b222d25f7c10100920d340a280d10e320d3402482bd0a3209346aa849d03c2115c01f482980923fd40808dfb037e01241a6814501a232d46a58a35234e01240808dfb037e32d44144a3583ee09e400a48298af6352a21fc201056e1c646aa41ff869a036c0e28de88267477403841018e320402081c5290a4e2c9a080c10102660d3402481030116042408381bf241a34ac0ff801d1b2107fe099834d020606fc6f48101020e01240d791ed05e631d2081c10102660d3402481ff25c610fc747845d08ae4b7c00c810304562fba21fc13325c604041a680490562355412681f7043a4b6c08284590aea489a0ffc10102660d3402480df01a2036c09881ff016610fc24d845708b23a3c08e82b123f507fe00e81f703fe313c00a92df08ba363a21fc0b3084e410c03882b725cd0406099834d00921c1c97981011d1e117c971849d01a213fc32f882902390406383834d0092426c0998101035e06fc0418de908b6036c24e849b09b2410c7ad807082670d340248c730e0e426c099808b25e2410c51a8c6c826701241a68c730e0e4bcc09985910b3a3a3c22f92f5208610fc97782fc887f1c1c9798e8f08be4bb466a811d003610fc6d852f598e61c1c0248a3525ad4bce10f82b1049931b6080808308b631b2978c13318e61c1c1a68049213604dc17e92e51d1e04040d7808307de116c977c22d0dc94b5e22f8513093128d60998c730e0e0d34024909b084e138401e92d7057a41a451a52eda15610cc61a52eb89324ba627087ae98e704dc1a68049057a1c6468e8d5503c24b9c82181f725d200f421380490e32147c6398498a5d30d3402481030e32147c63981f70932138415e87af049a0aa411552e7a5ca09341f7831904554b9604680890562093452683eea5c70d340248de9093a126c0e284d925c3410c847807098e70d3402492e1020a117422c8109007a31cc74752e1869a012415e824d1aaa078496d8d9d02060874747845725bd4b6e115808d01124b6a96fc03d023a07dc10c824aa5bb13843da52db88de006c08e52d9835e0f6296bc101037e370296acdab0442361a969c5a30b32478a968c4ff0a161a12967c0a702e22e3a966c6b91be61ed42488e40a59714a45a152c98af2042491f52c78e2a1522496c3a9039624b2962c44304161b62961c6fb24b5478e59291e316b14b0694d8b20a57f2aec57a8a85058e4aa295ecbc915e94aee140828707e94a4e7478a4125254ae637d8f3a973b25ac5ce52b781ea0c44364856ca56b1d0c3a2884a925f005c0098015125d24a6494830ca5671a2c57a52b1837e24b2957d0f516614ab644489550e594aae3828d4ea5532bbc57c8ba10d163d22953c8a90ad94a963ae87aea547086c83e523f802648fa950cd1d1aaa0784115529f9042209c682887d04a60ddc0ab836ea51b4a3457c4e079c0e055a94ec2211ac53da601c80351ed2286a94dcb0f08422d525c1cb1917062d127cdc7511f351de64b18778a4eb49d457b529993be4a5e1018070a52b1a2c484529386163aaa07dc03501f54a461f883f72066410c143928f83060e9a946c69125172b4c1808aa0a5132d1c3788b06a50f497c58592858de62d42941c945152d4a06598914d159949fe3839252a4fb1bb4124824f04160c943688c2b9856486293dcb4510322d5a09dc3f502760fc293cc92107e9409611090249e4716747915277867e012490352758dda2bd2939c0491eed07d60fa824904960adc1aa527196ae23fc5af517796662a6455a8acf065a45da81cc71320713fce8a28ff314fd49be1018246a40b1be49024dfb869a37ea936cb650d162d5a935c45b08210a6614c81e293871a4c4e152698e761ce2933c7bb06d5378e15b8de2a4cb0ae4100824ea4c7))) (q (q (ReplayFast.packedGroup 6 0x396a156cda1055a1f5c578502195761efc3ee87d30fbe1f6c578912f15a62be42d18523058e3e0c02490210e32127c5768d9108263e6629491f29ce725dc5c58abb0fbe2b4c16387db15f21f4c57e89791c9231bc6178b71149e283c4e48aed1b2214a44f5854503b6238c4b584130d322bdc3c286f50dc21ae4105873b17aa0c443f88165014640ea156d1791b423fdc57685290559318e2c68c62855b2aec3ec8ad3058e1f5457c8aff16e20d247c188810f7a25dc4608d8f1c5e082c0758e5b15d6012438c85a3055a49940a2824b13de2f0417987fa9cb71f0c6cfc6eb1f312dc655d87bf207a2dc490a8e5b1b421f5c3ec8af11b3e2b4c76c8aeb058e39ca7ccc6f324b62bd2739c7d515f23e0c3ec8ad3064a293c4e491790f823fdc5768f991ce53fde06f85991dcd3e662948e01000a108442f88890e7e1d041ba91f31746232c1b485dd1796074c8a44d9f95e2396c57f8abb16e240f419280491b3e2bf43ea87d915f22b4c76c8f83058e45e438c85a320420ab4291926515da27bc5e085290f5619f444487690c2e493a6cfce5b1b3d3cbe4548f949cb71f0481e8b7115761f6c57c8f830fbe2b4c16387d315fa0c947978e5b1d553e0e348868b15ee4b0c57a4f2f8f7e44ba72dd03d0b1a396a755c7db15f21f745788aef0a5e220449c89071d520be46be80bb13d62bb2754c1e9040a3f0c57a4e5b95762dc481e832515a60b1c0068aed1b421f7431f87db15e215dc2bc8af91b2214a422181050212396c57b92510d2225ac4a386d51986082c4088f0d0566347457591f71ce72bd4386925a9cb718fc9254e518c8218f46a9ca79002900367c1908d09be00326a2c7bf1a8a2be43ea900c9a8b2bfc6a2881315f9351634886f115fe2aec52789c90fb23b643ac8055154242a44bf8977175246647974b7b95d61f645698abb058e40f454287d315fe1f5c57887d515f2293c4e48b7b15ee34b484b8af49a5b1bc4348921912f225fc4bb88e31c922ea45c58537142229f408c912a96f71f4c8bc8aeb00961f645698abb058e40f43eb8af10faa2be4380901924ca2bd45e0868b0de61f0c4bc897711c62e2c294852f1b1e2bb4577820b05421604370824d01c21e8c0d34a6995fe1f745784a618a5e14a4577858315d929061e883d3204a005250ad29d143a08844cb8bb9035e0c7a4b7c64f0c9a00524b3c035006e33dc5034935869a2f5a492c15304b5247e29791ee923714a472849058c4a43aa24cca55157501061e98014807713842ab402188422a1a00fc3010de62f9200bc68916f500565348013802625849758ea9002a205c49a401580264bac75487d322a1004e00b80150026008400f803b214e489a01dc0170076008400f8013247900ee010801f008224949758ea91f32246c37882bd002e0054009803b148212646a2870d049a0c943e1897918ae4bb44b7858114291266010801f0c6a29843fe8f991236010449292eb1d52005c00a8013093216342c08671123e25bc2108529005a3aac9498cad1aa62fd224cc021003e005c00a8013142900b685480c70059010600a80170026010401d8589027f148c7fb402192ce24d43ee8a610a5e3a3c52080211cb64bac7548017002a004c01d82bd09321c64380870d124a246c482844f1ce63aac1a18245027e247c1958d151a5a486209fc34303964714179813e9ce71264380891b002e0054009870d120a1a249758ea90dd6259c49a87dd14c214bc7478a410042396c739832912a1126615e8967126a1f74530852f1d1e29040108e5b25d63aa400a80170026010401d824d04920d0c1a68eab123e03d424c89251bda246c3c286e28933148c24c87b50d6e48c26f6c8351a5a42a24b3c7fd002e00540098ded25de259c3ea8f990f2e4bc615e87191b654bbe97588131d5137b67cc8dec8cd31c043344f99802a005c009804114821c043724ded924a4bac754891b1f3229842978625192e24bc3ea88131bd94bb600b8015002600ec520824d04920c941a18339069a07a47558e5b123e0afc6b74f99a5d63aa400b80150026204c7cc40b1858214bc0a980ef017a3c9c05888b2a5d729a400a8017002600ec5208c5b8e2e316a974c59b1ec94b9e298869711c54b8e60e8afca5bf1624230857ca5bb062c30952db89b2137c34152d78b323a62950c9ef01c20a82928c6eb15ee1bb480c8af4a4971c043c286df08d24906233857920d30424082924b0079365e695829f0f12365a2bac575036248e2802c0c50a8d325664a8dc9021241a26d3c7bb065a0b9a50ec99708ce088437d8f85253a40149208da7143a466a927c99d100d48367bb808b147247ee33e868523db06140e651a789521db43964f2f857e2e2c44081a9061a14dc29a8f2e871f0d0c1c7518b94be1f7453d514184aa0da23ccc79912293e7692885011f39426e5948b330baa2c9a7fac01d1c590c1e692832515e62a1476c8ad315762bfc57792bf058e33c422183069eb72ca42938b189df71a2c77d4e839d061f740814daf95a62bbc29392be820736bc0818b149db33b645694dd394522b3a502ca0516d9370659c8b410e7a2cf24ccc999164d36d64f585491b632c442108b569b5f040c6da4d9195fa176c5764d8f9db2350a695c29f19893486469812e996b18fc33e4c75843a291208ac57b0aee06c408a4c73a282) (ReplayFast.packedGroup 6 0x2a8455d82bf16e2126462b88e30a522bb430182a10176037417389ef1c751266125810522f216346d087d515f21f6476c8ad315fe2dc455d88b9133638bc07585790c2e190431e8807002a1dac53c8af683cf04146d087d515f245e43ec8ed915a62bfc12582ad15422aec15f8b7109322bbc2c685731172079c62c8e2e8ae71d643eb8af10faa2be462b857315ee25ac2948aed0c060a846e387fa8ae7315c61787590fae2bc437a8e610d7207a420982e505d20dd405d87fb0542173c76b8aec89331d643eb8af10faa2be457f8abb057e293c50789c90a5e18940f38c5711c239244b588e315ee1a6473081e905ca0dd41bb87fb0b9e17042e184a51c35079e57f8abb1172266c6c7880704161da43b58d6315ed041612582ad15422aec15f8b710f7e293c50789c90fba1f4c3ef87db15e22bf48978ad315f244640828aef0a5e079c32286431aa62bdc4b5928d12f222ac5e781e909322bd42b98f450f861bc4575813f8b46012409f45739b2a1af224cd04b1541079e3ee8af11392283c5278abb16e20ab4550824b0fa62bf43df912f0fbe2b4c3ed8af922320414577852f057e2ec42b988110752079c57b84990d162bd437a8d631c4e490c10581c11a8632cc45c8ceb18ae3c6435e44998fbe2b4c15f88e31172350c105907c83cf2aec1568aa1057e092c3df87d3225e1f6c57c89c9141e293c5b887dd15e22bf43ef8ad3223204145778bb10ae620441d484990a5e1a444b5928d173a1ef445c89151156082c46881a9179e0b9c86e8369014603e40f480bb029609440f380b912da0fec5fe8ba68ae71f74578852f0ed21e143c68af7002a1a440e08cb315d61bc48f744998f7e1f4c3ef8bb10fba2bc44e48a0f149e2aec5b882ad1542092c57e912f15a61f6c57c9119020a2bbc29782bf01d612643c2878d15ee00544b581c1122a32cc41a8aea893303ac3ee8af11392283c5278abb16e20ab4550824b0fa62bf43df912f0fbe2b4c3ed8af922320414577852f057e20441d48f0d03520a9c45c896b11c62bdc3458d6315e9041615f858d0c7e15e407581050212330c40883a9035222e46378c57119239245e790dd06d2054c0a781d304da209c70d92b50bbe1fc2125c2ad15422dc43df8a8504961f743e987df15e22bf48978ad3093216a457685730c7e30942c08bb10aee038c380889681c711b4652801b01c5225e3ef87850dc220441538f0c8ae72a1424c8aeb04961f7c56987dd15e21f6c1568aa115760afc5b88aef1ce603d42978ded15ea2bdc37a87850dc21b7c10584431c320c4224cc24b0fbe2b4c3df87d3225e2bf43ee8af10fb62a141568aa116e22aec2d48aed0b2a0d547398af50e1640221aac5230ae5092e55d82ad15422a1457f8da122f21f6476c87d715e2245c57787d515f22b4c15f8b711d5638bc075824b0b1215e42bd86170886118457b876b100e26744cd89491cb629f2125cda10fae2bc43ea8af915fe2a1455d82ad15420afc5b88a4f13922bac1258af71a8a34b457a424b80962bac5428abb16e236848bc87d915a62bfc1568aa1057e3b643eb8af1122e2bbc7558e2f01da03ac6c7820b0faa2be43df8355149e283c4e486c304961f0c4bc8977185e315c724835f19063aa40e88823105a225c4498ddf15da12640638529258e0ddc0f94ddf857e16042bc8617100e377c1094ea99d522a82125c7d90dd61bcc37086e51f0a2bd43c48467002a092c3ac86b90c82080c2bc8bc109720e7c3fd4eab950a2a8445c88c118ae260c3e18e5b15d642a43798af715ea1d6473081e91d53400417480bb0541396e3eb8af10faa2be46b38af70dda25ac57a85291dc62bb26b3ca7913a72fec5c2821b1995245e07a89d3122d298607a8ba113a7359c7ca41cd82f207322b9c63f1cb632d4342808923d90ab62b982ad150a2dc455d87bf14c21f743e987df0fb62bc48978ad315f21c6429182c71aae396c57780f50a5e39cc57a82050d7a104c21a8aed1b2215148f989070d222e2c57b89d3062139ce3ee8af115de14bc1638af90d162dec4a283a911c6185c40889790f0a486457b4e5b8a461f7c2c4863f1762367e2bc868503460052530c573055a2a145b88abb22f236843eb87d90a461f5468d8af115a63b6457c8af5058e1a2c5308b7b1b3e2bb429488e3117225e46c7921904162fec57b4d9f8c060a8407081a696f72bbc29792a894c3162453092a88ae70ab45b88abb15d615cc8bc8da10fae1f643ea8af115a62be41638b7b1a362bd434586f30f8625e447185290a5e2bb4577860325420a8417887fa9a371d6402a45738f7e1f4c2b9912e9253082c6b1457395d615cc37586f30de22bd457b8f3b040a30d44ef90190f0a41f43ad9125046a1b7c3d9840b20a610e40708f568ae72aec3ef8ad3058e1f4c57e87db15f21f745788aeb16e21f0c4bc897f12ee32645d48b8b1d52367c57685730f6e14bc57785810c7e30942bb80eb08860c44187820b075241f44088d1b15ed15ce3ef8ad3058e1f6c57c88e312d61a2c57b8af50e021e149518c35085e32444ef89290dbe25b480780d70752156c2b988109b3f25e455d87df15a60b1c3ed8af90fba2bc429d85291ce64acc47142ad96e22aec3df82ad0fba1f4c3ef87db20422bc457e912f15a62be457582c706923e0c6cf8eab0b1a003457685291f3e)) (q (ReplayFast.packedGroup 6 0x582018cc1d0fba05ec018870500c222940b04031a58605ec38287dd0fca00c40258daf068208847948cd31fea09f41044daf95423b645768abb240636ba018c17b0fba01840188160a5971b8411a87b2a5874aac0bd492187f20fc40d2892086a70d4c69252bf88da13ec04591faa0f72bb45428aa120f62bc295ad20315414ace0d7857ca553086c5fd502d895240b2030c71700c14a9e160888a9e9f113c7a78ceca54718945785293a3ee2a8a33bc6771fc54a3630389e2a4b72cec2948b1ca4a314a4580524d951214a454650139dee143277dc5770af604540d88c31a02615725f5cac10a5e2b0a5bdcb350a5e2d0a4ebcbeb1649163e86188e2892314bc4eb406189221f4c3eb87d90faa1f243e3832500c216142cf8c31097a364c55d8ed91e562bd45428b7b15e10646577852f15e101860308d930f8e163c2c581910faa1f643eb8491186212f47958af51df62a245468a95151e0084294868b0ba247ca77dd19515ea2a847958af315f22bb45788efb1c65163e3eb81030f920c943ea87d90fa6124461884bd24990cde5d18bca83231f1c3e483250faa1f643eb87d30922163c0818191066e0d1c92641918fb21f5c3e984911ece1f1c2c78c31097a0642927c08b01121e5a05cc0b90105493676c92bf15a53a367468aac83232a840c88afea4970f341fa410d95d20b0455b403d821a00f28cacaed0a522bc286cd2cb164942ee1d78c06892312443848759047e1aea248c7590e121f543da87ad092202243c482ab05521f5c35c86bb19a2104c0f487d91a361f243e38325259a22942cb85a50cea040c85d87fb00360dd44f1811706463cac55082e5115622cc4408c4121b215240638a8489231d643848df30f5a1ed43ea86b90fa6346c3e3879709224b342cb867523290a6e154829b0f5949061e680149ba302246e84d118e16344291ec4e3050a2e345ea8766a4730ad41e583f6a44f1fec1ee84fca43f220449c890717960b842a44fe38fee3f8c5e0501783960d141ca83f9202e0aec4f78bc1233148260e585a30d0d47b634a88e303b21b52010c0211511470630187faa33b0d248ce51a386e245e42e35199872a1fea8cacdfd0e121f243ac86b90d761f643fd839f0872102c11790768e9f257c3a750b9890a42e28c6c643231938a63a88e28a22f1c1488b518d8c8a00528bcc8df119d2f46235905317a11d8e1a98762a2a3141c0d88014a297449419c8afea2574a9c445512584421c049264d8784421c041998d8720c141fe19f907ea233165c3e349cb865a0c9c5b584bd15a10a663d587ad0a36272c14c87388f071e043c18014a21f16542c48e828833208c20c8848a1d7173c54f4f49858e3d246a1508b966e20545a1507983660052718c59f1c610f5e045808d07ad415616391f6a0772bbc5508abb1ebe2a1281cc6911691409664c8c2f221d3d765558b291eba2a3a06bc0d70105408615f921e9dff3bfc736417982f2073a723c6931c8d3efe1e683cb00293e7e1ef905c9f0710d481c4f6f88b63d1621484969e1b119c776c5770c7a3aae2bd85750aed3aa680790549ce70384302855a9cb7491c91c4d038df64062658cb070c3a2c4a616c9eb0bb6340a5cdc3c10029035606a839506860af44f78cad030a12d2072c0710c1e0adc8e240d586860354042839506860bdc07281791959035665880d513dd16be54d832b15a116b62bf857908c216ba269c1b31735021604384e109c6468c1a18085043607dc232c70118590216042808709c2135c1a1808324d6134c06f82f300961c047b7408586860bdc17a80d903ee020c38084648107020c042446586860bd40fb82f701b23d5404384e109c6135c93584110aae012c232907925e616b400a4c73910606e22d6c3431a4a47042d64087868628c48218c72810b021c042801489a70d0c17b8fbf00be13842af41e58efa01bc3aa87af09a6079271dd14b06d107963f181e50e7138663aa85210f5523be3be87010dc21f5480690cf0efa4bc45898b6b0e023d8c3a88b590de62e340e482bd0f66146c6e78d8f16da082c10f80151bbe2ba470c8d8f0efa1c047b18b8d0726368c55b818700be086c3a8901d057a373c0e487b30a36087c00a8ddf15d2082c9788b1316b21bcc56886df08861f845a188ef126a2a6c2d48b251eae33ac2af48ef96260ea41ed81b31a86093c34088bd0086012c96988ee9c332b4415e91c107ea368c1d491949bbf40cc1e083f483cb079478e4da18396168c6fd4d8f84421c0478e4d7f8dfa48226a2c5a518bd2e667418b3524522e649124d2d964a176c5a14cc39642176c59f4b9d8f122e7262cc6830d02148c2d54b9d8f0e0052183ceb1231a2dfa0c8c7fd1db234343df8d7f15ea2bbc57683071576480c0c88a0f149e2bdc344894a860f1ff408186fd060d193e326864f08c249fc00a4b71866a38fa4b6d12f0fa645ea48bccb5184a18fc30281131dd9225e2ab855b0862038403846e98b02309431f86810346422a2b9cc27248215da24cc7851b910ab631f88108497160431f85771b0620420f3c73b00a904165b88abb055a2a8415f810515fe36843ec87d50fae2b4c76c8af915e2079c57a868b04962bbc297862511c622e44cd8d8f100e082c3b4876b15ee1ba4221914c849704146d087d515f2079c57a868b0fae2bc48bc824b055a) (ReplayFast.packedGroup 6 0x4ecc51f87051d5a293a9d9c53b02f64ec6779865f148d4ebe2ed93ad9026462a74ec6a31d394eae6178545102614a48c553a9886a16542ae44038fba287a200c40108054e9e26684cb0fe14e9615a81cb23860fdc02f90e6a74710a447c855ca7431c046dc539f81762112347c68f273b0b34440539b912607ca951c283030e01c28bacaef254645d29cccb3d0bb62c7a28ec51d0866127a7aecf5d163107f60fe8070a72b14849ca53978386377a9cac601034d03ce07980ef1701418652090608f331e647625393818e33fa327c64f1b014e46294896aa71f02ec67f451f993230bc28f86aca71b03742b04ef386f62952534c7bf0dda15564778b60873b042c6858e4d06b618f400a439b8c32188453442fb889e2baa103c2fb18720e6c10342fb85f60d8c070839d1de50bee17d82050d7d0bee21b8cf30ff5081e61c820705f630e4103860d06c6155435f538b91f2026c88a538980e2403c33e84d90aad44b6155912c9b3f18fc3c6878b0f3e367a9c3c52f1f710b8e1718c50a70b070c00a53838fe216d43964e2b8dee1e1483e8e2b045e33ac35e4c438d12108462192a6a7031f4c567537f81962a829bec7db0b1d4dee60e8aeaa6f31f6c86142e38fbe0b8a9bbcaaf16764dd658e85a915254dbe1638e00a6c32d4c6e08f2ca41b2a340638b1685c7165c2d282e28f8b37042ed8f2c85c71f7417183250f8a018460e8d4f20f5090e121920ca6b314bc31380f30ad53d1622c8f44a6a318f48424d0b8c82342a9a0c6d5052a1b3a7aac3351ea945ae036852109be069a6e0cdc122d54cf606981449e4711642148f229aeb164402492771aea06fc7258a3900294cee39d9339857a3f9a99ad00f1d953f9e2918fe6a367403c77c4dc18fd2307492b8813140a1f746e0934126b2430c39d82bd23660f2c8b78ddd0a42185c31f86731ef24cf490d893526c214bc6e98945266946ce39d87e9183a495c9a08813140a0af49b8936f23661f746e093592186463400a81c3079a4ac41fb83250672374c15f93510a464ce43258f010f864cec4bc88e30a5e4cf49b9c58101c615da9a8d36f23661fa415e8c1d24ae4d0439d8813140a4dc400a81c3079a0fdc19c8dd3057e0c948c687dd1b824d6486193510d0a1f0c4bc8f0111c64cec297858126794dbe3f48c1d24ae204c50293410e760af49b783cb079a00549b8c51b23054dbe15e8bf523a2070c290916f2306005282dc343057a0f2424a8ce126620c6c0e1905aa6db14bc4a8536b8fbe4c52033c33d00cd4da615f876514a94d9e3f29314a6b31fa49b3935924ad4d9e8b587e926d21e149b347a383861e8c2908dde8c8b19149a653698e021cec7b1536790262812234cb9d0dbe11a46a953658a3200529b1c44b01f245029b0cae30e7a2b7a9afc5db0cc94d7631e864100294a163c38a5c998f331c33e464ba4be4a12323c64b0c8e00529adc7ad1be61e5a9accc1d22d54d5e7d5896b12294d56440890713d5019e0338854a6a7165c64953518dd637829a7c2bb201d3e4e5ce8f9310514d361e69062a69718f43208829973a005415a87ac85930b244145343867e4d0a9a4c57b0aee042472d534789b61492834c46708d241a29a2cb9d0f5d4d0e0858c64a68349ec40c873d16914cfe2d18d34a67b2cbc39e8b2aa6772c7c39e8b1aa6732c3439e8b08a66f0f141e38014a36746cc5565335952a1cf45485333a0860fcc1f881c9057601c2998d18d10214cbe37f85190f554cb62c084690aed492e0e1924aa38f3fac8b7918c9d130ae47f344c980b6133c2648e89238d4cae37d8db8a65316345bc53278eea30a2992c7011ec54c8e2e78d34a643072c49a531f8e92212a98ec34114294c6e0d7801898bf165c62f48d38a92234c09553198b16026298bc59701314c5660e8ad2a627241c2a35311857e47da987cad51f562b622a0c1ed0a823cc2986c1cb06760fda985c7191aad4c2638d9089043a332a82cc2bd0792305c9828bf503464162983c3c9079a1604342911f1fd640541ef82f6a60b0f24981c33907e14c0615e85230e324bc43da87530eb21d844f789f700272a7c0e4850b016e0fd41558012a5fb4bf435d52ff990a1d644f18e6125fb1fec1018bc0a5f71bec0ff8b768a831edc3dd8540913b22741094e899d121aac35481ed08314be60cc819f21c94bde2c19008a5eb054c8a052f3885649aa977c1c30d053cee0428f3aa2830b1c413882310ae42b48a0403d807a044405c52cf86724b5293ec5990ab63a640694f4f8d123d3a690cd210a8d4766344927ca2a7158c8a951a7804a4b3a482c69112093d0e15f8f42a12301848ec415d803a42420acc691234d03663018eca81070364041411782ba020a088c1590105039e0888082819f033c04140d381a6020a050c0a10105006e00d80e68033006408b411d80320472976cd9115e14bae0fc8245048e1c4c0255223a4462c8a969c5db1359455e2948aeca2a7455c8a9856b19da03d454350b3a1662c72961c5e519f5261e4c38d3b01054ad60e585a30cfd311e2c48c46a407138c1f983f1030a0a04038511b810a4ae27c2c0df22352e560a88b94844f490c7c292470632089a742cb471d0a2d3a7faca8f064e2b12794cb9d0dc53b66918820900de483a6d7d2b51575127628c849c84fb01840b04031983a00c43ee8061246e)))) (q (q (ReplayFast.packedGroup 6 0x29bc3e0832518de0dec03387dd0e2217543f888190fd244bc16983570e861d144d89081057a0fdc1f8818305060e9a4d8c59b00ce2d543ee87110582139c3c58b870752204432685071662389c4d84b8780ce27b451986a11192464486e8255029e2e52537cc6f06f6019c3ee87110baa1fc439d859b1032014c5aa49f9966226c642e8b5c8f83019c40c87c112b31f6c5b147c198de0dec03387dd0e2217543f88c57179e07a439d859b10322d543f4912f0f8214a459088a58e1a0af43608df30f6a10dc21a85248f970cec1e48ddd10221e2c5c347c198ae2f3c0f4837b058231bc03387dd0e2217543f8873b0b3620645aa8e6112d62d723c7c70d057a0ce4127473d8b6e25a40e991368b371f74033859b0e232cfc40c8b368b371a74637837b0b36175439e459b80ce1f7462b8c6f19320dec5a5859b0fe21c440f788b70f8227f43ed8a0c8e2331bc1bd859b0fe2177c2f089dd14461f7435089530582212c3ed8a0d0d16238c2da89690d37095c399459b8d3a1c42033c06718de1a6c2cd86a386f61cf2033cc1d0fd21a6c17186a305820dec62b80670b9e1f2c84d878f141a256405d82e7064a3494452495985820dec62b80670d36173c3e589591916157c4d886fd1a4a32ac67589b989f64b2a4d8c7e90d360b8c35182c106f6315c03385cf0f96426c3c788a5141925663f4869b05c61a8c160837b18ae019c2e787cb21361e3c506878511491f2e2c28c3d0e961f2a452c6a305822bc457b885d8a5e25aa3c7c7db0d35169e13a90651d39019e03385a70f1e1c5c79f87d08f1f1a8c2cd8c6f06f61fa43c745a78d46166c0338c6f185e0dec3f485a70f1f0b8c5f7873d8fe21c463ed8dc08b4f2d0c59290d90bb633ec2a28a9b0b4e478a2cdc59b0d471f7434dc06718d9167e21b920e8b37166c6fe8af08b37019c04c873d05c63ebc62b87e905821a8c5f785d50b0a166c2cf8a2313ba2b145948a8f160e14bc19388e3179e07a434d8b470d2238a4506469b8a5e0b044718c57064e2f3c0ea81e906f63c9c07a80990b36161434e86a111921b0c37b86bd085e38b41058cf7117e22a432a9359088e450434d46a398de0dec3f8873b18ae1c4460a83250d462f3a39ecc2f0fd22d0c39e8c1d02c11cf62cb858b0b4a2c942ed922880cf019c39e878f10ba4c5c57a485d8e7a019c62f878f15ee315c1bd82c10d12238c2cb82d30e2e48dc25e8c611b5e2bbc173852f01762174578478f8e7a4d4c033473d80ce315c1bd881515e6256445b8717097a38c47fa46a383d21aea033cc1d00ce1ff43f4816115da05ec62b837b058234946a2832519ba2a12033c7fd18de0dec3f4873d232a4bb4578816115da1fc432e80671392283c351473d869e34943fe8c570e7a1e3c58b8b3915e2422c4528a8d1de63ebc56148a58e123ab23c7c73d18ae0b043c78aed16362c743848e39157e205458c8ead114a2a24081832712d62f3c58f81e91c511e3e40a806786f614a42ed878f168a2bd462b82d31362019c56349b194aa48dc548478f98de0dec3f8873b185e1c2463886b88e7b31bc1bd87e90f1e279458e8a2b167642cc92d87f10d471cf43a387490d42232462b837b05823834798868d0d46386c12d8e951fd11e3e3fe82c10d12238c08191950f1e324c2c5908a8f1f040c29490b10b16324a3a5c3251b891a8652786a114ae1d2c5398c570f1e2f3c4acc1e919261c5c1a782bd0b3e166c917478f897a324c523859f064e28fa3a5cc5706f60b043a580bb05ce293c409881914f62574531474b80a2013403a8077009e01cc3a5922b0d42295c637837b05821e3c39d87f1102620642e78a7b2316298c7ab8a5b0a5e238c34587db14dd1e3e1bd8c6f12b2297c40c8a6300a2013403a8077009e01cc3a5922b0d42295c160878f11c614bc52d8f570b9e1fc46e088130fb629ea3c7c6890d1629ac537881314f6293c3c7932492b316c49d649258fc237023a5d3ad1032298c527874b0a5e296c3508a570b02315c1bd82c1124a256405d8f570aba403c21a82bb102629ec612863f26e237742bb8e8f269a32924acc58105ce369c1948a3f073a291a492c5810eba2f5480781c910261a0431f8a7a8e971a8452b807700ea01cc028804d009e315c637837b0582238c3a587f1102620642e78a7b149e298c4ae8bcf05ce07a405d93a91eae24943a88bd5245a07243488a6b0dea1e1436f86bd081611ac82992470d05249635d8e610dd61f0c6118d5a8e971cec16088e30d3a27e403b807500e601444d8804d009e232462b837b102620645278a7b14c625745e781e903aa39846268e4712d61d2c4ac889f124a20824aec329065a291c51f895b857a0f2498646a198de0dec16093af0fe225745398813231614a43508a671372299c29488e313f201dc03a807300a226c4026804f185e1bd46268e4712d61a54749874b104e256a4dcc95d14e631bc9d7837b0fe21cec35c8413275525769d78c2f2766297c294895d14c64b0c51f8a4f06a21c3c5298d31182a299a4aed3b314be14a463793af06f61fc403b807500e60144026804f05820b8c53d8a4f276231344b588e30d12299c3a587091c7225744528ead148e26e44d68a5aa763293c62b86fd1d5a4ec451f53b398ae16c48c588152766298a9d7cc570bca176c5318a5f275e29cc9d9c53b02f6) (q (ReplayFast.packedGroup 6 0x1fc40de85cf18ae1cf44f289f91bba20441e683c90bf927e63f482d3231a0f2c42e82b50f6627e41fa92bb215e01c44e3855f0d664df2506c689165527e669481c917aa430a42ed18d079613743d3866f0ce621724f2caf70d221a2457c875115e9217695d8071138e156a39ec59b0e7a1e8653c918c8e7b166c1ab82c1015231bc1bd873b0fe206f4286858f0b9e315c40887db055e04146ee85fc855f23241d490dd02d61f741e48af113922be42ef82ae8bfb005428d867d0b321a0c76583d5228a2a7c1f282e717aa1ecc05d855f1dba1384809458f8112191499883d30209143616080670b3631bc1bd873b0fe206f42e787dd0d42232451989ed167e330c2ef85e1053e163c286808926620ea43ed919121ba2d8c12b825302a639245c7458f96ba27a45b188e30ea21a245aa450d8fba019c59f859b1192354c04684e726621f6c1d48b632322094c5c3429f8c7e0ab42c08c251d9632d42bb8557035e146c3d29243194906f62e7877f0f0a1e2c3c6879b231a005434181bd17aa163a054c59b0fba019c16082d30a1a0a7c3c280a916ba27a44b587dd167e1e2c3c68015231a1e142948b21184a16040d181090d0a148c9b940a9853e1e2c3c680150f0a14342cd87dd058202a489683cd15ee27944b58c25032102a614f878b0f1a00543c2850d0e3a166c3ee82c10bfa02a439e89e5020a1604685473d8b361e348c6878b002a1d2c0e18c530e791d2e2c68e708e7b166c3c6918d0f161e143b487dd12a6315c637837b0fd20b4c9b9924d065a369c5e7920d018e07a41d08dc1240216d43f845fd853e1e2c3c680150f0a143438e859b18ae0dec3f482c112d6163c57b81c3074207a445b832517ad0e863c6918d0f161e8400a40a9853e1e1428687dd03220e842cd878b0f1a00540e1918d031e1f743fe86a118ae31bc1bd82c10bfa2fac1948f19015117f62cd878d231a1da43ee87cb0e7a4ce42fe473d8e3a14bc3a545fd8bfa2c9a054ce830ed21c7419482e7017602a439e8599221e217429785fd960a2a3437885fc90bb286c4ea8e830f6e16648878a8b16061bc4854897f17521b3c6dd921118111d2e2cd878b0f1a00540e187fd1d061edc8c6876918ae31bc1bd87cb15160cb46d38bcf017607a439e910f16061bc4854897f17521b441058a448e7b1a142ad879f0b9e1aec6e087f0853f14342cd87dd0ffa315c1bd82c1053e1cf442e9331055a27e44b58e830e9606424fcc49515ed27a64fc8b3e90bb166c3ee82c107920f441e9880d002a146c578885d242e47ec2c089e595ee46544b5485d95ee217457749af946627b45c0473d9f620a7a157c6a111920ea41e483d107a6464486e801504aa094c0a884e71092283c5bf429f855e1cf4380859b0c7e0ab43ee80670fd20b4c1ab87ad184e0a7c00a8645035e485461285790b1a41ea39ec50d1192166c15782ad07524644129825721ba1f7403386a106f60b0439e896192a6232451989ed167e2b345ae8e4902a2054c70d91410e86056239ec59b055e0ab431f81051bba0f3491f82bd26e10abe286871d0fba019c35088c918ae0dec16082af12d6238c34b869912c2163c5ae873d1659258628682c1055e238c345870120fa1eb47b1822d1cc22bd2157c7fd1d06166c62b837b05821d2c15743a1965a14bc59d42af8ffa3a0c2cd80671192315c1bd87e905820b4c1ab83a1242a2f3c17381e901760abc40883a923224374128814b12c2156c2af89af0f620a24290867b22c126be15982b907aa069496d916092c3403c4acc2b905110abe3fe8e83231a25642ad866b055e403a4acc2b321f51d2e3e0918d22de19ac33786730ab61d2c91c47c190223efc9b8851b05760f9480786828e7b2b244f28a2b06522f3c17381e90d761bac3858b0b0f8625dc2f8873d0c2e20441d490dd1676189c31192f48e7b159c75393630ad5143628687db15f114362cd87dd00ce1a844648c5718de0dec160850d0fb6370459e8a2f13d22d4c3e087f1179e177c2f081ef10961cf42c78701125f19147c9450d8b36019c62b837b0a1a07a445b87db0f832d8c3e0832d03962a523e0cb6306520cb45658a95079224d2286c59b0f820f341e58015231a4dc428d878b05760f943d586830d0a403c38586bf19924414205850c8f83166c3f487c11bba4554408878b125e1e8635f86bb03864b6c3ee87a10f3e492c34186850a9e4b723e0ce610b3618fc8c6878d22de0ad4291866b0cde19cc1fb87ad064a1bac35f859b0fba019c20987db16c62cf45978b5b161a14bc4d787c28b37019c3e08b4b0b362d144ee8a230fba1c443f4912f0d42232462b8c6f06f60b0438682bd12b20ea41e683c90796464486e90ed12c205440a9832909ce37cc5e7873b0ea2074c3f88a0d1c9245024acc7e900ce44bc15e859b0f822d143868c57169625643ee87110d42254c4648c6f06f60b041698a6f05ce02ec452873b0ea21d6c3f88a0d2522173c5f78e49069a0ce454790ed1e4e2e5440887b31bea1494611c4350abd2e564ee8a230ed21e143c5878d168e25840ac9235031e095c8a048a5857a1c347b18df3114a1e344b08b1925622eba537c2bd0e1a0c9419683f7151e07144ef495986f61fa4169835703d222dc194832d21da2a3c15e820307924c1494789348f83019c40c87c112b126c63868f628f83) (ReplayFast.packedGroup 6 0x238a197c067069a01fc0f482bd14661a846378c9906f60b0468e824708ca2c3c37593a116ba2cfc40f8151065e34fc12d87f0819b02940b380bb039624d41a682bd0e1a033442e8a4d048d019603387e900ca43220eece471c922d747318b6280cb019c4098a9703ba01943f482d306ae1b7456683270b4d1b7619c88c28b4f204c0338a9718ae0dec16082e7018e3c9c6ed8a3303ba019432e807f004e1a844648c6f159a36a41d7919103a609b42d387f10dba212c2f68891104e16dc0f9868d11c51b76637837b05821a84033807f00ca07744098c57152e376c79382e7018e2c844648acd1b520ebc8c881d304da169c3f885cf01760af40f482d306ae12fc2ef86dd10fa228c0ab818f00f24be408c80151e0622ec4ce880721761da45ae8db3043e498a36eca33004e224441381f307f61a7480845a7857a28cc0f4873b1ec64ce402582491a26063c12d87470d762d5212dc027105e212c2d3887f104e238c29a815683bb204c375807f004e019c35088c918de32641bd82c114664e8459f870d0e321c045aa8b0f16ba07bc0f68e470d12238c69f89691c36228c425825b0bc234f2032c06718de0dec2738065102607743f886dd27422cfa36ec067146601fc01386a111920dec16085e10bbe0cbc1b5913704da387a197c067146601fc16085b702a61c343808b5516ba07bc8d041dd8a36019440980671466139c04587eb03ba2cfc36e814f065e1d1c3868b548dbb01fc01386a111c223241bd82c106d644dc40183b30762074c36e85c2865f01fc13a873b00ce28cc01386a11c3e2e1c5b1878323910776995892480cb204c0324191857a37ca032c51b00fe07a40338c5718de0dec3f482c105a60d5c54b81911642031c77982e7159a0c9415e824f048e1ed402582210e761acc3f883191986311c032419180ce146c045807f0d422324637837b058206445668da9075e052c8c881d304da3fc415e8cb90f6a1ecc39d8781173a1fc45b185cf0b9a25820c8c1e90a360af419c824f1bea091c3d9804b04421e049a891ad13d22d8a03fc0a900ce315c1bd87e905820b4c1ab88b705d60c9405d909f219e1e8403f8191152e0c9c0638acd16420af438688c31be637d428d875d17aa403c54f41918fd202a403390cf213e072c03f82c106f6315c45b82eb01761e845198025064a1a844648c6f057a1c3449a885d0752464486e8167014a033400a8a4d05562f1c93787ad16c61cec12982570fe206448288b20832300942f4853f0322212a066c1cb126a28cc6378c2f031e06cc0d791b1209a2c3c2cc858d16422cc429388e303b607740668827082a4b9c5f08b630fc2330a066c87d1096055c13885db0fe101fe054806705820dec62b88b705d602ec3d08b6b14661fa4867909f004a0c9435088c9185e3264169835716aa0cbc5668da9064e059c0528a97057a072c1fb911300fe063c0d981af236241342cc858d16424b04598852717c2238c79885db0d1a381a03fca9703960af41fb91c316aa02ec00a8a4d0556347403f868b0d1223145b18b5d209a19a4380882908ca1634235801d246101fe54b8d1d161e2d5405d802500fe14ec2cc80cd10ca279437586ab1a7e4c7a4f2c2470f5a48c402f801d139e158203fcb0f16aa2c849608bcb0d5e1bac03f48c596aa1a2c3448b6316ba19a4380882908ca41a4143811d04110cbe160806701520dec62b88b705d602ec3d0832f16a921760e5873d23850cbe054806705820dec62b88b705d602ec3d087e9219e197484f8025064a1a844648c6f19320b4c1ab82bd065e2a5c06380c316422174461851b1be61ecc39d86b30f02335c3f886af07522d8c47193a72322437412985b70bd9230e15e933707ee1acc0e19339002a218e025920690bb326437593a10e022cfc5ae868911c61ab42978413166216042ae432f80ce02a484f82bd05fe0b041bd8c57116e0bac05d87a114661fa48678025064a232464c811f0b1e072c8e1832f07524cdc46188c521ba1cf44318167014a1bac38c80cd1efa2f2c58747a18fd2433c84f832505a60cb44098da315360af4729858f0396470c99b873d27421c343808b7b16b2370c5b0473d8a3637cc3d98df500be3eca2fec329158a2aec99091448b1f0af498642af92921b620ded2552661064676a88e28153166c3ee8c6f06f602a439d87f10b9e06f4157858f03220a7e14f85810f3632d22c7c2af037a31bc1bd80a90e761fc42e7859b0fba019c3f482c105a60d5c2c7863f231a1e341e582b510ba1ecc35983250bfa2cfc2978b308d670fc485792908bfb1bac3db873b18ae326417380bb0abe104c35986a916564db459c458f855e06f4637837b01521cec3f885cf0b361f7403388c918ae0b041ab8ddd0a1a20441d483cd079243742db85fd167d14366ee850c855f06f4637837b01521cec3f885cf0b361f743fe87e91d0618fc9768ddd055e14363c593851f650abe3ee87e918de0dec054873b0fe24bb42cd87fd037a3a0c31f85cf1192315c15687db07520abc7df90dd0a3616dc3418ac3162e072c52a924c837b0b04054850d11c6166c637837b0e761fc40de85cf0fba1fa439e92ed13f242cc2c787db27321a2c4f286f517aa1e844088a9f0a36490a4fcc6910d124e643a889e59636176c59c473d858202a428688e306ae166c637837b0e76))) (q (q (ReplayFast.packedGroup 6 0x21f4049809708421bcc92c87c293d31bcc3e146dd8dba29da4f2ccd1241d24b63eb8a5e90fb24b443e8a6313771f4c4b0c81914ed257615e9213072a31ec1fc83c720d924b653d887d102e298a492d0e7002921f6192887d148e0ca41958a43147e293c0e582bd26420754821839514ee230c462c81314f5230e2909239079a463400a868309c6460a43ec87d147e0cb452183e9949e416c44983e891471c346424893857a207c1ca82011a8222465e081c913de466243fc3c918ea4cc243ec32510ca290c52781cb057a4c848e1895d266e29ec28d881314ee278c3af8fe3244e1a0a432ca4f0396293c656905b072a0fa2427c0df1afa080482848298c2e46c240fc39521a91e8621485568f1f298c36ec7d3102e29ea350c8171026293c5318a770b4f180c3ac90708aab03d409644398ea23b043be87e10e7213548038cf087d329ec197c81314ed0a26049809704b72fb424041f396da43e493841eb838619e40eec7830f6107561a291c282af0d0c65340cd80e2403c64040af869e0af438b8c5b1b26093c0f08ed880ff07fc2c7406597aa1d748af405b8152019403f805b15fd01fe05480670fd2433a02dc0a900ca0af4057806716d601fc35088c905820b4c02d8325065a368c54d858f266e0ea442e919121ba4e840e9826d1686054c0ee405b8152019403f81e918ae0dec16082e7017603345ac81f31536031c592805b0ab61c340a6c60513bd016e0548065019a2d6462b837b05820b9c0f98a9b018e2c9403f81e9193231bc0338b6b0512012c3c78ad10e1a0af4124820b1626053432e80af004e1a844a98581166a03d467b88c1130642a45b088ef1cc22d9c39d87f100b607ac0ea81d311c61ccc2db90b680b701fc0f480a900ca03345ac870d057a0dec64c8c6f00ce2dac62b82c105ce0a240f9804b04922a6c589820b0f1e2b440638b250b022cd407a8cf71182260c8548b61043e277c0e4814d02961af42a780bb031a1cf400a818f1cc21cec3f888ef16ce22fc4548447014a02bc51d80270d4223240ab914100b619542db929e83e702a403280cd16b21c341bd8c9918de01fc0f4806716d6315c16082e705122c4c05d82bd015e009c35088c9185e072c1a6932110ba091c1d48a4d232206bc0e9826d028607cc2cc858d11262c9474181db109d0336054806506f63264637807f03d2019c5b58c5705820b9c1448b13029a029415e80af0d4207bc0f686f303ba033454d834d2642217412383a9266e082c5688be70619033616086a100ce02a403f8065015e07b462b837b05ce053405281ef03ba326463781e916d60a2458986f3057a28ec013811f018e012c59287c3049e09244bb833904162e2c5688cf7061a033407883ab166a096c2c0832f0fe2070c32089ba851302ec15e93390e324bc439d8d550fe22a6c2e780c7164a4ea42ca8b590ac244ec2098b9d20462d820a6cc5706f60b0417380bb015e02a4032806716d601fc35088c918de32641b59137075209440e9828f04da4c8454d8f27018e2c940a681c303ba0a2499c92f12752165439d8b9d16b21fc45b085cf2046104c2b042898392070c1d49321057a009c0f48b130096093c124833907d22b441d680cd166a16041978b591d522f54144432f841628ec37987c312fe25dc5d48b8b19ee03ac1978b610436087c82f857a865f302443941dd9476009c64c86eb27421c3438c870116862d640ee8b12829b315c17393211536031c5928f2701760af451d802718de32641fb83f506722b440a68b4302d62c4c0ab86eb0e1a1c045ac81dd96c2207c7238d3f171d055e0b582bd16d607a40ab80cd166905ae99c805f0205055e2c081572672017c69a4157857a012c7ab85cf0c0a017c3f88f630ed2055c4ef8b5882af2dac34e91d90aaa37020a6c2bd16d64e842f98103019a2cd431a85810d01040e2ca8d34819b2a6c07a8a3b004e07a4589804b0492082c67b88bf118222a44c184470f86208437990d2815f02a403280671192315c1bd87e90582427c86782bd015e0b9c6418167153624b41b540af81520194033909f057a1fa48678b6b11920b4c192832d1b462a6c2c783a9266e437442e814f27422d0a032c0a900ce427c03f802703d202a403386a1119231bc617837b0fd20b04169835700ca204c86781cb057a0d3449a91c3075242bc8c890dd03a609b4066810316aa07cc386888d112621741238d55149a06cc0a6884f274e055c0578153167e05ac59085e90a9505ae2f98ef882af072c49a82bd069a1c34123885d149a063c43c8a33104207740ab414d946605940a6814f17aa208459f86c107f610e42f98f148207232403381cb126a0ea486e8c6f06f61fa434e832f020605ac0a787f1167e1f8492b432f91920ea486e8067058202bc0a988e3167e1a2c74b4103819a01fc4648067039624d41d4919104da074c86e80a914661a846378c2f06f60b041ab832f0206063c0d9825b0fe2173c3408ef9047a4b1c590425b8e8e096a11ec5990b1a45f2081c1cb126a0a9c1a682bd146629341ec885d14a20c649d0823d103e051c77588e30b32040a066c07f1192019c0e589350752464413681d321ba02a40f480270d420dec16083570176059c05280cd16aa0cbc15385a706324b622d3cb55146630bc6d0904d0b32163459092c116622f8429385e91ee2) (ReplayFast.packedGroup 6 0x1a8450b829b143e1f748db8a3b23ca288c310856e8d970cbc3848a328d43158c7b4432f8d861efc6dc8a1f053714bc3758037006a00e47a886890e1a289a144c6ff1a55045638c8f62815f47f404bc4fb0f65025642a80ae81270934127821b203901fe03f8a8515de2bb457892ed135901fe5608a81157e2b0c063862526bd01de35e840b177d01d64b788d880e7307457940518bd23812027c0f506220c4c3dd819f1a2d008e02680231086011a026c04d14e63074527404d80ee01d40398051009a013c04a922b00fe1bcc4628a5280ff293c04b8a4b022a462c53d807f148e0b1c027805100e601d403b804d012a48ac049820b10fa1f6c3e9922d14ee1a2c40c8a63142a294c4fc936d14ae296c612858101d61ba418886011172021c0548a42822b025c5258093041601fc523887d17ce020204bc7df065e29ea04aca4f012e295c4ae870d012601fc15e8c850b4e045453d80951ec60a6c3c2822b03c20e8204ac95d022a29ec04b8a570e1a0af46428093041601fc523887d0eba01948078a3f053e296c04a80f510de2e2c67b831323a6290a08ac95d012e295c38682bd190a1a8204bc95d0e1a293c15e8c85022a204c53b8759012d045652782bd12ba1c340498a7b022a29ac10f87850c8a2dec3d94115949e257453d8a1514a61f4c53b918b0a521c3415e8c8500fe21f403b807500e60144026804f0de21f0c4bc8c2f13d602ec3ed90ab0fbe3f1c916409392ba024c52b8115231629ec4628a5313f2299c5c3887d0fbe292c52782bd0fa61b2c53b8a430b5228fc12dc1cb069a4c848e292390e7a490208ac8c514a6024c52b89f914ce2e1c40b881314c6293c53b82bd0eb2321404bc9e325f9024e5c381150dba298c0498a7b0d42293c15e8c84812704544628a5301261bc44e28a6a812704544628a5310fa024c04b82891376096a144c6dd14c601fc52d858105121ba43018a76822b2314529804f00a201cc03a8077009a48ac379807f148e21f436e8a63022a29dc4098a7b23161f7c52582c714be4db452d85810511297e344907d14d50a2636e8a63102629ec4628a5310fa18fc2bb844305111ba6374855a822b1b7453188c514a6013c028807300ea01dc026922b0de62e1c03f8a4710fa1f5c30187d914be1f54525922d058e1a2c9b68a5b0b020a842ab86e914f6293c15e8b8f022a3c344e7843b172b14848244b8f8a3637d433e4b8792ba2314529804f00a201cc03a8077009a1c3491589f914ae1c0462686890f7e36e452f86eb00fe291c43e8b8714ee204c5278a7b057a1f7c52582c726da296c31f87db0b02367c3e082ad1ea60a7c3d2923d223e3fac8414b87918a294c027805100e601d403b804d0e1a48ac4fc8a570e02313434487bf1b72297c375807f148e1f4c53d8a4f0c061f543ec8115245a292c28d876b058e247c52d85811941045615e807300ea013c03b804d00a23134915868914a6291c30187d50fb248b4525876b058e247c52d85810aae329408a81cb238a29144f14b81a4de46ca5bdc51b002929163008f0a9377110c227907714d523164dd8a63118a29ec5278a158e32148c6ab918d25e24ce415e878b002a070c925805f0d0526ee46289bb14f5231640b881314c6293c53b878fa6724c042aac75f13c5122e07581a887d30d34245432f90261f6453b409580fe291c43e8093012a155203fca4f12ba0cbc1f48a4310fa024c04a807f147e1e3c46287c31302323409780bb018e4ea452b48c580e601d40278077009a0144197807f0f1e4bec626871306722dec53b82bd190a4ce446292908f1f1e3c52d833914a6012c50a8a6b12c308844fd407f8f1e296c197896114a6285453586fb00fd285643e86f1089e0a224b0c1cb0672168c3898da1009237a409381070a3a01c40c3818925ca005428b8a3925691e3e50a8a6312c21e3c50ac07300ea013c03b804d00a20cbc19c8a15189a291453b88c51a760fa4521887d0126025418e831b203603ac0738113043a332c51f8015025a118c6468577130216248548a52918b0f244624a4580e601d40278077009a01441978339142a31341f48a4310fa1f5c3ea8a5f0fb248b452586910582291452b852911c625e43e18b7b865e1bc4529875926712916197807300ea013c03b804d00a20ce450a8c4d07d2290c43e8093012a3b8c2c082a114a60e7405d8a3f025e323c854432f809e0144039807500ee0134915887d065e1f0c90c86f314d6294c496c22116ee369499b432f809e0144039807500ee01349158b7b14f6291453183e9148621f4049809512f225fc4bb8981189217c4646832f077a292c02d8a77170229ac83980eb025a28fc0858a5b1f2a24b25c0c3e914860ef4525805b14ee0ce436186ed057a2e043af89ef13c637e25c0d3370a360af41e393390f6213f45298d5b177227e42bb858114ad0cbe4c08c8d065e21f419c8093012a163c63d8a3f13c604b4290875f01d608ec6f04b7b86720fa4521887d00ee01d40398051009a013c1e487df1b561f4c5258c4d14ee29be02d8a5192f24862522c33910fa29143e192190dd64b545354a4590fa024c04a8977130217c46468a4501d604b451f810b14b63dcc40b918a948b0ce440b8c6714f52196283933687d30fa4432895d94c61b7640c86dc87d30fa45318333103229dc4ae8a4e93f3)) (q (ReplayFast.packedGroup 6 0x287a065c7dd143e285c0338a330ac63da448a8c2f0196281c121832b065227fc5078a03007e284c14c8be10627176c3654299847e28ac2098421186a289a121c5631ed2247446088c48197283c1e4823f16ee28aa04ac6f31d15019e1218a2300ce17c404a80cb1435090e11f8a2b18be025403385f11ed2285a033c0671426283c7c68a0f120e08fc515806714261c0c51182430fba300c50f8a03115a285c71989ff06a21f3a121ca0f047e28ac0338a130e06090c6018a028487025450d8a2314761884507823f1456019c50987030072090c50b8ec5123a23043e48c19064a259a121c06725d2284a065c035007215bc7b986210485019e04a8a1b047e28ac01a803900c228dc0658a3b0fba349450f852f10fa15a448a8a0f068e1f7c50180671415032e065823f1456317c14c40cb819627fc11f8a2b1afe283a121c4031475032e0658325047e349451540cb812a286c50b80cb144e1efc2938033006a031c095886f0be23b92065c0951436285c293823f145600cc01a842111a6031c9558a02812b283c11f8a2b1cf6090c02580cb25560252121c23f222e28aa065c24301960cf450740cb940e08fc51586f70196280c15f87c704860c9411f8a2b0dee00dc01980350b0a164c50b89ff11b6031c5018c03141d090e3df823f14561bdc6358243143e1f945058ec713fe285c06382c1062600dc0198035064e236a121c23f145631742c58a230dee3b1c4ff8c6b142e00cc01a8243122221dc0658a03018e04ac1938313a63a281a121ce330f7d08fe1898243143608fc1a58a270dde3274509434b8486286c189823f0dd6318450b8037006600d43e487c7064a164c4ff8faf0196281c50182bf1d9108fe189803700720d2c3488689145e289c3a8847d0dae1da43848e29047e1eb21a5c34b237211f4513894f1182253447883130486286c0198039117a31a46b98a171d16284a45ec3250682259a1a5d1b908fa289c4a688f10486286c18980330072280c64e834b142631a47458a1688fb0c4c23e87bf8196280a23ec94f11820c4c23e8967064a305223ecfaf062728cc1218a1b006e00e423e8a3b062627fc50787db145e1a443df84e9069a0af44ae88bd17521b6436a87690dd61bc43768f630f66373c5098a270eb214647df929092bb281c462c037006a0c4416388c48f7f090c50d87db145e1a443ee8a1f0d8613a4503832914061f7c01f87d3065e282c5098a37144e370492f82c7178646e450b8947211a326420989f289d3042c27487ca862728cc507847d14761efc3ee8a1f0486286c01b80350fb628bc348895d0c7e1f7c50589bb07520f247df8a070fa6146c1898f49146e22e4294805b142e4c1c50149bb8486286c3ef8a0b0c7e37743ed8a2f0d2200dc01c8893055a1f4c00a8769146e070c36c894700b62fd4501495d88fa28ec51188d98fa6206451b48938c9a46023dfc11f06560cb45038a03141e1b0682d905889d30d6c4b7447d88fa281c01b803909d2253c46086c089d3321c2748a2e8d8300d401b8fdd1416204c3ec8a3688fb1b041218a1b08fa1efc421c63d21111b0636087bf902e288a360c243143611f42c68d0b0d82005236ec33f18951b065079337056a4c3223ec9ff08fa280c01b80391026205c51b8a23141e1e3c50990a90dba25fa23ec813102e28dc5118893141d0cbe1a1889905371c34102839313bd090e1978a1f0a5e00d401c86c110fa15c448a8c2f048628ec1718a2308fa0a6c51386ef142601846c98c8b1bfe28dc5018a17258627fa14dc32f143e14bc01a80390d8221f42b8891d11820a6c3e483251f5e353c4b38a028d830cbc50f852f1dca11f451986ed144e090c51d87bf146e1b043ad89151086280c02d88c58fbe282a421c2051e3e0d0c50746c18f7e28dc23e86ed144e1bc4509824314760cbc50f829b0d82328c50b46c18ac63da42ed8915185e2f8420986c1040a280c67e805b141e27fc5058f63057a0f0c1f4878b2562344a3dfc2430cb31f4c51d45a19d42080c61c4243865e287c2978037006a00e4312857112322ea46438a2f048628cc274c8130f7d090e12182999446018440a8a36848700e401b832f143e14bc01a86250ae224645d4824309d21b62121c039006e0cbc50f852f006a18942b889191752321c517847d0536158c36187690532289c3778a130b42148c91b8f650fa2090c3d942998ea2218471487e3053113a601c8037065e287c29780350c4a15c448e88c105361ee43448a27141e38e450384e9062111f61978a1f0a5e0a6c01b8033006a00e432c8a33108628dc43e8571123231245d488730daa1b5c51386910ed228bc3a886b908261f6c51d881514461eac287852308fa284a43ec6250c3231b41718a22908719640308a328f7f1f5451b46598cb2288c374c81710321b2c51d4659865e287c2978037006a00e432c8a3b0c4a204c2b88a3712321b763ea8ba9190e28ba365c7d3146d19665078659142a284a32cc32f143e14bc14d8033006a00e441a865912321a443448c49145e289c7cd847e865f3acc1978a330fba1a864098a3a865f0a6c361832f223205ea197c29b065e247446086a1140e306450746a18fba28ec01b80351fba4d9a197c7dd1476288c3108035007215ba14dc037006a00e4375832f14661b2c513868910e6251c4a68c991152) (ReplayFast.packedGroup 6 0x540df8934853314bc40c87e9053243b41e487df20c6317c87190df0d8a2aac8ed80a906020cb41bd897911560b9c172921903d20af419c8b450d662292362c11f20b10a6636282c705311b1607a832b1bba317462f83a9079a2e8400a88bf11821e2c45489830ada1f0c22186eb0d8a1b7c5a34c5fa0c6455481c90de98bb03d41958fb911c644ac1d488b912f2418c18887c30d92437a62dc0d3114e051262ac60320cd29b630689ee8a2714bc471449d88be1272214c049067e144c0388a6d08523fe410c919f2679144e2188513093d314e3d8851b0a424e5c00a4c4f983a2bc2626c821146d25963e78964989720c460d821086131eec5e685f1061130f686d90c48487313c12144398dea10e20b6c12b025a20bc0b68c729833278c85f4c159b92360460586ff0f0e15d2604d2a123811b6e71186db2439090e3ac8bdb0dea278c2d382429807113c4824bed84aa094c5054be984ae20825ebce73034d2efe5468619151d2ee67ff81a5174f068c18e4b8783460fba5bfc50720292dde045808908da007411548e580ba23922d0c1b31f910d8e389860d06c6168253dc349211d29de041855a94e70bcc2af4a6b84ae2522533c39501aa1fec30580869373037c1a48c8887a334943c28e2b1372389a020c3d10081245e2c0891694c70ccc84b4a5f81c2402c0384a5b81d638ba52bc70d0d71294e6138b9d1fa20052527c70b1d41292e21b84e4948f2ccc2c08b4c948707dc0ab423996c62ac41948aca8283050c11c8140947f1f6486744c9863e0c7410584c894770d444404a378e8a1d0c3744a3396962cc486086190fba2cfa517c70b25ed28ae75d8a0a944f17242e288bd0bae1c0a511c8a70af1287e4bb85f112fe2ea4184c3090ad92876413883085e30bcc178824e941b283459644c98752132250dc8210dd1285e2108bcb0d5209d44db4a13905e1ba24d7caa71552024455144c998aa194a026c04d135d00ce019804d099103ce019804d01e5283e019804d2281282e02680332059281e019804d20491066026803308310c1e0268033060d280e019804d181127fe019804d234d27e6019804d1ec126ee0268033253d26de02691488c6700cc026863280d301340344985809a42d207dc04d01f525a60198e0e92cf00cc4db4261809a098241ec04d006620f2318c04d006618c2263c04d0066131a1ddc04d00660eea4aec04d0066472a1b6c04d00660db24a5c04d006642b24a4c033009a386a46dc0331ef90f9e019804d07cd236602680331295234e0269028918b00cc0268e08917b00cc4b447158066013438a48ad809a339a43ec0331ca921be02680331c41215e019804d1d61214e02680331c3d17b602685ec905b00cc416400b8066002a411c0331045213602680331c6d212e019804d1c79209e0198826904300cc4104849806601345bf48318066013442b482f809a00cc42947cf8066013441847bf80660134426407b8066013403d4795809a20ba02ec04d00b91c0e026884a8def013442446e9809a341236bc033009a3362365c04d174d0e6e579839b15dd1a864a486c709ea30345484659889e1992310cfc316ae2c8c9368db10d5915a63c682ac88ff0c7c98d831a8807100c2ab447da01e3d5a201d16b08750f4e8f08ad286a3451c572434b8e32125a01bc1cb0b2200dc69a4347837e04240a1433d914e050a189c1b31ce10a663ef90e2847f2ccc4898b22844f168c0e5932282d7205c3e98ad0811f037c868839120a1019e31f8680806f148c7f593a526b900d60e5933e806700dc511803500661654507823f14560af401cc52325e22e740e1816b016e1a1201bc0670dd228ca01aca0f006608fc5158039006a02145014035806a28dc507823f145600dc0478037141e0af411f8a2b0e02019c5198035146e089c0258cd50625089e11f8a2b00ce28cc509803705321bcc5138a0f006a28dc113831392ce22e402d8a0b0fbe1a8201bca0f047e28ac0338a33065200da14cc0670f8628ca047c97912ee016c5c58a0b011e259a01cc23f14561c0401c40758c7a4cb201cc035146e283c0338a33047e28ac4098819147624bc5114035941e00cc11f8a2b006a00e403a8edb17b61bd44f18243a41e1fec15d8c3880eb1d6401a4039806a00cc3018be9006a00cc11f8a2b141e2f6c4f14035806a283c01c8a23144e019c51986f30f1e284a01aca0f0fb2282c03a8a03058208fc5158035006f41bc503403580ce28cc01b80350652261203ac0330072288c3018a0f047e28ac04291988073019c51988170cb100ce5078a1700ce28cc01c89ff00ea28ec11f8a2b1026205c51b8a230e020af43c78a1300963354503832b012a289c3798bed0065025615e870125fd00e603a8a3b00ce28cc11f8a2b1026205c51b8a23141e0af48e289e30ebe2e52019c067146600cc01c8094844f1c041108fb103fe41fc5ce40cb85762f0203ac0751446019c46c8a3280eb08fc5158701142e032c50d8243140608fc515863f170a284c0338a3300ea27fc196822680eb163403a87951cc9089e3ee8a1f0a5208fc5158033006a031c469812b084221bc5138b8b12ce28741e982268487032c50d823f1456126450b82430fba287c294823f1456019c51980330072284c14c8545121a312423f86eb0de6289c102878500ee389a121c7dd0626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec6288cab18fe0d1486882f7164202ec06d888b17aa31042a58427258132ae3ee8b3f147a31442948b2121a231fa64ec5bf0e6531fe1a18179195931464f68ab306f61fc44c789891112304c29a853706d646440a88257141d30d612a8a12909b22244264be39fee25b2506d391164126fe3f8909f0fba330a3c9c7930029262e4df87028267146c29091d1208632b40d281c9149a04ca029c2bd151a0cb49068b170a462c1428d852113c6262c83885cf0cf20fd499b8ac3141a0afc0298978941b0cb43e190a90de62cec04a8b3880a72c1458b8c2f18ae39d46b78b3903d2014a4c5c73b0ea61d6459e8b390de61a2c7dd87c28fa316243e840678b1a072c03347d188c21bfc6ac8f0d01ce15ea1f1c2b50f3a4cc2171c2e316ba1f741e183cb079a0f244c58ae1002a2b240e581c907ca1e2c28d82c71526460c3d9832b17aa2e3437590c307c61f4492d89508fa30b8c5ae87dd16760a7c3e843e3931607241e583cd002a146c1f2918313de2d7c171878b0f661bac1e48ac916ba072c549832b07c60f7c1e18ae1247a0bd455789af80b623ca4c5c3c315c20f2456482c707960f3400a851b0f161f7459d918d07520b8c5ae86830d0a0f744c5900f0c0a16642c08f0517aa2e345498b2d21860cac9c343dd87960f3400a83dd00be460a4c5c3cb079a00543c5851b231a1a0c2c58b5f07862b841e482e316ba1f7465682bd238a2abc8a2937690c34ce499085aa90ab0f0c998878b002a070c3d18683201e180415d8dde82db11d40b647d1a6da2cb23e6c2bf05251f2610a8bce8e2f080c384c595201e3a6a214c42924ee0052332c4a50bb217022d2c34d1bed166e19885210a364cdc99944b5896a166c3f9876913c6136c8e4459b8736169225ac0611d461da43fe82bd069a12d44f1875f0f6214842cd45a580c23a8c3fe859b902e3a122c5d21d178116164f1839b857a47121a7c1cb0c061664522829d2082156a1a0c70d057a48cc7b1417b80622bb464580730fd205840188aed18a21614577807315d62bdc57987dd189e3eac48a859b26d502661058f5080e736240188aec80c7152c16e87f0806301cc1cd817b15d6026457a842100c62be43458dc10fd214ec0188d93246e46549768aa11cee24344858ba3131e1abc3f882db23e505ee04c80730736364c42a409980e64c6403982e318da37f404c85a5150a1fa41cd8aeb15de05ec9558aa1018e1c243e483250a4e14ec7d78abb057e03d463884730be245a43f2834e82f714ec0bd8af7189e4bb422786250cca031c9bf407f9562031c54a406380fe162c03183408cbf209c47b4341873601cc32f807f05c631b41a087e1189e176c5758aef15ee2184312844f08261e6232fc07f263201ca2c5c07f0e1201fc1a087510a760e6c3f08c4f0bb601cc1718c6d0f921f1c35c86bb064a16942c5841303d2427448389110be208543f1931526ee2f3c4d7434f85c631b46fe8faf22e90d0629d807f0fc201cc3f48d3717c60c942d292ab1bfa1f8c83d407f80e60b8c63687e90a76364c1a0865f0e0a1f3463f87c71542162c67884430fc201fa1a0cd93073614ec0bd8c4f0a52176c38b8341069e2aec5508aeb15ea4c4457b47179b2601cc1718c6d0736215438b8aeb15ea2bdc3e88fbd0b162bba051c0a3061d229e00a863d23f506260c486869143070408381468e1f005428d863d21f9164e00d88a687373d9c039cd9300e637f4039839b097a30d43ee853b0fd202643ef85930d4736bc83d435391ba3c22039c70f06a612f461a937900e61f7c6864073986a1f74627852900e61794444898f0fbe1a8c98a470f87360d4c25e8c350fba313c29480730bca2abc55687df193a3cac949439b9956228425e8353186a1f74627852900e617941cd8ac116562a9c5068aef057e220438789071a622c0a1cdc8a1195612f41a9839b186a1f74627852900e6179465a8cb913163eac6b08915247625ac3ed9360931714a42f28ac916a20afc21091f30fb6262a65ccdff26f532d65578aad1bfe35845514caba30e228603985e5073612f460e903a86a74aac1a988a1073612f403985e518fe40ea450cc351cf62282653caa3018e2a1a61ac073102a31b244cc899186a10cc8214ca18ba247da649c06125c504ae1878d230255323e396872f095212ac252825504ae094c6478881120e324c37b85dd2009324e42b88490c563f32647c2cf06c2208c403862b109132265dd88810e5a1cbc1668c73895612941298a1a98e3241c4558e3498d7208c42b880698d314a49c94c67933623844ce890b0bba151c0b385c297df2c8c5f78d30977f141c18f81b31499228617186fd0f0a349461386e1046a47f244ec52919b5103620686b8873730741cd46c591422122359c0c10192286a289c82d11390a661cd8c1d0fd2185c51992af225e433c40c87dd166e0a645df85130f0a418c9a689b3015f0af438080af0dbd144e30b87cb21da1f7459b852f1bba437c35986c506522aac01f832f057a2c1c7088c5d089e1a2400a878b10220f0c87182c70a2622968958947060a21ca362c6171bba1acc86f87cb21da1f7459b862313ba1f0c45286c498bf484445648a587520f0c45282c721c531761e692b08d6731747df86b298bb1bac94482bd196d22964bc89771c8e2e2c4c246c58c2e3774408878b0d67) (q (ReplayFast.packedGroup 6 0x32b4100889088670e546bb442da6ba3fea1e7c0870c02166c785867d079e0f7c69d8429885a29da1f0c2f30ab50f3e04382bd07e24cdc01d84fc845f08bc08b8325189e2cfc4098af11686416c561832b151a072c99082bd195a0ee64619042822f045c554439d8b3a1c64214426587524c8211ac599073908c69ae9088845f313c3884117989e1c446278b3f065a2a341948ac315e2072c6278b3f1026486c08b8b42828f0d5c6cc4117a31a1f2a088c03d0df231b45b58b25156e3fcc08881471d06045a0a3cad1057e1be475a84610dca082c15486470afe03ac18887d71172366c02d8b6c828324546178c5719fa046e3f78a54822f2b4454d8b3501ea2adc0638c6d16d60afc7f98c71171617c40a04111956e00f45928a9b018e31b45b58ad1057e3fcc37c8b4321b2044408b8c710be2046c59a80f502830c442b6820b17ed046e37c803d164a0afc06381111d6a1184372820b05520c44075811b0ba22d3c85392de8237031c2a38911042a3afc81041178df200f45928ab721b231b45b58a9b1fe62b4415f80c7168604445b68d2d13d632bc4838911219e17c443b8d67156e2c9454d80c718da2dac7f98ad1166a49145cc80f50c92188c3e683b90f7e235a088cb8b18e1035e10d81f90b7a0f8412440cf8f0a1be436f845b007a033c5b9820521724b2c7a540cfa4aa40bc0d281af0df21b7c22d8d63043600f406b8049022210cc85c848702823f5c0678235254a01c2088cd630df2495481781af034a0f3401e80d70fa625cc02486bd045e051c2d1912e81af1f4c1e683cf0fba1a8a01ec6f919461d4437c8ca317aa1e4c80484350eb22f6c7c1859d25ee48141328a7910aa045c118845b01ae044401e8c23017217fc08d81af20c61f9a118c6f9086a1af46518e2720ee1e6c11841178fca140493580d7022e02e40d7837290ab2e7481745018a0212ea3c9c18700be308a3bdcb9d1ac51cc61a190188b7b07e437d8fd28acf1df43d7436d8aae156c21880d700e10a4615e83f1195a3d8c0d28b9c8247048c2ca899282471f7456187db15961ff420c8acd13822af44c985990b022a045608beb02461da43988bbb182617c49ac87d3159e1e4c44081d90ede0a5c14888551592374c3ef8733157212ac252836d0b7a159c22187010dbd07662f88b75179a01ec4b1877b0de2113c0ec86d490ab1da4145876f231a4cc456487df17b61bd47138f2b1922403c03880e10abe10bc6759053153e3ff23c9cacf15821f745f58b750ed2270434586990d2e1a443958ac715921bd43ef86df1572110c2b680f3052e464455d8f3b1539076644081d918951cc63ee8beb1582012c540865d157a2b0c20c8acd127225dc475879315921bc4227869121521dbc3b68a9d0fa62b3c55d87c3064a0cbc15e8ac71f8607a4122820b1e9e3d443138177824a131a091c9930b022b042cc8abd0fb62b2c20c8acd024624642f88ba90f262f44564412393261f742c08beb158216645408abd0fb62b2c5618419159a27049ac8cab0e6228a40918bcd182623745e88ac90f0a1f7c55c9381029e17841bf85c70b8612ac254861710220ea41b5836d059e0b3412a8a1c82471f745f58ac115022af45618419159a25dc3c98ac922a61bc441a8bd10c2e25343e98acf157617843e18ddd10aa048c0908ab9029e0dfc0bb47318fba2fac5608abd1586106456684a50e621e4c564869117a2251c3e98953159e1d0c39647318fba2b0c25289c1177623743ef8ab90fa62b3c2ef87430b82171c398872d0c46054c12b82550d2e2872655c7dd17d62b0455e8ac308322b346558bcd1776304c5e88ac90f0a1f7c55c938104a61d141be872f0e621ee4345836f158e16f47124cab8fba2fac5608abd08322b343c98ac922a61a445e88617128e1f4c4a98acf15761d146ee88550e5e094c55c4a298fba2b0c4c9859915021064566858115822fac32e8abd138201744818a2912ee23ac3c98ac90de2113c41a8bfd0a22120409287c28f2725dc20c8acd0f0a1c0455d8f630f2602147f987c294531f4c4c98419159a1f6c5658abd0b022b045e68bd115921f7c55c87850fba2fac2cc804b159e2aec3c98a291fe60af409980850f6128a620c8acd13822b2c3ee8ac30f8625e40548a9d196a32ac88d8a2897a31bc46c24793957a106456686eb0de22b243c28645057a29e436f879317a132d6345911b158d32ae47182cf191131fe345936c9327106456687d321d919863c280ae89a31a2443993411895109e20b86a88833307455d429b8e3a1a4475e8e2716b9036e3ee8b3f15f62d2c4f683a921020f0c1e484e715ca0d443e987db16d22d8c51e842701b60dd414d8b5524ae1fc44c48993182623741b58369029e05440a9825304aa095c41788491416212c37484190b821984268429b884e1f4c3ed8b6301b62bec3ee8b69147a202c1e183c906a22b34572908109ce0ea459f829b0e1a3d8c39d8c5094bb2f5478244278fb62d8c4058afb079a0f2c3488ebd16ba40bc05740db90162bec84080db16ba297405740db8fb61f4c4058afb07862b941e48351159a420427383cd0752036c21389b124ad109e57d83c9159a1f743e98b69147a1f6c5b18b3f07862b941a8908109ce0f341d48c51195631fc1a290d105ee2c8405d935481b71b0c3ee87d316d228f43ed8b63167e) (ReplayFast.packedGroup 6 0x1b16579807380e6324a12cc05b117105866498161183a364c550413d827a05e20bdc6c504b105860b08c1d02f51c1607a86a28d7b1f9402945ed8d7a2bba2cbc8331651058660e85ed00c21c143e385970fbe0582388c1ed022d1af6363852f1b1622243458a948077138c01d46a38a5e47542b5460982f62a8226ac4d50abd17b603092e3006247322c7c2c102a2222484a4555a62a2b9229ccc6d16d5045e25584a51435029e61c81168147029c051450d8cbe12b227fc2c5104d13d619c896089bb25dc5c58d690351131e1c3834305ed014e0298c4f0e222d040298b37189e2cfc40b901e87b737444b7436da4321bb4192882521b50d065cb830c83c7078c73043038a4616248fd41d5905e3e2c2634147a7163d5a08bc7a106d9014e0298af081cb1e8453b405380a6039400981171681004e3cd879d0ebe27bc4f186090025045e02980e50f3a313c59f881316861e343c5918d002a143402f924a81cb039499c8b0481cb045c0a38b4109ea2ce426e8b3b0d12313c59f86f300a61da40ea8aa901ca1fec1ba838d15b60c0c1609321151a42a44bc897f18ae2ea417380ff017648341508b268607045c0a38b411672137459d80e50ff60e3483882bd00a60aac27f8341045e0f6c46181b307b103960ea8aa9189e2cfc2e7860301ca2c5c1818a8c8683014c08b8147168213d459c81d51552070c1ef87830ff60d0459e44ff822e051c5a084f51672014c0ea8aa9266e1e042858b3d06821fec1ef822e89eb07545548c4f167e0ca41968ac3151a163c0e580e5266e489c11744dd80a607545548c4f167e2e7426e8329065a2b0c54683c70b1d1376029877d167a045c0a38b4116720754554834108672e548384341989e2cfc37989d90b9e180c5e08b1704d610843e18979193230bc2a08d2712b908be6f29070828f313c59f8b390de6051a08bc053189e2cfc11786f116761e1404a8116845f0d0459e8c4f167e0754554814716821f4c3ec8b4315b6025459d822f21522a340e587c3064a3f8c191d071062f0af4451422f8d22014c3b481d51552313c59f897f12ee2ea45c58d8521b629f49938b27088611241178329065a2b0c9948a8c845f082c0ea8aa90582014c4ec822f151a0f345618323199e0aac99b831726ba13fc2bb86770ff60f7c34143238afe0c8c155935c879b38bc08c80ed0d9508be2c693290af6296c5614147845e313c59f87c3189e2cfc0ea8aa912f2016c56d8813028d0d060298c4f167e1f543bf81179682204c5a1405380a60f341a08116883f148c38587aa822f045c5a081d51552313c59f8b39083e10cc4bc805b1026366220fcc4f167e1bcc9788b04879b045c5a081d51552313c59f83cd0a461484582903315b6016c4bc84330de6107c59c4433845e313c3e18b3e883f045c5a083cd0a462c140298c4f167e1bc459d8813037a2d0a1e6c375022e2d041178053189e2cfc0ea8aa923921cec1e68b3917aa0e2c56d805b12f2204c3e18b430dd60f8c3d943cd822e2d041178053189e2cfc0ea8aa90cba276499082bd25e22a343d98b050dd61c043e18b3b102625e43448b43193231bc62b8ce51a7e21fc67c87f103de2b0c2f682bf1bb5045e0298397079a107c08b86730f4e0fd220fc3cd00a6162c3fd89ef039231f21e6c9e30a421d7c8e44397872e278c30385210ebe1a0c1f587b0872f02a408b89ef0f4e372a08bc5211fbe41c43d48d088153162c3fd8a9f13dd014e6278b3f03aa2aa4029811706520cb45a08ac3151a02a499b40e58c0618245e08607072e0392054c2bd0a361ec42aa839a80a7313c59f80a91686014c4098b4080a702a45a182bd0752313c59f80530f621ecc2c5875313de1bac59e8a9f0c2e1f0c4bb870106be301c59d40538752146c99b8ac304ce2b6c029852113c5014e0ea8aa9057e313c59f89d9079a148c0298b050a761f542d3834f23822cf459c8a8d0e7627bc34586f302ca1f0c4bc8977193238345c589db13fa06a45d0841f082e01740768538879b181c26e87fa80a707545548c4f167e0e6c0294267877e2e6a054c2bd07860f341e58adb002a1f4c6278b3f03aa2aa45a080a912f2146c6ca87b283ab0af427a8b3b189e2cfc21988131686191435e89b3160a20341d4905b15861f7c56d82c70d461e143ed8b3d045e07543d887b30f7e1cec37a897912ee2ce464c8b8b0d163f0c67c830f03d22c5c133930701be266235ecc4f167e10cc4098b4309ea2cec3c28a79266113d66278b3f0866204c5a184f50f1a1e2c7df801503862fd227acc4f167e10cc4098b4320b62b0c11784f50f261af44608983057a1efe6278b3f086608bc0ea87c28f27313c59f843310262d0c27a83cd0d4608bc15e81d50f621cec5f38c4f167e10cc4098b4320b62b0c1978b390d12285458283c315b60b1c7df84e7079646341e686a3075208bc4ec830f01d61e4c59390fd184a2a3458b80f10842234c7994793930a113c29886f9943e1f0a27acc4f167e10cc4098b4320b62b0c117881126620ab430b82b5164e075437c8a8d0f8625dc2f884f5142a2c1237cc345039648e235ec3a90786350c56d46a38a36148400a90431bba0f2c15a91628c8f0af41a183f08bff1d1c37b41d58dd61ecc6e78db3208607540258132890f0d0c44c4433968210cc2438b408a0308045e04487872a))) (q (q (ReplayFast.packedGroup 6 0x34cc5f086651e1202944b441bd837a2aac47588191c0529fe1e48ddd134200543b481131f4e4b142bf41bd837a0f245df83cb86720af424a938507ed06f647583cb16de29fc50a8aa30de61bc45568aaf0f0a06f25b7d3211fe50f2e47583cb1fe629fc3758fe50f16146c5b743cb879646347f281cb0a361a0c1ee839a94ff2a7447587930fb6285415e8ab1154629fc55387df1e5630641d48fe51016146c9b887b30e761c3455687c31c0225dc5528b8b19be309260cc63f0f261f6c5588a15154623ac4de8763055a418c0c78769155e1a443e1897912fe238c5d485371b761b3c9088a0294ff28545518a9d11d61e4c29787c312ee17c460c932114fe345c07a8617106a418c5574c198f261f6c15e88eb07863f94795878b0a364db43d9870d1d190ac61e582b1064a3e1c7f94bbf879223ac046878b26621f4c555881915692dbe15e87b2964f1e2c4d0491792c626642aa8b050a5e3d220a1c34d07f2061c0a148a192c2258c297862513b217445f0879923e6241c221835f05361da4403477b949a1dea38dc10b16f22efc725431f858247fa17dc58926ba3fec00a40fb8e360a9c5b84057954225b44be832d150a015c18f8aee80af25b44be8aa1065a2a14192805715d6168c4508185144d015e4b6897d020e2bdc550832d150a015c5b786f105f603ec3c987db0fa61f7c57c8afd15a61a44160805b123e44ac48489470eda06760ce800681f725b4550832d150a25f40838af700ae1bc457f80fb1bb224645138aff17522c9a17dc52f0f2603ee3eb8a26800f1b549a08c4b000e03ea02bc443265204fc17d8aee8067015c01946218e3a18821aac58906a90a4638082908db71bfc36d43098f720c223f3d217122d196e2948db48b6316c432d46118b62184232bc5b10fcd19462d886568c2716c4309460f8b62183a25dc5b1097512de2d884b682bf16c4328405382be014a2fdc5fb00a5056e0ad8052896712cc029463b8c76014a31bc63700a518d631a80528bf317e402945f78bee014a2fac5f500a517ce2f98052896312c402947e18fc2014a019c4cb006526ee16089ba8fcb1bbc3f246218d3a1882148c34305211b6e03786da87431f4c1d04c079eb63d72601c08d1b2d2ffe2948c6697df16c45f743cf86860f3a5fbc52f180508fe11f898497db01b49ca47c58d3a1f12006c587001929062c38572920b14bc48249f9850e47c225cc40b097126de8bb8984819b165406646b38e1a4a62332c5290cc903ce0378c18804b00943594001800203ca383c7191ae9034638380d0805300a44fc4027804e26da4b4c02912d125d69ae8974819f2904067449d8dfe12725f5c70720c12f8e2c18f4497370cc48354b998f0e4cba5cbc05f24051b7636e930894831c1c52041278e26049a5cac34325c107fe37d81fe96eb1c6493b46e78fa21b9a5b5c60b1e411d2e320874a8c9711c43254a6994d214e25b4c9ef247923be3ed88ee96c74a244ec4b5da4f622922acc5590aa92d5687689989697438c2aa4b43a1be234a5a0d0f512c52cfe89988a4967b465c4b04b3b9b4614e259cc40b2171041608287a0966f06947cf442b88563c92083c97d16620c944be8aa1065a2a140838c6496632e747d84b2794fa385a2e6c5cd00a51f5e3eb8052937f1f4c55448a18fa62aa438c9277009222842918df1002a142428387ab1c86497433e875313ed0c7e844935d043a0c7a0c2c71924ee061221acbb3086a16744c68bd4863f042c19f831e806300c44df4b2180623a8a58bc03117c5036e01880da90c300c44304b0f8062314214dc031053528360188a0c847300c411c497d806225f251fc031147d28ce0188a32947700c451d435180620d422d6c0310b590136018804c847b00c411e4b0580623af257dc03125f12bce0188c5892db00c44b648ef806223ba0fac03103e92bc6018928095cb00c49604adb80624a6a566c03124ad2b0e0188e6a956700c48404aa9806245ea54bc03117fd2a3601890ce94ef00c48724a3d806244ba514c0312191289e018900c943f00c465e49ed8062335a4ecc031169527060188b62933300c4566498580622da24b9c031161d258e0188b308b5700c42d5496180622c82475c0311565235e0188a9691a700c45ae48a580622d52451c41320452266124834d009522462ad855f0b06273a42ac41b06fa27fa419c71924e5209638c80490b463dda3f2c6890a5e4db422787e4901b227c4108f031f2d1be622786f88fcb238c45247dd806240f457d47c780622b34598928315c91efe0188b31161e1efc590449180622cc45878ab309222d523dfcf2d16a91ea601887dd00a62cc42978a3316d228f42e047a180622bea3cec2c5022d1d8e15688930dfb1e3400a439d8c7e0ce415e83c919c237744499384830b012438c833f0fba148c2d1918d11421a1433e849f030a137c1ce86128d8b1e147d846098a8a151c06289f88bdb00c44f68ae516c6054c0a78116897b1674804441986ea0f4649087fa84fb0eb43654031983a00c20b0c05b122901ce227852f121101864a485d280630184971803115da12f403092e30c121bf40398c610ec6322c3ed86c50fba014c2ea8d9302c245a420c8f2b07a22bd46e087f10bda263a039c07304f9182603092e31b2618223c9c7dd00a5174e51385d30b891dfe3978bed0e59) (ReplayFast.packedGroup 6 0x258c75788eb13323f74717820b064a0c9c38682bd1702235a11dc3af0e861d1411d87eb06c912160f3899900c21cec5668b050fa6180c8e087d90a721f5c2aa8351075e1e841a79071072a235c29088eb064e4e1c4b185811df6155c33e850726ba32943c49134884b2fb467941e780c21cec2ca81e7159a180c2ab843120e21e820f3c70900c103ce4ec89610ba214a44698c4512c628cc56191f31386248c44080731e12241c2388547084a059c472406181e614e42cf89c100c2079c24287af0e76229446986910e1627643c989610ba21e4c29486fb0d7122662e885291b991ebe3d08061114a1cec38682bd0d721ed426c920e8b3f1e8403088a50e76167a039ca3312e601cc4b1459f97661c3415e859f0d711bee20991f2890b018445280f30a721cec37a8e61138a1e1435c8e270df613ec24246fb845a1eba242c4851c810a3e3ec8984837716a446b40f380c2229407986fb051e1ff40f389d913821cec3d082bd151a20544d887b51be622845ce8e4119a21b6c1d4810113c606ec1fa46e5857a226423241ff8df61b942338bfb20d2043c02581f9049100460ff822102260042450c2bd114a1bec4c2932520921ae496687870fae104c59c8eab1141249e37d8789043e0acc37187af16721ae242dc70d1ac903ce39d8061114a079c14780f30ffa1832428c7cf009a23ec905460d8fae2a32079c9c111a61a4459087fd12c22764294861d0ba228347e68915151a1e8419782bd0e1a1f64475935b0aaa37341d788d7133203cc1ad428f8c1a28a20bdc28f02f510be21786b88c1b18343d08061114a1cec3fd89e3086e295a3a7c9630dd62fda306c0610c1a229236dc6fb1c9d1836306860b0d65175e3ef85548a4b01743a741e78a4a079c47545bf886e29cc5104525858215541f3c7df147d079e03081e711490d4e1a9890680c31a745668061026b1f642aa410b871a4c9482487fb0f0e4d1a030c69d177e2b3403089d90a7218743eb40618e76270439f87410d3a2b345df8061021604d21abc68b1f9904d629c87410d16276409a87210682222449187d70ba217021a0c5290fad04d64ec8c45026a1f5a120c68b04ae07b41068850826b14a42e888891f9a248c1d883b314561702085c357138214e43458c450f760d4416088eb026a2c843d0839506621fec50f87d70b9e293c4cd8807075231ea079c0eb021603ca09ac7a1058223ac1ca829081e73a1c4b14061977e1a7456689c10e7625843d087d90aaa03cc09a87fb18720aec0308351058223ac868833107a1018634e87a112c22b3439d89c1177e03cc09a87fb18720aec2e787d90aaa1f5c50f85390e821cfc34589d9188a090447590d107a20c941988999075e0d04403899d13362324470895300c222243948a1286830ebc15d873b0ed2175c3d688b90db60d02120c69d159a1e8439d89c1177e03cc09a87fb0b9e25843ec85550fae287c29c87410e7e311429283790dd209043b8872310b60f9c429892702a223441b842418ff630e415d860b0fb215543eb8a1f138214e434587012122483c7e68c150481149639d87fb0c16173c3ec85550fae287c29c87410e7e1a2c62283650a723114848823a86cb1dc4391885b22f2057a09ac7d90aaa1f5c50f873b06ea0e5447581350ed20454057415f86de0da40a78852826b0b0429c87410e7e1a2c622823b075e41bc4cc40f38d3a2b344b087a10fb215543eb8a1f13822efc29c87410e7e1a2c4ec8c450e76234c590815f01e60dd41ca89e311d60b0409a899904760ea41d883b30a4a4a9c44488df12aa3aec505873506ca1722292c7410e7e1a2c622852f12c62dac4b986ef0a4a251c6a886528a4b23844a985250b7e16dc030452591c223241b7872904ae174a11dc8071f9a266c29a88c906d629ac1b44135a1760ebc4cd8fcd088a232472485370dd22fa41b440f38a722c844e087fb1872182c15d80f301160224927935b1e0a1c6429240f38ff630e415d860d0fb215543eb8a1f0d1603cc046823b026a0ce41e842418a5e258a09ad0d11c9a0cec475896307e20b042978134847724dc1fa83f1069a073a079c7fb18720aec305860d0fb215543eb8a1f0d160054079823b12c614bc120899906cf0d447e74241a66e428211dc5830af215dc00a8495022a3a24689848507d230c2079c2bb241e14943d890e718f60a9412080f282bf1a7456689610f421f5c5df873b02be1fec61c82bb09fa02dc328415f8d3a2b344b087a10fae2efc0af85391642234c3ec8555143e27044ec8c450e760dd44f18b6b12e6307432881b1249e06cc7b1823b133242ec1d7899d133611141b34c1d857a13f22cec59d1901306645e87028baf2384464861d0ee21dcc391872110b6175c37b884902a217243dd837094271eec2df837080c31cd42e082570a6a018242dc7710ee61c842e28151029e284a222c8e111923aec0a7926686cf254c47088c90e821a2c22287bb059e0b3408b873506ce1722222c73f0e821c0c37b868b06d20dac394825504ae05444a488bd1092105c222885a977f1a743e98acc949f23844ac84ab0b811e66228841b0f31256647088e31e120b344a443db89d22684198905b07b506f60de8aa08e2f1a443b68c2884d31c3415c92610f5a09a4101895884d30a9413447098e2e1c243ae8a4e92d31a6434b8c2f11c2)) (q (ReplayFast.packedGroup 6 0x26b47e687a104ca235a0ccc5390c4a25842ed852913321cec95c88eb057e26b446b81990b821c947e683a926421e820ccc9610bb61d0c3a285290e76248c4858e6f11121a64012823a831b05a429c81e712c2176c6e085291382266439d8b210e3e1c8495c85c111d6198c49141698fbe02960f38961133201844e0873b0aaa0d443d08169159a261405287930f1214a44698691110222ac15e832f26e223ac5598ef302cf4c8446b40a5938205a44c287430e8a0d442aa81e712c226646228539075e02942ed83a10fda0d92052c53902d2261456687a106a215540f3899900c2270439d81df03321bd47c980a50d2e1a64393873b0dea3e4c31d81c30e861d144b0816711961fac485823b017600944758c910d724b6c82180710bf2056c0c6423b92c23c3c2a540a5875e1ef446881670e4602947e64167875e1fb41b440a5911226743de88d11102241c31d87430e8a2584622872304ae09543f687eb1b5208ec5c2897323e6151c20a8167014a31320ccc1df0aaa266429c83af138205a44c287430e8a2b343d0835103ce2584030865d0e76234c590869112d63f34440885f0f7a1fb43f5899b120e23446d4836903321ca412b82550476158c31884f326720cbc4b988eb055e10540128546855f152c20480248477258462289630c5a0c1c37b81670a8d077e0b48985159a1e8403081e712c2266439d852712c618d40ef82af0b4e1494385841f227a08ea2d3c73b14ad149631a82af13324414386823a87db410c29090fc847718d42aa8539075e258435d852503961acc2fa8c850b9a0fac1f680b504760bdc4754525a5b601c415d91010f5a0aac9ad42af8dea35c47c981c325b61aca0efc06103ce258429389630c6a1edc0b48985159a1e841a885551382311439d8165039217e454f8a370d02148c43e858d03be1bd46b88f93220a056c2e641df9382095c4cc8539075e234c590820d03be17340a58a7506e215fc4658443055d077e25091050e6a1afc4aa81e903bd103e2bf840f0aed133619388d6881f163407588d7064e0c3a138c40f1d8508ee2aa814b1dbe43742bc88cb0b1a22bc77988d682d301841a8855503ce25844cc89c10476229458287d704e214a40b44271875e13120b4c7bd11a21d0439f87e90cba3114138837106d205a437b89a5103909c63f4865d04e213163e9853884e31c8c262423b8fd21e8403083510aaa079c4b089990cba2704622873b0d3a1f4c3eb85390a520ebc2e3867311ae072c1388525097e133c26690711fc60d14475823b0e4e13167e6862b0c52169a11dc3af0a5219ec1b88153188a131440e89550476268a33dc8cb119a242c4ab854b01821312138c73b04d609dc1388bc106d208bc46486171f9519ce2aa89990f4201843e98539075e1cec3f487d70d3a0d440f3896113823114339852504d609dc1388bc106d2466446588eb115e2952339c73b00c21e8425f907113c609a45e045c78fa614e43b48b210dea3f7a262cc45098a207434b86991042268a2d3c255105e268c40e45258a5214942ee814f0742232c49183710e52171a242c69900490e862948e6f11121a6439387251292468a11dce6f047622221b2c8cb133a0dac1b48151029e1c8c12a86e9100e18a4417423b8d3220820f3c7a1090a01840f3823b00da01bc754423b83ce121411d898d0d65079e39d8485047635c40f38973133201844e085810b32258c46b83650aa60c5c1d0455391a6113c68a8915065e40c4475454f8d22113c89543a18f7614bc3c985f30abe02ec1d08a5f11d50e8619383a1115622cc5c58c8d1742003c1d481b718f90e8617481e91cc220e21b2c59911ae16044b183650a5e1e4c3eb8539130a0c5c81990430aaa23ac1d7805b1ed50d9618b859911ae16044b185a72066410c4c2855511d6016c19388b9122a459c68a8539089e1e24469423b890a079c4b9899900c2311439d84370b4e261411d85810b32258c46b80f506ca0dd481990430aaa0d44475805b064e22e448a916717421fe42238539075a1e4c3c4852f0162234c32a86ca86cb26642cc88d70b02258c07a8553086e25cc4e083651cc243fc46988eb0d22113c15f912b0a5e1e4c41c43658b32235c2c089630a9e266435a82bd01ea37cc3d687b5127e19bc33d83f507f22acc13382ab064a14e42aa801522ce06ac45f8f2f0b9908ee242843700c2079c39d823b06ca14e4339937124960e8400a86b50f1a1eb2339c2bb056a403c038918d03921a021d0d37124962acc00a83a107ea2044339916e86cb0d943fe87af10730e6c38682bd1362012c9ad82a904911ebe3fe84370d6a0af44d886b326b60aac6e54365886e1bd41b2859f8c0a1aca1b2cf9303861a0415e80b6847727040308485086e169c4c287430e8a079c4cc8c450e760dd4819855506a20d9411d87b70d2e1a64393872512920dbc46788df0fd6171a1b2c4370b4e261482188eb2066155402d899b13821e4c2f985390ab64a8c73088d32176185c33e8ef90a363adc49f85cc8477266439d823b0a720d948c6878d13610d9621b85a7130a1e24469904311d640cc2aa805b122a25cc1b288d70b3e15dc4b1852f10711e2637a892e8b3f32943c587c086cb471c8d9851b05062acc1d08810847710dc2d38985208623ac819855500b622e41a883751332311411d86170c4a) (ReplayFast.packedGroup 6 0x1d4415e83ef047224d4133855500b6266c514839b00be0dd40b2875d188a263c4c4890b182629dc8c8825304ae095433c88070ee21cac444884b047a01943408b3d0c6a19ee29389628cf323ac02d899b122a25f40b5832711ae0e6c02f803512e6311430b87ff23661a0459e858d047a076c4b189b50dee0c1a331c1090bfb16446fd45bf8eb225f42d28ab3064a0af43ad929080fb0124389807c856f0adc14391c48b4f01ac8af451780921c4c28b85a31bd228e46ea45a582d625f419282bd0e1a1d643ad85a50b4e16fc47589d9064e217446b45bf92fa0af40b583251fe60ca442e8aaa8b4f2cec32e8a2887df0ea41d783ef206615522d2c325037a1e2c19492910f66146c06d4593857a3d8c6f986fc8af70e241c58ea88ad31634786416b82d626647f9897d064a0af48e1856913262b422b4c97d13323fcc192816b057a470c158c817158905ae4cc8a9d1fe625f40b58ac50bfa072c1588b3b0ad20f764f18399071a27bc94685212226439c83c822e85633fcc4be81cb056246347df851b07ba1a0a0b5c99902d62b3c40c8998811b022404692428ad3204c5674101873204022a5cd390b250aa61f48719057a0aa424d878701a1146638c82bd011a14649a2849a8a7706fc5ce4505857a3784279c75f13de278c2d244e592c60cb454544858fbe2b9a0b4c58102d10d4e2ee814f06a615121ebc5cf1f2217da18ed0890e1216047ab8d0b1d3215dc7ff846d0a3619fa18dc041166e307a13fd0891a16417434042378122258a119c63d04fd08b63e987d907ae146c046833306360c74116935b09fa08cc242422d8666146c11b822d0a4a121689186830cfa04dc5dc447d8a461c643d543eb843a33cc199852121ce0c6a13fc7fb0b020a842ab818707d632940668523091209fa1f5c2a1030e16042bd9329084a3c1a1cfc6f50e122f6c2178e6105064a8c23e82211c590bbe00a8b9d1d7108a617c8bb90d063f6c2d840fb85de4492052c581182a155c6858015173a029452982291d7241d42018ef701f60e7a1f2c51b0f0e1c043d543a1a73a259a0c5c06f00d6184a07fc0110f41029637a8a5280c301042b440118cf60184008896101fe403c15d80a50c062b3438489730be6169c4e0873b164e146c35a8df30a723c1446986eb0a123a7c0b440ff802225842d38061014a1cec24280ff078a4cdc1ef83e50a3647043d88acd0a0a292c27940ff80c212140e181c9002225842d38ecb12e6270439d80ff0fa641c414e87fb072e14e43eb852107d62e749c487b511a616043a7416997ee258a07fc061090a070c00889610b4e3b2c39d8acd02d203fc2c085770cfa3a6428d846c81ff0184052854b12c603fc4e0873b00c22b3424281c302d2234c348801112c2169c1d08555014a2c9c29c866309c903fe4e0873b00c22b3424281c3130a05a44698691039200444b085a707421554765897307d6062c33e87b50f621604375876912c603fc4a3805b11d6410c1c885be8317062c03044858b4e0184341818b8a3619ea008c5a700c2029439d853b0022062c3fd8985090a1a0c2cd85210a3623ac99b83f507e60aec15a8325067601c400a88d707422bcc2aa81130b52056c0da448580221cec030818b0ff62b342d380a5038605a424283c9078a0f94386935a89cb191c4754485839214ec242867d09ca2182242c1c90a4212120c5c0110b4e018405289c10b9e062c2fb8bc105761afc33c80a90d764c0a09ac2c102691aee0e18b9d11a61a440e588d7077a155435d88eb0402207a35dc529018e1aea35fc06103162f0415d85f70a5202942e7801113820fd46a083f9077a4cdc475833b0aaa1ad446b88d3018e1a4435dc3012625062e566801100c2029439d818b0e1a37820c8c5f50bf201c20c5c51b0cf24cdc88340118b4e0184052873b032200449468acd0316139684483390e1a4ce418b84938096378c0384011814a064424984e50d76004452946bb89ca06442d38061014a1cec1ce908906720af4314d3390096481c9ad44e58e1a124e0c885a700c21cec56688a5071a0e544f1822f0aaa23ac29081c303962cdc33e88d7072e16240638b9d12e6234c1a08c42832314ec2d380610e7619ec28d81910c522a5c3418acd23622cdc1f589e3193e0e5c249850509c9064639d80610cf60644386928d15991ad6030851b0e761e1c2c587ab0dea2b3233dc0610a960292339c1c31739198e59088d3014a01844e08acd130a1c2402d8973128e113c07f8c870dd6082c19c82bd2642012c12646298d062a5c1f58b928b4f0184052873b0b4d171e24a935c8b4f30742a5d3370795149628d850b0f5513ce27993370a361a0c1f2870d1be513ce27981c3220d13ce00a851b153e121603882bb26051026258801487431cec49880a5159a1f7c97d870d057a12549ad41698dea3e4a052c0a502d21af21b2c51b0c6e1a0a157c8eb13320c9c38682bd11ae37cc133932084771a5c2424169814a05a414741e7876a20ba0efc523172506360648c3682d306344b18dc10e1a079c05280610e7605a44938c27002a1e840ccc70d057a070c6428dde82d337043868169014a018439d87a1057a4ce4642935b2066286441c81c9252d06366e081690a72079c4b089c1014a26640308625031a0664469869103be23ac46387a083bf18942ed8529057e)))) (q (q (ReplayFast.packedGroup 6 0x1c344d888d31ae214146f982a9012a43ba065c329019615544be8315009a05ac47582bf0036019c15e832503ca234c38082af2642217413342af8fd22a320f2c329019615544be8315009a05ac47582bf0036019c0f282af147d079619488eb02d60afc00d897d062a01340338b3b0fd2079499c8a8c83cb258c312849081970ca400d896312fa0c54026816b11d60afc0338b3b0c4a14bc02d8915128e266c1d78815100e27643b492f1264a3d8c4d8897311a61bac59f844f0d121b54182857080cf0af43ed8c5d0b261c3438c8701160a234c039937115664c8200dc97d057a05ac19488eb057e311402683150bc625cc00d87930fb631743ef82390022164c2aa87d30dd61c343808985167e2c14469805b06f6251c38b80670fe22c3c4c78989132a0eb44448c13048214dc29a8a0e80cf1e4c2e785d500ce276200dc5e312fa0af40b58329009a0c541928b3b01961f544c281e511a60d5c44d932106ea006c59f80d30f62148428d90330fc20a8e4b986ef0d1223ac2aa805b128e4c9c45c83a90ac60afc622811f0ace0fec46588cf11a224f444488df132a34fc2948961054601e43bb85a6854714d42b1811f0afa16dc0c7862b002a0a8c39c84a11dba17142e78e448b6f1b2c4188fdd10d603f22bec151029e16dc42487f10e921bda1fdc8eb0aaa016c4a393271172311453b919102a209442d387390eee12dc41883fb10d61b2c07e8fdc8acf14dc0a990f281a71634990889b057a1e0c3c0912d0c820f041a3857d21fa42bc9518b770f3e091a00dc58d2642072c0f282bd0e1a26c40698bc710ba1e0c896935d068e15f40a1801b08d90d5e19480cb06ae2cea046c05b011914ee3a481ef0d55034e38680d286af27643ea88151309079615e8701051e33c40f28e230acd032e192897d062a01342f180cb06ae0a3c0858a8c86af25f418a804d01964c9429d816b16760ca42aa83af064a25f418a804d01960a3c4ec87010472178c15e88eb057e4c943da920f126a0fe43b48b9d09f2136485784db036606ac72287e90b9a2cf4450861d0a520d5a147c701057a4c847b1885d173a44b463140cb967608e4194897d0022178c2b1816b11d60afc18a88d316421a44147855501961fa402d837b145220544cd81cb0b1a42ec30b86810b9e1fc42dc8991131213be4ab8c130e5a1cbc57d84ef04aa18c2065c329009a0c544be89850bfa072c065865f87ba4c822fec97d065226142aa82bd009a0c5419285fd07f20fc40df83be8bfb0ca44ec897d130a08e44698b3b164200440b58c4506ea1f5c222c3af0d22187485d899b1192254c2228da902a21dfa1dfc3df22260f643fd934721cd0a3e194828f167625f415e804d062a1fa451481cb2642163413383bf25a2314a2f1c97d009a116c18a41498d7a1552093c719024e10d403881c502910e162f385e3070a1e5446a45bf8b3242942ab45bd9b76169c34988268b4f36ec36886cf041e280a2bac58d0ae916960fc821b048d0cf62c6935d067915a630b862512c6163419ec5691445034e2178d6501a60cf2138c1cb0b4609c22c8c813156d1466068808b0a31032e8e280cb0ff515d69ae92c888b70aa408a432982d60ca40de8ab7062a25f419282bd08b6470c279445b82d60ca40de8ab708b613ce40b8aaa88b705ac19481bd156e0c544be8b6f03960f74109404d862a05ac4be84cd009a0ca40de811d84262ada046c7e30aa9013622d84f312fa0c54266898502d623ac15f8325009a0af459f81cb2642470c15b805f0a962cf4046823d023a2e341d38b0504ce47cc2ed8364823b0c54192897d009a2cfc0b588eb057e13cc15e8327099a470c15b854b167a02342c6896300be072c4c289731ea60e2c39b855500b623b448a811d0d06143c3d285cb1d22010c4698dbf08f5047630b866f22e61ecc38088d2811b0af48e1805f056e4c840e5832712e6133439d8f0b0d021a1c0388767206606cc28d87a502861f6c1ec8a4d048e407408e808d0c6a234c29486890dde3cca2a5c1cb0b3229142d3807089e70c9418a804d12fa0af4193841315ca116c0e591c30b320adc522805f271a01c222dc325062a116c4be44cd857a13ca22dc2bd08b613cc546445b8fa6036c94883f10fbe42ba215c07311a50c9e02487190b960a14127431582d63fcc26688ea8537197c09c4271809237a46fd85bd0166116c215404d82d601341948270830f2f540e2838b07e505262c880490bfa198c0a480150a96061c9724271837a2adc3ac821390262ad2026c73b02d625f447582bf064e235c2df8b3b0eb21d745ea875b0ea226140e2823914520e6c1ba805f02fa19e43f8804d0c2e1ffc8d986811f662cf411e85db0b9a1284138829b2559013639d8759130a16fc59d832512fa1694475816b057e0c9c5ea875b0ea20af446b81c507de08e4514839b06ea19e43f8893504ce155402d899b117205943868c45100e42ec3b48b210ee21dcc2ba8065167a084c8c888cb111239bc34c86e1126a082c5268315031e06bc0d9804d210e03dc4b142138ee6094c12b872b21e2176c2f486e910f222544958213062915d62df8b3b0eb225f42d288eb02d60c9c5ea82bd11ae0714514839b00be1c3411e80650d02050c59e85750cf519e63ac898511d616944be816b064e235c5ea81c5064a0afc2df8b3b0eb6) (q (ReplayFast.packedGroup 6 0x1bb45fb457d820a00743ec87d70afa1f442de8aed15f22bd45508ad300ae2bac34582c1116915f63eb87d9003a16f45768af915ea2a84569805715de14a4345928b058218944bb8163252a27a406384430afa2baa2decd87020915f609f8a848ae330bc64c801b0dce2af45638abf15962a74210868b0de614a42a486ad05be3c02280cb1f0d162c6a244cabd0de62b1a201c50105e90e7e31a8576863b07a489140a592c2258c29380a484ff118493f89d28467326461788e323ae2f2a083c02504c23a0207dc5290059036631d8014814f14a472e40a599d2235a00ec7d5003a1f4c07d8aa90fb2148c05386030b2a03647228ecd0d0e0374098857d13de347c5f884890f6900763e98aeb003a1e8455486030eb21f5c8e087d901f62a8402b8af915a60414160839f15ee1bc4348936d15de08cc18e401d8f42041c86180fb15521f643018aeb0c962a8402b8ad3058200748e087d7020a4db45778581046609fa00ecaf915fe041c57b876b01f62a8455487d915a60b0457a805715d6192c861860313de1f5c082936d15de0a842c080a50302012c2018687003a1e943d3923123b1041e08387a085df27bc3018ee70aae06044e7868708161e6c36f410781f62aa43ec860315d6041c5508af515f22b4c379868b05821f5c082936d15de160468580a500ea155c201840b05dd13fe9878ae080f720c403d87790b7911f616184fe884f110c2684425968a1bcc58343e58c96109a052c5810c06155c15087d916f2210c06e840b08da27bc05291c081b31f5c2cc860301b2148c34381c7038227bc2d8850b08f908a65588aa3154e2abc2978625192d029e3018595014d069e3798c7e814f148c0d386870302156a035c06b014d081e28d80e281f71f4c3d089bf0bc604142c28cf30a4210942b887f50fae2bac10386030faa2bd457f8aef15f21bcc5fb8af701f60f9419982288bc726fc2ca8603162e148c5eb4425962e26fc2c0842518110d861678361176e12ac2548a1c8897112c3118dd68b8b2c4c3798b588b7f1bb45ac45b78c32187459a45ab8de62c4a2cec42900e116168e089ef01c245fa2becc5512d915c63018f851eaa16640fb842919e511fe10c847e89b72c8460688d28943204c3e18ab5065a2a62248c53915362c4c5ac8ab716ce2814379832d1842276a222c1cb0b322912215cbe50a71101e345853905a604349b642d1833e0b421fdc61f109100be54a807f065a00ba1eec08b16fd0d9e38e80ff188a1cb4639872e86af2584294871d01fe311442f88891f9a255c49183b30e5e1dfc2ee86d6864726641b38554862b2584182ccdb12e50abe3da82bb0f4109a63778e008313234c38e80ff0f1e25cc0c485cf0bee180c5e0928d12c21d842948cdb114a1f641344189853a0abc18289ef0ebe0e640e4813511d61f641a88d410b360cc415a8a9f14624d740c44305a33224c447582c10aa90abe157875906450abe18282af06822582157c973114a1bbc157876b0e3a03fc34887d702d2247c2ab8963082624ec22185770b8e3bea182c973114a1bbc3b5871d01fe1a448f78f3312c6104c8d48ae4855f1a442c2834f12c2072c3af85210c0e3c2c1179199241224c42c6861711d625cc2aa90f712c50a0e14189d9060a0c541578329a0de234a157c7d7060a182c18a833b055e1f642aa806d13de1fec1ca88eb0582167414187d513821a4403943158faa0c144e080110fb215543e98539188a182c03689ef0ff60dd43eb8999062a234c5908444862b182c03689ef0ff60e5400d87d50fb2155447583750fae090c58283151c8a157c4b180bb0a5e0c7a18ac06d13de136482443058c1601b44f787fb072a16743eb87d90fa61f5440b8ab7021a2d9c589830506520d5c5b0824316b21bcc345831486af0e5455b86f10d220c563e1936d12f22cd462b939f1d990c163e987d516ce1f5c19d82af166a14bc837935716c10abe7268e3f10ca357a141c60b039616fa0c4c071208e0bdc2d58188847317d40c8904305761d5c0f583f883ab09141238719009505ae81a8082819706fc15e87b5241e24d426d81b30356173200dc01b019601363c9860c8037032c3c9801b0652258c026831512fa0c940e5933911364c841ba83dd130a05ac2e781910be60a0c59e81d517c2242c4c787f10fc203fa0eac413080e2b920b5c32912fa0c9418a889b0396032c3c9932107ba261447581e52066155402d8947122a23b4026933912e6197459d801b12c6047c0b58239264a3d8c4d888d30dd62cfc22788730d124d04182932703aa18bc2b74239865225f419283151136072c065879326420f744c288eb03ca40cc2aa805b1336444c1d4804d26722cec3b482ab100e005430b81ab0d023be434185cd047a1e7c2509105047227b435c88a484731da4194897d064a0c5444d81cb01961e4c99083dd130a23ac0f290330aaa016c4a3804d267225cc00d896302d60afc4448955055e234c3be823900221cb2157c44f22560c1436c41e58bea42bc1b28266819725f415e8329009a0c5419280cb130a116c0f281cb11364c844f188c307b90796194801b12fa0c5402680cb130a1f5411c81e502d623ac15f842b0652006c519897d062a013406589850faa08e40f289630a5e05ac47582bf264a042c3b487850aaa3f3c59d41e5930a1f5415e8b050d22) (ReplayFast.packedGroup 6 0x1c0411780cb182a29e461380af002a1da40c782ef148206cc95842ef8e020074967801b0fb23cac3eb86fd057a042c15889f5156e2d645898b6715362ba4379868b0f8625e462b895319061dfc39d9049241e47d426c87fb06ea1b1a158c01b1e561c4c39282ef09e60ac440b89dd15ba109454783af0f8625e44bb8c9918ae23244a988e306be27f46418c79100e1dfc2dd873f186a0dc2177c68b0e49042e00d87d70fb2007462288eb0a7200444e08b051332235c50f8555075e201c4ce899b115e254c641877e819708bc380801d057a032c64a8461193e278c05b8b9d0f6649fc9b240b7997602dc2d640cb845e1f4c17780cb1632205c59240cb845e0bbc00e82bd0e021c8c00d86fd0fa610cc266850502164c9427c8f2b0ed22e7406592b107521c9c55b8b5916262d9c568868b14691c9e38985290e4a1a2c4718fcd12f227a46584725902e2d22219c01d057a1c0439186fd0fa61f5c2948433156e2d645898ad10e4a28d2219c4330e27205c5a244338a521c94279801b05620d0629482bf146a329c0b142ef803a0af43808723003608bc37e87d3114a23ac29c896115ca00445828999057e0bbc266850502164c9427c8555173a0ebc390852901950bbe00e82bd0e021c8c4cc82bf13b2258446b88990fad08be380801d0f1e08bc301858105de10ca117c737003a0af4380878f0e46006c37e87d3068208bc59289d1154a36dc58d8b1f1512275c5808abf057e2b5c34586f30f8625e44bb8c9918ae0d7c5c589fd19060464717808101d6082c37281e90d5a21bc35588070e76186c30b90490cea15e2117c01d0f1e1cdc1a082bd0e021c8c00d86fd0fa61c9c4f08b59158e2d4c548923b155a2c243ec8adf0fae0ebc00e878f0a521054728822e882b1c043de8f49042a1c4a117c01d0f1e1cac06385290a921054380869914f2309c3948015038608ba393c3410e6e007415e87010f1e1c8c37e87270fad1cde00e84cd069a0a3a39ac26707e908be0638529003a1e3c38083af0e56152430383d7083a11dc117812b002603b4370882104161ba4040837704a638ea395c701120e24445c5821501021c4e810820b0e251ca629487c319c625e42ee85d918ae408452a827384e6262a393c01b0a521c9439385711546329c55e82bf02c515c6294801b0de627a42108979193230bc2b882c91a4e2fcc2a28a350bba285a393cacb156228d458647259d1a1a2c58686f3005f10840174341803a0af4380878f0e461bf4452896115ca2c141a0472386724d0c0258cd2868300743e985390dfa0044475878f0036266415f87d90aaa0ebc1a087218e02217c7a4871f9746082c357871383d21b9237ec01d0efa1d4c9924403803a0d0c1ca80d50806466236ccb4516361b6454846e7968e2c7454986d98ba2338a1b5c689057e25e44bf89831932315c46488e112a6238c7248ba90482409c0ac85372422208c425894b07f6174c1b58379022d1b1e62b8ed105cd1afe34c89ba8d770cb460746b5865a2a5233fca89065a2a92035c01d0672160c4c38d3b00d64e8a33dc0bb1729165e5628597151d19e655f8ac7153a2a0455e80c71c15171e2e3801c8cdf18947ca8f81100d09c61a682708cc70cb454d864b8396486c118417582ea098230ec23312f1186e39d86a71a321fea305c5291bcd15f63dc82bf0d52397c552450b8a5e03d46f6419383261cba27bc82310d2212407e87cc883f07b417243eb86660bdc1f5915a87f7186c1fd40418c864634020905687d702ec0f4854718762f221d0c3331a0502765a48ac5168e027456e43098d220c2200ec7d300390db627b896486c31144456882704aa1dbc47b8874861325e4471897f175225dc18482cb0592317a00ec01d15510ace693860a803b00743d042698a521a4437782690842336c35482cf0bba322449c422d993230bc47191d70d5d00763ea801c839b0e8437440279a4e27f4734887d0dd1007657f80270fb21d643eb801d15da14a408281cd15ee2be43488d1b251625dc02b87c30de22bac7f382b90566148c20f8bc10f2e1fec28591bf1a3d07363ec8759003a35ac6b88d1b03d22cc420987d700ae2bb457c8ad3154214a416081cd15de1d2c5429001018e3bd20e6caa11ae2104c0f48625039a24546ec8443132d07362948c2f18ae23847068549116e19941bb823a804f041400e857d21861f5c3ec8aed15ea2bdc56985290dda009c02b928b17c9009e1698af715f21dac00e8aed0a522bd44e490c30c622bbc0139219064a08b429185891a160cd40e6861d114d08b657b8af524320c943768af9003a2bb48618aeb0842001428f87f50fee251c116836d07d6466a013c6ed0ed614a44e4897912fe25dc1b08c99185e254c4718ba906be1a3c30b8d27059e29f48448443150a15dc64785890e822bac3048bcb0bba009a318c6ed0ed61894482845308a20d8490c8325099203ac7ca86a30d8e0b34167899d18d50d864bc897712a6238c1af868f100e0ec41d983608c3f2dd4118461d8d0e415c3f990e6866b2dc419a871a8c1b1dac37685290f8625e44bf8c99185e254c4718541175227f4303860d058a284408b889f1e7a2eda306c607014e182e4fe86e88c0f14a42ee92208bfb173c5e083d70a8a09ac20d80248bc71cec4f786ab0d52059438a45bd963e2c6c58e8b151602))) (q (q (ReplayFast.packedGroup 6 0xaf47e6807321221c6464f40fb875e2fe2057c96311ae03d415f8961018e149c47187bd1f72064c48a821505a20ebc32a802b05ce09bc0bd40a98c4a1a8a035c01d057a1f4c054806b0eb21c343ea8de1012a02dc1c280af022902de3ac89e4815f1f4c054806b012a1c343ac801d1bc20af46f989b104862e7436d8e41020202da04ac01d0e1a1f543ac89b1012a08ba054c7d3003a0e541a18647195a1f6443681a513de0bdc3fd82f504022f040bc813d007e0cd41df406b8fa6007415e80af015203ec3ea87d90fae430c085806b1c262d3c29c89f5156e2d6454d8b61021a2ba44e586ed0f8625e464c8c5711c6391c4fe8c830a6e04c45688339026a0f4449083f90e7627bc0c08d2f0d5104d600e837513c60b9425f81ed183104c63768979193227f44c1836b04821cfc50d410b803a0af42668587069a0e14085871b003a161c08583130fae1f643e991130ca20efc2bb83f9194a1fdc722410b803a0fc41fb89e30fee391476684d902621ec47898ca880d7042c00e80fb0fb21f5405480af057a04d4035801d0672205c943801d057a2d145558b4716922c1c54791db21520cb44bc897f1932315c5d48a11041607540f48bc905ca1cec20c4135821603ec3eb87d90faa02a405787d300363cac09a81150e7629b44f78ecf02ca104c40b90c3168a27745a38b491d0a2a3c5628add204624e45dd8b8b02321dfa09ac817250e006c3e1897717163cac7428a8f158a0464158410b803a03ec3ec80a90fa60af408584cd0b0e0d34141838513c60fe463d81bf0e360efa085c01d01f61f540578b2111a602a43e982bd021604d4035c06b0e324cdc6fa9084826b00743e980a901f61f5405788d31642042c19c8a1f0022229486182bd12e61bbc2648113026a0f441fc8c7b12421d844f78181063222448fc81d4826b00741cc87f7039e3c1c1fb855f0752104c0aa88068217235c47587d90aaa0b0450f89c10036266408590bb1ada046207dc0a9015e1f4c00e80fb099a1f548618385026a2d3c29c8b5916262c948f18b61250e0acc43d810d0fae0bbe2948ca085672d9c55b89f50a72006c56887c3057e25e464c8c2f13fa2f2c69381ed12ba179c159887d11c504d60548337072e02a400e80fb099a0e1419b80af026a21ec3eb9287102e0bba09ac7d7102e04d219bc0af0faa03ec00e84cd070a02a400889c113b20cdc46943858e0e116a19bc961114a25cc57286ef13b625046208b9f0fad0bbe5a282e18a522aac5a38b0723b62b743448c431e02217c1708336826b2d145558b47160e2b143448a3481f702a405787d30fd203ec3ea90c3022a1cec4f78165026a2d9c5a7853913ea2adc5ac8b2515362d8419680c70dda48644bc89771932315c50382ef204627f4173853d06020e1209ac1350fad045600e82bd0e32327c4f1811526b61fec92782ab24f104d63ea80a9026a0e5c05790c3015214a43ec881707bb2d1455591db151e2ebc196816285df0b142f14135815e1f5486180a911d625844ec88d7026a226207dc0af0fa6007407d8539156e2d645898b2523c62a6c5b09287215200b4433832d018e1a244bc852d0b9e0bba07dc0fb0fad0a868618c45114a23ac4b9896115ca00444e088d711a62c8437789db2726031c79b8939128214b4295844d179a2eec6208a110e5e1cb473a81d70986143207dc7d5015202bc00e82a10fb203ec1cbc81716310a8686188a511d625cc4b0801111ae234c3778c6881f713cc29492870dce1b6440b8add160e2ebc62140a9815e00743c780fb0152180c2c082a1053a155c1cb85c7199a4e221cbcefb07ba329207dc01d039613341a6858d1fc63c2c83840a9803a1e3c05787d30faa02a486184c5156e2d645898b2523c62a6c5b0928701f600b419680c7243217dc296897905df326462b85e3108a1fea054c7d705de171c00e8339015e1e3c3ea8189250e430c02582bd01522a946db8b1b163e2c7433f8ad724320b044bc897f1932315c5d48a7d1422110c1058577048a19dc0f486ad0c362f22054c01d057a0ce406581890f1e1974010849509d600541cb851b0b1602a459b868289d7007419c87d90a521e3c0c492872186012c15e8769002613ac1eb855905820b3c1668aad137a2a8c557842104d21cfc3a08505128e32646178a170bba1512282c52914fa2844224820b1042091437481e90bba20da275c529003a0ce43c78189250e430c3e1897912fe25dc64c8ba9000613ac5a88b53155a2844180820b20562b7a275c1890f8625fc5d48979193214a400e878f057a00bc27584f98f8625e461780a712ee14a400e8541060217f4306893115c100be558802f1619008629492872186238c44088ed128e25e449c89070f86000c1eb802116a22a4455690a91611008601084eb95462abc5e58a11086707a410581d48043029c4fe8607065a1bdc543802109d50f5e35a8ab085df02bc00e878f0faa062494390c30fae006c3e1897912ee3264617835f1716000c1eb852905de238c39d923b0afa19e21ebc01b0ffa36dc58f89d7157e2c745448ad71e5639241868c7907990bbe617801d0a52238c91d8f2b1262173c1eb85450842329a117c01d057a004c9ad8de1055614844f18d0920e1062600e8189138103ee55b8b13164a478c54d80fb16c1032e0e183c707ed02be00e82bd0fa6) (ReplayFast.packedGroup 6 0x4544098b56822b204c00989f116ca2a64588832d018e1bcc4f4802712f22b9c617865b0d7902be0098101003604544c288eb12c2235c29c896313321e84057877d057a1c0499292f10f662e34572851b03920604504855483030e2c39a40af857e25844b1852711ae229407f89c1160a02bc4718fb9100a3e8a08ac013026a004c08a817996ae04f64098b58822b040408a88ef020204543be88130026006c09e8155a5e22bf209ec0131b622c448a189ab13d10456009810b022a04d6592811d90262c8a08ac01b023a204c5ac8b671d062a6c568868b022904760098acf16ae49b454c9129022b0afc035410b80260472080c0b701d103ee2f5802881d3004c51340b980262bf205bc2bd0672032c5984095809613d2013c68b0f8625e464c8c570a82009c706406b818e058a034c267002a070c1f9402f867600da010c619128900764e088d316421a441ab40178a6a14dc411884b022e0fec2e940138026005c3e98094802f005c00e80130eb21c346f08d650faa0af46f989b10fae02dc0178c9f00d2278c25d87d30ff604541b1860f01d22e74979817f197602e200bc01d00261d643868de1057a37cc19c933707e233444f1401380d6004c01080170202042c07d4101803a1e3c80b804b0201042e00b801d00421e3c00987d70faa1f4c00d853916b22b445b38b13156e0afc0d34017803a00843c7801300d60ce40df87d30faa2d848618539166a2d6458986ed0fae14bc00b818104822c9200bc06b166a14bc0df8b61089e14e45b3818905fe043455b896b26da247c00b854f128e0cb43b680678c4e001a010c01300d60084017806701f71f4c59a402f8fa600ba033c7d300cd0356861928712a101a600e84cd08b5019e03580670042006c00987d70faa14bc00e8b59169e2b445b38ab70b6e0afc345888b11c622a44bc92250f86133422d85aa80cf004c01087d70faa14bc035801d0a7228cc58288eb13321f6415f87c7099a019a010c01300d61f4c59a801300d6007415e83390fa614e45ac81bf16c21bb43eb8b4f0b6e14bc3ea90c3002e0e546a0810b0c8e21b4592933713de09046f987191625005e0c4852f037e2d8429c801d057a043455b88e30d4624244bc80eb089e1f0c1ad8b13065a1c6454d84cd26b5004e3ec8021002e00743c787fd01aa012c080801b00d61f540348f2b01f627545958ac1165e2b6473c8aa716062a2c1d786f30f8625e44bb8c9918ae238c1af8b8b13fa320c0408e2f0232082c05687d71c92182c63c813523821b2c0098c111659040600e8395195a191c4368133038627bc873893681f71f5c312852f0faa007400b878f00d61ff401080d500d20af4795813d0e0203ec48481010886082c3718f290ed2004c0e18fcd20920ea429089e307e903ee795801b01f6440c56f40fb82aa1a2c56380fb1521055656580fb15290406795801b0a5e02a44718101224104f686191d522a5035606a801c820322e44bc808109121f0a00bc7d900d201ac09e87fd004200bc00d806900d61f5c3898f2b002e1f5400e81550e4a1a2c38086250a5e238c484891512f2110c3e186df102e10941548596805f00741ca8343195a191c43687d9034a27bc01783be802f1f5c034806b00421f6400b852f0279005e00d8f2b002e1c4a017c01d057a1c6464f845b13c60f42010c069003a0af4035833902f206243ea81bf2186040432e878f250e1f5c30585bd005e2d445968ae1161618941208229045e0b0425a8020848309bc00e402f82f201a43ea81bf00d60074080878f0fae16f4305928721860ce43fe8241219612d43b5913f04de00ba120c17900d21f540df806b003a04043c787d70b7a182c94390c303120ce412089d516562cbc56c8b0304d21cec1218aa704df0e540024243860213e462189391cf909060bc80690faa06fc035801d02021e3c3eb85bd0c164a1c861818912362c3456a8b09139a18c2117c5bd0c16197486182bd04520b0401082651f9906fe837801c8313007419c838d077a31ea0bcc01d067201a415e806b0faa1f643eb906f218604043c78603069e4a1c14e8181045205e45968ae115260b04196936c830300741ca858482f311fc94390c30ffa08a410481d5041605e48ac876b234a0f5c160936c82f330f44a68ba9115225fc4cf87c30cde1392080c01d0faa41bc3eb87d900d201ac0808155902e2d1a080c101027b205c5944101a1861c94389852f102e27743188adc80d31ff400e806b12c61f544528b0502022584293813d133205e446980690f1e100c57288eb057e222c62086d311ae03560e5865f073501a60bc88d3133201ac4b189610a4e007462289d9146605543b49325099a035446b88eb128a01a20aac06b1466258c4b0852702a905e6035896312c2149c3ea89c10d861dac0c48a3302ab1f64191413d8202258400e87d5160a2294194801d067201ac4b185270faa270400882bd0d861dac7a6818912e628cc38c8c9f13c631ec1fc83a9077a4cdc7e685551be60b044f7886d11d5040600e87d5160a01ac4b187d90fae15542978625027a26641a883af0202234c3808a6700360c8c415891682031b0c080413d803a1f642aa87d5160a0ce48378189021623ac16081008217007415e839521a2021c3af83d0820300743ea8b2111a6062403589630fae189429787d90aaa)) (q (ReplayFast.packedGroup 6 0x1d8a068c0d1150505d60de87930a52176c671816f02ea06fc3e18979185e181c5034175942a2a120b7ca1515ed00de01b8026808b25dc1808484806f004c50a8afc804f004c0bc80130216007c0139287006e01140aa8689144e204c58991e302de25e490c8663003505be64c8c2f046646d467c8bcb0a561d243f581ed004a1532022c013250e2db45888db1144e01143e184a1064a006c035c1cb214608c2022c01316be1a244f8865d12f225fc64c8c57046631248b88cf90a5214b429581ed03de18d4410883f00d62a6402290fd0a1e120a035c0130a5227c406388671b4e133c0ba4037a50e00dc0aa868910262cd47418b1323c6113c7e0802d046624544a3897922223014825819c806f004c5b69129162236c45af8b330d1208cc48a894719da1ffc6064027804e01ac0098a27069a00da035c10b004e06fc00f816f00d506fe02b91b1027e0fa42d0932082df004c4098b611d061a2490c897900b6238c57482bf144e2b441de932080d7004c013806b064a2bf444d803500be4ce2035c013003e2d7c34486ed166644a45b68027021648644bc897f0a82238c5d491bd00d605bc0c7878325e2289a0b7c2bf084e04fa035c01303e6110c09f402788e2042c00f865d004e01aa0aac81316c1024e6ed8702804f004c2c48523004e2db45b08a9b065a031c90c8979130230bc64689eb0c6a08bc34280eb036e04a2013c8130026162454c8b5f065a1bb45138027015e173c0498ce2815f162429191af0d0e34a49ae402780262d7c90c897f17521a2437689f103e62d9422180270c1a0e7a035c013015e2db45b08a9b1d061bb4344832d018e338c03592190bd60b144bc87ef1f6e315c38a82ec815f204c00989f1153244a45af8b33065a031c3768689243201ac489897912ee260416182c5185e17c4646914319d2106c23e8823110e2104023816f025d00ce15e8339019607543c1821d16f61ec200fc013015e007c4c288eb12c200cc3c987db0fbe04d42ed852901fe1554572837b19de1fc2019c01f12c223ac0578033192a2b949a18999057e004c2c689850e024d240aa9069160a08bc2ed8f98812714a43f04033803e14e40578033037e25cc5728d8f003626643d080130e0223ac15f877d130a072c15e834d26420e6c70c885d07de1ecc13380930a1e1554021805b117223b4186847b0416110c33441bf8066007c3be92f10f4104062938f8f14e247ca019c0330202006a068c37b060247aa019c013003e2c1407f896112c6149c29c88eb114a2614057803315ca04044cc82bf23e61e842ed81cb057a0d34990839b03ca0fbc81987210aa900ce2d18049093a03443d0401f802602bc0198793037a1f6c3ef8785042604d400f8b0116362c8c2808ad70de60b0402d936d11722c5490b863f0b1a0ab455f85790752122a00fc0af006604d40de82130fbe1f6c3c98529037e004c5ab926d15ce007c58841bf837a084c3c287df037e2b7c57a805b0c8a25e43e186eb0dc20af41a6932110ba29320dfc1bd0f2614a409a82130fbe1f6c38086c51e5606fc4bc89e915d6191415e834d2642217492141bf80b6440c47141358f0a1f6c37f85a30a460a243d987ab231a0a044fb867c8067004c09a81bf015e00cc0aac77d0e021e44687833c806700cc11481be8067004c0858213037e02bc08f8b3316ae44a46c78acf057e05545888db10de627a488e897912fe32646178c571e62238c62485490d1a03240608033004a07bc79a82770d61055600981bf0efa05520dfc10b042602bc0df8241027a02bc0858213037e09042c68701268632549a49069045e204c5b38b130d1615c2120c0130b1a2d5c9368701268632549a48acf162241a451a822f8c6a15e2109c22f00ad06fe109813d0026084c6e0810b015e06fc3808241144e204c15e834d26422d9c74191e315a221741d482670d160afc3908ae88483204c8a541bf802606fc05742138026042c057926d2252004c1098afd045f02dc00d421380262d5c1098db116221bcc30e89e88427004c0dfc13f08be034451341638026084a057c013015e1e4c0de87db0fbe058c4c2896111ae03fc2aa85db018e0dec49987f082c7004c05787850fbe06f40b18b1b164619fc56b805b12f22bb43e192f10de62c020b1c7930a521e143ef87db037a0454362801b1e56046c5488a9515022a1434592f10681046e29485a915be2b8c345806a822b004c5ab926d15322b9c19680c70582058a057c013015e04544c288a511d6258446b8539037e3e244b98d8f003626643808f1d04161f8c2aa811b117202020dfc013022a14e44b088eb11ae031c4c280ff037e26643d082bf00362c1445280af045e25cc5728efd0a52046c45c81490e023bcc040871f1161046e0638c2f18ae046c73a422f8dfe11842c48523073e37ac29485db0df506fe08a80b70f41045600981150269069e4bc805b239a2b5a08ac01302f202bc0d3810b022a006c0df8229902623ba0dfc0131f122a6458880c713d225e4617865b0fc1069e00981790216045405780130036069c5b38a9b15a21a2c15f806b0a5218d45c291e30921069e00d8813002619744f88acf16ca49b454c82bf018e01ac2948635170a2c4437989e912f232646178c571a4e27f473a817514a9062631a8b84822b004c057810b026a363c00987d12296) (ReplayFast.packedGroup 6 0x28f400380e7022a004c08d87930fb614a486180fd11c629445a140fd8fbe03f208dc0131519045637f800701ce03ec3c987db0f0a1f7c29480fd022a046c40c811d151d045608a811d80ba3d8a07ec01305822d2a07dc013000e2a32073c013037a2a3201bc2e717b21fc2018c2bd25e20ce406581d5043a10b4689402380ba4ce200fc3bd26724bc415e8339199e2e5c0658b8f1a25001e00388a5003e234c344896111d6008c4b98ae50dde00c40528539006e006c90f85270a52258c31a90890f421f8415040a5802626143c987db0a52176c07f8cda806f004c46986ef0d122614622865d0a720294296852b01ce03ec0f6882701fa07bc01b85e90e0503f61c185eb1ee903ee72c8bca81cf004c32e8c45130a14e405285290a4e258c31a852b0a5a1bbc34480c70a7e235c11e8e4b1332039c3548a27174643f40e589910a361a043f8819106ea0dec15d87350aa9039e06380c90e921d1c37b802510d2150410688b919ee0c340cd80fc814b1bbc344823323ee05d44408f331dfa23b44a385e912721d240609327179607b401340318dde1a244b08043006200bc29c40438f760b5c16c8c3e80631bbc34489610f7608cc4a3932711da0afc4cc82c10aaa00c467f8c3f0e7603fc0f487a1077a4c84019403180260afc4cc82c505861eec377868912c22614622865d0176032406382df05ba235c41b8eef0bd2263c013874900623ef472989628047004c00388a5003e234c344896111d6261401187930fb6176c07f802f0086006c3ef855506f630b43f880c7131e235c90b8ac28087004c3ed802f01fe26143c985db0a52148c469868902ea0294063804311ae1bac2d180490df6127a052c013005e1e4c29493551309010e3c9852911a61a240608ef1107900be16085d68047007c00388d312c223ac4528023064a006c01780430a4e14a44b185891a160e7c117845908ba039c00a8223078a1e82021c01b064a2584475804300261a2444088ab130a029477e86a505d61e841ba837b057a0fc41de8554814b02ec06388d70b46012409f861f028a110c4b180eb2255010e34488811272238c4a387a1064a1a2438c933925e20af439d87690d5636f4329402f802625844c287bb05820b0c16282d705b20b540178749185a0522017c01311a61a244c2802f0e764ce43d0402f805e263c3f885eb00523522017c93d12161abc07d85468047004c00f8007114a234c344896111d6261402180230e920e040f782e5116222ac4578ba31102263c357853d0fe1008e0098043000e007c46988a512c200bc29c852308e21a244758985188a1974513933925e21da402e88d7018e02942c48167023a14a431a91af0d0a173c0c881b70eae27040b788b11166255c6208c8d177a153409784c1004505be0638d6f00561a9443e854d107e24440238f7a823b031c4408efd11561a946b740a58026258446b80c7130a31144b1852711c622040ba8871122a241c02886f700462214052919280bb0af41a683268087004c003801f11a622944b0802f0dd61a2447589850f760b0415f85551332289c99c82bd077a0ce4193929107e20fdc46b806f06ea06dc06385cb0086348409785eb10e2017462b8fac80bb004c16182c500520afc4cc82c10aaa1eec2389339057a0ef419c873b261a4a441fb822d11ae12fc0db8871018e008c097402f8026234c47588a5130a01740178a2702ce04743a4838103de0b945e98bc882cf004c2c48523130a0e0c2f580c902ea0b9c29488af0c6a263c8d786850fe2064439d80ff057607aa08ec0130b12148c2388689130a311408e85290c6a46c48d7868511ae173c0db80c7006e15040158871116204bc5d191b5004500de296887d00521ba42a68c3b236900be00988a511d601744698689130a1eec15f82c3058a2664513802f11ae031c01b816700521c543a4838105da2f4c41e4167870617ac0b3854680bb004c4698689130a258c2938a2700ba220449c8907115605bc0ba883d0e9204720bac3830bd6063208ec6891102241c455816f127220f408e87ed083d05be0608e930fde0b9a08ec689110224e441e80290fd647ca02ec0130d12261462282c1057e0b0c162855513320ef402e841b08fa047402c8749070207bc41e8f391286263c10a91ab0fe10476211841b0e06009408e83830bd6059e488890b042a263c17686a70fe1047638180250c7101760b38527018e00de99d8cf4800f007c0038aa516362c743768037164a01740098b23034e1f0a02ec0570036256c33f403780260472013c05d0dd2240c4108511082e112423c40078026007c0138793037a1f6c29490c3000e2d5c2ed8dc101a222244c787f106f600da068c1bd058200de3ef8ade800f007c0138037037a1e4c29492870fb6001c2ed8ce31b82430c0b787df01a2485c00d8f2b01a905be3c981bd0fb6001c2ed8529250e338c6e090c302de05d466d8aeb039606fc1928c01003506fe3c987db037a001c29492870bb6338c0b78dc1218605d466d8aeb0396035415f82bd069a338455e41758a522c2c596842119fe2f0c16c911c82df2a1c54587c51525001e009928721861e4c2948b111b622d7c5b28a35005a08cc5678a99122a251c90b910b0e2e2ccc8c28627000e20d201bc01f004e00dc376816e806f009c3ed80371b82007c0ba419d924a))))) (q (q (q (ReplayFast.packedGroup 6 0x165429192f12672008c1a585610a123d4c47c846e80571bb421585f117762f3429781591102101c15f82c315a20ef49908a9b26b2486426889790886113c64c8b130b2a08b2004c0130072001c55a8b5f16da289c01580a30b0202bc5888009128e253c5d48c57118225fc8548a99046a0e6c9908acf06ea0ea415f81a905ce03ac05d904c8013004c003803901461f845af86890dda00243bb93410ca6110c1078231159d00260098007014602bc588803916be1bb434493270e3a2ad411988c902e2267445d897b042242a43298a99001208d41cd844526422b3c1ba9033075206a457381971b5108ce00985810d1227c445c897921522a6411a839b088a4c84567837520660ea415f81a915ce0c34075820d209a02ec17388ab182608cc44041718026001c05180af162200e45af86ed0d124c9c38e8ab513e2315c4648171042223044c190a9153208d41cd8445159e0dd481982bf05ca2b9c47181ed0467212c6d441718dda194c1058171001108460098c571932001c05180af162200e45af86ed0d124c9c2c0871d156a1da4400823310e6082c0048181159e0afc08c81a9153203ac1cd8dc72099060600380af057a0ce411a823103aa098c0f4897124d22f22004c8310302306c0048e47057e0842119c01308861b3411890bd159d08c62c0857726ba34a490d41818026315c64c86890dda27c43e7883112be11f44719027117a07b43a68bc88147004c01c8b5f1666060490c89770be237643f0402b802600e45af8c2b00262d9401c8b6d21f2289c5af86ed156a001c0f9844303020884051802b133a25ec90c422d8a464ce41a5873b1145028e2c0828b037d00ae3768653041605c42218581045a00ac45c8979014508b600986ed0e2e2c44291933906961cec209902317220562051c0130ac61bb4329868913e21f3c41888e904262c448548449153208d41cd844526422b3c1ba9033075236ec3658ae7117a028c18f421388e24ce410984550e7624e42558846844316041cf402b8026254c2b18653041605c401581590e2e1cec99c8b1082e3004c315880707520edc6678ace8057004c64c89fd18ae1a244f887cf1062212447482131622112423e88e3117a00ac5248e1d0e7e05c437b421388e24ce41fe8d7a8303004c221803916be1a243768007230a1654291933906961cec20986a9176a4862057c0af206e4ce2087c59525e244ec3c140fb8f061eac3d6851b01f502b630b8eca8073004c01c8b5716ba204c5ac809315e900e60098039015a1f6c54640ad802600e400387db144e1df46c78701057a4c9497888ef0f662e343ab8813021e146c0e48181162210f437987c312ee2e2c2a591308073004c00380390f2606f40568a3d0f0a1f7c5a5866120de03543278b551682008440c805b053224542cb4021802614bc9368b4d00422a62056c0390d8a0414049c7010f0a191415e87b314f22dea01cc013000e2a34513821310262adc15e80930de62c4c2ca80388127452c56882bf16ce08843e18b1322962b4415f870116ce1a2c4fa897912ee326462b88e3171627f45008fc31a7e10040f481ed0dca082c1868cf7075202b4990882701262a6a110c68b023a040c59a85f31e3610aa109c013144e2a340038ab516da49b48378acf057e084c3798b11023a040c06a8b330be62a64054c0f50151084e0098a2720de2db455a8a8d000e084c39d87c300262ad456782bf0e0225e44bb8c9911c62e2c35581e904421b94105821f033633dc2c0935d1d5d0886009811d02062ccc29785f28427004c56782bf057a1c0432e8f630f6a1da45ce87a315ce10f43e1801312f225dc471835f1716201c717861701d615945998a470af10116009804483d70a2432289b3266107963c29324837f4d742bb41a780b62b4a087c581021d066e0098acf136e0994186418d8cfa3be434084670a42072421d8f070ac1043e3808f0d0efa33c43c88d0f20be4d74087857882df1c0439d8dc10efa3d8a08ec7010b2a148c7b792a9023a09fa0a2d1bb26b90476605810f1739040e081867325e1045628d80fd8392060207dc2b50029029629186ff0f550176582802f1101010e1c081ef1e71001e02187a10026017400d82ff008626144b0800713b217944758c4501f61ff43c987db0fbe14a407f89c1160a15541bd87f1131e26244858c1311ba4b0c46b84e914661ea436b88c50b8613c48c88151052e0eea02ec0430f42010c4b08007114a01744b980fb014a1984469405d808625840038013130a27642f288eb114a03f4469868902361e4c294802f022a373446b805d08b5045600987db005e03fc3c989850fbe15541bd85a90fe2235c4c784e9158503f6009898511d6046c3c987df0aaa16a446b80d5925a017428c4043828a004c0038b5d000e03544b6801b022a010c073928702361e4c3ef881905c1039e27a80fd0095010e00980d5000e045400d896d01ce0cb45888db1169a2a6437980fd16be1a2408d804305de1e4a07ec22116620f1c83f40d5800e045407380fb0f261f6c294896d0cc203f406a41158026001c08a811d1631059e62e8592822b004c003811512da006c19280e7065a1c6415e892d01f61e4c3ed87df079214a486193051a7640746aa8a9910320f7208ac115028b001c58c8013023b206459141158026001c5ae8013000e) (q (ReplayFast.packedGroup 6 0x229413b800700b622e44a384db142225cc1058595006a1c645c788d700ba459c4cc4033800e00cc098405d857a0ce499b930d03aa0c841f880cb00324072021c77d057a1c0499287b3022a2e32019c0070b0217cc31a8189073e06341174017801223ac003811b0fb62c1407f896d13b209dc3c985d5114a010c00b89630a5e01744c487f106f61f7c16d40178dd61f6c01789c101fe276413b87930baa31143ef83670aaa234c1bd86ef0fe225cc4c78991131200cc457888912ae237446b8bcf0a6e05646ed801680871f6c0178b05138203fc4ec82770f261754452804312c614bc42f888b1746237c35589fd06d6199c0f687df0bd9010e3ed802f01fe1e4c13b8c450fbe15541bd80370fe202ec4c7893d115e010c354841313ce06fc46b85831bb6062c4b94367982a198200bc1ef03da005c3b78366873300243d04397a2ba26621cac83b092a466a0c5c93d1a7e1aac354870303da105c45e847d1111004e009818a871b004c25040d38026034a0c2c01303090e2e0098656870b004c309436b80261ea21b1c01317dd0d5e00990de869f004c5234341802646120f9c01303e508fe009823e866f004c31043358026488a006c01300190ca60098d90864f004c32d4319802636c2189c01322510c46009929085db004c93642eb802626da170c01322e10b7e0098ee085bb004c5aa42db80262d2a16cc01316850b5e0098fb485ab004c5a042d1802640fa162c01321f10ade009910a8567004c21e42b180264422150c01322850a7e00990e8853b004c857429780263d4a145c01313e10a0e0098b6484fb004c567427780262612137c013156909960098a9884c7004c591424380262d7a120c013169908f60098b6c8467004c588421780262cca10ac013074d084600983a4840f004c3b3417980262d5a068c01315cd00e63a485fe8013002457a800902f21f6c01c90c301a22d4410381a70422285492f42118f264db45954207802600e40bc8009155a2d5c00387df15be016c45c81a70c7e16046128ddd0aee03ac103878b0aea28540714207902226841d481a9158d069e0098b5c82f3004c0048178833f4ce481b810e828b0dcc53a8578826317cc2c082068067160c15e80328013004c01c8009168629440098145037a00243ef8b4b058208443448793000e315c471852f16824864098816506f2320c0d382e68263004c51e87930d1206f416088e30a5e2d0429b87db16ca391c5a689f112fe04c45d4819f16a908460098009028a06f43ef8a6f169506fe2ab855d0b9e02ec01b41a7953202ec4f38ecd09be18420cfc3c918ea224c4b78a7e828b004c0048a8c80671c1c1a683e91e46012424d821718b500ae00982c10909002601c8009037a00ac0198145037a1f7c0d38a50828b004c57e8033802600243ed8007007206f401586ed0f261ff40198dc1142a0af40a2863f0b021f7c1ce8577197e110c0cf894710e623fc105876910221f047df8f53053e00ec3b3851b16d20adc88f81d4833f1a243768c9918de315c02d869f1c8e238c0019023204e2b540f68537082634fc41085570dd2173c1c187f0828b00ac5288a150fb6370401586890dda1e4c32e8c9918de016c0018bc920460514471852f165e2c0c56c81bf032e2a2a0a2c1ed03de1f6c6e08793058a0b6c3f893a70bc21ba441083e50fbe2b52019c009000e00e40de802b0d121bb490c8013142a2c443ed8b6513e21e4c4bf8977008a2ea45c587bb0a5e14dc29a8717166630943ef839d01d62b9c56781a904fa0c42015caf7005625e450a92870f8500ae0098b5f00b61f7c57040098026289c01587e1042a2adc108802b0012001c52889f50d121bb464c8c5700b62ba40cb8a9b04662cd42c080af028a2c4c8548d3f12fe25dc62480330a76067a019ca9b1bb63e9415f81e900662b420cfc6890cba1c0c0cf8f3111c60b1423e8027082e11242538858846708cc90c419f8f76067a119c9770be225fc5d486890dda0af429788811e6230149ac82bf15a2134419c844f01962c4c3c192f0842b204c004421386724cdc1d183f08423002401c8154828b16045c6860503920e2c0a28680833f22f40f6869e805700e4003802b0b02067c2f982078c6a088477c8ecb040e19f20cfc0070056160401c800910262d843768b67156e27d46e090c3057a067c45c894712f2084458990a9153608d41cd81cb088a4c840cb8ad106ea0ea4574810d03520c34075820d209a050c05d8071063e00dc13588bd0bbe178438142118026001c2c0856316ce2adc4fa8dc125e24ce401180a30ed22a6c20984310d9e28043b38939128609ac1428bbb042a00c40ac8bbd15a2084c25282bf11ce376c37b419f8b021bb44fa865d1932254c02d8bc913fa2ba40f481ed032e2a6c0df8b1325e200c43b48ad1177a0afc252819e837f1bb464c8bc903da254c0ac89fd18de34fc854819f12fe0b1416d8c49004e17843f8419f98ae25ac6ed8c1882e3160424a81be8147148c9788d83069500ae01c800910262d843768b67156e37048618007166a10ac5e68b8b0be200ac52880070be62cd45b086ed16ce2adc6e090c30cba326402d902317922ba420981e903da028c5898bd1089e0f9438b876f10e6082c0b88197873611148194171966a0af454d81d500020ce42b79245033e18ca051c013000e) (ReplayFast.packedGroup 6 0x3a432e800910260a2c137824304c60c4c06882c102060b1414186910602217c48388ab12ae39a499c873b17aa1cbc39685f904a600d416f84c304c1040e38585230ea2010c0ef81c30c760aec0c8868281f703a40b180090236034c3f080171026090c131823301a20b1414186910de20b043e1897912fe315c5d486d10416034c31a870d057a03540e5858d069a1a04937819081ab012c132824903d235ba069c635235e034c2fc8bd481a718d48d781df05760642061c2430466085c1628bd10505005e00b80e88153019442d927c802f046c00481310d7a005c2aa827711d614e4469896300b622e44cd85f301521f844cc89c12176459c30b8ef911ad005e004811b02621c24061823d048608cc1a086f10f8625fc5d48a7d002d030e004811b0d7a1c244098b61156e02f65898ae90de226ba054c2bd0e1a0c5c2f98709067201d40e581c9092501d61b2933707ed010e3a880fa802f1f8414140098012005c3d040238b0218fc3f38e9f1c9a13ec07140178012008c00b80430126234a021c00900461f6c58289c111d600bc00b87930ffa229462282770cba285401b89731332206c37789a3134e175c1bd805b1172251c38b9211105e0eb42c7830d041a22f201bc3c907961e2c43f40238046002429c87a1002e0024475800720de266415f80d50aaa010c0cb8075160a040c46b80a912c5008e06986eb001214e400b88eb114a09dc622800711a61a24377897301d24bc499c80230ed21cec46b810f13320afc08c8555033e270435e924f023a173c807826b006e0e0c05e89630c4a14bc9c38889076e0ed44918a0b0b8102f68078595028a4d4413340378fe200dc4c78991017a030c457895705ca1c445de411d857a148c2ca82090cfa2e3c2d8411991d60afc99c873b25e21da413b805b06f60ebc45c899b100e2e8430b89631d9604c405785cf0b722702087c01726721cec9788769057a0024452868911d609dc0038339003e032c2aa87830582016c1bd89c11336043c2e785f3172e16e46bc410f801209dc4758007002e007c2aa805b13364bc419c82bd01961e0c4e08595021e2e3c02ecd1300b9007e2ca801e81a7034c1cc411596f6229a069c0090a72005c47580070292034c08a896301aa04644cc82bf0aaa14bc452827702de010c0cb89c1160a235c9c38e7f10be20041db81ef03da255c397817b09522ef208cc11901a50356004811512c604644cc800904ee23ac02d88b922ce235c00b800701aa06fa08cc0b7002d045600b8009022a155403ac00700ea099c2c0870120de04740cb8f0d0232083c2bc86010c0a10ec783855c82331c0415e935d0426331208ac00904ee23ac02d88b9000e005c2c0870120de04744cc8e2f010203ac10585790dca4d749a582252461034e004853901a62c844e080ff114a234c3448149002e23ac003811912c6189429781150aaa057c4cc8d4d12e6165438c801e822b00244b1852f0c4a2c844e080ff114a234c34488eb188a0b0408a92a70326173c46f86d68233002429c80d31642270407f88a511a61a240a4801711d609dc62280070b0204642aa819711ae05c44cc82bf028e173c807860504d6088c4b9818b12aa263c0ac92350e5a1fc425283830dd2227c79e8bad076e079a0c5c8af1bb6062a111c2bd0a464ce438c8b69028a0ea41338bad0c7a082c88f8246828b09ec1c492bb0cda05120a3c007002e160478b8267002e001c2c08f17032e08240b882bd041e4d7410986870392038c0a342138a424922107cf170d0219f40e481c30a420054819807104ba05120b8c171077a0e54231915c8413065c2c082bd25e24ce438c91af171e4d7413382a5031a00ec819418d86e63adc7ab415f857e1a2473f8fcd0326217c0f781ed076e05ec4ab81588233001c00b85810012229434488eb04ee016c1bd894713360464051810f0826173c5be89da8233002413b88eb00b6251c53e84431422082c4cd88b90582158c4528689002e31144b987170892054c4cc83af023236ec85d85670c5613da0a9c0070b020af411a8339009615dc0ea935d0c7a0f1411182130411043e8d7852325e21c6430b935d17c642ec155839681a70024469853901a61f8c0a4800912c614bc312871d114a1a2400b88eb04ee311400385550582016c1bd92a7110222244a388df1272262445588cb237a2f3c0f781ed021e173c80787f10b8617043ab8747029e054c4a484052672057c3749341101a25ca087c00904ee23ac2aa805b122a258c0a48017000e043c048897281a71f8c0048007002e02bc4b982bd11a614e40a488eb114a09dc622855506f606344cc811911ae11141a691c526420c84069911300be0a8a08cc05b117202041078689128e4c9c1608119079a212429a841711023ccc4558ddb00710c86004855504ee23ac02d88b9133238bc075837b000e005c0578581057a234c45281cb088a0d3477c93210286034c31e8b8d05450636004827711d6016c4a38007002e160415e88a511a61a2411a82310672342c22187830daa082c0ea818103d21f244a14149831a040e00480170066258c00385f311d641bc0818999029206fe15f8701057a09dc02d83af11720c341878ba1041603ac46b86e50b3211148e292a3209906363f08009002e00cc00385f30292045615e800911a6258c4e0801711d6))) (q (q (ReplayFast.packedGroup 6 0x1bc405482631e021a44141870d008502a612182330de20b042c08f570aae3a6478b80bb194a10dc25b801501ba0ad414180a900960994854897912fe315c5d482e914221c3489340dd8ea21e0c39c825f2229026e074809b02360024384870b0022010c01a810b0193032411e80d795d22a6c2d48b248193182c06082c110260a2c121821704ca098c16282830c4a031c3488f8f063e22247e6845306f20ddc491866510a5030640980d08137002408d80e900a716242918d350cfa07249ae8bd5002f0ad40ef40118d7a014c29c88eb04ee002400b86f502361554160837b01de063c04d897301ae173c2f985f912c22f5406e89631d02149c06080c90f4209dc2aa837b05823114069801113821fc44c78989121639bc4448c1303b61afa06ec19104ee016c45c80dd0cea0aba06bc11b01de18ec0298539002e035c46b80fb0206005c029853901ae235c08d80ef01f600243d0863b01a6047207dc63b04ee23ac2aa805b11720dec16080090dea03742c08961018e0b9c3d088ab01a602dc0e18c130d0626646d48521075e052c207848d0b990376685822f14b6266206bc0530012046c00b88eb01de026c3d080090dea03ec0e080dd0c76022c0698a970a42046204dc2770aaa0dec1608189007a258c4b0809b0b9e243c06b409b807a062431d809b02071e840e18af281df014c47585550012005c37a811b01de040c2fc8bd51f261e82081c017173a014c13b88eb00b622e429c80090dea040c46b810713323f4400a827711d6016c45c80090dea309c4b19167253a2662081c053002e2e7413b88eb00b622e429c80090dea046c07d80dd020600547e88999020f24a404041038a3618dc54b87a081df2e7413b855500b622e429c86f51d6a258c532899922ce035e46b809b82621e82029c6bd00a501de18b90330735014e074807700a62cd411e8ab715d2016c48a88b906f6043400480170dea046c0698b6701362a6c06b8b1301ce2b4407a84730ff22c94105811d0c2e18ec51684431e51035e59a823d00b62454438837b13ea148c01e8b251d06031c7a3890f02ea0b9c324831f0996173c45586970d320ffc60980ef1375026e03b80090236005c0698b6700a62cd411e8ab715d2016c45c837b021a27d437a86c3020604c45928e8301ce4c8456883a91a863d0c10586e503d22f3c4558c1306020da434b869904aa144a029c077047a2adc574805b11720dec08689f50012005c37a86c30236062431a8c2701f6012c54d80e9062e0af407388ef14f2026c5688b67002a2c940e180c714aa22ac60981070afe119c24680530752035c0d583691a8602842e6825504ae144c2e7852b186d014e1fa81b502fa014c10a821b03e9041e37a8c2714f2005407581ff04161fe203bc07702c503765ed85f30b3201942ad8e6124fa03740fe40778236005c03b80e881f7163407d40778cba0024069807710260a2c10b80d1020e098c0a2823302920994073827d05661cac70a82df05420de41bb841d04c10526409800900ee034c068810704c6051418980f8828f34cc5f0841d047503e611980d1058200240698283042e0a2c37a869d01ce0e6c13e82b306ea3d0c0a388b9122a066c71789b5041603e437281e9116e22ac60983010d2e1a6450741478582315c46492e7059222dc1b4882d04da4e6a0a2c6f50a464a146958015038618ec34185f903222f5475241318a4646c401a863b0bf206445ce8a5c820f085c00486f517b600f42f9810704ca039c359827d0392459c1b288bf1152047430b863b145a2e7400a844324a504762f98bdb0d6607241b2803d02331acc37a8a79002a056c2e6843f1f3a3ecc20641078be600f437a81cb1df2019496b927d06ca18ec730846b03c23ca2081c5f30dea3be4032863b1f2501de00480d30dea062431a881301a202dc13e807711562e2c717808101d6082c2bf8d63062e1b94233848d173a080c0fc80530322173203bc009016e09f40c486f50136098c61382bd14f200542ba81c304ca0cd452a81e906ea0fd403b84d281f73bb4834822e813718d42f98ef90b023d5c786822f0d0202cc0e4809a81a71bd421c8751178e078a012c5231049005e35e8017023600240128b61156e2ba408680e9164a14e411e805b12f2326c589870b06f6034c0818e8316ce1a44440831f1156031c5e78a9b057a07a46aa4025802e046c004802504ee311447588d312c21554160805b122a251c4cd87a101f625cc08389630a4e113c4da81750fc227040088b210d22321c0c98881051a094c483830703b61bda087c70d057a032c021410784ee23ac2aa805b133622e41bd82c112c2234c32e80090ac61f844e0801116421a440838807021e235c06382e7116213bc455410f8c6a072c2c68e4b0d0226640c880810e1a0aec105834d24dd041e31a827706f60b0462283b1075e0ecc4cc908911ae031c173831f116222ac457852b0a5a255c609898f10a21cbc39687f10946095c2f589ba81f709dc1bd82c111a6034c081896313820044293869115860c7c4c780c70fe2089c46b4025802e046c07d810f0cba204c145826f0486098c1198217062603441a086f10f8625e44bf8977185e315c4648e0d189217c47748e690d261a548b98803020e0ddc1308025047d041e73482c1051622dc083826d06d1043e07d80170236) (ReplayFast.packedGroup 6 0x491412c8ae88183204c10b826514c209f2045cb9d0dea1b7c04585070b61022e2cc81cb1fd646cc045851b0ef64402031c06301d102f647580dd0aa9022e37a814d0d01018e00480170022046c016804300c6022c4b088d704ee23ac2d481990aa9022e004811b0022005c016804300c6022c11e8ab7164a2a6c2d4819915d1022e0b180090086066400480430c82026c0e1818f005a1bd434e80d310260a2c068823304c60a0c0458bd502ca02f413280b7056609f406385290582197420a872b0d2e1a642a385490e52173c23b8fb302561b84076820b104e020444388bf0372357205ec64101121bd42c68feb067a1e6c687408b8012010c04d86f5005a204c131852901a20b04069828305161b0c0318265018e022c45c899b01ce4c9415e82b304fa1da40d4830d082a1cac40380ed04161a5c34c85470b66035428988ab04aa304c1b8408b818e30bc62b8549101e35ba031c09b01121bd4849833c80871bd4234402d8dea309c6a985810dea070c32086810af2403c0a681af2201005e04587a10116234c29c88eb04ee005c008811b001200b44b18625018225842ed804312e61964063807711ad010e4b0853911d602f4385852312c614bc469853911d600d48d88043078206b43f189c101fe2c8492786910f56017c0644043a36200d42d1870b0a46258c29785390c4a234c02185b1138203fc59085250a0e1a445ea805f092e05fc20980631336201c1d480c9972e0dcc19d825113320afc0c9406384ee25842ed8c2f18de018c50640c1802e046c00481990e120322016c11b011614e4475801700220024016896100ee02f646b80c70fc602a613b89eb120e2eec29488d3188a270407f8b210d2230b4440872d07020e0c161879c805b002408d8011002e00b42c0857b0fc602a430280ee815316042bd80c11eae3c5c2ab801504ce10dc15a813b01fa06840c640258e16148c2d18025027e012419f85090a3a497403881c70a2d022e07480170022046c004808b156e02a40cc823d16c202f458986f10f8625e461780c9164a176c03b9228817b2cd4297823d0e161c240218b2516ce176c34880772452241c44082bf062e0af45689033077a4c0a054c08b16c2002408d8011002e00b458986f1156e08f40548b250bb614a467180771535022e0b18011011602f408340c9862e1f8c15e903301de18140e48f79019103be18b8bd500e2080c41c40c9857a1c3418b80150d66146c6fa8a9e817b005c08d8009033202f2060c641038616045228681269e377a05ec08b002e004408d80091026090c11986f10152098c2948c9b12f225fc5d4807700961c3415e8043050625ac50882bf041609f419c824c815316043868197057a046478b8e990ab603f4236938a8117046c00b80110012204c08e8009005a085c3128317267201dc15e903317aa07241fc83f506720ea4158402d80a616243848317057a4bc41c281c925a203f200bc02d0f4200b42aa827711d6016c48a88d30a72005c008811b0012022c4b982370386190405480dd0b1a43f408486810a420af40a18384815319040e180a88117155413b88eb06f60b0404580090e12026c4b089630bb6243c01288d6805b03a400b8011023600240168b61047a2adc574810d00b60dec4bc80bd19362c4a05ec23d0116148c384809b164a2cd42ed890f104a2a6a016c02d02c5026e0e18523013502a62c080bc805b005c08d801100121a7406082c101de204c145824304c614a405482330de203ec64d8f01042e25e434a8c2f0c0e00b43a58264805b326c4bc8c57018e00b46b782e7083a09ca054c0ef1026070c291870b013602a40e18523013600d469a8683019206cc3a888608153173c054811d8ea24ce2077c1c30cba1c244098243046603ec10b834f0c8202f6522859f0d01026e32085890d09005e00b85550f42002408d801111d609dc1bd82c111a614e405e89610bb61c3404d40dd92c206ec13b40bd8012046c00888eb017a25cc13b805b122a234c29c82370236002400888eb017a14e408e858104ee0dec16088d31eae155c74c8f17017610dc23684b705ce037445888ab115e270407f8b2112ae263c3489383060102f613b837b0582234c29c870b0e1225842ed87a10137010c4e080ff1642007434885b8802f00440048017017a08f4137824301a208cc16086f101d203ec10b809b04c63c0434882830ea203ba04dc0090236026c00b80e9023b1c3408cd00f057618145ea842f0f6a37cc335846d1d3d02f605e859081df1e0c4d840bd802e204c05e8b6080fb2b843788ad4802f026c2e7801102360024291870b0e12005c03e826f0152010c05c40a981a20b0411e82170c4a098c12180c90506168c348810080fb164400b811b00121c24385809b0b9e00444098ae9021a2cd4592837b121e03a454d91b11fe216c200bc11b00121c2404d85cf002201f45b08ab715d22c9429480e9047a0dec3848b250e16010c5b38691063e0c04063898915361fc48d8873b002e4d7203ec11b0012026c2e78011102609bc06880b90e12098c29482c104861c2c291804305061a44180890723e6151c20980c700fa099204dc011013602a408580ef020f204c081c243042e08cc07dc6f113520242054c0e90216026c05480ef96c202f411e40a98136004408d80091026090c06882330582)) (q (ReplayFast.packedGroup 6 0x2b4c2d48a84804700440048709004500be008802b002e485c082402d8baa2c62015c96d002f00440de800900ee00b400b8963133200ac04987930a5e1f6c4e0802f11ae154c50a8972805f1c34032402b92c609dc3c98a3300561e143ef8e270aaa110c031402b8f2609dc4ec85d512c614bc3ed80ff138200bc4cc869d11a61a444b58073111224543858923131e362c1b587f111ae12941c084bd01e5005e0168011037a010c00b82170056024c121402b8f2600ac3ed82830d22011450a8232808b1bc49b64017808600440498045008600b403b8011037a1f6c3c980090e1a28543ef8f2b00ca01fc00b937500f9019615e825a808b010c00487090cba00b403b8011037a1f6c3c9804500ca1f7c795801715c22cb45648b0b1526016c29780f510e222e448a89790ada0a4c32a935902da1f0a00bcf2b011614bc5818ad9002e2a2a045c96b117224544bc87c30de22c0c55e92b7150d01965ad8b2f15962c342858a94808b0af4386806502cd010e0168077002206f43ed879300121a74021860b008a085c131827d0506090415f85d10c323d7c132808b04861e143ef8e2701a2110c8a68fa9122a25a423886608117085c30c827d05161a4448488d906820ea438682bd069a116c1548dcf062101160168011037a1e4c00480450f0a1f7c713844305aa0a6416d806382c2375a022c02d008601dc00480110f261f6c0de8097008a02c46db85db10320b7414c8c06808b03040454043805a00443c980090086085c1208619008a018c1214045802206f403b827d057e1e4c01682170a5e1f6c14180090d2225ac022890911721f0c1a086c9086a0baa021c0110012010c031c03d0cc1010e00480110f261f6c0de802d012e01dc021806301820d5c34880b681830f0c38682bd069a31740c38592808700443c987db005a025c03b804301621f7c00840b790320b5416e8299151e0afc38240b190320b6416a82db05ba0a64547869100a714bc4a24043886a0022016c077002206f43ed87930ffa1f7c65f802d00a609dc4e080ff0aaa25841bd85db0162010c0644053805a00440de87db0f2600240608053008602dc1318283048608cc2948691008a326a021c01100121914021407d95c21a4403e40538f26148c0298d1117be07241c240b78022030431f8ddd016e00b403b87fd037a32fc3ef87db0f26002438682bd142a0574025822b049207a403f80d326ea2b82069c69100fa016c5e7897911561f0c44086f124a101f656b807d1e0101fe5718b1f00fe32ba060c02d00ee00443fe81bd197e1f6c3c980090192030413182830482090c29485d10d2247cc0228dcd0826326c132870d057a0d3435c8233196e1d6c09340c989321982060c0110fb606f43ef802d012e01dc3c980c905b60dec060869110320b7458c8a8f0a524da2064c011037a1f7c03b808b0011030640c8b46812f20645a4408b8e1a0af41a68c5d0b262f540e292390936022a016c07700221ff40de8cbf0fbe1f6c3c98009145e00b404b89d904ee270407f85550baa0dec05886f5184e300c559896f20c502c613b87f11312304c4c889570aaa266462288d30d22056451d8b0f0a6e14d44a5882304ae32741b74097805a00240088a2f00ee06f43ed879301620a2c13e82830466198438682bd04861a4437887c3008a14dc04b864d101247f204bc97f17521bc46ee80bd07523efc405809709b902f64498811002a1da40c785a6805b00240088a2f0c7e00b42c08ddd0aee02dc071878b1e2e18145ea87c0816f1d2c38740b18012004451780b10dea309c601896f269a0052058c009002228bc0de87df0117206416d8b63135d01de00883c90fbe002415e833907e20fdc14e81830d65018e03187c310322d8a031c97912ee016c2f884ff15b9005e02d89792151004607480b70022018c045860b002e0024058823d0a722adc59a8b2515a2176c03b8111153648a458980f50282338c488856d10ee11d435d40b1816e022c031801100121a7403b80b104ee23ac46b896112c64b4c4cc40b18182204c401826f042e098c132827d057e03d406389ad1a023bfc2ec8915115230bc4c082a1071a100423b85ee80ef02c408d8077001102c605b808b00c6004405880c901d102c605e80b11e56204c06e40c98012046c00b80d3016e3cac00880630116182c37a827107364c841ba83a9019208f455b8b35164a2b445748b671626176c02d88b91a86082c37281e905ca22ac4598c13060231048c88253028d032600482bd0dea0d342d2932107520e6c1ba827101a63cac30586c3019209dc62288eb12e615544b08963133215a44e0805b0bb63d0c45c8915133621340408ed3100e1a6414a851281930024138881304c603e413740b781d2046c05b8016816308f406b8ab6811703a4004811b01160664004811b0022005c03180b701ce00f405888eb01aa14e2058cf2b0012005c06980630d86004406e881313ea2adc59a8b1315a22d9c54d8ae9019214bc07a83ab00b60dec45c891501621fe422385130d321d9470e40e7832e034c1c540c18182204c13782bf04f9037611e82b30181022e0048017007a018c08d801101162e745ed86f501ce0af435987b30c0a072428d80150b6203f410f86811e563ca425c855f138e0ea406480c111d603562aa8963037e2662064c23d156e) (ReplayFast.packedGroup 6 0x2a6c047803f1d0600ac5894047858e03d43e1897912fe25dc4718ba9171617c4299853117421fe414983ad041a1b2c45686cf145a1db41b64031800e204c5ac8b610dda1a24574802f166a206408d833100623a0c59287c312f225dc64c8c2f18de3edc471868f236a106c8f180470b9e34cc02c80790e9201fe1be87f080f3238c1678c2f13ea18244ac88291535016600385cf032208e41358dc113fe1fc2023c6ed0f8625dc344868f13ea106c4b38883107e25e447182cf104617c44bf8ba9180a108464c91b5130232346378c2f006a2a6c03f8079011601643a4837d0372011c3f88543025d022e37485eb0c1101fe210841b000221247368047231d00c6003811b0b360cc417f881316b22d84376868915d200bc59a89f5011e2a6c3e1897912ee260464c8c6f0be2323403f852f00622ff49ac88e30d1e37045b38a01059e2f240f490d521ae0be41ba860101761fc41ff85e119121dbc0ec8001162602b45e2407f800e204c5ac8b610dda00bc59a811b011e2a6c3e18981191a25dc2f8897f175225e464c8689103217cc3f08dc116ce28045e484130abe155c05d85951626113c1f2871710e64d040e88001025215bc0ca863280fb185c54b407b800e1654072406b8b2a0f3a018c007066228c42cd8b8d057a032c0ee402f805e00c408d80e900d6090c068817904c609f434482c7243225e46c6801104fa0b1c0bc82430d12098c11e828b12f225dc64c88e317160204106887d111a01ec11982e119f209d47f6407b800e0d0c31a91af267201de4fc819080d700c4017881316c22c945748b5915a21a24163921912f23634008881315d200c456882c716b22d84376868913ea00bc59280e9023625e44bb8c9911c62e2c0358d43041a21f44468063162633e45e587491fd9018e04d806323ce4bc2035c97f175231245ac8b610d122c944bc82cb19321bb44fa83a9075a0eac0318b1323c6169c4f984ed00f5018e0038635235e473c0c84031800e00bc08d8063048603440bc82630dda03a4198806b0f8625e464c807720462f2418c81e90b1200c203bc00712fe2ea46248979185e32644bb833100d609940bc82430d1208f4145865d00ca14a4053868f11c60b3c99d8233064e0b8499380c504ea009a032c01102f2090c344823d0516002411982e104ea1f8416281f30ca611240e889671efd018e074813d02aa00bc08d805f10261f0c4bc897f19322ea434482bd00b6408c20991e30b12028a02fd287092a026c17d405d8a52176c4f5868f017e182202dc0070b360cc4065873b03ba3702017c007023616047398057005e03a41a1808f057a010c88981d5054e29349ae809b16ee4aca02bc007040207dc807859c8087001c15e808f068616048e8864717ea1484300803b07c2070c78b87b11a260752019c5bf16c100be08d80e9003f001c2c08d0b092a021c9ae80150c02145433e401b8b0217cc2ab86351e2e08847658ca480230b4c00340098b1200441cf4007800e1e840048057000f002400d906f0012001c02b87a0800f007c0038009006e006a00fc96d0012006c00387df064a0f2415e930507ee0a740c18311002e2e9c0e74017857a13a43e58c5d09fa352a003c00900360c9408d8033005e1e8415e8007021e0c5c386862917aa0c440e493370e7a0fe2003c11b006623ac004802f002e258c469853904ee2294344800712e61bbc00f89c109b62fdc4a386bd00b6156200fc96311d609dc046891501221f82003c00711d600243d082bd12c6311413b801b064a067c97893390b2a1c6400f89c10ab20b041bd8043171e173c2f98b970a5e18941d4884c80870024192801b057a032c02e402f806600bc3d040338066042a017c02f023500ce08d8009065a015c0178a9b00120cb402b8063005f0af4004801b26420e6c0e593370e7a146c38680070b324b44343805f0f61005e08d80650a721e84475800900360c9403588d7057a032c019870d021e0c5c00b8043005e012c4b092071bc6031c9ae801500e202a428d8191153d00ce4758009064a006c03588d304ee001c452817100ee15644b9805b0dde251c01989c114fa2844221820b02a500ce004801b064a01ac475800700ee25cc46988a50dde1a2413b81710ab2016c4a3932706f60b0401982bd019631143c1823108864d0447f88731002082c0c089391826220453b919103ae212a032c065021501de2c08523015e4ce4008803106961384142820680cb0024192811b00ae006c035832d0cc6018e40982648087148c2c49339002200c435b834a805f1c34384886312e9005e10c92ea8023116422e933722b9002600b87a1002e002400880258d8a0412011c7850a46033c14493308013005c05c8017002206f43c9806300121f7c021400980221e4c01180630c16005c3ed8009004a2bdc57c8aef15762bac348802b8de21be2012c0110fbe00ac2d185230012008c00880171066190c5d84009804600ac00b8011037a1f6c3c980090fbe00940174063804600ac00b8011037a1f6c00487090f261f7c017caf715f22bbc5698aeb0d220b040224023802e02e4008802b0fbe005c0de87930012008c3c286f5138a309c1568a4d035e1d2c61280428047004401587df0c7e005c0de8793005e008c5d88043002218fc004870926e5008e00887df037a1e4c011804395da)))) (q (q (ReplayFast.packedGroup 6 0x21408d87b5218e0a4201ec229000500b62ed802c8047001c00186ff007a148c024807f0fb61e14011828904fe02943d98beb026a46349988281266a0f540d289f715e501fe0748049807a148c00180490f0a07aa024c007007a000c0298049007e359c4098ae9166a3a0c54d8ad100fe121c5ac407f800e0b1c03f8b670d163ee41a192f1057a0ea47d08b9c80ff014c592877d0fc229a405285db0f86244c39d911d12f225dc06280bf18de1a3c03f8028813f070c31d8af280f7001c97886731959014e0038085267101264968002807b25b4003804902361f6c3c987fd08e2000c01f8499007a3a0c40c82db05ba0b5414c8b4916322a3c2cb89450bb624543458968807b001c001811b0932012401f87db0f2600f440c81a705b60b745a48a8f0d160b5414c80528093000c08d86ff12da011e00387850662305c4d0904f0362454472d400b8a524152001c003001602e2022c0070692148c38c85a3027e0124985849f081649948c69335198d002e001800b01a201ec003824320b609f4163809d04ca1f6c141869105161e4c1978a1524be08cc02282170f8618fc4bc897f12ee37744b58e4917522e2c29b8717008e027a03dc0070006090c00580d100f608cc19782410de21f6c141869101a20a2c3c981790f8625e44bf8977185e2ea45c585f106c61c5c7d58217011a025c13e8265058e25ac7248537013e0ea4044c007068628c45fa81cf144a022405e409f858e350c18780f10d9501ee003832f048601740bc921912f2001c3ed82830f260af4360807b04fa0b5c01082c70c8e2fd410b896b0726073c0d18529144a15e42c1826280bb00fc003400380ba000c030810480fb18fc04f835480c3298c003405d800e0cbc0014047875202f2001c07d24ea01f457b800b0fb601f46e0804700c2002c3c987c312f225dc64c8c2f18de000c5698af5150a2bb4194807f00b9027e18185891a150186479804700161f6c03e896d218637043c9809f015a02bc05b860b00c102de31f8bb1016d02be64c80af15a60b1c8ab88e2816f18fc3ed87930a4646bc659801313ee07040ce409f98de30bc64c8dc10f26485c30588e315a60b3457a8aed0652408c8da89eb10aa1fc2030c3d311c5011e3e1800b0fb6430c03e896d01361e4c3fe897912fe32645d48003013e012c03080b1016e011c55d40b795722b6456a852f005502c66378c990fb6370405881e9257902c600380410666456c17c8375053e03845dc87f100e2173c93283a30d060c6c10e879f2661018631f8581184a15dc12592bf035e118c8b280610229027e003809b0ffa148c2ca930b231a4cd48fd868504023a240d182d1184a2aec569804795de011c542409b909e001a03ec00b00fa4a1c50a82d900fa002c9438a150dda20645a2407d800e01f400587db21861e4c04d8ae1163a0b64294905b1fc22b2204dc00b0fb6370403e809f013502be55f8cf91579027e00587c3000e027450a82bd0686416c3ed90c30f2625e44bf897719322ea42f880ad179207a40ea820b0da21da45c4809f23d2377415686170c162f748b682c7110102b656f8ac71fde2c6a04fc007171208aa04ec007057a0d0c0e593210772226a04dc07d001623cc00387db1b821e4c64c81a71032408c58c8b830a5200fc360809c80fb002c03e809b250e285416c409b80161f6c03e90c300162b843c9807915921f0c163897911c620642978b47165a0b8c0214097800e0d14006408d800e0f2404f8c1707b6044c4498d1280fb2064005807d250e1bb450a8b4480fb1f0c003800b00f20af41a188190fb6430c6e0879312f225dc64c8b8b00fa023404b808f0152403c04d82c71a860c3c471820b01d614bc0ea8c250aa22caa054c00706860d6204bc0071932002c3ed8793034e02745629023179214bc6a1841303d20b54105908d03a90236003800b0fb63704861807d12f232640018953119231bc03c88190f261ff41d4864706ea1fc42e7808d011e2854021809701360b1c1d688e31c8e011429b85b516562cbc3998bc902b2074c507409b82463c4489c4097957a2c0c0238a86811b254c464809d16922b1429b85350b6a05641d6869b141d01f6003897f175225e464c82bd06860b6c56f808f142a2f240258ad503d2091410586d50886113c56c863f1d3d01ee38c8cb680f3001c60b83c920b61b045fa8017010e04dc01d400b801603a2036d0e10b9900c6003833100da07242fc933306ca4cda005c00b005f0cbc003400b81d2001c01780310486034411e8179042e1a24376800b04fa046c02c8265011e00fc189802b046501665f391668017001c018817904861bb4344802f042e08f4068828b0662016413183130f8625e44bf8977185e23844a988e317520d7c2f8868f059e46f408d859b00f2002c413882311f6215c03d8625014e201c3bb876b106212bc0a885c880f7001c12182170d1246f4145882310ae002c47d88270626023411c807b00fa0ada046c2c505060c1c12a887480f71a248de828b006a099467488310eee4d0440383610c2e4ce41418a9f171901e622888fd0ffe3b1202cc007006205e412186ed005e08f408d87c312fe2ea402c8007066228c42f987e101861654066807b0ab601bc0fd405980d6040a018c007005e046c4098b6113ea2cd45748b590d121bb40188ad1008e) (q (ReplayFast.packedGroup 6 0x9c47f8a110892082c0ea81e905c220dc49c85dd0399009e2948689128e253461788e311e20c9c16782cd018a009a03fc7830f621cec5c690eb19b501960038243047a01d4131832f02f2034404187e1120e24341418bcd174601944ed4075800e0af4065859b003e021c10b801917ee0a0c3c187550f61006600380870c020f3c00f82bd019601d4338801906b6005425885cd21c201fa00cc01914b2400c05984d50b9901c600380010486000c02f8265065e05e434486ed065609f415e823d01a20a2c192811b01964ce4978873b0ed21e0c141829700d6098c045821706260254482862508a227e403884bf014224544a3899b01323e52050c95312d648d464782cf059a094c5ff8a1a812b1a24050862d0c5e02544a388ff0ca6082c0ea81e91cfe2f2416782cd12722eec1b0409599322e9404a40a18d12351c2298451012a24544a3899b0ad602663298dad100d025664c895311c61aa439682cf059a0a6a045c49505f501ae035800680bf001c000823d01a2090c001832500ba08cc378805f04fa0b1c19781790d12046c04780a5042e0c4c1a089090ffe47ba02fc0070002090c001832501a2017411986f1047a046c047864b017e098c10b8313068202443128915123232646178c4917523ba48f68007002208cc121828b065e05e418c868906a6285a023c63701b1000600180010156001c0238001065e017c01f881316c22ba45688b3516b22c4c03bc2c70fc9011e0008003008e02aa036ca9306562b2202cc00720864744656911305564e1201dc0070b2a4ce401d8086808f001c000805f0236000c192803f011e4c8444d8393208617d42908a970c2e18ec1ec90e7171a204c5b08ae915a22cd45898e83229e2d9a000c007065e0af402f811b00060c9402d80cb008e01644098b6113ea2ba459a8b5915361a2429786ed00022c942ed8cdb16264bc499c87690f062d9c14b8077172a12fc0368915128e4d6436786d1041607540f48e7f0d560b3c1668939115a2eec12a872e80ef02ec7ac91df13d630b4050890706fe3222000c00715362d841978b590dda14bc34489f50b36197419283cf1462021c2ca84bf1626113c0008c0d1e8235348f7894d082e188c16782cd11e222a441188351202049428884808003001c5b0844f15360cbc5ac86ed0a5e0af432e83250ed21ec45c68b670eda1dbc00088ed122a4d640bb88348003113c37686891932238c35583e5059a07a4000809903a901660038047065e046c15e805b00be00fc047860b10262d845ac8b13012a2c92023c007065e046c15e805b00be000c19280bf10262d8459a8b5915361a2437680471d062c9402c8b1323c633fc7db8121122a444202cc00700060c9408d933900ee001c08d805f10260af4001832501964bc43c18b670ed24ce4197805b16c22cd45ac8047164a3a0c05f8a9b0dda1a2457489f500ea016425f84e109ae01b44a380a30da219c410585cd14b20c2a036cc2f12a63edc471872f08360b3c16682531042022a023c0070dda1a240018325017e0af4065859b0be60f3c023808700ea19c4589844f018e24e45e686cf0ed21ec427084d700da157a063c003064a1bb48118bc9082607a42af81d521c2087420485cc81831a244bc897f19322ea45e484330da901660188058817f001c15e81cb113601d42fa904280bf046c001832500be029405540b5957e0cac5444043800e029415e85811ce6015c02181d5222629340e18a45010d0296003858d03964c8444d80a503660f648218521274a3c2a055c8130b5d029600383ed1135017e003832f057a046c0018325003e016c065805f092a0bec4098b6116b22c948f18b130d121aa44a08c41010614a404ac5db19b5020e003849500424d74325801f006202042e785f50cf639d2040c00700620af403a80590962173405a8edf00ff3db41ef8c3280b3399c003405395060cac55c4047800e021c2fd82bd0e3210c42af8557008e0bcc17881d5091e086404184b30821011e00380870bf610c42af816b09661254208845717364cdc5c3801480472b141958a8e8043001c8cd8b9a8007014c0118059042e000c06880bf0172001c37f8785008e09f401f80210c8a02946d989b307c5008613280f50fb61e4c12080211b16271448e820b11821fe202cc0230172000c02984990179014e01180d1000603a411e811b00fe014c01e80070022085c119828b02f21bcc3e1897912ee30bc5c5906f04fa0b1c02c8e2f04ca03dc047826306260c644718be10a92236c0b980aa80a703a4001803d000e008c03f80e90236000c0298313042e08f4068892d04fa0acc01f82c704ca03747dc87e105d901fe011811b01d20344001809504fa00f46b38233047a05e437987c312f225dc64c8b8b010238bc10580eb0182001c11981790de61c041a184651e3a27ec0f48283009601fc19b40c1800e359c117858d00960d0c4fd40959ace192c04a40bf817a02e2011c0070006008c05f83a1020902fe0118003007b001c37a8730804b2bac57a8aed26de2aea011c003007a009401e8023000602f60498660816f178484c40af800e02140f2403d807a03a2024caeb0de62bd201ec03d004601244098b591626478c37990cd13d102b68f18a0080ff001c38080850686161c14780df0ae60d1c92386508093001c0018701057a) (ReplayFast.packedGroup 6 0xc0bc86f3001a08ca005c0010fbe002c00087df01d2000c00788130b89003e00080050052003603d811a800b00043ef80e9000a00043ef800d102600cc001400d800605e43768242800700043ef80030017000402080e8800b0104000400380021f7c00280b90016003408d8005001e098c001852905da00040148179004601ec04a802d04661cec9c7400d800200a400683bd01390036002824300160a0c11e82c50236003c0bc800d00ca48644bc897f19322ea4329820b00460af40ea81e9066e4cec5e44007810e01c43008006801f001405c804f000a02e400087df00060014121823d001e19740008029001a008c0338085013a011406683bd00ae08cc03280fb069d003e00288170481001600b800f102603a408d800b0006013c5928529164a2d645b3868b000200a4011807b000a2c4a027c001005200ae0368094801f005c074800f001a000401480231b6e026400590c3102600fc04e8e8316b227d45b08a9b166a2d9c15e81b7077a2b442d780f5243200ac4bb898106122c4c5c585f1191a013c38c812d041637ba04cc001001e008c014800d00163704409811b013a2d645b082bd077a16bc3e189790182326422180ad0b1208b2007c0010fbe03a400087df0016430c0008099017602140f48029014602840068813013a00fc5ac8a9b166a0ef40db86ab15a216bc4a08c8d001d028e00b800101d2046c0118085008a160402b40a180163702003c429000d02763238006813704cc0034099898e001a04ac291000d02462cd8006811f0f3c003408b811e001a043ca43000d02160ab800680fb1b0400340779ce6001a03ac897000d01b6042800680cf0e3c003406193f2001a02fd265000d0016002800680ab47740034053a086001a024cfc5000d011651880068083231c003403f995a001a018c331000d004600881f0805b0bdc0034029870e001a012c391000d008e1a1800680430d14003400d801a005e3ef8000801b03a40038001068a0e1c44d83e680171f8c00040038d7a0006001800b002e1f740308001001602e2000c0010fb6000c005801715ea1f743c98dc10042003457586c515da0ca444e8af6801b001c000800b002e00843ed8dc100062bd457c868b0fba1e4c1928beb15ee1bb4006807d0c162b4c4e48aed06522bbc1f5802306ea263c616893d01760c747e1402180021f6c001800b002e2bd457c87dd0f260c94012804b15d61bcc40c896d0d8a2a1457b802101622bbc4768915128e14bc606844b089e20d49ac876f02ed00960038003002e002c00087dd12da010429193351fb20a1c7444017800e005c4dc8205001600043c9870d00aa02e44ef8b730e7646742098375004a176c3f88fd5131d00960058aec8047176c29480b70fe20dd41be8025059e0b3401180291cae248a012c0071cfe22040f4890717560bf2011c37d059e0b341ae81172089005e00b800b0046012405c80010f261f6c57c8dc1005a0094569402d800e008c00580b91b82003457c804901be1664828855b0aba29ec2e7841306ea1fc44c7893d13b62bd2011c00b000201144b64017800e003436e884f002e00043c9860b05fe047c00183250fb61b148619287004605e41318233042e090c18c844f0a3e24544a382b70896019c2b64023801600043c98dc115ee2bd45778aed06523cb45754017801a0614000400d92da002e003832f0002008c001800b002e44343c98065001a02d42ed85290fb6024c50a8dc100da336c03a8a868047000c005801700ca2064011400b800e00fc006801700021e4c05e809d065e002c068817904c6090c13e823304820b1c177400b80021e4c16d802d05b220640d382dd1632002c583400d800e0cbc00080af002e00040018325001a01b40328031221a014c40c8023142a012c054805f0246001c8078a31010e015c9c4842904f2463202fc0010f26000c19582c7150e1f945454053800e000c00b806500020c94518808700de206401185810c7e4e22006c007002e00043c98003064a00fc006805301a205e4121821704fa01dc1194053800e000c1928001001a026c01f80170f260b6440c82dd05b6069c16a8077160d00360068006802f001c00086c1000e00040018325079234ec60b919f000e31d46ce8015007e00dc03c832f002e1f2c22085028063014c001400181d2017c018800100060c9408d807f0b5e204c032407f800e0af4380803f011e4c8444d90430a42373c8fa8b9d03662a5a03ac32b157901c6043800680bf001c0008003064a1c0401e82bd00be046c6b3804b026631dc12787b30f6a4d743be8b9d052e2da4977406584fa0cac132405f8062000c19280a5023500c60008003064a4492000c00101d10086003884f0b02342c739805705ea084415c81d5043208744ba4001800e0044001832500020a2c12180d1047a017c132832b04fa0cbc0bc86ed0d1201c4119811b00ea098c18c8021042e0c4c1a080310122189448a8d611f1e0d4c64c85d9059a285a018c0070626085c13182bd0196166c132823304860cbc0bc86890dda0a2c018802705060b140618095192e47bc4a387410c2e0b3c1668c2f152e173c30440278f062e343d84021800e0cbc121823d046601d41318319057a032c2cd865d02f21a2413280d1051612549ae802109ce0194294807f05060b1413487410e7e))) (q (q (ReplayFast.packedGroup 5 0x2600080051466001c3c989630a5e234c3ed89c10d221f7c03c83510f8e017403940058006000400288a511a6001c3ed89c10d2203fc3c987fd0fbe02342aa800912c214a42ed8a3b120e262405b87f106fa002c32e881b014e1bdc4d2400b8002001c3c9800912c214a40054009800e00242c0863f00e201dc037938880130004002800311a6229400489730dde001c3c989d90baa1f7c04b808d13321f6c4e0869101fe002c29b80db013a02241ba894718de1fc2005c0010006001c3c989d90baa1f7c04688d30fb6270434880ff1476262406d87f106ea0272004c583057a1c64038806f23ea01d2003c0010f4200bc00087a100022294004811b0016000c00080290a72234c3f1803f073602744e080ff1642072446b83a9077a099c4cc800712c2176c294800f001a258c3128615100d003e0008314801b18f40119339188e46bc5b48048800f00040338007019a16044b989630dde2fda005c001000a000c004800b12c214a42ed85550236234c45286890a72008c15e800d12c618946b0800f12e6016c06592f10ed21e0c3cc89c1003a231416782cd120e262441380510fe202dc1be8702801b000c00089610a52176c4528539001a0d44007861700224bc499c91af09c60162008c00112c247dc4b9400f8002000c0028529114a1a241a888891246176c2aa83231e121da43ba8777029e0544978884912e600e43778bc2801b000c00082bd00462584452805b0196125417d83048017000400485390016258c312852f0236022c46988a50d121f1c00082bd0046024404780cb00d601144b980270dde05a44e0400b8236007c011804280131af400085390aaa00244cc83af06a2002c4b088d3114a1a243f089c101fe2c8400689631586149c4aa899d1476064c7e6872d1272094c12b82550c5a0c1c44788f5002204e4357400d8002000c00285390fc22c8407f89c1004600241a889990016258408d88d3114a1a24052863500c625cc572804b0dde3cdc04d8f3313e61134224852d12722f345dd8a111b761cb4105882700aa23dc0c884ad153e4622004c0010016046c46985390fc203fc590800112c2229400489631e9a25cc006849500620af406580bf008e020400a400da67200c40308190801300040188961114a1a24004897315ca1bbc660808280171af4000811b0036258c04585f30a72234c2aa800b13320d443f089c11642003485d899d0d4200ec4b9400d800200144e088d712c603d4452853911a6185c316862f1d9625cc26d854f129e14c429988c10d963f72005c08b00620062002c0011889000e13b8001801602e400080410016000400287df0052) (ReplayFast.packedGroup 4 0x1bfc005800f12c61894003800912c2176c01080350b46004c9d2810113ee0d445cc802900d1005e00280150efa4bc200ac0030002001c007800912c2002c2ed8529000a28cc08d87850fb61f7c582855506a22bc48f984431a0e2b6a007c0010006003400489610016176c002800f1ace00465728ed71216263c3f88375000a1c0401182bd113600fc02581c301362e743d9400f800a003c330811a801f001424c811a801b000c0b78004801700043d0804d00160034007804b001200143808023057a026c02f87b30322027c5ce400f809a00143f0800d0016002403d92f1267200945ce89f7013d0036005804d000a008403f400b809a00146b3800b009618d43808023057a026c02f87b50f6606445ce81c31f65002e31a80210396163487e86810a42064402982bb2385002600087a1001202bc002400980021e84004802900560012003c001000e1e82004c00102361e840028701057a41bc0368f630f6a148402c4007a0de001600087a1005e000c00088d3000e1f6c07f8793000a002400589610bb628543df400b8012022c000800512c6001c00480371332235c07a87930a5e1f6c4e088d3142a25cc2a7835100520f0c04e400980060004003879313b2175400287db01fe234c00487bf1466258c29789c10d221f7c02e807d0f8d)) (q (ReplayFast.packedGroup 1 0x54006800912c2002c2ed80110002002c00789630c4a0054003800912c214a40028017160a004c3e3802900f5004e0018001002e2c1400a8523000a) (ReplayFast.packedGroup 0 0x87a1000a00f400087a10002001400a8003012614e2001c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h84 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3220 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z882 84),Z3944,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4017,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1824 u44 44),(R Z2484 u128 128)⟩,⟨⟨Z501,Z3690,Z501,Z501⟩,⟨Z1325,Z4102,Z1325,Z1325⟩,(R u71 Z1997 71),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2250,(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u84 Z933 84),Z3962,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1707,Z2388⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨(R u71 Z1148 71),(R Z4050 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2547⟩,⟨⟨Z530,Z3735,Z530,Z530⟩,⟨(R Z1373 u123 123),Z4120,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u120 Z2051 120),Z2703⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1529,Z2266,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z992 84),Z3980,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1745,Z2415⟩,⟨⟨Z431,Z3579,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4067,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨Z575,Z3782,Z575,Z575⟩,⟨(R u84 Z1410 84),Z4138,(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2126,Z2760⟩,⟨⟨Z772,Z3909,Z772,Z772⟩,Z1563,(R Z2297 u61 61),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3412,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,Z1780,(R u64 Z2443 64)⟩,⟨⟨Z466,Z3625,Z466,Z466⟩,⟨Z1283,Z4084,Z1283,Z1283⟩,(R u70 Z1950 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1439,Z4157,Z1439,Z1439⟩,(R Z2169 u122 122),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1618,Z2339,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3251 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3950,Z896,Z896⟩,Z1661,Z2371⟩,⟨⟨(R u71 Z311 71),Z3481,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨Z1336,Z4106,Z1336,Z1336⟩,(R u71 Z2003 71),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2254,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3322,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3966,Z942,Z942⟩,Z1721,Z2396⟩,⟨⟨(R u1 Z377 1),Z3560,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,(R Z2562 u58 58)⟩,⟨⟨(R Z550 u44 44),Z3743,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,(R u57 Z2070 57),Z2710⟩,⟨⟨(R u71 Z723 71),Z3895,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2272,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3373,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1000 84),Z3986,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1749,Z2420⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4071,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),Z2604⟩,⟨⟨Z579,Z3787,Z579,Z579⟩,⟨(R u84 Z1415 84),Z4142,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R (R Z2141 u44 44) u58 58),Z2771⟩,⟨⟨Z781,(R Z3913 u32 32),Z781,Z781⟩,Z1567,(R Z2302 u61 61),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3424,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z4002,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,Z2462⟩,⟨⟨Z473,Z3651,Z473,Z473⟩,⟨(R Z1293 u58 58),Z4089,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1450 u61 61),Z4165,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2192 u44 44),Z2806⟩,⟨⟨Z845,Z3929,Z845,Z845⟩,Z1625,Z2346,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3262 u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u20 20),(R Z3954 u32 32),(R Z919 u20 20),(R Z919 u20 20)⟩,(R (R Z1687 u105 105) u113 113),Z2379⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4025,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,(R u57 Z2499 57)⟩,⟨⟨Z516,Z3715,Z516,Z516⟩,⟨(R Z1346 u59 59),Z4111,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z2035 u56 56),(R u84 Z2688 84)⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1518,Z2258,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z980 84),Z3970,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1730,Z2404⟩,⟨⟨Z391,Z3568,Z391,Z391⟩,⟨(R u84 Z1194 84),Z4058,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,⟨Z1402,Z4129,Z1402,Z1402⟩,(R u57 Z2078 57),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2276,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,(R Z3990 u32 32),Z1004,Z1004⟩,Z1760,Z2429⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨Z1237,Z4076,Z1237,Z1237⟩,Z1926,(R Z2616 u59 59)⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,⟨Z1420,Z4147,Z1420,Z1420⟩,Z2156,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z795 1),Z3917,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1578,Z2330,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3433,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4006,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,Z2468⟩,⟨⟨Z480,Z3658,Z480,Z480⟩,⟨Z1307,(R Z4093 u32 32),Z1307,Z1307⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1454 u61 61),(R Z2196 u59 59),Z2820⟩,⟨⟨(R Z866 u20 20),Z3935,(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1635 u128 128),Z2355,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3276 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z926 84),Z3958,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1699,Z2383⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R u57 Z2506 57)⟩,⟨⟨Z524,Z3721,Z524,Z524⟩,⟨Z1365,Z4115,Z1365,Z1365⟩,(R u120 Z2043 120),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,Z2262,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z985 84),Z3976,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1741,Z2411⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3574,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4063,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z563,Z3775,Z563,Z563⟩,⟨(R u84 Z1406 84),Z4133,(R u84 Z1406 84),(R u84 Z1406 84)⟩,Z2086,(R Z2749 u113 113)⟩,⟨⟨(R Z763 u32 32),Z3903,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1558 u32 32),Z2287,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,Z2433⟩,⟨⟨Z457,Z3611,Z457,Z457⟩,⟨Z1272,Z4080,Z1272,Z1272⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,⟨Z1431,Z4152,Z1431,Z1431⟩,(R Z2165 u105 105),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z806 1),Z3921,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1586,Z2334,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1820 u44 44),Z2476⟩,⟨⟨Z493,Z3668,Z493,Z493⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4097 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1988 71),Z2676⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R (R Z2219 u105 105) u123 123),(R Z2830 u56 56)⟩,⟨⟨(R u84 Z875 84),Z3939,(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1639 u128 128),Z2359,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3221 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z884 84),Z3947,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R u71 Z308 71),Z3469,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1825 u44 44),(R Z2485 u128 128)⟩,⟨⟨Z503,Z3696,Z503,Z503⟩,⟨Z1328,Z4103,Z1328,Z1328⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2251,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3963,Z935,Z935⟩,Z1710,Z2393⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),Z4051,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1855,Z2548⟩,⟨⟨Z533,Z3737,Z533,Z533⟩,⟨(R (R Z1374 u89 89) u123 123),Z4121,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u120 Z2054 120),Z2704⟩,⟨⟨(R u71 Z717 71),Z3887,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1530,Z2267,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨(R u84 Z994 84),Z3983,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1746,Z2416⟩,⟨⟨Z433,Z3581,Z433,Z433⟩,⟨(R u57 Z1225 57),Z4068,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨Z576,Z3783,Z576,Z576⟩,⟨(R u84 Z1412 84),Z4139,(R u84 Z1412 84),(R u84 Z1412 84)⟩,Z2135,Z2761⟩,⟨⟨Z775,Z3910,Z775,Z775⟩,Z1564,(R Z2299 u61 61),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3413,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,(R u64 Z2449 64)⟩,⟨⟨Z468,Z3627,Z468,Z468⟩,⟨Z1290,Z4085,Z1290,Z1290⟩,(R u70 Z1951 70),(R Z2643 u113 113)⟩,⟨⟨(R Z631 u69 69),Z3824,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1440,Z4159,Z1440,Z1440⟩,Z2170,Z2796⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1619,Z2340,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3252 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3951,Z898,Z898⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨Z510,Z3710,Z510,Z510⟩,⟨Z1339,Z4107,Z1339,Z1339⟩,(R u71 Z2004 71),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2255,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3967,Z950,Z950⟩,Z1722,Z2398⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4055,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R Z2563 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3746,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1385,Z4125,Z1385,Z1385⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨(R u71 Z726 71),Z3896,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,Z2273,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨Z189,Z3375,Z189,Z189⟩,⟨(R u84 Z1001 84),Z3987,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1751,Z2421⟩,⟨⟨Z442,Z3593,Z442,Z442⟩,⟨(R u57 Z1232 57),Z4072,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2610⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,⟨(R u84 Z1416 84),Z4144,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R Z2142 u58 58),(R Z2776 u56 56)⟩,⟨⟨Z784,(R Z3914 u32 32),Z784,Z784⟩,Z1569,(R u125 Z2305 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1794,Z2463⟩,⟨⟨Z474,Z3652,Z474,Z474⟩,⟨(R Z1294 u58 58),(R Z4090 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),Z2647⟩,⟨⟨(R u6 Z642 6),Z3835,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1451 u61 61),Z4166,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2193 u44 44) u59 59),Z2817⟩,⟨⟨Z850,Z3930,Z850,Z850⟩,Z1627,Z2348,(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3265 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z921 u20 20),Z3955,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1693,Z2380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4026,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z519,Z3716,Z519,Z519⟩,⟨(R Z1347 u59 59),Z4112,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2038,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1519,Z2259,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z981 84),Z3973,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1731,Z2406⟩,⟨⟨(R u65 Z396 65),Z3569,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4060,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1883,Z2579⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,⟨(R u84 Z1403 84),Z4130,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u57 Z2080 57),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2280,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3382,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1763,Z2430⟩,⟨⟨Z451,Z3599,Z451,Z451⟩,⟨Z1269,(R Z4077 u32 32),Z1269,Z1269⟩,(R u70 Z1935 70),Z2617⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,⟨(R u84 Z1421 84),Z4148,(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2158,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z798 1),Z3918,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1579,Z2331,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4009,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2470⟩,⟨⟨Z481,Z3661,Z481,Z481⟩,⟨Z1312,(R Z4094 u32 32),Z1312,Z1312⟩,(R u7 Z1976 7),Z2661⟩,⟨⟨(R u6 Z651 6),Z3841,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1475 u89 89),Z2201,Z2821⟩,⟨⟨(R Z868 u20 20),Z3936,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1636 u128 128),Z2356,(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z928 84),Z3959,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1701,Z2384⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3503,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2511⟩,⟨⟨Z525,Z3722,Z525,Z525⟩,⟨(R (R Z1370 u89 89) u123 123),Z4116,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u120 Z2045 120),(R u84 Z2693 84)⟩,⟨⟨(R u7 Z703 7),Z3882,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,Z2263,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z986 84),Z3977,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1742,Z2412⟩,⟨⟨Z421,Z3575,Z421,Z421⟩,⟨(R u120 Z1204 120),(R Z4064 u32 32),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1902 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,⟨Z1407,Z4134,Z1407,Z1407⟩,Z2117,Z2753⟩,⟨⟨Z768,Z3904,Z768,Z768⟩,(R Z1559 u32 32),Z2289,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1775,Z2434⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨Z1274,Z4081,Z1274,Z1274⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,⟨Z1433,Z4153,Z1433,Z1433⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z809 1),Z3922,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1614,Z2335,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1821 u44 44),Z2479⟩,⟨⟨Z495,Z3670,Z495,Z495⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4099 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1991 71),(R u84 Z2677 84)⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R (R Z2220 u105 105) u123 123),(R Z2831 u56 56)⟩,⟨⟨Z876,Z3940,Z876,Z876⟩,Z1640,Z2360,(R (R Z3210 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z886 84),Z3948,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),(R Z4019 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R Z2486 u128 128)⟩,⟨⟨Z504,Z3706,Z504,Z504⟩,⟨Z1330,Z4104,Z1330,Z1330⟩,(R u71 Z2000 71),(R u84 Z2682 84)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1505 u32 32),Z2252,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3964,Z937,Z937⟩,Z1716,Z2394⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2557⟩,⟨⟨Z535,Z3739,Z535,Z535⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,Z2059,Z2706⟩,⟨⟨(R u71 Z720 71),Z3888,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1531,Z2268,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3359,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),Z3984,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1747,Z2418⟩,⟨⟨Z434,Z3582,Z434,Z434⟩,⟨(R u57 Z1226 57),Z4069,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2597⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,⟨Z1413,Z4140,Z1413,Z1413⟩,(R (R Z2138 u44 44) u58 58),Z2762⟩,⟨⟨Z777,Z3911,Z777,Z777⟩,Z1565,(R Z2300 u61 61),Z3098⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,(R u64 Z2455 64)⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3825,Z633,Z633⟩,⟨Z1442,Z4160,Z1442,Z1442⟩,Z2183,Z2797⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1621,Z2341,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3253 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3952,Z913,Z913⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4023,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1833,(R u57 Z2496 57)⟩,⟨⟨Z512,Z3712,Z512,Z512⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2005,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1511,Z2256,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z978 84),Z3968,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1724,Z2399⟩,⟨⟨(R u1 Z383 1),Z3564,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,(R Z1874 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R Z552 u44 44),Z3749,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1391,Z4126,Z1391,Z1391⟩,(R u57 Z2074 57),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3897,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1546,Z2274,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1002 84),Z3988,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1752,Z2425⟩,⟨⟨Z443,Z3594,Z443,Z443⟩,⟨(R u57 Z1234 57),Z4074,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2613⟩,⟨⟨Z586,Z3791,Z586,Z586⟩,⟨(R u84 Z1418 84),Z4145,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R (R Z2143 u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨Z786,Z3915,Z786,Z786⟩,Z1570,(R Z2324 u105 105),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,Z2465⟩,⟨⟨Z477,Z3653,Z477,Z477⟩,⟨(R Z1295 u58 58),(R Z4091 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),Z2649⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1452 u61 61),Z4167,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2194 u44 44) u59 59),Z2818⟩,⟨⟨Z854,Z3933,Z854,Z854⟩,Z1630,Z2351,(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3267 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z922 u20 20),Z3956,(R Z922 u20 20),(R Z922 u20 20)⟩,Z1695,Z2381⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3498,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4027,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨Z521,Z3718,Z521,Z521⟩,⟨(R Z1348 u59 59),Z4113,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2039,(R u120 Z2690 120)⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1520,Z2260,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z982 84),Z3974,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1733,Z2409⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u120 Z1198 120),Z4061,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1886,Z2583⟩,⟨⟨Z558,Z3763,Z558,Z558⟩,⟨Z1404,Z4131,Z1404,Z1404⟩,(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,Z1552,Z2281,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3384,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z3992,Z1019,Z1019⟩,Z1768,Z2431⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,⟨Z1270,Z4078,Z1270,Z1270⟩,(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1424,Z4150,Z1424,Z1424⟩,Z2161,(R u120 Z2782 120)⟩,⟨⟨(R u1 Z802 1),Z3919,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1581,Z2332,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1809,Z2472⟩,⟨⟨Z484,Z3663,Z484,Z484⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4095 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1977 7),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,Z2214,Z2823⟩,⟨⟨(R u84 Z872 84),Z3937,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1637 u128 128),Z2357,(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z929 84),Z3960,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1704,Z2385⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4048,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2541⟩,⟨⟨Z526,Z3724,Z526,Z526⟩,⟨(R (R Z1371 u89 89) u123 123),Z4117,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2048,Z2700⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2264,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z987 84),Z3978,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1743,Z2413⟩,⟨⟨Z424,Z3577,Z424,Z424⟩,⟨(R u120 (R u84 Z1207 84) 120),Z4065,(R u120 (R u84 Z1207 84) 120),(R u120 (R u84 Z1207 84) 120)⟩,(R Z1903 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z566,Z3778,Z566,Z566⟩,⟨Z1408,Z4135,Z1408,Z1408⟩,Z2122,Z2758⟩,⟨⟨Z769,Z3907,Z769,Z769⟩,Z1561,Z2291,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3996,Z1032,Z1032⟩,Z1777,Z2435⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1275,Z4082,Z1275,Z1275⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,⟨Z1434,Z4155,Z1434,Z1434⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z811 1),Z3923,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1615,Z2336,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1822,(R Z2482 u128 128)⟩,⟨⟨Z496,Z3677,Z496,Z496⟩,⟨(R Z1321 u122 122),(R Z4100 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R Z2221 u123 123),(R u120 Z2833 120)⟩,⟨⟨Z878,Z3942,Z878,Z878⟩,(R u1 Z1644 1),Z2361,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3237 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3949,Z889,Z889⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨(R u71 Z310 71),Z3471,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R Z2487 u128 128)⟩,⟨⟨Z506,Z3707,Z506,Z506⟩,⟨Z1334,Z4105,Z1334,Z1334⟩,(R u71 Z2002 71),(R u84 Z2683 84)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2253,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3965,Z939,Z939⟩,Z1720,Z2395⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1863,Z2560⟩,⟨⟨(R Z549 u44 44),Z3741,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,(R u57 Z2067 57),Z2707⟩,⟨⟨(R u71 Z721 71),Z3889,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,Z2269,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3372,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),Z3985,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1748,Z2419⟩,⟨⟨Z437,Z3589,Z437,Z437⟩,⟨(R u57 Z1229 57),Z4070,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2601⟩,⟨⟨Z578,Z3786,Z578,Z578⟩,⟨Z1414,Z4141,Z1414,Z1414⟩,(R (R Z2140 u44 44) u58 58),Z2770⟩,⟨⟨Z778,Z3912,Z778,Z778⟩,Z1566,(R Z2301 u61 61),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3422,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1055 u69 69),Z4001,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,(R Z2457 u44 44)⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1445,Z4161,Z1445,Z1445⟩,(R (R Z2191 u44 44) u59 59),Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1624,Z2342,(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,(R Z3953 u32 32),Z916,Z916⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4024,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,(R u57 Z2497 57)⟩,⟨⟨Z513,Z3713,Z513,Z513⟩,⟨(R Z1345 u59 59),Z4110,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2011,Z2687⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1512,Z2257,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z979 84),Z3969,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1727,Z2401⟩,⟨⟨(R u1 Z386 1),Z3566,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u120 Z1193 120),Z4057,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1875 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1400 u20 20) u32 32),Z4127,(R (R Z1400 u20 20) u32 32),(R (R Z1400 u20 20) u32 32)⟩,(R u57 Z2076 57),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3898,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2275,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z1003 84),(R Z3989 u32 32),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1754,Z2427⟩,⟨⟨Z448,Z3595,Z448,Z448⟩,⟨(R u57 Z1235 57),Z4075,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),(R Z2615 u59 59)⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,⟨(R u84 Z1419 84),Z4146,(R u84 Z1419 84),(R u84 Z1419 84)⟩,Z2154,(R Z2779 u56 56)⟩,⟨⟨Z787,Z3916,Z787,Z787⟩,Z1576,Z2329,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3432,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1798,Z2466⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,⟨Z1306,(R Z4092 u32 32),Z1306,Z1306⟩,(R u7 Z1973 7),Z2650⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),Z2819⟩,⟨⟨Z863,Z3934,Z863,Z863⟩,Z1634,Z2353,(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3270 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),Z3957,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1696,Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨Z522,Z3719,Z522,Z522⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,Z2042,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1522,Z2261,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z984 84),Z3975,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1736,Z2410⟩,⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1200 84),Z4062,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨Z560,Z3774,Z560,Z560⟩,⟨Z1405,Z4132,Z1405,Z1405⟩,(R u57 Z2083 57),(R u125 Z2728 125)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,Z1553,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3385,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,Z1773,Z2432⟩,⟨⟨Z454,Z3610,Z454,Z454⟩,⟨Z1271,Z4079,Z1271,Z1271⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1428,Z4151,Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z804 1),Z3920,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1584,Z2333,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1815,Z2474⟩,⟨⟨Z490,Z3665,Z490,Z490⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4096 u32 32),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z2824⟩,⟨⟨(R u84 Z873 84),Z3938,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1638 u128 128),Z2358,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z931 84),Z3961,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1705,Z2386⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2545⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,⟨(R (R Z1372 u89 89) u123 123),Z4118,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u120 Z2049 120),Z2701⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1528,Z2265,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z988 84),Z3979,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1744,Z2414⟩,⟨⟨Z425,Z3578,Z425,Z425⟩,⟨(R u57 Z1220 57),Z4066,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z574,Z3780,Z574,Z574⟩,⟨(R u84 Z1409 84),Z4137,(R u84 Z1409 84),(R u84 Z1409 84)⟩,Z2124,Z2759⟩,⟨⟨Z771,Z3908,Z771,Z771⟩,Z1562,Z2294,Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3408,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z3997,Z1043,Z1043⟩,Z1778,(R u64 Z2438 64)⟩,⟨⟨Z463,Z3621,Z463,Z463⟩,⟨Z1277,Z4083,Z1277,Z1277⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,⟨Z1436,Z4156,Z1436,Z1436⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2793 120)⟩,⟨⟨Z814,Z3924,Z814,Z814⟩,Z1616,Z2337,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1823 u44 44),Z2483⟩,⟨⟨Z500,Z3689,Z500,Z500⟩,⟨Z1322,(R Z4101 u32 32),Z1322,Z1322⟩,(R u71 Z1994 71),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R (R Z2222 u105 105) u123 123),(R u120 Z2834 120)⟩,⟨⟨Z880,Z3943,Z880,Z880⟩,(R u1 Z1647 1),Z2362,(R u64 Z3219 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
