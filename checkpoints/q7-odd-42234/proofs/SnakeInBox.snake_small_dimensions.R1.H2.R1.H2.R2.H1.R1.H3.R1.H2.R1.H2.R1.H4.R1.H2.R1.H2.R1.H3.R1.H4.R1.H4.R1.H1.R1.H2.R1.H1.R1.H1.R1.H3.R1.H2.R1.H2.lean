import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 15435874321) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 141302345490653)) (node (node (lf 647175) (lf 3195205) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 128108541313192)) (node (node (lf 1677893641) (lf 3391859) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 17046683768) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 9372022478413690945710)) (node (node (lf 6375858207) (lf 15704342533) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 52233044189259) (lf 141304358887615))) (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 10201251864) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 7181492323)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 109412288176132714901618730)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 14966972619) (lf 17248886993)) (node (node (lf 53330676293657) (lf 12214255623) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 122060556427418) (lf 70926889590849))) (node (node (node (lf 1122439) (lf 3309875) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 1892455)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 819286) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3342721) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 8265082710607389065360) (lf 8658034793)) (node (node (lf 8265006124671624741008) (lf 15435874311) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570810925) (lf 14832853149) (lf 3293443))) (node (node (node (lf 630829) (lf 3522875) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 15704342580) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 1908841)) (node (node (lf 47832446984211) (lf 3178857) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 15033368672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 16040943847)) (node (node (lf 10805813397) (lf 12482723845) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 52232641470535) (lf 70926889361469)) (node (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 123710025195727) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 983057) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117023) (lf 141302345474257)) (node (node (lf 1302673) (lf 3211591) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98530627489893313900199942) (lf 61030211084331)) (node (node (lf 88520954929289) (lf 3539315) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 5302214727) (lf 16040960177)) (node (node (lf 14966595743) (lf 1015813) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 52232909905995) (lf 140754603065534))) (node (node (node (lf 172037) (lf 3522857) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 126454038577176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356260897) (lf 7181459491)) (node (node (lf 1450129) (lf 3178841) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 16040845519) (lf 1153052362330144976)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026805) (lf 1810525) (lf 14167680482238152835136))) (node (node (node (lf 1122313) (lf 3473717) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 11275272232) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 61029808136231)) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 1015894) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 15906726093)) (node (node (lf 4093878299) (lf 1106053) (lf 4093878299) (lf 4093878299)) (lf 31339772813353) (lf 6107586627) (lf 8523849851)) (node (node (lf 3422855203) (lf 983047) (lf 3422855203) (lf 3422855203)) (lf 106115557187757) (lf 1826911) (lf 3482023))) (node (node (node (lf 1679505) (lf 3244351) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 66527500755017)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215908654132681342992) (lf 15704342628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7315497029) (lf 17114718439)) (node (node (lf 14832607389) (lf 13422362629) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 6510272585) (lf 14020102025499227422780)) (node (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 140202833862815) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3359011) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 1153045214564941984)) (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 12483231802) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 61030076801067)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286643) (lf 7449731143) (lf 17248936145)) (node (node (lf 12819095703) (lf 139271) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 104576584825608357357895706) (lf 2105473))) (node (node (node (lf 1220741) (lf 3260715) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 139648178307096) (lf 57727649128487) (lf 57727649128487)) (lf 96716463925156082222497824) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 13422592072) (lf 15906218149) (lf 15906218149)) (lf 936859236700815496) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 114912858317001) (lf 1153052362061512880)) (node (node (lf 123708011454623) (lf 704519) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 68725987057741) (lf 17248821441))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 12482723892) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 13208364209916567142438)) (node (node (lf 10268876947) (lf 3457381) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 35737953558553) (lf 14832672917) (lf 8523833451)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 103916332482716) (lf 69825498701903) (lf 3211529))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 57731139051561)) (node (node (lf 711652314142883974) (lf 3309933) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702697) (lf 128658296356966) (lf 11879702697) (lf 11879702697)) (lf 14832738507) (lf 17114718383)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 5839069209) (lf 70927023726655)) (node (node (lf 95119098552483) (lf 704529) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 1144037465621381278) (lf 3522835)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 100065759117336) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 6913040483)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 12885606464) (lf 7315267629) (lf 7315267629)) (lf 1035941177349128326) (lf 109412288176133265261609002)) (node (node (lf 828750302635278472) (lf 3539321) (lf 828750302635278472) (lf 828750302635278472)) (lf 33538661720085) (lf 14027448519) (lf 15906709681)) (node (node (lf 35736342749209) (lf 11274616839) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 122610379350171) (lf 70927023808609))) (node (node (node (lf 73735) (lf 3244337) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 105564391079976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228420168508112928) (lf 13134568226422340206628)) (node (node (lf 5570224147) (lf 3342685) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 13422788680) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 59930565189709)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 123709085556937) (lf 811091)) (node (node (lf 123708011454617) (lf 15033171975) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 15101305051) (lf 3195139))) (node (node (node (lf 368657) (lf 3277113) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 14630469684) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 130857454854310)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 69826438324271)) (node (node (lf 10805813403) (lf 425989) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 6376054867) (lf 8255266875)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 385041) (lf 3522881) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 13758931139) (lf 15638257865)) (node (node (lf 1677910037) (lf 3309935) (lf 1677910037) (lf 1677910037)) (node (lf 12953460909) (lf 15704457322) (lf 12953460909) (lf 12953460909)) (lf 15906513101) (lf 140203773485263)) (node (node (lf 4228112411) (lf 819205) (lf 4228112411) (lf 4228112411)) (lf 105565532897448) (lf 8120967193) (lf 14093889002893577404478)) (node (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 53332690051105) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372703) (lf 141302345490641)) (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 1925227)) (node (node (lf 3825410069) (lf 3424627) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 17046683772) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 16040960233)) (node (node (lf 10805829787) (lf 15704563818) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 52233044189211) (lf 141304358756543))) (node (node (node (lf 873787397950718084) (lf 3375401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 119856968712216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 6913024067)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608667668) (lf 16040714443) (lf 17248886961)) (node (node (lf 87045020344130017658339344) (lf 12214919222) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103366643761306) (lf 999920078253801626) (lf 70926889394241))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 11275108392) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 61029942616135)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 15435874390) (lf 4228243499) (lf 4228243499)) (lf 58829979607107) (lf 68726792429613)) (node (node (lf 1286173) (lf 57349) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 6107619411) (lf 70926621024313)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 15101305037) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3178813) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 983092) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 66527500755045)) (node (node (lf 47832447049751) (lf 3211625) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 15033401440) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 17114718443)) (node (node (lf 12684894365) (lf 12483338298) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 52232641470487) (lf 68726792364093)) (node (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 140202833862875) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1187960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 123709890896033)) (node (node (lf 1433745) (lf 3227975) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 12483067962) (lf 1417261) (lf 1417261)) (lf 98531217785703672605851654) (lf 59930565173323)) (node (node (lf 101715631349911) (lf 3252619) (lf 101715631349911) (lf 101715631349911)) (lf 3691405331) (lf 6375989323) (lf 17248936169)) (node (node (lf 10671579287) (lf 1089660) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 52232909905947) (lf 140754602934462))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 128653061865496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356228129) (lf 106993846205060452603936802)) (node (node (lf 1712273) (lf 3359067) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 13422477384) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 130857723322570)) (node (node (lf 87421711769747) (lf 3539325) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947558) (lf 8781650092566125297862) (lf 1153052362330144944)) (node (node (lf 123705863954589) (lf 12886007872) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 68725987057755) (lf 17249067233))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 11275305000) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 13208364209916567371846)) (node (node (lf 29138736029715) (lf 3375461) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 17046683734) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 15906726061)) (node (node (lf 6241361947) (lf 139269) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 6107586579) (lf 8389615723)) (node (node (lf 6644080675) (lf 1106040) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 1286277) (lf 3277119) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 105565330604086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 66527500754985)) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783085) (lf 983140) (lf 106114751783085) (lf 106114751783085)) (lf 7315628109) (lf 16040911055)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 8120967255) (lf 14020088513050138345532)) (node (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 140202699612367) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3391779) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 9445746397716005126304)) (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 12483264570) (lf 7315234859) (lf 7315234859)) (lf 127007486189767) (lf 61030076604459)) (node (node (lf 720660063086346376) (lf 3449251) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 7449862223) (lf 16040730801)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 104576584816600607743361050) (lf 70927023841401))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 11274715176) (lf 57727649128485) (lf 57727649128485)) (lf 96718788228421268288241712) (lf 59930430971941)) (node (node (lf 3422724115) (lf 3178845) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 1044945627757707400) (lf 130857655943338)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 123709085573321) (lf 1153051262549885104)) (node (node (lf 106113677893785) (lf 1106006) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 68725987057693) (lf 141304291655872))) (node (node (node (lf 7379382255801213173892) (lf 3473719) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 12885426228) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 13208364209366475784230)) (node (node (lf 10537312403) (lf 3539301) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 128657491050586) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 1810581) (lf 8523833435)) (node (node (lf 87650737709102135901454371) (lf 17046757502) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105565801250972) (lf 69825498701855) (lf 3227913))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 66527500509225)) (node (node (lf 819742003801809030) (lf 3342701) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460911) (lf 15436021862) (lf 12953460911) (lf 12953460911)) (lf 15906480331) (lf 140203773485287)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 8120885273) (lf 70927023595583)) (node (node (lf 92370051022980) (lf 1187926) (lf 92370051022980) (lf 92370051022980)) (lf 96111964126363120197550110) (lf 1144036915530023070) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 102264782405656) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 109411845445267746617638954)) (node (node (lf 828750302635262088) (lf 3187075) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608782372) (lf 14966989007) (lf 17248919761)) (node (node (lf 53330676293663) (lf 11275395112) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 121510733373595) (lf 70927023808577))) (node (node (node (lf 188423) (lf 3260721) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 109962437656616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389105) (lf 13134550210374361710628)) (node (node (lf 3422773267) (lf 3318163) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 50032947060803) (lf 59930565189677)) (node (node (lf 120409073901723) (lf 3178881) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168998) (lf 14027432137) (lf 811059)) (node (node (lf 7084274890716363292816) (lf 15033491552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311925) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 630801) (lf 3359035) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 15033172020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 1071984270166769830)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 15033204832) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 10537361557) (lf 1089588) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 6376054855) (lf 8255135803)) (node (node (lf 93469629776035) (lf 11275477032) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 69825364418639) (lf 3195149))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 12214796342) (lf 102816082649251) (lf 102816082649251)) (lf 13758963909) (lf 15638257833)) (node (node (lf 2214797335) (lf 3342703) (lf 2214797335) (lf 2214797335)) (node (lf 12953460905) (lf 15704490090) (lf 12953460905) (lf 12953460905)) (lf 14832738501) (lf 140203773485231)) (node (node (lf 6375596059) (lf 1089636) (lf 6375596059) (lf 6375596059)) (lf 105565532897432) (lf 8120770585) (lf 14093889002893577273406)) (node (node (lf 30239321546787) (lf 15033573472) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 6510338081) (lf 3162391))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 15704342545) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 123710025113761)) (node (node (lf 647199) (lf 3342661) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 12482953274) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 67627415085163)) (node (node (lf 84122774184073) (lf 3473779) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 6376005711) (lf 17248936173)) (node (node (lf 10805829783) (lf 983045) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 51133398278219) (lf 140203773386943))) (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 123155503644696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 6913024035)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 12885884992) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 131407546245291)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 14966972615) (lf 15638077617)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466155389082) (lf 120960977551514) (lf 70926620958785))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 61029942616103)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 15704342614) (lf 7449468971) (lf 7449468971)) (lf 12175256455500821782594) (lf 13429720636300764741676)) (node (node (lf 2214830107) (lf 1105925) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 5839151171) (lf 8121032761)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 15101304989) (lf 3416479))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 1015860) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 57731273498697)) (node (node (lf 84022336846697872777953286) (lf 3359083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 139653010145376) (lf 35737416605737) (lf 35737416605737)) (lf 7315497035) (lf 16040943823)) (node (node (lf 14832378013) (lf 12885426181) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 47834326425623) (lf 14020102025499227553884)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 123710025195679) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1015825) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 1153045214564942032)) (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 98531217821732469624815622) (lf 59930565173291)) (node (node (lf 88520954912905) (lf 3375481) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 7449731147) (lf 16040927441)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 104576584825608357357961290) (lf 1153061708313116862))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 10201530392) (lf 1384489) (lf 1384489)) (lf 70922862583865) (lf 59930430972003)) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 128106595131529) (lf 130857723322538)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 106113677910169) (lf 13422362631) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 68725718605901) (lf 17249067201))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 139649252048936) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595480224) (lf 13208364209916567371814)) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 130307833036972)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 12470404365078690807826) (lf 8389615707)) (node (node (lf 2886000675) (lf 1015815) (lf 2886000675) (lf 2886000675)) (lf 105565801365676) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 1679493) (lf 3309887) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 109963377180726) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 66527500738633)) (node (node (lf 100615985504407) (lf 3178861) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702701) (lf 1015908) (lf 11879702701) (lf 11879702701)) (lf 14027432139) (lf 16040911023)) (node (node (lf 1302559) (lf 704517) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 6510272537) (lf 14020102025498287898684)) (node (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 140202699612319) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 1153045214564843680)) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 58830516477995)) (node (node (lf 828750302635278484) (lf 3473785) (lf 828750302635278484) (lf 828750302635278484)) (lf 33538661834773) (lf 100949364644900102929465414) (lf 17248919785)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 104576584825607806998102042) (lf 70927023841377))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 100066832859176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228421268288241696) (lf 59930162274341)) (node (node (lf 5570207763) (lf 3195229) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 14027448521) (lf 1007715)) (node (node (lf 123705863938201) (lf 14630469639) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 12839366271999406604316) (lf 3162371))) (node (node (node (lf 7379454313395251101828) (lf 3522871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 13422362676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 131407143297191)) (node (node (lf 10537345173) (lf 3359079) (lf 10537345173) (lf 10537345173)) (node (lf 11745452199) (lf 14630715482) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 61030076833839)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 1613973) (lf 8523833403)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 69825364451415) (lf 3260681))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 12214632502) (lf 102815948431523) (lf 102815948431523)) (lf 11953832472922519257092) (lf 13282128667113555558440)) (node (node (lf 819742003734659206) (lf 3162479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 15436054630) (lf 106114751766697) (lf 106114751766697)) (lf 14027432133) (lf 131407411994831)) (node (node (lf 6375612447) (lf 15033171973) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 8120967241) (lf 69826438225983)) (node (node (lf 94569074278532) (lf 14630469649) (lf 94569074278532) (lf 94569074278532)) (lf 96114251527134608856825886) (lf 1843297) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 105563317338136) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 6778806339)) (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 4899528773) (lf 109412288176133265261412394)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 16040730831) (lf 17248919729)) (node (node (lf 35736342732825) (lf 425991) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637226) (lf 122610245001371) (lf 70927023611969))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 11274993704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389089) (lf 13134568224772871192612)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 14630469718) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 120409073868947) (lf 3244417) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168982) (lf 15101206733) (lf 679987)) (node (node (lf 8264866511433774596240) (lf 819207) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311917) (lf 123709890977949) (lf 3227907))) (node (node (node (lf 368669) (lf 3391803) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 819252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 127558852591782)) (node (node (lf 30238650343447) (lf 3506535) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 12684861595) (lf 12214255621) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 6376054807) (lf 70926889492573)) (node (node (lf 1351717) (lf 426001) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 253959) (lf 3457347) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 12214829110) (lf 129204361715875) (lf 129204361715875)) (lf 918844288368394372) (lf 128108608430249)) (node (node (lf 18143619751945) (lf 3482023) (lf 18143619751945) (lf 18143619751945)) (node (lf 7084346957107568115856) (lf 139653681234026) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480325) (lf 140203773452495)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 105565532782744) (lf 1549291054145536024) (lf 14093889002892771967038)) (node (node (lf 56627600613411) (lf 819217) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 6510321745) (lf 3211543))))) (node (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 15704662122) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 141302345490593)) (node (node (lf 9961593105864873607174) (lf 3162439) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 61030211084363)) (node (node (lf 101715094462613) (lf 3506547) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 7449747535) (lf 16040960209)) (node (node (lf 12819112095) (lf 1089656) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 51133398278171) (lf 140754603065566))) (node (node (node (lf 73733) (lf 3457321) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 10201366552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260913) (lf 7181459523)) (node (node (lf 1319057) (lf 3490135) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 12885917760) (lf 15906218155) (lf 15906218155)) (lf 114912455614601) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772698647) (lf 16040714439) (lf 17248690353)) (node (node (lf 88521357631641) (lf 12483354682) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 122060489179290) (lf 14167680482238421270592))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 61029808365607)) (node (node (lf 84672462880915) (lf 3514795) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 983126) (lf 4228243495) (lf 4228243495)) (lf 12175328513094859710530) (lf 13429788191944845393964)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 5839151123) (lf 1693423836756508728)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 1008927827197264028) (lf 3449251))) (node (node (node (lf 1417361) (lf 3309885) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 17046683700) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 3391851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 15435874404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 16040943791)) (node (node (lf 12684861589) (lf 12885991488) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 12617996332616565440534) (lf 14020102025499227553852)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 140202833862863) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 1187964) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 1013431976714698912)) (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 61030076801099)) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (lf 92484965266054652776169490) (lf 6375989319) (lf 16040927409)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550600218) (lf 104576584825608357357961242) (lf 140203706269886))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 10201563160) (lf 26940786663461) (lf 26940786663461)) (lf 35738221944865) (lf 57731139264549)) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 1044949476249747652) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 12396576851988690042896) (lf 1153052362329948336)) (node (node (lf 123705863954585) (lf 13422878792) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 68725718605853) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 12214255668) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 13208337187768711561254)) (node (node (lf 10182728842672787832836) (lf 3424613) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 14630551642) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 1957999)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 1810629) (lf 8389615675)) (node (node (lf 3422871587) (lf 1106044) (lf 3422871587) (lf 3422871587)) (lf 105565801365660) (lf 69825498701911) (lf 3178761))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 12214517814) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715075) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 3195245) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 17046683748) (lf 106114751783081) (lf 106114751783081)) (lf 13758980293) (lf 17114718415)) (node (node (lf 2214846491) (lf 1089622) (lf 2214846491) (lf 2214846491)) (lf 94300641436780481776779288) (lf 8120885321) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 1008928926708908190) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 10200973336) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 1153045214430625952)) (node (node (lf 1695903) (lf 3490127) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 927851487757353094) (lf 109412288176133265261609034)) (node (node (lf 828746454143238280) (lf 3506553) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538930286629) (lf 14027448523) (lf 15906709713)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 122610379350219) (lf 70927023841345))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 102265856147496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268019740704) (lf 13134568226422340206660)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 13422755912) (lf 1433647) (lf 1433647)) (lf 1044949476249731208) (lf 68726792478821)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (lf 101717107859607) (lf 15101206735) (lf 1007667)) (node (node (lf 123708011454621) (lf 14630838362) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 12839492374438441746460) (lf 3187075))) (node (node (node (lf 237585) (lf 3211577) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 704564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 130857454854342)) (node (node (lf 702645114753925252) (lf 3408231) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 14630748250) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 69826438324303)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 14765555860) (lf 8255266907)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 69825364451407) (lf 3293449))) (node (node (node (lf 253969) (lf 3473729) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 13490495683) (lf 13282196222757367775272)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 139653412798566) (lf 11879686313) (lf 11879686313)) (lf 14832771277) (lf 131407411994799)) (node (node (lf 2080595991) (lf 15033475168) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 6510157849) (lf 14093889002893577404510)) (node (node (lf 94569275629700) (lf 14630920282) (lf 94569275629700) (lf 94569275629700)) (lf 96114251522628260181950494) (lf 6510338141) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 6778806307)) (node (node (lf 270353) (lf 3227987) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 12885721152) (lf 7315365933) (lf 7315365933)) (lf 99135754491495030974873608) (lf 109412288167125515646877738)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 11363446580124630417428) (lf 13893198023) (lf 15906513073)) (node (node (lf 53330676293661) (lf 1105972) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637210) (lf 122060556427466) (lf 70926889590881))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744825) (lf 13134568226422339960868)) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 15033172054) (lf 7449485359) (lf 7449485359)) (lf 50033081278531) (lf 68726792478765)) (node (node (lf 837756402579759250) (lf 3309953) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167352037526) (lf 15101206729) (lf 1666398938913718322)) (node (node (lf 8265006124671624773776) (lf 1106020) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 14832853197) (lf 3260675))) (node (node (node (lf 630813) (lf 3440955) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 15435874356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 130857387475110)) (node (node (lf 47832447000599) (lf 3539303) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 14832345243) (lf 12214902838) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 5839052823) (lf 70926889492541)) (node (node (lf 29139809902627) (lf 1187892) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3260685))) (node (node (node (lf 385031) (lf 3178821) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 15638012073)) (node (node (lf 2214797333) (lf 3359091) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 1015928) (lf 3691421747) (lf 3691421747)) (lf 15906611405) (lf 140203773452463)) (node (node (lf 6375596055) (lf 15436128358) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 56628003282983) (lf 1187940) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 106390194929471084095471648) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275a63fc8ff0e7e0bfc4ef485b90b61ba43718a030c42281a42dc0ab01521cc442d856f13dd216e33c8a030c3227fa34ac74d0b9202ac05480a7089e11441ea878507fe10141d3872f13ce278c35a83070ed6247c3e6885b115623fc1c5858d0e7e098434a84b90d66281a63ec08d011217c42dc85f298f71da40f4892b18f32e5c18d4c778cde27fa63acbf50ed131ce3b28c7197ea1dda62cc0ab014a19843368c5898df20a411e4c6d974a2302635c6210c9531a617f831a98af11fc62b4bf383d22dd2426cbf31099319e0f4863a98cb0e7c4f34c638d6a18da630c2010c99317e49988519226214262ec93311b3244c46c492d8dc21aaa347c753115623fc496858d0e7e1ddc25c868f0d9e1aac5034c5b83d20c8a62cc4b713dd315e367864a98ab2d6c31c4c53843e197a628c21f0cb9313e26e85a6989b24e443cc4350f971f2c43c4c4b8da2192a624c5cf0eed311e183832c988b1dac58dcb1b119d310e241864e98831b443264c358e9630d261fc4730c6d30f62a287b698771adc3b54c3981be0f5c1964c358f4230d261bc74b186b1adc3b347b9923a1ee259ccb39010d30ce17f832c98631a8434c84e5098930be066831c985b0ea421a4b3786be0c041d4831a8fb31f640314b1d963a24423dbc7b7166d30ae1ea83a7089930a605480a7184e27ac3b2876b0f260e9c1d88a13089a0ffc4f34c2787761e843b44c25810e1b7c3f688bb11f1308e13182670b1e16340908125098612f4599488f972618e21e7c91b111d0f361e7806f0799308630c861b15e61b8457c4c1f8e921da448f87cd125a2c9260ec3710432097260dc6ed1833087432c4c1786e20cea60ac4ff0d99304e37687309823019c03480ab0d9a1cca472c5230a2e1cc22c4c76b123e1f3447288ff0d2e162439f4c0f8dde14d43984c0d880a1e2a605c377181306e408c4c078926195a602c6790cb122f648a87469097212c45e874698071d4c3bd4c018a7e12d25ffc53f0c192ff63a98bf097f719ec32c4bf993021adc4bc4bf783f219625facb8f123d2fce49788ca97e30f7c3bd4bef92262292450c92f11412fb646a88ca97d725f45c2897890d7021c1f987eb11ee21aa283c4830c9514162828506917b1f2c48c47ef917a1f0e04387c30fdd2fa61d8838c97cf2f743bb4be58a86172c2c74be38db61dda5f0c2ff063d2f7e2e4877a90531f2c4144bdd971e232a5edcbd90ed12e16016802b17092f6658d884697af18643254bd58c32193a5e9c3f906792f4610c8658979f103c1cf4bcd8b9e1dea5e5c87308712f264668824978f1bf43c34bc585b6026a5e1c84510e5141e283877690c7218c1e3484592462112466c92311992f065968822977f2eec3a346538da2194a5dec84d125e21c23e3c7c71221200e48d8802977724444898874976317245d84bb98ef6144c3bc4bb7810e04a43f38805923a20125dac77705960fca5d9cb910ef52ec63e6892d0ef5209e1d587688f931f244134baf8e7e210c49788fe975b1ba43c44bab85f6113a5d4c769174f243c5d2c92312412e8e5c7884297431e642e6877a973f14fc30a4b9d87520e2a5cdc4d90b4d2e662dc85a0972f1f2c4254b95921e248c422831e972723444244b91921a2e3e497892c971b0bec12b4b8b91aa24325c4c5ab0ed12e1e240864a970b186431d481f9216207a5c1c38b17031f3442d4b7f805600a418f488b9216222a5bec6210e7d2d665ac8844906323dc4184b7b86020ec418d4b798f261d1a5bbc2ff0692080418f864f1086235649788d496eb186431c4b73857209a25b1c52716c52dc614086b296df1b843594b6d8f261de25b5c61b0d6e1a5a5b4c61b0d6e2d8434b8b67923e2d9649788e496c70b7c04d4b6187761e5c3b34b5f8c361a8259dcb3b15be1d2c5714b5d8dde1e1a5adc8cd16b3248c4874b4f90a6236e47e88da968308141038b219642003a59dcae316762d0413f828104f227ec4dd89770e921d345728acd09b2135c2688023013601d45a7813d082605a41cf4b57873e06542d04b4f96762d0413f828113f626ec4bb87490e9a2b9456684d9169e008c5aac13d0b412d4e1fe839e91a31f244684b4981be0cb259fc20106552cee59f8b49168209fc13c89fb137625dc571874d159a04ec09a8b4f167601d42cf8b5189fe1aaa5a4cb510b4e2d225a8cb4104fe2d244fd89bb167e2d3e2f685eb01352d2e3718788968326ec4fd8b3d15ca2d2c59d86b316822b8c3a68acd09ae026c5a6c41107492d2e59e8ae51682104c1d24b4193f626ec4bb8b4102ba2d2409d8b4316762cfa5a1c6ad0d660acc2798074968327ec4dd8b4902760e745a086b309ae2b8c04d874916852d265668b478e9a2b8a5a2c2db03b52d0e2088ae4968306344fd89bb05be026c37c8b3f95ca2cf63a48ae296771bec37c809a96731f9c3ddc0630f761f6a59bc7b5001d2cd626c86b09667003c03187b512361f62598c32b165f2434596c92f10992cae3e6848311aa192a594c4d7164f17ac2cf4b2587d21de2591c3bb0ecd2c8604387b9123a1f9a58fc7e7010d2c763b28b1b8f8e249258cc4670d552c5e1ba8118962b086432e4b1386be29aa588ca6b161f0da451a4b0d961a2afc2ba8aaa961b15ac2b78aae961729b42b78a6e96132c1c535835f149d2c1e1a6835314a52c16560856b15b5) (ReplayFast.packedGroup 6 0x1fea3f8c9130fe1225e4918cb683a7248c0e9487d924622b242ec92310b91fb649787ec8fc724bc3f1487b925e22aa05fc87b017d218643d88608a2b231c28a4841918e22c2409c8c7114d118e47e84628e7f242439f4811920e1cfa3f8c9030e7d1fb647f873e8fd7241439f462b919218aa2a6c89f0a99145644b851488c721f4231430f90820c3a0e9c81303a51f8e40881d2817f1fc405f40878fda021a3efc7eb010d018e3f180628fbb1f7403147c18fbe018a007c7c1001d1efe3df800e8f7b1ef400745898e961622611c7591845216e30c885a968300f45a04b698e962da23dac02b0f69331630c8cc68ca718843294bf386e63312592c66717e5039e01d80e685d3028417442e781420b9a0d1c09f0345069604f81a4819f00a4067448d8eaa2c920f6c02b03d907be01581ee81cb00ec072420b807a082a104c03d0411083601e820c891300fc244448b807e123223ac03f091501360168474804f009c026452f814614ba5b0c74916c12db63a48b6c96d71d2c5b54cef854633ba660c0ab198112660238498892f011c24b4055808201522a0c0ab0a81035e01880d685fb02a417e41bb814e06ea0e0c0a703810146020805080a701040294b73851a2dca0dec0a703792d8e0238b6281e3010c07840f3808603ca114c0450451088e022822281eb010c07a41f7806607da0dfc0a7037d089e0228226845701141154225808a089223ec03508f907d601981f483e700cc0f94ca989de32a23dac6190c46189400781ef0f6a246c40a4d1f80e60f4a68ec4d70b3d2df60dc86169203248c4808b7c9a3714a428d87309a331cac28e87329a2f135c37a86aa9a2b013c25a4d1386962d22475c8fd11d53446027811a9a070c6c423c913108d239e49188e68fcf056422547db8e92341c36b80870fce24743ed8d030d7e1af40314d0f831e0e7a686c6c90d9601d23f2c7e5010d342e26586aa9a130a9c1424c6b890631aa683c5b31a0b0f0c3b44d038ece1d941e183c10b62018a680c2cb05920caa67fc3f119fb174c3bd4cfb819a0f0c18e4cf982aa0c723f0c06311761f8227cc72b09f21cc267bc1b7089933d63a487668f731ee40074cf380c611d43ee88839216220a678c2bd05760caa440c91d110133be0eb81f499db07641ce4ceb809e0462674c74d0b561d92673c04f096d339610286250c99338e29c860e99c31b443bb4cdf85020e7266ec46d0c75336e0278c0a99b31ec429f873099af0e941ce815d1685221e48d888699ab18e431f861d08e9334e10c833a99a30c1c1f4838c999f0f6c535441d843e0d0a20dc41d012a106a666c3f1199717743bd4cc996b20c6a663c6630e8e2e2c3274cc5880603b419e4cc3951e0eac5514cc189f2150265fc7a318f932f61a78cbb860e32e61eb832a996f240439f4bc5808a2f1265ac6f108221e22659c2f10de21cc2658c30105fe29a2655c1e919562fca657c9cb013532b630c861b15e11f9648d87e499572e4c18d4ca988ce137242dc64b17da18da034c06910b616e44fd48f5923623d2400c08701ca1fac47b8800994f0c0418d4ca5881e0d0a651c74b0d6e1d92650c7491891327e3a48764993b02ac053861499371b8432b4c998de61e1a467c913119d323e6478934992f0f7c64ac2ff18fa0d1c6484c678c32199c6334c938c421b446304c91924a2144196485590f62152647c8db0c95323600f80c5189d322e1ea844c99131d443bc4c878d9e1ab2642c7370ef131665c887768d1f31743bb40698c0202ac053806500d2171c30a868f114b1ec44f58a0b06be277a347ca0b0d1e198430080ab014e019403485c70c2a1e444fb8a0f0e9a27fc05285a918b219b4331855113de280c25a87ab08fe284c4f985d50a8624843b28925122622942b3857301b2044c4eb4921815602a435a86b70e5a1b84503468f8c0202ac053806500d2171c30a879113ee283c3a685a913e6282c3a3890f12461eac4908a130eca1da435a83a70d1d320e5d3874698ff0f5419d4c7d87761da2632c3d507b63192488cb910e8d1a3e2ea8543121e24444868923122624bc45689330ea61a3c2c7877b023a0f541c48c6498530f6c3bc4c118c3618e23f4c7e9010d231646388c496cf007c09e8c4e904f209c4fd49e796ce1a6242dca0b104f15ac4f947cd874e1da234ac74f07621da2300c9f30d2a18044fd856b14151f163a788268d2b1a5463e89f30b521f344f58c7f13c6282c50780a90f8a1b8c5038c110e96320c61447c5815602a43988c29121e1f14490885b0756279c640c40f0f1130a633087470ade0da46144c7f8b5227cc63e86950f9a27ac50780ab0152282c640873118fe243c3e2892110b60eec4ef4c81941e1b8c503874b190231fc641c90f0f8a24846418764990302a46084c7f8cc21d1c2b78357185327bc33f89da8f9b30a44f18a0f015602a44ef8c7f0f0a0ffc39789e70d6a1d3c1d887cd0ed531fe61489e3141e02a4053844d074e216c3e6c7cd1415216e05580a90ed21db43a586b5140e1b8c39747cd923e1f3442d89f70bc615ac4fd4c298152029c202844f06e632045054695941e31f44f985a90f22282c3d0879f13d627ec2dc89f70a861d3434a8c290f9a216c4f183731901216e3a6854310b631fa614c0ab0152247c4ef8c290d6a1cbc3718a0719071adc4ff4c818ae6)) (q (ReplayFast.packedGroup 6 0x1cac32c86ad059e0be410f82829b9b173c56349378ad627c2245c48b11132494423897f15d618ae2b58ac08bfb14142ff45158fbe2c7c3fc8dcd019e02d405887f10d220e42245c3eb07da0c041d886951a0e1d9c2d88df91bea211c3e38b7f194e369c18e897f03be1eec3f087c111121fe42fb85fd15d615e4067800b016a1fc40018b1f16f215ac2ba866b091618ac3ed868b0eee145449b4df98762282442589fc9beb37d407b89a69beb37d46fd8df90ad626126fdc56b139137e6499891b0d9e173c34a85b107621d9c68383db07d60fb42b5856915d607a44bf86c310921eec3e487d1106e2c7c01382e917c608f411a8af30cc22fda6fbc1df166537d61d88ac710962b026f9c3011b4e0c743e080b1101204a25c1cda705262e0c4214df18d2209aa6f7c8db0fd537b613583909bd7186c5304de98c3e18743dc4de78da22b7a6f2c1d9050535fe1f68d7e9bc72aa41eb8a7e9bc31fb446586389bbf234431c4ddd89ae1aca6edc09d014208f26ecc2bf059208da22dc45b112d35f61968d011afa039a2fdc5fb0869375e13b86ac9bab02c4094880910760b9a6e9c1890899374600d80170089373e18e814707193736402882d04d60e4405881289b7f07a430c8b250dba36fa6c6c61b0db23632425c1e90cde212c6534dcb83d218fa5dbc2c5176d37262908ca89b8f22642974dc586c6369e1808da69b87152c3de4dc183d218645928be31b7f18ec58f84e90f7536f6363806311e536ee13381d29b7328044e08b389b6f0ba411e4db58ce62ac26d9c6271b63152444b4daf83fe07f45904c5998b21d1a6d6c575157136ae17187309b5315d452a4da7875a36960f2831a9b4708f411d81c5041936862638d9f879e1f626cec85f115e308c1c54d9b8f9624e26ccc3e90659365e31086d1112e365649887769b272c046c8cae50ad62b2a6c7cae315fe15ac5644d8d8c722c7c35c87ba9b170fb41f58b388f7f033c3df87f89b131ad45924d87824a2cca6c2c7f70fb9360e47c86de93ef27dc00d8017003222b26c0c301112d35d66ba812688eb189423a4d7f87d620026bec7ff0fd135ee44b89308347068c3e0880e9af3186444b4d7794b2172c52b4d738c3a35ca5d1c3db129e2e8c3bd4d75900a2c7a6b9c61f164135c66b8836906be28ca6b8ca3906c6294a6b7cd6f06ae0d8c5274d6f94660d3451a494f8752253a6b6c7550ea62a1a6b5cd6b1ada2b342ea8abe9adb17342e78abc9ad72b9456585cb15b135a6183832a9acf09cc3574d6595c216ac56a4d638a36149425a4d6187ae0eac2194d5f8502335a6aeca411ab715ac51e4d5994f21adc53a4d5786da012c11e4d5595ca16ac56c4d5395de19bc52641bd831206f26a8c2d905ba076a6a7c21d0cbd35365758af9195a1adc31e4d4b95d630dc57c4d49850234343564d479a1a1aaa6a2c0990a421acc4a282829a8719e432b4d418e9e1d2c5474d3f8a4a148423540f3832603ca69ec525093134ee3a6874b15a531063108c409a5b2b7c2d58ad2999f333c6964d3987b60fa45354ccf8ef634a46674d339a6634de57e86b715dd34d60c7813e9a672bf46958aee9a6332b4697c6b70c6d34b65408bf114d134ae30d86369a530fa43bd4d27812a17c2692c093011e17c2691c70b0e2a1aaa690c74f0e922a52677c19301e1331e23d84b0996f11dc25849a79376269a655c19301e93286052805486cf0d9c51a835114290d9e1b3834f1431274e4c38a0b00e9273e56d8579144d272e56d85ab159d271e00e82d50506019c00b49c394ea25fc52749bf9446037c53849bb935e2afc2b98a2492e718042df8972936f1d343a78a8693670a8435649af8ad615e451049ab920a15ac01149a795c22b1c2b68a2c934700c401a8556933f296c4cdca570ad6298a4cbc047008a197a4c9c6191317080444b864f0acb1594197498394f6240c0ec833a92ff07a45bd49738b2e17044a28074929f0c041ad894983d20c6a4a2c6ab054e1aca497c1a106ce10e2491c1e716e924763338caa92371e54650402392de008a485c967121524264af8908920f262c483490592ee2412481c987120523fe4c788fe91fb260c47e48f792d623da477c95b11dd23264a988c8918f25fc46348bb92f622ea45ac957116922c64b188b0915b25cc456409b929e026a455c94d115501060178040806f251c01b486f804a21ba489c03319dd0156017805480a300bc0284053805e014a013c09d0072009a04dc9490135006e00d809a8033006404d4017802e026a011c9b30045242e4d580229213268c0114907939e008a482c9bb0045240e4e5802291ff274c01148fd938e008a47bc9af004523be4cf80229193265c01148c79386008a45dc9bf004522d64cd80229163269c01148ad936e008a455c993004502460488022811f023c0114047808e008a022c045004501060208022806f00dc011486f928a008a049c0930045010e021802280c721bc031483f90de20fa043c8bb010d003e45d800e912722ec44947d791761f5a3efc8f70fbd1f0647b87c08f7f23dc3df483b91ee20ea3eac8f70fa91536485854c8f7b242c3de4819921620623ffc90b0ffd1fde48587f68fa7242c3e948a7923a23ba44fc91d1169224648e8890905b24744164817923a205a3fac91d0fe920ae48d882a9037246c40d47fb9236) (q (ReplayFast.packedGroup 6 0x1fbc2ef4e2d88d2147c24b4e2b91a21faa01cc039007a26f40f482389c53376c0f489fc993b06e41b9844a8c03327405380ab0c02185a3e7c7cf004d389e0138e25847a08e415d82e89c470d8c1ad8aa49c4307341354ded8b6637761da87689aff0a743b34d5b85d20a641d987669a97100c6bf4c8f840235a2636c62503fa19324e9c46709de11f24c1c99f000e29344c189d316012ede63685fe93a70d8c6f64983800e2c0a44ec1a1019d039e05780e6901f0af411d47df8fbe0692315c847063914565ec869489172f6418e44818db612046478be288eb0f6c3bd4389901e167a003c48b1b1e28244e4898515c21d546e6800715aa35946fc869507da0fac48f8b8f158e1ddc2a1838915d5001e2458a491b1e001c570836107621d541808515126624c44238ba510ba1a5468385b108ea38145db838c88eb122c23a8d8f0f662924003834906c228b41a2851512622e9434a85a915c216c43aa83b10ece341c4998847119e28244c2830107aa260c57581e918421b0c19088970fba02d42a6c7f7019d14562bf848b1492363c23a87b3000e0d2457083611b9a28b41a28a0913920ec43aa83010ef61ddc1ea83ed07d61b3c2a68695124a247c49488cf108e2e0446289830b7e17044e98ac7051615a457581e9064218ac3f285151132017c6ee462b85f21ddc367877b07aa282c4c385050dae17fc57c81971a1a111c15286ac8a9b122c5248d8f08ea1ecc003834915c20d846e687550eee1b3c3bd83d514f628b41a283b1060216a42d885b3158e15a455b854d124a233c42389828a9b2bac50489c91416261c4c287550ece352c35a86c30f76380c2818be315e619e432c86ad03b208845f98dd0800f2b8452480071aca1a54492884712fe2baa245cd8f091629041b1889c8917122c1b18d5a891735743158d8e800f1d54245854d0eaa122c003462b8762212c3154e1f95f2387630d8aea9c37163c27185949c3303942b34e178cd637026c6c6d71b19203e0c785a48fbf1f7c4074e158442197a709c21b067538460ad80c301ad383e33582010e8e2cbc6b44e0d860238326c6c1e90cde3632706c3af19f1382e27587ba9c13077c18f4c2f86020ebc6174e0784c21ab2702c3b30ece0a4c1c54e0387da0fac58f4dcf8d86248a6ccc3071b3135fe200888888eb11d44cf4d7381a605aa1c7c38b071e0c340944389924a247c43d858f0b1a04941c4850d1ae61fc26aac4ed0a8122264ef801700360064477469194b6173c52b44759b1e1a4423a8a4d1c0629346aa8695124a211c4bf8aee88eb373c44486911b1e0d8c23a8ae106fe34846fc8ad488eb22241b18ae111120d241b183611b1e1a446e683eb07da0c041bf8d2115aa35944c289c914121a54492891f17de21ec5c78777158e150c2b487f10b1a163c2868461024a2c7c3f48d7f0f72222c23a8566911322246e7cd5d149122266c788891b9d160e487890d10ba2e3c1c685830ef522263488d8f1c0a16ac44486949c0b2b542b58abc9bf316ac2e6869517ea1dea348c691149a37e4701c363160138060bb80b7025137e63488d8f149a37b45804df58c32199c31d4ded8762212c57746919b1e1a446f68a409be7211c42f4ded9b9e0d8c5704dcf913a2b826a6c5b50f8222da44ec3b110962b6a348cd8f113a1a446a64da7803222d2348c30107620dfc690869106c60d846e6877b126624c4423885d071a0e2c5d2830107620dfc69086951a0e1d9c2d88293176f261450487dd0fee2bac0f48321170702c406748318032240a348c0070a9b0c041d88dce800f15fc18083b11706249448f884717022e3c5bf8ca71b4e0c741c6838b179a1de43bd81df01620b142e98129100e20243fb8831019e09ac34887f10a9a001c5db857914112e0e18083b10d2a1d9c2d88b831bf237b43bd89331262211c42e8b7f063a25fc1c687c101621fe4067857915d537b62fb86949b9f341c492891f108e2e046e74bb78ba2174c18083b11bda249448f884717022e3c18e838d07161de40658bb69bdb17442e9830107621a543b385b117061eec3f08b1f11e237b43bc89331262211c42e8df3071937b618083b10db20b141c586c510be211c4bf4b8386022e0a6c2cd85019d227644e8d4d9ab6292244ecd8f06fe3484245836106c60d141ed83eb07d20fb41ea83010762261c50589c9141229ec5528a2d1b9a37b4492891f1252233c4238b81171e23143bb86cf130616a42df85c11a9a01d4563805f0ad22adc6fa87c3113a2bac0f483211bbb053429785fe9a9b0d8c1ed8aa507d229ec1f583ed06fe3804701498394f6282c5638569156e2bac0f483210192155c236847717e60cf419d80eb1306240c10f821b1a9a377400c4e039b9a28244e48a0b130e26142df85c100ea2b1c14585690f762adc6fa8b1e9c03137c030836307d229ec1b08dcd0eee211c1ed8aa514122724505898707d60fb42bf830106fe170403a8ac70ad22adc6fa8515064207a47004df58eee1b5c57c86cb1be914563ef85150ff200240674e0186c62baa6ffc2f90e6537f63688af29bdb0fa453d8dcd07b62a9450489c9130a0fac1f6830107620dfc34a8d070ece16c435a8ac70ad22adc5758d4b03d230dc36187bb0f821f6458f87f9105637d44998931108e217419080cf001202c46f64df58eee2f8c3678af30cf2) (ReplayFast.packedGroup 6 0x4435b88fd1d1a1ad41d3831f165a00d401880cf016a02bc345832d115a0f54355839f0b36155a019c03312d63a142ba8976817f0bfc4a38025112e391c30e87b701b6032c05f4e85806625ac00a801300223a7c2bd88c881bb0fc406e832c8067005400980110cfe00cc1bb88c9006a00bc2bc8e8490cb0f1c3e0886481f303e40bb4e9f86ee39020bbc0110026005448340f992c639d44af8e9f12b6263c3aa83e9060e25344a380150026009400883b11d5a240c3c980f9063a210c4238b8f165a2e044928b6d1a522ee41968d01071a381434a876702fe1f94275814b0fb103e61d8875507d20c1c4a689471d561a5460f8925123e21445c78b81065a34a45dc838d015e03e40bb855d1af93abe2d485569c8300c40178e409d5b00c40178345069639044a94e9f9cea263c4b1895f002a004c00888ef12ee1e5474f86951d5716a44d14e9f92ee1d541f480150026004448f8b8f179a008a73ace9f1cea101c204809b0bce3aa64c38011002600544d54e759cea3a9e3d687889d4b1434751c45709891f363e6839e9d430bcc2264e9f9cea39f274ec43d0c2139f63d68786878b1f0443283c49ceb39d400a80130022240c20487ad1cfa1e2a74dc7470fda243274cc75507da33f274bc437029e10ca74ac21705de0b82749c21508020d02748c1eb076e0c6a747c3ef1a021de2746c94d002a004c01280110d9e1b843bc8777118e0fbc722866317ad3a2e13f86ac9d130f7c1954c298eaa30a2743c74918f939e60dc844e806700bc0198e789d0b25dc741c53f096d315633781e918aa1d1a740c1951cff063c1d04e758de239d273ec5e9135539ee30e861f0f6d39e617d825e9cef046c08b8185037d39d6377809a9ce71fb448f4e718a421692737c189037d39b636183bd0ed930460f58c109cd70804311832f01c21ef2734c07100de1b32733c485090e2c82732c8550e7d398e09a85a49cc3119424c4e5f874a0a941e94e5d873e0a941d242c1858207341344e5b87760d6c0f48e5899230f7c17f8c9116c1396646788471caf18e472ac73b0635394e0c481ba9ca3103c1ce4e4f89c20132715ce2b0c6d2cee3a78b3b151136864fd8019002e2412345c87d112e163c2c984610d16175c2728da09c9b16842d3816909e201d2725c61f06061fc2724c3c10d861d9a723c61f0606225a722c03f0f76390e2878181163d388606583050639327602784b2870719bc3a341df8032006c021405593060dfc0ef8383079a1ec41d883e907aa180464e884b00aa29ea64ec98306fe077c1c183cd0f6218041d883e907aa29d402acc9d00aa388264ec37f03be0e0c1e68c9d130539060dc811a9c7f175c5f14e21945a289c425c3631095386e37086589ab7150c3f6438383be0ec41ed83831c462a944258a9e8707077c1d883db07d20f544c187b1070632763d8860107b60fac07b836100a232746ad8e40993b03dc3d8860107621d5429f8e3f124a24cc34a87670b521ad43068617134617240db81b10eee1b3c39782f305f201d423d8cc70aae149400b80d687070e0c70d884b1939356e1b083b10eaa0c044248843172e1f245c0892b12321a543b384eb1c8626145048ab715d6012c0f48c370ce21b0c11c823d1ab620d441b882b0f76052c71083909c870ec44258e3b156139064bf8aeb0af62ac271fc361108e25fc5758e3d8ae62b0264eca7b193a28b271dc67316f1386e1a28363089606e45164e178a6e1832704c57b0ae22b1a6e0c573155536362eb877680ab06e41b9844f05560f440b481670c2e046c29f805491f714f430b47e383720dcc08d4383953e29d464e8a2683bf2bfc4c181df06c60e0c47d43ad8baa2b221c1c5c906c60f6c1f483d506020e9c1d783ad139a262457681e90cde1d1c4878915119a21143e4831f1bb62a9c3f187b101960e0c71d85d71c06362c6f4863909d218ea1c1c60d0a7e0e0a0efca0d03bd3376487874683bf260c0ef836311f7212c57647e394fa2a9c51787b119390e0e2bd8ab886330be439741df86c627344c481df0f8e0c620efc3630632077c3aa89330eee22bc1c183ad075e0d8c180890f119a21143f188fb1c06362c3fa8e1b0a9615240678e090f7123ee1b1850d0b2a164439c85a915da07a418f80c91c791f8e49987e3075a0fac1f683af121e23343aa89330eee23ec6c68aec91f71f0c47d890f119a1ddc36f866b1b822bb23f1c7550eee0f6c1f583e90db6144456483ad06022434450890f108a23341b18e3b15da07a4337831f019238fc66e80af0acd077e1b181df06331d1c3378aec83bf1d54499877711d222bc1c08383075a0ebc1f583ed0602243c48688cd108a385c18c8e031b161f0c47d8e1b0e72152c2a487b903be1f8c6d786df097a1a7c275859086331d544998777115e0e0c28685950b221ce42d48e4101920c6471e4e17921e23343aa83ad075e0d8c1ed83eb07d20fb41808e430192032c18c8aed1c2e38fa721c90f108a39061b18301063e07a45764e3f922a1f2448788cd1c762bb43378cdd112e37a430f881d106e0834174823699bb1ce466e85569c7b155c2368aed0cde18ea71dc5b915ad2d665ac831c9c73071c147826a8397072c0f74e358eaa217c4998e349c6f073411b4e3587161a243bc4e3390063802718c91f10f61632717c86112551fbe0dc86108bbf)))) (q (q (ReplayFast.packedGroup 6 0x1960328a0a904f1e742d5882717ea327a509c25f04ba07540fa48278f3a17345fe406580ca209a507c151086901a61dd82ff063901960348a1300ca282a501c353066127fe0ec83a493f70dc466949f38e921dda4f7c74f07561d9a4f5c4d90b3d278e14c843284930d0c124833c93bf2d6c31d49db827a0e8a4ebc6b70c711a1e2c686870eed019603289f29137226c29749219d6e10d2452c13d0b49180662e877881530d2448e40a786020d8448e40a58cfe12da046c897109e2d22044c5431af63b02034c7ab0c0101960538ef7114a280c2b9856b0ade275c4fd89ef0c0227fc03480650cc21d1463b89db1a9227ac50787491242022406c808d13c632444ef408d81520294045c21906ea0972044c0a7014a022c044808d0232044c1ba80c91112278c17f83bb1299307608d8119018203d2452c56b13f627fc452860080cb3bdc0328c1c98cb18ec39d831e983b02a405380a5011602240468747068a15cc2b789d713de046c08c80d1111203d41af836313d6276c33e8c1c914b2294032cef700ca277a503c4b51cc212da055c49900cf11a435540658f62283c4868b8f121e2e944f5876f0156029c044806700ca02343a483bb16c23a1c61b83d30d6a16a4503860f0b9217cc3bb877b0d9e31942ce86aa914b3bdc33187470ad627ec45286009def1e443cc860113f53bd61d58a689de70bec395488f8ce207a4447894e8acb1cf42b24ef18f9610ca75cc33f1d720cf2777c2810d612d1635182b1168a25aa776c4ff02d201d26e1c5491b8535d62ca858d02f2052c6ba4eeb919e211c72a863a9dd319ec773c2170cb130fe3608c3e9d7f10243c54ea9880e1e22738c9e30032005c00d89089c9b0bec39945fb8bf617dc3b445fb92561f2c2fd4e418ef22ee40ba82bf163d37466af8aa70f362c0a6afc7930f422aa265ccaa7152632e453e4d498a7e1ec430b4d47805a00ac31f4d2580c623cc3624d0d8c623952679ce710b41335e4eb80190036005c4644cc985fe0d1c1954c8f82ce035a5a1cac3191e2a12008c0111c99077e00881de934700446e84997802235224c7c0111abd02460088090930f0044692497b8022351a4b9c01112e5023e008808e8087004402140938022024a022c0110089011e008804692df00444cb496b8022335a4b3c0111a1901d6008807492c700445a1495b974a225c3b28d0708b216c4679495789fa11f24a9c7530baa1dda456c4ef09b51db60ae813e80d70a8c1414033869a0bfc6648746805f0eec3b6402583fe376432640158022011402182ff0602242465288b08027078c181831e802300540098011004600540098011120600bc48387a1004a242a017c95b005e261c00a801300220d7c1b1890b0066255a017c9870022004c00a890713463aa42dc88ad0e9a16a44bd806b0eca24943e3838312ae3aa400a8013002200bc4a9896a80d7004400a80131d5225ec03581e912ae00bc4b5890312a715bc011406b8022004c00a896f004a259c0358902804b3aa4012801500260044481857312a60dcc720406b8022005400989a31dce23f4483806b131e25ec75485a91d0e3afc49289570f8e00bc5bc866d12d501ae2d4806b12c6145628a8b7a80d71b8c012840f0f121e3c3d5806a9d7f004400a8013134625ec481866f0e8e243c5d28ebf13553b9e4bd80150026004435b89069d171bdc7454ee58de61e22771c7670e6a18e2770c18b01e13b7e38386129dbb19ec5e84edb876e07ac1914ebf802a004c00885a90b723afa76cc2e503ce08da76bc53f09613b561d4830112393b4e1df85af0ed13b462ec877a9d9f0f0c06683229d9b176c5f14e8d844a0b747464ecb8da23222764c2e30e593b1e237861d0c753b1623f8cc49d8714dc3944ec18ea617543bd4ebf920e22b43a68c269d7b167c29486aa82eb05cc0ba877a9d771e3c385878a9d730b6c1124eb7974a21ca75ac74f0ecd3ace11283429d630eec3a5876885771eb415d4ead830221aa15dc4050f11026e163809a839f073c0e2831a81370aec219406d815e2cca035c06b00da171c2cc85ed0bd62d3404d49018e962402012c02512b536960c88187022525de1db8da4852b0edc18d8295086500960088015002625bc01289770ad6240a755c27f07493a7e287864a804b00540098011004a008a746c2d50d592d3613f8b4c9ceb16a43084df787761e5c2194c2d83ca37da4afc34707ae30b201ac83505cd00be01a802f0cfe3a0a012c95f05fe00944b38347002a004c00889070776268c2d485b9115a1d342a1890312f61e846138925108e1f1c3f8831b0c5e1d1a678c77b1772177a012c025130d25362458766804b00944ad40f98dda0b5432c402581f2257c73a898f002a004c0088033116a00944bd4177874e16a43b440bf8dae1f92012c02502ed00c62868594804b07a4337834d05fe0dfc212894d004a1d243c98b79121e24544868919119a2e9442287c9171e2cb4724831f06360f0c4a387bb0fb21f7441b880311063a1401880cb024e02fc39c863b08b201346ab8cf105d13a161f8832d02fe1dea4a3c6c11b96139c3b24031869a07a417f866f16f2243c422831b07860c7c1bf88031d5600c4345c0b1024d00c63a48793069a2de44878ba51c92009417f884506360f0c4a687650d821f743fb890d171e245446d80150026) (q (ReplayFast.packedGroup 6 0x233435a8767193e055c2da806109ce3e943418f6f14a20eac5298401149e0c1c1c9826b1c72187c31e4fa589e632a426e853f17fe11a438a84ae9b4b1684128890d171e38cc53383d51ec217246d2877a9f4709444868b8f1c66299c1ea8a630d9e2db45324fa1831a16827cfc13507453e76128890d171e38cc53383d51ec22f346d2c74914c9307e13c86ac84a3298c128896392c6285a128ca6304a2352a1c2c2d10e5909461c28a631ec209443a38661133e29741c186631466297c29f804f1dd212dc44485551b490e165318f6104a21d1c3308c1f14aa267c2998a5d0706198c5198a5f009e124c25a425194c6352c0328251012e026471983850842298c6b88963142e0d14027899f0a6619fc25b855508f6046c08b81b5067201d47cdc2f704b93e5e33f84b4870b298c1288963142e025c1a283851f2a35ba1c2ca63070a352e52a8c1f8ade295a1c2c3f914a2298c1288963142e0d1452b899f037214cc52e8a651a9614941c28339183d352e3d88614870b38cc533875507aa3d842e485e10a521dec52c865f1262150c52f8ba510fa18640448d490b521da41c2858e983f06e408a85531a91258e2b98a5684a3298c6a5834514c609440c881870232295c2b78a55009e35c45f98d6e84a30d145318889178a0b4412884011ae2295c2b78f3914a9094616882d705be0d145318e3314ce0f547b08a4f1ade2c1c1fd8a510eaa3ba452f8f3914aa15d452d87b1037211445328a5d074e3e5c128825712c6184430b85c90e2e1dec356893114c22e9461b496380ca0e9c7b085a90b8a307c4b18f998da22982128c06504a20abc77981f51dda0f4401080d512af255c2ab4f9784aa046c15780d507a13ce633f8f389f2b298c52b899f0ade06e452a8f93809e30726a5ca1706d60d645298d4b149d3e461ac8a4e9f171ec47794e339c663e2c2f3899e9f1f0b8c74b4f8b9c661e140ca8f6114c63e447c58889149e294c58382d7082229447c98a610d5a1ad453289ef124a1f1c7c787469f2729947198195111210445288f91149e298c7c58b0714a63d841d58f930e8e243c5d28c3714b93e4e71987851f1f3e3c52e4815903620527c8c417082a22227c4c1b90c2938ce53283d51ec2298c4ee89591f120b7c37186e90dde1e045308a5f11121d2c2048413030e105c5298a51149e0eac1838b071336296c7c8890f121a2e9442e8901165a1f144f78e05071a0cb4275814b0fb2161c7194f918e8e19a430a853f14a93e263c387ab133d1a2e2c9858d02f61a2a7b0ca630f223e245338a650f421e7c5298a5b1ec2102420388890bce2d727c7ca630cc2198c7b98a5e9f1b19fc3994f619f12299c3c8878b1ec21e227c5c409080e22227c4ca630f2629927c3c191018d355628b8d549f0b24c424640e981d2023a639c74918e53e0e4c18a509f030a8417e4f7f80ca18140db89670e5d3df605d81269ef7098434c4f7998522fd44f74f77844219627bac89712621dfa638c74b18e2328a7b9c1950cb2195c7b8c52517893dbe032813d026a04ec26b84d109b2222403a88ef04fa2d1435682df1aa20abc1ce4f6d8fb220ac1344f6b8bba1dec0be85669ed3120c368885a968b019426c84d1026a04f403a8b4501213d9e4f78bf508e93d965c7887b0ef61ddc2c682cb0a1a30927b1c21d03b53d8629485e90de22222697c61b1a5d3d7e5288307149d3d7627884dc9eb739cc3b24f59951607a451b49c3938628d27abc19108313d562d3859f02be04fa7a9c4af08d212627a8c0c5027d3d3e032878b1e7a1e1a7a6c065002e077a7a5c06504fe25aa7a4c2791e8f059c1e94f45882a3d027a1c6f90f0d3d0637d87889e7f019400c801b002e241a79ec19116c53cee027825e9e73013c12e4f3785ba268e03289a29327199c4c94df98f2a37e2698c6831a61304635d8c109e6b01940ad807480ab08b402a45838eaa160a5d1c7551745399e01f8e669c0b1d3c7024df98e9e37e2003c76f000d365e3a88d969b5f00f46d74c91868e324262ac36318a936e64be8db888eb1d5423a4ed586b63b524bbc35b12ed37b63a78dec9247199c4914db38eae36ca6a2c5291a89355e3398d56989718846254f178e9e3c5a6e7c6671b9d3ba63768ee89c7f1d4c71f4e43807e390a743c7971d0d34a63aa8d2899a31d546684e938de6197a727c3711d25379622b8e4e83af0b546f2406b83ae01aa28cc4b30a3212da799c0650032005c00d88c69e63019400c80170036242a603cc071e593cbe2498d429dc303147704f2d80ca005c00d801912dd3cae0c983429e53292410c8af29e4f03440634bc580ca2f124d1c01913453c961f48d689e470eec634c34718d13c8618280ce9e3f103c19d4f1d8f2a327a78dc74f0762253278cc5d117c53c5e1d887669e2b0a043564f138192155a771c3bb03d2396c4928ee3117b234445e4f1184220cea623c3d7188d395e46688451cad3c3e0d083bb1e1b10d421c82bd05cd3c2e37187ad07fe1e22784c2ff065d071630f81c50c713c1e33d825c9e0b11b425b4f038dd23012780c6dd16da0b1c77b4bc1865e2f0411c4d1385fe344a77fc01f01ad3bf663a87789df70a6414f84389df30a5c1734ef78c321932642c21f03ee076a63bc5ab19452ff61b4838294170d3c1ef86190cce080432688df11b6215449a8c851d11) (ReplayFast.packedGroup 6 0x29f453282ff052d417e5818ac90b9e2b8a829d0531581417656e85cf15853fae3a88fea995b32b4574862115cd416e3a4874b15f9416656385cf15c1415e5828aeaa0ab1dec5ee8636a0a7173c56d505185fe2cc2827cb410655413603a84d112f5412e0c8818b074941260c580c501e9411e038807307a141163d88f889717198c77b8b8b0e8d0f961f283e7163d410e47388d6a08307fc81fc6d50c99406600c901891f71ec447d503d85de40ee200844e9e0f0bec783503999e632a42d250378dca1b9c7a650359abe2a943cb8b00a0671bcc3c743f790da0fda6c3c1211b0d40c6075837c854b063c1d28863054a0a12817c3b11e2e40b6717838ca057014c12a5029907a3c327e3c21506851bf637e8fc6a04f03b41a04bfb8dd22fea812c4d90d55408e1dd8434a0430dd46508112a03f0fe41cf501d84320dc433d8f3d13f5406e168872ea033005c00d88fea02f14a40ca82df003140563988729055a0bf2809c8190fb940163749004a02313647d44ef19de224aa807c01b002e0064011500d95321e9455f500b8f422bd2804cab115722ad461a8a96a00f19641108c06a00b1eb43c6500399420462800c40f0f1d3dbe2f28f6e9fff1b9c178872c9ffb0ddc0dc8114817f1b6405f4ffb86e62f4a7fcc4090f113fde3cc80069feb32d43c486ef1e993fce10c833e9c1701d440ac7230e2a0ad2323c5a10b3e04d42688074845f0eec04d843306360a54117820b102a07ba036c7970e920f7c323862300d90a661dd87970e9221d449289331bee10d45b08c7d053239040a88e0a9fe325140eb4bc388662f0c18d4fef9fde28741a98a189fdf0dac1ac8a6a9ca7185c729860c9fdb1d643ab8a8680db0eec1a382ff0ef224cc4988939108e21445d287cb06560cb463e8b23052a0c740e7815509d601b27f5c6d10d1e31027f4c5c512cd2ebe4a78619175d3f9e29b8b7c9fcb16bc59c4fe380a212c27f0c27d00313f7e37f87889fbb183c39086109fb70f2c1e480749fb312f459c49e78c3630dc35b89e69faf0fe419d4c258ef22ee461249e3853e278a7eac6e50dce005a7e9c6ab0d620b643728da6971315fc4db8b889fa33f44521866b15cd3f46331866f14893bb6576866f149501960328eec8023019400841df80ca077a4cbc065132d263e032898e92f701944bd401980ca006200bc065002d006e032801a92d701944b5496780ca259a028c06500a1014e032805296c701945b1407580ca01d27e7c29f07892cc6335820116621d1a7e6c065073a0e7c13c813500e93f2e33181eb16ea0a7c18d4fc98cf21bac7e3c4930cb53f1603289a3002e006c00c80470cb53f0e30c86630c6d3f0603285c10b7e01d27dfc33b02160d0a7dec7dd023e1fa24ebc61b13ad3eee15781f49f730d74710483180ca006c4184caf80ca17ac2f68cae9f6f29cc1008adc9d6f3adc4f74fb58fea203276fc7051dbd369e032801b1b4d3cf6032833f0cba3cf432c4d0f82be3d42431c1951a1d0a5e1a482010cce18640f4863b1196234c46a8b2d10522e5c77b864f06560cbc012823706360c7c288817d052e109c0a987e510c53ece03285c30b8a01d27d8c77d1f5f317477b4fad9f562c0c3a68ad89f571d243a98ad69f531ac435582d905053e9e0328019002e006c4584fa595461e6c57c4dd19ba22bfa7d1ca810f362a427d0c51f08d2136a7cec02109aa0a127b7c06509a201d42de812f0b413d8e37f878e9ea3062c7a84f618c221c6c3074e3383ba0ad2128c69104a224345c7890f174a38cc53383d51ec229943a4877b0b923d8c35a8c9f0b523dbc28f8a570b3e3b0452c4f6f94c638cc53383d504a224345c78a6516da3dbc5308f611d96297c36787490ef61a44281890f174a23344ee8959133a350c32b8a550cc2301452e4f6f9ec22994128890f174a38cc5338f630d6a327c2d4890d171e0f543a4877b0b921a447b78d1d14b13dbe7b082511c66299c4868b8f07aa36927b1ca631c66299c128890d171e0f547b08a6516da1b3c3488f6314c21aac26b8f6e9ec738cc5338251121a2e3c1ea8f611ede298c7198a6707aa09444868b8f14ca2db47b08ecb14be1d243bd85c90d9e1a44281890f174a23344ee8959133a297465185a90b3e147c6a1865714aa1984602489f832a3e82348c89f14aa09444868b8f1c66299c1ea8f6114ba299434888891b4a38cc5338251121a2e3c53183d51ec21d245dc877b133a25644ee890f119a2e943368b6d180a298416b86cf0d5a1acc35a8767193e3e742d48157056e172442e8a590b4213645a2811d14a20ecc6a68c3f08e61cec30e86190c3e18fc1c98a5f03ba09ac7b1883311de02b40074f9d8b52055c15b85c913ba25644ce85cd0ba616c452c8b1f0b422d143dd83b314a11a467198a6704a224345c783d51ec229943a4877b0d2206347198a6704a224345c783d51ec229943a4877b0b922e647b7ca591b4b3b0452b4c058c3630dc35b8ca30db218e461f815705361f043dd88b7163e174c2ec85b4913f09444868b8f1c66299c1ea8f6114ae3b0452c8f9d14b63e8c2dc8da5031a22245e282d7113e1ab45308ecb180a297a44fc251121a2e3c7198a6707aa3d8452b8ec114b23e7452d85b91b4a063444482b714ca1d245dc899d13ba1dec2ee8b1f113e20b42e4859f023a2974487885d174a))) (q (ReplayFast.packedGroup 6 0xb44048847708f201d483682b4a19b1b443bf506d83ba17243308dd120da19ec0f9506da0ea41b2863c59f0cc2104459385e300363cfc798890511fa22ec3d1874b0c361adc31b88d1124e2c8c44450558b920f54236840b081e41d486285e12032006c79f8f3111fa22ec3cb9054a18b261c85cc477211942a6654846701253d667ac8a509f333e6452f4be9913e42e486b842301320b7c16d90c5219a0b4485487b10e5e12a427a90c708fa007c65586050b9211b4330868117d2437c86e90e9a1ce3da65758af915fe2adc5638af30d6e3da2873c793214d43962b78ab8a1c72adc870ce091459437e16882df0e5e13d423e801f07aa11b48358c85068a11446478b0b069a3e52865ca7f069a299a5f4c89f08460b4485783d508da3ff481c811d027e05742288345190a43745f48a2f21962b2286ecacb21b72aec2b78b00a1af433485490b9215e227c11483d508da198420090d70b92178480c801b002e436679f88bb106223f43c990558c361adc82a50d7a15243343d88bff13a6167a5f4c79320c62a4453188cb06022e045f450d595de2c0c5658abb1a6e2bdc241885aa1a702642f850d18aea2b6a866d0b907aa11b48668cad0cc241cc6c9906b161a19fc867d091133d433633c908ca187128c86150cb8ae22ae2854c89f2172107c16f90c50132172416d846d218e19841ea8dd120d63214857825121520d7c33f90c9953215bc54b50c78cf2430c32f50c5813232a42cf50c388ca125a860c0c501e1418e3c99062a17f2bec85ec6d115e942e6857822907aa11b43309039023a063485c85eb0f0a1e0c2f190bb2036006c00b8fa71e7e23f445d86b70c3618dc4658b8104a200545f450bb895213d42a050b9a07208a42cf8ca909de148c233809908fa024c144813300ea1e1c85bc7230cfe1eb40f983cd056942d60f982b4a1671e4c4814b13962629ec1a38aa496272c1c589507f90a21f1c3a38c3314f5321683a8c851a661dec49987c70e8e41fa855d0ab0eaa1d4454750ab952a1d6457e415b887e42aa061c0c302b542c65f488610e7d42be6a08a930eb22bea856c0c501e2056c08d50ab887a185a699cd33160542a68358cad1ae241f43a3890f121a23344228b8f0ef241c4705909f95262994553894f149538ce27a872e845308a444f8019212638ca83cc8cf0c6d419e54f83bb14b938ce83c9039072e08a4654859f026a227c00c840b08220fec16882d707aa427c33090a90cc211b46e8847b0cfe01d47199066a15311b46e8906b20ea1724851877b12662c2c3e38b070e8d427e33c90790452227c00c909f004211f4039867b03ed429e55c90a18ade2b2283cc229113e0064849809505b60b5c85081db003a40e409f806f20f142960db8074a0db41ac65690a30ef641b449950a3957615bc56550a1812a008400e847d00e204fc81c509f85b6427613d81daa13710442098018a0ef2c0c5779077212d41d682d9074a13328f45fe8a98a12f29345fe8aa8a12b34843aa8a92a1270b7c16b86aca0eb41d458150878f621cba83cc67f03ed41ae83c8b00990b232c4688b8f122a1dec3a38b00850f06540c685a2845311b4114906b210e12a414384d70d56405c2cf4287812e0264211841f003a0f543308cf3027e056c0378159050e09446428cad212a17848495095995a007430790939b26419483c909104220dc468880f1067d42460038a93146e2a2c83d8a8e990b19f4642508f950a15ac544415b82b604fa846cb0d156e2b1c2b48ae0a0e7419458090731605421e04b82290042007423e8071027e33ca835c2290132025c00e85eb1652167c67984c90a46145c09f806f02b6056484384ad0c1e1e1c143867f0f5a07dc8358418a1173504466885d1c162a2c844c30117d1421e010847ca10b18843264fb79f6e2902839c79f15c941b646788d90c7610ea705ccad055110ee5748ac115ce2ac42418c4a855318ec6988a6103d2291a114c3d508da19848368e0b0a4217847778d9320ca08a433f867b161a41e2114ccf31c161484777866120da17846c9907520ca146c29485c9026a0e6c04c801d07aa0aa41fc8cab08761dec49987c70452077483990839ade1d1a114c55503b608a433c8ca12103045c4d3507f95f22bac6978afea0eb1d243a88afa887710fc21d872e85530264010906100e611f425685550551419683a906515fd41d63c9879915c541ce57c8aeb15fe2b1c570875113ae2f745e64e0b99e60e5c8368135073600841ea846d0cc2167c26484d70a46145c23e84ad0cf219fc839860d0f221ec470581dd20cf32b483e90791ae2419c5768afb20ea2bd2833ccad16f2243c48688cd171e18ec8389066a0fb2c045268afd16062bbc533907b8d6e3152839c07506fe0f542368d930aaa0aa41fc82f9052e1cbc15a879103ba41cc83c42a98132025c21087b3037e1cbc154906b83b60ce48354dd1a06a374283ccaf915d62bcc57f8ecb17ba34c283bcb5b1a6541d631d8bdd1d9541ce6568d6f0e8e243c48688cd171e18ec8388b6c9bfb37f457c507195d21b44573506d99e604d404b80210bd62c9c264851708fa12b4836906f8f561832836c01d081e03d41ff81bf0aaa41ae08989a6a0d32b242b58ae2a0cf416c81a8778a0cb1e54570506395f234c4575506185fa1ecc397429795da27345068af51496) (q (ReplayFast.packedGroup 6 0x41346eb82731d1a42da5f6c06f02d6075c7df81c097cf22d445d88b10756212c4814b2b99623d7a42dc6791dca274c6914387831e030a1acce1302b611b433090cf0b9242442dc8359095219e433f838710b62cac5758af914922bfc53d8af317da34c2595c85b16561e446e886170372450a595d14510b732b48558aef152a2c045658b031a6634dc57b8a4d14fe0c1c465820106ae38ac2b2c8d5165a15943274387995a16e42e490ab08da2cac5f387911ba2185c0dc9143130a27245048a9115d62be45248aff15e62b1c83186b70da2232c42d8b8f11aa2d9424284870efe31b434c8e03070e1ee42a38e2aa2871e4c89fcac9226715cc5174be788da16e459585c9215644cc5758af915fe2bcc69886d117cd44ce2dc85e50bc22cac2e490ab08f644cc3d88d49036e01d418c86cf1e6e1ddc49987c70e8e0d141a08f51207144ce23690bca26306e46a450bd9ae23e568558c850e8e44cc89b890f121a23345c78d31217a1dda595ccad16022b2c83e87911ba2185c583c1b91d390d6670990cf212217942dc85c92156056c236866108fa01c427a9143229219ec65690dd06b21e446e882fb0e5e1b3c583879320c62adc5798ac71656232a583cab915ea2b2489f850718ba1dfa1acd1311a5e0d14585834d06b2452c7ca8b06a29728842b78a1ea29317842f285c90cc21a0486e91451ba2451c00c90b2a28f1bb41799086a28b45145eeca9115d62be457f8a7b0d6e34a45ee8d2aa28b35bc697cc850e8e44fc48788cd1a5d450e2f08ca90bca450c34085a51ea23f1c89551438b4a3d4489582210685077e00b81df13460d0a848ce13211a19e433f9090a28341cc4c18a91150615d4544513f95260fa453e4d2fa2720fa469750cf9c26433c27d86790cfe42443d885b9227542466569090a27b158c44b50919b2641cc848513b8952183288ecabb223a2c02697cd2f151544e689c8a749a5f34bc547513994f235646955091933e260c8488a90a19f433c2dc859f0b4213ec65484ef0a2e19fc04b809917fe183c0ac83cd00ea04fc00e81f30512205289bca8b07b62a7a867c4fb0cf232b433f8e131ba211b43308d93219e41aa27dc9d308fa13ec2cf513595260f6c553506b9ba22a4455283db20d544ce54783db154544c65488a7b07d241aa840c1e914c9384e89484a9224a384c33f84ad02b642043d68ebb225a1bc4897c2f30e5d44b62f585ed181144ae00b813ea24b178c3d585b90c19420675d85ed0a9e40e4061904906f24202707ca9315fe292c53e8aa706ae0f5c7074e1382b63aec2f685eb1c260aec3788f37216f3d341a14b19963232ba709c15b1d76178c6c7815b1d7617ac2f185ed1812056c8928661225219fc2368ebb0bc6153c81c847b0de21e247098091018a04cc1a1807505aa42da709d1111c260d144cf90571c1644ac4698a8f148e2e5c4bf512b9c161adc4688915124e1d1c78b8a90a253274c23e84fb0b3e449e2f1908ca24b19e4374878922471eac8464cc3a2061da46518cc2a2430b5c16882b4a23f29d41a68a5ca23b15d4572511b84f21ac25f6cbed192544667938040a22f19fc23e489f832a227a88ac6b10d5a135c3678b6d203144468888ae315fe1e9455351139592299453e8d13145d056e2a7815aa223443c55287a315c1443e3cf87a1153944361cd85a6a217246c5424e2f8e9e44147178694a2132a4434a8a62a20f0d5c5984229803e136411450f58b7a01d221fc09721e910f621e843f0c293e263d78f889c5f38bc1c5510587620eac52943679ae20d9c5524e0f952629f457a8aff1c1e292a881ca8b0f8a2a7a880d0930845406e16f901aa1f743ec571879d154d43ee3cb8795153943de2dc908ca1eb02642114c09995e2fa600d8b19803243da44fc097031a32a42d342298b4e057c0c6813e82b72c6444f815b181243d48768be904520f5433090fb095a11dc04980230be2232647f89070e92010c04985c9106242cc3bd89330f8e2de42b983451192046444481b906be3cc287dc9d30b4a0e6c3584b19913e056c60490f521da2fa411487850bc62c644d58902a1f32b2c74ec5731461302644f815b17d208a44f58b550c8e16842cf8091012609e41cb89d30cfe20c460481f3102930265ff90f8930f0d4c3a3441f9a3a005a0add0f504522fa444f90fb04a2107c0ad8d45002d107e211841f0b3e135c5e28fa7002e3d3479f901910620cfc3c983711d3a001a0add0f504522fa444f90fb083e43fc25684a908ee024c0218987201e056c41885731812232287fc9d30b4a04fc0378fa8a1f743d41148be9113e2ca400d8017106243ec87ec5e3135543ee7aa85a113a604fc25481590c1e26aa87cc01b21ef005c4d550f5a1262fa2876c0170a422292854d0ed004508be5aa90a90b3d073e0e7822ea1e72c048658746a1e32bec53e8af51926292a877c301205d42ce83985e12032006c00b90b31e7d43b62b788f69d3b10fc74e50eb863201d25a1ca6f168628f286fcd710e8d43665488a6306020e3286bcc5d1895431e2b98a1aa18b0c041d4838c866b044c19a811aa0db2a8c7658aa0a0ab026420c4be984520f54330889f17d240e409e90a90b3e41541fd83ff20ea172423690c50bc2406400d90d8a0ab2fa41149039027a42a42cf8397026a0e6c44f83d508da198482a90c70842) (ReplayFast.packedGroup 6 0xf4c17d88fd231e41d4846919f8f62421c3678c59068a113c0dc8dc0a31f2bbc57e9191160541f61b380f322c637242d28135125a08bc0ad86610d0241f41ce8275233d41f6656907d20ea172423683a72366463c8da8af923222bfa8d9cdc90b4a04d41e4919f88f601d28b1c92d06ce03cc1178cad02b611b433084fb0b3e46ac33f84b904ea0e7415783c920ea41f48d990df236a458c0fc919ea36b437c48788cd195a463c15490810c7546ce5318af915fe2a945758af30da22da28b1ccad20fa243c48a88cd11b643f4620864f0ab62b1287ecaf51c162b9a1b3c22f01e6056c8b1813b236643f41b385eb0f2232d400c51b38cfe274c59380190de209ec10782f105c10d9e079822f125a056c3308681095a12a487e912522c604d409d837f08da44b4378827b073a0e9c8d781bf07a60bb417081f90436412414b91930aaa044c8c88aeb06ce297453a8ac1144e420c06f890d23632cb478451af8de21eb489750fd82b63e5247ecaf915fe4644575422f925a03cc0ad8661045e17246e488a50712240c4778091118e23f46a790fd11fe1b443a890b318b143f6079822f1b92229487e51ad8ade2ad28d5c59f0b4213bc09a8074a35329e41ef8aa2a34f35c462c50fda1fa240a6a7c043008a0d141a68341121124b64968d4ea34b04ec1d2492d8cf219ec49650c38e9242761b18c589a9f03cc33c84fb13a60e24330867b114a056c6a790c308fa01cc0fb909d23471784846519395f22ba45308a4714f207a40194bc1958e298c5248ab715d628b417f81e90692012c06f8bc0a18711b448188ef012222ec47e88b50c3607a41b1863b11a2245485987469a9f19e44e988a523262c9c37490c31a9e44b28d0c5250a52197a84ed09d043a00628cfc27503b5090612082e0a1034204525519d8f6218328cdcaa107be29da8ccc8e70d31465e14083a4a32b2a7c35b8aa2a327178c75d51919a622c6c61b518795fe292c57a8aa70da2461a8c7caeb14862a7c8389186a31b006410d909ca3172be45518bfd148d41de6e890771601427684e8018a3132acc2b78ac2a30f0da462c506f8bc641ba8c2c6e32099442e88580f09a4f0264693518384420cea8c0c387207232a404b80c2a2ff2b9c5228aa1129e297a8becd210ed2441454a8a511d0e2a0265ec201197932fe3b491051512294465f8a80a2af44148ab8a50a2f703b47a6517981be36628a5c5c90c21041e19d8107068537068a58e091b8145de54183db152d45d60a88438a153005c8545173951a3c5c52f5171818a010a6f1cde31529442e0c9910aa2df4164580510b8316168a5f6cbed18522a4c8858a88a2db17942d08a0b03061c2c38686129d7b135c75e516b85d60ad28b4cfe103b5459e533835f155140ae1b88017042a393c17780eb2055459626b85e10b3d458e2d085a50bd632a28b0c1790251457e029837b04a945761c8838d058609aa7d4c74f1f51456e00b813322b3424403a515787762a028aac6e30f191f9e0ae87e682230de40885153950a29bc54c83d7168545463cf8f3ea29f1ab48a78075212244aa8a7c06f02660244141514d8366044a0f6d01303d945261838a7aa2873cb46a7cd4f12dd2d665ac87468183030402151298d560b643584a19869a0d9450c50ff9516123453a50cf83e20952860ca7514ba0d3418e50ab83e2076a852c113022e0ddc0df50918df6418e13986ac827304e404741df83be40de10a833b06860dd48604f958f1e216c2cf48c99f2a41aa42dc52319510d6654083df14d103ce2a7885b01e60d64236866111920e2426889d3222e19e47af9031836235227afcfbf1a652326079835902b619847af86e70e163f543728f37206e006480c8f3f1f4e240c1a1804121fe1e4c484867f13060fa480788c922753d7e42d80f306b211b433086ab09a2274c88b84a90cf234cc7af8fbfa0e6260a699ca91151628dc7ac8a9314a22a3454a83631a653ea61d883909ebf1ec46a4831921493a367f086ac90b7153c42d4d3396b62de2624c2770d61216e1ac885b222e19fc038807309de13ec2d28d35003a3ea242dc0f306b2056c330892d095219e442d85551a461b3c3858c490b9217946994c499ba2198489d8c489a470e242688095141616840c985e5018e348c8304a0b825e04e4691807490b7374442d86cf0dce3f543728f37206e406400c8da71e663cc445d8343141639c242dcdd10d561ab426b84d11fc2155474683cd1c26383c42d8091059a09cc39780750f6604cc2d0860702d5384e1a1833b2062010a699cdd113062a445498a951ae2348462c4c4993062a445428a9315122a546b88d210b9e31625f6caa915322a7484a8c4896b72d6c6fa4be790b63cfa1c3c59f070e1692496c9d3125a1a02079c54f01e5216e00b8da71f4e20c444488bb220a212a079c3590dc6056c7538bed02b60d6442d91290952449433f84ad0dc611b433091111c1e1aac75d85ed0b3a15541e683791a6630740b580f3209a031c6eb88ef17ce242a699c379032e070408b80d91a662a445248a7b154a298c1eb834f12be41fc43a4d33965635bc841890f121a23344228b2d1a662a2c51b8f591bea2a32699c9c3065a0f5c54f8a3912fe294a691cdd7011d2fb60ad835910b644a425491250cfe2ca437182bb1d761e242f68d230d5a16742aa83cd17da))))) (q (q (q (ReplayFast.packedGroup 6 0x20c46d388891e7e3cc41ab82ff1661470e2f58b5ca3832ae42418ac8a37f1bbc3974b318f422cc28dec40d081600628ddc3a505c204ec00c51b9a12606548da51b78b5212e42cf48c9827a23245aa40119cba0042859c82d1c850046008839ea13b172400c8f3f002e22248598749213a22d28dac017106142a600c801b215143d62dd90f4a367424c8d1c6e71e95467e26b86e50d553a861fd8ea0a31f2acc2ba8adca2d71f9441a82e889a7134c049514789a6006a836cd7121be24343e38b8f20d945163de882ea28306e47ee51398d7e2ce2836d06d0ef23e6489c8ecb140227044be829915e944e650289c513020a6457d512f99da2f0288ec2af07a5414629b8318921323bc48488c7120622d41ab9050a22f2bcc6258af8a1f7006c09d85a698cf2bcc5248aeb18ce298a869c6f10f1942f655283bb14c52f065e082249a7334e46f141119942044285dcafd14c23a1c55150b985560b82079c54f01e542b630c8506a0ef2ad42ba8adea0d71adc54f4fd39fb609e466f81f31ebf0be47ed82b49a9f3f6c1d04bc185aa2f02697cc7114c12f7672d8924925b1664464ce5d1f8109d613a83a48edb17842f2801a89eb13d46958a6089eb34ac6e58a4688f3260c549415ba1f62c0c57287a3155103ce079846702b6167a232c37d0679056e232847901e6119c00f815b0b4a0e2469a876d1fa60564839892d1ba1119623285e3217203ca232c15b01e611e423384fb0b4a007c69a815907121db42e4846d0cc213d423286790cfe2f7485e906a88cb11b40ad80f308f2119c1c484fb0b4a007c3b68d3502b213d403784650cc2232433d90771a5e1ecc8698d4e9a5f17242f0801b0dda38548a248c98b9211b4330868117ba41ac464834516120cf419d824b21592f7654a8b03231e0eac55444f58b92198449684f50cf219fc7af44f589ea19ec8a0492d8f62178422682f3003513d6330868105f6113422387b1068a0dc488e8d2f17b911e607984670b4a04d41c4802102b624b43c88fd320e6374485982f308f2451c27a86051fb611325adcfdb073911e60108fd321663744179879102b611dc23c868100ea3f6c5ad824f08913f4e2f585e30036444485d91ae96b737448598fdb16b524b6079892d0bc642e2642c0df1e112f0616782b496b709c48b5492d81e6119c27d83890b4a056c4968b5b1fa6119c2d2867b0cf21c8c3858135178201cc1e987b121192f0623385a507320e9c65083890b9211b43308fdb0f661784303801b05c207e41108379190a155408d8bc09fa72d6c33c870b026a1194010815b073a3f4c039828505aa197a885ca7b07be2a92874ca9f17e229d27e9c07504e2468c00d4b5b826a3f4c1cc866108da0e9c391870b02b62d6c23c8fda96b7463c47e90750b921ecc8da8b5b0bc2006c861c21505c141f6558856f15813f4e391870b02b641f433f91a300363f4c1388241056941f623b8680990b41dc6428b1196220d4c1ab8a38990b41d46428747121e24345d28b8f201241f45538bf114f941f63a3890f119a44e41ef856f1531353e00d82fd1c6524b66a7867b0cf203cc23385a5071204d40ad892d2346006c376907d00e613d489783d2a0fb353c0798467071219842d281350cf219ec0ad892d2346006c3768399194201d47ed82ab05c207e4110904906f2155408b8dc117832f0453d492d804207cc4968fd388f201d2496cfd305da24b415a4fd39fa6006a6a7c0f308ee353a7e9ce3305420e726a7cd4f211938ce28d85290e5d353e0798467071217242f0801b08ee03cc23384fb20ea169409a8021003e056c23686610d020bc4496839d074e3eec47e918f1a9e2d6c8cf84f51fb5353e1788661042a0b84367870d18b20d141a082552216042430b4b5ba31e23f483a8b090e8e321462c890d23361b445c789f395462fc453c492d84e20b64719807489f70e2475e9129003508be177916281e713ec11780f302b624b44f9864707920d9c6e849f382b603cc11784fb125a41f42778fdb1ba2178c888492d99be24b45aa8903120e1e4c1b388fe925b337c86188a50712240c48380910f3e42cc2f1890489f703cc11789f309f6445c277907c89f727cc0ad80f3045e2d6c691892d0cc21a0425484fa9a473bbc2ce919689f711b483e84ef1a461b8c6a886ad09f609e41e580749a4741f42ce83a504f209fc35480750796059c27d8d2321d927ce5ad85c9045e03cc0ad866119be3f4c88b807100e613bc4528389120623bc04889070126353c3a3890d171e461482690190d9e27ca7e9cb5b045e03cc0ad86611fa61b8c86186aaa1ab06dc6a44fd38b923f4c861c59d073d3f4e45283890d563f4c48188ef11fe241c36790c2a0fb16941cc86b09aa317b409e8b4d21d92d6e2cf84ef222e08bc079864704f2168409d859f09ae24b40ad846d0cc20e745aa83c9055e13ec4c78d51003113ee48188ef1176231c45a90df03d22d6a1b3c6e30f1d08be07984fb1b92169409a838920fa1e444968367045e056c236866120e637442f0801904f60bcc1ce83c900ea13d439786cf236619fc87490d4a36711ec34044fba0fa1e441b384fb227641ca8b1c20f05c141f607991631b920e24117815b20fa19fc8d9839d04f6468c00c51b3a0fa445c27a80730cfe0d9c07991631b92169409a85c9125a056c2368661074e) (q (ReplayFast.packedGroup 6 0x420462a8df5244a13a41828fcd0d8e0e9c02e82e51db624bc067452f908a2e9446692051b9e1eec29783bf14b61da40f4876d82aa0c8a38cc6830e6e1d244c48a0d14962a9c5329081244904162d48fc10ed209e41d3839c815703cc34086610a7e16e40dd91650aae179405586cf0dce1db484e40ab81563a3435584b109b21674028810522310c363408b5f0e1e17240dd830d20b91c3e36484d10a7611ec2df8500861b1a045af85c90376198418686b50d961c5438c89671f8247140ac864702ba1c3c46889150e8e0d1422890de8e1f19845ba89831eb10c363408b5f0b9206ec186874920bd0c363408b5f0b9206ec18691fa88bf243c48a890d174a481446d8b8f077a3c04908430d8d022d7c2e481bb0cc20c3449987c707e71d1c1b1899e861b1a045af85c9037619841868bfd0e8e0d141b192131f063f6c8f986cf0e161c3c3bc83d508910c3630c868116be17240dd849b0cc215fc4878915121a23345d288db170a480c9068bed084a488c6df877518da192c630905f1b9e481418689f90b9e27c2186c50f0302021c3f4886d11160fcc22f921d0fda177c1868e669b7f186448a88db2406243c4668b850f922e943bc898308f248045288a891b9e341c2e98dbea45f15e450d52239fb647cc367922b0ef147ce7ed85c923e6191c17c82791bae42d28f9cfdb24452fb6330891511b6483430c9203121e23345c28ba50d022d7c2e481bb17da2a9c54e89e91b9e48142e885d3163e1eec6838a5297db1a045af85c9037619848f9922f0eea2fb2917c3690c32245446d9203121e23345c289190f961f1c916898308f20a64528522d813e028421b51f3922a1f24330920123e548ae1ea8fcca3e70da4330891511b6483430c9203121e23345c28ba50f8e1a045af85c90376126c914877520be373c90291f3242237d40f48a5aa4532d7c2e487790d9e48a44f58b550c8e375c4778299120d48a660f8fc0a4473f0413c92230d5d06ee2dc8b9917fe3f748b289eb0e2a1c2c3d88159030603cc08681bb1d1a155c0688046a44f005c6d352258c3231541b48bfd121e2334422831b12ee37d41dc84e91b79488e2cd83a2a443260c544521f8e92243c48688cd174a48145c78dcf1bda2f8c6c5877aa43b37b46c5521b92ce43aa90cc6e705e60fec7bf844ca42f37645b682bd058e08da0bbc1770c25485636480f324110ef636183bd19e9484e54e85cf153148463a485d10ba62c7c3dd920f8b660efc3b4520d83fe1b7477b520b89d618da904c6c909a216ec280520792321f2c4878ba5077e283c3b45205974a23343608fc309ce327a901c03f007a193a900c9dd06c638a28ffd0f50c8d47f6268850098c719842368c6301e514be3dd852f0b66067c2ff4d9f8a163a8a284c7510eee24c44738ba51266233c63889d71a6230dc5b584e70536055c2848d9f1d4547ee51e85cf148147e64878915121a23345d288db171e275c6988ca3186e312c7808ecb0536139c0ab8e4488bf143c2b0845f091147c60dc8b9ea1db060c0ac81baa0a70b043504b5f8cc241d45af842520a627345068af515da2bec52590bf14ca0d8c3a38c591716245448681ff0402236c5c791f11895414e5af842520ea32b4340849b0cc2414c5028ae915e229845238c5503d20d8c35a86c116f203cc4878915119a21143e488db055225fc0128a8f158a47cc36790ed0ad62b7a876c7b10a7e16e48188d49210e2ffc2ab81b703720bcc87680d6a3ef1ec48fac5b917fd47ce5bc890d171e245446d8c590c962db472184551102013283dc7e10fba20f43e982e9047a15e40135053995a41ec829832520ea32b424d857f0da247cc35b91f511ae24c462587770ab628f462a8a56a3eb23345d288e70552275c5c28ca3186e2dac273829b02ae379443f8885079e018c03d8ea292b71adc4668ba518220aa44eb8ca3186e139c0ab831312b635328f9c6d113fa26f45218a5d06c62de462c8915121a236c5c78c4b208247c6765850f030201544354dbf8db636fa83dca4514be41ec5734c7f91ae243c4988c410e8e3b2c0fc834518fd461e29f9044a1770fe41ce5053a0ea420c48788cd20a6291452f8ae720db07a44eb5053a106245446d890f1ade32b43688c590b9246dc5218c6114e92d7e83a8cad0cc215fc83690df121e245446688e711b6414c5068af515da2bec89a8aa71496461c85f8a651882312c840837f07c2304462a850f1c8618ec35c882d1122115416084c516bd414e33090df121e21145d288cd1ae232b48298ae91546298452390bb05520eec0f485a908da47be7898322a0a7198483a90df122a236c4878ba50d0247b43688c4b234e11fc2e4810d20a646de4738ba5194646dc5b5410d973214fc2dc8bff1fba1c540c1815901e606ec258810d0aad47b652f8aa115ce47ae1dd8c34a3d317942d051e791d624d28f2c7b5112d478e0758042a3c327c44d885dea3bf29541a68a6ca3bb16e48a051db87620c041c551d9950615bc5424e6b8c4a39aa8ebc57b145147561b1836d142d474e2bd8a16901f07fc40751d1947615bc51e51cf91ae31ac56351cd9fb6407a8e5cfdb0b4a1a9c1d151c987920a9c1ce510ba2162c028e3c613211947167e085a0964f104c2078411002e2c9a598c13507a52c9e1ea841107fe104c59844d389a62c9a598ce711e66) (ReplayFast.packedGroup 6 0x177c8ce8aa29a4f243c6938c05974a23342e486b7236e351c36886d7140227046028ab29a4f0a2c4868b8f122a236c4878ba5140a27144c08af1156a29849028f011b7e222e69385d10ba6222a6dfca611302271450282f700de0a2c2e4857f0bea16e42ef8b5515460f243d8824f01ae155a693cadd15be25d44fc91f89a47024c26e4037806e259c36587170e2a1724055867f1f8247140ac91c6806f00dc07985c91f8247142cf84d11e6a155a633ce490fb124168cf890500313176010901098af242c79889058dce3a32463c4d908d6315c4bd40378b9200dc20f88ab815621be33f908c8fa72a2434a8a5a883f01bc03985b9173227ac8b6813f1faa418c20f447983e209dc15a424f86ee06e422841bb89b2251201bc5c9006e1b2c18640378b9202ac33f80371562434418680730bf216e48b68b5522ca06ec45d4037815619fc01b918f0b920c3413c8073049e07c46eb90ab1ebe11e2127c5c9061a0bdc13c80730bf2093c09e88c913b6169c1e482af09ae1ecc2a0872f20363f543e9840d01a208ac8af424f920a15d447b40378b9217e433f86610afe17d42dc8b9922ca2d54323813b051606ec463803710de23bc47b88ab120e0434485835f1906177a086c5b922ca06ec04888ef05ee09e4079810d0cc21ec41e48f5f049e114422481b907aa0fe450c8747121a2e3c88a45df8e9218645b0835f18fa1b043a38d4d122a481c46d877503020f8432585070a1e177a5f6c3d507491f4e4648f87002d17e626c919f236643ea23cc6cf03f208445848b8a837746cc00c410d8a7a4822055c4790e2a02ac57586810cc215fc57f810d16be17248fa916e821b02ac0868a9115fe11e435a86810d96259c0dd898315223d9c55290f521a90fce53183b1014d06ee54885c903763efa086c0ab15fe292457586810cc20fcc08684250fa50fce0558aff08f21ad45248aeb15e61b2c4b386c91f82298c1f98b250bf22a925d1c1730bfd11e60558a4915d61a04330857f15fe11e45af85c9021a10943e98a9123ee3efa3e9c57f16be17245798af90da218641bf91b711ae324c3e9410d8afe19845af85c915f22bcc36891b711ae445c82c847f02192d7e5798af90da21d2450489850a121ddc62e91168fa72be45798a091392235c498911720823b2c2878eac8bf32c6c5b0447981562bfc3a480f314922bac3408a6303d22d7c2fc847915223efc1d883010b721f4c2ab89330192211c19044798bf21a040558a4915d6298c5af870f15fe1d2457986191412261424d866117da3f6c5708479126624c44678ba518ce373c683894700c6221402684590fe20bfc7e683f914f517e634080ab14922bac53181e916be2bfc55290bd1c462e8c2fc8a9117da34cc6938dbf0be206540c98d231d6536fe3d984d70dca14d471986af05424182699cd33119236dc37286e7236a04ec0084db7931e40944814d33881a102c8da84d70dca44343574bed8b7206ec8b285e5236646d25afc5c9037645ba3e9c77b0fa6015454847d38a7e48547ed922b0ef517e65528a091392261453d910b18d2211c14c44878db6121c325452f87f60ff48da41619dde04f448141059b9e2c6c1de40ab8d0219845af870f020a290c05586b50d96259c5768fc10e9229741b18747121e2e945918f17153e0fcc54540ab820a290c57389bd13fa2d7c34186810cc22bb4055874915b629744c1836315161d1c487890d12322e944228b8f0f96341c0b08c5908f22f8c3bd86dd153e0f8c58f8b2307763a1c3fa88a70b621b140f282e512ee0c8c4978f2082c319840828a4314ba0d8c3a3890d171e2d7c055898315162bb4340870f0b9205848f986cf16da0f547e9830d9f82191a0b0c661020a290c52e83630e8e24643e5890d171e243c5d287c716be02ac4c18a8b15b62bb43a489bd13fa25e454f922916463a1c1f085f90b623bec90841058d022d7c3878661061a041435a86cb0e2a1c5c4b38fc102c2260c2978a4515ea297c54683631dc60fcc550452f8d02260c7e086b50cc2186438c83f30a5d1c665288c55146d0fce09a91ca82c31ad430b81b702b205840b185a50aae1a9c2368f9f21be34cc48788cd108a3f0c8bf4105861a1a045af866101e602ac1f98a4515ea1d244c18a5f151a07a41b18747121e24345d28845171e1dec23c83d5154204141dd91ee87e72d7c055830d0d021c3c33086190a5e10941f987370eaa1d244c48a0d14962994840836318aa1d1c48788cd108a37d47e5831f063613a40a9886487e719843408b5f0e1e0c34055852f07e6260c51b8fdb08f224cc3e3908307f23f3223cc77b07aa36da1f9c6610d022d7c18680ab07e6260c387852f084a126c48a890d0f922e3c900877b07aa2fb46db8f5914a211e41b1891511b6483430c9203121e23345c287c9174a48146e787191a0e03dc3f087d30fb936de387889897db2a2444ccfdb1f991c6690f922e8a5f1c642978955133227645258a411472437c6b891a71466243c3e386db0dba0a645d2920507c60ef4445cd07167114be38c86190936260c86f8d71234e243c48a890d122e246436d86dd119a2e943e488db171e23143e58b852402480c2978a9d14a62a9c0f48d07128e392483d47d3907a1f4c0138db68a5f1dec1ea8845119a186434183e3163e1f943fa88a7113214bc5718a9314ca))) (q (ReplayFast.packedGroup 6 0x151c18287ea84fb2adc2f285e1236a43846d085b905e634ca053c5e50bc246d41d3874915e619fc29f8a4904fa2be435b83f3152216e46a481b9145a029c531452f86021fb21f9c6d105e6186433083c91fb614bc87a8a63164a232c46a8b6518821a5c34c81f909720984170870301e6140213ec53f0bca17848da827d0dce368490d85bd1a910d566708aff0e92008c8398aeb15e61e4433091f511be008c6e890731a4e05860118dd120e63384575879102c217842f291b505e60d543408ab7049e43821aac5e50bc246d456385b915fe2bcc33f853f1492185c0dc8a2d1b422be435b835507e62a421aacaf30da22bfc35b8a2d14921d2430c866106aa298c59288cb073a2d947bd4da185e61b9c7bf4161804641cc6708aff0e9237445758af30f2219848fa868102c2237e57c86b70da2107e55b85b915d62bcc30c859f09722b1c34b904318d5058617d85b904fa05842d088df036e259c20f807491bf0bec228844d0c260dc40c6871722010d561ea83f914f60d54649820101be237c42a83309acf09c41ce41619ace27ac32386cb02c1359e2de90f512ce17e40b04ce180461e4c3c890731ba233848534d3386ee185c22787172125349e13e8b991fb605741e88967083d33862dc853f0c2e2b240dc913296bf06e47f148c780363682455c9670dce359a34acfdb07f61132347c75119c114261d4835f086502ae542830114ad00de544830114b5008e330857f006e008c0558aeb16be2bfa055c023006e02ac33f86610afe41d4853850920e21a3c21d4509a31241d434a856f0a1120c60a88f0c8a132b144b689f10a111a564b489ed156a142636887770a12435a011c0ab0cfe008c846410d931e36dc48186cb12ce13647e08e6280471984055867f00462adc01b8aff0e922bcc5758619158e04345488695126624c446788d9174a217461f85070d9e2a442fa8a09130a15fc53183b1060244247248f171a9a1ad40a586ad04c20e4234ac7770ef611d469486cf07aa2a946938a7a821b02ac33f8023156e2bcc56385b922ca09f4330803715d618646df810d1266236428388ab0d9e38242ab8a2d01a203544cb808f012220c2086c5b91a662bfa011c0ab0cfe41f4055867f0d2a043446389331262233c5d2856f211a16e48c48dc115922a1430c8c6314ae222c2ab8f170bca0e1c06886b5120a136401148c7815619fc846810d212a00dc34a88c7015539e6528847514a5231e3bd83d50eee1b3c33f856f150a11d46948a991a4e2c2a455c4d9118e04d42e085a4821b22ac34a8037015619fc33085b904fa36fc73c893311b21f1c3a3856f231242846e0855714ae186406880d506be259c03a88c7153245b40864e79a14219fc2dc8dbf04fa34ca6dfc0f313a6398c4b34695806e02ac33f8ab91b7e423433f8a5515061d24559861913da25a4330857f0bea16e48b28e79126624c446788d90f8e2e949028c630e8e3c5c34a83b311160d9435a8d4d0bca155c50f81432152241406888c7012139e633f8a830eee1dec69486cf07aa45dc6938a6c9b7f02ac33f8037211a19fc55986190cc209f473c8747121e24344668b8f18c636fa73cca5506be477c54b83f9113136fe2dc8ab91a671d243bb877b0d9e0f542ab8fcd12d63f6c7a44d2786e20bec33f827d0f62113c22481b7036206e403a921b00a60abc29b8255042a268a63fc1e322b9177e0438151205109f629e9214806f02ac33f8661006e2bac13e85df15f130166088b1b1c91177e57986d115fe2adc60291ce84fb00dc57f874915d62bcc30c85c90156298c2ef8a91060231fc7e091c513d6167c08e84d109ae01d40978133236a240c37382f104fa458c48283d50d6a40ba63fc5c90d96107c8b745df94c62bfc3a48a09139226142e48661061a1b2c17b8d330bf2058453d83c905fe2a948858b13053241fc3f884fd8ac62b1a24ec5b10d82327a22fcef7058e1de20b0c27913b611e448140d782c2169a01bc0ab0cfe41f4055867f214e00dc83a85c9015619fc330845f0e8e12747e080d7111603cc27e86cc81af3f042e4866123562d548e2859f0aae04d42ef80d71e6a3014846918909da411463f8b08893b32b42e480ab0cfe12740798c6313a61ad44688927193e16a42cf449d8cc21d1c2e4867f093a43dc445c557211a16847ee8e11035e030a24ec28b0b9219fc330837f0bbe301446b89311116328c4928927119e23ac698849d1566297c2ba857b06be2b7451491dd1541127635b86d11882312c7658f010d32127416089ed2165222e2bf85f72312312c7658f010a1e156c0c091e08bbf2ad453090770af60d7c2dc8a2b22822a8a22fd075195a243c4668c63174a19fc330857f1a4e117c35b9173121e233435b8d47174a30dc4868b8f11ce1b448fc8ecb0d320e044f2445f921e2e9433f8661140a27144c08af1156a2a3c53083b311160bec551845f0bbd0ece36183b319e9222e4868b8f122a236c4878ba50cc228144e2898115e22ad45478a61240a3c04445890f174a1a542d48301076248144c089c5140a217442286610bea36fc2ef8d4d0e422a8c706814b068a0d941c68a2b07aa39e2693c90d171e245446d890f174a17242bf8c05140a27144c08af1156a48147808d271f8247142cf813500ea13b45308e49111636fe4c089c5140a243c5d285c90bea) (q (ReplayFast.packedGroup 6 0x17b45f4802313171eb43788ea891bf256c8db4541804609c43d68541158a237c2f191f52359237e2a08992916b0d8c4bf470d8032006c45d4635881e3aea138c0230e1a178c01182710e1a18d465a912c8e1b1984386867f004618d42a088df0dde2c9c75d470d804609c431a837f0a8232b4330908d0bc616e42cf84b913161c3445a8aed154e29941af8eb08e1b178c3308747161241bc386900093172ba45788a6115462ad4562835f0e8e245446d895b215922d648a88db121e2e9401182710c6a1504656866123da22d45588ac10a0e256e3678786916b24643e5890f174a23340118661194634c48db8b8509ce1b3c45a900116111c2e35d89228d0b1d2c6518d31186e1adc4eb802d09ce0e9c0ab829b073a1f6413083cf0d323a9434f427180461c2c3c1871501e61c843d586350a8232b4330857f183e243c48a890d119a2e9446d8b2d211a126c33f8d71132609c44c58cad132635c43428ba5119a32b48f6874b13ae2e144cf895b03d22762138d05720d217b42f58c3713ae328c1d381dd0b520e7c728859d026a140403a912f04e242da4c9cadf0ad62b1245acba5194616a461b88cd0cc2275c14d8157074e1adc3a588e706fe46dc2cf84b90d3e09840e382c504d20e7441983d50fc248b44f4470b916a19fc01186350e16150433088dfa0023db486f890d165a245446d890f1ae20dfc65688df13172b9c5218aed1582297453a874b05fe262a46fccad1326437c4868b2d122a236c4878d710d0a16a42cf84b921be243c4738ba5119a32b415491ed0e9630dc35b89d7236e3ad401684e702ae1a7c14d86d513ba237a4c9d0df121a2cb448a88db121e2e946b88c4f174a328c342caf514ca2b2453e8a4b05fe318462a868513253db657d8a611ebf2a8c1dd91928653193c19487ec9d631d1c758890f11ce2e9446690a71d6b30448f6874b1a6230dc35b8b6b13ae2e1427383c307761a7c36a81e313d23db2758c90f174a328c8534c4f95da2a7c7588a5c91ef1b3c3788f330032005c00d900f11ee42b445d490ba256006c6274635804618d42f1890b0b7247d42cf89d31115369e20a87888c6b18d48344c578de2105c79f4635983e15042bf890f174a18d2485c0230f56307c4878ba5121641a260fc661211a19fc86f490b804615043d5857f0c6b42bc6568661211a126c33f90df1ae2243c82b8845119a0aa44858909220a1adc31a8ca714c1242e46682a9005a29444f2895b151d1c661ea8eba8a83008c37185410e2a1c5c4b387191216178c2de8be7836e184a485c02312161e1c2f58be9080e1e24011494986ee113a3e9c01913551c662a086cb00461c643e985e323fd1f4e2a089670e3204d401186e30d961ad433085c1061a2ca42d285ed1aa213643e98f311e7e222400c908d06be22ec33f8ee31b4d1f4e208898f01211c663e9854100461b8c38a86b50cc22ca43c385ed0bc6423433f90df121e2e9438c89091c1e3d1479f471995162a3430c87189213441475a47d38a82191e2e089668a83191c7af80230dc6191c3d6890b120a3dec3e984fb16521e1c2f185410cfe23bc4588f3e91df1eb475448b1802e3e9c4448da711760ec4425454180461eb437186810a820bec39747d380461eb47bd86e3121624142dc85c12436150433f853512e6242c606878d07aa101c11489088c8f008c37187d31162191c33f91270f0d22c601187d31162252427d85ed120a178c2f580f3211a19fc5f3890503e613ec0488c1f11de461260fc3cd0dc644843c449498dc625ca458c0230fa63da2120c09112921c8c458827304811f4e3e988b5a246008a3e9c023116a0f3407986e30cfe1f4c2f585ed120a07cc4b984fb17ce2d0e38780911162252603a88ef81a6155a458c27310291f4e38788b500461b8c3e989eb165216845058905229d1f4e0118ebb1f82008c45a83cd0cfe1b8c6eb81f3102a09cc2d4866121be2434596890f174a35c43d583d5045222c48cf8017082e383c3e9856b168522d601187ab10de191e011866121be35c460f890f1f82191c4228d5109f62ca42f68c57120a23bc45d88b5120e0eec4a445419ed217ac2a04f7b80e201cc8c24f698dc61e1a27dc4d909f53d7e7858022929300544a44c1f80461b8c60f4909802e2422458c8b1120d242e20485ed0f1922c645887c512153d263d587869e4305c40d24c4d989a3b2a759ca5106ca286a16ac2d503b208aa6cac7551b2a36063aa8d809d5b23646204e63855e0aac12a4e4f95420d7c52f4e09928a0c326e9cadd0ad62b0a6dfc34d1865318e14081da960f0d7c50b43f3816a033a011c02307e619fc86e43f38046364c1f980230d022c0456585b9160e35221f9c023149a2c0c5778af70c322c045548dd107e6425c1b48925121e23344228c6314ce0eec0f4831b06461cdc0648db79d5e309a699cb011a4f15ec55d4ce183f22e2a46fc1c71ed90fce6e88023160219843e391670e8d0d56166872e84fb06546e941619f3e04d4053c2d7073d008e6708aeb15e6186401187910cc241cc6e88aff0e9205841aa85c90bc2179456391b5056e0bcc0538681156e120c13e8af91ed2445c35b86d108de235c46d88cd11ce24d44eb86990efe077414781c707aa0fcc54883e914f60dc481582151c9e113c12a810919dd0fce4e4898506fe09a45318833001e) (ReplayFast.packedGroup 6 0x43864bc89bd13fa2ce286ec2f121af085412e40a7814e0e8a86ac6b714c13d762d38f5d0b4143461a3834f146530ce1a38c32a16f102c20689a3067d42ce15983d2a15b122c3b450a589ae169284ecde50c7939c618587bc8d0b134c00c909b0d0923fe45288fe994b268c7a68ca51ce1425e72e828480db0bfc1a3806d1f054256209878aa113104c342c13b232e02542f6868509b243ea842caf1210a3cca739c2ff1ce5421620886fb1e9541fe423905ea0f71dec3bb83d50d9e263a7c1c74905fe0f7c1a38f82a0ef2fd461b506f837e058c0b0486f8e9e1d5458142418f5a09048e18caf192a21ba120c7ad04821e2a036c06d1d1133063988cc10e55418649884749e83101c7a0505f868e31a418e81e30f7d417647587ea9a2b14fc68a4f698f563da21ecc3d9218939063d18e408fb71b643ed5059809e42926a0c35b1a8102263a98088a0ab1e4c9024ff78bea3fda152c19505490ef63cb83bca09f19948564f65865a038c070904e9e1f1d4c7b24ee38f3a4842720c35d1e1d36763ab8d9c8fb71e543ed406d807a01b26a0c66f1dc517ee3cf85fa99ab02847204cc39a8e335247bc8f716192d7e6a08cc280ab1dbc02a46058c0a2d7a81bc0a122d504163cb81049eff025481b42a5812a0a925a2c6a71689181e3038f7e9ecf1e5c7b34f018cc63c026d0c6071b4130163a58c04a087199c90650418aa2460281ec6212081279e3a589e697431d4c5d05021a042045278dc3011e3522ae03788aa96a317a45a84fa986023ea2817c74f211140b61b8903c9a730dfc69c47198f5a1c626cfc4e11b3d3e7604c8f9c9d47138475148ad8ede4252233c4671159019615980649e770ddc79d502b813e028421c502987c21b743be50258daa081c84250118b9e1a3a7f1c4171f4d3f76058915c9fab39cc65f4fd38f1e0cf437886ef22f53e7e28f84b49f270c74297884298bf317c6cc4c3d8a8e30f27c3c4b5096e39842938c4f0f1d30e61838351187132f63788fa698af0c1c7328cbc89e3005c00d8f5518ae01c4278813f0b413e0e3f882988c5718ac14c4f7b8cce275a7bcc01f18ae169a6f7c3d51a25141e6f785069edb0b6c1154ebba1fe2bba386c0170e193ad64928cf49d631e5c7bc4ea99f32299a752d07115dd1e963d28aa09cb72b243cf8abe9ca329f43cf8a729c5f2a4c3cf8a889c132b743cf8af49aa30d245314d0f8b3e343c2d34d3190be0e3264ac407081246d2646c3070e9e0eac4f783d7205931765308b371545315e29184dc989f025c82a4c1f89ce482a5c2ca5d0c32297a5a8c7af1d7d2d360da860e9687031464685a709e21682593ce8d22b602424ddcc570f15264e0c381910231256e2688b5092070bd422348f79f2626ea464c0c30aad20563a790ee8e471c8c57947198de2101c3c64685882623240474635889e112c17c83d08bf3060c0ac912a84e313c42d342298e9e476a06bc2710046035c65785f90f5a32d411445f984e2008c11480d7195e134c2f18aa515fe2bac57c86b70e9619845318b23124a396c38c44d3a366259c09a8b4c821b32bc3788411021a24b46a840d78452008c06b83ff1d75035e01180d71d7513264668ba511ce1a1206bc271004608a42088413236a035c8e1441f89ae382206bc02304e208a431a8a7b15fe2bac5798ac701ae0e5e17f8a6281af104420991b50e2a035c57c86b70a060f5431a841f16aa16842cf84d3026a0e5c1cd84c900ea20540f88a63217a2924589891c883f1adc3a586190b52328c7ad89251256151442388510f962a9453d8a09130a298c85e8b13192a332421a831d015e05c45a040d789ae17e406b422984e2008c11487ad083e3aec657886f8de21e2220fc02304521eb413882418812101c12040a9860e0ec40544229804608a43d585e304e22a4457f874f15d619848fa8f6915f21adc4ad841e8e4732f453d4241a38646d2114c22904e22bfc5758a91154a0eac61b8925108e21bc47b422984e22a440118af90dc608a47b482410f111c861d5874f174a21744f7838b0d6a381a120c271004632bc5528af3082a29ec120884f197a1c664378a48848309c401185eb15fe2e944f786b5237108a6011827115f21b8c5798aeb0e2a1c6446b82290bda1e0c657890504821a0438a85ed120a03cc37183cd03e625cc27d8b4284832b1c39187150cc219fc55b848317aa07e417082731f8231741204229804609c457c836704e22bfc5528af90e2a008c575871911ae213c07987210dc62a445798903045229248cf8cbd14f6105c20a91b484532b1c30c86610cfe2adc24190ad17aa0b24114490389f647f459485a11416424c8da42299522298c18083d515f21d3c4e489850b523f0411491091c5e0a2c6eb8903124a073405687f104d615148a247198e2a1b8c5488aff154a0eac3a78ba5108a21743e285a909f61c642f68783195e241412088f794921d664a78a6284831c8438a80f323fa0f3412047198b42047438c90d88a5f1d642974541860e225a138c02304e21eb42a08ac120ae178c8fa88df8ade2ac2445c3d50f1915062a0802304e21eb433088df0bc616e45cc91f50b3e274c44583ff02761e3437886ef11ee3cfc46b91b70d9e1e3246fc86f004609c433088df121e1eb48418c0d0576470c2f686f117d1237e834802304e21eb42a088df0bd6)))) (q (q (ReplayFast.packedGroup 6 0x1bc423685ed01e641048e58d35183201bc0ac821d044e086c0fb81db04c209ec5248aeb15fe42f4579866711f909ee7e890df121e233442e90fd04f6382c52e8fa9151509ee576908112e508766558161822a044c027837881e73da437885ed0bd6104484d813504f642cc1e98e6f166203cc176821b041e1cb41bc84ab183901162f685eb008a32bc24587d2808b1bc44778f69008a165c9028cad01ae17042d485ed02c242bc10e898513922be45318a9115d62bfc56391b9154a2bcc65183011faa15142a38ed5124a2924428839914f6089c4d34399860230e4646421da40a16a4154821d044e33bc7e3421d843a269a154cfd121be427c487422786ea013c86e421d9cde32ac2a981dfa0b20de408a4161a376011637888ef1ed2077c06b8161008a08745318a9115fe46e45898f131e3501161e686f11ed210543c4804519de3f1c23240458aae0e1c06a810723f2086c0228215095e07cc266871b178201d210ec0d71ed2269c2ab80c9070e47e4259804f23ce3f4448790de83bf3c0c33c821d0dfd05862ab81611c22323c0534161882203540b08e5f014d058606a80c9082217b42f58f690afe167490280d703be05840488d3d213612cc1d3911d009e46347e890df122a1f244878845195a2c248c990c11c52132484091da82c3104406481df0b3a0084229816108d5077e57c8a6315d62bfc8dc90bd15e61d2c61b8925119e2c945248f7f14f62c4c17f894c82c311fc65684110bda17ac2bf816103be041c7e88d7103f242120b0c47f195a167406a80c90bda41bc20886f10bd63da424d857f161248247e890df044e0de4842890f183a3edc42284a721820aa40b08075073242e2154cb091fa2437c48a87c91c52243c65684df0a021ad41548fdea183453c86042a9974a233465682a91a8e18e47af804d0b66220c9054e2993ba38a44ec520b89921f7453081e5148d48265848cad01ae035406484110bda17ac7b4857f05e2013c503853b02c20e9c88e825903f2421490490570cc62bc435b8af4a413374c6628ae915da29748a7874b129942163a3890f122a236c3278a01210948168e38f03043a0242861c2f1218543468688aa4a387013c50349c39656243c4868845165a0cbc4e18a7ca28703cc07c86ac92e72bb46fa8a4a92df17b42f580190df625ca251c5ed0bd61bcc8a191c312de128c60c508995da2f5c57a441f883e422400b4c85959228bc5328a7d06ca32121bdc37b04ad48065898b0914c53f1e20a8fc69f2328647c88a16a3ff147c2348f5c99d70ddc67551fd8b3604ec87d87d2a3b729940198a7c8d3b476c546469b8d361a72842cae7210a132457a51fb8ad629028fcc4691a7947de57d861b15d9471e248846a9acf2e948e3416182c2359a893c0d10aad3de64a78a489ed3449c7bc8f6921190c368a0830c941727ac2cf85a109a204bc4b38a0aa2c345841c851258d5e0a84396500ba0162a82869c79121ee44427bccf79224e42342dc8b990f56449429b87870de217e43084f79a24e3de48464b4187ba2d027bccb99027616e42cf87ab224a14f429b84dd228e104486946d58cca275c82781e30daa1b4c5904ca5881e32924edc13d04e23de42d385170e5a0a8415589daa3e7014c12c4ca5864a400472e86f10dde04ec65251ef8f5a1e2a8f3c845174a2cac707909f238e1d8c8f351ed8cc619a455851e79612430418e90d4a2a332bc463d151118d477617b825f05621cb284dc01904f6426c1ce51db94be0ec457a4fdf95da299462a8a4a8d371cd434d4447812e3f7a11fc2f5088e08fc15a51cf8f5a467284fc845174a2d7c84f8aeca39703cc81c8e69027d471e4848a81151628dc6a08a50a38717ac2f68f2c9ebf3d7c6518a60a37710444964f5f99463d7a8d5cab715f22bac57f8a492372186c6518671235624928dccaf915d61adc57f50c195da419c86051b78cda19bc51d51ad87762d62868caf914f62bfc531874b21a242f44a651ab919e1f1c31c908303d2298a4e1c9c314d13d4668784dd1eba01c47a851a9842e196a7efc78f031a3d742d384690cad00be17f83bb005d348e20a8fde85130a2485a4b679eaa451c5b38d22a34f10543c7448b8bd617b400d402f891600ba20fc5eb0df2107a83fc01700360102646c34707561d3c78b894d191a24940a3907ea34b0f5c5de519f93a61aca5dec32d177a408a8bfd17f151946762038fde9dcf1bdc773518f9e7a334a8c0c6f70d651bfe37f80910922195a7b1c4111ec545ce4288c328d43479c350516d812a0b4a60dcc1b003131d63a48c750eed425e55383df14f90b4e84b83a4859f0b4c1678658a2d729745608a751a26289a8afc13b1eb9450613c86cb0d5909c609e827116a9347e0388d1e96cf148c28f8c5284e309c45b34b63a2822f145b18658a2b71d4434b91e71911453e52e82ff14e9451632c821d03b246947e251418cba3cdc32b512f8a46147c32b512d82760644008512b9fb6112a891c51f095d2cc68dd839d074a0aac5985121a1660e7288cc6210d3135ee17f8d7aa22f14dc2f0873105f2110487a8612a22b1d243bd8bf519e941ae6ac91a907be41aa77ec7491df9443617e82a105560e72882c2b103e9359e6b38074a2030a9c85983a2992f1e5c64b42eb85d61a5287fc175086943de1ff878aa1df26044e28a051671) (q (ReplayFast.packedGroup 6 0x2c9c3c3878f00de04cc0ac871b05b602447c3916903ee093447b40eb812a02645b1903280d700bc2f585ed00d603ac604410985f21caa075c7ad1e8101ae017806b01d63f042cb88aa80d73da403584770bda17ac58c40eb821a0f347b4806b08da035c017870f0dc603ac7a28b2b0212269c06a878907aa0b5c84982511ee61acc35a8b130b3a05ac0cb81c115222bfc552872110e6408a0e0d0571ba63f0c33188bc8213259c03a82ed0e5503ae08683cd1ed201ac23b85ed0bd600bc38786e30aaa09c407581c104ea05ac048859d1fc21aca075c02f1ed21c3c138806b0aaa04341e684770bda17ac06b86e30212298c5488aeb15fe2a9418081df120a2c9c048816b1e4e065c06c80eb1626469453d41df8d6a1c6c4f78925108e253c5248ee7238504260178f690e1e09c403786e303be01ac08684770bda17ac06b8109120a1cb459386ad228602440fa84ab1e4e271c06c80eb04b22c247e89083121a270c5968fb70ad6454a084c02f1ed21c3c138806f0dc6077c03585550f0604341e680d70d6a07cc00e813304ea031c0fa85a501b2042408580eb0d4e097c58482e103f2270c3a390570cde08ba0f9cf6908ee17b42f586e3094602447f0916304363f4470781f3210509c64b3915883bf1c7416686ac821b3da403584770bd600bc08684d30d0a107c4d5406b8bda17ac7b480d7005e1b8c0ef82710b823f044b7859712ce06ec45586af195e268c79f907f00d60a8412c88b084e317b42f58c09005e09c44d34275826635ca138c55701aa259c848918483bf17ac017810d09a61a1420f848b135503ce2f685eb22a1030e7158565119500be079802f0f22444406185bf0b82434c38c81df0dde1062120cadb0f3e2bb20efc02f1cfa4442061c02f22221e4406180f30e3209d43c340f3805e44442f585ed048203cc37888c681e717b42f591110f2209043c48407118d030e01790d3005e44443c885eb0bda090465a88c6808b3f443a3402f808a3da406b802f08f6030c079854f0b3d03ce3d6885b195214d4607872905f21b32061cf69005e0114061904101e61ba442d86f10dde167c2d38d0f0bf216a413d89a7027f013c08940f3934e00bc07985c10b52030c8208f6908f611dc02280d70f1e227c0df813f082a0cd448584a50956013c295827b0b361bf45b383391e4d04fe6278f5103bd03ce4d38f69008a00bc2cf8ca90a6a026404b85a1023a147c061846d01ae12d40278c071f2a03cc7e883d504a235c483487472116243a061c02f008a030c42d86f10dde167c2d3827102760e1a061cf69005e11ec02280d72002030c2e08fc10aa20ad41549001209203d488089da81870114800837f1ed200bc23680d70b3e1684654851f225e04ec09a85352092269c0ef84b50192013c14b80c314c646e453d82ff21a1030e5848fd10e8e243c46688451c164302017c045027e00bc06187ad1cfa1bbc13a85c10b7e106675f890a84eb1bbc2d091ef031a13c2061c0c3134d087610c86fc81873da406185bf0b8216a4017813f008a035c10e82751216105c3c7878b0dd21c448e1827a84eb14d425b84af009e124c13d421d9ed2030c2df85c10b5200bc09f804501ae087437486ef04f6242c64e804f096e1c443c58f4f030e154c089421d9ed2030c2d4802f027e011406b821d088e09ec64e8275031a0e668ff85a684eb01143c7421d88321e3a061c02f008a3da406b859f0b42155c10e80c3031a1e2c3c787110dd23d4a017c045005e1eb487b402f934e01147b480d704ea00bc09d8413056a169c3c591ff0e2212ba13ac271027a08742d3402f808a3da406b813f04ea3f0465285c10b520e1c29a84b7095e03d44cf9057009e124c0ef8b13019200bc8348fd10e8e2e9c7af4387803646d48fe8f5c856b104c3c742758b3e16845aa813b228e087400c84dd008e41fc29d8cc6843b14d4891413f808a3da404c80950de21c6410e85c104ea469c09f801f16863d7406182a9934e077e0df81de827f3da406b86f1043a025402282751eaa170409f91ff0cae16a438c827b193a269a13dc2a901e509d602286f108221e3a017ca6315fe46e45528a7b162600ba10ec0450de202542d0878f08222322079d1b904390116022854f01e509be3318dd2845f47ec84c40c5842e02a60278258808b17ac2f68045002e1bc447785eb0bda011400b8f6901e640e409980a9018a37241c386f11cde08bc4d340d78cf2035a117c47b00ea0bb4089811520b212b425284ab068a0de470a872d195a1ad410e8fd11fbe07cc3a3421d94c62a445758aa515e63b5452441f39ace243a079c5eb0bda011400b86f111de269c02280f30b32154c06380d9003a17ac2f68017003e46ec1e68fc105da16a47b480eb043a3c0c33c80f91dd207e40f9909f133e415c15a884f121e2c4c8c586b51e12186c53d8c551469087606b8d3d0966013c84f82a9109e2a445528723149103ce0229127134d02a600f8f69027a2294208839f09ba14ec27991af1a3d01162f685eb18123da402284770de2024407985a90b823f042cc855105da09bc10d8275215e08748e787ad080e08bc06b8cad0e561ad413d8a6315222bac57f8a7b149202a4579427b9fa2420c58e8fde843b39bc10e89a684eb104413a421b882a086c17040f38de223bc4d38045207204747b484770122) (ReplayFast.packedGroup 6 0x2e9482a88db171e1d9c3b48f010d863f925f4c28107452f9e3d88be6971b188c6d84a0b8812101c00a488983e222248554949892211dc25747279b82438a38fc1850c1d1c763798be91d25125e2798fa1092d1c6e37a86f7002918261fe801489df35b43bb44cd8cf62e3224bc6a30cad06ae0d58d9285071b84364872d09da1aaa0d5c67b0dc21c7c24b81ab0d9214f439641ab96021c7c24b867b1dd213bc3658fb30cf6386c24b8ee909de1b2c4b3871b0dc2195c0d58c07214506ae65581ab012e084c35982830c1e064c565856f0ae62aec2668a3102ce04fa097c12f0b4913be370872d0c12180c29b80151416252224bc7270e3a0bc417b86e119ae01d424b8d0b0029125e370867b0cb2025c17b86e119ae01d433d82450d5613bc2678657096e125a66bc2f70cf61b840388cd70d5632ac64d4cd785e2005468b80710cf6252238fc67b0dc22c0466b82f705e232e403a871f002a14dc565857319c606d45184cb98d9214f4394471f99ae0bdc33d8b010dc21c7c65c87288e3f259c38f81ab19c73ecc30b4cd78cf61b845808731197314fc8514caf9fb60ff42264cab9ede3e82652c2190cf6386a376c6ed0dd60052647ca4f146635bc1008cc4991b1bac3d68c991e1614848d08ff116dd11865408a8b17fa28da0e8c74d10be22bc492838d071616343b581d108c213941498d8698ef2bfc63a8b0086f702a41bd4c1d950a0c1c5374687921a2e3c487887d0d0d158e5c78b2d1a52158c6cc4c09809e153a5a7cc93169e19425fbc1e30012004c18d81531b09087620a8417043a00525f4c1d70d652f0643d891e975f00ec01e8f0913410b2e3bb82cb0ef52eae1bb8baa8a0f150c2834ba99e822e9e00a85e71e852d9e53f895314dd2d0e3c48b009683105c00a4093989e1e24294878a8123150c2c7408f812602440478014966319bc8364b298d7e0f0467a4865863e0c6c0a9829f10c919461ab82011e49143e5f186db0a1e1942407c73b06060c143de8daf0fd21b7432647cf921a2cb41008357122a236c335864d0e760cbc195817d0c46194463687c90ade037c0708e670f6e1f3c40749ab83c6370c44b49078f222eb245dc35f0531222615082588e1b1e7c63b454f8a7e3e5a254c2fb0cfe3362023c301175d01061ef834705fe18aa00cc0d5036a044a00bc539198d00568da8b29166246d400d8019002e008c4d580190036005c0238041002a3b5c8544015802a335c2b9900e802b3ccc2a7846d0036006400b8889215212a433f88bb244e0d8c0f48df511a623445cb89150e1a1e4489d86170be606e400a8f3106360eec4834b31a36a42a48da80190036005c0238041096a14fc4d5470d8e8e198c3864b298032006c00b8047008242a44d5853f0cf212d2313c5450c4e225a47bc8f715c52c9e7d690751f821b848a04b1d8b86338a58cccb915260c1c53e4b0f9d6e35824edc4c10da61a5a4e3cba90e8d23fe27d88fe938727d40178a1093671d3453f802f14e1268e58d8dca92e7396475a45c780de171a4b7c2650715253e10f86589293326c3708fa10d55242e7e48f4c91fb2afc56485ab157923de517856d159123265f88a6e918f29ac77a8a7c86b3378c69c835891632a2c54a8a93151e3e8c61b48a59ab229f244fcd37160520065678ad70d6e2b4a3efca7107be2a6a167c2cf18251f4e72e8f47073d1c8e07c82748e432fc41ef917312651c3e3a8875315a51bfe3db83b90fb11bf66e187e88c570eec31545eb832617ba11fc04f06ee17ac17d8f071e76268c0d686fd05620a8c1578993047d1bf602782fb06ee3c1c79d821303e91bee17d8f38845f0ddc11745f18a7601d22f7c5ef005e17c2342c67f1e7517e60d98d108963123c2584023805e008a2f6c2ef21ad17ae10b82ef04b9178e00f80f48b3b23344eb81e318222e9430d8ca3186e307c18983c3112e165e3ee8dc31a99159628e85290c29140617e82cd05a20e72278c8510531137e5438f1714b1134e5488f1b14c505ce1ea81b9129105c60b98171065913364318f2c899309a434f435186a228b2256c6cb13661caa255c2ad05661132252c53319cd128e094915c89171bec8d3446582de05143ef44478d7a1afc3ee441f881e1e2a20ccbf706550f460d68948870f0bec79d43359cb62b1a186c6f11b4d0b861ff8bac856b11a424b42a984262fea14bc129038e0e4213dc7ad22a909d60ec822284e3080411d422f9e723cec0ea822a843729bc1a68a5683bf1ba473e41c186a62c3a0b0c03b10010436224844f1fb60acc0b183d0821347b455980f38cda2b9a075c3a91095035e2a3873d06a62d047b2406b8cfa46a2017cf69005e178c3d591f4805f00bc371806b0f22035c079878681af00bc03587911e824442035c02f0dc63da406b81c10b823f044b3806b0f5a0422035c1c11f8200bc37185c112ce375c0dd80eb00d63da40ef810d011e1e3c0c384171eae269c0688160821b00bc7b480d701d607043718fc10b82259c086853509ae44920f9c2a10d5d077e371830c838300bc59480eb00d61b8c505810d97d246d2075cf69005e1c3c07585c104e103ae075806b0b42047401789eb0dc6469c38c84d3012a02647b4870f14c62a4457f8aa514f60f5c40a86b5164d03ae7b4806b0b4200bc4f586e3234e035c075871909a6025404c870f04e2))) (q (ReplayFast.packedGroup 6 0x121c4868b8f19963dbe48a88db121e2334335822d14a227944d28a8b1eb218648218b250c761f9427488b3121e21145d2896113ca269454983bb1d0e32ac19181550b69177e5488a81061a2a547d18f5f14a225844f289a5152621bc54583bb0c32198c4e38747121e24544868919174a236c5c787cb1c923c042438ccb0bbe2ce234ec1510d393da636e8f5c9ebf0d7c5284b39a0aa3c0459c4ccb87c6332a7aec3e10ef10c367ab8a69061a24443c58787082e1bbc7d34f57a11e2a427aac02f15293d4e488878a9bd32084105441b9bd218e431b81e3083525be0bd818121b10f9618387bd0f721fa41f2896e8087010c09580c69deb00a477a44f1868e13c206bc54501ad1a1e3a88686977b0bfc5de4e6b8e7639aa47fc02f11fd375e3a88dd68e3b1e848d646f38de61c725a7c66b169d276e31089da964f2c9c4374f51826e45b27a7c6e112f5050637986aa8263064c896408f8262023a095c12b011d04de09b808e81a30344047413d827a023a056c0ad011d007e00f8140803b00740a040f1803a03c207ac01d01e93d3620b8bc48917026404a85ef09153d0e3d78f451ae52c5e0278b169e7f058c0ac8be89e67425c5814eab9d56293a798d09500293cb60969196974f3d1420b8ba69dcf26dc3b24cc99dce3322238d0f508e104ce099808e90df21bc690cd2115253c9e8cb901716e1332600a86f5180d112e27f844b0892059415680748e3b251438e4c738b5631ca287c6670402209442788d7126208dc74290430a1e40da63dc123167120e641c8f0c869f0d3c63d44f189e2332275dc34f05fe3aea77ac58f0b1a051c22b8b329de3157488a4ed78aba1dea042c083010a1b7a75fc33d0232045c4c980d5037d3aee0f48d029bc30bfc0f48de098f70eec17f8c7a97b72f6c18d4d0385320eec6814b63832a2d8a6f3cadd1bce2b9275bc9d31952145c0278f9e9d6b1bb432d4eab94a60f7c5334e7d8a6a12d26a2cd3b1a8a2bea6fcc3e91bf132fe4db8cbe9a8b1d5c56b4c5389823f62049cee50de632640ca85ef012635142928c529cdf0c044084e5f87ae35b272cc1931fe936ee0fe8dba9c532b2c2a18ad89bc732b46f188969c1f025c04a87009c172a6c1ed8a86818f031c0474deb9bd62972077c4090899010e07780429bc73fb4547875b15a5375e1f490cc9b3f27944d280869127142c13488331126021c2ec8d9e9ba72a7c545913722060eac7784db183721ec42284daf861a35ca6bdc2f3080e113a6aecd7b1ab9361652386b714852d5627f806516a935ee51983651ae235bc1a287b1142a06e46bb8d7b1f660be4228844f00ca100c00a85371c6618526bdc1b91aee3f9c00a80ed037235248014d7785e640ea6b9cc0d16a235ca37fc0131db61bfc1914d738bce00526b3ca571aee173c0178a669223179c4884b098a5217ba488c5e9002922b6292885383260052426c70316020dd487c47058a862b2a381c2190cf6463a352c375204d1a7641a8f0c8b171b94373801488e33dbc1c44185830e06141a1443d9c621d9220dc7b908e21eea143c6c90d6a1b3c37386a50dca1b8438187050e121c1c35186e3002a063414388ad08362c240c3845115fe0f545768af514fa29941a2843d14960ddc517911315ea2bb4331884f10a6233446d8fc3211215ec236847f095e2ae221ec2ff164a213459f441b8dc61b8435186e70dca00543648287115a061c0ca818d0e0e1c2438286a50d9e1ad42c5869d12222a5420d83d514ce359c21e90729acf34846b38f1692231b9c35286e10dc61b9400a818d0d921a8c14383a28d3b1144584458b8dc61b844b386a30dce1b9400a86c9050e22b40c686a50d3a2c243a48187032a063438487050d9e0f541fe8451165635cc4888925123e2e3c5c0877f16da2bac30c87f10b4e298c56a858b205d24463a486b5122229741d88f170ed61e542d48edf15b524461a287490e0e1b3c35a891114c60ec478b876b20ca16a45f34d73868a2a2c54889118f26198c4884d6d860e39946b4469d830e06540c686cf07aa2c241fe8d6d0d3924464888b6c8d3b2a343a486b514be1a7478b876b0f2a16a476f8adc9adb247c5c78b6d15e52c261d1841a915b0f5435a86cf0e061c24201840d115a35cc5848af71ada2bba6b9c40d1a42100c36786b507aa2a0454a87970ef229444988ba516c135b620683d50d6a1b3c3818709080622b45848dd116022424331916719052c262068d210e0a100c0c381950e0e1b3c35a83d5161218540ad4b098ef22fd448448ad96062bb457a88ad0c322a9c5818dd115fe1de43318933119e23643e38b750c9a2ff43a381dd03f2292c1a28256850f061c0ca86cf0d6a01941438edf1612100c20683cc9ab3150c5644b099f5a0e9c1ea907316123f6c6b3876716062b5c57f8ae315da2bd453e8a650b9a0d346ac4d67924a247c3e38b8f0ef2359c75d4b09a0e63eb41d383d516121d9c492891f0f8e2e3c3bc8aef1acf2c0457b866321e52c268398fad16062b5c57f8ae315da2bd42e68b091ab3198c62c4d398d5a148c3584d378d5a1acc27984da9a6b35ec5f84d0f8f0e1e2465a8cef832a0052673c37117a5338e2058eaa99af0e8c1ce818d0841104e2098411002931ce3ca85cd18e52d561cf91c902be01d2069c0d3011d27ae4f58b55011d32ae4878915121a) (q (ReplayFast.packedGroup 6 0x11ec063818f0256185430780750f5616a4144889f05c6374a1c2d09f0b52183c0c780c6866742bc7f8806b0cf20f542008385232a455c80187a30666105c44f8bcd130624c45d288b086671bb45e2865a85570aac85b833c855719e462882ab068608847a8801485570ccc2068eb485433fd460d8ff100d63fb46c286790d6a425c854853f23722d8c1b98fe5070a10741a180ad0442195400a87290e5a1eac17182fd113e416c15082ab0d1204dc1d04689a32a1e841dd86890d6e212c5474689a32a0eec57489bd12f227f454591371ba61af414c83011bee211c5e188731c1a189c6164385a37214fc03586790d6a0e142068688870b1bb41c280148d1342bc1ea91950f423f941dd8fed1b0a06bc0ca84170c1e227c2d4917d138e3bf448f866f17022ba4545868904512d8e85491b90a7e306c0358fed1b0a19e435a833d067e100432a8bc51e9a357c3968b63035e103444f905b05c6183c2d48dd322ae19bc4e350a99fe2400c2b591b8a12f3f8c8548ff098373fc433c90970926124460d8fe3215315cc8dc4c1b81da306c8f1509b8ad6400a84bc06b212e03b40288fe31fe219e4600856d2005425e33c86ed0cad01ae7f886b500d646e41ba85731fc5129e2b98ff080d708647e4867919a63fcc0c880150dda0b4486e806b094e1cb2079d1ed01e542563d691bea1231cac68c8700a11f2b9c35b8af09c9b19847268fd0a1172a7c45289fd12f226f483584f0a10b150c560507f8d6a3b0c0d887b120fe1ccc30b908385f23eca83fcff1237214fc8194ec38f621bb47619058a0df15ec7f150058812401282cc6ed002a0bcc39550418dda1cb2801d00315b540ee81d8ae90d8643ba81dc6bf0d6e4382819c56f1fe9409e7fa90178ade3fc2807c2410f3e400e35b8ade940b1adc3618a0516722bc27f8cac50d6e2b027f6cff11b0a3fb47f24ff5956a1adc5584ff1949629947f6c36323711006200840300293f9e2b791b89fcb435452e4fe394561adc5134fe192221e32170c6790a6a1ca20c5c7ad05c1007e00f818b0039007e8b8818b003d03be0d880ee9fb341147ead1af12213f2e17b8f8c9d3f2f8c36d8e9e9f4f3cf419d4f6f8cfa008a7acc1e30c753d5e1a682ff1d0933e617f834d078633e44e34d9f8f5a1b8c3c487870d5614845054d898dc2386c25681d68bbf0f7c45d430d88da3c4c18f42cf95224764167830d0cf22a32186ca51059e0c3433f8a3688c317641f1877a861b2a4c54882cf0cc211841b18747121e23345458619045a3d6459286b50c82008c543890d171e177c1928f57061a2a5471f89150f92236c0128f8713ca26948368a8f150a21f42a189530baa3b0444b86cf060a1aac25c8d748bbf0b3c2308a9106c619843a3890d165a29a45958b3f04023c240be891511b61f244878845119a08b44d28a8b1eb218647e58b8b198a0c6c01282370a22109c81b44618f222a445498e2f0f421e4c54085df15290b3e54882cf0f22118454a8a931c5e1e8454085df96a2177c65ecea719571e1c2f38a0a8bbf1bbc65e4461859e177c54842cf94a22a4c7ab82cf151a2a4429f8a8b0cc61184486874706be2a043d88fd488c30b3c5468a911516198c7c38f570bea118454a8a8512c227944d28b8f11aa3b347808d891502455c1af8ccb138e1d1c6558d9f0f863dbc4878919107a22e45d290550f9616d472488309b133d5c1678a8d15222a2c3318f870bea118429f8a9512c227944d287b11faa1d1c48788cd0b3a362454786cf0b161ddc0d88fa69fab2a441a28eb306c606e45be8a370aa63442230ca8b150a00bc54385431eae3e1c1678a8d152218643318a5108c20c363d5830c88c32a4423082ff1d353f1e2d48d489f2f06e43d88baa9b1314fc3d884a90e52362451b4f558d861f722efc79315251186548834d14a10b3e7ab84610bbe2a145488573143606e43d882cf0a7e35248f88fb3032a0be425587328f171eb48e786e91ff2301a2efca8515222a041928a931f0e29445958a8b22ae1e842ef8c3516462a3c35a8e1b19361b8435586ad03f2075c7cb8073005e3e822efca910f42249448f88470f8e2e3c63489870c5e1fc42a18559150e2fc47aa4461950a29a47ab8fc70bbe29445488a8106be2a4c3c587ab152a11843818375218d3f1e549878b151629447c385f5152225844f289a513f628dc1b1866f0e8e243c2ce8a8f0f620b3c37084ad1f6640c27d3c5c90c290b3e29f87b1059e1bb4603478b95221e443c9878b152927ee10c89fb06e23cf27d1cee5080a024a1eec3dd033210da637cc6f11a53e7e06c85669f2f2a54534896113ca2694540835909e12f765ee8b229f2b06e41b9844e9a4719fc659478b9a4624445e38fe30f153e1e549886f005e26da7bfc21906853d7e28982bf0fc93abe20283710891348613e844d05be00522efcd210bbe2a345348a9115020c3454a8fa31ebe3d5c2308ca51dba1b3c7bf8a951162247c5c7856f12a61ddc5418a870b9247d2230ca5115162a0451b8f5908c2243c7578f7fa2ae2a4a757c845174a233433783231caa032431d846d15263abc7434d21861a34822efca9115020c3454a8fa31ebe3d5c2fa896113ca29442ef822d0cd6437c48788cd108a2a2c7ac8619164a18ec2748f7f0e6e1d243a88fcb06360ee46de4f7f922a236c3358a8b0c32) (ReplayFast.packedGroup 6 0x24345c78f69122a236c48788e700d632b45fc83330d3a198c57489fd20e21afc765868f18520f8c2cb87d920763914415850b20a6194a2cbc3851fea03cc8ca833317f2147434e866315d21afc4de89fd0f421d24095890d171e3da44878ba50d1e3b8c801853f0b920efc3b485a90b5e183c4008b990b2e43b234ec22d1fca04ac4868b8f01e646543d0891511b61d240358cad0a3a3a7c9018f6912321f2c4878ba50f8e2fe419983bb18fa40ac45d83e320761f9402e869c914b3fb4022468981e61a248ca4701a3c6045a095c9210a3a198c82b87450a3a198c0358fd10cc204ac2cbc3851fea14fc2fa8ae901e646543d0804f096e11dc23d90670b2e0dd438080d501a201d410882f71e71165e07990671fca2ba435f806b20e227f44de91950f4214746568bf906662294835908b1f063bf40b882050b2d1c061c28ff51a2a013c29f876f01e6465428e806b1a22065c0da8c4d00ea41ac8ee82270a4e1c02490c0f3232a2de4344c35f1fc90b2632782c90c9510661f190fe854324843b440f381e646e20bbc0d1022d03ce45886b502ee341429f8fd50d6a01ac3d88d050a7e393415088791fda1d1c4868b8f01e601440bb85c9113e416c3bb86cf210e0c641798fb30c2e40c40db801500ea1494663417781e63f8c3448419005e35143d882a100d61ad429f8e4d10f23fb43a3890f174a05dc17c8c1a82ef1c643d883dd002a06c40bb80ee90f31ec417d8c5088331ec415084250a3a01ac65686b5113e416c20c8d851fda3f443a3890f122a24345d288db171e480c74f88791fea14fc6e982f906321ccc367802318b21de43268c611002357c0ff8a0500ae16bc6ee886a9ba721e47fa87b11835357e35a81810bb21de440086cf00461ca2502c06b195a14749018bf9066640ec502903d15d1341643c8ff498a314fc7c6487981e641ba20cc0f31fc621e420c47858b5e341228ec06b211d106617d80f31fc61ec435a87330cfe1a22079c7b1054201ac0dc841923e230b43f790451fea0be42d485b90a6e03cc6a2878518a22eac1278401074e229428e89c698a301ac7fa80f305421ad47f68681138e1cac84883a705be11323c2c7b108321fbc2dc8d4523e201ac7fa80f3208a14dc2d48c2d05f206e41508719002a10240778bab074e3fb44e3441983721ec403586b508322444179840717562d7a20cc6b500d61ec40dc84190b920a8444f905b0f0a3fb462c86cf18a2185c687c3191f6531463d8853d0a7e14dc3408ca10e560be41798075002a064c00c4785a0b6227c35a806b0f6206e420c85c905420bec5d58e3307aa10043bd88a512661f1c5bc851d869a3f9220cc6611fa239345d58ef30a3a0b7c3c2870085431e448dc8793201e227c20c82f905e624441508fe3185b3ecc3f742a1985a0a847fa4c2da3721e4c44f900f08320bcc48882f90f22306e29f8fb30c1910668dc806b08321e4c44f900f0f221ad41ee8b5f122200540d886152372306c8074b5fa35e1bc429f86810e5510668dc8793113e403c35a8419183646ba20cc6b52372403c3c9889f05f60f743c8801508120f447f1841910f314fc344c57b1fe9106617d91b9201e1ad43c9889f07ba00540d887911222185220bc01507bb14dc84a42ed8abe193a06fc66705fe07a418d88491086236c596807f98c21dc459f406ba37201ac4528417232a1e8c801807f113e1ba440d868907ae105c8ca87a3200601fc44f86e910361a2403588a5060e1e841a980df10ea21443e389870cc2106206fc6b5232a400c3d5802f1a8a2004176881b0d121e841a98bf9066648b44f187bb101a0f743308747121e24345d28b2d16be1d8c62384351e42037c7f8481b8f56140665a84a792221e1a1eec7ab0d6a1cac39482e30a6e3584687868885db1e841a99207077e16bc4c387690cc224ac39587cb1f1d01fe3d19003082e46543d0806b114a0d4c35a874920d601fc9038987202e19847fa853f1fe205c4367872d05c63a5c43a887110a22e3c5f8855d18663f920b8c3bf0f422db477e893902a221e203fc41700d641ac03f89390f96405c7fa8171094e020c3d18bf9082e46543d0806b114a0d4c916833313c61eec4068c2c82e331440b686ed17f2105c8ca87a100d641ac452835300fe24e43e5922d0666278c3dd880d0fb2206c49987c7130e198442887a32006190435a853f0e5a0b8c1ee84371ac210cc79081710d120e9c501830903f2082c7e4822d002a0bb42804c5197f2105c8ca87a100d641ac452835300fe24e43e5922d0666278c3dd880d0f463fc42b98c2d834a408c7f2407f882e01ac8358749232a1e841998bb900fe01dc03c903a80ff105c035906b232a1d243d08bb9066601fc81d8ccb1fe101fe20b806b20d62db48ca88a517f201fc16484f11fc9105e20b88b0983714fc8134417882e41fa389c1b10f621c4c29e8cae96c717a480248b1a0061e8e2b58ff0882f105c7f84689951e1adc54544178cf240ca035c06b070b3f9c7f843338d821af457442ab8cf6086432d42a18af646e2035cff500d61bac797406b9fea01ac7f891b90ad6400c33c853f129101ae7fa82a100d6425a144c40d1ea104ae2538fe280d7306c155867918a23fc40358fed1b0a1ad4199833d06860dcc1109195079a46e400a87a1213614fc0d784af096a043c1c2890f0706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225a5afc26707620c0413d8b5f13010f5e3d1885d14f60f5c62f4b5f8f561b8c3a7885d0d5a09841c583d50f11260657c87a1154509ee133802f027221744228ba50e9e0ec4180837f04f62be41998ad3138a26045748c7b116a1dac5bd8a470b5a16bc0f587dd1356378c33d8b631d8509ee13387ab0dc632ac6638fe104f646bc179853f16be0ddc393427b8dc61eac13d8fe11b4235ea63dc7ab15f231ec1b281b9145531ee57c8363069a0d946ae8a79145610145d5474387aa3a9a133c74304ce2b6a608c985139204e442e8229205e09940908c7a8e872e941d8874f005e304469685ab0ed61e7c4c289c922221e4409c885d06021d0c57c86bd1c0e140c70483d5045240bc1328121024644e2704c6ef1d4d381e64a8bad1aff2bcc7f28ac68e872e941d8874f005e304469685ab0ed61ad43c887429a5b2b543cf8acc9823099c0178ba50e9e0ec44e58768977f21746d9868d1fcd26ae2c38dc3038e3ea2133c02f027221744228ba50e9e0ec4180826715aa25c456688b50f3e341c78b87691c9230dc27587bb0fc21f7441b88330fee26ac3d68d7f06be2cdc18e8633140a1d1c5dd8e40935700bc5d2826715aa2b343cf8f1706661b8c35a885d1c0d099e5d2874f076226ac3c882670b561dac35a83330e8721743718bbe84cf26ac8888791005e21145d288cd0e9e0ec45708ff10ed6099c0f58ca7069a1d0c7288c1116ea10146968ee51c11099e5d283b10e9e3fc43b585ad0b5e25d44dc802f0272239c18087dd1fc634b430d88970b0a370c133869e9fc725d45d283b10e9e3fc43b585ad0b5e04e43ee87f70fc220cc3ec8ae1137226ac888885d108a0c0434186e3057639441a68b7b063a078c5028dc31c423f8a7f8c9ab2222211457088b514820bec4ba89b90f2204e442e874f07620c0435a83330d861b0437182bb1de61cbc728867f0cf635541a68add0d5e2dec5c6826103c63f9e6c38390935700bc09c8845174a1d3c1d8830106fe3c5c3b48e4917120ccc2758d650b5e26e44ba86e3116a1f7452089ab153a1eb47f349ab908a1d3c1d8830106be26ac59b4fe792ea26e435a884505763bcc5398661069a00cc4d5cd0d13553f962a189009fc739ec44b4fdd853a404c0e54bbf977e1e1a703c78907aa317e7038228977f1e241ea8195045217bc13085210d5d2abe5578a250ae22afa5d4c34b18be34a2459cba51d0e21741ed902f02962d8427587970e9e0c0400388970bea161c2da41399412016c02b807900f6016403b90e10142027c4228ba50e9e0ec41808ba91e2e04e44f4835f166e10e43198bbe8273016c02b807900f6016403b90e1174a0c043a78ba91e2e0ec43b480f30d6a211445a89d90272141e49b89f8827316a44c8807b00f201dc02d894b00ae01642fa88790f6227b43368fdd0d9e162c3708db90c32225c28389f50b6a13ec2f288b3173227c409c81c31879141e28389f09fbb01ec03c807700b6015c02c885d1de61ab4790867b04c227d46dc83910c32161c44b4ba980f601e403b805b00ae01643c887930f421e7c50889c313d227e45a890ef0c363f725a8cb5117513f767c788969fab19ec7794fcb8f3e2e227c7c54313e13e364f6856f13e1072e31881ca88b7116422d4f7389d2139c3b54f638b5e271a7a6cc830ec93cc61d589c68d2b1a5400a4b5382762d4a790c67b00453b8e1d7915c9da70fec8948ec989a2226275ac3890bde167a74bc7c10fba20243de84570d1504be0b48167025e13640634e63a30645ec19e4e5f8b7204ec8f445238042148a726c2af02ce01d2099c133238909ce37386ad04e64132300d0430dba0f843004e4581f21ab247fc8ff22363f02708c1b1195d06360c6801c8a471ab4358852309b537761ce840d081600526e9c099012a17ca6c6c099012a17bc7b14d858f123dcc3c3419987c606648114d7f953616ac5534d5f81aa155a682c6e10d592d5e6a9866303562bda053cb57014e16842d2852100292d5e09d8b5699fb0f046bf8e549207100400a8903042a398a663c7af233a3d4a628c4610fca02fc6c64c4d9c221f4a5fcc5731439281606780091fb903e607c8f810e5924864888f30916316bc3ee48a58de2244242dc54301191e8e3c38da712211a760d880148a832ab4536875b0a811a261008e5e8c971e54492893319fe1f6a2cbc5290bd50e164989010866746e4079c06b01e646543d08333114a24643e5890f174a3fb4095889f005e35141c28ff50d6a1e8c801853f0f563f941dd8c7d0b52183430b8911032e1bc428ec43905c61cba199c8b1070a3fd433f812b113e1ad429f87ab19663f2c4888c1a825703cc8ca87a1070a3fd428e806b195a1d24095890f122a24345d288db171e0ccc33080230cfe3a7c4008d8508c23b4c5024333870a3fd419990030a7e04ac48c87cb121a2e3c48a88db121e1d2407991950f4214740358cad0d6a165c6c28fed1fa2192c74f8a0507c605d45b684370d9e3b22325c06b0b2e3f447f683851fea0ccc801853f025624643e5891511b6243c5d2874901e646543d0851d195a1ad41df87690b5216bc0a8880108720b8c39686cf18b2192c2e4847f0b3e216c25745978d12165a199c51d01e646543d08749025624345c78f69121e2e941998f190ca6483c81d465387c633f22cbc51d01e646543d087490256) (q (ReplayFast.packedGroup 6 0x1d3c1d88301071a3ea43b983ed07d6071c37e858e91cb02d414e86b5139200ac09c88e4920327242818097016a00ac09c8ba50e9e0ec478b87690d6a13ac14e83e515aa16bc472cd8b18222be4692858b03d21cbc17d8a488dcb140c05a802b02722e943a783b10f263c5c3b484eb053a0f942c18995144609ec2d78d250fba07a42234583816a2e943c98f17053a1d3c1d8876909d619840158139108a0c041b28cfb16f2353448a858311b60fb402a8d8b07d63f7490189990cf636e21f2c6b50046345c19943218a6e1ec45d2874f07620c843c98f170ed21ad42d487290a521832190ca2d0a6e025c3d880b5027221744228ba50e9e0ec4180832114f633441f4834b023a08a40e3828f12022bac4bf8a4905f6239439987310d6a1b94376876b15f216a42d183e492031ec42928d1b05f6014460087268643077419088ef94921fd60f48aea864314dc3d882fb06e2097c68d82570e62014c10c86e523ea32ac57c40b584ce0c043a783b1108a329c19080c9016a262c5809073206a1e441a2813910ba23341bf87f514f633441a4834b028e02c45248a2d05f606e4227843f11de06447fe48ef945a06e417d844f1b62032400a8bc505be24044778ffc920328b479c8ab715d6032401480cf0fee24043308639187e3d52480c2570e564414032802112ad23be575861915e619ec82c84cd056603d40fa47f586021d3c13383b1108a329c19080c9016a262c5759073206a1e441a28ba5119a1fd45248361145a06e46bb811501da005429b88ef16fa19842d489d70ed62be435a858b1a1d23be133884506020ec405a9073206a1d3c653898b15d61fd45248361145a1e441a2853710ae0be47d98b7c90af06e44808db08feb099c180874f076221146538321016a262c83985f5206a1e440148345027221745d288cd06fe0bec3fa8a2d019a215c4d585371a321cc435a88ef0dca30843b5863d07aa2be444b8f73045240bc1318b638b0e35324d5c2fb0802113c47781b110f2005402990dc90af3c8433d8ad515e618645a188968feb099c05a9035045a0c94180874f07622114653832113161094839885d01ee0a4c1b783d510ae40bc3fa81471705262e83990350f220d141b183650f2635748658a3105f60a4c0dc8db108022404790867b1c522bbc6bc8af6920314dc68c87311a36019476f488b974a3c5c42e874f0602225c02a868d0451188e1b18d5d069a29cc5358f9714310a4e17d81038f623e5205ac84506020ec41908ba50e9e1da40aa8029194e188c05a82930206033a3dfc7c1101216a408e85871a9a04a456a85f502da18962d08cf30bdd0a4e5d2874f07621da478b84eb04ce04e442e83010fe61fe440187c11c920a4c7028aef07220fb42c381288c47211418083b106422e943a7876902aa3c5c2758029194e04e444b862306ca032c4e48aeb1cf6319a311c74f0602225c5d28f1706661a0c42283b106421da40aa84eb0052329c09c885d11162bac4de8d2506c6447c1498d5d194a0e4457380b10c4a188c3df488b974a1d3c1d8876902aa3c5c2758029027221741808e490f821f843fc883314091c662fa8d4c888f2e943a783b10ed216bc78b84eb0272217418089ab088d18a671c8228888f3f7444b427b82722e943a783b11e2e1da42d78629088d099e5d285e91e2e1ad4133888b04f51afe5d2888b1e2d18a6275813910ba1d3c1d883010c5226ac44b43d79af62442133cba50bd23c5c19987190d7e2e942f48f170d6a099c3d586e307ad1c6635f8719174a1d3c1d885e90ed23c5c2758139108a0c041af889716fe383467e8d0d1a4a222e34183328d7f1c645d2874f076217a43b48f1709d61ad413387ab005e04e442e830112ca26a454d8897120218a455186ad04c21afc445838a8d7f0c043a7885d04ce1eac5d285e91e2e1c6448088971222262c3c446298e9e18a435f8bbe93171ad41ea822921261a3455149018dc61ba4551890115411c660178719198e2a6a38cc5e904ce17d40178b5f174a1d3c1d887691e2e13ac09c885d108a0c041af8b3716fe383414e8d4d0fba150c4d889aa8bd300bc2f4871918f6150c62f8d2c8d7b1af44e4471984ce1c644c5891096bf2b545a1c543158d23be224904702191c665d283b10e9e2d7c35a876b0b52099c3d5871916861a7638c86ef0d3a3b7a2f4c74f06022d7c2f488970f420dfc1338ba507621ad43b58b630b521eac6d78de311de1c645a1c78d08122d0a703c619158123be47789109bc72a8430c8a9e9b5f17a43d08267108a36bc4888de304ce1eac5d64de39dd2101c51c88b5153d36be133837f06022d8c7a44b439c2e00522f4c37f0602099c3a78b630f5636bc5a185e90f0d36be5798897178f18645754b4384ce1eac5a185e7178d2d0e00a8ee91492099c3d5876f108a2bac4bf8e23192a2d0a5b1c02f0dc61ba46f14b5f805e0c045af8b630dd232ac5b186ef0de200543748b5f005e0c043d08daf08122a8469689009b5f2d8c13386f10f563d4a6bfc7ab1b5d34b663d8cc78a862a62655cd7f15a92c864e48985164131ee56a87a115351af63d089a887cb239c42e874f1392261456a8a7b15e636cc09181251b0e0f9435e89da98bf1e845634b6396be099c3d5874f060232f40178b630f422a6c54c8543112e186c54f4b63805e2b5456385431c3a) (ReplayFast.packedGroup 6 0x1f45d2874f0762099c00190350ed221147fb8d71000e1b94445408380fa2e943a783b104ce000c81a87691e2e02d442e884506020dfc1168083029638341c68fa906be071c4d48a99064244da041cba504ce000c81a8f170e9e0ec43b484eb016a0a74015813910ba0c043e08fdd1012225c04083ed07b626a42c1800500120a5a040cba50e9e0ec43b480b510ba08a481781c70b0e001203ecba504ce000c81a8f170e9e0ec43b484eb016a0a74015813910ba0c0455283db045240bc0e3814b0fc21f0447888b700fa225c2c38005045a22ca03ec29d0c621a34362400384ce0204001807d0f2241cc04180bd15d5040e2dc87ee817b21740dc8a4917560f54817811d06ee0bec6d880b503ba02f4081812115aa239442b8257178a06545cc40bd90ba0f541148261205e02d40ee82fb0e9e0c0405e8125112e2b5430d8c2111ca2be488b86ad04ae2f141598470820702d442e81b914922eac1ea8229051e071c8178267139204e45d2874f07620c041bf810303de05b40ca824b1cea1daa125c6c1116107be0dc8a4917560b6c1bb82fb178a108c42b833904960462081ca4906ee02d40ee82fb139204e45d288cd0e9e0ec41808f3904ae133455b866111ca2bcc56a87b502460fac61f88b10ed5020e05a80030fe901f600189c9010202d4015813910ba2e943a783b11e2e1da414e84eb00fa020c11481c7020608b40f48d25016a00ac5d28f170e9e0ec43b484eb053a04e4133827b0e323efa081cba51e2e1d3c1d8876909d602d414e802b02721f744e483011fba111c0028896810702d40158ba51e2e1d3c1d8876909d60a7409c8081000601f43e088590ff203dc212884506020fa402a8fdd06de0c741f9889680fb2174422874f07620c041bf81430b66052c7068ae1071a0d143d881b907aa18d2001c081084a02d40ee885d108a2e943a783b106021e4c3b480030b6616bc0a58e0d0dca0e346ae83d505f6188c0818acd1e423cec5864003974a1e4c78b874f07621da427580b5053a00ac09c885d06021f043ee87e11012206441983e5000e08b47ee88970006160c0028009038e0e2c1c883ed0251001605a8ba51e2e0a743a783b10ed213ac09c802b0fc220cc3ee88190f82202442e830103de30dc8ae80bd0252020c0bc862880071d3c1bf800300fa00144dc81ef1f9630dc25143e58f2617d437286be86430a74015885d174a1d3c61b863122ba225c41985470a8a003a040cba507620dfc04090650642001c11683e50dfa2e244dc85828dfb288c2bc8acc87cb2e9404090651e2e0ccc341857f06421d3c1d8876909d602d414e802b0272217442283010dfa286418e8e0d0f821f843fc883307ca281237ecba50102419478b86b50e9e0ec43b485a9066613ec19080071e4215fc17d84eb016a0a7401581dd02720c041b88257042202b41f28995144a289c68381e30c621f743de88970a8a28821f2cba51e2e1d3c1d8876909d602d414e802b02722114180836519f615e46a64321974a02048328f170e9e0ec43b484eb0b5202d414e86b500560774133813910ba0c045168d6515c215fc4728d070fc220cc1908a491fba0bec44b83e514f60dc412b821115d646e40f18c3709f6457405687be87cb02d40158ba51e2e1d3c1d8876909d60a7409c87c1101221741bf8cd1017a04a4700896f17510c861168fbe81031dcc1f28773145a0204190837f149223bc53d834b0df923be3d8837113551bf63b98a2d108a0ec41808e2119f6272404083210bea02d4015813910ba2e943a78a7b19a20fa411481c7051e1bf43b588ef0fba353440c87bd0b0e07bc30e889691df2e941d8874f060204e405a832101021dcc4228a2d19f6388442e8a7b19a20fa411481c7051e1bf43b58a4905f607741bf85ad11de201c417812902da020c4b780dd002a38e442889330efe375c3678af319b2085c8f948ef939200ac40c87bd03de187444b8545158d1bf652482fb13921ec40ee86b51de621e402982591e6e05b437e88b180561f043ee8fdd10121ef444b854902511dce04083210bea21145d2874f07620dfc3c987690dca1dcc445ce0d0d7d1dce3d88345143226ac6ae46bf8e9e0c0409c80b500562e941d887691e2e13ac7ee8897053a1f8441985f510ba35342c18587000a1afc8ae46e5816a2e943c98f17053a1d3c1d8876909d600ac09c885d108a22d402a8363205e38346928b63111502062fa80b5005604e44228ba50e9e0ec418086610dca1e4c78b876909d60a7404088b500aa0d8c7068b791a4a1f1c71a40818f2602044ca8a150b063c845114583816a2e9478b829d0e9e0ec43b484eb005604e422388b0810302d45d287931e2e0a743a783b10ed213ac0158139108a0c041b28cfb0b0635343ee8081088d1b9633080b5005604e442e8ba5119a1d3c1d883011392239456a83e5149219fc33d8aeb156e2bcc0f581e3171a186444b8c3f1b86361c41787dd22ba16bc61d43e58fea02d2190c5f5016a2e943a783b10a060c8437283e50ed61dcc56a88e59e4223ba3b9c9c9016a00ac09c885d0e9e0ec418085af0b5a0fac1c68fa9051e362a1f5c9c9016a1d3c1808587024a1fd4524867b15d62bcc0f591e487cb1ec429b83210bea1b9448089c90a06025c3ae83e515aa0fac09088e50dfb1b0457543eb816a00ac09c887d10ba))) (q (ReplayFast.packedGroup 6 0xa5c1f589f9073628443c8809d13b20c84223c67f0a7e32cc48884a910f20bec3778015036203bc032861287d71e7c506429787d6141c4f48a0d0182111c43a87c7052e1d1a238c7ab103632d43778920888f09c44f080c10142027c21b8d6107aa0f7c4f28a110f5632d47a943f58b9228344fc85ab0bfd0fae04e89d907cb0ce411d439b8f2628321b6c27113c203041b6436f8d9e12a21b6c987177648b219cc3770df50a3e047807484e309c4147832193d21e845064271851e27a44ee80c1064224643e5827114190c8604e89d913e215cc4ea837501821d1c3308297140208648c742978cc627f2149c2191e0d0a3e49b89f9051e02744ec829304750a3e02c805b00ee01e403d805721c2277406083f9080a2794508828f1b72198c14b890f16f22832176c56f13d90a5e0028a0c851f027480e89d884770a5c4ea42358ea21dea060c0c10a0d04e623f854e818303044f4835f13b903064f88345013a27642b9856f13aa27b402781b919b6277408d834d01aa27840768139018244c47d989030a6612c2060c1390182084411a8075163a14e400b84b70cfa34f211ac2f5219d04e623d847700ea0304081c2f50422433a04eca09013a0d8c4ee409d813a0c844ea409d93e208d45048a0d0f2601dc03c805900f6015c02d81391b7219ac5bc890d171e1d2404e877b0b92027c05089190f9610dc4f485d50b9e27d408189f8813b01dc03c805900f6015c02d81391b72028404e8a090cd608d45068b79122a1f2411d82ed0c9208044f081f912321f2c48688a10f260f543ba828f13d227c41b9834101b2159c2b785430ad627b44fa89f90a7e16e43d88b7c85db01dc03c805900f6015c02d81391b7228243358235141a2de448c87cb0f261d2462c85c913e215ac2ea89f913ea0c844ea828f13d2040e3d88102851f09c44ee4235941a0c844ea8a0913ba0d8c14787a113d2284403b807900b201ec02b805b027236e4335899112960ce41b989e104020bfc11a8825104617a446a8b2d1e120cac1fa886913e239ac176433994120a3c3cf89f90f4227a40dc8791142235ec48891f11f190c8650482978ae627c2147ca09142201dc03c805900f6015c02d81391b7219ac1478747068a0d5c1b4836d13c227a44ea87ad126e30344fc8911037235da147c9dd12321f2c48a87c9142201dc03c805900f6015c02d81391b72282433580a1013a0d8c1258235047627944f081f9081e0d0c13889e90f5a396487b4271877640aa11ac07700f2016403d805700b604e46dc80a1013a0d24138413980b201ec02d807900ae01dc09c90ef13ba282450689fd06c607a43378b311792376a0b9c6e9197904e64fe89dd0dc228340b98e1b03f208d409c89e907760a5a09cca0d02e6386c0fc8235104a04e44f287c9122a062c1478a10852f1f2443b80a1013e0d6c81584310f221e5c1ea878914210a3e504828786c61e4c1c1423583d2028404e823506c6282213dc1f91c3505ce50489f10ade19e44f64081960642fc844407d84f602040b9807d152a2c045338005121e0a1c5778b570e8e43cc1a28ebd08023c42143c07d152a299c002890f16020a1c5188365051e1d1a143cacb00fa2a545338005121e09ec040817309f62c04143828f96ae2bba143cb0121e615bc6c991e319b62aea13dca4d010201f454a8b0104f61b843568a671f7e092c3d886611b1109ee580807d152a293457b866b14ce092e002836319b905ce2dc8d92817b31b40fe8bd50a22122205ac1b10c16162c84340818c8e2bbc35a807d152a2c044b38b5714ce0ec40028f171096243c4928a4d0e8e233c0d5836515ee28c47e1846d1abd01f603e827f07f61b9c4b5407d80fa0204364889881030ff480c84d70102251435983950736029e7e080a681030a1c03eced300fa134426b8fdb16a6005203eceef11fd002600485af0b5a1f82004c7690eca0efc36087e0800b211413380031602001452688b515dd001e28b8466800b099c1168007000a01f481a86be800b001c116826700062c0405a802b027221745d2874f07620c041bf8ae520e63f2c78b8769053a13ac3e08fdd1012225c04080050012071c8b0407d84ce000c17d8007160202d409c885d0e9e0c043d8807d068a0d948658a31052610041ea8857045240bc79081c7051e2b6409280bc80fb099c0018aef04ce000c1d8874f016a07744228301063a01f405880c90f620bec003813903d6078c05e8173146206e41bb8f9710ae095c5e28191022905ce180874f04ce000c42283b1063a23345d28b011a4e032443c84a90d6a1dac2d48aef0aae40c423686ed1f862bda03ec84507620c0418e80c904ce000c580885d174a23343a7838d07aa01f40d8817310f212a435a86ed15de1dac57b85a91f8607be236855682e70f547cb8d27146102f611689d1005623343308f210cfe19ec56c8aef017a2aea03ecf970f620bec03e844c817b2bdc3da8b8d187e2cca03ec07d010721e40328d4880fb34cc518400784ce000c42e88450e9e0ec418080070f2240d483982fb00fa0c746178147146205cc1c6407d84ce000c003903505f641cc3c88b0110ba0d141b290cb14620a4c1ea8401205e215c0908f2115b1001e1338003160221744228ba50e9e0ec418087691bda052c7068ae5071a0d948b390cb07aa0a4c51840038106) (q (ReplayFast.packedGroup 6 0x1ad425c86ae807300e41a282ed007626a44e4803f138226c42b58573137226540dc899d06c60d344cc89a10cfa344410c8f3d020d00e64d880391bf626e201cc27d1332028448a87c900722672050c21d133202844dc827d85da00ec4d4803f13820bec3d880838a7e12a437681b1010608ee13e8614843b08744e4866f137908764e48747139a00ec4d489c9007e27043c887930f3e27440b989b880b703cc674403d87aa322201cc9bd139219bc01c403b807602844dc403b807a10944e489cd0d7a00ec42a891917fa26f201ec05b133100ee4e4821d13420d4c01e803b1406311c1ef89a508e2274202dc05b133902866fd89b080b702844e8821d134227241a98baf165a26c42b5805b139902864e4821d13420d4c01f89c10dd208ec10b82db135a26c42b589b908e21eac7f0853f139a26941ea80a0847700fc5fd89c0843b272411d829f132a26c414b89d1084a00fc4e089c9139a1af42b789ad0642266410c83750cfa087419d4297852e0cc44cc432186422722198c9c906d21e6c190c9bd070619bc48a87c90072267214bc29705db26b416dc9c90ade26c214bc03f1382086433e829709260a7c4ca83751e7a398a14fc9b10ae6272214bc03f138219f458a427197e61bb4803405b80ae1e5c1ef8749136221c448f803b12861c847438b61068e016c2ea815113c613ac6a6403f936200fc4e48663137900fe01f89c88293015c3a687950b5633a43b4858d0b1e0a7c27281491a4900fe01f827113721e7c4e64271807e09c44e88793139909c64e6803f0f221af42b789ad04ce15cc4ca4267837247c429f8d4912223f647d9812d880e12aa01fc267136a150c096803b007e15bc2b589ad137209c446b88dd11b6204c48a85670baa27444de8619052e27343a68ba50e8e1d9c44b831113390a5e4e686b501e61b8c29f87ab0e5109c601e803f17aa26f2133c9c904ce15ac4dc4267939a27242b789ad0b7200bc4e882670da227148b289c9025a190401e803f0a7e26f4503866317aa236c48a8573132a013c4ce82871331099e4e4802f13a21e4c3a4803d007e15bc4d6853f137a198c5eb8cc511b624d43bb85730b92265482289a904770d7c4ce412d93921984320803d007600fc01189b50a8615bc2b58573135a26e44ca89bd17aa237446d8813122a159c2e4853f0cfe41144e686bd21bd03061848e70814719e460982d11759028613387a110e6243c3a385090cc236aa04fc9b70eb62b5a04ec28104f204dc09684cf00e901ee04a80971bba335a03cc67f1de501de48991050d59015e02b8a0880b70d1c5de40598dd2361202bc50700b2016c03b807900f6015c870809f0cc6280433689ed0cc20a5c04e89d9014227a425486551a2a08ea050ca0d00b2016c03b807900f6015c870809f0cda27b429f866104e2278406080a10f42028c16d8a110f5611c439489e50d6a2c3a16dca0d0f420a5c0fc827113c2030417683df0e9221d44388851171e0cc45f8855d13e1028e02c805b00ee01e403d805721c2027c3318a010d9e1ba43708a1121de1e6c258409f813e0c8404f80a307d627e2051c0a31422027c3c8829706da0b6c204891116ba00521b6c09d13b2027c3c880a31422111c7cb8dc081470e6c04fc29703f203043a3890d165a09c44f083f5141a0a5c04e89d903f2030402c805b00ee01e403d805721c21d1c48a88db013e43bc1b68c411402084c10b89190f960bb44f48751121e243459680a3171e239c5d28ca30a721b3c37586ed0eee2dac7a885c90972160487d89f48a73016402d807700f201ec02b90e1186e0e9c04e89d90cf60a5c10b82fb0a0e14ce3d8844d0e6206c4244436d8182016402d807700f201ec02b90e10e8e243c4868b2d013e028c8778ba51422270c23889f90e1a2832051c05900b601dc03c807b00ae4384877861b052e07e413889e10182279485783071e4a225c7c789c2813f030402c805b00ee01e403d805721c21d1c4868b2d052e07e413889e1013e36e45c586cf014627a41b689e51e4a35a43a18a1086db030414b81f904e21d1c4868b2d13c20db41fac3d506560bfc4ee436d80b2016c03b807900f6015c87080c1052e07e404f8db917161b3c138898f1e9608aa051c0c1052e07e404f827105aa1d1c48c87cb121a2cb44f08cbb20560db44f283a707aa0e7204fc0c10e8e24643e58917118a2434596829703f209c44f0809f01461b8429989e919760bb41b689e51422270c1ea847107ea1e3a299c29703f209c44f080c10a6627947928d6914220f543d68bac8a6702744ec867b05f60a0c3708297042e450403a85070f6206dc3988caf0911129e487890d174a2e3c67a8c2b16d9128e29b8d1b0c190a5e14b89f0891314dc00a43e58b8623ea176c27113c20304050809f07be10da14bc2ed0a0e02744ec8297140219f41f286ed0cb10f9602c807b00b601e402b8077013a276414b8a010cfa386c87784891422128c1f287b113d212c4367865887cb016403d805b00f2015c03b809d13b20a5c500867d1c3643bc2448a110946129c36784b107ca27a2258c27113c203041ef922d1b363222253c09d13b20a5c500853f0cfa386c3988729055a27c460a857313aa06bc30b44898a7e19f43d58488894702744ec8297140219f43c8839b07d628444fc853f09131ba465984a6852f) (ReplayFast.packedGroup 6 0x3cc1ef85cf2229060e10b82130cfa013c259801501d2044c0c180c68967124c73e42ef947a19bc0f4831f108a243c19a87468157269c58680ab133e28f41b18ac11592396c337838303d2092c4878a85119a2e94422906d158a097454c837317e60fe47eb858b2346263c00a8f2f044909761dd83231caa0c6c064863b0e6e11b46db40ab961a19fc055410386ea045c73b810323c502ae05589a7161a12cc12e40ab81562af44d38b0d009e0dd406a88b3022e065c0b281b3133e155c54c900d06be11dc8f18ac911fa3c441dd874d07aa0a8212ec04f06ea05dc00a821504ba0bbc16881071ced12ce4d38b0d009e0dd44c980ed1efe1a9408c8117158607e410881ad1582034454c900d133e11dc1af8ec5096502ae4d38b0d009e0dd42fb8f6f21ba05dc0558015037f03b458b4177809e0dd40df80750a3211dc7cd821123c605da0dfc47b0a6212da055cb0d1ede269c2fb804f06ea02ac00a85ed037d02ae58689a706ea013c0178acb12da004407681ad150a045c54c83db0192267c0558ac906be18aa2fdcd630bd617bc0c481188bef170406a88b302b2069c31245cf8b9e0d7c2fa879b084a1d241dd85fb07aa0f7c53789a70bee271c74389250f8e22ec1ba8cd31586198c56048bba1322b02459c3751a21226663d8ad68a0319e437480a320290d262808fac81bf18640f482ff06920c6c48e80df108a1b0c2874795a10e14dc29e8e110029148e03982f904f2148c85a449d8f2a1272379c6f315591e067d787788de715a455e4095813202542f746a199323b941ff8c950a421494379465d8b86207c1044265835e03a4089426384ca098c40c45c7832a3dc2295c4150f021e0c295451b8b0e371a257c0730b8d0cde19b80c6882b10545a0448d972212321ccce7914cd0e2606a816a86f307941e0803284a7146c3964247945215cc561415b9c7a289a098c4e70223055c324406b95f229841a68a78802301ec010813b012a04c403583fd00220e24169406b805e397c098807b004204ec04b87b3025e06540c3840d0d2216845cd8399162616a42a9815b00d6008c707811083b70ccc3b24111934e0454089837904a609341bd8cc080d700bc83a90730cba198433c8f212356044447b806b1e99056e03d8021026204bc206815a825f04ec04a8e5d073e0b4c09783d282b7397c098813b032a061c2d08553048e269a03dce5f0276025c01784af0d4216848e285a91cba09e41ea8187032210341fe807b02b60e9c03282af0d22154c3568b13018e1b3c0ed81f9048e23dc77e8b0115de2d5c44c8b27138d091e08a8113048e0de244ccb0115de2e2c57b46a1895e06540c98389925a22641c444af812e457c0ca892d0712137427684b902760e947a881d904c240e443183a7032606242e48e5f005e0d0c83990751a3e364c82b908d134e33ac37288b3095e12648a286cf0d423164834866f13ce291a459c67900451a865808af91c3e1d44350877691632bfc61b8aea913304ec1cf8e5d09a2465c09780748a2f17842cf85170c1d224e09e85a48f9f0b6c3f645cb95c22b1c8b785cb005e2b52372cd6f1492354453d43578e76243459683570f9e1b9468085c28aef28842bb8aaa911718a42e1487794ae150c52c486b9c0e2b0a036c3470532214403640c18c16141a02bc5870a0d00e601c80c08013015c004486980ae2c82432c0571a49068e02b81a290b300e402b8e968bbf00e402b85de904700e402b8cf0903700e402b8c508c9700e402b864a9033015c01c8c528837015c01c841a9027015c01c8f5e8a1f00e4287480f8072015c43547f580ae00e459c47e98072015c77a47e580ae00e475d44f18072015c27847e180ae00e468147dd8072015c44947db80ae2fda37fc05700721bfa0e8c03900ae07423e7c03900ae1f3a3ecc0570072203a3e1c057007222ea020c03900ae0102315c03900ae18aa2cec057007216723e0c05710c9119601c805708c907b602b81ec81af015c06b46d580ae00e436a47bf80ae3d920b0c05702c11ef601c8c3c8f7700e482f47b980ae36f23dbc05700723e0a036c03900ae01b21e2c05707891ed601c90368f4b015c01c8c248f3f00e402b8d868533015c01c82988eeb00e473d40bf8072015c05f477380ae00e47de474f80ae3f3a3a1c03900ae3c3a38cc03900ae35d237ec0391b851bee01c8cd48dcb00e473546bf80ae390a35ec0571ccd1a3601c80571c05195602b80391b15192602b8d4c8c8f00e402b8d7c801f00e4007463580721ee2318c05700723672314c0390f79182e01c87b68bd300e402b8b1e8b8700e402b87e88b0f015c01c87e48b0700e402b87c2810f00e402b80868b03015c3e0454f80ae1f82031c05700c514e602b87dc8a27015c3dd450780ae1f62258c05700721f6a255c03900ae308a1fac6cf0ef90fae2b4856d143d0f5e29485f2873746dc6da8a4283830704798436d94922bac57f8af923722bcc6228f7a86430c8457943318dc63d145d38fe086432a445528a4918ae29ea176cadd0f4a2bca16dd14915210a7e33f84ae852319f4664409f813e3e1a05cc7ad1af502de02b803910ba0c1c2468d2907d236647478e850a2635f404380b9016e20cc44b8cd107260a446f842978706415a13ec1b91f8d08763a489b281431ebc0dc83d723e100fe0ca85f28077)))) (q (q (ReplayFast.packedGroup 6 0x3e8c7a08274814b001c4cf80770ad62c342ab8adb03d219bc23d846d06c608b44d3863b11a224541c180a505fe00dc53991110f220dcc7ed83f920e62f3c5d6802f1e3e1f9c00f8ced1d710296003899f06c601dc2b5855715b611b40f4866f0c76234448a8383119641a48398b3b005e01ee3f685431599001e4cf80770ad6269c5868a41014a2b6c003807b15be186c085846d08f611dc03a80d501862a741af867f01562b342a18b4720d244440798117164639cc53941178cfe2b6c0278375022e1c0c8f18add0422198c12d874703ba277a085c0770ad62c3452080a5000e269c027855701aa01d4073c67f021501ee03d906881870ddc2fc407b800e01dc2b58b0d148202944d3804f133e01ec2ab80d500ea030c0738add0cfa042e29d84b681cf013c07386410042126433f8c9c81cf19fc28c40c38aae035403a80c916762b6c02781f501a2133c23591c708fe123c56e8eb50cc6186456685430186039c0fc8bd511ae225c17f8a73042a00545f980ed1d7d039e0648adb15ba198c061804f0265030e1a2837706ea2a7453982ff0e3901ee00380770ad62c3452080a5133e269c23d847700ea035403d80c3009e039c08b8113229a0dd40cb8f3f153a44445398a89000a21cc4af40e781ce065c0d9810b1e7e2a74888915706be2a2479c800505c62f2a073c8b31a22412407a837702d6064479683cc818703540a18b3b15b6013c4ba80f703ea02b4061829115ba198c30c80e714e60bfc0819171027e34440b58377074e2a748888987121e211444b85450f7504fe027810b026719fc12d41038226056406340e786ea478c19f407b934e001c586847b00ea03540a1847708da01dc2b58a4115b6013c4cf807b01860a4407383750e01039e11582d50132025416e81331a6d030e06a81a701d204fa045c22b05aa1b9c356407b83f215ac59d89750386084c1088add14e6198c30c82ff069a01ec36186c10a0e1ef439f87eb10aa236c197855f17a901ee0fc821304222b7453986631f860bfc1a680c2800f01dc2b58a4120d22c3456d89a7133e01ec5668543000e2b7c07381030c362cec02782f7096608fc54e83bb186a24943f882ff011629ca081c06f05ee040c3c8910f20e60ddc79d8c0f055e282c224410395b62b743318adf1676013c4ba859d11ae243c3a38345069a0d7c79c85fb14e62a740fc81771dee10047e98de681cf19fc5204007961a19fc03d8073134e2c3402780e71f42327400384b481cf01dc2b5807b159a150c5868adb133e039c23b91c7128a1b2c3718add0d9e446c6c990731ad618646ca82ce81cf269c07380d1161a269c03b856b00f62b342a19069167601bc0398adb009e267c081894502fa29cc4d38add0c320bdc45586e3045e41cc0c18a9c81cf01bc4b38c4880f701cc05289a7161a013c7b780ab00f6358c68e407b961a269c05280731ede02ac01790731b2641a44cf80770ad63ad426c80e704ee0bdc365827301a207c423c89051e7601ec1e642738d960bdc56d8add0cc63dbc037804f12ea040c539834d04e61d1c11787c70bbe2a7213bc56b167601bc0278555020629cc148807b059e00141f4884f12623b5c6df40e78aae327406886cb093209dc68240ab81563ad426e8ca908d23272055c04f0a32358c75b859e814b01dc2b589a7014a0ddc1ba8a7301ce02aa0c1cd931ad634d20bec67d009e12cc370897b08ce3e8464e40e780ee15ac54e85a9133e41a42579111167600bc6138d93123e0f7c64b8b8f1dad02ae4cf80770ad6269c052837514e60bfc1bb8a9d068a16a47e08acd20d244442a18b470776309c4e38bdb124a1fc43178ada814b269c586804f0156039c03a847b09ee0292073c17d134e2c34027867f01ce12cc11f40e780ee15ac0be8b0d134e19fc56d804f01ce0ac415181dd067207540fc84250156267c56e86190cc641a4257818308da11dc2a8863b0206045c4658a731eda188c06c91b083072b7456d804f193a146423f849917aa235c4668b75166a400a0becb0d134e02ac02785531ced039e33f82f704bd02ae06a81651a2101de4d38b0d0156267c56480f714de0cd455f82ff069a01dc51e8ac105de039c14b890d171e24543e4890f174a233433781e90066054c5988379077605f456240e795822b0c435820101cd05f654c866f12da19e470d878b03f22b2c11b9217093a0ba4054c54f107901de53782ff069a0cd4027817d00ee032406a80a90cfa327425b849101a2084c44485f081532b245608ac30cc61d1c38e890f1532211418f81dd0cfe0e1a03bc335069a2b042ab85a91592060c56186630e8e243c5d28ca3158a24643e5891511b61f1c027867f193a146423f8499198a2f5c01081f90d9e01dc05441838aae16a40278335157e19f464e8519092208fc0c18a9917f619641dd8acb0d9e173c63a417d8aaa11b4537834d15820cd42988ac310d6198c3a3890f119a3f0c31d81dd06cd039e1a686630e8e2434596891511b60bfc3278b8b06563c24680851102fa039c3ff85c286cf1ad4537834d066a2b0456186630e8e24643e587c715920ccc05481f905aa321c5c540a9959219fc027834d066a25b419c80a915320b8c1dd85df087210cc565819707aa0d9c09f8d630bd514c633f8477009e2afc53783350966060c11f8a9917f6386c56483bb1596) (q (ReplayFast.packedGroup 6 0x2940d681bf8cfe0a8a0d6c1ad037d14ee3798acc89432b541b28a23069a29c41b18a3f06be2a6c2508005150e0fe47cb451b8c720c5c3b344a18a3612840dc89310aa214ec6e987af2059154655e8ad50ade461c556453b8b92244456c877b0a630f547cb451b83722b543c88793205a35cc56c451985f636c227fc56f155907160e28309065513de061839c89bb14a410c86f710a60d0a267c03715a904a61d4830110ea21cc423885d063a0e2c86282c502f602c40a3812885730ea4180835f126624c449c88470f8e21743e58b37063a1d1c1c590c5086a0a542198233029a0ae40b78dd4895f15bc55e4349881e1bbc58485eb031e0d2219fc33f136d128669d8f431f5911e656a874706be2962235cacf005e2bba20bc6e10e59101e0c9871e8427013c12c80c5042600541ffc0d104c90fde04383f687a319a463543878c322f54164865c84ef1d4c63e8bd907762f6c28a83230e7a0c0c2c7858d18ea051c286827686f31d5c1bc403b8f2244441c38af90d422bcc5e3802f15fe359456a9111192a0e1c57c8ac70a8610142e586f907fe2a4416d83d5079a1d6c39f88110fe221844208925071616343b5826100750e1e0178ad522220ffc548840505b60f544c28ac70b96150c70e8aff1aca0e1c31883cd8762298a1c3c02f15aa150c1ff8a910eb6101416d87f086f31fc43184367805e2d7a1a4c2a513fe0d0a19fcfad1a761eac3718348866b0da433582010e8e2cbc50142ed877e45d203bcaf3045a10947e88077108a243c80590de80ef08b47e88ae7084a45fc1768af506b60e0c4878845119a07a42d483bb1caa0c8c03b863a865f402c57942ed884a1e6c176847115ed0bbe2038409002a1eac3778cbc856b15ec55942af8a7e46bc4888c1b0c2a0be40d88416854705dc1138014852f0bec12742779d0e247c43d87490ef60f8c16583bb02be170c40286fd0b1e060c8568305024d04fe09f86ae84eb211c14c427387be13c2138c4611c7e161a12dcec70fb108ae89782b4842b02bc19641b384fe2fb20d3c6ad1f021cba08cc1af01da04620c8c5cd171e21ec3bd82cb1e32163c0bc880e831b047480f41838162051c0934129825220142f4417d826617fa0b5c137073d057e23082cb0bd104fe26b80148267141428d41179f66155a083c82d0bd1030e0ae801e801f003c6f440ab88120f42052c0d5018501ee2d48077819207ba01bc007133e01dc2b58b0d134e00dc56d81e90cde0d8c4ba80f7093641a459d807b014a0a5c4878915119a2e9442287c904ba39244a380ab07861db43b440ab8a9e144c08b40a5a222367c839407b96762b6c4ba80f715be03cc30d807a806f00dc5868477133e001c1b180770ad6269c35a80a501aa155c2d48adb1cd241a43378b3b1e9a1e4488890731e821b8c3c38ff91a7e0052052c6b5000e267c03b856b12ea269c07b8b0d0936259c56d8adf20d2186c59d807b98aa04fc0834037800e267c03b856b12ea269c07b8b0d093602940559069006e2cec03d896715b6041c56f407b967613fc03286b50b520d8c037815f00f62a241d8876b124a211c4bf8ada80f72b6c3668be900f500de05285a9133e01dc2b58036815702942d4899f00ee15ac05580378e6e0bfc01b8a73000e267c03b856b15b607a4337836312ea269c07b8b0d093641a409989c71e9a0a5c1e183c107761b0448a854f0a261f2408bc83d0fa2389a055c007133e01dc2b58975134e03dc586849b01562b7c8348b3b15b6041e30d8b311196234c3f68b970a8e041a055c0a5000e267c03b856b134e2c3483480ab15b601ee0568b3b06c625d407b849b00f6041e0f4866f06c60c7c18d815307820eec06787f30ff21dd441d87d50b02009c3608e25179218e2055cb3b06c62b6c0f4807b063625fc1d38a8917d2337c777815f0b36063203dc22d108621144878383015641cc56e802f0c3201ea052c99f00ee15ac4d380a501a2041c08b813f85fe00dc53981338f2244448398373080a30345e985970f11045e003899f00ee15ac58689a7014a034456d81e9020e1d043c880c906c608b418f884910862344596813315be02ac08b8a73222241cc2028b4a8267001c4cf906d20d1045e19281e9045a2b747db861916ee157c19741078192001c4cf80770ad6041c53982ff15b6042e1b181e9172a0e0a083c99f000e0d8c03b856b161a269c116810b15ba19ac3a3890f0192045c0178acd0a862d1c08380371512225c5ac83b10c322bb2083c0770ad62c3408b802f159a2d1c4cf800706c6269c116810b15ba19ac3a3890f108a2e94064840f020e41a467683a706461da40f489ca822f267c003836300ee15ac58689a7045a042c56e866b0e8e24345c7891511b603546c98983167a2a2408b83d5020e07e46208adf132e41ec367855b17ae2b6a08bcb3d1d961de456f86cf132d042e10f81071f923c0c8de9220814b267c0038363045a01dc2b589a7161a155c236847b15b619bc0f480a50e6a1cec30c861b15ba2b7c370867901560a5c487890d119a21145c78b2d0c7e395435a83a71a0a042c1388c9b094203e2085cb0d000e08b403b856b15ba2b7c05586790dc2267c1b18a730216364c4c18ccd1d1e2a243d28e8b05020f5411186ab1f9a3e8432d410b8cf21c8c78140ab8dc21e448889073191a00bc0c58f031a6e) (ReplayFast.packedGroup 6 0x2b643ef81310f8e1f0c52c4131807e2b642088ad6807f00fc56b833f01de31ec29f8ad50f562ffc2d481310dc60ccc56786631e9904c601f87ab0c2a065c2d4833f01de31ec54d878d07aa04c4150400b959e00fc56b833f035a2b540778899064a04ac568849b153617d44b886630c321d1c4878915121a24645d288db171e1f2c0b88767138e1b0c36085a90c922ffc903815105da1eac15e8ad91d3e0f8c1ed85c3010e220c41e8f0d001607a452c400b908a2e94466825d0c760134005800d061e116a0b8c0ef15ae2a6c098c3bb14b104ae56a8abd02e204ac2b98a2306ea1c0a095cad7067e06b433c853f01de22645678a9b0bea2b5451f82010b2e0e0c56c890f119a2e941de812b0dc204c435a8e4482632b546a08a5882572b54567897115a604ac0ed8c37026234aa0b8c679007e14fc56b817115b21eac374872918360ab439842018a7e1eac280417181de29c43ef817101de2b5454d8abd12e2157452c91730bbd05c60778a9b159e0cfc63d8ad506a625c45f883d712622e9452c82ff0fc218cc5b0403f81de2a6c56a85c9007e2af41008ad91ba61e6c56b84450a7e0da45688679159e05c42b98bfd144628fc68a804f14b2149445684b707763dfc00c84670fbe3d3c095911482e303bc54d85c902e2080456c8ad7067e11141b48ad10cf214fc56a879b1ba600fc4868b8f17e229c44a48d430a4a22b400a841d06860cf47bf818f066e03441be4369959e2b542e48ad7067e03bc54d820115b21e6c208890d171e2f8c55e8ccb05960da4335890f108a2e9446681ad14b207a412e4411835a2b542658b7886d3160c45c8087107a296456b833f035a03bc54d8ad504022b642fa83bb159e1e6c3318747138e243c48c8ba520aa1f2c1de85b505ce0bb2100cabd15aa13fc1b48a7115aa03bc54d83530f56244429f8d23014628fc5688201088224345968cbb0821110656a89110f5614fc0518ad11a4628fc33580ef15360da453883530e8e1e8456b441188e22a1a1b4c7ab122205c46d342d185e21ad439586030e59030e06183a4807f0da4168817101de2a6c01f878308222a1c5678443155a14fc69180a30e5e28fc56886b51daa296201fc369013200fa1ebcad515ae3eac5d98b7886d306541ea817101de24444fb84210a4a2b3c1b480ef15362b5456c879b0b9211e44868b8f1f5a1dea1b4cad50cde198c51f82ab15a105c62948441095e05c451f80ef15362b541b4879b0d9e17247d5859718b105c60778a9b15aa1e6c36785c90bea25c41eb8a8709de382c4988939174a1f2c56b81ad02e21f1475889e309d619221ebc0ef15362b543cd86cf0b920f5c53887df0efa24cc3e3852309ba137c3708ad089bb0f5c53885c90d9e03bc54d8ad50f361f7c3be89330f8e24c44738ba515a61c3c26e8ad7159e200461a861b0d321bb41d382611cfd073e1dd84f105fe073a291cad501de2a6c3cd898689bb2b540778a9b0f362b4426f898687af03bc54d8ad50f361dbc36785c915ae3eac0d68c5909ba148c70783d68a47086479586ec89bb137c26e8ad089bf2b54265c663159d110616f8cee8813151c44b428f86e6398a077c28f0f6210243838ad701de16a422044af914a2b62244c2df032a14a400a40ef851e102438487b115aa12243c98ad90de21bbc48880150d3a01940774489867e06b414784090e0e1c2435a87b115aa3d3424486170aca18540328d2089130a3c56a81b10dda166a204c443155a21e451f8597081216a456b8443155a21e43d88ad514b212244878ba5000a2a1c1578fb315b20f243c98c9f0a460cca244cad715aa29642218aad10f228fc1b187b116f20abc56c440988862ab43d8828f055e35245ff81b107ad0ff617f8e8e851f2b3c2228489051e2b5c19f81ad0f620ff456a8a590bea25c429f84a9147e07a4204890f122a23345d280050f9241b45438ad3095e2b643c989471c92137c265844d05c608dc2a886b51cae04443b2455199be1ca41ce867915a20804538901f013b027435544cb8a7e1ec40db81b112ce005418c8075099625ea26fc7b105e63a842a89086895f1ec43c692191fc110261478ad70f620ff452c8ad5050e2b647f08abd05e615cc204844c89132b54336866f155a12a451f428f851e14fc222caad088712bc56a428f851e01943d8844195aa2af42b98617081306e4511428f874e2b5c19f81ad0f620ff456a87290e5e198422282f31fc22b643c989c70b52185a04ec27f04f2027400a84cb1f3a0a3a1fec3fd035a2b5a1fec3d514b217d456a840915b22b5c7d6879307fa14dc29f840107f62ab45388a871962001442789311eae3a3c2b7882287fb1ec456a840915b22b5c3c98fad07fa0f5452c85f5210e1cc435a86611e9a2de42d4890f121a2e945c78b2d09be2db43bd83f90b9229c430982ff1d0a36fc68081b9137e208a1fdc3fb0c1110263d78cbc87fb0b4422083fd081212221fec44115b20b4452c8ad505f614dc29f8a3f002a2ab41fe867315ae2a1c3c9824a88831104168891115b2172417d8a3f07aa296456a8acf15ae0cfc3c98bb3050d110622084430c29166e567866315a1165e56a866f159d157e36085128aa71e542a8c1b712cd05ce3d781728a770e9c4e344a18c323a7c3fa41ad95aa29641af8363069a0d9451f8a23094229c454d853b014b))) (q (ReplayFast.packedGroup 6 0x19941d586191ada11e444b87ed0fe2081c10280e301c221cc465885f187e0e2c1c6812103b2202c28381a5051a10c20ecc82b0c1638e476341d5a19247b40ec81d50a862b2454287a110ee08463a38005121d0766320886b0c32237a0eac1d50ade2ae454187a10a8233720eac011159230743d08e9a83772c2c53d40e99fde29ec1a88aa481871b8c3d585e70f0d027e3d58b50813b2434596890f165635e48b54095805e002c56385430b96004457f8d650b1901f600f908d005e002c3ad837f0dc60aec552801f15c2444456385cb0a862bac03e878f0f0e2bfc20a8d6507562e2429a8925123e21ec2c684b90a56124c57986190fe20c04531407d803e016c37182bb154a2b848888a4915d60dfc017800b15fe0eac5c48925108e1d6202dc3750cfe013c2fd401f8f560cc200ec01d003e1e44640841f196a06ea00fc01d08e2025400f86ef002a03b44d3401f805e103c00e801100fa025400f80c31e3e0ccc02d84710016400415d8193012203c401b892506ea2bac5798a4914c6233c592409588e21bc404f407d88e2363a02dc471081e00bc3749001032602542f7801f0186468200ec01d00fa016c238803681230ccc208407d881e241a02dc40f068600748dc8aff04421074169811d002200bc00584710dd22b846b2900119d2172448f8ac710f6024200ec40f067a0d141a181f9005e002c008809d03b233b410883a5003a0e9c04b818f2002107c23886cf00fa1e4402d8aeb1aca292453181e906d9027604e840f068603a4112409d881e0d0c16e809c8377064c4888b0883172bfc57c8aeb217a464209fccad008a243c4738699148e2ba462a8a60825f2bfc57c89e715d5007e169801f09ed03a6207833d19ce0d0c108812f0486092423880e9054a0d2412985ee825f39a4684912081d3339c2389111081e0cf41ba834304320d141bf8325005e002c00890010d9e1bbc00a816d00fa0ccc20889250f8e04bc85e80e8825f1d1c13789ce80fb2bb403e8af481d34444017800b0ede004457f8af915d646e45798aa515c23594516876713ce068449382a111d60b0c4ed83f6814f062c886872c80b732b40228fd1121e24545d288db0c9a2bd402d8adc813f0254800409da00211c404a401f85a60a14037801e803b0e7400e83a4802300446a2802f20e901f63678aff13760cf41a18791068a338200dc09d0d590046008800b0e9a2bfc04f8fad08e241a2008c02f10de004409d801b027a0a0403e86b312d63c545a284d707f646f4210407d805e21bc26f8010803700bc43780110276006c2c581ba80371364017886f002204ec09a80750036167c2c5895a803700bc4378011026a16644b384fa8023006c017886f00220e8c13c80a6802300bc43782df01d21d2403e8dd116020e9c533812f16e2075426b821d00222bbc0ee8b57006504be017886f05be03a43a4807d1a3e374409f89eb214a08c46718015032a064c0974231a14a27ac017874914ce2aa4580857f043a08c403a8167018e03640c9801504fe0e941ea8c3310aa24648798b5708d508c613c82b30d5904fe01780e90e92299c43782df00fa374409f8b01074e1cdc1e98065091209e472e8aef01921abc1ea8b57018e135c3a380d92096243400a8b2d19c636fc10e407d805e3f6c03e84d120e62dc42dd8892827f00bc0748749160221bc8b383c900fa137487a907281d32bfc09f8aa701d20d7c53240e9805e04fc6e880e8827f0b7c017886f07923f6c2688b711f82224a074c2df005e21bc0748ce303aa08c406381670fa642cc1ca840d027d08c6017886f05be075457f91e3227d07565b8919709ae46f2074caa714ca2bfc1d382df005e21bc39a8f3314fa13bc0748b711e2a135c35a8fdf15da3c8400881dd03aa00cc3318e1b15e90046017886f232e318c0088bc481d308c457f80c701b230cc427885110aa211443a891918d210cc21a87470466065c07f8661149628bc0748ac920d215bc2dc85171572155c1488e611a2908c657f802f10de1cdc5ac831d108621145968873065636fc219843503f20364118819701f6292c51781150226093463180c689df059c3e990b3072a1ab216fc02f10de0b7c26b86a90d460e948498011002912260178b0114ce2bbc5ab8b5885bf169c017886f05be1b3c2e48f27112616a487a907309120e7c1d3803718ed0b7e13c83a305661ac200dc02f10de13645cd85a51f8206ec294827922360acc1d08e8105be006a26fc13b0b15137685285a507f63b22205c27f0816430a267c6f10029059602783750a7e244408c86150c1a05940df44cb8dd21e8a257cbf9154911e61838e65188d116e0029060888b00bc00542638d32098c34b43eb955e0fac2bb44439266192c48d4107820e09a2220c1e3018110be35a84b908790f4e0b483d2818707640618cec882333a43b38a5b07762a72204cd0b00e90f5e71f815e871f0c0409187f11a610df60cd83e308690da6014802b0645030626184bd01810cfe1af8e90866f20ac1e782691d461a6a187c51311350af635e830508110a4e27487b8842b08240e6800d186106b6059821482e30f6c37d842f100a144c146838e82bb0c1431441318ba602143bb412b83d2485a077c371052500760ae801c807f3a3c3d2400b899e11140778a9b15aa25c40958ad1001629c41a98ad7007e) (q (ReplayFast.packedGroup 6 0xa863ce837c853b1d4c23042918f3a194a147c79b1ed108fe33e823e818b19f406241ed805607b2146cc5d15f10a1684c8ac685031e846a0426f88020a3a12cc6790965094e33e89fa849b1eb46064069868e01a2124c7ad088d091e37582e0848b019422542438eae276a113c67f044d01ce03982ea82b7056c5754241848e2bca0e5c29d039506ae00f81aa8437086c563423184822baa115ce4f15e508967598a90844338bc54841dfa3be2ada0ebd11f15d507568658b008383462457941879dda2bfa0bdcd53160105966ae8a4882830d149008d71006e294c1b28a1d219203ae027811901d503ce3768edc81d7086402780ea813b027400e40eb8cfa3fcc86e890a8047008c52d856b14ad008e0118a5714a60dac50b8d71240203ac7548139018503ae52b8a53012a1e841b58a171c9e35c4900800b01d6299c00e8a510282235c5d280f3121105061b58a170f4203ac5338a6107a2295409cc67f044e1eac0b240eb94c2254c499856f11b2295402781390e8a312a011ca5306d6285c6b89201068a295c4cf8023018715bc52a40238046013c68a853f140e04642f0851f0a4e477487a85a30c1e0564151409594ca2bfc1af8aa681271d543bd40039a52000c498408d84b20ddc029407d8ca60b2c2c3402f8b1a164c0bd8f7c803f01f400f809d0dc6023401b86ab09aa12e40108425222200440178aff012a030c6b288410036104c49487cc811b024c03e801f013a109488880110dc600bc046803715fe2bac5248a631aca0d3c0758a7b1e2a122c20782251c25023600f89a7045a00bc005801f013a024c0c3842522220044371808d15c22bfc5758ac7217a298c6b286190a861da4492892b0fe21f2c2b4830102822adc54883750cfe013c2fd9000834329942d58a5a830f00dc5794141884a42f43b48925108e298c5798619130a29ec90082ff18d21fc40f181eb030e1bf40cf883881d7109400880eb14c629945288fd11ae20882075c4252222029c65f8925108e1f1c0738aeb1ef22a42073cfd121bd029e57f8a9315da03ac525409380fa1b8c0498f1500363a2c0a084b9003e02742129111002200bc05380e91c5a19ec7498223179e0e9c0468aff1aca02545e08768814f01f40498e8b0dc605040178f2f1e0619e46a1841308ce3e8414184ed014e091407340e98456195a049c07d02821b8c356801f005e024c0eb80731f42350c84640c3884a44440178aff1522359404a8bc10f89024e03e81411e0638b4749407d813a109400f802f0d96030c03e80930e2a125c70d81d716dd01f600f89a7005e002c00f809d0d6a030c074803700f903a62129111006e004457f8aeb15e6359456382db0c32038e2a18f5a80fb01f454840c3811a1b2c575836701d21864579802f00161b8c0088aff003e027421291111aca172c06180e2830f29ec2a4854b0e7a261421290bd14c648041a78f230f76078c0f581a10dfa20e2074caff0d6a007c04e8425222200440178d6500162b846748925119e2bac36586e3158e172c06180e92002298c0718af30ad22c9455b8a4900b6269a071cac715c210942b480e3156d03a657f86b5003e02742129111002200bc6b28f5b072e29ea04ec011003e1b8c017800b011a2a9457f8aeb057602745638af30a86186407486b51e16359454887cf123e0f343b540e981d202347858aa481d302345758aa5013a2bcc30c802f00162b1c2a186e30576004400f82db1022210404a84b90d55038e79786791a8636342098fc509221e3c09b819302d63d1c06340c396e210bc78a409d8f5a007c37181df191a3fe42f7408d806e007e37187ab0f1211c404686e30f56027c00f8c4f013a030c4888015030e2bcc5cf918881871b8c3d580c30b921e1a061c6e30f56027c00f8c4f013a0b5c017800b011a1b8c5618543013e2bcc8058af50022424c35986b5097210f412391890b5208c204ec02f193206544888bc505ae3a4c8c084691a6d02361ea809f003e00bc00586410186104c00880e30a7e023453d82db158e2a945488aeb0a86186444b8321109e30e410e8a2c811b1b8c00f87ab013e0f54061841301c614fc04686610cc61ca43988aed151629d454f86b505c61e841a98b0e811b1b8c00f87ab013e0f54061841301c614fc008802f001602344b08a93150a29a45408a8b0f42150c1a98619130e481c4878915121a2e9444b88db06120c2c04e8ee71cda1ad436085070e52182c33f8485146e0ca419a409d87aa030c209809f011a2a04542801f01c616a404e408d803e1eac04f83d50186104c071853f011a2b2454c8a6f183a1e840ea91070b5228f45ff8d231221023600f809f07aa030c20980e3005e002c2a1808d0b52070404ec23101d200bc00585430a7e0f543d5860d1222348c008809d0c8201143d09132846314fc3d586170c1a06d44888967203507062d4801f0f56027c1ea80c30826038c29f8bff0c2e244480d84af036a259a046c53f002219040e08307011a2a7c30c8897109e12bc10e8b11167e28e2046c3070a7e0044320835304422bb430c8689011a292c10e8a2e84431e8479841c18a7e004453e8a6b118e1e844e381c101d2087633f91c281c71a0c07141d580222b2454c87a106a63cc2071c02f00161c9c07b80110bea48040dd81d5130a0b6c5638ab7154a2a4457f8aeb0a86) (ReplayFast.packedGroup 6 0x774526856f0ae60bec55d86851461095644f8b23160508be3a985cd18b108562e48bfe841f198433d8de11491075e23b91c683ab160445b40f5872e103a038c3f9043e0cec1a1837301e10086010899716e201c4208408b8d3e1a6436b84c480f3095412b867f00a501ae09a84b5132e04f2003d2010dca11a410a80f5000e261453182ff05f62b1c12f844503aa0bac57080790ad24234832821b0cfe0ce411781d715e6083c0088aff011601ac8dc8317202101e600382eb0b96097c22281d508d2298c17f80f5042a1b94900908d0e72086c16e833900f22bcc16a87911b2e1ab457c42eb84be0e8c0039201068a1b9410a85190372097c2228f9715fe298c1758fdb1522001446b843f01ea21e455b87b103aa2b1c1938fd515e6075c8278dfd096a11f430883d30aae3a340684327800e48041a286e5042a14640dc825f088a3e5c57f8a6305d63f6c5488005126200441ea87b103aa1b3c8a5877e85d71ec41d59047085e0fea12fc00715fe1b9490082fb000e03d410a83271522097c175908d043619fc19c822f15e6083c310808b15f10bae00380f5042a1b9490083450a323e5c1ca83fb1a72387a12fc007064e2a4490086e5042a03d417d834504be2bcc33d821b211a3e5c17583fa84bf19040038a6308d20bfc56385430e9a1fc44998925064e2a4490086e5042a03d41ee81d505f626141a281d70926013c33f8879045e097c5098ae120e60adc0ee828b068e0db424e8f190965124e84681b90a320f947ed4327800e2b1c90086e5042a03d42348a630e9a0f740ea85d50a86001445188d712620fa46fc8d290efe2b843c886cf09523f547c58ab715e619840eb84830c32193c193856687bb0bec3d680ab092619fc84683dd192a3e5a266c54b024a42c225ac38d0d55081e1f786dd040e1e02259c54f0a72144c41985e904da33fc49989310fe21bf4247c20503a511ae0028f84862f0c5c4984423872e0fea0b5ce8b1e2a1aac1cb838d06fa0fec00a8fdb02d50b5e1b685b3176d099637a848e847f1724207421b847e025c23541df8d5645041be8074800f001c13281df0ade086a003c6e5045a001a03cc2dd00f104564e9855681eb4804372821501ea0d1425940f5a4021b9410a834505f636c403287b105ea3e5c0dc88fb1ec2185c03a81950a6e1c5c08a8bc504ae03d47dd409f80ca06e43d883e5185a185c03a86cd1fb6065438380d5013e108c2ab82d7233d038e0718ac689670bec84682b1809e19fc50982b104bd08562348f91042a298a18bc8cd174a225c7248767093a0db42a28063062e2214026863c894f23345d2851a892f172c88a42f585ea0acc12744938f5a0bec7798d19099d123e1cb86aa891703a44a283cd081d12261e68479872e0f442074469837611a423c42dd867219fc17d82dd045e1bac11f4479806e29ea235c67f05f6026429a9041045d11a653d82659f221b949008265230e30242e3833888cf04d4005436386c60592230c13d07f906160c2860e889700543768e14888f17543cb8c74879b0eac1e68074888712d42938a06887b06c4376443396fa1c9a16cc2f305b21cba217c53707a2184a1a5c13b073d0b0e1f78586842b0d2c516408d85f6023426642038c421d446208ce5090e080c10a41078586041a20ec2ff1522007453d43918ea2322436c8291177217a21c5c3611459066e1c8838b0242195202bc19f0336015a109ca631626388c76e8a488047084c5298a6300461e8453240238046266c52d847114a21eac374821314a6107433c853f09961ca43988a652402293c35a82e3161d107652a80231336296c2388a510f56007c1098a5314c6132c532920114ba0ccc4f7866d1905008e00f8a6314be2974331821314a6111453087570046299421787a106661072011ca630426008a218c0c10b2910be5308a6314be198c5298a6500461e848ab8c83186d1086310809b207d107e31086d3170d10767a684710341084e109899e84cf15cc50b42659f223e5c372421394c61ebc52b85730ade285c1338a54825b04b4488416786ca08940028a2e822b0ddc2288167022907d61808f928327087c7d340c595322a9401b85730a7e2874604804f096e11ec0f88fb300ea06d400c80d51166183c0c988ad01ea0bc40fa80c483e33024249804f0a7e252417b8213056207c439680d104ca1bb20a0ca99006e48046b8814114a60d9450e83450ade2a5c33f804f181214fc5038527091e34f48ee81771f662d3220dc177082b0e8c5a641d18e76074206fc74901bd02f633380bc80131d34004400186060002017c73d005d06663cb819880373c5400d44138afe17ca208c57f09b5002e2d2800a881f167c00543fd8b42002a09ec13d00150fde2df800a87af17040054135826a002a09dc13b00150f4e2f2800a87a3178400543cd8b7a002a1d5c5bb00150e8e2dc800a872f135c005438d89b2002a1bec4d100150db60088d0686cf0eec1a9c0110ed10d460088c26869f00a442c434d8e961672131c75704c501b61ef806c817b003405e43498f26129a000c0010fb500be39b802e868f1d2c221433d869a0ff20afc75302bd0cd63a8881a8663351c20d43298e9a10f2190c75307ad09c63a9827085d71ec442b419986ba0662170cc8f14c50b7e6428afe85b73f7c57f42a59f4a27ca151d009156d))))) (q (q (q (ReplayFast.packedGroup 6 0x2e943d8876704160a2c14d83b313ae294453086e105061cc403a80f58a6e06dc07a420b80221d1c4868b2d171e243c4668513078a207418383e91e4a3a3c0e2820a829f00b433d8a650d6a0ccc3708f8b133d00b60088a5d14660e0c4868b8f121e2e94466866f038e293c533895914ca053c0168a531d560ef45f887791772481c2e486cf03923d343b385a922ae0ff409a822f1ace1682117cdeb12ce006a0e4c0110d9e2cb45c786410d6a0ccc35b86c10a0e23d436f82b71d1e2cac0ef83d701b500b6008814f14ba28cc1c1890d171e24543e4890f174a233433781c7149e299c4ac8a650c82109401f8f4d0ece16a41d3815703923efc52d8a510b6233fc1e2829b005a485c53087a50dc20f540b58967026a119c35383a0839300445328a5d0706243c5d28767074e19bc7a6890d165a2e3c46689590c8217d43d885a10e7637ac30d8e851d1e1b843d283d507d229440b591410696259c2448015036e3a8201fc011165a2e3c5278a5d14ca190435a83330d6e1b840b58a5116560fa4742803e829f29745198383121a2e3c0e38a670676004452e8a330cde29940a781c91e9907860688556829f00442128a5d14660e0c48b88c5121a2e3c33781c7149e299c4ac8a6506661b040e489c703c23efc52d874f0b9a33fc0a7817d859615d40be41e18dc21ad43d88418839316a42d281a0838f29740e3866f0cda28cc52a899f01d6258a0e3c0110692294c5338a5d12b229943a3890f121a23345d288e7077a07841168ca514c237ac19981db13ae30d460f81570a0e07b41e7800d0392071c3f6808b0b0a1a7a0f0c34914a6299c52e864104a23efc52d851b045e109c6d4801114ca1d1c4878ba5093a25641de8f4d0b6614e44418767074e16a451988cd093619e466181e1066e1b847bb8c0710c6036a19bc01114ca1d1c4878ba5077a12744ac8f4d0b66141c289890d171e0a4447388cd14c213d42918391017e0f8419b442794ca1ad41998e8b04ca01ac3708691002a465c3e981df096a010a117c0110e8e24345c78a5b0522245c462890f174a29940d085cd045e2e8438689c705960eac21485fc84a300443a389150f92243c5d288cd121a0d245338a5d12b229942fa85a71e9a1d9c1d39157084e16846f586e104a23d2c8a0834b09120052213c15714ca28cc52983bd12b216b400485131042352c3e88b8f064a190424d8a571d820f842138da30b6b15cc01345a794ca0d2435a85a7066503e629f867901f1169e6a5853b8dc2128629f86791c890d2652e901d146619bc0088747121e2e94466842514ce29744ac8a65146612847df8a5b0a3612741fc853b1e9a1d9c67485b3074e0f141cf802d026a0d24530453b8022299435a83330dc205ac00d81a10a76407a250c01114ca12847a685a90b4b167c6a545a38f620dcc0dc8d77085e046400a45a182ae18e460f829b0c91167e33c913120620144376825919b20bce179801489431ec453286b506661b8420ccd4b080714fc33c87288563004470f841d0fd9094e00884188437004425040ef84a60ac410d405381de014c10c80f308061a922cec6e102d50c76008831d17b21daa2cdc2b110f116663d883f910f212a417d8371182e091428c84a31e6d165e0278c09043a110c28f86aa883b0c0420e42b185f60ddc15843c1878207ac4b9445f80221b7422f457f8022391c7808793174a392482a800510fa17543c28ec10a0e1fd438c860b08ba3daa2bbc023229e0c0400e8a8a8ad704d41a4c96700d506a63d8887905f612a435a89670d9e162c0d483488aa329ec5808aff130a15420e8c3b112fe0fa442381d08aa3442c3f28aa4807b086429480f31dba374435286cf0079152e297884312fd028e3d586e9003e19e429f80a30e621ca448882ad182a1832095c011067a04ac51a45419532177c53740eb86ea03aa29ac529149103d61e580f4879b1ec437086790a7e336465c84ad05e601d41e681b717ce10bc267452b80222a7c5768333164514a63d882fb06e2146407940b5816a1132291c7990ba21b5c62c451b94ce29443cc89828a3306c4201844e81eb0fec22640db81ea0ff409d8014816f151c31a400f9e4a003c6cc80db016d145e82e86988a03049c2ca41d3840a09b40e944ff83c60c6a27dc53f043913de0f583b718d113c6637863883cf010c2f7402d8c361aec0f38638805700b4014802b18ca2562277cac11d4a254a276ca571d52254a0a0c345028235c47f980ed01e50a3630d862f051a2a3a26fc67b034d13761428ac089b743b41fe44d98ef20f7c5b344d782760f4c1fe4491898621a2144cf770cae301c2488288886f10dc77c843489ab0f4400a44d199c60052267c3d300291316831807487eb0f6c1d4830106362f0c42182e3171e0fd4396415d860605721eccaf72336300a091c75b02460f62259c88f156d124e18086fd0f3e20bc771853888d3026c00741d7871a075a21fc7510e321b5c34b43e591922a621eec5110757021c6c1439986fa002c035c06b0276162a1caca570baa0e621b5d1d314a905060a0836b160d0d7e1af8140868f37ac0448a5686773aac6d24339917a18fa193c00b1b920ff218bc7370e7a164a175cdfd209e2bca16ec1b907c90b561fc81b91f2a1f8c1f282f91e6a473212fd13121063e5212bc6b70c362c0446586391662) (q (ReplayFast.packedGroup 6 0x3e43e98114807f2bb41998747121e2e9443e868312f200fc56d85cd210a052201fc6b502aa41f2018c011005a00c45818a4d02f607a401f8c551e9a0ce439d85a9016311b4789810a807f2c0c5268383121e2e94466884503d200fc033c25d155100fe0088b03149a0e0c48788cd20da2bf437086b50d5612e45d289471c9226343c2854f107a24543e481e9084a38940008abb02aa3642000c0110706243c4668ba5128e39243c28581101214e443e8845049607a4763804b02ba0004085831b0dfa1d8c3454031805a00fc03380310cc219bc336839b12aa00dc2fa853f0162252451c83bb16c2249448f892b119e211c5f787c7171e21ec3e5829d0256202c41a814d1e1a045c02f81a50ae613720a6c28b03d63b6c7d98e55019207bc31e412b802228e414e86410ff623d4059918b0dc228f42a185d512a63b042b98f6717e20b2c36f83d5146e14444c780e58ace02b40724117802220d445485071e1a16bc0ce81450afa150c2ea858e81670a7419a80bf07c22db2058c59f0b523ecc64f82f9123e33645c786cf12a628f2018c0110c821d1c7a6890f0b5216ac5d28b23001a290451c859f23a100360088f4d0b5e1d1c48788cd1a8e16b45d28e490a72220c2a7883d1042141c2898b23121a2cb45c789150f9221f442281e918aa003490b87390eea3d5c5f085e90162175c0188c5880cf00fc0168989030e292c84082db0e8e0ce439c873b0c36187c30e890f08da042c466884510fa395c0a9811700ce2a9c19f85391106428466140678192061c3a3890d171e243c42e8a4b084a02cc03341178022139c270814e81670a2c08b8d8e80cf00440a989890a9e141c41988670c160f1c058805507261de4162826a807f00b435a812b007e0ccc033839b0dc2128401b406780221b0436186410e8e243c48689190f8e23345d2884510fa00145c787cb0f0a00ac2a785130a0e20f4406880300ce0eec14c8367053a0f842d585e90bae316428680b31e1a069471081270b2a150c51e40b3802207a462d831b03061cf42ca406780221b0c3608747121e2e943c285391106153c41e8821121a2cb45c789150f9221144668a39001a0cf4019403f802204ac0168989030e292c8408aa70e8e029c4878915121a245c48c837f119a211443e87c9171e23143e5829d0166019c0988039033e00fc2e6817c80cf2a9c4f180671e6502ce008805f09d213ac272863b18ca1ce430f861d0d16164c40380b10c51019e5538a4b030e1ad414586bb13c63b640fb8afb07aa07e463186e10cbe019c709403980221d1c4868b8f053a24643e5890f10fa21144668989007204c41dc8d0d18b60c6c31d80b3028e053439e8303062e10d42c7845707c2175c445413180220a744c487b90a0e02fc7ae83348073262401f80388257004435a802d0c8210940b787470262243c48a890d122e23345d288450f922e3c59688c50056055c36186c10f0a04ac2898033146a3d5c2f485050bae068452085ab0bfe15e40d1403380221b0c3a3890f174a1e14360854f107a0ba429c88831042144c35b890d165a2e3c48a87c9108a23340f4800d046e00cc7ab81fb0ec617a437e85d70e85055e0088747121e2334422802b121a2cb45c784250c82420453e82ff1eae055c7df8ae30f82173435c84e909d61d0c39c863a82df1ad41cd8155006d04c60088325084a1ad401686410e8e243c48a890d119a2e9442287c9171e00ac0b787850d6e1b0c36080050a9e14e4410883d10da23e4441800d034229042e68ba102622ed20d0c15523a100360f4921705d208dc106800d0002187c6ab804d0c7505be6c781578d6a429c0aac7b10cf2167c29f8dff1f65053e1d6858c820719e4741403f82aa055c191403983aa16da016c02d045a071c5338a5d007200fc75581030cda29544cf8a5704ce04d629f867b009e07c460484b708f601d420a80191dd222b2081c01114a6293c52e895914ca1d1c487890d240e23345d28b8f165a0ef45f887791772172436781c91e9a071448485a914a20ff409a822f183e07b431c403f8cf608b452e82fb056e00442128a4f14ba256453286410e8e243c48688cd174a2e3c596803f0eca1d9c2d481570206296c2d88cff04160a2c14d83b313ae18e45288a610e761b841418e8f02d601d43d2813508ce0f543538d4e820700445328747121e2e943b383a70eca24345968b8f119a29744ac86410bea1ec42d0873b1bd6186c7428e8f0dc20a0c3d284ad00ea0f5467b4039802200b40e38a4f14ce29744ac8a65029e294c75581a10cda2954183882714b60cdc4998931127221445f78ba510fa239c3e583bd00122424419883d14a2040c01c8764820719ec29f89490dc2450452b85430baa15cc50b804f1812096425b847f004211ec2b380d100ea03640814039802229942d789590b5a14e4283822d14c237ac01c80bf0db2176421b8a57068e05bc2a1830b061210c201cc0110d321a5c16084c300723a2219bc33b14cd0c1e52e866d14aa071c0a78eab005a19ec5338a650d6a0ccc31686e114ae02242b98b2b142e3c54745804f04b2267c00a853f12920ffa0d0ca670e8e24345c7833a829f00b433d822d038e293c5338a5d05f6053c0d082b78cda2954077896284a3352421e84a883430044212895914ca19043a38f4d121e06842d685af119a) (ReplayFast.packedGroup 6 0x420456480a705b60ce439d80b0814f004455381870e8e24345c78b2d005a029c48783a30d6a03ac8fb80c501a329f479982ff17e244f46df40c58d6a061c3a3890f119a420406280d081d71b8413284b51d163c54267846081a342040c38747121e233455c8ec7154e21144c491f715f618ec35c846d0aae032418f83050dfd03160c3806908da18ec29d91f680d319e429f89490206155c028810f03260342010c021001e00dc062803f00220e8c12887b10e4e01a47cb87ef123e0f545d840c58746045202fca7d05be14c41954021801e00b4010805f006d02ce35a859d0665017e0088a4315da0e8c3d8859f15620e6c71d824b121e2a2c5d2805f0ece0e9c2bd8a2703721fbc2178ea1099d017e35a805f066500860108036815b00440f1862f06261ef444b4021801e0084016405f82d63a2c38d83d301b5008600883a30bea167c1cd8747121e23345d28845005600840028e4900be327c3b38111128e4742047c56f1475017e35a83330dc205ac16740218746167c853400f805a00840078aef00be00dc5769067153e2b042a185d5011e1d1c0ad88df15da25e41168641093619d447180eb102e29d48a783df0f6e44540e587e0811f0044487890d174a2e3c2958ca521d1017e010800f1582237c07780298ae6289a007c011004200b400781ab109a2bf453f861b05fe00dc0148aa904aa249438287f0805300b44268a7f05fe06ac57e861b1596004458181ab0666436c2a182510b523d6a007c037015a00a43a3866d001e0084016805f155625a454b87270a8617541dd808f222a0f541ef81bb06ea334a047c3330c5a32943db81ba80bf00442fa80ad00521d1c3368661001e0084116802d0a7e03144a483bb02622c8c492891f1256233c4238b8f0f96053414e805f01663294370812b0d96259c7d984d9002219040478df7057e1e92047c64107aa0d641f0898f011e0eac4b580d3018e140c13f8407002902ce0088ac50baa15cc15280eb1455017e0088b23123e2e3c14e83bb124a211c1b4892b0f9621ec49388eb0c3602cc4058835022e3c3402f84bd034a2dac34f80ff0db21b5c78d801305ce041c6fb41318022003c01680290e8e19840568021018a0eec4a486b506661adc36186c10c663294370841705c604ac48f887110861e1421c836906360c8c29c830501fe1532095c0110c822e3c596829d02563b043d2833d14dd04ae32083d506b20f7c1f0801b16ce0eac1cf86ab0a06347c20840ad8052003c01080370e8e19b401f8069123e2e3c0568aab0e4e14c476040ad8f620bec254887904a21b3c376806516da06c4645406980221ec43b287670b520e9c12882970e4d00a60078021005a243c48687c7025600dc002887d108a2e940a4866d005225a454b8145077632941514029802219ec09883330d6e3294056802912ca01a44ae41498bea001443e8845174a2334015834d015a05246528aa306662d820a4c1450ade15020a2ca970bbe29b2056c0110cf639243c28b8f0a7e2524056813196460312056c64106661b04652854f0b0223e440480ad0baa1502056c0110eee0b2c66783e520f6021436f8543015a1434280412b801e008401b890f174a004417d87b1007e1d943b385a9074e0944085c24f0e4d00fe33d86b506661b847c5400f804200b40078aa7007e1d1c3368ab91b1e004433d8ac90baa15cc51780eb009e07c453e81030e4211ec06c801900e900fe4868ac911422e3c2a185d512a63b0436783d51e660864155834308fe3e7a007c021001e1d1c3368ab9006303bc89f400f804224345c7800f0cda2ae407788f709521b3c4a98ac8801f008480e8a7d005a042c01f8011121a2cb45c7833d1eae243c47388cd05fe26241168641006204547d9828b0d9647dc57d8639112e36cc0f185430dfa003c41785c304d2130434f411584a2429a085c021005a042c6c78011154e0454336862d15722b242a185d51a6a29f40759132822b2a9c3208747121e24344228b8f053a04ac08a8131159104562758114826324342a185d50d0e1d0a095c6bb09ee2bec6528a7c822b24643e5890d171e2a9c11681310772054421a8f0d1e660f8441a8ca5066a2bea085c6b5203a29f4018803f95c636b407788f680630bec33d87b110f23e2c3998ab90d9e1bb433687130e8e12345494021805a00c45768aef148600fc0858a9f20ce2d8449287c70e8e0e6c01b8aed153e2d8449287c70e8e198448f8b8f053a24ac3e5887b17de211c32085f50a7e252456085430baa15cc07280210b5a0ca425e874281cb01740f282e512ee0c8c21c8305034a3ed4067402180221d1c54f8aed12f2150c2ea8ec10ae644dc01085af04ee163c11981450871008600889530d9e17541658bf10a860a7457689790a26141c87087fd0166140c2888ae900420392085c10b0cc20e6c01b8aed0b3e16a47d98c9f05f2247c66c8b8f0d9e254c560410b80222bb47a685a90b562b6c2cf907c807f004457689790c821ad41998683007e19841cd8ac10a86175401b81550a7e2a7c8338115021613ac2728e3106a1045620b8a9f14860a2c0f282fd07ea3a2c545410b802217542a188650d8a1e142d788ed123e111c47a80850e8500fe57683330dc21ad452189790e8e092c48787c715162e9400d86ad0d5600fc54f8367053216a42d583d515b6))) (q (ReplayFast.packedGroup 6 0x44c416e83a31f663f6c2a182f908a237841b98a7e80730ccc6568fd1008a31544878955069a291a016c0110666003c7e88a6714be29845198f990f262de45c58c59027e243c48681ff03fa23345d288e7171e3f0c4918cf516d632241c087dc8043003c7e88a6521022c0c0108dd1005a1e4457a861914962b2401c884f11ae020c53e82ff00fd00e65648af50f2200e43cd8a4b131223344228b251bea13a43e082ff010629f201cc683149600e4427865114fa2b24041c56f0ae62ae45178059a30e44c412f8fb308021b2c17c8e32807326244668845164a37d46e28ca709d20ebc3dc402d960600843cd8dd10f2242040078a65005a2a4c57d8b0314962bd47e88ac900b2235c04090f123820fe401c4059952626244668845164a1ae43e082ff14fa0fe42b785731572097c517402d94963f440088afb16062bd45a78a7d217e2624564802d11ae24c404091c10ae6156c517877f07aa097a016c0110602186446688450c4e3604592870b194e151c35c83af0a7236ec3144021801e2bd430c8b032102292c5328fd10bea011416d890f122a243448c88cd108a1f2446d8b8f11421f2c01680110d062bd452590811bea13a430c8e9f08be29942fa8021154e01646658ac880b3160c47986c7076e0b9477d8edb01ca03f411e402194ca292c57a90811bea13a434180211526262421287c105fe29f41fc80110e7a2bd430c8e9f14962624564805923822ae47b5825a80b32b2417f8a7d0f6200e612f9132804326240108dc50f7100b60088af5119a37d4274861916063a7c22f8989217e020457d8c590ef23184636870b0302015440782bd00724782007c00f005a2bb411887930f422bbc0b98a9e805b003c0168059003e41ca02cc02d001e007c6e886e100b212a487381aa80b300b4007801f1ba21e4401580590f26428a02cc00f005a007c3c880a31ba100c62f1847c805b00dc018800f0f2200b433d8058805b003c01687a10062008c3c8847101622a8c5408083147102c623884450056017c057ca3d150a2b14041c97f17262cc202fc5430ade28ec55a8a830c36152a016c03123ee020c0088445001e1e4423882a909962b245958543005a225c882884f00be2c64053c1f917f5017e2388b2b0cf6092402f81f90119020e018800f0f22028c10090a68063003c3c890731ba200c43c98a67014e0bec057866d01062aea057c0a7109a29fc17f8afd2146004430d825115960e8c6ad8256814f00ac8514031814e003c6e8901d20e61e440578031157215ec517829703722eac17a809e815f21e485340a7801e374483987910147429c015c6790a7e167c0aa8fb305660ab439886ed036208ea007c0370056003c051907c80c300441808b9c805700dc0078061005619843d58058805717d40118747121e2334422800500560d3400f8471151d018600780231b1e007c57d91f7088a11c45498ac90a8614bc48687470cda028c55c402d8f561ba420190a680430ebc425400f806e0044010898d15de2c0c007802d0bea0e8c0308abb0cda1d1c48788cd174a00141a68e49152a2bf407581ab0d6a29343b3810f1e99018600780211596018409a8e9c80c3003c1d1802115de2c0c0168a4d0b3e2aa405882808043003c01080a700c22c14576906720fa03cc0684061814e00840078061015e00da074c7291aaa1aaa069c1d70dc2091c0ef801b1e2a0f5c1fe80d30bd6031a057c67b005a0e8c07f84d70dda03cc08180af01d6259c0748466815f0ccc00881bb0e4e0bfc07b90c907762c8c648894d124a247c0578851171e00441ef8bf10ef22ee40bf855d0c8d03ce1d184d70dda19ec09a853f01e60f4400a821705e21cb4081837b1832441207fc5f50cf600b48ab80d101fe32943708359091617241e983d1222a0b4400a40ff80220ccc3b38925123e24ac3e38b8f0f961d1c3368a83152e45dc55a8f1b102a30a48118bb90db203fc23240d18cf604d429f80d106b203cc2e483d307a2445400a86b51ffe0cca079c3a309b6183a068c53f0746086407983d3030901866c7802d001e0084053822d00c20e8c26b86ed022a2ae43368747121e24345c78b2d00222a9c3208ac91dba03446658a7d1e66186c19e87a4822b04d489f41038746135c079406180222a9c4c48a93226a0c041d482b9185211d45dc81290a12094c21a82bf102620d4173805d00c20a546f9817081a300445538ac91dba0342053c0110042003c0168641014e25e45768a43153e045459189251256211c3e387cb0e8e19841cd8117025629d401b80f9874614fc4a48069020603e2095c3df039d03e61d180f900d1045e54f8a8b226e14241198b36822b2bb408b87b30229045e57683330d6a290c1d1853b01d60e6c1258a8a822b1ad419986e10d5a1aac06286791aaa0d540d340c58d5a12b439582cd05f9029e0078021006e17d401680a701620454337839b147228f406283bb146a0f7c7788c90822b00443a38f4d121e23345d28d4716c239243b38a39021f251c08840c5874619e429f894900d20314081c6e11c363ddc29d8555043e301c0218966818b11b406280f9864e04ec09e86ed129d031600891570ece249448f88cf108e1f1c5c784f5050e0a148c5828d147228dc297855908e902c61d186b506661b8407586ad01f20e6c10882ce814f0e8c01681871496) (q (ReplayFast.packedGroup 6 0x429f8af71ba22b0c12085d5009e08741ec81771ac617145a640818022003c52f8aa1077625f42fa8ba5000a30dc7248b611d0e2a3457886b50d8216a4040864909ae050c2c581de8103003c52f8aa112fa2b0c0088ba51c922d8436087850b021fe4404800911f214e428988450776343461b800510fa17542a18897060a05740408633064615cc067408180221d1c62c890d010a2e3c093815f097e1652035c08f0102198c035800105f61ec4010800f16f2243c0d488cd17d6028c1d180d1000a02c48ec40d18cc62de40d48d4a8147004433186190f262de448788cd174a02f44868b8f122a236c74f88a1165a028c068878500661fd40b685d91eae162c3bd83d501ad03ae84387950a7a09fc5ad40d785f61ec45428a6f06e2102c2a9844e81a3028c3318b7903522944041836a817b00443618767053618e2051c0110cc62de44868b8f122a236c487879301460ed47b140a380222e943c983b30cc6186474f90550fea19547684081800200840078af70f260204051890e8163135c2b5858b07fa002c30383d106fa1a52051c021001e2bdc3c98a5f00d60004051810903520202051c005151a020c51487930e8e06a415a40838f62020a035c02100d61e4c047c001159615cc2b78a310b362aea041c29705ba3f6a03bc53f095221e42cd829f0aae149c7348eff093101ae00880210666003c65685f500d6198c7a68747121e245448688cd174a236c5c788a117d62dd460f87670536044403b8a67069a2bf203bc0110cc63a7c2768033069a2b12035c01100020bec010800f12fa297c57b8af115860204487890d00ee2e3c2ea82cb00d5020600787470212166c120407780220ccc2fa8ba511ce0d3472481db19ea1984084811119b2138c3678b6a80d732b42a1806b121e24c43a389530cc204243678cd880d700441998ba511ce001472388971c92076c3c283050b5a020a010c0211ba20004016cac90ae615bc517859b157100860078af50c32198c5818a65000208b43a38915121a236c5c7845f004200b455386830cc61d1c4878845119a29944c480771592004430c86630e8e24345c7891511b63a7c22f8ccb00d501de30c866313120c0c0f18013067e0c6c5ba863b02a60a4a035c0110cc61d1c4868b2d122a236c4878619057a33141c382ff01ae225a016c22d15ea198c30c8747121a2e3c581891511b6117c0108ac915ea198c3a3890d171e00b41d190e500cf12a4818858a805b2b24760895307aa1b3c7cb84a90e4d00860088af516061d1c4868b8f122a236c4878989217e2bec0408c590ef2060435f88911592004474f85c3103e239c4a98203057900060078fd1004200b405180010f2237443c98af7149a186403388d7159615bc2b98abb146214fc8c391311f661b2c18c86cf0b1631840ca825f14fd019e0088793149a07a457b8dd10f222334422887d000a2c946e78df5152a1ad43ae875f0d8201dc18d8c5b0e7a0bfc181830514fe0d3c3f48ecf0b9228c48c38ca105a90006051802d0042003c7e88045121e23345d28845000229340f48067008a243c4668af7149a2c9435a8fd1000a2a545f589150f92109403b806b159501de1d180b109ae1a04006406b802223340f48df50c322e944a38e490a861e1444b85130a7205743e8883708de16d471240018042028c016800f008a243c5d28fd1119a2fac48c87cb121a22845c7891511b6000403b80110c323a7c22f806b00222e947248a3d1472332c74387f50b0e00d4176406b800a21145d288cd03d22c9412e86b515022a6401983a309ae01ac1fe91b309a901de5508a4500ee3a1a006c7b10b161ca4395853705e500060088fd1008a243c4668beb121a22845c7891511b61f24002800d0c323a7c0008a37147a00cc058808e80030044022890f1fa224543e4890d171e23345f5800d20aa186446d8e9f0f6210940028ba50d0607a459286b501e62a1405e868115563b1c00083a301d5000600881e91c921e142838513079e20dc26380011c4902f600888cd03d237d482a8ba51c92001443e849b01a21e1410d85070a72176444388830ef602f46f281790dfa1652079c90f119a2c9435a87b11fa22fac48688a1171e245446d800500660e8c0688681059e03ae26b806b0b160ff439583d105e5034605882ce8067004430c8543112e0c142bf400d884a00145228a8d03d2485c00680b103810036019800c814700b4010800f1fa22e1452f80a301a2295a072c01116f224345c7879304e2141c1df8f6281a300445288a670f262de448a88db121a2e3c74f8f011466243c4668dcf12b203445298ccb0fea050c1df920712ce271c1ea85a90b5e01ac1cc8e5d00e903464868b8f121e030c0088a5112b202c47608543112e034452782e1199a0c2c18486bc81a30f543d8825f04cd02c63d883a309ae2ffc6a483d11b420052051c37f0042003c52f8a331fa2299c5bc890f119a373c48c87cb121a2e3c82a8ba50f2625642fa8a570146294c8be9157072a0f6c507864881472de44868793018628cc5968651149e2e3c13387b1230e097c2e483d5012501fe00885430a8a151c1d1863517fe1a345ef402d8042003c7e885f5195a0ccc01680390f2237443c98afd149a2cc44698b97116a2a5403f8aca8107004428380c11056132203fc0110ade15cc55d8a310372) (ReplayFast.packedGroup 6 0x4467f40f780223332079c011179903ae0088be281cf00445f840e580221dda06bc0110ef10346008858e817b004434f40b980221632058c0110efd02be008877a815300443b240a380221a62050c0110d2d02760088766810f00443b5408598e6301430c849d19460db42d4854f0a2620cc04285c90ba2174c20785e90972456c5b582c71d5a23a2042c0110d1e3fac49882c1233101760088619060200141d8846b123a235c49889731d3e310422f8e9903c61972013c0110b9a2e3c3bd887b0d821b0c2d58063005222542f48cff02f2009c0c8402f8022160440485390b9a186401788c111ae24c474f845f0ef60c3c5d185e8805f00444418619119a00bc5c68897009a3d6437e402f90fa2114466802f062a0c4c6f28c64801f004430c8a6315fe26145488301000a0ec446b89311d3e117c74c85c3010e17a43fb8833001e01743b384d312e6249448f8e390fe22e047d4814707e5017600883b106021b0c014836d0b66247c8568bdb1702051c63f400f80222bfc5318a910762261400780290ece134c4b98925019607ac467833080531b0c2af400f80220ec418085b3019a42b2000c011001e000452e8aed0052111400f8577195a0ccc02e8a9f0f422c8c49290850fe101760008029003e003c656857700221114576801f06662b042a187f1124a01743d6856f1562056c15781b905ba461c09686cc80bb2bb456d823119d100a6008800f00022b9c52e8aed15de1e4c01b802900ba3a946568ae9066614ac493891f11d62e3c34b84ef0d1e12e41d1823e80bb00440008ac1005200dc5768aef0f26003c573805d1146243c4988b7901ce47b40ad853f1812013c10e847f012e149428f806b0baa150c8748567037e036400c406b8746103a02ec68300022b040148a9f006e17d45768aef0f26003c5738a5d174a2d8435a805d16f2039c33091ed02b614fc2cb405d80222e941a88b6109d61e4c4868919171e1f2c7668ccb051e17a42c388a710161b1402e8efb0ae60692014c00115da2bbc3c98a5d12f2003c014806b1d4a32b457484ef00be24c2035c03700022bbc0078ae715da02145bc806b121d02167e891ed010321e47f4806680d700440008aed00522b042a18aef0baa00dc3c9800f15ce25e45bc8c59121a1b6c5c78ec10ade2ac40d48a4300d629d48a78ccd06ae225a035c3d50f62097c0ad405f80220ccc5d288e70f0a076c59486970b5a14e4261858502ba225a023c7b101d500a601b8001001e2b9c52e8ac1008e3f448f6859b0051011e00883a30f622bb4577879316f2243c48a800511b62a2c0228ea50876085462c40458ad600e4211800a807300842b58fdb073d00ce010856b239900b617f86190a72153c37e883303c6074a013c0110a9216ac263859080430fdc3648398801300442d58190800300dc00780010046008430c86630bea007c013802d06660024008801f0c32198c01184450066007401c890f0e8e1e8454c90c914d6150c257853f0cfe0bfc715804f1e0900e600886190cc623345d28b750072225c2a18a9923d62b1201cc01105fe0c4c53587a10ecd00ce00886190cc6455c019890f0e8e1e8454c90c91502150c2b9853f0cfe0c047158a1d043a11b4252403380222e9400287670f422a02004c011003e0ccc22280390f42260451c8b3111a62e5c45a8a81013a29ac0048a98805b009c000800f0046008401687ab159215bc2b98ab9145e14fc33f804f1a46110c398891105ee306a016c4451ab200445258aa70046011c2388a92804f00040078023004e00b4124872703720ddc7cb80b91416244429b8f88805b007c1998021003e00b423880ae805b11c40088573088a150c00f86190cc6017c0168a3714363784050837314d100b6008861906020ec43f8891d124a285413e876a804f00b40008425001e008c01086630ede17d452590810066209448780450f4e24fc4a087d7107e2b24212856f0ae62ae40138a2f1c4a44c41458fb28067292c3d58021119a2c9435a82af214d00860088af50bea007c3d5833300422a841978b23007224943e387470cc2042429f8d231222306c30a82f7181e00540d7824080430bbc01082491f2e475c55940218022109400f8af115ea0ccc65684451fa2291459888d3172e22d4546809d158629dc004c5431bc100060088021000217d4007806b1ba2020433186190e8e243c4668ba5108a2fac05e803314ce2aa4002825516460d9c54a86c10b5200242b5864909ae0ff467c858b07a229fc2058014801300443318747121e2e9459186c10c32233405e822d0f0a002429c8821010a2b2a047c58b0815021600886630e8e245446d890f0c32150c723889705fe05742428cc505920822019c0110cc61d1c4868b8f121e08b42fa8033074602145298005069a2a0455184d70ad60ff42e483d10ef606cc00a40858022198c3a3890d171e245446d845f121e415430c88cd174a02f448c87cb010a05d41f19207015210da042c0110cc6186474f845f0436021c1df883d1062271a019c0110cc61d1c4868b8f122a236c30c8e9f08be243c82a88cd174a02f445080e514a600cc54c408180d637440108001001e297c57b808110e6243c3a38661021202141d1853f1542090410e83d10836183c8cd819720450216007806b1ba2008457b8081121e1d1c08486611262)))) (q (q (ReplayFast.packedGroup 6 0x457f90bd154a41cc5808ae114c62bac013806300022bac5809073001e1ecc02b80270cc22bfc85e8aa515c2298c4c281830b962b1c073847502d6039453d8a910d9e01f40988925124e247c49588cf108e2fbc47587cb01362be470f86d7017e17a42e1887f105a1ffc0568a4903d219c431e831b1bca1cf4181830502ba02f45b98455125e3862056c66117a1026e07286cf015e0f54320868302ae3ddc0598020804f2bfc85e8aa515c2298c4c28af30cce009c49989311272211c5d287cb026a12741b6809d0026160431988370ff20c6c1918f0d060a2272013caf30cce292430c8aff217a2a945708a63130a061c0c185cb158e039c23a80af02d603940138a7b15220f543678dfd0c8604c44c7840b124a247c5f7887b004216ac2a181a3022a159c05d856d02c10086010856b0fa639741cf807502d2036c005838d072e079a02bc00f0f66000457f90bd154a41cc5808ae114c62bac4c285cb158e015c579809b00c724c45d28005116202741b38a9115f21ad42d580d300c5026e5798ac70b961ecc552907316022b8457f891b01e611d436783d522162a4403e81751492334c1ba89a680fb1ad48dc8063194a19e406240578c32015c4998931127223645d287cb090e004c15085e907c21b7404d8fb080af18640c3818301ce05ac013807d0b8605d40988973106a249449581eb03c60b9c46c87cb070e10e424286bd00ae05742a385b10291018e3708e8b0d5603a46aa84de80731f7434740278d821b0c35a8183030e40a4072807d00ae17a4367850700260b5c495852d0f961472009c135093a0db4289400f801e000456385cb20e62c045708a6315d62bfc4c280270c8200bc548808500ba2be470f8013126624c44678847174a239c4588135093a0db41d380630b02141c44287f9015a18f401c8a7b05fe03fc07e831e80732bac80e83f914920e7433882611bca02f2009c00115fe2b8458090730b962b1c531800f004e19040178a91010a017470f8af915d6261411a816b01ca1b3c36b80b7124a211c01c8a7b05fe03dc08a81c50b8615142a387f30c52078c009831b078603f62b683f280732a44330842515d60c9480e880f149205b43388071007102de58090730b9603943678aff15c22b1c320802f1522298c042805d15f219845758985096205b407b8a7b203a01c4524867100730a2455b4027958e172c8398b0115c22bac57f898515e61864332802723722be46fe901118e224cc49885b10b66233c5d288e7116204d45b5850700c602b4442909c804f03f454886671492199430c8ac70b9641cc5808ae115fe26140e386c30d8218cc01389331262211c4288ba506da16043fc80b714f60bfc07f831f0a860fcc6f78038816f02dc55b4027884a02bc1ea802700720db41e185b30a86247c0c8818081fb199c5248665156e41cc5808aff028a29ec05bc0a5134d003e0008ac70b9641cc5808ae114c62bac57f8985001e19040178a91010a017457c8e1f0116249448f88cf171e275c836816b01ca078c52486d7203a29ec17f80f7021217a42a280b681172bac5318aff158e1904042805d15f2301470f8985116212741b68507011624cc49888cf13ae078c18987bd01fd022e57f8aeb093a298c5638641010a017457c8c05130a0db428383cf19d222c41d38e1f046a039407e83d5096229ec0b6901d203e01c4524839d027a41b4130845311962d94045405d8d06017448f8b8f015e0f5401c80b38b56150c0df408595fe1ad48dc80b30dc216ac2a1801b0d5612e405c887d108224c449480af06a60f541d3839e805f41cc5808a6315fe000c7df901d14f5003e5318aff130a2bcc30c800f06fe00bc0e38af91bfa40444988ba50109071e1bf842500ba247c5c780af07aa00e42d585430292064617f819080bb3c7467485a9008900be1bf8619084a2bfc4c291b9005e247c5c780af07aa009c01c85b30a86064417f8108805f2bfc36086c30d6e46e41bf8619130a0db4283882b005e29ec17f81b104da01744998931022a1ef40f1848e80bb061c07b8586805f0db401486c10d860dfc01985ab0ad200bc1a940278d6e0dfc21280390ad2009a007ca6315fe2a4400786b70da201720e2c0bf0b0e0fbc06b40fd81fa12c407280d70ba20b0a0a2c005109e11ac3228f24804f00a42e685ab0d821b0c0c3816b061e009c2f488bf028907064618933030e05ac18785e9028b05142ff41bf90f61d0c0bc80d08377233c61f86390c6e14e40f1846f0dfa057408a41b394f607e479240118022145a0d8c011040d06ae0088492833700440cd41a98022129a0d2c0110999068e0088be48117004404540e38022038a0d0c011041d067e008878480fb004403e4091802202420cec011071d04ce0088132832300440c841958022216a0c9c0111d3d061e0088f18830b0044300418380220a420c0c01117b505fe008850e82fb00443f4417b802237820bac01117b905c60088e6e82df00447ba416b80220b2a0afc0112159056e008911882af004483d4153802243620a8c01122b9053e0088f6a829300447ad414780221c620a2c01102e904fe0088ecc82770044725413580223922098c011164504b60088e2a82570044240412980222ee2093c0110fd5045e0088810822b00443f8410f80221cfa084c0110fd903fe008889681fb) (q (ReplayFast.packedGroup 6 0x2b1c01d8af923720e8c3c88a6315d62bfc5798dfd00a629240f48b251196234c46a8b65172e0bac6258c9302b62dec55b847f14f609845488d4917fe181423d8fdb2175014e01d8001001e0e8c3c880491522020c393804d874635245ff887900ee06dc1e8847b00ea0fec8e4404985f600045798ac715f2003c5318aeb15fe001442788d705d6310455b81f9226219fc2518a2d004e45e453d403b801e0e8c3c8800114c62bac57f804508f22b1c548802515e61b841e6803b009229244bf884911a2372c236872705ba1fbc2ab83d301aa00544b384c480931b840008aff14c60014427800f05f619ec80e8fd5095a29ec8bc804880770f34370847915d62bfc35a803f0d5a1aac52482611c5a25fc4218b8104523ea41f4811d14f60ff41e9844a804b000457f8a631522001446b83b106022b1c3c8800f15d61864012891d14920bec033803b156e1b2c241864f03f2009c2b88049945a093c04f8f96804b0004575861915fe298c548800511ae2b1c2438825060210944c286b50d8200ec52481e912fe0094424884311a22e040848df50a8a151c0248053110218d402681fd1885014e57f8a6315220ec434685e9023e054a024c97f10862e040f486c10d86001441280290caa141c41b82290f7a0ba471b403b80022bac30c8aff14c6001446b8ac7090e223442783010f22003c4c282fb00ce2adc241904f0c9e1b3c3b881f9210e14b40138a7b1b3215c43df80d9145a11bc6058049093d009e17d837108023e5403c8341089214640788fba800700045808ac7004e00045318985001e17d45758aff15f20d34498884f23720f0470f803b0baa150c760895302d61b3c6fe86d700062a4402b8a4903d241b44b9802d11960f0c181830510f603040a3403b801e1ec40008a63130a17d45758aff15f20d3449888d7109e20948dc83c11c3e10941d1803b00a62a4426b86ed00ae29240f4906d12e6232c46883a716ca249c651811109c6028405e86d90dae098485d8a7b02f603dc2a285470f6a38dc4344057801e1ec40008a6301060bec33d901d1faa28b427c8a7b0d9a344c7ed82a707aa3a5429940538f62298c57f830107623c5c0018973124a247c2e481e9022a2ffc524856300a629ea01dcaf915e60bac3478215156d009e0008027160100b66ef8126804f1a0c0008ac7001e298c5758aff0f62009c32086e1007617540168003152245047d98055149200ac6508ab700ae29ec03e85ad08e6268c054407d8a8605ec17f8aff03d225cc1e183c1130a141c3ba80e100fa232c421830d1b9501f62a185d5171e22844a9816b01ee0f742b340558dc21ec417d867b1faa1cc407a89668007298c57f83b10006445453d80550a6900b637087b115d62bfc4c286b5007e05545248ca1005a2a4474591411e2a1aac3ca8fb31c5a015c111865b0e4a10ca02bc7b100f900ee007800114c62bac57f83cd008a2a4400283b1109e00ec4b981dd03d2292433d901d0366023201dc6e115d62bfc35a803f0d5a2924130897f00aa210c5c08228804f003c3d8868300022b1c5318aeb15fe2bcc30c803b00ae2a4402285d50a86009c2d680a9065224942709078804f0004563800f15d6298c34187b115e600ec02b8a91008a150c57f83c10c3210944c28027149207a4592817b12e6232c1e18b8f11aa228408485391d8204fc22f815d101e12140a7402780022b1c0078aeb14c61a0c3d88af30076015c548804515fe0f044c2808305f6018c5168967028606dc1e5802708a20dc453d40458746011202bcaff078218644c28301000a0ec478b88d7126225cc492891f090e117c0f188cf022a2e0403f86370a8a151c55b84730c5220bc3b98150807700045758af30c321a0c5638425001e298c57f86b50d861b0401d85d50a86015c05b8063149207a4059811701fe05fc0c0884114f60e9c0c680d0816729240f48ac70a86175457f898505fe0c0c1828a7b07f202d4059815d0a720f0c0cf8925123e211c775887b02fa316a05ac7b11f660be41e480b480c7018c00740b7958e150c57f86c10d861ad45798619084a26142d487630b5e14e40318a4903d2037c53d80b302ba31e408740b38f62114c00b809b994201f616a8726802f1ec45ff853f1a9240c48988d3d036e162c028801721d5018e04188790e4d015e2a185d50c32298c57f89851522015c1808d950b5e022436d86548077000457f8aeb0d821b0c30c800f0bea298c1d1804515220c0400288d71262121c22f8063149207a44bf80550a2a210c049803b02121584327406380022bac57f8a63001e0e8c0228a91000a235c498845f0c32121c1d883010d821b0c35a85f505f621e455b904f09061b3c32784b5210e14f423e803b1e26057a01dcaff14c62a441d88301130a1924706814b10862e040848fa902a615142a381cd07da21a2016c1e9000a145402a8825126216bc04980d7025200a42ec8dd90bd1009e28381b105fe186401d802d109e235c013405794c62bfc4c28a9122120c0428a8925123e078c08a8b810a9206aa01dc10f024e03fc42a88db004f24c406e81930b0d003e0008a63001e009c00f841d1c3e46e401d8ae115fe11142d58ac70a86045c1588841123e068c043811d074e0ec41cf8220804f00045708aff001e11142d58a63003e46e470f841d01c5003e02b800f0f66) (ReplayFast.packedGroup 6 0x1f8446788510cf6078c0d6802923722be470f8637069a1edc439845908d100a64c28aff04f609ca00dc0170002261457f8aeb14c62c040018aa5217a37440058a91001e00a452481750d6a46e437086ab2282006c29d89d31f66155c06487d318b60f5413a40298002003c001898515fe2bac5318b01154a42f46e8800b1522005c56385f5194a46e457c8e1f026225cc1a68925124e247c0f188731262211c475887b04a600f45168fb9020617542a18ec112a605ac36b8491087d005e0008003154a2c045318aeb15fe26145798619158e005c53d910b05fe01b414c854510a2236424387be802f000458080031ba2261457f8aeb14c62a9485e800b002e2b1c57986191522003c00885d50a8600d4028804f149207a40ba8185020a1b0401c85af005214e419087f7126624e442388d9022a1f2c62d8487060a033c0cc85e880a32a445808aff0b523ecc1a98c770d9609e4492891f0d9e1b6c36e86af022a2e3c43d84b9060a051c057404f80022b1c007898515fe2bac5318aa5217a002c5488017002217545798619009e0144024872680a304c488a892507aa233c62681ef0c6d012629f80110d6a012404b840d080e31342ab847708f610447778137018d012633f853f0d6a3ffc361822d0b16005402486ab02861484014860f106e0c840cb8d9b1e19013e0078001130a2bfc5758a63154a42f40058a91002e0044579861900762adc02586b512ce04c41e0814303762492025c04b081a03b40d790210fa6063c00d87110c1d012e2c5808f002a1aac02489d31abd01268a08408807714fc33f804f043a05dc6b18b4c806b0004563800f130a2bfc5758a631602000c55290bd1ba2002c54880170022150c2ea8af3003229240f48175020a1b0401c85a9006900e61a98181124a247c1818305108e3bac43d817d064500d60008aeb000637445318aff154a003c4c28b01217a002c5488017003229240ba86b5006a1c9c29f8bff1ca6185c0ac818919c6162c0d34035802200d434080390b16031201ac53f17fe185c0d7858b08261cbc04c852103e60bf200ccac700222c042ea8dd115fe42f400c85a91f6631dc3658279190d006656380110baa2bfc85e80190e4e14fc33f8bff1ca6185c0ac816303120e7c2c583d50e521ad488a4019803200e404780348073103407681af204218440c787d2806b162c00a85370c2e18340da852112f5006629f8c0917fe149410e40118746004200bc00115e62bfc85e8aa5001e17d45318aeb130a46e457c8dfd03160f044b9834d16d204bc0f1887311ae24c421080388023135c2b5847909a1002e180800507b621cc49880931bee035c3f0825310260afc0f481eb0069000e0008b01001e298c57580030f22002c0088ac70a86005c548803b14f601240158ca10e4e06e416e80191fb601bc17c8073089a32bc1fd86ed0a6e1e5439886b512ce387c0d040199f6606e416e8fdb00ea0064824838880930bfc548854315d62bfc01f805501062be470f8a2d032a00b4093877107e207ac0f188eb0146041c2608b6a8077000458080030f22002c00880171522003c294802b0e4e00c61fc81b905ba0dcc895401780022b1c2a185d5001e298c5758aff130a0014427801714f645e46cc8a2d01b2038416e8025149200ac0188ca103a21dd400c85ad0b5e01d41458506804b000457f8a63000a213c8bc8a2d001e03bc02b401780022bfc531800f15d614a4524802b0062328470f8c210e4e06e416e87e306e6035408c8d7712ce01d4828801480230004580800300161e44212800f14c62bac57f898515e6186400b91b915f237f40088a4903d241b446588d3171e23545b2887b172e324c81e8c6d0486056c0508b7b14f6130c54883f9158e17542a182eb016200b455b880f02ba097c0bc882f145a03445b9876109e20404191401180022c0400b8dfd15f246e45758af30006002c3c8800f14c62b1c2ea854300222a44012808314f628b42b88ab70cfe1662008c001158e150c2ea8dfd15f246e45758af30c32298c4c28301009205c400885a9108212aa012c2ff0c3200b40b78011024e07ac0f183f1020e23ac121401780022bac57986191602000c0058aff0f2210940078a63004a2924563854300622a4401d8a7b07f2012c00b8b550169012e57f861914922b1c2a1803101362a4201dc61901be1d7c0bd40178a7e3524818913117fe06dc02884130a4a259c65b801680630c044bf8b97021d00960008af31602000c00780250106018c4b385c500ce1c9a012c00b00022b1c2a185d50d062bac30c800f14c62bfc4c28a91060200141d881710212045446b88411196247c421885f090e2dec0f581e3004a16a47d9808701a202e436586c1024204943cf845d10f2066c28382c903b22ada012c791001e019c01285370865002e3c8800f0002298c5758aff074600ec57c805300ee292401581e920da2adc65088d310522e5c5bd8a9109ae002c53d82ff063e032439381b905ba044c018855680170e8c26b83f90b4601c4516804b047207e41a18ee1074a002c8e682d30a7a13cc16c40778002003c56383a314c60bec33d901d04a229ec02b8a9109ae1bb476184f90e621b3429b82a707f63a5400a405785fe19ec17d8aff000a0fa4427832b065a2d240fc80d9145a023416e824f1c9a3ff2029c001001e))) (q (ReplayFast.packedGroup 6 0xc041d8800d094616a41d182450a8617541ea8378801b00041a287b1000e0bec28c801a8013003c53180010012388c5248dd1158e2bcc580898515fe000c2fa800715d6008455b8665001a2be4175834d11ad00360078af3158e0004003800314c600247118a4900422adc2418aeb0cca186457f90bd154a37445808325001a2a4400c80110a861754028812b00961ad45b081a9222a249446b83e107c604ec32e8bd4801b18641ed8301000a116c04488d70b9217742ed83a300d60e1c4e9838d03860782004c003037200243d8800f158e2c045318aff0002001c1a28aeb00622a4400288d71262004c55b8ca10d020bac08c811b001a03544b340138f62097c8c3801307aa17246fe80b0801f005c0078962802f000400b8d71001e295c00180070186008627d867f02ee171401d401780061ec40078a5714ce005c2e485d507461fba00bc00f14ba00040018a6714ca1e4c52b80070ade295489880130b523aa469740138f620162007c00300020d941b1835f001228a4518800106ca0d8c1af8009145e1e4c51087b1000e289c30c86630026003c6e085c90baa0e8c5ff401386ca254451783450f620d8c17d85190bea059c1a681a907f228ac35a858b008d003e4988dc106de0392004c7b105f600040038f97052e06e420085370aca185c03290868007269c01b8af3211a2bac2e58ac715c22c04531898515fe41cc00080070936000c7118aa5217a2924113805b08b62a440048af920ee4042004c00912622e941b385a90b56036a004c6190002001c0c19029015e03ac0ab85e90b860f542158021002616ac2a18925123e24a408a887b118a057405c85ff097604ca001c49b15d618645708b0114c6261457f90730002001c05281651306199c54880031fda2be40d483848007109430c83250066071c2d5854300121b04361891f06da004c1a981c106220452000c00115d6298c57f800f0006007c70f91b9002e2a94012847115220014427802714920804259402788e22a4455287ab099629ec0538cba804b000457f8017217a000c00f91b91c3e2be4531841d001e1eac2228aeb130a2bcc0128a49004e19843328ab70a7e348c488860d0c2a306c2d4828b05ee1cc460786cf002a00f40d78a2c804f0004001800f004e11c4548402780022bfc00b90bd0006007c8dc8e1f15f2298c20e844515d62b1c2a182b1025a07d448f846d0192155c2d48086802f0004001800f002e05cc5794017884a0004001801f2372387c57c8a63083a003c222876f15d6261457f85f5004a29241248d7f002e2adc53d87a90cca24ec49e80271522020c39340278762001442788d7083e40942c383e7033a0cac10286fc804b007c20e844503d2199c5a1802c802f0004001801f2372003c3d58aff04920bec00b8925013a0e9c08540178002000c00f8a631c3e1074222800b96860452001c00300022c040078a6315d62bfc00b864100161e446e88027045a40740128a7b15220bfc02a808315f2387c03b8ac7145a150c0ca81270ee20fc41f788eb0ae22dac33b84c10b0e2382005c017000619840008b01001e298c5758aff130a00d455290bd00162a440148039158e29240f48671156e03e42ea803f2372387c0988925123e233c4238b8f10f618f462d807b04ed00fe29f89490dc2386c7bb91410a76087c6038fb312ce01a42aa80428053261457f8b01154a29ec88582ff00520a648dc8e1f022a324427e9114807300044c28aff15d6298c01a8aa5217a002c548800f194a040c8dc8ac70262175448f8b8f01ca1b3c0564035801e00045318aeb15fe1ec4013803f203a29ec17f8025152201540418e1f00ee038c2d482510e4d0096000901d14f6003c3d88025158d009e3d88a49005619c455b4017800619840008b01001e298c5758aff130a2bcc30c86650cce2adc52480170f22374425488790b361b3c35a8a2d004e29ec17f80351522020457c804d1c1e00e42d48fb3051600f41e18ac70baa150c0ca811507e20fbc4578819017100f6043831d124a249c06580cd108e23ac18d844116d500e617d853f0c1a128c209403594c60bfc57f800507d2213c5a48ac6804f003c43c86b509521b3c17d800115d618645318aff06e2166428c8a910b160c0400283b115f224c401385a9074609142c483d50161009e00784a906e20bec28c84a300373cdc013401780022bcc0018b0114c62bac57f8985002e29ec17f801b154a442c13987e10c8a18cc06b8bf50261006e0008aff14c62c040018af3002e29ec0a28a9105fe003c5758665156e199c5248619130a1ec425486cf00362be4026805f1262254c563401b90f21ad457f804500ce16a40714017801e00040018aeb15e6199455b8667149219845808a6315fe005c5488599154a42f400d91b915f237f4097813116d2249448f892b119e211c5c787cb029a094c0728ecb0a16041c18184fe80372bfc85e8aa514c62c04524801715222bcc30c898500222b1c2a185d500a200ec516804902624454492891f12560f841f188cf108e2fbc09d8b8f0f9609c40a68fb9106a1af478680fb0acd005e29f8aff130a00141d8893100162a943d884a910f20dc436780e501ae17241ea82450c19000e0018dd100022bfc85e8aa51602003c2fa8a6315d6261400b8641003629ec885855105fe09cc02082991492) (q (ReplayFast.packedGroup 4 0xac16e8ca10236046406a86ed002a01d429b82f90632185c0328db0800b000c3208001000e001401b8095154a42f4888821314c60d6c1ae86e10dd21bb45248f29145a46e458086a507aa125a002c001000e000c00286e90575001601b8b0120e600040018007203a05945318361145a2b8457f8641068a2bac6e681e9005e2a441378fd71ff62b1c375821f23c6021424a805d0cae2be433089d71636022a001c001000e000c222801f00460074004800b012a0d7c1158e23154a42f44c2841d15f246e45488a4906ba18840028a2d11ae04e455b8ac70906150c2978115024e232c48f885f11d204c40438123085a16bc0d2806115d6098c36a869308de118a005c009000600046bf80068013000c011801f088a00046568009006e02548888091083a002c49240098002001c001801f003a008c22283450f5a10140048aff15e62b848dc8a9115d616ac1d88087124a233c5928a4905f63abc227904702c6043400681bd181900260018001000e10143d6801f003a008c1a2836305f63abc823810d00120fac006c2fb0f5a09340558e330bdd002600080070006008c1b18365014a26bc51240038006003c0048af316022bac30c872714c60004516835d154a1ec41b08a4905f62b1c4c28aff000e0d1404084a910f219fc2cc8af9044a) (ReplayFast.packedGroup 2 0x400380030c82001404a800914c62a941098e2306ba1b3c37086e90dda29247948a2d23722c04352840d1d622a42004c001000a001c0a08002800b00140018001000e14a40b2800923aa0e2c53140098002001c00180050a521ec41a281b91aee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h106 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z4003,Z907,Z907⟩,Z1565,Z2464⟩,⟨⟨(R u7 Z294 7),Z3633,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,Z4077,Z1048,Z1048⟩,Z1752,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u44 Z542 44),Z3835,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1223 57),(R Z4166 u124 124),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,Z2858⟩,⟨⟨(R u7 Z706 7),Z3929,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2278,Z3246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z4022 u107 107),Z942,Z942⟩,Z1585,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,Z2726⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,(R Z1294 u58 58),(R u71 Z1999 71),(R u120 Z2902 120)⟩,⟨⟨Z758,Z3949,Z758,Z758⟩,(R Z1478 u125 125),(R (R Z2325 u105 105) u125 125),Z3277⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3560,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4040,Z981,Z981⟩,Z1621,Z2594⟩,⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),(R (R Z4125 u107 107) u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,Z2770⟩,⟨⟨(R Z628 u69 69),Z3892,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),Z2059,(R u44 Z3069 44)⟩,⟨⟨Z790,Z3967,Z790,Z790⟩,Z1499,(R u106 Z2362 106),Z3325⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3596,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,(R Z4058 u90 90),Z1004,Z1004⟩,(R u1 Z1659 1),Z2647⟩,⟨⟨Z490,Z3793,Z490,Z490⟩,⟨Z1158,(R Z4144 u124 124),Z1158,Z1158⟩,(R u6 Z1912 6),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z670 70),Z3911,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2181,Z3174⟩,⟨⟨Z849,Z3985,Z849,Z849⟩,Z1543,Z2410,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R Z4009 u124 124),Z919,Z919⟩,Z1570,Z2475⟩,⟨⟨(R u71 Z301 71),Z3644,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4082,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1768,Z2704⟩,⟨⟨Z558,Z3841,Z558,Z558⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z721 71),(R Z3935 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,Z2287,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3515,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z4026,Z949,Z949⟩,Z1590,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3725,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4101,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2742⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u71 Z2004 71),(R u120 Z2906 120)⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1482,Z2329,(R Z3289 u56 56)⟩⟩,⟨⟨⟨Z141,Z3568,Z141,Z141⟩,⟨Z986,(R Z4045 u124 124),Z986,Z986⟩,Z1635,Z2613⟩,⟨⟨Z421,Z3773,Z421,Z421⟩,⟨(R u7 Z1129 7),(R (R Z4130 u107 107) u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R u120 Z2782 120)⟩,⟨⟨(R u6 Z641 6),Z3898,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1377,(R u57 Z2081 57),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z800 1),(R Z3973 u124 124),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1509,Z2382,Z3335⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3609,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4063,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2655⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,⟨(R Z1187 u56 56),(R Z4148 u114 114),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u6 Z1924 6),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z679 70),Z3915,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,(R u44 Z2228 44),(R Z3181 u58 58)⟩,⟨⟨Z860,Z3989,Z860,Z860⟩,Z1547,Z2418,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3477,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4013,Z926,Z926⟩,Z1575,(R Z2484 u108 108)⟩,⟨⟨(R u71 Z309 71),Z3663,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),(R Z4087 u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,Z2713⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,Z1270,(R u7 Z1977 7),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z729 71),Z3939,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1453,Z2300,Z3264⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3522,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z4031,Z958,Z958⟩,Z1608,Z2548⟩,⟨⟨(R u1 Z373 1),Z3739,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),(R Z4106 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1847 u108 108),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,(R Z1347 u59 59),Z2038,(R u120 Z2910 120)⟩,⟨⟨Z775,(R Z3959 u107 107),Z775,Z775⟩,Z1488,Z2343,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,⟨Z993,(R Z4049 u90 90),Z993,Z993⟩,Z1639,(R Z2619 u59 59)⟩,⟨⟨(R u106 Z451 106),Z3780,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1144 71),Z4134,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,Z2817⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1381,(R u106 Z2161 106),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1532 u90 90) u126 126),Z2390,Z3352⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,Z1699,Z2663⟩,⟨⟨(R Z522 u107 107),Z3816,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1196 120),Z4153,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1940 70),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,(R u44 Z2232 44),Z3220⟩,⟨⟨Z872,(R Z3995 u107 107),Z872,Z872⟩,Z1553,(R Z2433 u107 107),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4017,Z933,Z933⟩,Z1581,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),(R Z4092 u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1798 u107 107),Z2722⟩,⟨⟨(R Z578 u108 108),Z3864,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1286,(R u71 Z1991 71),(R u120 Z2898 120)⟩,⟨⟨Z745,Z3945,Z745,Z745⟩,Z1462,Z2306,Z3270⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z4035,Z975,Z975⟩,Z1613,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3749,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),(R Z4111 u126 126),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,Z2759⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,Z1365,Z2048,(R u57 Z2926 57)⟩,⟨⟨Z784,Z3963,Z784,Z784⟩,Z1493,(R u106 Z2356 106),Z3319⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3585,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,(R Z4054 u90 90),Z1000,Z1000⟩,(R u1 Z1649 1),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2821⟩,⟨⟨(R u70 Z661 70),(R Z3907 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u44 Z2171 44),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2398,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3619,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,(R u106 Z1724 106),(R u120 Z2679 120)⟩,⟨⟨(R u44 Z531 44),Z3824,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 Z1204 120),(R Z4159 u124 124),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1947 70),Z2846⟩,⟨⟨(R u7 Z700 7),(R Z3925 u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1423 u90 90) u124 124),(R u44 Z2242 44),(R Z3233 u59 59)⟩,⟨⟨Z898,Z3999,Z898,Z898⟩,Z1561,Z2439,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z4004,Z911,Z911⟩,Z1566,Z2469⟩,⟨⟨(R u7 Z295 7),Z3635,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2700⟩,⟨⟨(R u44 Z543 44),Z3837,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),(R Z4167 u126 126),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z714 71),Z3930,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,Z2280,Z3247⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3508,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4023,Z945,Z945⟩,Z1586,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2729⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,(R Z1295 u58 58),(R u71 Z2000 71),(R u120 Z2903 120)⟩,⟨⟨Z760,Z3950,Z760,Z760⟩,(R (R Z1479 u89 89) u125 125),(R Z2326 u125 125),Z3280⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z4041 u114 114),Z982,Z982⟩,Z1622,Z2600⟩,⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),(R Z4126 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1869,Z2771⟩,⟨⟨Z633,Z3895,Z633,Z633⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),Z3070⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1500,(R u106 Z2366 106),Z3328⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3598,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,(R (R Z4060 u90 90) u124 124),Z1013,Z1013⟩,Z1661,Z2649⟩,⟨⟨Z493,Z3794,Z493,Z493⟩,⟨Z1163,(R Z4145 u126 126),Z1163,Z1163⟩,(R u6 Z1914 6),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z673 70),Z3912,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2183,Z3178⟩,⟨⟨Z854,Z3986,Z854,Z854⟩,Z1544,Z2411,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R Z4010 u124 124),Z921,Z921⟩,Z1571,Z2476⟩,⟨⟨(R u71 Z302 71),Z3645,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,(R Z4083 u114 114),Z1057,Z1057⟩,Z1769,Z2706⟩,⟨⟨Z559,Z3854,Z559,Z559⟩,(R u57 Z1232 57),(R u7 Z1973 7),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z723 71),(R Z3936 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,Z2289,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4027,Z950,Z950⟩,Z1593,Z2511⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3733,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4103 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z607,Z3879,Z607,Z607⟩,(R Z1344 u59 59),Z2005,(R u120 Z2907 120)⟩,⟨⟨Z769,Z3954,Z769,Z769⟩,Z1485,Z2332,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨Z987,(R Z4046 u126 126),Z987,Z987⟩,Z1636,(R Z2615 u59 59)⟩,⟨⟨Z424,Z3775,Z424,Z424⟩,⟨(R u7 Z1130 7),(R Z4131 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R u120 Z2783 120)⟩,⟨⟨(R u6 Z642 6),Z3899,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,(R u57 Z2083 57),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z802 1),(R Z3974 u124 124),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,Z2383,Z3339⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3610,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4064,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2656⟩,⟨⟨Z503,Z3806,Z503,Z503⟩,⟨Z1191,(R (R Z4150 u114 114) u124 124),Z1191,Z1191⟩,(R u6 Z1925 6),(R u120 Z2838 120)⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,Z1394,(R u44 Z2229 44),(R Z3183 u58 58)⟩,⟨⟨Z863,Z3990,Z863,Z863⟩,Z1549,Z2422,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3479,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4014,Z928,Z928⟩,Z1576,Z2485⟩,⟨⟨(R u71 Z310 71),Z3668,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),(R Z4088 u126 126),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1778,Z2716⟩,⟨⟨(R Z575 u108 108),Z3861,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1274,(R u7 Z1978 7),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1454,Z2301,Z3265⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z964,(R Z4032 u90 90),Z964,Z964⟩,Z1609,Z2554⟩,⟨⟨(R u1 Z376 1),Z3742,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1849 u108 108),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,Z1353,Z2042,(R u120 Z2911 120)⟩,⟨⟨Z777,(R Z3960 u107 107),Z777,Z777⟩,Z1490,Z2345,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z189,Z3577,Z189,Z189⟩,⟨Z994,(R Z4050 u90 90),Z994,Z994⟩,Z1640,(R Z2620 u59 59)⟩,⟨⟨(R u106 Z454 106),Z3783,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1146 71),Z4135,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2818⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u122 (R u106 Z2162 106) 122),(R u57 Z3117 57)⟩,⟨⟨Z814,Z3978,Z814,Z814⟩,(R (R Z1533 u90 90) u126 126),Z2392,Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,Z1705,Z2667⟩,⟨⟨(R Z525 u107 107),Z3817,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1198 120),(R Z4155 u124 124),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u70 Z1941 70),Z2843⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,(R u44 Z2233 44),Z3221⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z3996 u107 107),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1555,(R Z2434 u107 107),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4018,Z935,Z935⟩,Z1582,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2723⟩,⟨⟨(R Z579 u108 108),Z3866,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1291 u58 58),(R u71 Z1993 71),(R u120 Z2899 120)⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,Z1468,Z2311,Z3271⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4036,Z976,Z976⟩,Z1618,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3756,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1857,Z2760⟩,⟨⟨Z622,Z3887,Z622,Z622⟩,(R (R Z1370 u89 89) u123 123),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨⟨Z786,Z3964,Z786,Z786⟩,Z1494,Z2357,Z3320⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3589,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,(R Z4055 u90 90),Z1001,Z1001⟩,(R u1 Z1650 1),(R Z2643 u113 113)⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4140 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2823⟩,⟨⟨(R u70 Z664 70),(R Z3908 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u44 Z2175 44),(R u57 Z3124 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3982,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,Z2399,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3620,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,(R Z4074 u124 124),Z1041,Z1041⟩,(R u106 Z1730 106),(R u120 Z2680 120)⟩,⟨⟨(R u44 Z534 44),Z3825,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u120 Z1207 120),(R Z4160 u126 126),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1949 70),Z2847⟩,⟨⟨(R u7 Z701 7),(R Z3926 u114 114),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1424 u90 90) u124 124),(R u44 Z2243 44),(R Z3234 u59 59)⟩,⟨⟨Z900,Z4000,Z900,Z900⟩,Z1562,(R u44 Z2442 44),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z4005,Z913,Z913⟩,Z1567,Z2470⟩,⟨⟨(R u7 Z296 7),Z3641,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),(R Z4080 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2702⟩,⟨⟨Z555,Z3839,Z555,Z555⟩,(R u57 Z1226 57),(R u7 Z1967 7),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z717 71),(R Z3933 u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2281,Z3257⟩⟩,⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨Z947,Z4024,Z947,Z947⟩,Z1587,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4099 u124 124),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2730⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,Z1322,(R u71 Z2002 71),(R u120 Z2904 120)⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3283⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z4042,Z983,Z983⟩,Z1627,Z2601⟩,⟨⟨(R u65 Z405 65),Z3762,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),(R Z4127 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1874 u5 5),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z635 6),Z3896,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R u57 Z2078 57),(R u44 Z3072 44)⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,(R u106 Z2368 106),Z3331⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,(R (R Z4061 u90 90) u126 126),Z1019,Z1019⟩,(R u65 Z1670 65),Z2650⟩,⟨⟨Z495,Z3801,Z495,Z495⟩,⟨Z1174,Z4146,Z1174,Z1174⟩,(R u6 Z1915 6),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z674 70),Z3913,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2185,(R Z3179 u58 58)⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,Z1545,Z2412,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R Z4011 u126 126),Z924,Z924⟩,Z1572,(R Z2482 u108 108)⟩,⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1770,Z2707⟩,⟨⟨Z564,Z3858,Z564,Z564⟩,(R u57 Z1235 57),(R u7 Z1974 7),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,Z2297,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,(R Z4029 u124 124),Z951,Z951⟩,Z1594,Z2542⟩,⟨⟨Z368,Z3735,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1841,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,(R Z1345 u59 59),Z2011,(R u120 Z2908 120)⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1486,Z2337,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z991,Z4047,Z991,Z991⟩,Z1637,(R Z2616 u59 59)⟩,⟨⟨Z433,Z3776,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4132,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R Z2086 u42 42),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z804 1),(R Z3975 u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1529 u90 90) u126 126),Z2385,Z3341⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3611,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),Z4065,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2661⟩,⟨⟨Z506,Z3810,Z506,Z506⟩,⟨(R u120 Z1193 120),(R (R Z4151 u114 114) u126 126),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1935 70),(R u120 Z2839 120)⟩,⟨⟨Z686,(R Z3919 u107 107),Z686,Z686⟩,Z1395,(R u44 Z2230 44),(R Z3184 u58 58)⟩,⟨⟨Z866,Z3991,Z866,Z866⟩,Z1550,Z2424,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4015,Z929,Z929⟩,Z1578,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2719⟩,⟨⟨(R Z576 u108 108),Z3862,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1275,Z1979,(R u120 Z2896 120)⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2302,Z3267⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z4033,Z972,Z972⟩,Z1610,Z2560⟩,⟨⟨(R u1 Z377 1),Z3743,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,(R Z1850 u108 108),Z2753⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,Z1354,(R u120 Z2043 120),(R u57 Z2923 57)⟩,⟨⟨Z778,Z3961,Z778,Z778⟩,Z1491,(R Z2351 u42 42),Z3317⟩⟩,⟨⟨⟨Z190,Z3579,Z190,Z190⟩,⟨Z998,(R Z4051 u90 90),Z998,Z998⟩,(R u1 Z1644 1),Z2639⟩,⟨⟨(R u106 Z460 106),Z3784,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1148 71),(R Z4137 u124 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2819⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,(R u122 (R u106 Z2163 106) 122),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2394,Z3355⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,(R Z4070 u114 114),Z1035,Z1035⟩,(R Z1715 u42 42),(R Z2670 u56 56)⟩,⟨⟨(R Z526 u107 107),Z3818,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1200,(R Z4156 u126 126),Z1200,Z1200⟩,(R u70 Z1944 70),Z2844⟩,⟨⟨(R u7 Z695 7),Z3923,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R u44 Z2240 44),Z3231⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z3997,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1558,Z2435,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4019,Z937,Z937⟩,Z1583,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u44 Z1801 44),Z2724⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,(R Z1292 u58 58),(R u71 Z1994 71),(R u120 Z2900 120)⟩,⟨⟨Z751,(R Z3947 u90 90),Z751,Z751⟩,(R (R Z1476 u89 89) u125 125),Z2317,Z3274⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z4038 u107 107),Z977,Z977⟩,Z1619,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3757,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),(R Z4123 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,Z2761⟩,⟨⟨Z625,Z3889,Z625,Z625⟩,(R (R Z1371 u89 89) u123 123),(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨Z787,(R Z3965 u114 114),Z787,Z787⟩,Z1496,Z2359,Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3591,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,(R (R Z4056 u90 90) u114 114),Z1002,Z1002⟩,(R u1 Z1653 1),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z480,Z3791,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2824⟩,⟨⟨(R u70 Z667 70),Z3909,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u44 Z2177 44),Z3172⟩,⟨⟨Z845,(R Z3983 u90 90),Z845,Z845⟩,Z1540,Z2401,Z3375⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3627,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,(R Z4075 u126 126),Z1043,Z1043⟩,(R Z1742 u114 114),Z2683⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,⟨Z1210,Z4161,Z1210,Z1210⟩,(R u70 Z1950 70),Z2849⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1427 u90 90) u124 124),(R u44 (R Z2245 u42 42) 44),(R Z3236 u59 59)⟩,⟨⟨Z902,(R Z4001 u114 114),Z902,Z902⟩,Z1563,(R u44 Z2446 44),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z4006,Z916,Z916⟩,Z1569,Z2471⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3642,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,Z2703⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z720 71),(R Z3934 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,Z2283,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3512,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,(R Z4025 u114 114),Z948,Z948⟩,Z1589,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3722,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),(R Z4100 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1832,Z2736⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1330,(R u71 Z2003 71),(R u120 Z2905 120)⟩,⟨⟨Z766,Z3952,Z766,Z766⟩,Z1481,(R (R Z2328 u105 105) u125 125),(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,Z4043,Z985,Z985⟩,Z1634,Z2607⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3763,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),(R (R Z4129 u107 107) u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1875 u5 5),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u57 Z2080 57),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,(R Z2379 u126 126),Z3333⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3603,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,(R Z4062 u90 90),Z1022,Z1022⟩,(R u65 Z1673 65),Z2651⟩,⟨⟨Z496,Z3803,Z496,Z496⟩,⟨(R Z1186 u56 56),(R Z4147 u114 114),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z676 70),Z3914,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R Z2196 u59 59),(R Z3180 u58 58)⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,Z1546,Z2416,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3472,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,(R Z4012 u126 126),Z925,Z925⟩,Z1573,(R Z2483 u108 108)⟩,⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2712⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,Z1237,(R u7 Z1976 7),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1452,Z2299,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,(R Z4030 u126 126),Z952,Z952⟩,Z1601,Z2545⟩,⟨⟨(R u1 Z370 1),Z3737,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1846 u108 108),(R Z2750 u125 125)⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R Z1346 u59 59),(R Z2034 u56 56),(R u120 Z2909 120)⟩,⟨⟨Z772,Z3956,Z772,Z772⟩,Z1487,Z2339,Z3300⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,⟨Z992,(R Z4048 u90 90),Z992,Z992⟩,Z1638,(R Z2618 u59 59)⟩,⟨⟨(R Z443 u42 42),Z3778,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1142 71),(R Z4133 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,Z2806⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u122 (R u106 Z2160 106) 122),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z806 1),(R Z3976 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1530 u90 90) u126 126),Z2388,Z3351⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,(R Z4067 u107 107),Z1031,Z1031⟩,Z1696,Z2662⟩,⟨⟨Z512,Z3811,Z512,Z512⟩,⟨Z1194,(R Z4152 u114 114),Z1194,Z1194⟩,(R u70 Z1938 70),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z688 7),(R Z3920 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1400,(R u44 Z2231 44),Z3211⟩,⟨⟨Z868,Z3992,Z868,Z868⟩,Z1552,(R Z2430 u107 107),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4016 u90 90),Z931,Z931⟩,Z1579,(R Z2487 u108 108)⟩,⟨⟨(R u71 Z312 71),Z3686,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1794 u107 107),Z2721⟩,⟨⟨(R Z577 u108 108),Z3863,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1280,(R u71 Z1988 71),(R u120 Z2897 120)⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1457,Z2304,Z3268⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z973,Z4034,Z973,Z973⟩,Z1612,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,(R Z4110 u124 124),Z1110,Z1110⟩,(R Z1851 u108 108),Z2758⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,Z1356,(R u120 Z2045 120),(R u57 Z2925 57)⟩,⟨⟨Z781,Z3962,Z781,Z781⟩,Z1492,(R Z2355 u42 42),Z3318⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3582,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,(R (R Z4053 u90 90) u107 107),Z999,Z999⟩,(R u1 Z1647 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z468 u90 90),Z3786,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1150 71),(R Z4138 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2820⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u57 Z3122 57)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,Z2396,Z3357⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3617,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,(R u106 Z1721 106),(R Z2672 u56 56)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4157,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1946 70),Z2845⟩,⟨⟨(R u7 Z697 7),Z3924,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R u44 Z2241 44),(R Z3232 u59 59)⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z3998,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1560,(R u44 Z2436 44),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4020,Z939,Z939⟩,Z1584,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3701,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4095 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1822,Z2725⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,(R Z1293 u58 58),(R u71 Z1997 71),(R u120 Z2901 120)⟩,⟨⟨Z755,(R Z3948 u90 90),Z755,Z755⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3276⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1620,(R Z2567 u58 58)⟩,⟨⟨Z391,Z3758,Z391,Z391⟩,⟨(R u7 Z1120 7),(R Z4124 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1863,Z2762⟩,⟨⟨(R Z627 u69 69),Z3891,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u120 Z2054 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z789,(R Z3966 u114 114),Z789,Z789⟩,Z1497,(R u106 Z2360 106),Z3323⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3593,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,(R Z4057 u90 90),Z1003,Z1003⟩,(R u1 Z1655 1),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z484,Z3792,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3910,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u44 Z2179 44),Z3173⟩,⟨⟨Z847,(R Z3984 u90 90),Z847,Z847⟩,Z1541,Z2404,Z3376⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3632,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,Z1746,(R u120 Z2692 120)⟩,⟨⟨(R u44 Z540 44),Z3833,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1220 57),(R (R Z4165 u124 124) u126 126),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1951 70),Z2850⟩,⟨⟨(R u7 Z704 7),Z3928,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2276,(R Z3237 u59 59)⟩,⟨⟨Z905,(R Z4002 u114 114),Z905,Z905⟩,Z1564,Z2459,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
