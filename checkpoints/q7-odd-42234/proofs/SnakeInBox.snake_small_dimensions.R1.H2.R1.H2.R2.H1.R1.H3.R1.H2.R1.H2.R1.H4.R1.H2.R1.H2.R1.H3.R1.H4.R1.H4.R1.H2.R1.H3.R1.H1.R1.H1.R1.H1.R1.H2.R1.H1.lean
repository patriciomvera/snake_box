import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057873101) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 3342667) (lf 99517413531813) (lf 99517413531813)) (node (lf 11732412989545260630046) (lf 131957099724906) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12617996333166656897094)) (node (node (lf 1543675923) (lf 141303419347121) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 3375481) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 14967070875)) (node (node (lf 84628054252196339615170568) (lf 141304358772929) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 138548666662936) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 53332555735073)) (node (node (lf 12819112095) (lf 3293473) (lf 12819112095) (lf 12819112095)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 131407143297191))) (node (node (node (lf 303109) (lf 9298226494919463764140) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 3490135) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 48934106603593)) (node (node (lf 46731190542357) (lf 25233924152) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 3383707) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 972865490711134344) (lf 3162371) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3959873587) (lf 138549740404776) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443753096) (lf 123709890896033)) (node (node (lf 87045020344130017658339344) (lf 3244331) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064487979) (lf 136352864600136) (lf 33539064487979) (lf 33539064487979)) (lf 101553901283135817486237712) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 3424613) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 53332287234073)) (node (node (lf 6641530511650192507012) (lf 2089179) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 12214255623) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3178765) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 17047126068) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 6913024067)) (node (node (lf 1335331) (lf 3522871) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 126458199326806) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609772716176) (lf 1925227))) (node (node (node (lf 9961593105864873607174) (lf 1974385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 3285391) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 136903762026697)) (node (node (lf 100615582834835) (lf 1153060608667254972) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 2080913) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (node (lf 11437233557518980268054) (lf 109963645616186) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 55528357404707) (lf 3522881) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 12544182333624451366932) (lf 68727060930667)))) (node (node (node (node (lf 1204357) (lf 130307900350637) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3342673) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117051) (lf 136355548954736) (lf 140200686117051) (lf 140200686117051)) (lf 12617996333166656798742)) (node (node (lf 5570224147) (lf 9445818464107210014928) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 3473785) (lf 129204361715875) (lf 129204361715875)) (lf 97926681115943859833552900) (lf 68725987057749)) (node (node (lf 84122774184073) (lf 141304224686305) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 12986944728738332016672)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 62129856929871) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 3277149) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 66526963769431)) (node (node (lf 83418980732527781374738436) (lf 141303956185305) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 14228168788) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 139103053766813)) (node (node (lf 32437673615379) (lf 3227907) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 105565196386356) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 141302345441441)) (node (node (lf 106113677910169) (lf 3309873) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584825526706189451290) (lf 14631469140) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132505178595533) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 140203907735727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 3359079) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728433) (lf 119311441764553)) (node (node (lf 1237015) (lf 1794235) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 1785991) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 53332690001951)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 116560447045686) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 1876069)) (node (node (lf 6644080675) (lf 3391803) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 5839151171) (lf 61030076801099))) (node (node (node (lf 1433759) (lf 1657386792661942320) (lf 1433759) (lf 1433759)) (node (lf 792726454291169416) (lf 3441009) (lf 792726454291169416) (lf 792726454291169416)) (lf 97322144410151951708749891) (lf 123709622395033)) (node (node (lf 118209782161559) (lf 141304358756543) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (lf 48933703852041) (lf 9371954918371161194702)) (node (node (lf 2214846491) (lf 3375385) (lf 2214846491) (lf 2214846491)) (node (lf 12752183462) (lf 123157785346106) (lf 12752183462) (lf 12752183462)) (lf 5436465223) (lf 127558718357668)) (node (node (lf 55528894308389) (lf 3227973) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 17047486560) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311307415701) (lf 59930565189677)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (node (lf 140200686117039) (lf 17047683192) (lf 140200686117039) (lf 140200686117039)) (lf 122609976533143)) (node (node (lf 10403094675) (lf 9445818464106941382832) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 3219847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747289283) (lf 68725718556749)) (node (node (lf 119307280507017) (lf 141303956250817) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 117659019165736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595131529) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3211559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119897) (lf 116561655005256) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 128108608659657))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 3375457) (lf 100617059360931) (lf 100617059360931)) (lf 35738221944865) (lf 66526426882073)) (node (node (lf 117108257235091) (lf 16712007896) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 1785989) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 139103322218701)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579221) (lf 14631206964) (lf 31339638579221) (lf 31339638579221)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 123705863938201) (lf 3473717) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026797) (lf 128657088397396) (lf 35738222026797) (lf 35738222026797)) (lf 123709085556937) (lf 132506789159081))) (node (node (node (lf 630813) (lf 140203773452495) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 3506535) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153027620231151792) (lf 136904298930391)) (node (node (lf 47830836387863) (lf 208915598770268) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 2080775) (lf 7449600047) (lf 7449600047)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 12148048020) (lf 125356540198966) (lf 12148048020) (lf 12148048020)) (lf 14027432139) (lf 59930162274341)) (node (node (lf 11208532131) (lf 3277119) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 15436824678) (lf 106115557187757) (lf 106115557187757)) (lf 48933972369477) (lf 13355938164705535279146))) (node (node (node (lf 139273) (lf 132507192107185) (lf 139273) (lf 139273)) (node (lf 1044931881915957384) (lf 3539313) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 111063963566275) (lf 8265118743802991411352)) (node (node (lf 118209782210711) (lf 1153061708313116862) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 117657945423896) (lf 35737416605737) (lf 35737416605737)) (lf 12101460469257547055112) (lf 9371954918370892693662)) (node (node (lf 2080595991) (lf 3490073) (lf 2080595991) (lf 2080595991)) (node (lf 104465886920854) (lf 131953878499386) (lf 104465886920854) (lf 104465886920854)) (lf 7449731147) (lf 61029808136231)) (node (node (lf 88255274414894044026257412) (lf 3375433) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356244527) (lf 136354743648356) (lf 35738356244527) (lf 35738356244527)) (lf 120960776315028) (lf 62129722662989)))) (node (node (node (node (lf 1597603) (lf 139104127590573) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 999917878962077846)) (node (node (lf 29138736029715) (lf 679987) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 3441021) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 720660063086346376) (lf 9482770506747171700928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 126455112319016) (lf 3691421747) (lf 3691421747)) (lf 7969930299079227113608) (lf 141302345490593)) (node (node (lf 53330676293663) (lf 3457321) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279021593) (lf 125357748158536) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418185) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 3490145) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208974138999439392) (lf 66526426865737)) (node (node (lf 99516339658901) (lf 2072811) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 16644087928) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 9298167940976811344076)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286629) (lf 128654940913716) (lf 33538930286629) (lf 33538930286629)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 8264866511433774596240) (lf 3408183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 17047388244) (lf 33539064504349) (lf 33539064504349)) (lf 8265082710607389065360) (lf 8855486620552901755048))) (node (node (node (lf 1679533) (lf 8855513644349823500462) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145800) (lf 3457387) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153027620096835744) (lf 136903762043033)) (node (node (lf 84022336846697872777953286) (lf 1711436585126035516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 1785873) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3358995) (lf 10805813397) (lf 10805813397)) (node (lf 31339772796967) (lf 136351656640566) (lf 31339772796967) (lf 31339772796967)) (lf 14027432133) (lf 13134568224772871192612)) (node (node (lf 1351717) (lf 3408193) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 16913219708) (lf 106115557138605) (lf 106115557138605)) (lf 51133264076869) (lf 131407546245291))) (node (node (node (lf 1187977) (lf 132507191877809) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 3473779) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 9150593986187708924056)) (node (node (lf 7896026205551489900678) (lf 141304358969569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91880723694654925561987088) (lf 126454038577176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125765) (lf 53332690051153)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136309) (lf 109964048269376) (lf 66524279136309) (lf 66524279136309)) (lf 14027448523) (lf 1612349146650951718)) (node (node (lf 125905424130211) (lf 3490121) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576148527) (lf 131956831289446) (lf 34638576148527) (lf 34638576148527)) (lf 1761367) (lf 68726792429645))))) (node (node (node (node (node (lf 548883) (lf 132507057873069) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 3178833) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 136355146301546) (lf 106115691405495) (lf 106115691405495)) (lf 103366625961301253300994070)) (node (node (lf 1812111379) (lf 132507057660081) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3408249) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 999920078253801626)) (node (node (lf 84628054252200188107210760) (lf 141304224751857) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849705) (lf 17046896664) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705) (lf 12986944728738600517712)) (node (node (lf 14966595743) (lf 3359011) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136297) (lf 125357211287616) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 130857454854342))) (node (node (node (lf 565253) (lf 9298240007367613317292) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 3539287) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548574) (lf 66526426882133)) (node (node (lf 46732801155093) (lf 206716306915384) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 12080021509) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 139103053766869)) (node (node (lf 972865490711117960) (lf 3187075) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691405347) (lf 17047027752) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 141302345474209)) (node (node (lf 87046200935750735069642768) (lf 3309867) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455804051498) (lf 138551887888456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 101553901350691461298487312) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 3457381) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 66526963769369)) (node (node (lf 7822122132367603810436) (lf 2089147) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 9298167940976408625308)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782356) (lf 102266795671606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 6913024035)) (node (node (lf 2617548835) (lf 3211577) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 128657222615126) (lf 68723839311925) (lf 68723839311925)) (lf 5839167571) (lf 61030211084331))) (node (node (node (lf 1302663) (lf 62129856946257) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 3342703) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 119311307448473)) (node (node (lf 118207768879251) (lf 17249067247) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 92369177608216) (lf 16040452263) (lf 16040452263)) (lf 48933703852103) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3211543) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835849238) (lf 116560715481146) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 130307497435301)) (node (node (lf 55528894275619) (lf 3547567) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 131956428636256) (lf 139100905971869) (lf 139100905971869)) (lf 12544200349672429617172) (lf 62129722712109)))) (node (node (node (node (lf 1335429) (lf 139104127639757) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3162451) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372719) (lf 138554572243056) (lf 106115691372719) (lf 106115691372719)) (lf 122610110881991)) (node (node (lf 5570256915) (lf 9445818464107210014896) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 3506553) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 53332555767837)) (node (node (lf 119307280507029) (lf 141304224686273) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 105564391079976) (lf 132504104607917) (lf 132504104607917)) (lf 114912455598217) (lf 12986944727638820388896)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 130857387475110))) (node (node (node (lf 1613957) (lf 62129856929839) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 3162463) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260913) (lf 53332287348761)) (node (node (lf 83418980840616371454885892) (lf 140754200363224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 14362001413) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 123709890928845)) (node (node (lf 1270031589472165906) (lf 3293443) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 123705863954585) (lf 3375413) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844155546) (lf 123159530176596) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573321) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 131407411994831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 3408231) (lf 31339370061861) (lf 31339370061861)) (lf 141300197728417) (lf 136903762043093)) (node (node (lf 30238247673875) (lf 1144052859522465978) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 15435874311) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 1576312652513787934)) (node (node (lf 6241394717) (lf 3326221) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 117659958689846) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 59930162520133)) (node (node (lf 2886000675) (lf 3440955) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810909) (lf 17047404630) (lf 68723570810909) (lf 68723570810909)) (lf 5839151123) (lf 61030076801067))) (node (node (node (lf 1695903) (lf 1657386792527724592) (lf 1695903) (lf 1695903)) (node (lf 1044931881915957412) (lf 3457393) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13356277955) (lf 136904298930329)) (node (node (lf 100615985488019) (lf 17114718431) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 105563317338136) (lf 35737416622121) (lf 35737416622121)) (lf 12101460473106039095364) (lf 8265145767599913156766)) (node (node (lf 2214846487) (lf 3408153) (lf 2214846487) (lf 2214846487)) (node (lf 12752183446) (lf 125356808634426) (lf 12752183446) (lf 12752183446)) (lf 6376005711) (lf 129757741613220)) (node (node (lf 55528894341157) (lf 3342661) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298010295745849426076) (lf 126459138850916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510330671253) (lf 68726792478797)))) (node (node (node (node (lf 1597575) (lf 139104396091597) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 3473749) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200686117023) (lf 17047715964) (lf 140200686117023) (lf 140200686117023)) (lf 122060287959238)) (node (node (lf 10403111059) (lf 9445818463007429755056) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3375485) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 68725718556701)) (node (node (lf 88520954912905) (lf 141303956119745) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320592) (lf 14631108648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668971721) (lf 141302345490649)) (node (node (lf 1318945) (lf 3309863) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 117661166649416) (lf 35737953443865) (lf 35737953443865)) (lf 62127843434569) (lf 128108608659625))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 3408225) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568176) (lf 53332287332425)) (node (node (lf 99516339626131) (lf 140754200363224) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 139103322218653)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 123157382692916) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 9445746397715736690848)) (node (node (lf 123708011454621) (lf 3506485) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026781) (lf 131955623329876) (lf 35738222026781) (lf 35738222026781)) (lf 132505178579145) (lf 136904835670185))) (node (node (node (lf 9887797121271134814212) (lf 140203773452463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 3539303) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153027620231151776) (lf 123709622509721)) (node (node (lf 47832447000599) (lf 208915598770236) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 2080903) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 140202833862875)) (node (node (lf 10805813403) (lf 3260687) (lf 10805813403) (lf 10805813403)) (node (lf 103366241058964) (lf 126456051843126) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 1603340847750594628)) (node (node (lf 11476967587) (lf 3309887) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187741) (lf 15705260138) (lf 106115557187741) (lf 106115557187741)) (lf 51132995625029) (lf 13355929156955920744490))) (node (node (node (lf 270353) (lf 141303419363561) (lf 270353) (lf 270353)) (node (lf 1044931881915941000) (lf 3359091) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1613893) (lf 9150593986187843240088)) (node (node (lf 6715326495144419672198) (lf 141304359002361) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 14630977560) (lf 62125695672361) (lf 62125695672361)) (lf 12101460473106039095304) (lf 9371950412022486253726)) (node (node (lf 4228112411) (lf 3522841) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 136351925076026) (lf 35737953558581) (lf 35737953558581)) (lf 6375989319) (lf 1612349146651181126)) (node (node (lf 88255274414894044227608580) (lf 3408201) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356244511) (lf 138553766936676) (lf 35738356244511) (lf 35738356244511)) (lf 118761551593620) (lf 62129722662957)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007368016167116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 122060220711062)) (node (node (lf 46730922074131) (lf 203416228479026) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234859) (lf 3473789) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 7969714099905612644488) (lf 9482770506747171569856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 128654135607336) (lf 3959857203) (lf 3959857203)) (lf 8560226109437932765320) (lf 123709890961617)) (node (node (lf 35736342732825) (lf 3506473) (lf 35736342732825) (lf 35736342732825)) (node (lf 94298575369917379513745432) (lf 126457259802696) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 62128917192781) (lf 136904835915977))) (node (node (node (lf 1630343) (lf 140203907735787) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 3514795) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 48933972287513)) (node (node (lf 117108525703317) (lf 2072795) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 16912449541) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 8265136760400524181660)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286613) (lf 131953475846196) (lf 33538930286613) (lf 33538930286613)) (lf 981897982156300482) (lf 6778806339)) (node (node (lf 8265006124671624773776) (lf 3424567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860085) (lf 14631485526) (lf 68723570860085) (lf 68723570860085)) (lf 8855378520966094717072) (lf 9150634525732254580904))) (node (node (node (lf 918828892453732484) (lf 9372026984762365821102) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218129416) (lf 3309933) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 123709622493385)) (node (node (lf 84023517438318590189256710) (lf 1711436585126035516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 1786001) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3522835) (lf 12684894365) (lf 12684894365)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 1603340847750348836)) (node (node (lf 24741763391523) (lf 3440961) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138589) (lf 2080986) (lf 106115557138589) (lf 106115557138589)) (lf 51132995510293) (lf 1071986469458493610))) (node (node (node (lf 1319057) (lf 141303419347177) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 14967087323)) (node (node (lf 7896026205551422750854) (lf 141304358969537) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494582086001678942224) (lf 128653061865496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 53332690051105)) (node (node (lf 6375858207) (lf 3178785) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558569) (lf 116561118134336) (lf 35737953558569) (lf 35737953558569)) (lf 14027448519) (lf 131407277777095)) (node (node (lf 99517413499043) (lf 3539273) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148511) (lf 136354877866086) (lf 34638576148511) (lf 34638576148511)) (lf 48934106587207) (lf 68726792429613))))) (node (node (node (node (node (lf 548899) (lf 139104127639781) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 3211601) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405487) (lf 138554169589866) (lf 106115691405487) (lf 106115691405487)) (lf 12617996333166656897046)) (node (node (lf 5570207763) (lf 141303419314385) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3424633) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 1810525)) (node (node (lf 84628054252200188107194376) (lf 141304224751841) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607919) (lf 98967321215016) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147913) (lf 12986944728738600517664)) (node (node (lf 10671579287) (lf 3457315) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 130857454854310))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 3178845) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 48934106603545)) (node (node (lf 46732801187861) (lf 206716306915384) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 12214255621) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 121510733455517)) (node (node (lf 1269787) (lf 3195139) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 100067638165556) (lf 3691405331) (lf 3691405331)) (lf 1486230763086635074) (lf 141302345441489)) (node (node (lf 87046201075363972919820304) (lf 3178801) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584834534455804051482) (lf 17047289928) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 114912858317001) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 132507192058031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 3506533) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744801) (lf 66526426767385)) (node (node (lf 7822230220957683957892) (lf 1925339) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 1826911)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 105565330604086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 7181459523)) (node (node (lf 2885984291) (lf 3277113) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 131955757547606) (lf 68723839311917) (lf 68723839311917)) (lf 5704933443) (lf 59930565173291))) (node (node (node (lf 1433735) (lf 1657386792662171728) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 3375473) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 136903762026649)) (node (node (lf 100615985504407) (lf 17249067231) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 98966247473176) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 8117414157133615939732) (lf 3227927) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579116744491030) (lf 117660227125306) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 129757943210180)) (node (node (lf 29140078370853) (lf 3490115) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 136354475212896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 121510599237829) (lf 68726792478821)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3375445) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691372703) (lf 17047617648) (lf 106115691372703) (lf 106115691372703)) (lf 122610110881943)) (node (node (lf 82814444134824463330082835) (lf 8892402629997261095088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 3539321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 68725987057741)) (node (node (lf 88520954929289) (lf 141304224555201) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3326245) (lf 14966579351) (lf 14966579351)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 132506789404901))) (node (node (node (lf 73735) (lf 62129856897103) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 3318163) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 66526426882121)) (node (node (lf 86321931657363) (lf 17181909224) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 14362386518) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 139103322218709)) (node (node (lf 1270046982769180699) (lf 3326211) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538930286643) (lf 116560312827956) (lf 33538930286643) (lf 33538930286643)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 123708011454623) (lf 3391797) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 125358553464916) (lf 1548349) (lf 1548349)) (lf 132505178595529) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 131407411994799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 3424615) (lf 26940786647049) (lf 26940786647049)) (lf 141300197630113) (lf 119311441764505)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 16643981319) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 1576312102153994270)) (node (node (lf 4093878293) (lf 3162383) (lf 4093878293) (lf 4093878293)) (node (lf 12617949348) (lf 14631223350) (lf 12617949348) (lf 12617949348)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 6644129827) (lf 3522875) (lf 6644129827) (lf 6644129827)) (node (lf 95507501207548606221221916) (lf 15034171488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12470386349580669698066) (lf 13355938164705535475786))) (node (node (node (lf 1695919) (lf 141303419363565) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 3482023) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 136903761928345)) (node (node (lf 118208171532435) (lf 17114718399) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 109961363914776) (lf 62125695688745) (lf 62125695688745)) (lf 99135164195684672269221896) (lf 9371954918371161194654)) (node (node (lf 4228128799) (lf 3424537) (lf 4228128799) (lf 4228128799)) (node (lf 12282282134) (lf 126456320278586) (lf 12282282134) (lf 12282282134)) (lf 7449747535) (lf 1062977070777794724)) (node (node (lf 88253503491431971867082756) (lf 3162439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 128658162139236) (lf 1564735) (lf 1564735)) (lf 120960776315076) (lf 68726792478765)))) (node (node (node (node (lf 1335443) (lf 139104396091565) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3490133) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 122060287959190)) (node (node (lf 84672462880915) (lf 811091) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 3391869) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 12839366271999003951132)) (node (node (lf 119307817394325) (lf 141303419248833) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 123156577386536) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035209) (lf 123710025179297)) (node (node (lf 35736342749209) (lf 3408169) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023593) (lf 14631370824) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192783) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 13503521126143666798638) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 3440993) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779568160) (lf 66526963769429)) (node (node (lf 117108525670547) (lf 140754200363224) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 15435874309) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 139103053717709)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 125356405981236) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 123708011454617) (lf 3522869) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 136353669906516) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353741) (lf 9150666052579048063176))) (node (node (node (lf 1417373) (lf 9372026984762366017742) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 3359083) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 136903762043081)) (node (node (lf 47832446984211) (lf 208915598639164) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 13422362641) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 123710025195679)) (node (node (lf 10537361557) (lf 3293455) (lf 10537361557) (lf 10537361557)) (node (lf 103366241058964) (lf 128655075131446) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 1603340847750594596)) (node (node (lf 11476983971) (lf 3350935) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 16107913328) (lf 103916399665325) (lf 103916399665325)) (lf 51132995624981) (lf 16040960235))) (node (node (node (lf 401425) (lf 132507192074417) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 3391859) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 9150562459341049888920)) (node (node (lf 7895918115861830975622) (lf 141304359002305) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 123155503644696) (lf 62126769446957) (lf 62126769446957)) (lf 12101460473106039078920) (lf 1843297)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (lf 7449731143) (lf 1612349146651181094)) (node (node (lf 95119098552483) (lf 3424585) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356211759) (lf 17047519332) (lf 35738356211759) (lf 35738356211759)) (lf 120960574849172) (lf 68727060930637)))) (node (node (node (node (lf 73733) (lf 9298240007368016167084) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 3424599) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 1777753)) (node (node (lf 46732801122323) (lf 2039929) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 3506557) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 972865490711134356) (lf 9482770506746634698944) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3557187619) (lf 131952670539816) (lf 3557187619) (lf 3557187619)) (lf 8560262138234951729288) (lf 141302345474265)) (node (node (lf 53330676293661) (lf 3522857) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 128656283091016) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 136904835915945))) (node (node (node (lf 1122313) (lf 132507192090831) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 3375461) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421857) (lf 66526426865689)) (node (node (lf 117110136316053) (lf 2072763) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 2080773) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 9298167940976811344028)) (node (node (lf 837756402579759250) (lf 3178761) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (lf 1053955576194228418) (lf 6778806307)) (node (node (lf 8265006124671624741008) (lf 3473719) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (lf 8855446076609906966672) (lf 9150666052579047833768))) (node (node (node (lf 385055) (lf 9372026984762097385646) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3342701) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 136904298930389)) (node (node (lf 84023517546408279781031942) (lf 17249050861) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 15435874321) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3178773) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947558) (lf 17047142454) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 29139809902627) (lf 3473729) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 125359358771296) (lf 139101174472885) (lf 139101174472885)) (lf 12544200349672429731908) (lf 1941613))) (node (node (node (lf 1450129) (lf 132507057856721) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 14832853195)) (node (node (lf 1253401) (lf 141304358904033) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191824) (lf 131951596797976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 53332690018385)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 125905692565667) (lf 3162443) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732417495893935505438) (lf 138553901154406) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 47834326425623) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900350669) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 3244369) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405471) (lf 17047568490) (lf 106115691405471) (lf 106115691405471)) (lf 12617969311018801217558)) (node (node (lf 1812127763) (lf 132506789224625) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (lf 97926681079912863791333380) (lf 53332555767885)) (node (node (lf 88520954929301) (lf 141304224751809) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 100066832859176) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 12986944728738600452128)) (node (node (lf 12819095707) (lf 3178789) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 62129856929895) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 3195229) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 53332287348809)) (node (node (lf 83417800140907063963435012) (lf 206716306915384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 14227767301) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 139103053766861)) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (lf 1486246156383649867) (lf 123709622460577)) (node (node (lf 88521357631641) (lf 3211569) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085573325) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 140203907735759) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061863) (lf 3539301) (lf 31339370061863) (lf 31339370061863)) (lf 106115557105825) (lf 123709622509781)) (node (node (lf 7822230220957885309060) (lf 1925307) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 1785863) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 53332690001999)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 109963377180726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 7181459491)) (node (node (lf 3422855203) (lf 3359035) (lf 3422855203) (lf 3422855203)) (node (lf 68723839311901) (lf 136353804124246) (lf 68723839311901) (lf 68723839311901)) (lf 5704933395) (lf 59930564976683))) (node (node (node (lf 1695879) (lf 1657386792662171696) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 3408241) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 136904298930377)) (node (node (lf 118208171548823) (lf 17249067199) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 100065759117336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 140202699579551)) (node (node (lf 1302559) (lf 3277079) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 14631256122) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 129757943210148)) (node (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697948) (lf 138553498501216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 121510599237781) (lf 59930565189709)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3391829) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200686117047) (lf 138555109113976) (lf 140200686117047) (lf 140200686117047)) (lf 119311441649815)) (node (node (lf 10134659219) (lf 9445818464107209818288) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 3187075) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 68725987057693)) (node (node (lf 119307817394327) (lf 141303956250849) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502109321) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3162407) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119913) (lf 17047224384) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 136904835916005))) (node (node (node (lf 188423) (lf 62129856897071) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 3342687) (lf 127005875314855) (lf 127005875314855)) (lf 35738222010417) (lf 48934106505241)) (node (node (lf 99516071190675) (lf 17181909208) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 1785861) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 106113677893785) (lf 3424565) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 126458065109076) (lf 35738222026805) (lf 35738222026805)) (lf 132506252353743) (lf 136905372803241))) (node (node (node (lf 368669) (lf 140203773485231) (lf 368669) (lf 368669)) (node (lf 31338833158153) (lf 3457383) (lf 31338833158153) (lf 31338833158153)) (lf 869299194305052832) (lf 123709622509769)) (node (node (lf 30238650343447) (lf 68726792364093) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 16644104312) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 6241361941) (lf 3211535) (lf 6241361941) (lf 6241361941)) (node (lf 12617949332) (lf 123157516910646) (lf 12617949332) (lf 12617949332)) (lf 7315628109) (lf 55531981545509)) (node (node (lf 87650737709102135901454371) (lf 3277117) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557187765) (lf 15302606948) (lf 106115557187765) (lf 106115557187765)) (lf 1744981) (lf 13355938164705535475754))) (node (node (node (lf 927837191354318982) (lf 132507192107217) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1044928033423917192) (lf 3506545) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624729795) (lf 9150593986187843240136)) (node (node (lf 118209782145171) (lf 17114587327) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 116558433779736) (lf 62126769446959) (lf 62126769446959)) (lf 12101424440460528091144) (lf 9371954918371161129118)) (node (node (lf 6375612447) (lf 3473689) (lf 6375612447) (lf 6375612447)) (node (lf 104465886920854) (lf 128655343566906) (lf 104465886920854) (lf 104465886920854)) (lf 5302214727) (lf 1892455)) (node (node (lf 88255274378863047984037892) (lf 3211591) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 131956697071716) (lf 35738356244535) (lf 35738356244535)) (lf 990910679573102740) (lf 68727060930661)))) (node (node (node (node (lf 1597587) (lf 139104127590605) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3539285) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 118761685827734)) (node (node (lf 1220629) (lf 811059) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 3416479) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 12839492374438441746460)) (node (node (lf 119307280490633) (lf 9482770506747171700960) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827363070096) (lf 125355600674856) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3424553) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023577) (lf 123158724870216) (lf 66524816023577) (lf 66524816023577)) (lf 53331750395977) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 13503516619794991923246) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 3473761) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238511067168) (lf 53332287332377)) (node (node (lf 117110136283283) (lf 2089213) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 16643981317) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 139103053717661)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 126455917625396) (lf 29140480991253) (lf 29140480991253)) (lf 129206509461699) (lf 6913040483)) (node (node (lf 7084274890716363292816) (lf 3359031) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 138552693194836) (lf 33539064504365) (lf 33539064504365)) (lf 132506252353737) (lf 9150666052579048063144))) (node (node (node (lf 1679517) (lf 9372026984762366017710) (lf 1679517) (lf 1679517)) (node (lf 10920724715757726105608) (lf 3391851) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153027620231053472) (lf 119311441666201)) (node (node (lf 47832447049751) (lf 1711436585126035516) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 14362001425) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 123710025162959)) (node (node (lf 12684861595) (lf 3326223) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1603336999258325028)) (node (node (lf 93469629776035) (lf 3375425) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916399665309) (lf 16644784248) (lf 103916399665309) (lf 103916399665309)) (lf 46734814781461) (lf 131407546245323))) (node (node (node (lf 663569) (lf 141303419363537) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 3424627) (lf 32438613270563) (lf 32438613270563)) (lf 55530236715075) (lf 9150593986187843141784)) (node (node (lf 7896026202252887867526) (lf 141304358969585) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446953) (lf 125354526933016) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 53332690051161)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813337) (lf 17047175226) (lf 31339772813337) (lf 31339772813337)) (lf 7449862223) (lf 1612345298024710182)) (node (node (lf 99517145063587) (lf 3457353) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356211743) (lf 128658296356966) (lf 35738356211743) (lf 35738356211743)) (lf 990910679573102740) (lf 68727060930605)))) (node (node (node (node (lf 172037) (lf 9298240007368015970476) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 3473751) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 53332287348821)) (node (node (lf 29139004497941) (lf 25233924184) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 3539325) (lf 4094042157) (lf 4094042157)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 972861642219094152) (lf 9482761497348356702400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557187603) (lf 136350717116456) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 53330676293657) (lf 3162411) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399019) (lf 131954818023496) (lf 34638710399019) (lf 34638710399019)) (lf 101553310987325458780586000) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 132507192090799) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 3391845) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 66526963769417)) (node (node (lf 117110136348821) (lf 2089195) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 2080901) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3211529) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398221003) (lf 7181492323)) (node (node (lf 8265006124671490523280) (lf 3506487) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860061) (lf 125358687682646) (lf 68723570860061) (lf 68723570860061)) (lf 8855446076609906933904) (lf 9150666052578913616040))) (node (node (node (lf 647199) (lf 9372022478413690945710) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 3162479) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 123709622493337)) (node (node (lf 87421443301523) (lf 17249050845) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 2080785) (lf 16040452267) (lf 16040452267)) (lf 48933166964805) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835947542) (lf 105565599039546) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 130307766132901)) (node (node (lf 55528088969251) (lf 3506497) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472877) (lf 126458870415456) (lf 139101174472877) (lf 139101174472877)) (lf 12544200349672429731860) (lf 62129722712165))) (node (node (node (lf 1712273) (lf 141303419347153) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 14967070923)) (node (node (lf 84628054252200188107210772) (lf 141304358904001) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783085) (lf 136349643374616) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 53332555800657)) (node (node (lf 10805829783) (lf 3277089) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023607) (lf 14631305280) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 128108608413863)) (node (node (lf 125906229436579) (lf 3195211) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732417495893667069982) (lf 17047535718) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 52232641372183) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6a70cc09f0685341e0518d06988f311c5244e17875e10d270ac38b06360ebc1a049419282014a709c379114538461e1838b1c1f37e446a4e0d8fc230ce6198a849c17170c704c0a30bbd381e30e889e9c0b12043a94e03890236c43a94e018722228a6ffc0a3124733343a94921924624826fec4b30c0137ee5458ccf0bbd37e654c8df792662a144514df5881e115a6f9c3c311a937c605183429bdf1d4c6198a409bdb1f846f5c8d1126324c454a4de989021d4c52185dc98ab03a462a4de799861d524feca8f13f90f9e236855309490f961f3805507c937960e883509a8f16d46a34de3845e09c26f0c55d0ab21d926efc84504661e126cac4d11b2937762b1805b0d6620826edc1330d0537662af849e9baf133c6ea87830c36211442180f100dd375600c84cf0f061e2442282389ba7157c2524dd1908a22426e7c38d1b9b00fc0824dcb9796192c5dc4dc982fe062c22a46a78d521a9a6e3c1b50241371633487329b870f741a74dc1898e1e0a6dfc64d0c2d36f636b872a9b77198c6134db98f2e1e126dbc4c90c2d36d610283509b670c342284db198d2227a6d7c22d04e20b643c24dad8c463432669c37919a536ae44982d91111368e55386231b4536a60fb8da7844a09ba6d2c22706d9368e5078d0c9b431784507ca0f126324c46cfca83113d3676225834c9b37346c44f49f794da27da6ccc6d71b2f131430c4d9590861e0a4d6c9ad1262364e54188a09b231f743b24d8f846a0db26c6c4a90f15362e6628a828e331c640904d8984221e126c3c49b0be5361610882549b0733142f14d8184220db26bfc93b143218026bec65911611c6638c86149af72a8451e4a1d950e28726bccaa1143135de17b825a9aeb322451e4d73832604826b8c95314c227426b7c2050f4a1d9a6b6c73f1ad712cc3b94cd38042007c18c8cd29ad308143d287ff0ecd28ae5478a2a9acf0c042274cfd8046007c67e4d65875a0d326b1c3cf0699255e186844e925f018449789569ac30eec1d24d5f8b3a1c226a5cab51a962aca6aecd2709e9356e12e834c9ab334d44fa4d57913217826aac70109e9354e23584d49aa3203c02d499d927226724cbca87132d353e6a288d49a9b33346434d4b804600846584d4989361d926a3c80f112534964098d249a8b30c44d74d43986228426a0c7370ee534fe39b87769a7b100c1b54d3b845e1e1269cc4c90f0534de170806e9a6b24cc51a4d33942a235449b8a9c9a631e544554d2f9a5a2762668ccd1114134b654b89ac9a571b3c30a4d29895213c2693c9f3147f2a5c51f4d25902a016a691ca8b12e328ec4b84d218f5a22aa68fc4970bd934764db8aa113ad346e4998a8492eb2a3c4ba4d19950a2a1c4ed4d1792662a144504d158f6622c2689c7ef1909344624a852908e1343e18684569a1b008c00f8d069a172a2452787749a13127402d4d078b8617824ccc3b511a924d649a89989a0b226c4d58aa114e5340e24885ec9a03206402d4cff8f3a22b267ec6890bc533ee0e9828c99f32af44608aae99ef2a0c67aca97152933ce4988a9511a933c63288913115533be32588b099db192c4574ceb881e0daa674c22f06d9339e3c788b099cb192c30b4ce38caa22aa670c931149533063238cc09947328c12b4cdf8dc6186a66ec30d08b1336e4128784936b24e44da4cd98ca2323266bca0f1262335654188a299a72294668ca83152e26b41a24ccf926e2852666c5e11487290c5368a1299972854664ca3b1365331e4f98cc5952e283a661cc5d1361330636c8614997f0f3c65ec205069932ee2548788997332245404cb798d2229265aca85150e29a2659c4b10ee532c639b8756995f27dc5368a88938f24ec4e34ca399462662656c021003e0d12655c4c9192932a64fc899a994f1e3c4554ca5951613c44fcc93713f1328e49a8ca19512229a64fc92312ea04aa64ec6611155326e25b86010aee1dca64cc9111159325e2648788992b192430b4c939202193c36c873299232294633cc671359323e3ca8c8d921e22aa645c31b07760d02644caa11491321e2408756990b1cdc3aa4c838cd622ba640c0b70be131fe24e85e906a60f6c63ec3d900b531ee325861498f327f454789e698ef1da43b385611022016a63ac7690ece158424f4c6d8b1231b2639c8530b1201ba638c7390fbe1f3a637c7390fca1f3252aca9315422952636c2e500dd31ae4138bde98d328fc633ca97150531964de8a4f94da293a631c21d043e30de61b800698c3025c2ef4c5f83b21daa62ec9351485316e069835e98b3086c1ae4927924e0274492800698af1dac3b287a904111a9e353805a98ab195c30b494f929e314e0298943924e250a628c8270ee924864908006989f02740528c4d800e014c4908a8f1281312e1ae8a8118932a844db4c4792762a0444f4c458eee2f7a621ca490ee531063f78c3f8786234a61ec4c90c2530ee2408b96987314d42384c3780c22494548894e986b253c0304c3391a230c64998a98985f29cc5508a80985b03a430b4c2b845e1e22614c1f706a1309e05e85f2984b0dfc4514c23840a1da2610c38b1689307e1ca8b06983b30745de863f17253076314862d172d306e60c8b4507162c9260cc37906fe2ca260bcbbf0c522f7260acc15182e2e9c3148baa982f18d43118bbc982b2ed45e3861f17c9) (q (ReplayFast.packedGroup 6 0x14627e2c4d10f153f0e398872b036a19d27e0c58b0afa22427dfc88b0afe224a7dec0470a3d3eee26286129f730ddc62d4a5994da29627dbc7e11f4f3e9c4514fb584be146a7d9c047024532ee1088cba9f63080c1394faf93fa14924d7ca87135d3eb6101876694af2a5c52b4fab82a6114a7d4c48f08e13e9e54a8a8290072004401805a929b25340304f5989663d627d2c6c511e1122627984f508ba12227d1c68f079623527d0c2d1059e0d727cfc091069d3e7604f83cb06853e6e0a783429f3322641b0494980a628b44a44f97912a1d4a7cac7e111a53e4e39388929f23222c2ae88909f1f0c64069837706c226fc3044f8d8ca222ba7a8cf5110c935c66b88060924b2494003494385f2014c4a189a69f17014c242894513d329fc4f44f89858a0b0c1ae4f8783b23dba459c7b30cda22ca7c2c1d304193e0e02381188a1f143c3b44f81808e19b40904f7f81a62bba54aca97152a234a7bec66d11613dee10e87430ee93de62d8872c9eef155c40f4ce38f66338a7bac7e117613dce1d684509ee313043094f6f842209a27b6c17d02a606e27accf590ee53dae239858f0a313da63d488ac9ecf0eb44694f658fde234a7b1c7ef1ea529964328a4994ca29227b0c7b31d193d7e3d988b29ebb132c3094f5b8a6e11c27acc8950c0d3d5e48a85b711213d564648ba89ea7219c7a8c8d31e9f33d45334d5189321d9240ec8111aa1206e40d8059103927b654789ec9e9b1d543ad873b09093d2e1178368949b2a1c52687749e9308d41b84f47898e1e22211c18b031e31ea210c42300d210827a2c4b3113e39ac3044f43953228d434788d502921c127a0c0d30c5e181a35bc4d30af6162444646b598ce0d02359c6b70d6a016a358c6b10d66016a79fc6c70e123cf62b486009e7710fc1b44f39831e109279bc59d104e1f844324f358c3e399265cc8a119721dda799c351069a057c0614f31881a3cbe072836a9e5b2304795c8c916ed3ca65ed8f2791862d9a792cb6f076a2e1a63acc7500561da2791c55d0b7137a639b8de89e430dec78fc32107de0d7278ec7af115929d653a889a89bf137c26e87029e373c6c3a94d37807234da78dc48117293c66181884911213c5e32a8d209e2b2b240374f138f421db25a1c31b06322d0a788c64b0be13c360f48f0d1af53c3e0c5861a9cf31cdc39c8bf69c5738ac73c8e6899c312cc44d8ce10ee52536547894c9e1b330c1a04f0b88da14f2784cbd70cc22e526bac7731aea1d4a783c89b1cf2180252fca8f14bd3c1618d8340948717745218756998f12042758cc70bb93c0e3f288d09e031f744684eff85ee21aa77ec68513313bee54c88d094832a1c2398a410ea53be63f784811def23446a185dc94232a1c50849339266234277aca87148125b6543896c9de723ec4574ef1922234c2777c911115d3bb6464842493eb2a1c4fa4eeb8c9230f2774ca9913760d7a773c0b7069d27064f189c09dcb08141344ee3802e133c079861a9dc31cdc3f78e049dbf12042f14edd8c021dcc76dca4f143d3b6653589dc9d07189c7414ed78c8a229a76ace6b114d3b4e049861494d729b45354ed18c4e3b3e2598ecd8b3a13aa765c89f1b161772664c2050f261da250aca1519920d0a6a0c4b31a813b263ef8e549d8f1e8c449435b86b61de24a8c95100c13b1625986069d871e343b24a39947628e2760c7e111a13afe24a87650ef611c275ec7ef0ea53aee0ec87549a9f353c1a04eb99532235275bc7dd0ecd3ad61dd88d49d6703243024eb187162282757c62d113d3ab66bc8a3099e733cc5414eab91421fbc6194ea98e6e38e2753cc8915253a9654f89b5068129965508a649d4702f40914ea19866228274fc8d51a2f345c54c4e9d8e0a235474dccf514653a66413873f0ee52a1631f8a850b3a18fc3814e9786320d0249bc93714713a5605b83529d2703a46df4d358c8634d26bdc1e9190926de6bd89b69d2319644574e8f8fba1d4a542ca85113d3a3632a88b09d1718d444f4e6f8c6e39ba744c0a306893a1e10d87749d0b18cc741c59d0e053a0610d889b0eea33866708a7493772a1c4dd4e7f950e293273ec1e90682330c6434dfb9bf6229273dc0e90241278631e89e0926f393449b8a6e937f288451d89be9cf3286c54b8a749cef188c44f4e759146362c7304d35872e067c4518705150b34d45424e73875a2352738c1e9069132c60f48cb094330bdc12c493b81a6067c3028a19127628c43824e6f833e1c12736c399114939ae6bc8a809cd3034c3024e6785ee219a732c5c30bb9398e6d88c869cc3170c2ef4e5f9b621d5272ec8a71cb731a43aa4c2f913630bc4524e59846a1e2a72bc2350f11395639c875493c30e5c452493992722782499ca99126629043aa4e53986238b2728c32106bd30c66188a409c9f16744324e4d8b3a21aa725c4b30eed392634285f49c8f11fc3a94e4588ee12ac2784e438b922482720c0d31c7f0fbc1af4e3d8d12234271dc68508e617d271cc21b0eed38de2e285c7189938d639c87e709061d4a719c795120622b2718c9b7154225a2717c09706a138b63f288d29c570c8444d4e299aca234a713c7391c4b1f7c3a94e238336027c07f4925952224924a7c94f00c1388625486069c3f034c3034e1d85460a7421c4c43896616744328a651542310a70dcae11182) (ReplayFast.packedGroup 6 0x117425e50618c9622aa82fc64d20bb03a430a505b8432085461b5059913e2f5a82bc5970e0541560c98454a0a71da43b2905185720822827cde10b71413617b8432a09703a41b55049876e411e0f283408447096c12c81c30445411617b8a3aa0870bdc4344d7f9afe2a02820c47303b21da281fd03f175618845cb503f8c3e189c5c8503d89663b7281dc7a7115540e609580a912be25da81bc58909a540d63c78782a067126c5d25031974a40be17b8e4ca05b1254238502b8af616e2814c2ed10d1409e3ca88aca04b03241b550238cca22ba810c95f1289407e45c8c06a03b1e6c4554f1595b63c52516c2f71459001e243800713d5406623385690bbe177404e84dd0a8a406280dc31b13c5406624389e713da24843a184baa02f068480ac92d12fd404e24185dca02322dc5ec500f8e6e2f42806d00d072a0e2c582500d96160e3c594500ba0160e0c1c78b24a0172c141bc8b0694eb0ebc53a500986420d72803c6e50dce004a802c57d0b0e147a801c3ef076a10ca800c59b0b2a253a7ffc5070a1a22327feccf71c593fee05f8ff987b60d3a7fbc0d30c113fd67fa8b0707322b9a7fac38507062b8a7f9cb150c7e2c327f8c399007e096a7f7c18303713fb640e805b093a1daa7f5c2df05c6075a7f4c2330f153f9e3cb87829fcb161c2c184709fc700ec01b86169fc3063407c4fd99fb23f7e60387e517e93f766038c0d17fe3f6e41387cc9fb3301c7e68bf49faf39e43f287529fab301c5fa8b8f076a38b27e6c7390ea52b165628c010fca2fba7c2cb0317d22c8c5d286411e8f167401f84f29d532fd45918bff1d522d72376c0690de11ba6376806b0dd1354e03380630de131fe0c680f498d731ac63f863f0c8a2bd263fcb970c862bb2635cbe515fe19045d04ad3891a1462567cc6b17c101e603c802495930c8439c821303be09ec1b081cf13790dee1bd8b0706fa2b8a1bdc39306f62b9a562c7e10fde2fb2561caf301a62d32550caa1177a18c457a4aa995522d9a55cc5f302c217b2556c0ef06d52aa646983bb16612a86314864315e12a5e05e811c94fb005453e4a9187761fbc53f8d4511a52a3e02b813c950f00ec01c878a8bfb278c3bb85fd06c129fe0f48c8a94fb02dc53dc351069e0adc1054a798cc229de3cd88b094eb0c6c1c381e9068129ce1f7837b086529b63308a618f4e22c251dc19f072610e2516c32107de0dec10d835d1a3a10ca513c1e71909288647c8f8c80372ab400d4a0b9552289a4eacab9144101f655f8a0a80df2ac44ea40298052354a01ac2d300f90096012803480930094024404b804a012a021c071008501060388040808b01c40224043805a010a020c02d0081011601680448027004c0374011802201ba007c00f00dd006e562801a944f2b0c00d4a21959e006a505cad300352756564801a80cb019400d406380c6006a01dc03b003500e601c801a80cf019c00d4037806e006a029c9d500a5001e4ea8006931b27544c64061945a0182495ca2d125526065168980928f29844a3492d94c224b2494ca7f1251262653f898892cb29fc4b2495f94fe257a4ffca91144d279654889fe8b9b2a3c2e6499f951e267a4c7ca8f131d256e543895a93c72a5c53a49c9952e27224accaa112b1254e550895292972a844a5408d93c602324e6c9e3139925ce4f1897288d328ec2344985947628820e7ca6d039d226e53e889a930729ec44d495b94ee226a4acca731135255653c889a8b9b282c2e6446993ca11a20e7c985039d254e4c181ce811b256c046494b92b20232030c95500c1251e4a9806080a7252c0294945928a014a496c94700a5001e4968006925724ac00349299252001a015c02b18fd3d163168f4492671fbc4994d758e6e35d26ebc0131bad37560098dd498c700c463146b780761ada771c0131dc532e639b8cb89c470e247114f23904e35b26ecc7911e8d31ce01d8c7281b700bc06d42fd80ea0bf217dc07505f5068603981a0834b01cc0d241a380e6068a054c01f015102ae00f80aa85f301d417c41f1804207c20f6c02103d907ce01081f283df00840f740dd805e037206cc02f01b108860188220844700c411144b9806612e225ec033097912ee01984ba890f008c2434485804612122cfc0770b3d010e00e80428083007402045a380ee168a2d0c0770b41011600e8044814f007c0534dd38f4e3a326a9c2ab1f0901f603e8fcc80ff01fc79145c18076354a2dfc02b1bb116f60158dd289b301fc2df44d780761362269c03b09a5135601d84d6894700ec26a404d8056128a01ac035009916ee03f85c08b7301fc2dc431780fe16f2060c07f0b75009e01380c08187009c06140c5804e0312188c07d06210c3e03e830e862b01f418a41b780fa0c5a03dc07b036d06f603d81bc809300d402441bf80f606fa025c035009506e603d81b898db00ec63640f3806e03ca07ac03701e903e601b80f881ef00dc07b423d807208f211cc039047103ee01b80fa893f00ac24f40c7804e031a189c07d0625083e014820e837701ec0dd423f807208fa11dc0390475129601584a4894300ac25044a78056129a106c0290419082e014820a841300a41044f6d80f63db2785c5531e153f4e7968f2887cf00ac1f34fd18f5222c27e7c6311cd13f3615483129f97067c1c484349f93011c0904fc78b4a))) (q (q (ReplayFast.packedGroup 6 0x386618d83b91c3134be18d8d2ea1ff22ec60743ff87fe2d0287ec3bd11a60a6c1d150f98ff6289a625c21b18962282845c3b5033e10d21ffc3ff17b5420e3148bcaa0f333d475a50338d122ea2658cc53220d11960ae812287ff0ffc5918bb908ca0e3c1c69033182111961ff8bb916462b7c55e8be9063641dc1dd8465211605a46089079136226ac4d989b518ba27dc4e38971153e0e941d18eb511a60a6c346892d12f205c48118b03196218743308ba5007e040c0808197210d05c60b88087025541e65dc81691822422c56f8ad1157a0c6c1dd8f0520920d0c53f81dd17ea272c54c8a9313ea271c1d283a3010641e4841894913a6437c4d1805d04fe1d144ad85c91b9622ba83ccbb92067408c58149cb87760c6c1a1809721162b7c5688abd1d6a234c342868d1e2217c42fa8bcb0c3a1994330847316062e9404c803f21be17242559101209225244d18f0503ba0c6c1d283a313a601740ba90e71e0d05a65dc83bb20fa2fd40b489b5153e2a3475a88a30d0a43f20b4cbb9077641f45fa831b0686025c0b48eb51532346c81988a282d30eec18d8343012e41245dc907d17ea422c56f8abd0d0a1a3483c85f10bea25144e5861d0936257c1d288a3174a274c0418a8b02e205a40548971007e040a232c3ff17722c8c5f4831b20ee0eec2338c1122162a6454989af13ea271c782834314fe2fd48118b03210643e418d89af06862c0c04c8b231e0a077482489f515be2b4455e90ff1292437c1d489a3059209fc3a2895b0b9211945e590610f4e1e847c28c0ca107025c0ec8bb9210618746e58661174a00fc2cb906908e613d2834c4f3096641a45ff50838be611cc24d8ba50c82420a885cbb91646119c60883bb1d6a3e8c469868d0f8e26c44d98c5d126a27dc4b8910b0fda44364628c06a2172ee456f8ad1157a314c8118b03196218746e58661174a00fc8819107059a44261628258a20f30d4882c591095e13ca881c17702da040a276c591095e13b26aac17b0d8e30d2658c6850be217b4658809708e62e94320803f1aa932c62f6847321c240745fa8cb117fd1f1e3428adf15a22af418d8f0520920d0c0ee8949012e268c78885f10bea2f2c30e86650cc211cc5818ba5013200fc86f85c909561f1c87f83a92203272c4fa8a1d09da1be430050ff82e6274a3e3c2c904fe439c3e384691305119e5dc831b077641f45fa8467153226bc68d83431146025c819c61d0c7e40cc2f94467877641f45fa8bb91d6a3e8c46986850d1a119c4da8a8d114643f630e863f21c22e92233c3bb177241f45fa831b20f2272c56f8ad1157a3c14824834303ba25144a4809712be268c2f885f50c3a11cc24d88a3174a2a0c54489f721fa02a486f803f09e2119c23289e2a1fb020c04283a913c60b2487350fb8d2a24b451449ad935a0d0a4eac01113a9422e18d83bb2115334e3218e00954b334c552508b9f462a6454989af138e422a87ccfa31a8a3e7287bca9d14721c1282bc68d20ad43d661888d2a1e71e8445650f18616224a877c1e5068d43b62c88708a1d706a408c50e9812e3c42873c7c504fd439624d876ca1c713d456a50e1893617b286fcf05209243760ee8c4ca03312542f649d3863641241a1892d010625e40954981918a300a1ffc31b20ee0eec5f48abd15a22b7c59186891d6a2a645498a9d142228744e38a3921ba0dd41c78387071a30445818e911796187c2e18f351cc2433c4ad8463014a03641d283a3039a24a44bb812b0d9205a438240d98c3e03640bd816d0e09036630f8e61014a3cd423190cf0b860c6c1ff82c9075204ac4bb897512ca24a44bd80d90e7a068430390190e150ffe1ff89d3130201840d08f3ea1bb1a2475a8a991a3626bc5088adf15a22af418d83bb21363c148489049068629fc60881d903ba02740518bf516063a445e585c31e6a256c23984630ed224843d3894121b711f45d2404f86362a6454989af12b6271c1d283a3039a1f2c13f804f03ca04ac86cc09d068d434618d8a99152626bc4e390d10749435e4628be0a1ab02941a350d38cb24172868c31b21220d0c04e812aa19f171c04e85dea19b293c4aa50cb8aea180223cc94d08f230d2864c7391671431e0508104a18b12a427550c38f2e34e2860c737190d11e64a084791249279629289e5186942fe39e873b124942f62e285c7124935566aa8dcea17711cc3b450b9a06a133c63a50b783aa0a2a85ac8bb17b542ce24f876a9a5f0ebc69750b18cda40ea857c5c3179542b65c783ef16b942ae4bb8979125224b43438478a15303a46db50a7a14a08d430d86e1211936de32b8db6a14b08d4268908ca147225464350a1858e0b3c129509f88c6278a23cc5c508f2177284ec4730ed5426e31a88a2a13312043ad50978b8a1d144ad4d2f81463f2c6978342a12b170c3025093875e066421a509186360ee40528342a11f060c22a508d8026003c01c508b8686050c1d25089807e0962828c7690eca07448285087810604aa842c8090ed5420e2cb9081807e13d283fc78d0ecd41f60f489ad1e0941ee0f4875aa0f326bc68d83431146025c30e85f0a0ef2f6c83ac8bb182541ce41c8782a0e311ac30d506f871e412618d9048a0db0d142ebc8950bae1d5a835c1dd03ca38da834c78f0ed1419e2e285c7124141962ce86410e05382631b8e08a0c7) (ReplayFast.packedGroup 6 0x13e5f4859d16ba2c0c0b48c1107762b7c5688abd06361a243198eb522722a6454d8a93153a284450e8a6b138e28e4385819302de44c45e585c30d8e39844ad80a501b2444c0279028849f2fa41c38b8f122230341c68b0306ea2d741658ba5049e189c5e59131088a412a127c37516ba0e34581866511621e3c5ff82cb174a2fa42ce83bb06360edc75a913915321b144fa905f14b62f2c04b84b3068e093c27943b78b9e2fa42ce874907762b7c55e831b17b61a343479137012e0edc1a38945049e27a424489f9118a29bc79b8c06804b2c8c0b48c11004a2fd45488a7f181a26d44888a9f048b3f540fec8c517b50096591816918220eec5708be9157e00944d889ab136626d469689f7138e25c451c8a9f13b23ad47d188d30d0a2f6c34487dd1772449c5d282450c3a454432085ed1606125424e80b1017601f402d81fd0ece1e8460687e1221909163428be90d122ee48938ba50fba0eec4668b2315c22afc18d82451606199489b85ed016202ec2398495093a01f402d81fd0ece1e843c7891d181a2ffc214859d085a13ac36284a90966184c5e542458d0a2fa43448bb9224e2e9434683bb16462b7c5688abd063600fc1228dcb08c6422c51d83f107e60bc465844638d0a2fa43448bb9224e2e94591803f01fa2e3c21689110df6303408185ff1f0909163428be90d122ee48938ba5226e091404b8c0d1b9e24440cf8b8e885b2fa43448bb90fba1a343428adf157a2e3c4888c0d0fee1f84496894912fe268c2168b030cca44dc2f690e1016212545d2807d0b3a070438481a100ba05b413f83a2885b091445490d90ec9091686c85ec804b2c8c0b48c1117d209145dc80250c3e18cc5e58dd3174900963448eb5153a28e454c89bb06360eec59191451606424464581d915be2b4455e80250d8a10b471f8b8f0b362444606442d94220c6c1a1809d21222b7c5688abd0bba256c23984630ed2437c3d390da804b2af45918c8b03ba1a2475a8a991422424456f904915a20eec18d8343013a42ac54f8939153a28e450e89bb228a2c0c04b913921ee13bc0cc842d086600941f8866d08f216445d2442d885a4342277cadf157a2e3c4888c0d229e405484a8bca848b0eec18d8343012e322c0ec8b2302d230445f48467174a1c1c36287c70c3a1bf437b86410c4e17cc75a8b03179611cc54c905f18f626ec4fa861316ba03242548361048a13ba3e3c707164605a46088c8b03b20eec18d8467174a01e42e788cd15be2b4455e8be90f8e2e3c48e87a1116219946e58b030d921b1c7ce819f13961a342cb8eb51d361c2a4e5d12b13a630d41f891068f8f05a46088c8b03b20eec18d8343012e119c5d285cf17d22444606859d14b619946e58b030d921b1c01f87c71d6a2a644fa90d920d11f1e18d8f9d191607641dd8343012e119c5d28adf15a22af4342868d0bea44ac86c8c3513e627e41768cf514de39343e389ca94b72fa489b85f31d6a2a6454e89f5147243643858b030326048a383cb2302d2304464581d908ce01e44668707171e247443087a114b618744584a5b964605a46088c8b03b20eec18d834308ce2e942e790490e922b7c5688abd17d245243328dcb16063e7404c819f21ee1a344a490df14b6172425586011e0e286c3a28cf50ffa234a87bd0f71d69452604b83bb16462b7c5688abd17d244dc75a9139153a2a7c2cb8591147224e48a48705004a314c0cc82eb18691c1e0b48c11191607641dd831b0686025c2338ba517d22444606859d22a61874320913716063ad40918a9d032628e4383515382d2304464581d907760c6c1a1809708ce2e945f4859d0b9e2b7c5688abd22721a14346868f226e19946e585f51606436404c89f121be35e48a544678f4e126c3b4416997d20e3c890846702d138fe2e18bcb0cb2434c30a8b5d019238fa012cb2315c228ec21c8b030326048c1658024a2a3187478885f71796126c3138ba492f71c0c0b7870a8b37077483590670b3625ec8a8509d83b242728a8c70b02de06828a7c42916062b7c5688abd1d0a40543828703174a064c2cd8657125a25fc0d0816d06be2d74074811d012e0d1483585dea29b1d14494514b895645028a4c19d029e1c1289ec49b21cd447604b85f4a1cf19242f650d988e6126c88e8ba4a1ab1cdc5ff41cd839a439a85fc1e921b242fa165c66d14c1013e18d8a93138e0e8c16583a5153226bc89e8061128e30d44d18979009e171c85e812b03ba43528a3c7670ed61e9c24f4d459a8a3ad28a2c38d1be1450e6a28342a2831724300513f85e61fdc433513d803e00841a3513b8c4e2e5289cceb51d361c0a89bc6850be1400603b9000a26b35e44f84d2f871234ba880d101164144ce3cd8d3893df27bc25c4a778cda29da898c0e90cb20482897c59d10d144b632a8c3c9ae703246b9512b871a38648248c52a253065c4a750ef8a421d9428e855d0af60c5a1dbc31b076e43ba893c66121c144962c0853ca2471ffc3b251218d12426c88fccf71d6944762ce9080a237267c13f511998061ce45f850158e0a1c0c0b581a10b36405288bc3af1f9536361088d8ca22b00fc27851138342251c4bf5111846e1e2a887c23106d1442e0aa8091004d441e18d83af1f960e944e489d8a0c700fc279906309e9440645d8b1287730c6c1dc4f9b8f2234e21dcc3b91f35)) (q (ReplayFast.packedGroup 6 0x4996108826ea4c712a465c52618b5e222292fc19f01fd497649e8040a4b712b427852598d12488444c8e08a4af37dc4ed525591f622b2929c6891cc9494648388aca3031e748c0524f8d1223527b2c3ad1ec949363a087431251492e16b8312a49303a469e524781d2194c695524585c208ea921c2e30475490617b83c31ea548fe67a89d8a47b06b43964faf950633d461f456f8ade3eba91dc991044148e616682c3086526fe4df8606a46f15a42d152358e1615ac2d0400d801a0d4a919c4811c0a22542f0504785ee44ba1e0c3c1208d48c63448eb4a45f19342f9522d8d1237ca915c98903dd437631c88a29c2f0c641b983f701ae0d7a0f2c1e521b934664518d19086928a61b983ef1c2d1a5e4968a290d2d48a60bf80faa44f1e74458522588f624a2911c3c322c148861e180a30d124882876c6c721d948861a189af153237ca90fc7ef11b53b7e31d8edea43b194430a4d219222348290dd14311a5486611c878aa42f1a1446a52158ff241ec2a588d0a4270f2423c5211819e0d7a907c8a3241b39ac303520b921636ca904c62311452afe34888d08013002455f520786f24482902c45f0a49480e4e08360939f035c30243cd925a273c1e6520189663d028ffc63f1bd947f64508d0b92b22a02006c3ad1f4d002e10d83831a162282004c00d00160024460806e9d03209c39f8e80a1270fcc84951fb872245828fcc6231cc147de2a285471cc947d60a38e60a3e705440a68e60a3e3195c30a51ef845a0c0417351ed87763e9a8f5c22b08160dba8f2ccf523ca23428f4c5db0689479e41c90c2a3cb33144f1874b0bb9396e0f48e5b1141478e1868272a3c3194484b51df8f0647763c488450471476e07381baa3b31cec39e8920a3af09bc13982d50625332e0f48481190e0d1444a8cca942b28542f151d585ee094a8e9c4b3007e028c31285c3136226ac4d989f71af2333c4b884f31bfa177c6e7858f0d8a1a140c991d18e6222a43964a7385ee29ca8e7c123023e05fc0dd4ead8b8637f47568e84a39b02948e5c48308f631328e4c9591525471e45d806ea38b060c0dd51c385720d328e0c7fb078a236a8dfc6470be139560f58e5490132024403805aa37b086c3a0836101aa24a28ddc0bd069d46e602b8055104146de3038edb0eed0f8e25a84b7186d0f861f083e300b546d61af91b39382226a6c4c5c30c4a36228d8ca9911a546be2e18625014628542f051ad88d6135a8d5d12917b546a631586c71fed469e0698b029c1718947054a2d876a28b2774c0d31dd146964328cb51141468e1028766a3430f0c1c381e92335467e733919d947e299a814c8d311a20f1c1e285472051466e77a89af0eaa466644b8340a32f060c03d51958a86121286dd0db0ea5464e1028809100e0d341a8815f00b546461e487fb11a5463e39e831d13c546160199184a31b192c309518598a646128c5ca4910cd462647d8e90a30f061407951858ae605ec61a518386be0b341b044ab8b9212ac3035181845e09ba8bfc099063e0d0a04fc3c3071226bc77a83490682027c04c8897063a1d543ab87f90ff611dc626517d922243ca684c5f10be6058c6844c7d9ff631f2628c73f18a145ee3af87610ac945e624b90e6a2ef0044009803693ff052c0d2897d13fe1a528bac1b5024541f61c7907ca2e720e43c2517195323ad26dec5af1b7945be4628f0b0d0545b630b85870b8145ae322862f178d438e32e88ae95b7127476146b18d3a2b6c3584ab180ee01c487146b195621ac28b4c5b50e69459e1858454a2cb023c01351638616223a82bd057176d458631e80a31c02319c1a1515f8c46425214cc1c5053209fa86cd0d9153545760e481ee9dab188c2e18ed50c09456e37a90faa12f244c4574927a12e1d1c49351598fde21926bfc8a10c46170c6bf49cd939a2a7a8abcc0322ab23145eb515391422f5a8a8c06b01e9453e6678982a29306d43974df1871237c289fc5c3161d44de27d912b88d61282894c6990be1441e3a38928a1ef34ac5e74ec983d23b22665cccb0bc140ee333903aa1bf1b6c36b908ca1b731744aa50d994d62192868c0970cbe17c2680c8171a0142fe2408e26a15705ac0d25069836a194c73d50638d5a17c2017c033005e181a021c93d0085415e45d8ba89c7f196c71f50498e7e278a814c59f00a6282280ac4731c4d3e16329905c9d370e3c1c38b8a9c7f1ab48704d89814617826bdc2e9089d32c632d869921c130f63278c3c95c340344504a5b8ee6225430049d38f2a22c24e5c64120c51f1e277870712821a343fa88d08e0f1a3c37ec3bf11a91bee2ce864120ca415c384868f22511bde179886a8b3728d47a19057128113be1de84798fee234a231ce9b11a100960128b40885b0b1c167825887ff0a9446943b78f46352212ac393033e10da127c21b201105a63a182150ee9013e2368553094100961ff831b157a2b4456f8b2320ee0eec0b48c11004a0e1c1c68b8f16062444606804f17ea07a43f788d315322a6c77a8997135e29ac6bd907b0eaa0d1c5ff84730e761cf404b824f1772120424190bf014a02745d2893f12521e6c0218945227e0bcc4128d8904a9093e33285f2809f2c8c0b48c11004a0e1c5c78911181a0dd41c68b0317d20b2c03c8ba5009e2ee4332824f116226c43c78a6b17fe3cdc06cd10d17b5) (ReplayFast.packedGroup 6 0x4582939c02125210f8e01983e2a0d70084835505b8062416a81ec8272079398e31c8e62a44718949395113872e488a72dc38f1cb501ce0399112a1733e6c85c52ef8e724bba786c3871e1948861c49220a1db189c87643c1870e0f0256dc80f15b54f1e3188e6ca20b189c88244ed8c4e13b2965c8452595465622f9194839b0a6c0e650b785b642da9a1c58126854a860e992a0a30f024c8c353c58a3a15ec2904dc19b824f0e70d800f0026004454353c18162025269bce1b1a6d4236008908c9c1f18d43448e0ea77f25cc50b53bd8c6a37e46f953bb88e61db29dcc49b0be927be41689eea76f0c841b053b5881e0da29d9c6891e694ec600a81ff1e65095e4b689970206360412b53af87863a5e1b98e96a75b02641a253ab8fd6253a9d4c03f0726096a532c59d104e299479153a781d20db29d2c015004d4e8e4138864a7433ccc98a801525d94e7e31f889e9bef18d46fb530d8c6a1a24986539d8776486a9cdc0a306ee0d0a9ccc3b514e54e5e3d4938ea72b02f41a85393a63a3f4a9c8c3bb11a54e3e33288b0a71b0a8c14f8252a717480c529538991f6408a97fc73725fd4e1e1da931d247e29ca9c2c37503d241ec6618f04a707198c2f85381890207642f1937f812e0d528d8c93111a546861e191a123613e5e6628a3f1f2d4df61138368a6f70fbc72853798cc602f47d95377996a229a9bac643113d4dce25b91a8a6e310d421c82c505f5269e21a843918a60b144d382faa6df1fbc468536d802a0744799536b803212929b4c31906c14d9e18c8a9913760d829b2c48126c71a246f752dfa5be20da98bc739262d36e64208db8a6c30eb49afc93111a94d765418737147e1d4a7dcc3191f714d6e00b80269f2f3e5c2ee535981ea4bb29abc66513a54d566968348a6a70a841538438a6a325ac082534f8e6e1dd292cc38924b14d363f287391c5a1d541d6934b83b20d329a4c1d104154d1e1ca88a0949b086c526534584e609c40e8820ca68711bc2515341829610d299fc65f1d454cf61e1831906854cee00a813ca6731f747b3533782ee253a99ac3c726671a4c46a53318d2211f42ee4c7d85de31f2997c7f705ea219a996c5c31d954cae2408ecaa6531e3c4565327925e28bc365532581460d22865c57721954c8e4608f14a64307fc1a94d77807e0e4c6bb531f8fde37aa98ec3b511a54c6e1e28432a63315ac2bb886498571e4c615503d8e7e40f298bc7df1cbd4c561a8808f1e6545861c891610146355a989c2a108654c4644f8c690ead4aa631692a8832b065421a530f8fca1d52986cdf911a137be3f78dee9def1f8477b530ba47e10d2984c6891d814c1e79b868914ce33d476053058b3a1204432919d0ea54c0e36293019af237f297fc68925fb12046f752fb93c626e462d52f989a61e0a97bc1230242023c07d4d9188e6364446852f58fba2232979c0bd0be14bc63ab8897068946b628f91ad0a41264e4c9822099f7100c02a834f02aa05641d5844f118e0b4c67d834c9bcf0c344454a7583d2379c53a52ef8fbe1f32976c36d248a0daa975c1610b7e4ba600b80c2a5c30d441a6815f25c14b9e1a692e587aa0f5c02d52e386a20d343b3876902be1584970c2bb00b54b7e4978a62a5bb234446a87f5077e250252dcc891af2296a96dc6710092146a96cc2e5084e01ac42d503d8c5e40f296bc64b0bd94b562b1816300b54b4e34188c902fa054c09e52d190861b5c2c652cf811e17c2966c5b70cb61caa965c799259308b43c24e478ff2391a963c4c30f114b1647d8cfea5873bac655818d01e54b06485830d11254afe34c91bea46718e491952bd8b6e245439a52bb804600843ad52b98f0a1e0c261823500754ade0298a5d0ff94ad63a69198a56722846348e26a56306743458704a55f062c07a52ad849e0d741af821b01a62be2127cbc1049e2d928a0c50d0b7d31f617a894e88bb11748a04009801231f21f0c00907c1437e00490dea2ef00248bb4d0180123402404c0091011464e00491929a13002468450a580124292846c0092119429e00490a69fdb00247f64065801201926a9c0091aa5018e0048062806f002401b40678012019a01cc00900713f8e0048fe28077002401d4a8780122a1a359c0090d652076004881c900700244014f3380123cca6eec0091bb934960048d248d4f00243534c77801231da62bc00918ad016e004805aa55733d44f188d11f46118434686891f154aa66238f22a54f0acc18952a582ae04f2951c29305794a86155828aa53f0f740ac834ea53b056422a529b916e22f4213529982ba06e235ac37906321ad445045278786236a234cc9b096a149c23452978b6e1e5c28d4c4d8c0e15cc3024a27990a289c62650a1843242843ba529581a218140b780fea527064c398529183ce31360ef8c4ca51f100c7a5528d83c60c741a2528b81a603fa80ec66720394a260518ccca50f03c41b552858f5e22d2941c91321c54a0638b85189a8b3514645527f807e420491b84f0a4fb1fec1e288d2a4f721bc39852798f3234ea666c481199a332a93bc667115535c63718614880335c4200527585e2079c1295273896644562409114a4b700fc92d4f0d875e0c6c786527181e20dc2937c1ad08ad49b616a8456a4d7103407a4ccb83d2332c44b8c86a4d305fc22b5267873a3f4a6c0c0c91b01)))) (q (q (ReplayFast.packedGroup 6 0x401e00984cb200d51be428946eaa131074a83c0e506dd5416267803aa9ff53c41b8942b2956541401b54f58c7a18e457654f1883a49c2a73c3c3086953960cf8be8a02b53c4a7a4ed78f261e226c7c0e916052b4e268840d0816539a2aac0f10192363c5818c0d0f121e2ca728ed7009215547758649091a53fc569847127b21544367853e8aab2c8c44e8ba50f7e19146918495205a025c2fa85550cfa161429f4ed781e21e2ca728c070f123d2c64b879308162e945fa9177202a3b5a6c7c0e91b7e133c6c7807caa0b133c3c55503845e1e64a80d3cd1e9553fe77586490afa2b4aa7ec2d7111d53ee35988e0a9f340b43b09314a9ef049404a54f5831e162c17294f3801e004c03e54f18b16063c1728010a18f066c86350158b0a2a0c2388a3f202953be077861aa9db0c1c14754eb881a34dc20594e9a7c20db2a73c01129ad5396426884b27c1538e421884527c153864488889056a0c3aa6fc58f112153764c48944a9b7207444654d9908223fc4784f5385ee3d4aa6bc4cf09a2003c01d54d582b601ea00dc013001e004400d54d3846e429430d54d181020372a67c84725f90ece1d99000a99b0f6c0dc54cb8c86495ca4454c982c2030a91bc4f1246e13d27b8d3e101de08c47b88036a98f09c413782b106255306a608161286a030aa60d4c10186531602d849d0bd9530602b81592981530e1f4805702b6058ca60c0c10e5952fe79980c300aa082a691c399007e229c6918100a97b25cc54f54bb873200fc65154b98f0a08dc6e054b785620c42a5ac57b09a552ce18786b6a963197ca1a85f0a95f07fc1a854ad99ee2662a55c85110a64f82a54c351069e29ec8bd949aa94f081c970876aa00f401c30d472980f2047c08c87290cdd52965ff8b23168233245fa54a386062232a50c1b50239527e16a8310a41b188c2e1920d1ced527605c834e9b3319a49d380e920963cc46cc8d36a9370f6c1ec805aa9333c4496b815f0ac2016aa4bc0bb00b53c5e4888f16a92b1ecc33088b0a32f1cd48cb872aa927089c01c54919d92330c53f548f855a0a3aa46c41b27e5522e0fc8768a9130bdc12a548783ee0d3281bc785206e1e22a42c3a10f9d446e1f7911aa9070a240085481846a089c3de43d3910a1cba1e8c3d307a2016aa3fc7911b8151f62018368a8f712cc7835313854e4c4aa3cc35120154b5605893829c37386c96a52e19c364b82973ce1b25cd4b6e70d92daa5c7386c97140099c3600221f0ce1b07c1437e70d90dea2ef386c8bb4d019c363402404ce1b1011464e70d91929a13386c68450a59c364292853ce1b214d3fb670d8fec8023386c008400f9c36003a009ce1b0025401e70d90068d67386c359481d9c362072401ce1b1005375e70d8dd69bbb386c6ee4d259c363492353ce1b0d4d00ae70d802a98e7386c6394c779c3631da024ce1b0091012e70d804a98db386c636405b9c36016aa3bc2a7079951d62e18d0b241151ce0f58c85054e0d02a38c797108651be2638786984b2a6468d8c2516b951b670d86a50d42016aa35c35103ee00daa34c15b23753b163168ec4a8a702f4a295467916e42d2987c739261d519615b820c93ab386c00989d4a8c7161c2c58e58a8c31f94948545f9c361acc40f545d9c3608148d187690ac24b82a2dc37f1141516631c889ea8af32246248e39112e0d82a2acb4f04362f7a88dc37f22362282972ce1b25c9514e70d91bb06a20024a28c2b7289f058c1f4544d8576512e15c8354a89348fc98e54478d123c0aa22ce1b0f36146c28b866d0091510e1f7911aa883184c30d865701e549ee436927aa79b386c1b68789279a1e12a1fc615287b023c079543b89621644279543985c608e2a1bc017002a129402c820ca86b386c35586af00b550ce3138dfca863386c24d90e10eca1da455c85630572016aa17cef316814a1648892849db712cc3178f231db6182229dc58108de14eaa16c79d0f09325e3cf8c96a85703bc1b8542983f23faaa13c01701e94f9e0c293e6a5a313442d792d0a84b056403d54238f1a1e12a10c639090213aaa0fc7910f0950763d893c8a83717443ab5419870a2c92a0bc9151bcd505641783e2a82706d4399511b951a24e45408c491506272467a83b50642266498e84ef20120e941d1854f028a1f844a092390396446aa08c7b11125503e39c8c2ea81b0c2c22c540b831e1cc2a04c0ed00c5501e3ee858f111150162e186211df1500e06f8062a80306b439753ff804a2c9a9fec2a9061d4fee114826ea7f3194430953f7890235d2638c2370f0927963448f03153629646388c6f14d62a6477a87e50e7237bc71a886510ce11ec2ca82c113c94fd62c38d36a7e708dc1b44de98b8618846f453f1964e0c8459253ef8b864fb68e488d0a7d72dac0f48b08a7d32dc43f78b6aa7cf024c09e53e596522c945728b2727c70df41f7908a9d9b12043198ecca7c3386c0079176a7bf1cdc3a953dda0662f3282dc6c920b54f6e2ad86c2a7b315e42a88316a7af039c30a53d5a19a3a629e9c22b06d106f60dd81bd02b2011c08f53d189ae4f3e28e851f0ab212929e6c18b18d94f2e0238272a793011c13852fd85c6423285cc0f10c29423670d908c9faf40cc4684e558f1e42e242bc7c11fad21563f48e548d7b215403688568d731ae402b86bca5231cdc97e51618c7a) (q (ReplayFast.packedGroup 6 0xbdc41383b51ec5576600882e503b222ec7f48e792bb21084af088af12262fd43ab8c5d1536304c5dc8c07288e2fa2af0c0111fd25782aefce792bbd578e48a888eabc339e40ec95df98222fd4aeed3112bb7556c5dc55d985ca3fa40ec840b1cf23f54aebc75717e93f5645d8c5d15363cb47ea8c12abab4c745c755d398ba2a24ae5c8a11821570e00c804d093e1d842a99463a8c653b60c781870d05518e0088d3705ba075a29cc473119214e446095c30a1a144427d849b092e2314035806d084e518c2125497ab8e17c2a31c06d00d600542f895c728c65724a7686e10da2525cad154ed8be2572430994972b96574c3db5497802a089c1b694ed03ea525c07a55d3aba2245496655d191765662ae4d5bb017e07ec02d54639cb2518c2c28682ab8f055409e55c380d6232403688c1084e109429c95c30ec21274add95c52b921b4446295c72b9f1ea4ad155c7ab8e1e94ad455c9918a01ac03684272b8a109400a95c92b8e57363d495cba506568aae3d4812b8e0db40258109022217c2ae4c06d00d610943d295a90b5e245439892d3088216144474c1d983a2e845e3862717c9571e3de948129db075ca768268ab8b01b40358015118a08d40eb9463051e015409e86830b02161472c55c380d6232403688c1084e109429c8019002a11cc25080570aa6156409e8683118a22ec37086d10b16518cacc958d0f5e244444788af087617a4ae0c34f2b45392e5e58bff1c962e92ad1c02516ed4e165f993851815358618d8d60a70b389c602503d87764e1229cc8c900da01ac00c84732b461d8481e852b0b0214e42bc8583228e127c28687ab0f46230421295bb0c2622ecadfd5732b7b1cac222872cab6f047c0908159018956d639f8774ab5f2ecc2e18bc4ab57303c6058c0516422d6c5fe95a7904e1cfc0055455a8aa2c5281ed5a30ec22324036806b0032230421384252b5e56ac3d0914700b256d436286e10da2231414781d706ce22ec02b87a70f5201e43d0801518263034ad3834d018a40f408f861d1d5940f60128b6116ca2db45b795b9207a2ba2ad3cc132b4e18746068ead9d5a2f2aad5c8c92b4601ac03688c1084e10943b084732b5656dc37086d1118a56b43d584992b7622ecab9d573004a56e2addd49b069956e65b285c316c556b600c849f290256b2adbd5af2b6b01ac00c8015118a1a0c35e813d00ae127c27d85090b1956ce00c80150d0604f402b849f2b63143427d8612ab5f1d840368019118a1e4411a849f2b5b075c02c828eab57232446095a30ec200643d187a5093e01ac00a8057027a016403c806d084a22ec21388c50d060a3c37086d103ae19bc1b395a7069a56a60128f2cab4f558c21e81212761568e464806d00d6006400a8473094a0f9c02680570a1a04f446084252b46569646088c5117622bc34189130dc2304c509ca132b1155eeabd8bacab47232403583e7002a00642528057027a11cc46088c511761a0cad0c6e10da25662acfcba51646301c6098bf517962ffc5ae8b030966215c10d80d30702515c51e559d9cf21d5c42b959b967207a458d55999822304c8419585113d565e80688a6ab2b227c5f8558fab1e304aac9cc1126222fd2ac8c30f1236223aac7cc1116462fd47ef8e5b168156366098c0d17d22e946038bff1fb2467479b4ead97d22e945dc8bff0d123ab273cce7917da1cfc5f5558b97d22ee430f8bcaab13562c5e55571aae23022ab9cc13182a55ccac49571113e2a0c662958b97d24ecc5dc557198062ed4ab88be4ab132ecc6048be30d123b2aac3c7391cb556165418a3f1fb1420e5f490831821560e62e8a892b03227c608557f9816303cabecc05262e2fcaabdc68917b955e639c93109427284c62e8fd8aaef2efc5e28e27178555d6aba957715de18ac5d555778c3e189457a5575977a2e9c31b8af0aae72ef45d38bc5178655c63448ef6aadf1a248ff556d8d122e02ab5d4250e5955a64608c12aacf1f7c39c90daaacb12cc2e184eb13f2260aab1c05700b20faaab0c1231fa201e2aafc39707222e3c7fd8b40aabb2454a09555b8c6a188c5f486cf179555661fc83fb1869555e1028354832f065c38281790205555610c955390661dd206cc39921362a0c67a8bf5288e036280ac915036a194c80a845919ba0c1418595510e5e1ccc6e285b500f2016c0b08122aaa31b6c36b94f2a02b194c0da891529360f642da91690e66386c36d86d729e60c1422b9015111d53ce00894f2a2d324548b453d58e7e4f52aa7c7ef1cbd5536180954b8816115aaa4c30d0f3209c2648c5f50bda025c30e8c910685551e245851b2a8b1544238554380b65506a4d949ca7f707dc9fd553f871654f668b8c40aa77157ca4d4dc58b6e3712a9cc7a528b954de32d951eaa6b0ca44ac55338f061e2c3c98238aa6303b430d552f88e633229bbc39505ee4ddaa96c64d25e554ae3269527017a17c42af86b307c228be10083548d9b24bc51786ccaa5323c445b891eaa4f02f491753778c7e4ddc72655258f261e12a91c3e70a35548637386e52119547e3c89430a33f3b243ef919ea9ff08dc1b894ff0c223fa2a8ec3670f1527361dd9391139a0e92a8dc0e906dd54661dd8f94aa2f19247dd5515809609a2a89c41b083a004aa88c5f31572009aa87c5f5021617b2a86c7130e1a17b2a85c30104d1) (ReplayFast.packedGroup 6 0x102cb1f96430bd25914378858b0afa56643d78911111e10ecae056458dc253aab21d6411dde5662b20c6e10026003c7f1563fa2de58fc3d687af0f2a24440279245115e1a0c2f49630ac7f45bc2399599081611ccb1d963d8c3a588ab1dc6150c264f84b1cc0ef099600ea7eac8c108e63f52b1bc4fb2c6558d60778064ac57571c2f856278e221c4c44755958f2e56528b7c06b22dd3db646088730a7201b403482e505c20b5c78586832b8e17c428696272c563db432e86470f6a5656b19878a9edb3c2c34195c70be2143423995951e2219944548f6d08b2055c09e801709a61e2cac655958a1a187423987b5122e1e2c23584a109a619347b695692b2a558c22c5595869e0d441d681d9158a584c54c8ef51a361d6caca562b8a1a571c21096312c5558ce23584d2ac633c44332962f86da58b604980f4ac571ed43c5846b007658a6049836cac4f21cc03495c70be2187416b82e500da230423996250cba588ab12c61d08e6586c44788a92c47304444f8a83147e580aac3c02516de2dac5ba8b7316122c9c3f29586ac3f2dbc5b58b7325662dc2b0dc5090ab216e2b07c3e5057921ce4648872a4331e7490c55dd8c662ef2ae9c21b18a130866108b5906e62e2a610cc19184157466038c0d2c062f2c5ff8ba5147a322479155a59cee18e45c94a8faba6580a439c8bb2bba5814afc83e70a7211cc46095a5030e1a04b00850d0a222a3c2c688730f5a1e6c35e48738d02184c4608187084e21cc35e877d06da024c969960e951f004c0078a8f094921ce30988c1084e1e5c3d8924529d21634439872b2ba1569646095dd07ce14e42398683031e109c212961b2c3e14343cd87b325da56949f0561fabba23041f38683031e109429c961b2c0a0134253801300b21b442c5961f2c432fd45dc8c07174a304c6068be90e724d92b0fc9110f5e223c105843b2c3b0d34ad1561b9182063c21384732b4234dca7455d191825742b0ccbcb182258546348e76ac2b2fd46038e27181957ce60895f31681571e04895c69d03170c7405571982a2ed46078bc70b8655c2afbc0932bee461ab07c09301ea57deae38122abbb0b5c17082e500d257e446088bb0f165774b07960d081611ccb0a86c52bd21eccaef89130d9e22bc38a866b08b257dc1d696132c2f2a6477a9602ac2b0f9c23986832c021eccaf44e2597e630147128c0aac272b1446955f580d201b4afa860d0de15846618931cac1f577445d95f905c20b943c588c105ae58143d6888f121e577e5fa8bb9174a304c5ff8fdf25fe2fa2aeed5f905c20b943c588c105ae581423995df0f6a1edc28685112c1657740ec8268abbb57746088e790c262fd498895bd1829577e17288c105ae581460895df2c1a102caf188bb11823cb45dc8c1316822d749038be8ac1b11ccb05c8c111763f567ea9602ac132edc73b8bc8ac0f2e7431c8bb0ac073f646095601809a129c00b8a8eabbf2304aef96012c061082b02c5090ab2129ab01d5fd118211cc1a681d92bb9580646095df084257f4afc82e105ca1e2c45d806907ce1a0cb0087b1009a0d3c00b95c6ac0311cc16b82e52bf21eec28685090c26578cacc55fd85ae0b94a4d843f0ab2223aaefd5f905c20b943c588bb11820f9c239840b2bfa015cafd96010d064d2caef5601a7ce0db2afec473094e1ec4afe55ffa5a61cb2afec8c11176561460855fb80ae01641f455f989f611ac0264539919214e2672c1fb057914e629c916f00220b7469b8ce50ec2075aafbcba3180a2ff45e48c0b16022d6c76dc0d31db557b630584d2a8c72e8c6028bfd17924aa4605516f831e061c8b74ce5918a230423995ed19ca518c3d987ad1176570aafac40b2bdf247445755c3abc2102caf45463ab8601a417082dd19ca14340eb80150a723c2ca3185112bda230423995eeabe72fd46038c0d16ba0de4959559398222fa4ac995f18c862c0aaf7c5f103b239e40348c112bde1bc40348bf517964c443ab86311faa2c0c20581b525ed57be60881d91cf21b3ca4bcbf517d2564c3ab86431faa2c0c20580bd2bdd518ea4b868299cb57b429c8f0b118201a4ae18019002a11cc25084a300ae156409e868328c657c40ec88bb00d200547968bf5180e304c98787e518ba2a6c716931d27220eb45c78b412376102c0fb80f319ca567aaf8c1d911760b5c17287b50f76223c0fb8c112be21b3c48d840b2bdd57c673c8bf5174a2f2c3169310abdb0b94af684fb1fd157b629c8f0b11820b9403495c30032005423984a100ae01642ac9463027a076434188bb1fd2134c36786110c1617c4af687950f3a083c05e8d5cabd72b14af58bf29abb2fd46038ba518262fa45918b03181a4c3c2ce803f0c823572af6c8bb03b20b84af687bf03ee0db4af7c8bb1e5a30445ae8c1316820eec35a55ed83b20b5c1728799111e083c48d843f237631acac9cbf5180e1ce4ac955c39192570a143c28703ad57ae60287df1815561660995852bc957765fa8c0718221ce4aee55e99646304c5ff8c07181a2d747ec821b147a322462855e798262fd45dc8fdf124557965919347171d570e29c95c30ec2518c4628f0aabb32c8c6088b41071e2c8c5ff8c1118962d72ae1c5392b8613ec286801908e612941f394ed00ae518c00a813d0d06231446095d8abc32c8c6098bf517fe2ddc6038b8f181a))) (q (q (ReplayFast.packedGroup 6 0x184c8c3811104d13b4e3de84fb1da556f63d294e996ee2d7419095d89da7186c30991870ca656a2505c78d2cbe1e2cb2295050c3a3b4a2ddc681081623048b784450ec214e4505878f0f521e9c11d96590b7653a4ae095cea9d30db41a693a106a210fc08588ae8b771e3c3d4823b0f421af43d387610d06571c1a885bb2b9e244c457866b2c5d16ee341964d2c72194497693e70c1e015c2dd858c94171a0420588c122de11143b0853908e656f4adf95f529d230445059663acc2304a505cc150da2004c007801b0c46282ab30d643113d591e42d93c2a9d311cc22287610d022304ade853922de56fcafa840b0f4a1e3411d916f081656a436894e8abeb53ac1a686d10b1615f41a883ad087610fc60a8097111e55c4afa8bb71792170c6d055f5abea227aadfc40b0dc253caadec681081623048b784450ec20fb4b2596472cbe5984adf8683024a518eade87ab1822518c60896432caa56945c8862d174d56f623987bd2ae6143428495bcab7f11cc78585792cb214343d595beacc31e8c3d295a9122a3f0c2ac85af0026127ab2fc78d0f225976b2b9644acb718b43118b90acaf58ac5dc5647888a1d848b786810a72592c20588c107da591cb2895b12c9a58e430e9657024a1a0cb2cc55308da127ab2bcc132cab590c44f9654ac731854b1c8612acab2dcc6018c09167a0c6c3f089ccaca703a407780370cf211ac3095651888a1d848b786810a72592c20588c10f461e94b2695a90b5e245439884410366578c97685852c9f4f9c341564da7c2170430d564bab76154cb24c3512b8e1a0ab23d16f0ec21e34a6b861b0c260d9c074861d2b06591660995812c872a0c67a8b772c6f301c60695191681093e5a5824f16213f56a4d83529edb453c732468191763db48b788c1084a01b429c82d705ba0b841728421088a1d847ea84950936127403295930be257b434080950c1a03843c586f10096589c134865d0f79564e05b80b507ca0af402d4fd59eda1b148b788c1084a11147ea87a10f1e1e9cac9963597723b74b15cba50c422f2a76ecc07174a30345e58bff0966170c39f88271db957d65418cf525aa234aac9c2e108421b3cafa836c9fab45bc460842505c20b9403695932c5658dc3c58fd4ac57564c4608f6d0a7245bc2128421088a58ac28684fb091e58d430b562b8d9e45bc21282d705c210843b093a72c5558fe5d08be517f64c1c604562b809609a4ad1559391823db4362916f084a0b8421084450ec2564c1b680c9182258ac540962dabb6227ab15cd791772457c5e5562981660252ac9c421274e560e98a836ca92f2ee45bb8b8f17d20ed47074f6da2de2304212806d1e1614e41708421088a1a0c45d8f6d092a58a403253c19f4e4b5660387e118193b6e5d88ba716922e445d78aef1db62eca967cb7d16f22e147918b88a2df01ac78594ec9edb230421084450a72109403682e11e161a0cb14842500da3c2c34195c705ae0b84172876100ca4b4c09e846b091e124c0ab878b06a63db47ea87a12b9e03048e84fd597722ddc6038b8f17962ffc5a08c1106360e2c39f94749edb1084309861b01d2012c13488731abb1944ad1487390e62dd45db8b8d181e2c0459f831b075e47ea439cbb916ee2e3c5a08b0318220c6c889455580da107a222c8c9117621cc8b7853911823f54a4b8445084e3db42aa86cf250611cc6ae850d091a019464095f29abb11cc5e58ba51822585431695828aab45bc222842700da1bc42aa8f112c7e109c03686f105c24b64239958d1e22571c325879d0f1636c4308950527822fd45918d5d03d22d022aad16f088a109c03686f105c24b642aa850d0c161e2c3da4555a2de111421382d705c211cc2aa8511091a019496787b704d2076496a9592a59f4b3c6554db1a5e617c4a1e80b72a0a185a2aacbe9174a3044b0a863f1b6111168b7840b0aaa57042aa84732c8a111428695990cca58b46a9c79d2b1911162aa916f2c8a1bc42c3858b08e656642f888af088a590cac6848d0f6658ac6a956438f361e743c5807906ce0484b1653eba7d62c9ab16cbcb17d22e945818c0d1646580c2ce86271a4f349c8404555881645bc2aa92832b2a58c4286865f0f7e013c341962d19d21ed2b18d16f2abe3c2c2bc95bcab2b191cb1d4555881645bc23985552b2a5664b18850d2b1958c6aaf85f11e1611b402780670f6658ae04792ecab2b58ec286864b0f691556205916f0aaa561c3cd804f0d06557cae39631211a1dfc3be858d0ab216eaac3c4732b31557eb1586828aab102c8b7905f2c763baca6b864b0f7e013c30d94ef045e1a0c9f093e700ce3044581955f0aa9525e7ea88c110e645bc2399497122a561c213806d05ca0b8416b8f6d111e1b3c28495952c861ebc811959eac8745bc4609587084e0b947b6949705ae3f5448a888f0e2e0b5c2398c11151e1164afe962596ba0de45a05587a92e3f54460916f0816561cae0c6d129e5561e4398fd5292e4a0c48a88c122de11cc966804f0d06571cb1e9128a92f3f54460887322de14e4ae0842700da0b9416b8f6d2c36223c488962522de109c03686f105c20b94ac38c110be2525cb1fc4fb091a32540478064a92f39e416b82e100da11cc2e087bb0c2e50f4084826903b2525aac3c7990be21e2c235803b016e561aae0cfd5118221cc8b7853908e6) (ReplayFast.packedGroup 6 0x1a14b2f96650c3a1c7c38d871d2cd24a8a8a7cbb516e6300c5e38bfb167a170c732873f0636453ab34cca5248e186c0c58425061611641d69666942b2ed45b98b1f15fe2cf4051838d06362852b33d58111aa2dd45db8c0f167e2c0418d91faab032a6468d9580accb006430992a398225954adc965d11aa0eb4ac3830b08164a8aadccb6316c256e43108b64acbf597c9239582acbf30441a696551ce659765db8ba317924cb6310932cacab2a6468d964dacae227ab25c6c32b4658be0b095c2818f2a3c3b08125018e1a642f588c12c9a58bc1a895ceac7f1ea43c7802516de2dd45b48b6d16e22d84b1f8ec0ac5f1a8c34c85e50bd6126c3b0855f2c961ef4b2a84210a22591460b84a30c2658ba60bc06b182d59561a896452caa4174b175655ac8a31acb31564b8d3217ac3b087932c9559461a895c0ac9b230409280c70bd62a3c34c87610f4a592e1a895a2ac8b300c6078be517422fec60495192c7f3d3c79b5619980a2e8c5e48bfd1e46302a288d49b2aad031e5478761024a157c2df9141228e144427d85090f221eac3d188c11176031aadccb632b723b2a063c55f07da031cab9c4212b7653a2063c55f2ae60584361805b2c3256ec06280c7011e371ab0cc9190e660604a12842505c20b7416b82bd07ca02bcb07c1d700c955ce30986bd0abe11ccab9869f00b6583c205840d2c3158de31e862315e1586633e858d29e5583e48c8733030210941a882dd05ae583aab9c6c32ae6570e0b1835299af335c73254cb872e532aa09c90128252a3e4628a8eab0f0eec1da8b28a9fb2dac4cc8b82951f049433d8a8e994b0b94a7e4a8f9182049454786a30bca17ac34c855f0d0a11ccac38ca50f5a1eccae195ef26b3526c1a74ca5ab0e4d64092855f151e179446086a30d0a11cc2508019194a1ebc3ca92451dde1094210961783160db2ae1c02516de2dac5ba86818fca1a02ac3c1250abe44dc54785e51182184c35186992b0d4d66092855f226e2a3c35285e51182184c351946d0bd61a64342847300da01a417282e12c36570c00b8019091a1e2cacc9359194a24448b15359884206ecaf787af00f2048c9ac55c3824a2a3c34c855f226e1794460861328da1a8c23984a12b321eb43d9879b2b8622bc21082d705ba10fc15e95a303f629f403255c38816578260bc06d084d16eeaf595c30b762a0c44f8c170ea6317454d88d117ce18a45e445bbabd616eaae1cbf1181e37bc6044a8f91762a3aad0c907115d462e5d6932d17e12a3e092855f094e144428685bd2c0a1a1423988c12c2e063c547801323165682547ca8f0f5a1ecc3cd95c2951f304c16b82e500da063c54786f10e1a223c562d61917712a3e16b82e50d0a1b3c361816102ba1a046088a8f158a1ec444781231236102c7fa561788e604942af95f9094e143446086852316184c460868522de3f7c34055bf864251d28c5c7ad194b3294609516f976e2f246078e818b86188c7654ca5abd61a06b0b88d08b7728fc67a88d11c49049646288c9024914e617b88270fc2462a222d5891825049645d8681088a1d844608125093a16ec29c4a0b8cba573a2ddca0b2b9914e62228125093a1254460868122de1d8429c85bb1d02109c0328ca52adf55bca7b551996e6300c6078c092a322cf2a7bcc112c4a2282740c49d093645bc3b08a0b1d0253dcadf9630a9ef1e4cadf95c09d031d8424e8a0b0816126c24a916f07da3a04a7b9631982258be6038ba5181a2ffc9548bcaa9ef417cb1d95952c9a31ac60985e900ce595407794f69d031d8424e8a0b0816126c24a916f0f26591c0338e812b8157d630e9644ab83304474acb7718262e945918b4125aa2f2c1c7862d23d93a06a6b94ee8b771114092849d092a2304340916f0ec214e41f687a50f1a16ec213806529d23296a4d8e948b77230422287a5024a1274340916f0ec2102c2dd8a0b16ee53cc3688024941700241a645bb918211143c687a5024a126c340916f0ec20fb4b28964b2b5258c430e85ba8f8730445d28b2316822ffc5e58b030966380401f8ca48b77304444f8a83151233d44e48a4f16ee301c6098ba516822ffc5e5831b0776234c39f84b30ee61f0c1d1412591821a0422287610a7216ec50587a10f1e1ea43d381252b82568c3678e80ab831b148b78427069a526c21f8493115e019430e8351015e27343678edb9dba3b6a4e6cc0718262ee45d28c0d17fe4c1c5f44125a2de109c0368f0b07da1a0c09295c706a22732740cb77180e2ee46068b2316822ffc5e58b5d06363a024e6cb7718262d0496a831b1399461e30d86130cb2461aab7ca8319ea518e5bb96371825282e46085bb22de109c17082e500da1a04222853907da282ca3195c12bea55bc36794e90f565972ab7d56f0f563b4aafecbb5180658fc60755f58f221e4c3c5846b09a6576636795a2ab831e943c694e8aadf57640128b43164d518e29c84450d0223042dd8a0b22de109c03682e105ca1d84a31956f2b821264add55c185ae0b843b087bd1dca0d34025949b092601940578350ab7b023c1a8556f918245bc2dd84270d0211143b095fd0699518e3c687910f1611acaf684d30c2234ac769cc13180e2ee46088ba5181a55bc5f44a0ba2de109c0368f0b05ae0b84172876107da1a0c09295c706a2282cade94630ec23b4c3d585c10c36)) (q (ReplayFast.packedGroup 6 0x588e5b98b1f17f630245c58a2d16b1009e45d8026ac3f53740f650d5a1aa2d22af9cda1029e3b2a685cd0b113d524e0478036a1ab0fbc5bd4027918a009a75ec68917bd35d61bc839115cd32565fa90d51d791efe11281d6841f2dc475a8b3a83eb04ec03140d9abd6083a013c0d9018e11cc01388c103ea1a1434041f58f7e230423981f5192a143427d879f0be2524c8bb95eb17ea2ddc6068c0717fe2f2cb118b5d0642209cab385fb1ae94b0e100834ca2ef1b3c3094c9588e612842ac8c950c8e57c264ac04f08e659cc36795f083eb1efc46084732586143427d84970be256643098c950dc61b847f1808f22ee08941b4943d0176016c0fa828103ad524e1b58369011e524a961c8c12cdd1efe460804d0a1a129402b95f908e61efcb44879f0d7a1434afc83e72c0a11ccb3d872d0b1a1a0caff8919035a112cb3493e7012247ac1a795f29b3b170c86d47bfad0e58f22ddc36b06d2098411395bd0071083e60a95710b76227c5418a3f1c4a1d4cabd402781b2031c460820f0f7e14342398d9d25865994894802706d257ca013c7b70f7e11cc01386d50da2591c11b95f2804f142428696732cf61cb47858919036601b40da8027002a023c1b58238a587568c6cec7bf041e125c284850d0f6e4b0cb329129017e02dc02d8d9d0efa3fa4b3986d110b60b7c03281fb03ad3fa62c28f0a9b3b142427d850d150e3fa40fd867f2cf61cb46ce8918a587083c3df84fb0a1a1edc23996830cf617c497980b725863fac3be8368a5874b0cacc54a983f6075c15683529fd73964543420f894a0164239961f2952083c56287b70efa1efc27d850d08e656c430b86e30dc2591c7f58037285657caa54c3e70b7a1efc239968b2d121424286967b0d0657fc48c8015012252a2b45d68308e65a1e60895db2c455a0eb4587beac3f129402b85bd08e65a0cb0f96872d131b3c562568787ce11cc34193e706d657cab0fc4a500b21edc3df84fb0f164d2402b850d08e6587cacc861701de57cab0fca87018a08d4608802528f2587ab41c4a500b21edc3df84fb0f164d241f385bd0a121434239968306a23fa400a8fe315893fa65438fe92bfe1b543688010ad071efc27d850d0f6e11ccb419687002a3f8cacc568789f60f9c2de8473150e3fa4b439688ad1711ccb3a5689ab8e004434186e12b315a0e3db87bf09f629ec00a9682ad0f5664b42c6e32b615a0e3c58de5150d036646280d8ad031b54b3d560d835a4af2672c0bf016e526c02d8ce500c54fc61dd83a89fc7185c0478fe29ee7571c1a94b4396864fc2118c36b06d200dc11893e081b322ec46080c72c1a0364b4087b108e61b543688f72ab0b4f841b54f73a9e6580c62e8a9b1826301c6088bf52b0a38b448a83051ee55a06460960d01b21b3cb3fc4732be159de578862d15d957c65d28c11179618b4b11558f908a0c14af140d99182583406384730cf659bc28684fb0f2e1ec473c80d92be23044ac7962325e6576aaf8cc1117d257c465040d988e6036462a959881b339e433d847301b2125c2f8960b2cee563ab3ecbe515fe18dc5da40d9977230446098be916460364581566f88e659e260ccc1918422c92914c12314fa48a408f468197ea301c3408c12ac1b2304239960d0abe1794b3291372c7b184cacc560dac1a230406384732c7a2454b3d804f09420134b3785592ce6187432f8ca198222d74b018b0318ba0e14650567b8a1a1424395563d88e659d402784a10d06015c9f3963cacf32e946088be90c7e588ab1ec4732c7a11cc30a9598acef0dacae480b7006d59d6ad89598ace71a0c396817d2abd59c63238d2aacdf013c250868300ae4f9c1b5566d83d22cfab35c305111d59a6007813caccb1a642de54fda9fa23547818f24a7cb4f9459940c79192031ab31c6d10b1958be8c6962f0c2d59863d087ad09410b7616e82d705794cb65da8c03174230245e38c0f0c424cb2b2fcb470c7e2d3ab2ecbf517d22ee431a9310acab2ee45e5963719ad594e6038ba517d2303460891ff18253af65fa8c0d1d7a304ab26cc07181a30446f68c12ac5f1b849f055b983164f82920c7e1104e4902063c8c5018d45067408bca8bcb17948a052a39d6a304a092c3831895031e092867b018d35765918b41228a2c0a547c69f00b528565db85c317910446367962f0d85031e5478761024a157c3428473018e005c00c846d08d6123c24a88c111764a8c088878f0f5228546ae8c131772595c6038bcb181a4cb62e18ef69abb35743094a158d0a56ec210834d27420d441d690d313ab025c4ea88d51825275654c8a111772595c2f14111917623043b0855f0d0a11cc9968a150f7a56e4309861b13aa062c60b80f3084e34dc08882d704d156e660896552b725974ab9ceb516763b0459c49d591821af445d86130c3618740c5965306ce03a438d804b2cc6163413482d713a928563c995c10c36062c50a92d9182e34dc3c54a158d0a5704609957308e6184c923861d2cc22dcc59e83bb142955ceae096530c354cb6342962f0d864cb4add8420a65b0d3499692471e654cb6ab98bb717462f249968c0eaae739cc54c8a111a3659345da8bc71742188473252a3818e049445d88c1151e1254247846b0ec2157c1f684730f4a1e343d092a32ae5453e5da8bc7174218848a752a3ac961a7c02d8019248a) (ReplayFast.packedGroup 6 0x1c0436795a3110b412c9d047c398262ee45f4955b0d12227c5418cc519ea178c9bf88d48e03127c02b96592b661a0c9f3861b06e2128c036823a84932304013828f0f1a1e943d188c50ec211cc91e849d0f8622146088c1d16ee304c5ff8b23174a2f2c5f49593171e12cc44f83b5072a2a0c5448a8d19ea27dc49c88d509d613c4380824908711f0e23987610f461e343d2849d2bfe2ddc6088c1316462e945e58b4107760c6c1c7862d135a43443e155ff8dea173cadd95feac8b59dc8b586311725586e32f92f2abff2b7c55e8b771822301c6098bff16462e945e58b8f0c5a12cc1da83952b26227c7d38a8315122a343f587ed19ea27dc49c88d509e243ec124956f829610e2980cc0517862f849298bb0a47b009c14787a32cb223043c687a5047a23143b08473247a33565bb8c11180e2ffc5919657215e2d0418d838f2092335291ec351012e571c34186c517fe2ee45d29657179642bc2f0930114190a3e11e88c51182009c14795ff247a55bcb21961b2b461e4cb239644ac93161c251564796ee304c5d292d517d22d04b1283bb0c7e3e9ab0dd61b093a1d84add4caf913e32bc84056438d9e191caaf8f0b0b02184aab7d23d2bfe1d84b2c8ed30d9e1a0cae383512add5876b2c9648ab231f84433523dabfe5874ac8961b2bfe590c24e84732479590eaff961b18221bd424e84730b9e2b7c55e8b7718262c8c5d28b5d17964b5474a83830c5a22847d3949b2c9a2a241de83bf237627dc87d8b032c47151c840561dabfe5644aff876108e630446098bb91646595c5ae92d5215e3a541c18fa71b424dfe1d6937eac37304456f969aabff1e443d58728ab4f1b3cad84729981a30446038bff1646569c5ae428f918a230401380c70e520a3c1b580ef006e52041b45425a84a1cbaae2cb771822304c5dc8b8f16462e9496a83b5072a18e47d3428f8ec2126c3d584992b621b3c1478885ab76568a394c8c1118a009c39488852b231e4cb1854e9812600da442c8c1004e031c3b088c5047a1ca43de94e9110a5714a499650910b22143de54e9818e0daa9e0cc112782304a442d3f32c8d1ca646088c5004e1d84239850d0a12126c3d58499110a56ec60996430e51221648c96ab051e1caa394cbb9182239dc5e5428f96ee30446098bb9171e2c8caad92d5076a0e547d3423d918a230401380c700d63c2c222828f0f461e343d284a319be221411e8729183a2ffc5918b5d0436564a394c915035a1ca44438456847b01a4013828f0f4a1e3446088c500d63c2c22287a30946337c3b0888510be08f434186d52c36564448d888f0566587211ec069047a04ec03181d7291e0d34a7495ada15a2dda442c0690f1a1e940358f0b088a031c1b8823b002a08443d18885183a564a442c78d0f461b5496995ff110a56b439755ff8daa57fcad6c61d2b2730446038bff113e1cfc5449271949e392a6edcb7516d21a245b14729922a4c32147c8c500d63c2c22288c1004e031c147849b0e521e4c2518ab199be58c2222c18d08891ca6462806b1e16031c01388c1051e126c24e87610f7a1ca455886e30d06376c09d818500b6018c30d96710efe245cad682ad03ad2ac624d849d0ec211cc558923d983a2ddc6068c1117d22c8c5d28025113e1674a4d91bb1fd72a2458189f721012ac6035849b093a030491e802b2b811ca601380c711822314147849b0f7a01ac785849d018201a442d876108e6246418a930d0e522ac437186831bb604ec0c2805b00c6186c30a877f0bd252a4ad44c2596ee304c5c792d526392ac660e8ab1069a0eb46068c11180e304c5c78c251f291ca6035872909a61dfc938472980d239647f58293027603acac98094851f01ac785828f0f261eac4e6806b09461b5434181850c3658c2222c1850d050a3e0358f0b00d21d842398445093e01642ac828f2c463b4c3de86d5247a4c34341861d0276061403181d70efe186c33a8c110e5242be8578bb88e532ee46d080970e51588e48c8ed3261b1b54b538682888b4c340358f0b00d21d84239850d0a121e4424c823d2b56111491e89172d3256b43718c152ae2227c5418cc52b1156b63418ddb027605f402d806308aa0aa40eb4445ab5611cc48c96232d025a14222530d80d21d8498687ab2b594c3603487612d5a4c34ad6d5ad2d63018cb57c0eb06d54c363b0850d0a12126491e95bb1772304c6088025164e2dbc5848b6916e20e3c3f0930cad5b01ac78580690ec25ab4ad6806302761a0c36a8ed2ad5b2464239850d09f65a04b5586e30c255aae2229570ad531c5c22a4ab195623042b53c17d0e615a9605d85f09563307460c8ab0888b305422256a3806e00e41b756a196820e2c5c7569fa90200e2b4ec3b921f52ac64538a8913ee2ac4b4dcc13157a2ddc6068b8f22362d72b4cc3ad09361eac24c949b177200946088c1316122da4593838f1c1d5456007822b23d60c040709514a47b1b5491e4445913e2a0c6628444ad2f0e8cb4ac17302555a4e5b08b691d9e2db2b48cb2b16663b3c59b568f978239a457c5637ac6e2f1c5da862515fd58deb1b8ba70c622bbab46c3a9074a0b2413f568b87862d7ab44c83b11e15a0e6568aa29f57055c7d5426384c6113ab3dca89149e38e2b39cb471bfa2d4ab34c50d0a121cb2b32c4b30e7e0c84783529d82be4a72b1ec0a31b41))))) (q (q (q (ReplayFast.packedGroup 6 0x162c3c55145acda2c8206cc0d922894c368a689509f8724547e1530187863e52951c8c9004d49c61e791baa47b19ac79951c5904e399a8c5c6891761036660a957101b2227c39c8a83198a4c02729ce5310ad451660a8bf3177e55ec8c547c398262ffc6068b23171e179660392d5104e3d4a143c287002101363e18c10804f22ec16988c1004e031c239804d228a17943cd87950f3a128402b80590abe4714ab1923d11521994672845108a60c4403481b8a47b17c460c836b06d208d4a4951c58f3612842af87950f3a11cc91e8665238948f697991c5918a349eaf58bf5181a2c8c5f48ba51606301c2ce86411a4e3f328a8c44501e917968a28027009a0b4c46080c70bca1ebc8a895a28ddb01b437651518f5a598402c87af08e6339448888af0bd21994325835126920da4462959e99cb11cc50545e5a28a0b4c46084730bca33928a3c107089d3396462958c8bcb451446080270f66568c2f2804d092e009c3d982d31182526c53e8ce50bd651b41aa81fb00f933962f2804d092e526c2869145018e17c497980bf00b60d3415582b1089e33940dc5145804e0134169903f88e6197460ed097141530665fa8b77182630345918b4118322d72156cb2316820ab45c745e5804e0b4c3d98c1c809b0b4c4608027009a1ecc2f295a3004e0b4c026850d212e009c169804d0f361ecc3d68c1d91822314af04a0b918a582a2f2c02705a601343cd87ad11821794239867f97ea304c5ff8c0d17722fa439b93628bcb009c169804d0f361ecc3d6850d1182031c23984a50bca2314af445e580b20da484b8315a69240f2169c8bb004e1e843b088c105a6127418a85e50bd619fc34c87a10d0a1e9c462963e8cff3f5434c95ee862b0b4c01388c1183a573460e82d3004e1ea43c787a11182282c516802711821e843d482d3183a1d8424e88c507ca031c2f883150cfe568cb3880f12c8519fe3d0878f0d7a1e9cae784d50cfd0c5605d80b106d2016c01c910f03aa0c5233fc5f1093a1e9c3d0910b0cfe3b7434196630daa0dac04782308cff3c2c33f806b0af255aa60ec2d3093a1d84add8c1c9dbb0304035857d2abd3076063802711821d843d0878f0f4e0b4c60e87a9145b304c5bb8bff181a2c8c5c78a2d16b930761b583510bd202f405b88c5115e247460e84452c8603d260ec8c50cfe4d0c785861322a10b4e01387a70ec2230406391470b7e596402b88c505a6307276dc7a90e013af68e983bb228930763d387a90f1e307438095a30ca21b3c81f4c1d8f421e9c3c78c1d0c3a0dac9f386830d8a183476e8bb8983b1ea460e95d9207d30763d0878f0f4e0dac9f386830d8a58d2169c55900b21e9cb2c85bf0f521e3c3d08761207a0d4475e8c1d11520b4c76d91e113993b6e30e8edb0ce10b4e057811508ae0c4416982d52c1d3b6e767930d2b8e1a0c3628edaa07f593c30a4ebd9d7a4e8281ed5fb06993b3e33590969d7b0d441b5810b183b425c4e64c198fde40f2543c7ef270d0c5618a82bc8ef7170c30f8a42855b1fbc786423da07e2e4caee8ba6841f2ebc088cebd17f9009e45d88c1182223040138111047a1e442df86990bd61e4c2f2855f0ec2031c76787930d0a564c34c946d0f221e34342820f06a60acc156867b0c2a184c3bf877b09a20b9ca548a8701da4f0a107cc1d1826227c5418cf5118a0a3a088c8c1047a17942af80270ec204443d187a50b7e17ac60886850d32083c3528ecf0d0a0d440128c1916ea2a0c67a8b26841f083c767cfd52b45083e60e889f150633d49388c128223230460888c1047a17942af8685004e1d840638473022216fc3de86a50bd651b434c8917041e3b3c183851108a20eb460988d51532346c44f8c6b29ee546c556969e9d9f0d44a568c19913e22846358c1901d241748e2811c841f307444f95b315062a242888cf513ee3b3c46a820f247a2d949518b2eab67307444f8a83151233d44fb8ecf24e339cc1a98b26822317942af86850ec211cc27d849b0f5649c408895d90c25564e80688a1295b2a0c67a8b271825044608895b0849352b4124547996c63a045b2424991420e54124533796f63a045be5271a2822ee2790c21b1e412c9e46a9587164e37cc5af523dad220eecb494ecf97fa2f246058be71d9e2e8a868d5872d162c9a147c8d511a23c943f08b7113322e22124cb111cee2c3a11ec8bb1182009c23988c5047a0a3c3d1878d0f4a092486889ad2c862b7c55e8ad116ee30446098bff16462e945ae8be9004a54b41c1863f04360c8444f8b0318962a0c544803f29760fec1fc8cf5126a27dca1d825909ea30d4383829d0b2e314a4d6cc11180e2ffc5918ba516ba2f2c39f83830c5a12cc4d650d18492009c14787a50f1a1e8c11e88c511821d8491e84732cb2127c02b90d11822568c3e1961ca1a31b3c34195c727ce34ac30d861d095230446038bff16462d74a3c873f135b59ec452470196ee301c5ff8b2316ba42bc190821b0e7e49c44aa42499182009c147878d0f4a1e8c11e88c50ec2031c12487012c86568c4608027118a08f412480c70ec20a3c3d1878d0f4a1c04b21849d2b762b7c55e8ad116ee30446038c1317fe2c8c5d28be9171e54b439f863f076a0e54581889f1f4e067c01f8a8315122a2c54687eb0fda33d44fb8a4f12e224e4383943b2aaa040c99b908a8e03) (q (ReplayFast.packedGroup 6 0x2304342829388e61a02063c8bb11820a4c3d4804d0abe3a5446482d3091e11ac00c87610cf6031c2399167118a275436183e51db6244c45783690e3e49b411d49d58d3e451a1f2c68500b60f941a683ad13aa0d421f2c3e50e020da460e823aa2cf4fe4361914782c2058c1aa95ce852722ec46482d3091e11ac33d804d1182231414991472c61453e7989584a28f1a14309861d2c990a4e46088c51d2a2324169848f0ec219ec02680c70f4a11cc3429167228e01e400c80170abe4b3c34f805b05260eb4a4d916f018a2a6468d914f113e187444f91752c6d0a4e185891508aa0af4390829305be458a8b3c55f08d6184c951861d0d0a4b3c3299167075a526cb3352cf8abe592a8b3c69f0e3e1c748b3805aa5471874ac08c130d0a2c9c739834ca2df23548b74249849245ba8a3d16f18220926a3c8249266d40fe2d796629fe726bc9d74edd9dba2e3a74ac8c11d293eae39f87769ee700ec01b86189d2b0134351868508e63a5446286809dbb0ed45bb4e95892a4a8a253c78f0f36129a6d8cbff1646301c5c78b5d16ee574c6328f209aa72fb4acd8a4298630b7c16d878a983b0b6cab84ac5a9361152558cff30706597a505cc31261d19feb2a8c108cf719ec026450dacf6227a026c0c708e64a8c00b801908da11ac02688c5117614344608a0b15623074562867f1a4f2304b104c1d9182232496991d127f214242ac80c12c0a01b43c787a904760da43804ab1941611b446080191192005c969846b08e6125424684911562354c60e4cdfab8e4a941a74c1d8f7230740358069088a216c1b59218983b557c3328d269563197476e872c941711b4460801911921a0c23587a10f5a1ebc3ca8a0b2c0201a4222823b19be0dc43804a0b8f4211b4341801725a611cc2488ab11415306633292f2956324447d5845308ae0acc02d450d9182232455892a3118a013406384731b62143456296210cff1e6c33f4ac5891e1e3c4e6450d9b622b143628019002e11cc3678e951832143460e4c1988e6129c60c879d2c69306602c87b90416282c9f98c19247a425a74acdb1091e1b3c362878f2c6936c6562806900da11ac00c801708e612542468f730de2192c78886171b621e74457891d1d2a01a49e98301228e03ca6d8c64b0c2e01a43dc8db101d2349a6d8cdb118313dce24a903e958b4b3c9e18ac52a663dcc3d996209ee754cc00c8f732c421e6cacfc23b06d154ce00c87a90f1e08ec1b48f72958b4b3c235846d0032005c2398495091a354ca9993c30f724864562836b1152454497995a2aa671b8c325962ea787162c42d52cf8da21b5400952bfa59e2e1a8c5cb4f0d122d22871d18b17c13dce235801908e648644e687a72bd13b4e0da8b0299ab33547e68b389d2b0eb49e14cd59f9a41ec58d4bc3973a2c6c5e18b3917622bec2e1826325112ac645d8ab0958b22bc811864b18fe0daa558c04d018e4a8c00b88c51562232456287950f4211cc460958c958b1e543d787ad0f42244456288c12bbd2b1623988af0cca192c63f88c106d6567a558d2a3118a031c02688c9121e005c5588715115d2ac646087950d9e243c3d787ad0f4221ccb0287350cd631fc1b5870090e7243c87142638c421894576404da546031c239804d118a22ec562826310e6123c24695b101b121ce46088bb04c62314239967904c6230445d88c5092a3b4a131c01708da4b4cb34846d0d0622ec46088c5119211ac239826310e6111466f95f090e711cc45d88c12b8e580495f95f084c711b445d88c1003223144648683002e4b4c2358761092a124c131887300d601a422280c110b6337c398872d2a662464798867490e722ec3b088c11d2a21ccafa861290e722ec3c988c12b81098e45d88c10d064b4c13184451561098e3de92a51d2a58c430d86130ca603cc439826306d12b16951804d1176230446280c708e62b1466a87a32ce9335645d88c1118a11ccb3c846d1182006446288c90d0611ac00b87610f1a1e94ad18e9500d2111411d8cdf19a93a569528f72958b4a8c00b846d009a4b4c1e9850d009a4a8c00b846d158a231423580c71d2a111466f88bb2b490f4e1e9872c9d2b1a0c46492d308e64a9474a8a0a958b031c9518017003211b4235804d118a23243b0848f092a1e343d288c111761a0c9698ac50c36184c2228653254a571c1a988731d2b245422a88870e612b163418ac500d2111411d8cd586e226b2562d2a52b8e3352026c8bb11924a8c23988c1118a013474a8ac52cde123446088c52d0d2b1674a88c5118211cc36795b3091a2b12ad9d5b31d2b2314460848f092a3b4c2498495091e1d8446288c108e61b3cae687932b8a30445dc90af2cae3a546d080971fa9573646088c52c61013646492a32b9a11cc46088c5009a5762b05c1d92b755736ae692a311922304462804d2cdd558e44f95632bff2e4431f8baaabbb153c46955cda546232446088c5009a11ccae695d9891a5a1aae6d2a31182232402695b38d9e2314ad2c8c12cfd01362398761091e12543c687a52b4a0134ad155a58d8a1b3cac98a812c5a3042ac9cd79174a2f2c5ff90af2cae37f2ac6cb7718264f0c1da8b8e99ab0d4c66a557185aa0af2ab5d5a5113d558e44f8e8b2a3718e45cb54ad8b8637f2a54c57d0b16223a9e1cbf5180e394c6095387909223fcb3553638b0e) (ReplayFast.packedGroup 6 0xd54a7a8481012e030c4628ca12bce0054a8a9639215d59d6b378a8f06161a6ca4d89150d0a2ee406d8bf517fe1cdc60887bb164616dcac08459036a06b438f8b0300920e644528a83151228fc6628a4f1a5614642548ea90ee608c44128bcb2bc647e404b944ca7032e949c08e62ab03187431e9580ace311ec2e989e306520c9c490566f917659b6b1f8a9918262e3c06d88c916ee4c74b35c8c51fbd59a60008327038a0e8c1d483f3025509f613e87cf0fa620c4292563f81b62fd45ff87371822346caf2889f11421ec4b508ba52c7e18e45dc508f831e423ab33c31b12b1590e02c834f2b76030c04781fb25d90a4e32f829287a71a64323861507a605fcb21566381ea0daab21c6990c8e590c2f6541b83d20e3c1a0906d136226ac5418c5d12b2506c452565f8c3a58dc0da9168902b20541ef88e09f3f0c34228965f0aae1a0c7cf92d2acbf16d401385652bc63294295885eacab163cab2565187a2101422a506d947e34b483689e2ac9b00540614d839c02028c6c18a82ac9708041345647866e368256bd37d155a5a8a038c07700e22b5c25984f2ac7f3bd468d8d2b1cea227ab17ce47112a4cc2b16c3370bc11bf634986fcab670c3448a949b08a13f762da8fdc9c6f178c2ee80a51c6d39d630e8e752b65588e1ea92c2ac3b24fc5028041246d583e8c88940abff245466e55b38c3a309c6355485836a1162a3cc915035a33729e0c45d09094d061088368a66715a43b9531b8b6615928bac1df0ea2178c765814d1c6d3f7640080271fb908c626284c129d62ab411850158a9e1d4a7eec8010a661a6c2b24033951a24e45418cf5078e4d0446a4031806600c43bb4e8f85e24c6a706c54d11a137161e593329b1f196c73a4d2b88e63a3c0634cb18d2647cc46a4aa189061fe43a94887833a1c2a3deca3f19ea4d32394c9150a2706d46e2415382fa054c03d44e38b6e193c39542fd8d324b32123c1e9261d036e46288c911762ffc6088c13180e036c60692d522ea091c3d58205174a0bf46b28f9485fb209c2714247918a301c5ff80db181a209c45d8c11119245d460992d50e7e3f4ca8d8b230e521ef47a98b8f294e0bf46588dbb28da439c8708ffb16062a84289805b0732091c9e08a57075a3f741a6852322f50bf64138f53171e2ee417e8d2b17d21a247068e8a85fb209c39f90af048e33d452b89e3290a3e5206dc7a3174a1e945918861118a22ec6098c111fa6546c06d95b31682529c17e946d22de17b42fa8fed0c3a025c05e81ff16064bb40648d2285fb546c7e98c111176304c3d28b232b662d0446287a310c2036c6038ba52bfe2ffc39f8abd15be2ee431c889f15062a246628cf5126a293caaa888717d21a2438388d111aa1f743f687eb075a1dac4a4834f03b207fc4d4809725da0bf48fc8ff11b1e2f2a443cc110f462e945dc8639113e2a2c4b88a811af2546c7e988bb18261e9459195b31682231443080db180e57fc5c794a717fe221c5479015179642bca3c8fc2a02b24545dc8639164640543678b0327621cc41cc803f25da064c0648102abff2c8cad98b41076a0e544508a8319ea266446986850fba1fb43b5820703fe57fc5dc916f0bda57042fa805b00fa02f429792ed205a183c8a855ff876a2c8c1ca88a1150633d446989990a9e2a046bc8a8913ee2ffc55e8adf266a1a240298a092bfe580606492ecabff2fa431c8ec51796491c581803f1a46176c91b55b3871e56cc45055f5820203241b64d2b8c9e36643678d2b0c264ec407795f1898200eaa7ad4f515de19145c84887922a16d444385af293653ac22855e9a9d60daaa53c059294d57662da805aa07b40f497055cd872a0e5c57155c59a365162ae0c0b70be9091e4138a4b2b6a299c5419591048e2282ad9cc5f1505138e54c8a9b1cfe346c5358e99113e138c4325175980e1cfc606882718264b545a0946319ea45d2ad8c6930d2225027a9c3b51ea5464e10291930ed556960708036ab371d043b945018c36140430a4c5f9a5a33d49c88c8b0fba317a1adc62d09660d6c7ac5581aaba2c0a8b7c0bf22dd168e4978a090b4526b60bc89acaae30eec18d83a2a37b1d0c8de555f871e0e64572510984324422625c62d073200fc06888a515022a2c6bc89710c1226b60b781028b4713c427985450b45036e5ff8c070e7e2e945918c1115a22af456f89ad16ba17e419083830436312c45083fb07f20fbc5418a891502412449a8a4f189256d471c8361106212b4044955900c2254449289a912ca09ec4a981db01b60bf484455338d32586aa8dc75d018d51e63628dfca75f346c703533790920c14173532d908e223a967c84711e14a8e2d4888ea2eb292c5338a830ee62194450889f09c60e3c5d287ab164545bea3685f4a2cf13042385147980a3a646054ee3951e3b6e39885130e5d3b162e18ec4951f1a6c5474e958ca6557273ac6990bd930762f685f5017a19da4eac94d134a0bf233dc54b2c45129eaff86352a350f963298293836a0f4a124c6231ce901366f98b8e804f01342af80c7004e1e3c3cd879d094e12842f58699003223044648a7b2b45009e46088bb018e19ec0268685118a232401382930abe1a1423987610f1a1e443c9849507ca570499695bb04910f9623586130c3a1e34342964c85a7184c3298ee2818f22ec02680c7118a))) (q (q (ReplayFast.packedGroup 6 0x5640ad834e88d3231429e43e595d22bac4cc8b0085fb1a6c2d8872a84fb22ec13e4293917a2dda13ec2930d8a036c5fa8bff0e6e30445688abd15be304c17e87b1174a11a45f4863f113e2a0c5448a811a3628fc6628cf51a5a27245278d791a5659b42dd8bb904fa2ddc7a183e516820eec18d91911c5a278c2cd8975133e17bc5e58e4b1e8a452c2e581711242072c9f845ef96821b8437194f3057e17bcb1283910816412c58145ef86360eec645834303c60a64042968d2d2a55c21f2c30d18222e945f4863f17ea1cdc1f28c1d2a4e17d437086e3009602fc7f788c51fbe397c46981d9075a09a469b895684fb30445fa8bff0e6e304c5d28be90c7e227c5418cf5150235e45448a4f147e346c3628ad1157a2b7c2f78b4104fa2f2c72594331e8a452c2e58211019246442cd8921043a2d74201836e84fb0e745d28bf518261cdc6088be90c7e227c5418a3f1c8e295c67a8d1b0d8a2af456f86e10dc653cc15f88c71fbe301cb3c91911cbe11dc2cd81e3133e27f413e45bb8c7e1a242408e6311aa178c0ec83ad012e0cfc1aa8b4088d30bf43d88ba518260a4c36280db17ea30445ff86cf0da21b545e594f30c5a19fc5dc88c916ee59b448a8469114a1eec5a096250b763b4caa647bb8d321b4436a94f32c362c0c1c28b5d0e3f102c9e944698d321b4436a94f306061ec45d28bff0d9e2f2c259862d0d8a1cdc5418a81147e34b46bc8a5b1a5637f430488251132032423491eb168258941dd85bb06862c0c04b865f294119fe31694ad1cd655aa234d61b0bda012cb1387dd0e3d0bf6609829301b62fd45ff873718221eec59184db11922ddc33f846917d2009465085cf05f932865f48b7718222ee43448e8b22ea33ca234cbf517fe1cdc36786d10daa24542db8bcb29e60c1469a8ca108d2196c34c8735036a2c0c31888a5150628fc6958d8e88d32f2c5ff8ad1157a2b7c5dc95db215e11a44524ca187320e0c5818b5d036a552a234c73715062a245408a8b147e33d44f18a4f1af243e455093df065211a423d88d9077e289a33fc8c916ee304c06d87bb09b62c8c14986c517ea2ffc39b8c11157a2b7c4308b8f2c7e57941da8a3515322a0c5448a81151641f446a88d3147e293c6bc8b410ff634ac75d8be9194219fc6dd8b029d771b3c6c78bcb16ee2ffc5688abd15be2ee4aed90af08d134d618287dd1fbe20fcaf1467f8c8634d40cf868d0d1e19fc3844ca18d8a1cdc55e8adf1772576c550868925621c0c33fcc53140a16842b69332852722ec14943a19216238422c81af1a490a4e06d8c11182623245bb829317d20e843d88ba50c7e227c5418cf50cfe2d04b3593908cff036c5fa8c1105262fa41d087b1174a18fc44f8a83147e33d460985efa69a44321f2d46d07b24b0a1d0c29317d20f942e788c916ee304c06d8bf517fe1cdc60887bb1646009426d82fd85fa0f4c58193750c860e645418a3f1a5643e487388c517d2304c67a870714ae304455e8adf1fbe301cacc8fa711a21a344a289e9232a12143e984610742278a1e9c66325e50bf606d802518262fd4608868528da0bf444f8a8319ea3c0c88642fd97d2304432190831606549c05e80c7a89a031a149c3e511922ddc609966f01b62fd460889150d320bf43dd8ba507a62d042dd8293160516ee18d83bb0d322ffc39b8ad1157a2b7c1c88645114a2a0c51f8d2d13c634ac723947322fe386464583431282078c04b89210bde17243238bca87a70c3448a82fd174a1a646098bf52a662c0c02586450cfe526c46285b51fbe0f4c39881ad087a1c7c452838516ba598c00b85ba8e3f2ffc39b8a83151228fc52787551f0e392a33fc91505fa2e94a998b030c8a0c3434c94792bfe11440d9867f18ba2a24452838516ba102c961834f29e6016cae3852b0d0519fe5fa8bff0e6e23141a68fdf1d750f964648b771826036c5fa8bff0e6e30445dc83e517d218d43448e8b1506331467a8eb511aa4e045a043e58e3e2ee44648b77182659bc06d8bf517fe1cdc608867f0f622e9431c848119422d0418d8edb07ca2f2cb2a8fc29db72ddc5a0831b07762ee48fd8b0299432ee406d8bf52cde304c4648b770e3e19fc3d88ba50902304431c89151db6526c7ee85b50e623f0c0da81ad087a328455692d306d24f4c295908c9db759bc48a95ff036623147cf8e1380b60804add467f922a2ee45fa8bff0e6e30445688abd15be1eec5918edb0b6e06d439595811606193c1cc8bcb215e22945418a8915022a2c51f8cc513c6293c6bc8aa121f20c9c234867f23f211ec0508d83aa2a2502234c73713c60c9c1948a3f15421a4c4a089fd2ce2248442b84688e3f2ee44648b771826036c5fa8bff0e6e3044342871f16820eec18d941b16461ec45d286390902360c5818f6d1c26447cab14e13a48e23145ae960318d2384a7b6cbb9179642bc7b6471f8d0a2ee44648b771826036c5fa8bff0e6e304438f8be90c6a3a2c5418cc519ea23549c0c3ad22ea1ec49c0517597d22ee46088e8b150633d43838bf517fe1cdc51f8aa1157a2b7c1de894113da23445448a4f198a2a0431a8ad10f762c8c26d91752cba11eca8a8215064e05a469f91e50aea170c25c5515a0ce54d4490471f977259bc06d8bf517fe1cdc60889150d3e1a6c547949b061659d43d8947919ba0804a428ba50e3e) (ReplayFast.packedGroup 6 0x2ee45d28bf50902284a19ac045066a1a6432e872b0bda21f40134a4389020ed47294335808a1e8419a88c10f5a2e945fa8bb90902563242bca4310ad0cd619a804511822cde8f08bca948728f46448ea889ab005c0794335808a1e8494188c11cf21ebc3d685f91b3a0cd49a78b6d17d62fdc5d78b9b17fa16bc24087e50b86188442b90db1246291418d8097199e2cdc1a78e65087a1a148e84335918217e402287af0f421eb46ce8d53269e304c02287ad066a2e94457861d0f4239e43d784b31772170c6b58a4b14a2261430380c925da0db400a81d1247a290c5b5901b16690cd62d785f9008a1eb441283350d3614ac8e892d3207e005c26a4d9d9cf24dfc5b68beb17ee2ebc5cd8bfd1b3a12043f285c30c42436c491831b012e0da459b8de514f54dfe6a98ba5096639e45dc85c30c424d068129341236d4d3e5e594eb1aa717e43804a439cf235ac5258a3f177212047ec4335808a305c94185af0f4239e43d787ad1772170c5fa8ba50c42120452186850e561cc433581b3087a110402d95e32c861f74ace90db1246317454d8b41066a234a521c48128c2290cb058d529b3b39e45b68bf71b3a2ff299bc2b1056e1152999c6231765002600492c29b3b2fac5d78bc117362d4c3f2848106423672997c4b327a94b9e1ba8b3ca557034c1c08360a5030c6c9ea523b9912275a697c3ef1a5d45d634493ee9ec70bbc4178f62a2df081c3b5514b8b0a14f22aac06b0aa9447e25b8e98a1c70adc0ab805aa02b152c80a507d8b121614238806690b301ac0348858a0b71cfcb334fef8e821d0c49283e31aaa18027edc73f1fb53f7679795849f5f06040c581209f3f2fe45f5820f26dd2d5ead78ebb16ad3db6183844e9e8b55f46054045918201127a1c47520b61dda795c849082223c2632cf2118ca38e2771c5cb0d92318a0a1c7370d12235454c8ef515422a4c4e38a110c66120464392ff0bba178c3fd88990b8a0e941d18143038a360a75dc32113c517f65408c491512293c541838304360c842fe4e6b871e29fa56ecbb70c462f22038cadd00e22b525dfcbbf173138f62fa8a7b06a207eca364e29a1c630125dfcbeb175a52b45df4c95a9fa376cabd90e30fca4c745bd9447170127be0d98730935b561c469497b80aa45ba33fc411266d0d6607180368587293c535882f269e0b0c43342fd905e218c4bd8c34834705ac0d1427d8c8618f45d540db856e0acc134404591760112063d05d274e412c37086e31a6d011606d827d0f6a30445fa8c0d18261fbc0228be9018e19fc5a082fd16060e4432191ed1fa50bf606d827d18222fd46068c13008a2fa43db87b5018e19fc17e8bb90cc60d6444f94f72106417407486e10dc647aca79435981b609f45fa8c0d182601143da80c70cfe2d043f783591505246667a88d306664aaa33fcbe9181a2fd460987ef17fe1cdc60882fd177219fc581864326ea553c54181d919ea38a233fcca107a6420c2e8c685263d0bf634485ee818f09f460680db17ea304c3f78c11171e031c5a08faf1d61031e0228be904fa303406d8bf518262ffc39b8c11018e2c0c32183972a9e07643f78d651f4d031e0228be901b62fd45ff8737182609f46068c110f6a031c841889f2a9e2a0c0ec8a3f198a33d46958dbb177242bc34485df26fe487a063c2fd15063a2c5dc952707a602f40634509a89a51b217ec7ef17fe1cdc51f8cf51a56549c71e8bb8808b304c13e8c0d01b62fd45ff8c110f6e0904022889f11420bf45a094f707220de458192471796142452587ef0e6e2b4455e8ed315323bd468981e3065e256c2fd85cb0b9234fc3b98925105e48ea284cb41181a2fd460987ef06b333d476942fd84fa036c3da8c11008a227c17e8b030c6218f45e5867f17710bf613e80db0f6a3044022889f05fa22843db95331772576c3118bcb1cd6292c5e58d9916ba18746068bf518261fbc5ff873715a22af426d850915323bd464a8d130ba211ec4ad81c706b20c943ba8d3f124a27ba284c1b511a238a434282010e5a16c4aa142fd91422e3c48c96a128b60e5c2848b5d16062ee492381e18c462f2a022c27d181a036c5fa8c130fde2a0c67a8edb1826036c5fa8bff04fa30345418a3f1a26325437a87ef0e6e2b4455e8adf065601142148cf511a6234415181510a963aec87d40459e562f2c60980db17ea2ffc13e8c0d150628fc68981d90e6e34ac5468939151625c45408d791512293c5358cf50dea1fbc5688abd15be30443da84db0f6e09045c78919263a14245bb8bb9215e188c5508c9b05fa2c0c1cb9335008a425430080d1019a26b499781e1282926b64a08c53129a2814417859f2349011637a84db0d8a011414a8e1d03263b8a022c94118a628ac49f86cb008a26b217ec669008e0bf436290950c020324254928102410bf633482fd25cd3cae06d8bf51506304c13e8c0d19ea1fbc7358edb96823b4e9c88fd29cd7036c13e87b518262fd45ff8c0d147e344c39b8c950fde2b4455e8adf065639ac214867f17722a8475dccf511a623441518693079a59c44a04e6b81b609f45fa8c13181a33d43f78b8f263a3caa063c0c728d934d619b875699e74b0c02d4ca1aa4e0f4ca9d91ba8f77184c2608aad26fa01f2112c2252a1519fead38d8e8bdf18d498f45098cb61a64a9991290bda02fc28491968b77)) (q (ReplayFast.packedGroup 6 0x1fbc33e831b273a1eec1bb8b5c9e7f00246be47bb8caa185430987bb01e2131420594f29b1f2ddc5dc8c0d17ea2f2c5a087ef0e6e0c6c8ba4cfd9b1e33f46094d8f828600244588655247933f675e814382862fa2663cb8f1b1e2d020a1cbff0012050c458865523a5281e0aa834f06a257ec87145a1856e016a0a1cc130286120e3448bb882874dfc4308009177222c430e81430ce2136c4628e7929fa2a6454e8a11143a28e467e8fdf2b122b445bb8b8f17ea2f2c8578b0327da120c23d819f064e0ca44948f3f0e16281c2d04143977218743368abd15a22b7c5bb8b8f17ea2f2c8578ba5198e0ed439b84b302860fb49a053818b861cdc4aa8c5d09023504ab28753104a501a9bfc009193105560488155018548a69878bf4a3a72314aef50d391323186630834e9f0f304c5c78b0316823dd618d92209edf231464a4d9d9a8649626c7d221160535ce4628b6e99c30df48454cc798262e3c5fa8b5d215e266439b83212391317e1da81429323158c4c84ad5801222b24c8c55b11251406259859d198d002645d8008866b03bc9764221804a2db2004c8c117fe2304004413d9eea48a2004cc1300120884022813d0f520cd4ad18651118a425c5bb95870f850886022813d2a36002411087012b9d088660983350012011409e87a70f52568ca8d8ad51226320c46282211ad62d045dc8bcb0b8614044c88b6116de1cfc670422184422cea56ac7a92b462ee46068bcb168214045bb85c30f521e9c03c83bb13222e945919657171e19ac259838705ee317c4ec8a1b087235cc3034991877635745d28b2323a62c0a280c31b16ed08865b88bc517662c745cf8d9d15f904f64608045027a002419a82210f661404ad14221808a04f4110918d095231ec3258009066a1ee4462881b1cf257ac01387010bda17cc342946d012e023ca8890d3115e04245a1891d285e0c1c6098b7711a20eec54c89af1cfe0d1c7c387768443011409e8009066a08843d985011182568a280cd8f004e231440d422191821402018c7ef0e6e09044d68a9915362a4c77a8e7f0586271c95d8d1300623dbc18d81e303d6256c2e485cb125224944d0899104421ddc3ba8c51096615d413f8ad516f225441f995709edf2a6477a8d1303b22a6c5358e7f13ea1fbc39b8b331656189c2ce8e4d096613cc1748777007a3dba280cc1300120cd45bb88c52bd62fd45a09391153239fc6068d6b179635045d2413d9182011409e87b3066a14049bf93f9118a12a4af58bf5181a35ac5dc93f717491406022813d0f660cd44628500a6ff0cd4022813d0f6648f646289cc8cfb1cdc5dc8ba526ca2fa2156cb77181a3c845fa413d866a002415687b9008a49ac09e42ad981a304c5bb82ad17e9140691e8bf4827b568c004c8c1008a1404004951b0e0225ec3d487a7066a19f4ae085ed1152529c02d93810d064dfc09e83e900d60d3426c917aa703155c3b581ff0a5e01f29bfd2d30d0604f403481870622115a33ec0090a02546ca53946c80132304022867d0f66140419a88c51036009c38080088cfb23042808045066a1ee433088c51036009c2f685f3016e304c35095e1293651b473c867d069a07640fd807d08e212a46068d6b0ee6292c51f8db19a262fd26b5c827180d2946034840d2b3d00260048c128e031a6432e85ec80131c0432592d7115e1a84a36800912391c0673c8bf5180e30345d28bcb104e35aa280c8c10e02231402285010f521e9c19a8a51181a27348f08db094a3011438088c50a021ea43d3833521a637949d8820725da03bc4e690d323c21944b1c94c329820d3a380cc13118a011428087a90f4e0cd452887009d9f15e42a880c094a327346068b77215e2f2cb2b8ba51646301c96a84b3104e3c8c7a98a51171e26147678607276258029a7d3b125d914064608c13118214045fa513fa92629ea280d13f066a01145bb85010f6623144e691e11e423032753c4811749140689f8335008a231428091e12bc1140619a913f118a01143dc86550c2612a42808be91772301c7548ea7288d140619a88c5008a1ee432a86130a0203c411895e0a27f23045fa88c5066a011489f87b3247b2ee45d284812ba144fe19a88c5227e48f4022526b8cce425a91ec7b90cce425caf04f218fde2ee45d28f21171d436686c88d0a4532c3c7a98b7aa27f55a419a88c11d79436e1908b469e4358447704f0d9a863cd275ecbf5181a2ee48578be92b161fbc34488d115323bd45088d130bbe38be0ec8e2e866b231419a4e7d9a3a3c82729c0bd0cca48a26cec31b1d79354e1c68e7c9a9b12041a7834d012e07646a64a2783a200e242bd13f16210cd64608bff1182304c19a887b004e01144878911115223043d087af0f5a36742f685f30d0a025c5918ba516ee2fd46038fdf17d22e3c7818f0d15322d044b68c27160600fc3208393033e041219ac8c117fe23046098d53066a230402287a11cf21ebc3d68bf5180e3f7c6768bcb17d22ddc5d28b232b46215c8118b0314fa1ef486d89d914962e3c72583931ca6422a42bc4b315be2b4455e8b2316ba3aa442b83211496293c23f847712aa28fc67a85cb0e0e289a86dd0230f7a292c725821106da49ac1b44d6b9ad640fe3de8a4a9ca708441f683689aa701143d083351aa5379686993a09b3b01143d08d539182284e3d695de90fb) (ReplayFast.packedGroup 6 0xc6c3a886011796170c4c189850c42098c3d087ad1731098e4d685c304c62bc678384b3174926b633385b7250a01248d64751922646bc0da866b2b9e1ebc03c92f70246048407093e1018a0c14205929c8c030eec18d86010f5e1eb43a88af11622354c5c947518636170c1318f070ea212cc57646018e920eec18d832b135a2bc43008b930096137493249ad92260c6c8668ba50c03199c69044dd9f264a12107cbb9041e2f2a110cb8f1be22c0a107c5c306360cac60983bb130625644c28a93135618844d694f30fba2e941078c0d171e1fbc6f88bf505962c0a107c90f0f5a16dc6d54111ab02530c45d923117822ebc5ef861f16da2254362832b02222ff44608221041e44e475a8f8115322e6c5088a1d2766137430052318e7e35cc460873f112e22ec5dc88c527ee30149188be0aba3224403fc07f1115530e4608bcb11822ddc9bf88c11176304ca618be8ab9f19b469055a79c162c0aa61c5c3298539a65818e6916b93e0633680470f664014378818d03063e02acfc38915cd56764609074ab33240c78e55938aba0c5aac6c8c116ed561e1838203279556060a1957d91823042ab2c66903561cba7dec6690b6e3ef20b8c97902e15466462951893031cfc4c050ff976a43fc5b95563814a1a2c2ef54f98fe607ac64250ff97ca2f1c2e194c321fd246601089189fdf22547f74eadacae3ab296ec4ef25b934663148d189ee303c47b8446d88da53e2280c5c30a0153fe9e98fdc866b005419a54998dc65902814c41b29fd348e3228d2299f7386ca4c43d787ae33ea03bc07720513e4e48a8f92a9f311aca7c4f4da5763d32280c6330a012756b2f8c1480eb01d44ea42d3899e0b4aab0c1852bed335e3118cd6a9ff214ca7f54bb8c8a52eaaaac2cb2ac1515e10d9456a51318ec94454ad8e7e55529cec31b2739429e11b90a68c431884a565551860e592a9f8c31b27e1526615d9498aa771b647c2545f8ac6517a852c23721493d0e2148f42902b242c40a4f2b91fe3caa610c32b1841542e44e9644a9fb161caf652058db255422a1c54324094bae2f592ea9c370aec70d54c386361a248e48eb49a330fcc0cc8d18a9431b240cc8704a8e720b461a54659066087cada546181065a320a1c8bb0285516e7dc8b5496a75a3c5a9544d974e2dec5778e4116914c163ef9304a867224c7df85b8a22f445c68e8fb89eff12045b0445f9efe2e9a0a1c00908be050ca17c65111613dd65bb8d83971e2fa458195ad16ba2c8c73e908a964f2c9c5dc414388be050c0048dd3115a23047ba8d82a4a711241394de5a8360814139826f060208fa6c1c8c1182623045f488c116ee00240a1845f116219646e98d8311822ee4344861d171e2c0c5d28999033e2a6454f893927c62d74a2e8de51646076491ec393007e095a6c1c45f028600244568dd31b0649547bac9112479360e22f8009116219649bf88c1164f2e3c5a08c1316ee2fa47ba8b0288bf0024593845f1a0f244c456445f80122c9c92a8c1300122c9c92a8bcb0012050c5939253285e49545bb8279059648f213ccbe90d123034ac58adf15a22af45ff85c3160623146838c0725aa35ac44b83271d823bdc54c8a9b1526284452c8e610f9a1f3c050854308be09e46c1542fa4aa2ee2721c5cb1c85506e0ff92e2a4a7002464c8b26a0b7157c3b2420f841e2be47bbceb51a86382a79fc66d1f65341e5f492d5180e1cfc8ba4b27964e050c0048d071e7e22b4a0a88b1140e199c38e86832cb22314a538f770ec9341e460905b16ed0d260518625142226bc68390410691416e4609253118a416aa0ac66b1161416e5a090af17fe3094603905b1525494e79f8b269e87363c1be8ae4964f2c9cab44e2183b20d52593c2ad11822ddc0a18e21164e23144608bb917d22f2c00485c30d1208f4a2e8abd15be2e3c5d28c0716462664259873f15322a4c9fb8a11143a39fcac9832924a6326c7a14b27918200245939407923a22b2593ce2111822ddc0a18009047a2ee45f48bcb0d122c9c5498a991422170c92984730eca1ffc603905b16814b6e0ff8c749f0f04dc04a4e2191822ddc0048f7d0012050c4608f871772501c4588be92762517446292ed01922e3c3448b032aea067c4cc8a99153a4fdc5088a1d147222642ee870b08e62f2c2c78e2125b5501e4608bb917d22314344940713322e3aa03d3f706422d727c3c8c116ee23040048f7d1f0d4fde54c90af180e1cfc4ad4f8797723e1c5f453ef8e7e301a86ad0d516922dec577837d17562e9c5bd8b4915de422c9eacd1d1c81050e0a19568a19b18842e18737219946be48990e38cd622d256ac32107760ddc8d742ad91822ffa0a1c143055a244c56a42ad8286002415693ef11590ab69ea90e311820ab29f7c8f917fd3906190837d1c814f560a18667001222c29c0c7ef18194dfe4608bb8a68305fc03d5289871a4a228dac0d3070246d2932cd5316211d4605183bb0636170c4ac8a0d152626ac68393910ea20d1a7c9c30d04e209cc0e89465041a116415c8f92a19b43349c051d39cfe027c69f81d924c9438e0a18f3f801233f26c7c37306ee2baa67ec90f1159050e460814299c32a7c49c93e28f772dec86a8ce1169119f63648c348287050c5f4867d123a2b5233ecbff1826050c67e95a316ee363c79f8b03177230345fa8b410146)))) (q (q (q (ReplayFast.packedGroup 6 0x34c9c58e38a5932134964564b89a655f2b22cc7520a6082402c849eaa0308bca805643aada11bcabe54bfa97e29eab20c7dd0eca57aab1fca671dfd58e62dd81baa60b1ce49825635899a1e0a6efcddf0021589e8579584ac23161c2c58782ac170b6416a878485bf0b6c16f87849f732f2c5a08b5d1f722c0a8a1d14317e5580e24081e9161958066068e671645569e5dc95a71795566e987959aabef1e0444647439682301c5fa87390e8557be2408739124557b62668470abcf55f469b8c6d0f095786172885aabbf00e401d8788ab3f131ca224c39899a30e2acdd099173956165dc8ba516822c8c581928917e937be44a8deeab031e243c182e310b555f63c492fd0f0555b62c285810f05530e3c285890f11050e4608142a7933d0cacf50e38f664f22770cfad27c24892369c90f0f5e438a0a1c0c70da61b3c464814294c32ffc5d287c3981a3b845fa46d3818e298446487c3122640ec36954998a5e1592530c0c714c223243e1917d0da509d613a82e697872f0c5f644dd921e1ebc26e90e3009551ee00c905294c3232453046d38da62dda530c1430d8a29829cdc34f00b6056422c537f809609ca9a7ca4d0eca155c02d529186324e6a78bc7ef252129363b482b90ec9284e18c837321290d4e1038352818f2304003c0071192050c37186e1142623149a786551e2e4dfc73c88bb177253cc5f495eb10363d844588027149a031c19a840b0092443c03e84c10a324fde9ec8470a6ff001c6e9934f918a22ecaef8a1322fa231445d89cca563028c1a350cd860a102c8664a4d981a304c34488d117fe2c8c5ae8a991ad6293294ec563103d435e01d80370c35360e4888f1c98bf03a486b904a86070c0c538c22b04e1284e4648a71000e22ec509929d18be1e846be8bff16ee304c5c7837b1b05317e95887ad18bd4ac67468c5ea53b284c53892b11176001c46487af11624a7432a804b055a317e5bb95ad17fe2ee45c78be9157a2b4456f8ba51826317c5fa50c197fa43045f94a1394e24ac445d80071192050c37186e1269e23149bf92250c1a284c458537f8f42506c458860d25d94d3e3d788b10c1a4892958c007119229c445d8b272b464a763d78d7ca4db224c44482d9061d49ae07893e0a4cb23544698e290fca55ea918c30304e136766ce8df2998f331c5a04637a4622e4431b8aeca46318cc3208aeea45b20743b24ce38a3e14742ac831694e3338c53888c9117628b27cfcf9f17f929c600388bb123a29c432a88ae94e3338c45d88c90286001c91686590c1a2314b10934f14e148b645d95ee99c722ec48e80071ed2338c4629620818f19540634a7197fe2ee45c78be9181a2c8c5818ba5168235ac01f819f0c6e028c8238a7112e60e1c082522586da34dc1b5519f96f23cdc5c34cc78632331a8a1cc05167e2e34605919f164144e60ec93a0a1ff1b84371801129313eb620a93d2937b29ac4de46a98d521a9c6808fac9b4b03a46d250d79a6e0db2003c89d1192001a866c45708a2056c0dc5095a28623527c9ca1112b61774192832324493e0647b8f1c949329245ff4f7d882e5aba790c0af01be0252783c80f1aa13b6602b8055103d3af62e1868912753ab602a820718ed29265c78c13181a301c5ae8b2325aa35acae98a491ccd39ce3b580270ecd38c69168c129b570f0c822443787ea0bbc21b4d7385962e926aec4b52b35354e2598f469a1b1b243844d058d1e1a3463e4b6d90ce3b6421c4887910e314a588c2ef10cd26063368d148977313425d474397722fa48578c1316ba3f7c344831927d91b4e0a186d50da2260436986c50e862ffa578c45905ae114a3a1cbcb215e49ac3a149819226425ca7583690e2a49b4ac2474397ea595c5d28b5d0e6e1d0a3e1c1430da62ddc3e181430da61b144c08a4314c32314b1a4a438cce29824d6c7a928b9260648790f28f871f0c0a186d317fd1f0e45d898102861b4c5c78c1317ea30341da8f210cce345446287c2930326040a186d3121e22b43d688c5171e304c5fa8ba51486301a4c0c1430da62ee2003c0072af921f63448cc519ea36449d946218f565172156c205283609e6139826f05aa08fa00dc19f06fa3904718928a800f006c00382ad0c4223045bb88bb118221f46098bcb1772050c3628ebd13020b2c13c49819d5a303243ec911118222ec8be88ad0f5a231443e8c128e870c84a3d462191822d02003c2ad13021cfc6b98981118222ec0a186c517722f2c5c7873f21ae304c30f87430e821cdc44a83b50d12235454c8a9d1422287451c93b31a1a3984310802f212a1c0c04091f7000d2606ac6801b26fe23045e588c102862fa43628b8f0ea241d245accc519ea278c73990d28ea3187c34485c313322a6454e8a11143a256c51c8d0d27663984017845d06520c9c95887051242067c4ae80a684c71eb47be4111a63a55b4468401bab02006c08886d31821044600d8bfb130243fc00dd5810222006c3698bff0da6083e39f910c8037560408886d317fe560408886d316ee22ecac081110da6304c36a86d10da61b141078bb904c61d4400d88b51796595c57848b58f4e2fd200dc9130d8a46bc4d688b50c3a1c54333804b15e2006c18084571a6e09c2578c31b0b862bc24d6c3bb06360cac8578d051ab91d4618d90af12b22a4c300d3812721098e195820f1772) (ReplayFast.packedGroup 6 0x113c1b3823eae4f01b4034830104e234dc2274f3f808e3ecc28f851d035e1564517d49b145e016a6d4c0471e7e038c26284c101ce00dc6d493e09e7f011c79f8271279607446d78f3101c208ac9f084bf2e4936be11f806d00d236ba79fc4a901925ca42268f3f2e4d5cb66038bcf2e5730445abd31716ad5ca606488ad2e4f30445e5920d177246ec2239378ae4b00dc07d938383ee089c1374daf89ae005c07d49d58316109a03ec04706a24d646e18981040a07dc4ea879f2e4201f4b918daf29e61694b9249d5930230441a8820517ea370c60981f703b20d3c1d69359008e2ffc39b90f5061a1ec42d982710422275403e848b2a8e148425484c10c3a19a43318d3f215e2fa45dc8a4b270622d24eac7b1008e0c3413885b32e4e08fc1718891111a112c3ee8e1b26f2046472f80e313a95c9e05780e106d610f47c150f5982630343f790f51a255c962638dc10a3e146c421884b0cd2198c32b847301b15c8e06f81a91f055c86261954684ab0bac1f88254a7071a14344938317714eb61c8831f27595a3e51f885519ea1ce47818e2d202a5a3ab8fc7910ec958ae5fa90af17723a9cb158922ae3b15fc2c5873292f725ec330849b157125ee05f805512f617c4a368bdaa967582c446497b92f62f6a7c3c03f2e4125ee45d897b2d2219745f485cf1b963fec5c7971d160602fc1a888ad0ec62474a598d4917fe01547c354b38bf22e9432087a1017e45f45c7819f2e3e1d948d18767092a2c8c0ff807d072600fca598b5d01a65c860818969189239047e954b38f42468c8be8055069e055c04a80eb2c96538c03694b320695c7eb8f876312f62f6ab8fc05725c15c769cb807928d13e1e5d284b30c4e1d948d1876708e6127424a8b2300f207fc02d807d017e51a4581819f072600fc27889fb12e6040c5ed80c91f0d51a605f866528d2048a283d71b0eca01b416c850711115c6e3b28fbf1126141e283904eae33489c0a157178f665172192c899064a0c8c30389cf07c5546e5dc8bcb1b964b5c4588ce72a355c564648bdaae272d047dc8b031376276c7e5571196e64e7459e490992124b32b87c8c10dc2182cac0570da15e273c5e5570b82da05ac1af5709870a228ab83d52d16055c163c9945cae072df43118b7a9d4f2ee47538bf4937f2d145c18aeb064226fab80d31d1ea62a6458d8b17161a3bd485f413d827a2ecab7fc2b505761152b7ec79323455b063f08e352d823f32b7dca6b0b1e3bfab7cc69f151e5bde1018c76adeb2a0c73b56f38fd61fb44a24abf8fea2afa03bc0771dfd5bc60ec93a8addf57ac5f98e0517455bb654c8e7f1d31447e5418a89234a33d4527911f00ed472639c91c8add706a422b4ff39fe62a62b74cbb716c62d245d98b0f076a4e6491f88d6a89b004cb2553ed8f36130ca809444a3670c8439c93ec827b04f45db49bf96fa2e1c62d87392365117e5d38b631692117c4df944ca5174a2c9844ce199c22662b73cbb7176237b45d956e597562edc5d88bb323fe2e42b71c78d0f055b4613e8aef0c6a2bd28f8c0e723e156c65b88b6b16ea376c98f52dd89de56c496e436586423dec6ae8e432da2248410f83f901aa0d92b70c8ff2d115b7e9e581d1047d5b76af58deaa20f25143a29106adb71ce4a84c3792a115b664a2894112525b4406a9182adaf02bc6da56d5aa5e3bda5abce7916ae367a343c68712810aae155828caa130c64a3a4c73985608bcb69950918e55b4e1179524ada3253449080d518995b3e5b783ef16a95b2eb658b86ad9b12046d04c3b975630ec5ee56c9802e5b22b65cb79217e2e0ab64c4c128810ab602382acad8f0c848f24bdf97be2fe45fe930917ed273e36489ce983f0dfc60f5523a7b2548ab62c78f2af95b0e3ce92c887d7114422b83d129360aec0ad83eaa0ab0eb482a4b5796ae2dc2b60c47b24e64c3a86acb6321aa2edab35d66b17cd46768ce8e4c84eb0ba413a567f8f3e59fa5d7cba717662e447918baead7f08bca3756bd8f2e0112b5dc04706055ae61c4939ca9171fbc9ae544b9c36512a60dcc2118362cf2a0cc7ab291535d66ba941915c94ebe9d78a98ad6f1e445264c6f83fe1daa52aca5518dd4a2e3f08a9b14b23f6a8cac19f06fa4a2a63cd19518f2150ab5ad5eb147e33d44689384ad67301439c8bf2ad5f130c23856ad840e4212b55c68518395a9e2a584eaad2b5a541d451498cbe45227acc4b301a63d042558f59112a22642e5882d0eee316c631c3f718c54e8e2ce93a29f630c1c7d856a386120804139569f80f20462b4dc0bd06a94d769ae889ead330c2413982b911195a4eab68f0b0eca3b649a756918eba009a539cb79168e29cc586568f879643eab43c1a9089d5a161169524ad03130c28b567f845a1e1ab3dc46f0f0559e647b9026acef08bca635675870e2b8a509c3c3142559c606986270956034c8d48c6326d159be5338e66837706ec0ac815d0be134162ce8a3314ce43b4384870b1c9a1b246824c27816217ca284c66525e602f42848665184e59b601388b0acd72ef45a78b6915ea3904b2fc3b5152a26e29ead3d527c54f965a18a99153e26bc49c965f27c9445e5ba8b8d17ce2d6c5808b3f222e2f2268ec35f1a3a539ab31cc5b1a3a422ab2fc3c3068159763308f5e993b1e9c64e4d538c56354ab2ad19d10c94e2e259821b0702)) (q (ReplayFast.packedGroup 6 0x37c08787b3008a11147e383e701c629c401b84c1116e0f7407380e9008e11349f086ef06022434a42444d80da15f411f85192aa2122c02d43e7889a0f9c22280e701c6024c7e380e9008e16f435e830105c209a4aa881f700b600dc245853122cd1af646384268b7b10449f084c524190f9e2268093021e1ecc06f84450f56328407380e3008a1ec4023881b1b5e00dc2de81f708e65814afc83e7044a4f849068e791772304435e858d0dae2fa47458a83147e5ad49ee8e24a41b1b943094daf81263f1c22280e91942037c08787b3008a1eac0238019098236bc28c848b2936016c100955105ba08fa7e3c0b91ed706bc7d94dafac0a11c42a885790a7d113622280e701c6024c023844d0b7a130428c9545012636bc7d981af145d36be05c810701b116f601b81f7044a4f8426285190b4a56ea226c44501ce03a407180df008e113408381af0b7a4f84517848b006e07dc11245bd80da51ac00c848b047e13feaa8805a889b1114650810f0f5657e423987b301be03a407380e3008a1ec404980471f66025c05c80d90916524c0e081f7044a4f842268bb9182213fc48b8be908a618d474583cf1b4256c46cd8a81112a171454c8bd9158e2b645578bd52a2a1f1a27fc6d71b5d11363729440888b037c08787b3008a024c023844501ca13fc22680970172041c7b585bd258e48342398fc7177230445e586231bca3682963c5ab0b624f8420580d8a41b011c049810f088a13fc22680b9020e3dac2de87b30192146425486b91f8f504c20786dd29fd3dae1ee8a71069a524c100826500b6113c24594eb097e3f1a2dec44d012e13fc06f810f0f660114927444d89fe037c08787b3008a1ec43d580930192011c7d98dc3032606d422644ff8126135a222c093088a135e05e85f307a6157c9ac444581be043c3d980450f621eac04980c9008e111497b8193036a041c6e1844d975230546d88bd71776227c5458a391506331490684a917b24f749d98f6b0e15111608787b30f561ec406f80930192011c035818b035206347d980b90b7a12a427d84ff09ae11bc222844d28261ae65dc8c11241a2f2a226c44d119222f435c444d80121ae41ee88df08a511160c580d9031a1cb42228565258e113445f881aa58f0f742278265069916f60c580d9012e16f4a49848b2a8a1462927cc1521ad16f60c580d9031a1ecc3d587b1003229c46d78c150b7a14649ec855b088a435e5eb889f150633145d48f3f9bca5cbc2ef45bd94e2305400c83e70b7a1114a4383ad249d37962e18bba9b632f945f18be717ba4f7498f4daf8b6214642de872c94e307dc1ee834c889b245c5dc8be91822114c74583ad1b51043e06f8093008e113403580e701ca06a46f29379021e00649e8410f889a024c0d48fb32926011c06f80b9021e1474237806b01ce46b407282790402016c2ad844503160d2c2d8895703b24de46f28d15182a29c445b96dc94e330546d888bd11725cb2226c0df0126011c5388fb31e7e36d40d78d151b5e4f842629005097e16242bd97250a4200540708dc304f208fc0ec820104e2016c186844d0882125c4788db09b5f024c79f80df008e0c049e5827103ee08ac6d780e30982184486b4a7181be024c02380bd015e02e4083857f2926043c28e84bf09824f8407d830114e115fe00c81f72836369c0089725098a4f3a087d4930916526c02d83072e51037e04980470f3e5cdc06f93e1098e3cfc28f80af0afe34ec69c80fa81bf1e7c02393fb0126037c0c581a900c63ecc26180b90a3e14742ac80d9a9363db402d4093808e03643cf93fb012601acb9997352935024e02380d90f3e5cdc963810b021e195c33186690cda4f84263809329365ce4b988354ae73526c3cf973727c2131c2888de301f6005c6e184a508b2146c2d68916812703643cf8047012655fab9bc22d060209c2b9ac0df2e42018ab99c10b01b21e7c02393fb021e0d54b9393e101be062c031844f09865cc612e8788aaff131ca37c5a50a35024e08580d90a224b1c3cf804727f6043c33186690cda122c2b0855f006e5c8c07080931b860d3c1f3879f0c3a0eb41e7946f04e208b42138457122e538c7ff546f861a0c04a3793e12c221a0a288d57f0a214b1e06c879f0cc6042c334866d0c3a2304963835527960eb41ee949b061a51bcabfc499199151be6d49733113e303a963c66d01b21e7c02393fb0cc619a430e81d9040a51bc1ee957f06020974963557f91821e7c138822d2e62104c0c694d9117e55fcb99d3dd179e2f5498f8bd6ae6352ac6e0546f82160d3a963d46f27c2037c963806281b3042c06c834eadbb2f649ee8bd7117e5b7206cc0d91182198c334866d0c3a0eb41ee924fa0b236a65418cf517b24f7446a40d98216195c33186690cda03641aa83ad07ba2f2c5dc8be9182239dc5418cf5249e304a06cc66d0216198c32b80d903b208146e18db081b3043c023830d0f6250749e581d12e52526c0fb820503b2195c331810b0cda036401b9731091636a46d857318216370a6d4c0470f6216cc6d4851a81b308140ec86570cc6042c334866d008e03846e18db10f6216cc6d480d89b632f2c5dc8c111cee2a0c51f8c13181a36c45ff40d983ee081428d84730ac2370c06c830d111a09c4171823e81b32f2c5dc8c1101b23a04462972fa7ba2f62b94d72704e2) (ReplayFast.packedGroup 6 0xa4e26d8ea717722fd450890d7189e0a4c5f484dd03d2078c0f58b231f8e2ee456f8ad1157a42bc8338bdb2e32196458180a31dbe1a2c34344dd94222fd45dc84db1d4e435c1498be909ba3bd46434fc78bba1a24acc8c1289bb225439c85dd180e1a248714293989e136c5dc8bf506563bd41498fc7171e2ffc26e8795164646bc0f490a32b09313e86b84db1d4e2ee45fa8a111dea2b7c5688abd181a407c609962f0fde1d4c3ad88950e7a1cec0f58c4f0bc1438e45c8c12a03f3bd45dc8bf5217e407a86bcef521c643d486b8c12a1eb2ee43198be90c3a355a871cbb90c762c0c3198be905263f1c5c78bff0f2a46ba86bc61d09b63a9c5fa8c0d0fde41ec5919059ae322f6a6abc905115d0a4e14984db1d4e2ee45fa8429135e3bd46ab86d316460e1c0f49199190d355e4d78a1116060884051863b1aad3f1e3b783af82862f6a149c3c3075e0a4c6094f599cfe28744dd862f1eb13e0e103805a9ee700640e890369dcb08bc64b4df183d21fbc8cd4db18f361e9c5ff8bf503d2344a6d7c9af177237c418d8d51ae2a2dda611c5cf0cca469c6e54b57895a12c461b4a7197d2190cb83908291eb18dc5cb863b15e91ff68c7831d0ffa21fe3a389e290ef025c53d46eb8f3a540235ec481147e331484c8e2f0bc116f6ab6853c889b06340874445977242bc2f0440584e209bc183820c87cf34ec61583a1881a31b2180ca831822589445140df8986123c28d409380b634046a8407d808e5cdc003830d2a924f2c84681a900fa015415b82031eda11647d7818b0cc60464062943701261e0427e96988127146c43b8fe680fb011c003830d2a924f2c114807d0352016c1068093144e130c247851b01be5bac22c818b02be046206fc87f2e3d024e056972280fb015c02c85b3041a126440e95f70a35001e00380470f3e5cdc04980af2e46370402380070f3e5cdc04980af2e46003c428807c81271af4049805b000e011c3cf93fb2e6e037c24580670601037e35e809300b6001c023879f27f65cdcabf80df0603018c037c06f118253ca06fc6bd0126016c02380070f3e5c82049c0070f3e16f2003c0070cae198c3368093008e037c1d083e70f56370c1ee861d022a111418091eb089e0b84202841104d2076447a4445822a0f7430e84450dd60d3422681d904ca113c20388f59172301c6088b5717e91bae08a83dd069a099494d844e888b0d34130836c87cf037c1d083dd0d7a001c32b86630cd219b40498047088a0c1c180805b1b8602bc08a8a71238e122c3758c23069a076412e844d07ce10341b743e7917622e445e83e6889b23d42098452888b037c6e186bd2796080402d81f7008e09c406f83dd000e02bc08a8a272e4e113437543a187ba1af400386630cd20c343d888bb1a4a0e84960855b0d75037e003866d0cc619a430e8445012e36d46d88daf061a037ca0e4daf9b5e3896ab48bd89b5f111404b8db5000e19b433486631b5e23045dc8c1117d23a2c3448a8319ea23449c08bf49b5f111404b8db5000e19b4334861d0cc62f5c44f8a8319ea36ba6e3c8c317b536c60228bd7113e2a0c67a8bd91b5f4f745ed8bcf1e06365e45f8bd299e71cdc72f46eb8916004c25f946e81bf0d3c22280970dd609740ec80931f0606a435e8a2f1b6a001c331866d0cae19a430e83ad087a112c1b580df00da0b8c0878f9111e2304444f8a8319ea3e7c87a8bf48dd7024c7c18355088e4f2a226c25d089a08fa35ec093017206bc7c14445800e195c33186690cda1874222444d881a5a1a222d0d711822ee46088bcb17d23a2c2e18a83198a177c112c6891825037e02396df04e1001e0498047023e371c7e38fc9012e02f405781a901be111422682250d7a1bac6d78d971182001c0228cf29b5f1bac22680931f9206a4023811f017a1e7cb82973700264f3a6cbcd9719e746b428e8ce30ab25a8c02d46eb8126011c08f80af088a3f240d4844d044a1af406f80bd012e3f1c6e3803b098611bc3758cf31b2f1ecc9274cf381263f24023811f015e371c7e380bd01be111422681a9044a1af401d84c308de1bac04b924f0de349545ed46eb9182001c02292d327b646b235ec61909823dca226c4450126365c35e8445008e024c08f80af017a3f247e38dc7089a230400380450dd60c1c02d85a50a5614842af92d28dd71af404980471b8e047c05e88c1000e01140578fc704e24f2c0e88039040212fcaa3805a8d7b3f1c023879f098e147c2d2805b0b7b080418393ca889b345406f8093008e047c05e80971b8e493a222c0df01263f240c98047023e02f404b8dc70d8a111480287ab0f621e7c3d9804517b61b9460a8db120b22a0c5458cc514723cfc38293dd176d11160498fc90352011c08f80af1b8e043c11295f1008e024c7e481a91b8e1112112c1f7044a0042222c617021f1bac46086f081bf011c049811f015e29c48e383dd1f9206a406f84bf00260c0445d810f283a0b84905410f8126011c08f80af017a29c48e38fc9035212fc00991eb060213042618dc7021e104469b84051dca438c13488b903b20f9e5e78c152e56301a087c0931f92011c08f80af14e2471c0d484bf00260c041ee845111ea2f6a06fc0470126047c0578fc714e2471c1ee8dc719e6122c28e85190f624fda049c44501c603a407383e714e200dc26094410126))) (q (q (ReplayFast.packedGroup 6 0x179c4648cdf0d05120e53e864b00d208e471485e71c79042e4e9864b14f21e54085967b2ada4be2085c0ed13a64d5c3ca8e332cf233f464c88390215006e5c78b5d00362f2a085ca79009e38f404b8f20807333f4076879519321a1424188b12cf238cc085935714f2192c3768a7d007201ac52a88c51c523c84785911c9e4318745f48b8f16462fd46098b03174a301c1c9819f007e1ef49a84e29a2a253b41b54a55acf22f6a01cc48301da042c3768a7d0f2a22c4325935701ea48941b68843046a58d401c46ed89060c563ca95008217120c71996790f2a33f40768c99062a5404b9788c911622954085836d06d61bb411b81870849295653b88b10cb20d447b98a7a8ddb5cbc464868506da0dac11b82351e7210943418f21118a148c01c846f0f0620946098e292af6295464a431599fa120c719972f119259e43ca88b101da3264a8083150dda183437190a706d90c563ca8cfd0d0a120c719972f11923264503950101da1a0c462956d1ede0db411a94bf002e16f402c83149edf03b43ca8bbd1bbe08d40c58368977b29ec04794be8ddb1bb479c836906d608d43ddd13f002e31fa241ccfd01da1e5464c8f871f0222c471984831afa192cb9788c91bb62ef47b78a9f12721eec5f44bbd9f0e38cc7c08c1289073e1c7198f8118261e54458924f0cca03b467e957b1c665cbc4648ddb23160c8464c8483177a231471491c91929120e7c38f810f2a22c492786650905462e8c58b5aa49f3e1c7c08b5d1f0e3e04b8a8795193203b467e8f871c66459c3ca8e331f0232645c78c1317962c0c8e3d3d516ed3e1eb3c8685238e3e1c5ed80ed0f2a326467285ec9f0f1e5464c8cfd238e38cc0768f870c9619948b34f878cc2199430e85cf171e2d745918dcb16062e94611837b033e3e1a90ec019206d48361a88097241a459e5c0916717994836332861d0b9e2f6c4648b8f16ba372c00dcb0300362dda8efc01908d6477a8e3ccfd19c2230445b972ea1ab23045e64ce1a16a2f6c9068795193243546be88c9238e304c5bb8b8f16ba338458151c78f2a3264464920d19fa03b486a8d7d1bb6304c34487bb16f627641da8cf5118a49923ddc6890f762bba86ad715216a1e5464c80ed19fa42bc8e38a77241a4354581520d99fa2fa286ad0d52aea2fd46098b8f16ba2ddc34493e3064247944ec4bbd977a170c5d551c799fa03b43ca8c991c662fa46098bb90d12466e7538b8f16ee56246a1899899fb1e5467e4ac39586181a857d0af1182477289acba316022c845ad8bb71792055c01f8f41226a13c28b6c0970277375c09d4fdf9fbe304a6ebcbcf17b21f945e941a795862eea0abcba309022fca09dd1dd179e2ea45e995ef172903b60768795283503b63ca80ed002e409c487919b027622c4a808157206a508c95c84cf08d6133411b867100f21d94a2681a71039055e813890f01da21b46eb413b81da055c26780ed02ae11ac09d89d282af1e54b71916d02ad04ee813890f0f2a03b48e3919b0ce2005c64c8cc90eca207443680b9284608e403480fb027547766f28ba8a38f123c2618cc902ad466e07687951d5a2b6c24a805b0eca42b605f8f7d8bea386c1a74dd1a15a4022076c79501da22b2481d60b1ba1055e8ee96e2827729dcb1c969e81db03b43ca95df135a055c03580690276471c07582390f0a1e2443684d30eca13e44e9413b82ae01a403588f7120603b43ca95df135a3ab440e805b0eca12642a984d320e61e2411c8f7d0276232a0abc0ed0f2a577c4d68ead19323afc8cd8157103a016c3b284992c661adc8d6c06d061d466e3c294c3108a003a75fd6e310865b120abc7952bbe03b43c080b300ae23dc48189ad0f2a3ab464c8ce7069e4b940ab944f012a3afc1658dc101f20b849f94ebf89a653f4036956d0d060c3c46587ff0d6d03b63ca95df1b2a466c076957d001e4bf4264960b1d7e207405989d30c1e0d3c0ab8094a34f0ed446b4ebf911a222c487904e81db1e546ca89ad1d5a326403480ed061e3afc8d691c71f36413ca6d519b8f2a577c64c87850f12210442294d701da0db48d691c7103a466c8d351c7825e58a28d6c6db2439469e3ca8765099236546be89ad1d5a3264827926d1206274c076864b0c16127c02b81bf032204e4503519ba4ce10827f4d3bf02093afe07687810472469ca984dd790721e543b28fe9108a210c8d18ead08d6123c24980130f1201e402d8239116216ec8cd8ebf1bae03c48d3c18f06d5466e072919a834f03940d3919b8172046275fcebf091e19c209dc0eb02760dac04a94ed0166157c02d516d9e3a21b48d1516797ba2f9c46288c917c21f94b3550f596564e745b050d78db21caa862d01f0b8201aca1e44b1843612c44168778a1474e74b45921a9f8f4b9424b952681e703cc0c6861289bf137c6774c4f9f8e50f226fcced189e1ea43d9879d120a23cc26f86b325ae11cc45c8c0d17d22fd45d28bff180e16746b587df2caa4f7a46fd0c52319137e47989050c96237c30986c5117230345f48bf5174a2ffc39b859d180e35ac3ef886514d229bc77a8e7f14723f343b9847309be418634292d691bf016489b88df25ad407e325916d18f53f1e035818d0b824632627c7af12064182613c5f32a22023c00b8c7b2c92185a343c7af116113763328c2685272ee414995c51821) (ReplayFast.packedGroup 6 0x577e15c820aab835844abe55b1ac6e1324aabd4f515fe2ed431d8ba0a577234460946f1918a1e743784ab3a5762acaa05c05700aa0f6c05c955710454c5ea82878320fa56027d7cfaf1a6d494e3c294c310b53c3e581838516b9202e30d8615099219e23ecc18f1e1d019603385610aae15742b18cc92b820194409880b07ba0d348dd81f700c65abc23885ed00961334a8287d92e6e003c92992511839494e48681ad2816114a3ecc61d07ba0d340ec879d11762f5c132cbcf17a64c5c5ea406580ce15842b195c119921f7403283ad24a608a40fb81d72ad2206c3ec942d0bda187413255698f320c34135525380ca0eb403385611992158c2ab80632d5e55a42f680bd0696187402592532b621e648f155b18fba206c132c8c504c9494e3ce9253115951e6a758f4a84cb2f5c44f8a8319ea234c5ec406580ce158466485630aae0d3c1a691bb016e07640fb80632d5e11c4a3c85ed09521334a8287990f3a099430e881b0cee2314ad8800f035a113c2068064ab631c7c032cbd7113e2a045ea8bbb17b256c45e788952a9d018e0318064a8f30d340fb834f016e46ec03385611992158c2ab96af08e217b402584cd2a0a5cdc00794791036571645f81fcab6335e45615479803651e433b40679ff6384a032c06700ca003aac2ca8319ea55d64688bd8aad30d3c9ac8e1b0ac217d2a98cea72b11200641c8059100222342a89530aaa3597c6e855458c3a188c3188bb9160650d4b525531918e54c43ed4407918e2dda1e8c3d1080e1152a98d0b722e554460da86691f9153fe117879922e50dd6051863b03d20dd418c8e891986332a8b8c5cf119a2fa41129589142245c2422c8451086003aa79c7310e5e16dc33a54e3a1be186aa6dc4c71fcd52fe2a38efea8df2f2ca35c8c11775513e4608bd4a89b23045eb54498dca1b9c2649441acfe003aa1cc65b21c14846190886510ce164c7c49559242230d2a1bc841218550ae47e86d911e101be334804700dd50a62dd807aa827074411c53f7a8da0f4a01dc4c10075493e20d841d2d7e003a0dec04720ba03a473d8183037931b6b69924f045e30acb0b8c6ca7db1b9c372800ea7c30f7422953db8f5249529e8c7ab1a9132ee49a89f7143232ec27853cd883a003a884c5610bd924ee315893a99c74014671509d97fe34864608bd0944b4ea484e908087c7067c320870a86bb1a443f588d086b700fc2d140439502312410d83831512293c3ba889706c20d740bb87410ef205a46bc893506b6034c06a83e31242010c8844313856a0c4a34aca250a9e250434a82a5264901be2db87b10a3d004e18687b11ead00463308d20801f0044009800f00dd4f2e2db8518a76717243a289e2a70317cc2af8f109903063464080f49ef3058c360457f8ab2157c3984029805200d413440e38d563de201dc657008e039c071857f007508961128bb8a6f3039c0718ddf006d01fe481960b108a01fa9abc611031a55f29a8d6112afa063430b47e391822e5237bc7e30ded4be61b4836b046a2ef28edd4b7089d459e3259469017a459c08f8123120e476a969d13120960604b1c52c797b223cc5ed4def975212045ec972f1bde3be2960d44920054ae681a92a5a8721e226dbcdb72186039ca71526591320e441a1524f9856133c117879329865b4ca1595df1e9250a49354f5f9226199c7af520d914a31a498751c995b2230456f51c796ba466e4608b4c8ee30bdc2ce803f033e1c2c51a8a37132e27d45358a1909e61dc4897518bad221c028b3c66528d21424a9392f30abe1afa8a8c65d2251447686a8be894ab499c5ae8b7706422952853cf0317a53c864608af29c672e3c53ec8c116fd11a67ef80399182375a00dd67917b61e5464c80ed0072274cb3c8e330036429c2348d7d0caa2ee44628fdf180e2e3c5fa8c1316062e947538b77234e1ce454c8ef514221d647178ede88d359e400d8bb92cf2429c7198cfd18261e5464c80ed0072006c2348a77233511a6719967919fa304c3ca8c990072274c00d90a70ce229f45c78b77133233d454c89b9142211a253ed679179511a63ca8c9919fa00e44e996791c66006c79090a717d21b1430e93b31cc22e3c5818b7708e6025c0cf8e4116ba29f41a88a07069e1c2cafd82b7289e163ca80868327da567c23450a7acf25c527c3c8c716c53c86b3c8cfd17d21e5464c803913a659e47198f21182618745c78bcb1afa2c0c0cf870514663dce67a89991aa13c8671996791e42304a7b7cb7511922f62790cf2114ee17e4076801b0f2a59e401c8cfd19325c548cd4f21acf233f45f48795193259e45c780392cf238cc4e9861d182629f4382819f160538a611a8b4fa79a0da253ec0ed2cf200e45198cf513322fd45bb86ed9e06231c603448383a22ef200dd67919fa2fa400d93570f2a274c3258e332cf232646098bcb171e2d7418acb032e2a471a00dc3152cf2006c5ed410b97022d3c57a8e4116d1006e4e993570f2a38ccb3c8cfd01da326408584831086211437680190036004a52ad5ad17d22e3c5ae8c1317962c0c5bb837b2cc5006e53e864b0c3a29ec04b85e7119238a400d91668ddb29e43258a7d2bbe40dc11a8f732419120e53e864b14f2120c3c28783144e53f4269834d00d60d4446492a50bce1a0a241c64b00321e0c3c2846b099a120c0878a7d1c7a)) (q (ReplayFast.packedGroup 6 0x2edc6978b74944b167417b904714d2265c4fa8a24ad3f025c6da4f4398a22f4a6c7cf431b1e2ca2ac6d58d16cd31fe8048b66902b0dac1b48c7f002a08ea35dc05900aa1aec40a569999da2eeab45c899112a2e545898af3169a4e2c5e8567d9cf2278a1bac37516992d7e39c8bce812b025403149bf937e2d7a864d0c9166911562098454abef2ddc18d8b40806f03ac01b437597522cc45e78af3172a0dd45895387916e2f6a896c2e305aa222a283d71b0a0e1d9a2ddc6550f361324896858b055d11b607880e901de0d9c11b8235214a003c03193870f065b8c23694a708e2527c294949b00b616ec2275387a21e018c007884529561df4425907d0b164b8cafb84930c2652dc103949b00b619e40d9844ea21f018c007947f091e41f2866c1b5122a1162783c069219932063d18f068e2f158c15c8803103a2082387c40f06d21c3c36e88f129b2211c97e823b035a074422b95bb274221e435587308e1f103c67583051e56552c88784510db21c5c38a815b0e1e4e1c640881d2bbe4c52b3cc8c1162559ae182841108ad1ac658986b1118200944648b08a81b22342248888a01b12543b546b1960a40348058391281a240459140e1889e1ac402a82a9075623247988d3d01c204faa06cae3036a5034b3c845708a659e4b31c2b30d63527c1b443df87be1ac2a06cae3036a5034b3584590616598ab35cae3281a59acb3cc40f164559ae57181b508ae0accb31ca8f162550360da954b1e62003c2d796630e610f7e1ef940cacc71b44589554b860a552ab2fc959147a2834643833d867a1782957c1b50cd21cd21d9c369255e0db21d8c3f107e60ec41d952a5a54a1e0a49bc93707c559565fa88c1179d59265a088c1166158e667f804b0ce2244c8ebc2052dfa09cc15a91d6a98b265c4fa8a6b298958d645888ad0ca22472232c0b908c9475e10291d6a5b7006496d562b8926016a283c5072b330ac41875371861e223291fd5f12096305291dc0b300c526966f0926c8dbb1b744d25093a1262ee28e9c66b19cd424e4608ba89363114c22c82d70621269e3ce8d7c934b1b7c007420f8b0e0634007409f8f5e58a443080fd0482173c56f8ad1157a566478e9495182624444878ba5009622c45c78be90c3a372c1e1819f041e2fd44d38bff0966027c8e989db146a2a647e5843921da52848e082c5129a26949b849a7a9fe378c60382e91c5a48fc21c420f9e3a243c4888b8f2b32173c3d788b11b9603f4a4a804b2c52269c5f48c13078652545d289b10d1e1a3410749b191aa2a644d7962b17b5083e5f4819f18260f0c56f8ad1157a2f6cb1589b31a5a26bc51c89d9153243b47e58439058a23245bb9093272225349a98940813f3c744878be92b32304c347868d17b624445c7819f0786173c3d788b11b96192ca4a8ba52c52218404f923b2c5626c46968a4f13b210e417482711bc608445ff820f1c9558ae0ec8c8b1e5948ee78e87af134f09cc4408766813f067c1e18adf15a22af45fa809f230209cc1378bff05d208442598439247634fa04fc19f0786090419581d9013e276c7e583ed26fa083414a89a6ac530e441c48c111b062e3aa61c90f122630346bb8b8ea8f722c445787ad123902ae0818105010202aa81bd4c30f1240dcb19947a944f006400a8a270efa1d9a41fc83d107e003aafcc9051905547e3cf88ad1162199c48e4fb9953226ec7dc4fc590963f12992c3c32649546e33280bd023d542e342951b17b553568238b8e884b01ac0368424a98b0bdc77f87dd144953066068bf5180e1f7cb155483912a2f345ea8bd9172a4d945e7544b9bde2f3a9cdc3ed1e950f8e2ce83e2a47b1a940a140b5816a018a528c19f247a2a621f0c6590c964ec43c7814311520cd49d08a5125da018c10387610c1e11c429b939b081e0f829cdc369293e115a29bc5bb03710f8620194eb081614dc29494b711960f849cd49ef922a27baa0cc8c50a761f6a8b5c4130822003a842c43d29a939d624d941885cf003c1199483109a0b9a660c4cf0b07184c36b82ae8507016414192e507550abe30b93570c2503cea858bc715fe18bc5d0407bab62187403d8adb0f1a3ab402d951f2c0a31aa03dc07b15fe56c430e951f18d62e84b02916b2786016410380f30b0617cc3b4876b1cea02dc15745838c3a56c4a8f8c6b2c0a4f0c10380590b064b84b0b4583ab62125403d8aff0c3a547c5d0916b01e631acb0293c3040e3302079c61d2b62547c63596052786081c404908501e61d9a03dd5b10c3a01ec3c88c6b2a1658149e182070b064214079c49501e602dc1a840f380c60a1407953c3a86a53122c1c5832b6201ec3c8950b040e1dac24a8cc186a20164ad88c6b0c3a02dc2f5806301e607541408cc109a2030400786db0c2a05fc3964cc18c261e2c36c93c28b071874ad8807b0f22542c3ae875f289617b473a80b728be158c157c2af01e6018ca8284710c26160c29f40f383ae08d43bf80f30c2d01eead8861d2a3e31aca8596052c2e2024a2580b72bf21b6466086132a0a13440ff94c10ed201642f580c10e5a1cac0bf890100f5512e2f8944b28bd585e3b38765040e127402d5605817e1abc2f855f9ab6257dca0d8062abef006424a9316ab6357c4b1b95b10c3a184c36786d917ae2bcc31e8bb8abe35b44b3e5351a6a2184aaf7c7912b81) (ReplayFast.packedGroup 6 0x3c4258dc0888f226431a85de84bb394ca4d83d906d233ac22382d5293e1b747a5937d04ba23c42bf88bf10b24bf4ade907c9ca70da422882d5069a0974a5b4e3d912a23442e987529bff0b5ca5b404387062a245408043149e31246bc94571c72035c44a8897237a432c7d089509ab70194b7e45a1904a350219ac0e900f20cd496995b681f702f403c946901f61374729849d237616841a844dd9ab63a4207dd51b0cca3a8c0bf84dd2a4e03ea6c7cfc7237535c6a278c0c9ab7196497991670e463a8a157c4cf055d337e34290e898c7006426792b895ab196482e8c2d18c62ab456a4c638cb230b4268905d031e317a1b3cad3081a1e24ae0836729a530e61ed844e95ab54143088f48941b063caf345bb8f3616ea505c8c5089126f63d98c0d168236c45914833828622c445d88c1231629b43d096910bda1a146038c1317fe2e945f48c0d0fc216746b590d88e8702f48e740eb81d640fc6a046d391822e3c0cf8b23072622ec6098c0717ea050c3de896b064a2e9401f8641020a025c6728e3c864b1984a3d40eb8ede23045fa8e79028622ec22487af1b061b4c32586650cc22f2c0258c0718262c0c5c78743064a2d7418187bd149603ac7254325918222ec7ef8c1323921dbc73c8143064a4c7479647438ede050c2248d83118222ec36986610c962f2c5d28b8f0cca2c0c6098abd239212cc5a08743013e58a41e18a9916ba28344d789bb143a0fdc8bf96708da71a1c224432586fa034c3158c07106220cc55e8a9913762874a4a8325174a256c62d83610956172c63143b38da6197422487af191903ae10883b306da0da40758eec936f192c343444986121b4c45d881b08921ecc01388c111761c045f495eb2b3a26dc5e592d70d0a234454d8a6b180e30345ff93a31749112645d86d32bd60c24460844917d233bc5e588b10cc217a24dbd5eb0bd3301c8ce8c0c88931b4c221c65d11610c2636988bb11821e7438992270cc219740258309003622b49fd881b123a5cdc221827303b211241d684d9980e2fd46098a0b1c591126773820100c60d3ca3680bf0bd2016c61c84d92931110e46084491ab6494a202cde308863d2a184c6d30e26489c330804b0c961e741848405045e1e7436992270c961984389804b0612101410888bb118226f413981d9180e2c0c5a08bf518262d746118377261e26dc9b449bd8da6489c32588c10f3a1984389804b0612101410888bb1b0657ac174865d0cc230345818b41174a2d745f48c231c9a0ddc4de9368880b487420243098da61c4c91386610096197432588bb11822b541844cd9a452301a184c79d19fe0c2448e4ad5a44e1b4c3898211045e2b54592cd8f15ce2c941c48b44861309c4137921d0612083256ad1c7118222ec5a08c130e86308c9b34a0d971e2d046098be907865c4a3a1cb8f16823f7c61f47138cca489a369c143011e29dc0a1879d0da61d0c69d87128e8708b4a16471382861e7404788c1141a003c4918713003622ec6ca8742941b023c0a189231182050c0478ad511761c4c00d87428da7023c0a188c111762834369801b108a1bac3a18ad58cb2039c6b84a0d811e050c38989238cd6489a2ddc5bb1a71023e4918d83118223240a1808f141a248c3ce88bb19b22c9a506c08f02861e7446088c9117628340258ad5045e46046f1921d0562083256acbb916822ddc5818c131d4e2f2c56a8b5c941b22ec0478a0c991f199c6474a0d91822324b8c8667164d248e0a188c11176337ca8f914b19be22ecaf5808f028623044648dff16822fd45dc8b0301462834240863b124528365bc838921e9248e051892316fa5ae45b249238146170c6c48923141a1ce462486eb170e5b3ca2d4dffabd62fccb598bb7160228545e48b3f02ae18946ff514b99be023c75286512e313a9645d88c111922c9a693c91319fd337e66f8913011e050c46088bb0dd61d0c7b0871299bf33fc0a14c29987e0f0c9e48ea48e2722ec693408f82861e74460801b244e023c3898c292c225c3cac086710a06130c9fd80629853023c8a588bb1182050c00d879d115a1c4c48e88c919be1a0ca648c29003254049ac855f262e46ca8a5c14300361e74460914b22ea015c0618c2899bf023c0aa8cdf185330a40314cdf811e1c4c0a1879d0036230446488bb0032540466f806b23665414ac047138286489c3ce88ad0036232445d87130cce1c74489804b27f6018c8ba8a070d0545d6460852f2295023e0a192270f3a22b400d88c1119222ec00b808f0e26199c38e89130ca2281c341956d09a65602047c1431176006caf588c111925b141a7808f19d22ee46038be916ee2fd45ae8c132c421ce41908f6122ea2f2ab62c8bb1182050c00d879d115a2474464843f1e9646cc7b09620a36757ac6038be916ee2fd48578b5d182608948d9567b88b211440c09298a0632e3c5f490311645559e6038b77215e2d741908c0d17ea3a9cab3514ba29659ec2de5643899e1e0a8a5c58510b6452c0349642a33b2e945328bfe9c630bdc3ef919d1d9118ce6068c13174a2fd43198ef89be30e1c62083c31be22a626a1cb03171e38c46a18e08ad7f2c045db96b5174559d6b5f8aeb2cea2b92b5fd6bf071a0e2458556bf96520e4c58256b5967e2c849448bf2ad4b302c5c68b0117ce0f8c5d14d2f971a2c045ad8b3f17ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2334234545b88265362a2bc845001e0c14445542d899e13440788ddf018921fe191887ea84b07dcab453e58c2e184c07395c0a6f3133c2689378a7b3211444653c981d233a2951d49b08764a8a9dfc66925794e8ea75904aa39f02f4332902328d2243c8e7536784164d241b680f50c96050c46553259222006c02c83d9061656ec22c81fb0a6e4bb49418bbca25b2454a4d845308a206cc7acc30b00b50f5e36e88f085570c841c1940e83ab1e5c2d68888830b21043c6907f11fe508c896941281ef0f3c1eb84031a7a0da400a83ab05b607541558d62802b03dc0c2801481ef53a40c280f69beb24046fa48878c8e3d6222ac1ad08a90bf64168863110e0bf298bc55f09414c362408639112a4c4470281e903d6078c833893d1282153c2a485e309ea028c02052d38f26011295cc89f19ee3712215c42b00e9343e0da89151a1d4a2e18596ff112547a63a791e8a39b47e42ee90cf239948fe0ec8d4ea4532444994521dad6e50d28eac3e3197628da6accd5920c946f61b4836d0316509a142c235233d075e3809435119607ec14281d6a33f0da41b6818b01e941060e8820899770e4c01f8935197641046bb4d8d84b236342785195819a026c8bbc5e1277e04028a3c4c922ed0cd632c8334a26b1e9c6a44c8d8f423232887d5931a91437e462883281830304035857d284942ce0f18d05231d41b60da8456a00f1ec478c4fe98c462d927b8c22f06e13d6626886129e7f1674727886b26320b1c4a64f33a74e3e1411590de9c1b0c3447f840f19d63834687817f29993836207845098d34e7c6348fcc81431a4c0508dfa9ba308d401b4d1da4122a0c67a86911c1a335a1f3c79307ce3d2a0dec6570379341644a889920d93256404961698531924a1847d18fa21f4c41588292619302624796ae97f724049574bf7835a1cc25f2c0630be92f8e03291a297bf07fc03145838992193c2c14b89840e1264aa142af855e50225c2c037025e02525a9cfe90bbd2bf66bb83e316292bae3138d04866b2b5419a4acf865630a2556ca15226929c659293e48223233408843e1a3c20f82528c5cf1e7d28861be8f5892130c6468e4885919a32523b8c5f916a518365388c10893f0d5c6e8446d87124c921f4c63f1abd0f963159194827f1ab448441399182576a05bc8c12ab5018e05b8062826b04d4031412f825e018a077c13900c503160778062815b02b403140b18162018a057c0af00c502460488062802f005c06240f7802e04fa00ac015027d03d600a80f48187005407b40b3a1664ec4460821101661b6437386e52a4214dc69b846d291a0b54442836b155a01240ec860d0c22018c45b88e5118622bc22b923f07ca123c28e851908e21e8c9ec40b3842242cc46080b308da127c0ec8f3306d603c400792fd291a0b5446188f1116e030c51083e911fe23f447b83e5ae5e1dc45288aef07ca2bac57a8a992b9a37da528ca51164252ec5d14a5196260e64a5d8e9f16c20ed45bc477197162c7c5b98aff1742303c5f28a5113310fa68598a2106d622fc45b80f107d21dc2510d557144218da3b8c8bf116e42cc3b88acf15fa2be2567d0b3116e1dc45ef88bf17122fdc58c8b9b17f62fe47608acf11f62a6454d859d298a2e125efc8c117ae28849ee4afd95fe2bbc5718afb15da2bf49838ace97132f7c6048b1d173e288447d803f17c60a3c5c48a99033e0e4c12b4bdf97be3dc456795fd16e6300c48088270fc23d4c5c54acf944223ec5b48be1159e2e043f08f529ee32c7c5108b1497bf1bd4afe88fb051e2a6454d8a9d132e29ac51c919f07c62c341c991d48ee323046078bfd1602302c5908ba3144223ecb978be7171a148e1c9877087d3230444e94f5113e2a0c5448cf5149e0fa448085370cf25cbc22786132dca0eb42548bdf11aa451a1f4d4f507d1030e0598f3306d603c455688bf116e003ca4690b32762018c10888c11ba613047b8848f0c3a193c238972f0a4614fc02b8c8101860d3c1d69007113e5b9c5418a8919ea293c5ef88d5180a31446055007976a2fec5f28c09181e4a2c6014f33883a34da24fd31527420dac20e94d288db08141159315279a0daa059d0b3276201ac03680b3098a53bc8878f33040a08ea059c06d00d6084485993b1118202cc077931500c6076410284cb0476184ca55861d206a5b8c2368bd707d3227c544893515e62dfc58995cd04a652ec17b8b9e816742cc036806b27620dac8038ceb29a610649768205069a4ec40318db5016622dcafd83e9093e529a859d04b01d24e9c207841d083610648038d372a4218548d994d30cb242cc11d96d700c542ce0ff94af2836520445b834d01722074afd90b2a367131432b86189e87293c7a1519d8c7a58f28c0c8bf17b545fe4638b66a2eb1c145e648f5918e56b231bc63711ea2eaa7f9c1d916622f645a68b7f1fe6149a8b3c8951d0d452e7a78e4c91af434446b4b5396a659cc3028dfd01a62bb287ad6e916f50dee1bd8aeb16160e045a24a7394e62d82874c1ff03ad37fea618b029bb711646ff84528223376c98e811116f541f61128be89c131a247044fc796ee2ee45818b2316820e34051939c9eef2ddc1128bb916062d047bb8bca9f434b2442c4137826e018a776d41b24760d3a2f5c1d90d690d4e2f5835328d93b9e24796809ca706d4334872c90b3) (q (ReplayFast.packedGroup 6 0x563455683b517aa01c458989d92099117e09e8069005e23e401c8cff0cd6197422f88ed0f16504c1a6835102be593222fc8ed24310dd61f6837b215e26fc2aa88c12bce01a41ba88ed0f050dd6af5958d0952134c22f8aad00322f5411c8cdb2e0100e601788bf1186563409e86670cd6197432888f911820dd4207841b083a003c42888b71a7659d45bf9329215e2304b5f8bc300722c4c5e7873914ea2cc21bac261005e1974333866b11f223041ba44838cd63c82130c02f11f24ca2017c65111822eec45b813d0906106c20e800f0dba23e445f840f11860fb4328865d215e199c335861d11821bd401782610b5e211ca7087a11cf21af45d48af3172a51ec73c8bcf09021d4c52289f917a2488c58946bd976e2e8c5808bf32d6a3534a1495fb1ef21cc2130d58d215e23041308bfd171a2e8c5808c051816586459084b32502294c17b8b3f133a44e49d4426184c233d45bf83b517aa3e545e9426193b2286c5258a67257e0ed45ea826115f22c641c9904c84c31c4445687b927624bb4064860709662c345ce87e1238900be2b3958d215e23047b48e791f0257ac35e8a1b149600bcb0c92bf177e098498e8a991dea3c6a35ed5eb1cf2563451f967d06361af403896ef176d1af65d98b9f17de1af459d407199ea28fc98e96cb16f500be46089f31436292c5e888c1172a42bc0178e790966181c0bc8071059e4c9a241c8c3027a0fb4328865d0cce19ac47c84830efa26e450d919b1ed242bc44d8b0d15c6480458c489bab1a0c8446092ad07022bca3bec8c1169a23045e884831186563409e83ed0ca2197485786670cd623e445f832113c61cfc4c28afb1446034c4e0835f07023da458d44838ca2230cac6865d215e199c335848317322fac5a88af709660c847a0889b1435120e4608b4d0c3a194432e866b0cce04f41f688c32b1a1df46908483215e0c8444dc8bf2cf9120e85788c11372286c2418aed168e39041908b7918b6360c1c08b0c8efb23045e888c10ca2197485788c32b1a1cdc5a6832113c62304328865d0cd6199c8578bd50efa292c5ca8f23117e26123bec7370cba199c30e8a1b143e28fc4fb8a4f0efa2d245a384810966350427588630ea51df650d88c32b1a194432e90af1d75120e25981a70c0d09865d78bb0827b230c8e788bf0ca21974857866711825634241813d04c21c465ca8b3106362f449978bd284c304f432e86670cd623e4460826126520dd667f8374862331c41eb426191f222b41b4948d0ef904f644d88c117a21974ac68483027a286c46088f90cd6199c45f8bd30ca242bc5ca8cff147e09843a48739217e278c19092f9169109869948bce827b22fc4608bd311f2226c4608bd1115a23e430e865d0cd6194485791cf04c2230409e88f10d8a069c302413d8f1e23e467f84830e221f8446688612b1a22fc32e8667118220944298851001e0c4409e970116fd0c460d6845308ae0f64188426186d222b41b580c9262a181413081d10d8a2ef4478932924851df63be83d69137120cac691cf117e194432e90af0cce19ac460889b12aa26144c18a4b1e462e524c2cb9d15f648045aa4983a0920c845a649559436287c5278bd31e46436c824489ba39e1dbc24188bf0ca21974857866b0c3a23e44608369115a0dac10880c9262a09840e8823b05c623c436286051e86287a388c8c12021120e4608bd5117e23045e987111182120c5e8471191f221041eb88f10f2a1c44481477195e6028c5d444838ede473c47c86510cba19ac333877111360904a33958d215e23044aa87a113062cc41b4836b09064e824c1c73f04820cacb3396bf147a091c5e7495591f222b244dc8c11f022c4a3b8c73f215e1874460877112aa260c44d898513822d345838ae324022c32583d58d1b062dfc7208af292ab56341908f81160d1dc639f876f2b1a42bc4608b4d04360c844c18955130a293c3b886c511e22094ada51cf8ca251aa8d0c8f9115d34ee3ce8d3aa07f471c131928319323bbc6c1864b10ea2fd45918263238e4a0c64c8d831dde192c43a903f180d21d63ca89111e0e103c6758369102a08ec47880f510ea49a281fd1c719321e5473c8eef0c96098c0088bff16062f2c5d284b3207e2d04123838d147a291c64489b50eee29fc108947d2b1940fe8e38c990f2a098c94180111b0624447838eef0c962ffc5d28bcb119a0024201840d264a4d9c1a8903f04220db48de80f500c540fe259903f1a7d00261b48815047607446b1800917b5418651f8cf50ea62344239906084c719948118eef1162098c47b87af00f2473c5a08b8f28f62fd48d08b229b4f2e645868b7923422caa08fd3ed2a2e47c4007403b89821314023861d0076047c09080af035607dc6d3800e9f7b011c9c185b70cd23ef4290846b2a0b02bcad2811ea1731b6c85c42cf8eee0b3c3b954f58336053c6e6530ba6162352a77c0270e0153a63258eeea9b723045e954d38162047aa67c657008e5aec73d81a920ba401400754cd8306003aa08c915061a5042a64d435259950462db9410a8b716bc9964879861a103c38f8df507ae0da40d694ce87a306b448a88790b6a0f4236fc6df28b5531642290c2a987052c08254ab9086536aa4cc6851d3d4cb647f932ca9031b8c370800ea8af222c7df885e8073233401c5261922a21149309456a8f7) (ReplayFast.packedGroup 6 0x234c4688e4d0dee13cc37d8151048646141b140359182112445d88c92c425634ab391e10069217634288c1181a35ac5ff879b11762fd4af5881b08922174753868090bb1a144608c0d1ad62ffc3cd8c070e722c8c45d8c1329de1a847818933153607640f48a6b168256ec81848239182304c4508a8319ea28fc5bb87ef11a64e441d68b4117fe4d2c68945859512293c75443e18e46192c32a8659119a2ee458192d52c4227345ae88d10f1e2a644d783e10b0a51745a0458587764a421f0c6550c962334b108bdb07c22304391865902861e3cb87861d0b7622ecb49858513065904526929d11a21a0c54c918713ea30342548be916062e947a38b228b0b050c3c783e118c6230439186592e1e16ec45d9693119211cc2df868302aa3034411858517d1208eac688d5075a0d3cab945859182196430e81430b762a644fa885c87c3230439186590c3a050c2dd8c6d104616141f08a9913ea25522c2cbdb0c96194406388cd0cb219544df878f2e1e031c3c788c913065a4c5268ed9253a1614341905327ce3d24a76933a8b0b031c3c785852c6926fe4669620930b12047e649838f1e1d924aac473181a21765d28b230b3a420458143e18c962324ac68651119a196432a88d511a20eb43ee88c5051e55ccaf58585069e0f849758764909b520c2ef48238ca22fa22c2c58500d603c607895e88b0b031c29b85850efb53ac9f9800e8b0b232403686e109a2186c98a94b70efa54742c2868302aa3fe49f3477d91924be461c878f2d26593a391c64b0ca2233483e408f935a23140474711875a0d3a1ffc3c907fe466206dd4eb001e3db411580da8e1b1e7c6f1470181d242e482f91eb0dae003a35ec40f036a41b4b3184528d5f0f746ed834c8b4f5bb4760455586a2081c684834e8a3b2194435829d058e250a241c0a90002518222fc49b0f4e1984290851d0af6443a211c8b121be1ee2189c4b30c5e3fda16cc2df27fa2232141c28314fa246a141c283050f29f448e428391ee2e3a106cd231b0252ea027c45f17a500a60388651002a3e34014870d0d561abc63d918d22ca44ac2f94029802a01c432892d7237e00a423584a100ae4e94a49901f244e00547c68905005e244c2d3402980e200548df92d7009e3e3448289130ca200bc9fc861705061b5c36d805700aa057c007943d1046128400c820d005222c211fcc13171e2fd42aa8c0c8053025c025823f1f5a08ac1348b411606563401482d90fb657ac60996b9171d08fe88580972cea1ee48888c31104a2134af083ab228657ac11f958c85074d6c9d28fe2847f4e745a040158ca2005445741d7a87a135425085f2802b1944b028071009600549fc86170dae1b6c386950d001e46fca1e88b1036e1ee411b93f302761e2a0dbc22b27a60b5c134820103ee016c24880c4802b194400a88b0806b1af46064015920a1944b028071009600bc0db950d0be61c042f68c7b286a005401a90b9047e1ee444384cf0efe003c1418063082a075a11fd2c301b608ac1139594806b1c04355853b0ca2581463d8015286a24140179097009650fc035806908460a0c3dc8b030946588c10080192b1a08fc13482e9050e217418980350fb50a1e5ae95eb18262e3c1be92c0850750d4482802f099e1dfc031828303ad06de4828651212e01c40178473226e11ac02c86ab0ab215848df94ef00c6120c36b86db0c22128c912879d0efe06dc38888c7050e57ac0ec90f70eb6291c4ce8719805e2e946ff8b228e23108417388ca89071944b02909718f64d048e840718ca201c44578d7d09064bcca9380bd0e461c343559555226e4632241c651115e2414388802f0efa3f448e98079090628b4074836b274e10947d74483a3a619447e888af120a00bc24180e90e3117965c78b230bca2ffa3bec02f2e2a1df247cc8c717a51df6017877d075d226e6d28f328efb563432888af120a35f43888d71005e1e7456a86bd98262e3c5fa8b5d150e2c8a038c6511aae50bc29c87111ae200bc35e879d168201c444d8b5d0632304c5c78bf5174a2ffc1e183730fde1df461f489b8ca242e47c286d71dc101c60178c130a7200bca1787110d7a1e745a0865121a201c45ae90b91f0a1b5c62f4071ab1a35c418d8b8f17ea2e945ff807106e61fbc3bec7371532486c77a8293012e1d4c239922e8e23244c74846bd805e14e42d3cc131ae22e3c5fa8b410aab37c45914539a85e19447e880791f1a2414489871901d21e3c0178a2d0907231c524445fa4822c4a20fc8bf29b50dd629c8f2284c320bca39413d80b650d439585590bd904ee17295b880e31fbc98e402f805e468201cc1ad001d00be45b8261005e23e467f88bf1186563409e83ed0ca21974857866b239e01c4207803917622bbc5a48b0f175a1ce419091b4807323e4017813d00e2104436e8413001e214401c840f04c222fc67e95eb239e199c67f86510cba42bc335861d0276025c1a78351075a4214a4d81d92826169c3c5873109521a1455688d91532120c77a8a1d2b362e647a08b508277199c13088bf0ca2197430e88c1027501c601780390cce23e467f8261117e194432e866b0c3a2304038828522da29ea038c8c111f21874328865d0cd6199c857813d07da230c01788bf19fa33fc130807109520dd422f8555083e34dc269c8530f1501c61bd89bf2bd6))) (q (q (ReplayFast.packedGroup 6 0x1e12143c073004e06fc45642838952084417941bfa16a2472039c0b30bfe35c40138825085206fc11e828324aa301c5688be917722c8c5e5882b10520a1c5d2859d216a40d41128c1310fa12a476089f314662a642798e850e16284401f86c923ea01ca143c027037e49543dd4283837e009c9288283050e17fc0139251016606fc11e90af085235c441296d327b6339c5ae8c0715a22e945f4907d17722f2c6098b410ce220ac414859d1d8221f407e8a99143628cc508970d0e16558c03942878bfe009c92880b3037e08f48578d7124aa301cb10907d17725b5460941bf8bfe009c9c781bf258a489c58192510c3a0a1c5a08065234618de2248bda850f304c6b88c07105220ac0598bcb17d22b7c55e8ad10bfe20945ed8449206a5b4ca9284a916ba08440698f8f06320ddc1b086c91372253467a8286837f009c2ff8825271e06fc81a84a9016635c49288ce724aa304c30e8c0715a22af456f8ba517d22c0c5918bcb105620a42ce803f09e627cc4fb89f519ea28dc53486f70df61b244a682878f8e3f4a0dfc2871ae206fc5818afb15ee230445b873912962c020dfc287037e11e6b3c8b22850f1f8c5d241bf8bfe35c40138825007e06fc1439255180e2fa45a0859d0c8249446098783095213cc3de89f286c72f2c9558b5c850f49545fa41bfacaa4474a3380b31ae2472471281e9071a2a44ac688c3180e2b4455e8bcb105620a439c8ec906c624ca059c0b30bfe009c4128d3919e2009c67780b324a206fc141d2552c4106fe0138d7d004e33bc41280270bfe02cc9288cf11f3617e46b8863724aa301c5688adf174a2fa4609907d177220ac414859d1d822a7451c8e850e1605bc36640b3a8ce17fc0df8ce70ca24ca448e88c117b217fc01388252c8606fc9948ce70ca22474461958d19de2304b9787851caa07440ec8d7d1f36012c6b8828f153a28e423c82870fc21dc4b2280b305051dc6b6991d714e10a0e54f8939153629ac53883b528ba0a0c5398af5205e2b8a23ccb87173a2f841f18afa837f009c45885ff004e20943c1860f0cb2194467781bf1d4a2f6c01388ad116e230c47395eb2b1a2cc41b5831b164a34bc3b890a2837f17fc01388ad104a1e0c30791332c8653f432c86510c3a1e14677936d109a22dc4618a07012a025c91d81bf08f12136328802719de1eee85a962088f3230445b88c311ce5cbcaf5836b032211e4a6b822d109a43d223cccc5142228cc54c88d12d490a0e141847917ce2e8c590864123a911e63f083b5234e2a6454e8a9f132e28e449c8afd14e50bce2798ca9143104a69808bd281570f1423c403585e61fdc7264027806a22dc0134035a16a009e2ff878f01562304013803481572f4c5ec85ff0f3a2c4c2ff878f16be04a45ca80ab17b617fc3c787bb1ae2252e0178bcd179e2bcc9b2938917511eee41288c32b1a23ec017878f0f3a03f45ea882912aa2b645578ac7179a2f3c4a58def16625a642fc87bb169a069c1c08321159225bc97d8e2b07da3e924b7c3210b92172c72189250f8e556477447bb91f61eea4aac61d1de5252e1c694908f77103c67582850f7623c2055c0ab005e2f6a055cbd30bfe1e3caf5879d02522f54055894b17ce2c545ee8b811be22cca4a5cb1316fe252c6d38bcf1c622cc24a5cbf3174638c459f4877a2963b02055c5ff0f1e04a43ce8bcd162657ac5ec832b00f221dc9ee868f0d1a1a2442e8ad9155e2dfc5ca8bcf15e6167477f8393033e00fc3208a6914ce25b467a927d204202aa43bcb7f05ee21dc5798937172921de17b807910ba3f5c54d8a6b1c9a2e5242ec66528d21d0a2ffcd71102a23042ff48159ad62ffa2ffcbd1104e2f4a26cd3b103fe52bc325834d012e22bc67d810511ca1dac4b7861308e627dc6944129825235c2226c81506d601b422641298252536c60341298f36209c84e4027825230346b58bff0f1e1e6cb10802717b503de07b88ca825330346b58bff0f1e2fd43cd879d182604a434285ff03ce320c489823f168219f48dd9395075a076426c467d980e1ce45d28c0d177242bcb2b90bf1a9a31741d68a9b2c2517fe5d28c07181a47840148bb9217e3174121cbdb1536232461241e7980e2fd439c8c0d1ad62ffc0f3962729820a1443b41e796062e945e5862f164600fc5fa8c0d1ad62ffc6098c07104a4a0c32e8b8f047e0bdc1c98b410bda1ef4239899513e63632094cc07181a35ac5ff878f17ea206c3ce8b230f36304c3f08f030d022a642398ea71dea53bc32e824704862d042f6943507aa232a013c85d118230346b58bff0f362e945fa8c070e72112459188bb1826206c01395eb29de4b5c2fa85ed17d22f2c04b861d0cca1674581803f02523c0c4998a9915362a744b689f514d628e42798e4d1d06092c2ff8100825323046068c07105620a45fa873908922c8c45d8c1315be2af456895eb0d1e1a341b187530eaa090c23b81e724e60eb462980cd0b96584c61a8fd315260ca4094894a86c71a34347859d148a28fc51c8a670dee314c33e86fa84871ce43aa824703b20d345a0403590ba23046068d6b17fe1e6c5d28c07105620a45fa873908922c8c45d8c1315be2af4568881b004e57ac5ae803529de17d42f68be9012e187461186650b3a2c0c01f8381020225ac4b7896912da28fc67a8a6b13ee312451a8e470eaa) (ReplayFast.packedGroup 6 0x1894857959d117601cc02487a700e22a6450e8a11148622b4ac4891d08e6260c526881f0aba180c28d8b5d0952387a039c6372e2e18dc7e88f6917b622ec6038071153239fc060891d197e56340398bcb181a56743f08be9142214442f4952f2b1103063d48c0d0cba199c33586512c722e945e58f2317fd01ce6098f610c960f8437589cc80e301cc5dc80f70cba01c4060881b07aa051c14743d581ee01c41d98bda851f03046098b8f181a01c46038f95078a2fd43ef88d102a21ce407b86f500e62b7c55e80272c0229a477a901521f5051e48988ab29de2f6a060c073177203dc32e8d5680e301cc5dc80f700e2241464e86ad0cba22acafc95a120c617b43ae849d11c2057c060919680e301cc5dc80f70cba301c6068c1300e22d049808b8f122622ac8c58bda80e301cc5dc80f70cba3f4467380f700e62ee432e8a6d174a30345ff8c13212e2e3c4bd8c070fc2009c5918e6706ea22c44578a691796462c4cb80710e324f0c0ec88cb07aa0d3207bc07317722fa485a828f1606112453684f90a222e946068b230b3a00fc3208027180e304c3f08e4f14d227d427984a909ea11cc73f8bb90b1a1e3c5ff85e90e7e3a1c6e58b5d084603dc0a3458d980e303460987e10b1a17a46778bca8b1b5a4c3b48983149a40b40ff929d17c914466038c0d18261f845f487a919de2f2c45685e917c6247227cd0b5180e303460987e11db511266038c0d00e642d46098be91772009c5fa881b1e062f6c3428449164614445d2866109f114463f08e4f14d2299c77a8ec90f7a2d02147cc07181a01cc85a8c130fc22fa45dc8027051e2c8c2888ba51c9e29a477a858d17ea3c0c764868518322d022c6c07317721994673883317b514460398bb90a221e9c9c7451180e62ee43328c07216a304c5fa881b1e062f6c34284f9acda17b2147c073216a304c5f48bb9051e10765368636851f301c3898bff0e7e30343f08ba50bd23cdc5e58a6720c24e5c5fa42438f4e33ba0f3c0d1019a30da0dcc181253e06e20a3cb8f29aa042e1798a6e80e72f6c0398be9180e3034984959c80e701cc83b40b39ada2cda039c8cd0b9e2f6c0a188c9184a518c4898d0723c240743c7867d17e9009e039802f050e23340f3810b00e600bc1478bb9004e35c42ff80b3180e20ac4148287028e079c5c7824316822a6477a841d1646489c3358667174a58e485f8bf4883b2a7c49c8073005e35c4143814703ce2e3c9cc8d5086f70c847e9428f80e6009c2214243805e2f2c3f08adf15a24c041e1831906e62a6490d89bb012e385c61a824322a22f6a121cabd15a242bc5dc892712b5079e03980271a0d051e03980271a0e01cc0178b5d050e233405985ff1ae2009c4128b8f282a22b44588b030c3a199c38e8ba51a762c8c0f38cbb0485042eb8a8c2480e702cca378027050e23340a39407028e17fc0398287119a042c96a911d016629e483e92bb1772562c54c8a1117b639844648449012e14441658f76828f009c2ff8073021644741438147004e10720a3c8c1047a2604366410b850e01cc085828f028e4472147c8cd0bfe35c401388250fba4b543f095eb170e40d4b8f88fb09f222aa0a3c0271ae217fc0598073050e042c1bd8147180e49545c34147919a2094415882914f242bc20e8ad115be2e3c83e92bb1772562c54c8a9d1dee284450e8a3908e6398404b828f11921634364894712fe180c2c7870b028e068407e8fc7050a22c453d84fd2069180ea22959f098653ac9f9836906d63744007458d8e06163ca22959f095253ac8128602883b2304147437b9ae20a1c4668073016617fc1bd88c1180e2d7453c88c1157a2b448e490af20fa232495d8bb92b16563454c8a9b064229dc5088a1d14b2256c5818e612e1a1d1c3e487cb01361f421bdc10b004e0a3e5ed925516fd042e23c810b00e629dc2ff410b80e617fc53c8429083a0dec2c688c1050e35c49ee88c305ee10a4ac6828f076a2a6454f89bb1272042c822900315cd16361438429119a01cc0598027123a22ac3368a54883b10a414388cd004e10744609406883b2f6c1438d710852233403985ff004e209453b80490ee2106420d841d001e51fc26395eb14f222b4442952311d22a6cb7d858c8ee317fc0398825004e1e0c3c28c711b82130c11a96b0850f567407d423da49e3d2a07dd46717b101ce059828711822eec14388b711822f6488e828711822e546b885ff00e60a1c460823d004e22dc3dd8b7f0fc6189c5e980fb0fc25cbc3b88ba91dee3be42398bcf0ed233247f947e380e60a1c4608b7f050e230445b8bd9050e08f44608bcd0d9b1b345a647bb80e635c42ff80b3050e08f445b88c1215e2d345dd8bcd16fe2f6407d86cd95e6139e9ea8fd281f72f4c3f08bcd172a167438980fb16262cc477f8f4f025108f614388b7104a009c2ff80b300e61b3469d823d215e0a1c4608d712e5e1dc45f38be117022e5c5d58b150fc23b0477b82f715322a6c2398c3b132e29ac77f87690f0a139c0ec8d848ee338cc5ca8bd32e5e2c4c17b8bd90def1f8443b46cd850e23045ca828711822f340138287271e230437b86cd15e51bde0398a7d050d1b3641285ff1a7623045898d710c8216742ff8027104a00fc1c9828285e70e4c01f819f0c8216744b889f91472041484083e3012e38ea141c7830506)) (q (ReplayFast.packedGroup 6 0x2b445c782cd28ce304c83e846d06ae12845fa8ea704fe0202250c12728ce41f4591839317d2067c5dc8ba5007e19043d0827f12d60e9c08280c901462d0400d92db25d911b60eb812716460b34a338c1317d22ee45ae8cc70893006c1d742cd96062e3c5d28c0d005222e406ec2f717d21904609907d0a4624dc5ff87ef17ea1e3c8ea40818726067c01f864112d626544ec89f31466431c1d38105032e13c48408705010203742b9859712c6259c629894724ea0b34747427fa8ce3dcc60941d796462e94581803f024e2fa4320864b03ae185c8c680c90d8a09fc5c7819f074e25b451a84430e0a1a145ed92d719ca1e84458444397d2357c606427f8c963bbc11f41d78c96173c5918ba5160600fc0938be90c8217e4254827f08e6075c80f80c909e227cc4fd8cf512e60e9c5c788af1dde241c677802918261ee4463950b093a1d84ac695bb08473ad45a043a7833e0e4c08141d783ae192c268823f0f2a50b430a8a0d06e208dc87f8bda84ff09fc11f864b0be6025c96b868516462e94581803f024e2fa4320946729d2006c6098b8f2cea2d040cf8105297a37ca13fc64b0be6025c96b868516462e94581803f024e2fa43208cef184e09fc5fa87b928ce53a46098b8f033e0e4c082896b19ea1ef44cc83e1180d09fe3258cef0f42108c5ed41d78c96075c13f8ab9047e1e84916427f88860e9c13f90c51e21110e0eb864b19cd09fe0eb849d092a0e9c2548b230c96049c13f92eb0d0a11cc3258ba5160600fc5f486410052231c45c84f12b1a304c4f98cf51d6a15545a043a783ae192c0938be9174a2c0c3208b23231a185c362818d287a3c442f9868508e60e9c606859d1ab242021d3c64b0c2e46340c6943d0be6127426a827facc222c20ebc64b03ae09fc8c68617031a50f49c0427f83ae2c8c5818b5d07022e9401f812704fe0e9c96b86a117b50e9e254864b17d22e94581864108e6157c2788f1113f627dc04b90c512e628dc08081050192067c30a8b8f0d8a3bc48328c0c84ff12a43258be9174a2c0c320868525ae3c4423990c5012e13c44fd8973020a067c5c78ef1047d075e0eb827f0d0a44ac96b41d78c96463430b818d03ad09fe5918b0316ba0e043258ba5007e049c5f48641095209fc606859d09e627c44fd89f7191225cc51b8ea9099e12842f980970202032430a86c520c909fe254827f0c96274c6779137184d09fea338c1317ea2c8c5818b5d0702049ca74801b17fe3aa47ba8a4b19ea1bb2093c27f181a21cc13f8c0d121e049c69883ae824f0ebc5918127174a19ac581803f0ca242bc5e5861d177209fc606946718262b7c55e8ad10f2a006c5a0962701460e3481b83a720a2285c508847312e626d454c919522ee034c5ae8c99046a2e3cb2283c3218e11b422d81d903ca41fc34887dd11b10e9e5e58b41206e3624239905086c71c4446a40b1816217c21a4cb5d179618bc1a4889511324e2a1a4cbcb16ba034c259821b1e8246dc511889713820d8a13fc861047d049e37a8b2315be2af456884db06922ffc2218bf508922414489890f18262e3c60680290f82231c17b87ef0e6e56341da931d1ea63d8c54c8a9b152620b477a8a6b138e344c87c875310d6077c2a2859f140628144cf894d18a609fc1f98127074d112693b87ad047d110e3d39277083b243c11f43e1918e56321a4cc8f047f571401440f784362f42059c06d00d21bca038c7a7286100a685a8073168201c454d8a6b153239fc5088c07181a009c60987e1018200a45e580b3177208fc1498f2317fe1e3c07b83d5171e0f0c673866b16060e241a443d592263da207bc78f09b62f2c5a08b23206e03dc82891af08e63624581423f818201cc5a0807115323bd46038c0d174a08fc7af8913164640ec7648bf4847f2e9405980731682304c0388a99171e0f0c6d78b0307aa35cc11f43d581660304147c66720b102ce06080731682301c0388a991dea19740598ba51a2a304c606865d051e2e3c591823f2482126c893921d17fd0a3e7af8913164636c445540b38182197484b8029179630346038071153239fc79180c10cba304c3f08a9b14d6009c07b8b230c6e339c5ff40298182301c039807115323bd414783d5005202cc3c78442816701cc14780c1180e01c454c8ef507aa2d040138e7f174a00a40598b8f18260f0c3288c0d1fa21792059c6511226329c0598bfe87ab304c1ea89bd19e10f565a086511a2a2e3c6098c0d164608fc920953717fd0a3e0608c1300e601c454c8bdb177219445a089af028623248a3958d2bee2e941dd82930a721e3c67882208183301c6068c130fc201c454d8a6b004e03040a38ba481830304591841d01822c8c0398b4100e22a64508907d0c6e0b2c7b095a6818301cc5a08c07181a01c454c8a111dea3b245fa8a6d20fa0b2c6e995a680e701c454e8a39153629645358a9912da3bd46038c0d004e01cc59180c117ea1f7c97790b5182603dc9878fd9051e2fa40a3959110ca2e94126824b0b2a0f542e78c7887ab2fa46098adf15a22ee483e89e507aa22c43cd83ae87ab1874336819716050a3e94190970cce3a9a060c027180e01c454c8e7f153629ac0398b2301822e9485a8c0d18261f8407b81471a0e02cc3c78bfe828f30347278be881ef30347338b8e818329b41d78bdb17720b2c58185bb1796) (ReplayFast.packedGroup 6 0x2af42ce889f15062a2467a8a6b13ee39340a382c7085e016446983ad053e250c4a2824113d2122401f8b03022a26c2217cc0d1822304c34285ed0c3a227c5448a6b1c9a16742fa868d0d1e1a2446282e90c3a304444f8a8913ee2a0c67a8bf518262b7c55e842325a6234c59183ad053e25144f48489007e2c0c08a845888471d94526881e880330446068be908e610045ed907d2d22126c5d2863f0b3a227c5448a6b13ee051c27584a9104a23143c188148803304c6088efb17d2346c200849b273e2e92200cd1b17d23a2c5dc41ed981a42d40f68ba5084610046098b8f1822227c5418cf5272510066098c1117d21874321863521062c0c5dc840117ea10c424b842f07a6363ca29442f885e2e3a218cb8f2a4e10be5a096a12a7910062008b8e884742d41778c128803126c87095270d0a2d04b5083c31d3d0d263c8804483db42d460981ed05df07f496a41ed98222fa431f90b5113e2a0c67a8c13171e07b461f8b4083db07b45fa8c1117d218fc606889f151229ac26d903117b64b4ca2e41ed97d2304431f90b5181a227c5418cf51826136c3a48b8f0b3a2a2453587ef028e4ddc72682ef05ea07b4753847f08e62a2c51c897115be2af45688c3f11a64c7c5a0842f02a210c43428941088630742fa8f3f2a4e025c0bc80ff160507b63f7889f151227dc5418cf5147e389c275875327be1d6c2ba873d106e30fc0f6898d14c50d0639e8325864e2562131d3f31fb905360a4814d020908262118b7683af0adc0af805a809f2dfc0278bd0824f16c4085c4990a41002625083410011004605e91bb0be6125c9724009802200240939467064a0eba07ac55b0a3100465ed80090286004406ec8c5005100265918ba503ae098c5818209168203740858bf506822ffc39b8349001227c46448e4b04220db41b491bd081a03d489f400984122d045918ba5024e075c13180dd02162c0c1a08bff06922fa41d78ffb06ae2f2c259803f0c4e354c27984f1181a163c239946712223bbc64c8c131e0e002481f94eb081a200c41e92a3264a0d3c02d85e70a5a15921a0c01b047d042e8be823e81bb08245a082631606049c5d28b23171e519c08580dd17b6050c4bd88c500e61e84128c81d2c2d0376076878f181a00a406e897b1929042e0939467182608245a082631606075c5fa82510682006c60687ef02150d0609382091682098c5818be917b62314369425197d22ee4857907d089218ca104cb23174a098c581803f024e2fa40eb8bcb0c4e0cac1c68209177242bcb1380a304a22e3c0cf8b5305d72f6c45d907c84a30ebc914823e84132c8c1318b03071a2e9401f812717d2075c5e5862703fa00a46039467182608245fa947b03d2091c51e8a45148e31244b8899d136a096c17482eb122240fc069831918b6040c1a083ed20a908260fe802928ce098c5818ba5024e075c5e5825104121f748be82eb98262c8c1c6832b007e2fa43138adf15a22e3c0cf83c3187e2a6454e8a9f12da28e449c90ed29ce28ec1628025080109460fe802928ce304c6038b2304c62c0c1c68ba5007e049c5f481d71796189c56f8abd15a226544cd893519ea25c451c89dd22fa2e3c0cf83c3187e0e9c7d190ed29ce28ec3f587ed01a20b144a7420983fa00a43d094671826301c591826316060e341958ba5007e049c5f481d71796189c56f8abd15a214e454f8a5313f615145ff8adb130640dc83f8473092a08440e881d909da08241288295056250cc35b89111d7e3e8c5c78167187e0bac9d5454580521e84603803f179612cc6b684f309e220948be858f08e62e3c4468f1305d25bc229cc1fd0052519c6098b2304c62c0c1c6832b174a00fc0938be903ae2f2c3138adf15a225cc49c917d171e067c1e1853929ce28ec1628025220a100229cc9f1191226d40fe802928ce304c591826316060e3429c907f03b2322c7e94539927225cc01494671826301c1958b23174a098c581803f024e2fa40eb8bcb0c4e2b7c5688bff1ada52b4012917d106210045c74511861e0164a0c410b974a2fa45918b8f021640c2284cd7709f30bcc4cd440187860e9c7e580d101a6100226ec8b917d20ebc8578bb920fa2474994863284c7098c26e823f1222409c1d744dd84c60ebc0938be9174a098c5c784dd0052075c5e586271646438c5f48ba5181a16745c78bb9119a1a2448e932917ea3a9c3f78f972c7d13760939467182641f41d7879500362d041e18eb91682075c5d2812714220a4cac4847309ab414481b426380f2049c9c784f910ba1374a3387a11826135413144dd824e137227cd023024e244426ec02917b6142426ac8c72b4509fe05e855483af01e40eb827f17721374250c12708db5c54ad1427f83ae09fc2e7865919ce0eba13fc5cf024e519c83e8ea703fa1a020ebd0b503ae11b4093827f16ba0c645dc8b0301462c8c1c0907d06c7304cb8a82cd8942563213fc1d7024e41f413f8bb916460b34753917d00520d8c6098b0306560e3405188c72b1a57dc250c3bb21290d8e1b18b40859b075c093907d182609fc5dc8b23174a2c0c01f8be90c820b344b584a108db11b45a044a1871a028c08085e30192284469e8a991d6a5632236c1d706c72f6c0a188c5003601ca166ccc519ea178c04b80a306c62d0213fc1d71772049c5f48ba5160617e45918adf157a)))) (q (q (ReplayFast.packedGroup 6 0x7f424286a328da023453680090f52012c7d8448591822d045ae8319002e2c0c06386851772028c45d88c11826232416641fd91821a7434c8c1303fa3044693800883fb23045dc91fb07763f4a0a3c8c11826031c3428abd15a247245478915052a0c2c408888b1126498441c83d10b6e301c5bb8ba5077618e486e8a83198a33d469690cf11b2322c84881470fd641aa00bc8c116ba07f4004801729ee2a0c67a848511760232242c8c116821a1434e8c131d6a3f4a00bc8c103fa00240ba846d151e1a6434f8915036a2934185881118ee4cdc4499261031616dc38d80790b7e005c08d446d918211b20fec8c10f261214351946d0d4a1a6438981fc890b23042428c1117721e4c06386a9182612ecac38a8f17d2023484d807d1506365443e8bca897723043c986a9182612146088bb916821a145d28639097630346f6910c8977121446087930d52304c6088bb92df22fa4250d2071fa51216460847f9b0608fa0d0c7a90089031e46080c71682112423f88c503423044014881d247a4ca46c1886d171e34ec1b98b5c834311fc46080c71682112444e92d30fba1aa40d08a8f28da12120d0c8c1018e2d04224889d25a61aa40d08a4c890b2ee4609868508022fa223fc8c1018e2d0422486851ce6080c3538a8f28da304c22e8c1125a606843b2445d91822ee4739820303f207645a0814318ae2324239958d2bee0eec1048a99142226bcac492b1134e2c0a224c00916460e3c60840c79182031c22e8207040a1a9c5478009011a05d41a784491c36416a22ec45d06a9031e460847f182200243d488ad1fa21c742f380c700361aa401486f1123911fe0b088c1113a11fc10386a700b62a3c2b1855f011a05d43b2447f869a117670d8e7288930d3c9728e1b29365144739444396ba10c61c18b2283435a4444e88c106560e441c796a12c4a2c0c59181a1177251b4352869903fb080c63b808c83435a44239889d0d0a23040d09247228106862e7855f08e62304609808d0d860c340b1815d089e53ac2018b7722e203a4a6786e120e216fa0bac78d0089051e66285dd13c61534883412da8ce02360f68c0d182604543f78431150633d404680cda0fa4aea046cc0d03da04542188a8b14722a245358a831a5a33d451f8c130fde30442148be915be2af4568808d174a18fc2ce8147019a2d04276812d2a9e396c723851c825b1fbc72682c70c7e1cdc39c931f24261a344a0892d1286297c8ec897f03d220dc9d6805f263206841f440cd9826303408a87ef03da10c45448a6b182202345d2814717d239345418cf517b627dc51f80cd089217e41638c0d0b3a18fc60987ef17b610a456f8abd2a9e1d4c723829d08e611dca938b03025a2ddc38387c7128627b41cc824d104613cc3b78575097904b60ec8d62819b304c60681150fde07b42188c11011a2e945f4863f150628fc066875308e6174460e40cd822a11245ed408d9826303408a87ef17d207b42188a8319ea2f6c2e78a8b12e22a046bc8a8914d628fc5468c1115be2af456884db03fa0cac221847f1796117444a88970e7a1cdc39d931f11a61a14347868d07a62c0c242875b1e9a11cc4f389eb0bea25d48ec8053012e03341de808d0c0a05d409644858546587c4a0839924e627b406684bb241d11765e584db0fde173c2148adf157a2b44aa7875308e636ec581931f11a61a14347868d054617d44a089450942025c4f4839903be1214721845d252a4c6437c894d05da10ba23fcc130fde1924224875308e617442f644498e724432221cc1117d2190c8418ca1160507f626d85cf181a07b408a8431151229ac5418d2d19ea28fc60987ef18222fa456f8abd168213b40fe8443164641ec72d838f0e760ffc90a8f8a83fb304c60687ef19ea2d0426d85cf147e304456f8abd08fe07ac0fe844889db0f2c34788da89431a344a2851d13d21be49e0447f9cbe1d6c46888d30e761a3c34683c91f15112651f8c13181a1fbc3a48adf180e585498787391231110e1208c130fde33d45a08bdb147e10a456f8abd118a301c4688fa3261e1a3437f851c886330445f4889f11424e7c745861d0c86420c5d28bb9160632845a094f7071e417c0748e93164613140238e7b23d6533207ac6492a4e439c2f98ab90092018c02d84c101e90d26a578358822b304c1778be9022a0d245dc8c13182210066198e8a86932f6c5fa81150802304c608834908621a8446893af0bd90d262008c13182230345f48adf15a20d245d2863f0b3a47fc542889f085e1d945448a8b008a4b4c5358a390ede2c8c0a393190e160bb40b792de86930d246a4443188022314b29881f0692293208acbf508022f6c08a8ba506921d94462842317b623142ab8c0708862fd4200907d0d0a04545d290e717962f6c2f6861d18262fa43468c11181a2b7c55e8f2d08622ffc44f873f15062a2467a8a57149e1f1c3e68d5d0ade3a62218cbf506921da446485ed0cc617d4608876f2d5e10c41208bdf2b45110e83e8bf508021a145ed85ed022a2e943318b0321ce2f2c1a485f51826304460688251a921da446288151ad6108c2ab96af08624f1c5418cf511921e14a3181d100c510c658185ed0c3a52941c891ed1e5910be44f8cb510d504565fa907d08021a145ed85ed0c3a17d46098be90d1a1a3c344891703da10a46088c0d15be) (q (ReplayFast.packedGroup 6 0x3045eb88cd2e5e2f3c2e786850fba27241958b7f123e59a4430907f03de4adc5e8824120922b840428a89192217c405489f70936187413c8b9484131d241ea40c1841203041eaccf527220c5645f947a84430a94a6e831484132f6c0608221118208240044221818223045fa804d147e2ffc0a18737044217b469588b0844303045fa8d2d19ea18043328b030cba2fa42e78dcb07aa0022060cd2d119a128423688c1001241e43918bcb0442050c32e866517d22c0c46280c107ab027cb148b5d19164f540ec83d1171d088623688c1094241e43918bcb00121ea46968cf50776233418d832b073a088432e866517d22c0c1ea8b5d27aa2e3c6c188c528c50f564609501001108860048bb920fa19ac1ea822089db5844506446d97b633d41dd846d09d914e667a846c89db2f543d084e791ee22b2250c8b119ea0eec3d087a90f1e00240d08485a89e11b67ca8d9688c30e8c1d48173210d11768be8b7e8857017409543d1a50a1ebc18686650cc24dfa18ac74d22b90c2624d865b0be50b36230909e84fb15342a588d884f333d482482791252118492d4279928a5bcc33d88d884a70c1448a81b5219a115c70d8ca4837f016402a86c0818f4e9c922904a80772304026812d1182031c5e58c0d002e2fd40268c11008a1a14547869d0d32304c5dc81bf0c7a18e45818ba5248e00ecb128eaa8077011c30e8201007609e400c93ce837f230400b8bf5009a174460840c79182303400b8bf5009a304434280c70d3a1a646098bb90c464c7a063c04d118204b2026c8c1018e005c02640ed837e33fa063c8c1018e2d7400480170d0a519c60980ed1772050c67088c92e322d045bb82530cd619b432c8ea722e1094e4608b4128ce304c46495f717722c0c051837705990826462830883fb139c5ae40ed9182031c34c8009136e2f2c5f48b5d118200246c18b8f28ce304c3d7938f0629031e4608009018e1ebca81814328da4e3ca4a8b030096027cb518b40818f005c460804d9416002200bc6851182031c00b88bb01da01340048f691fa21c7406e88c111922ddc0048c1322fa51745a082091a8a07f454c81d91afa4e3c50890bb2b1107f658180090656027c593404d918222ec60980c70d0a01344628253180d013607681fd04fa2a3c10188110eda11cc46086991772304445d8c13002e031c3428cd71796491c581863d11462a0c6628cf50bc65a7c026427d83fa22ec4608c1101da031c3428be9011a13b44608c131772426c5418cf51192082446a82051ac907f646080c71176304c608827d11422a0c67a80ed0d0a23541d681fd177223245f48c110c6a568c1a78097090907f646088bb182609f434280c718220f444508a8319ea23541d680ed28da23240fe95a287a322ec460808d17d2304460980c70d0a207478086a5153237dc5dc43538fba3a8213ec8c1182222ec60988c916ee09f45a083bb118222ec60980c7293109f646088bb16ee1a6c5478c111826031c34282072b762e3c0a3c3b51d3d03b646088bb1826031c34281a10f1e1e34608808d1142051c5418cf51192082200bc8c1002e068407690748343230402281a1001107f610383530ed9013634288c1168207f402642539822303468b8ec081db03b4460825301ba230446680c70d0a304404688a1151e2a0c1018cf51e0239ca129c8c1181a031c3428009182222845418cf51d824432076c8c1002e2ffc5ae80c70d0a2b44430827d182203b45a08ead151e51b45f48bb90c6a426c5418a891502331467a8935149e31247808d6f1ce61d9459181d908e6086c1298e0f0bba4e3444a889921421dd43bb812506c215d40bb842a81db230400b827d01da304213ec8c1001213b40a140ed81da0cac46081fd04fa2ee427695a884fb230419580ed03fa2fa42508b5c83fb031c34288c1151e1a6434d8915061620445dc888b11263efc2db8721174a18e44518a8319ea08241e89651001d03b6460832b119a005c0638685171e0f0c0768bb90286304422e8be90d3e23045ae85eb18ed03b64608b5d0d4a13b463b800903b21ad4608401791822d740638685002e2e3c0768c1104fa2fa40f6878d1176304c0fe8b4108ba0c641e18bb90d4a48fc63b445d9682304c9de8b8e84fb23045ae801701da30445c780c70d0a2a3c34e8699028e304c5dc8b410632444c581827d174a19a48a396b7179611cc66b427d8c723842076c8c100121ea407696f901b903b64608b8f00121ea43548c1301da2d041e18319018e1a145f4827d08da13b45dc9719198e353c336845d03b231d4436876908d61e0a276d46d0d4a5bda236c8c119fe002213ec8c101b903b646080090f521aa40a38cff01da247200bc8c1002e22ec0fe89ad001107f64608c11028e2fa40638685182602343c68ead28da2ee484d8a83198a33d47808e730eca5bf40ff84732b12375495284c90b7d051e063868511822a3c34e86990d3e081c6098bb91ce61f74462881d005230444688a991a36228c90494590c3a2f2c8a38ba4802f23045ae8b41063207f445d878d0976304400b86992df22ee40a38b22802f23040fe84bb18222d0445d878d002e2c0c063868508da09f45dc80a3090912ee6c18008890b2fa46098c1121362a0c6628cf51b22178a236c1fd0f1a51b43528c77040611b20fec8c1002e2c0c5ae8b410632) (ReplayFast.packedGroup 6 0x1674275847317b601342fa408b8966034c1bb8c491af24da47a084ab06264dcc771405d8c3a23343d48bb920fa01745ae831901162f2c0608b8f078637cc1b98a991a9e28440ec90bb1cc9030625d823e81172d7418c88cd20fa2ee43d48d7d1606028c1bb836280bb1ea4a8083ae804b193c8a3400187760c6c1958d2d0622000422480250686025c02e8e1921222c0c5dc865f2355020e3228cae80bb34b41dd831b062200042248343012e03046088b231cd62fd419580250592303404181d919ea2f6c02e827d01162364348854717720c248948ba50c3a197c7f588a481171fac14d8c0680bb0c4469680c1182200045918e6b17ea0b246068bdb02ea0eec04181d919ea017475b88d880bb020c0108d2d062203046088001164641bc8e48bdb0656009437a83bb063611241a181dd15a243ec04e81f9221900060958241010600848e489c919ea0eec18d939111aa0a942a7892d044225e44f1808b00ba00040e2969482570c441648c0d018230444e48d2d19ea0eec18d832b11aa1c1c0a283b917d20e941c896a107da343c581408b81062724ab881c500bb020c67a9391054a0eec46a854f239200844a489a3128a2624496897913920c6c0f78e2d2d1a022c095805d02e60a6214dc7ff1ce507e600f86910baa15bc4a241cd823204743348078813316bc7df88911f82386c93d40839a5a0c6c1dd8347003e0b248e489c919ea4e4446a854f029e02643a481cd010624b495b897913c61f142304083862203046088d2d06360eec67a88d513924e4487e808325621fb420f8f0506220cac1c78e150d6207e457d88c515e507e61f681f91a1e2e3a0fcc68917d1020e696831b07760d1c4e48cf527220a6c1d4808321fa05cc46a814f1e0a07e41c8903883f30c440608c10839b0264696831b07760d1c67a88d5029e4e4420f8f0505920c4406091c91392175404281cd0fda0a6c87e83a902e604ac4bb895f01520e448ab41cd810a17543a4814f0d0a153c3ee8097003e24b495b89610f8202a407e839106ee0e241c68bb516b22e2c58f830d0f4a17d42f88495093a126c02583e7060609cca2b820303f2245402d8bd70cee04dc0628094813334b418d83bb068e33d446a814f2722007c78280c128f602642ea8085039a02a41c89154839b33d41dd88d52722153c18891c912c224b48c88bf4813334b418d83bb068e33d446a814f2722153c00f8f05018247244f181cd072202645668bf123b2583a0e6c31b19ea4e44a3d87c11a5a0eec1a3831117ea33d41dd88d5029e4e442a7801f2392272418d9191231e24b44a4897912c2268c24181cd2d19107e1888c0d059310ac2e78cf507760c4446a93910a9e484c8e48d2d065611b420f8021059209041c780250772456a164c46d083e33d49c887ef077623549098f9513920b22236c39d0656233467a80c110c254645eb442b818210ac1888c1088570c442368bb8859310ac0a293f10592071491589a08857008467a93910fde0eec46a854f24263e548e489c9063624b44a4822112f2262c4d189e303de0b24045842a88db107c0108cf527221fbc1dd88d50a9e484c7ca91c9139234b418d8dc525ba25244ba899f13160b240e68343071e07bc000842b838a5a5a0e6ccf51b8a0eec46a939113920c6c2ea809d13c604ac0b981cc883f33d41dd831111aa4e442a792131f2a47244e48d2d06360cac7828347071e0e4400f814f0d6224b44a4894512f225844d184830baa02744f181cd07da2b44b128f4b249a2ffa0e6d5711ac210ac0e64299853255c2164c3bb06360e949f882c905310c4620f88c106220eec67a8f9517a90c4610488c1239234b467a83bb063621849c888d50fba153c188841f0f821fb4a3d846d094232b41a183b92de6014c52e84890a8a2b1c18d8ba90baa02742b7d14d13c515163f6854f0ffa17545d44489841233d49c887dd0622107c3e0947b08da1224250c8fd06560e3c358830d0f4a516c4458849001e104c937448999ea4e442e787ed077623542a786f5239234b418d8cad2d390ffeb3586dc862323040608bd714fa122467a83bb11aa4e442a7820911fa21848e489c91a5a0c6c1c58e1513c632b41a183b907fe4ad40e48945256e1f0482487450f8a51ec1d183a907da0fbc041892915962b04420878d062112264608b7f19ea0eec46a93910a9e082437a88c101824724696831b17ae0e2c70a8cad06860ee415285d521f512162d795e688db0304a2643d5881e3cac4788847229d09e63d291e28413082446080c1239234b467a83bb119a0c6c9c888d50fba153c342972f179e2f5c13c8aaf179a3e8c20f87e12de61fb45ea895f131225041ea8c8b0686076483f8bd12092025c5e685cf19220214239849b0be202a45ca861d01fa334c33b8a890bf227dc2e6800524b607ba1eac8c106560e3c1bc838b07221ac45a68b7f15e61e94186840f1bce3efcb7588491e2909e646688c119ea0eec46a972f0b9e03045eb8209179e4e442a787dd23920cac5578bcd1f4609e41c7837907160e443588b4d16fe2bcc20788ff20962f545dd87f70c52314c4a2889f127e27a454493d1008227dc5ca859d091109e667a88c10776082413c88ff090909e667a8bcd1f462abc1dd88d52722153c8e48d2d19160a944a08975128a257c4a4898b06360d0c04b81d9158e))) (q (q (ReplayFast.packedGroup 6 0x4a6c0c793d6814f195c0d48113020e146430a84c50ddd00ee05383dd002e195c003889d1b860d340898107029201b426291b3282640142be858b0a321d8401d4149814e370c08381a9002e22dc32b86ef0c29029e0038017116e0f7432b83e5117a0d3c1a680a7029201a49eb94b7031e113a0a4c6570dde5b2430980af095213240ff80b78b0a2282053c06d182e476a01dc78b0f6d005e00b88b707ca471c00b82a71182001c07e832b09b622740df8c152e5e228c05b88c31b52107c1f684110826003c5b382c92392159c430889d182a228c5458a39150235e462491dd09b60c84804835f042251c4a2a824f139e035410b894d1406029c02881490075029e8e482c9129a25740538422842f085c10f8b18883f23046d483ad11fe2a2c51c972f113a30542298451032606a4182800f108e23c4362917487ff02bc1a740b7913a305445188c117aa0ffc44e8c1511822f645dd88a3150633d466288c12e5e0cac2148ba911aa234455f80b687ff47245418cf5198a5cbc44e8c1523ba0c846d48bd911a213bc1df87f5083e2ea46d683fe883f47245558ba707ff014c4f5842a837f23041538007036a19a448083ff114206fc54183ad293633d42d88bfb0d0a23545ec41bf918226c46ed841f08a606fc16e86dd0e5d10c69998bc4854f198c26b401797b6005c9fb83d92375005e5ed8017238e0f94153442b998a17748f282cd0a9a121a153c0fd09b622ec8e48bcb17722fa455e889d182a10a4046907d1826228c66b886115062a045458cc519ea35e451c88d5257632c4b8682a70a9a314c80b8a050075108e6fd8ba8816f47243118dad0861005e5ed8669036a02dc45d87292a66471c1f284230856003c2d580170e5910ae0b388c911422a045418b771af231248e482c9064233d455e8c13177223145e590af181a4b546038623157e51d427788d111a64ecc3a381512db1005e00b8c12884719a40da80b71176471c03492f7036a19a421588c90e5254cc0038b2318262ee44628bcb215e005c5bb8623180e394c15585150a16108c5fa40b7ab3a471c1f291c90592227436886d5001e11543629533000e2c8c5dc88c52b9602dc5e58c0d25aa301c5418a891afe3b547d38ea1147e293c25480d502a2574cb608bff2bde2fd222ac669036a16dc12992bc886347cca3b412b8cd204aa215c5b10d361cb21f2c3e507062d741f2838323350ffe48081b507fe144a20fc459056a26c220ec1bf13610d1e0da872f068e4abc36b85b1001e526c57844078b6e55741299204825706d4003890d02561aba1f2c00708f10f7e0da93be87ab423c39943d18dae221a1ddcf2b001d0ee636d884487673cc41d7c84529710ea648080ed0d790dde31d80a319950d8e37292ce868f1b6cab24313997a1e9410283db18ed0c263248d8685f71eaca1842c9958e2304568429b8f2e240a14ccb490c462d2a149d65b172618e45d3428f8f62379a13ed5d10af6224211fc76908d631d2110c691202500b68e4801d005a253a0fec373121107e641391a483771aac8b441758f6216dc78c86dd002650441868847001e06b422a8e1b0e6105ce186941c824f06d433487ab2a22011c7d9958701ca049c02d815f02c25c9c00785ab200a394a0a2c5b5122a59ac20986dd001e1cc42b1932c82871e946a34139817a4e5410094b082570f7c95e40ed8e1e0f5436e81b52a9503ae332905f2262060c0dd40dd891a17b2060cffd113d023e3ff808f2245027e3ea8784811f20e446287db0aa614ec839408b91a6321471e83bf077a0d04b0f40738e6e553a01dd2350e0900965dc8009182204e431a86390c7a2fa45d287291605005e00b8bf50d0a23340048c11181a0234755931f0d3218745dc81390c4618e431e8bcb174a2c0c82e802516ba00ec218405d97d218d45dc404d820205ac082402980b650d468f40098052002402e828f009900a6026841d0052017499483ae80530024039879d009a022c0148c0d121e3c72045c905115900a66098bf50fde022c0258b03009a0024039886100521bac5ae96c30f3a341c5c794c706fa0844b8a955116ed022e004807312460132039c3af00bb2f6c026865d00ba2fd44628c8d0051017602680090e9223141d9404d847e00243438be9001201742e786651b962c0c0608b8f009a2d0411f9467013e07f4609404d81820024026801b01d901860008406809b01743328b03001201845a0804d013e08fa030d46717b603745ff8c1317b600243d7945d118a01743308ba517ea00242e78dcb17d203ac603405d97d200245dc805d0caa19b485a90af20fa03046a18b41075e006c48e8cfe80bb002423f8061171e017454c90b5182641f46f9405d974a0024149805d20ed01865a080610cb22f6c0a1801b09ba01ca030cb410012023c5ed404d97fe2c0c5ae861d17d22af456f85cf0c9619846118dcb174a022c51889d7135625a44f8804d02562e3c0cf8a291fa501362598b5d16060ddc5f4832b0012090455e8ad115be07640268b8f033e0f947118e1d21da0cfcb89843907ea0fdc0308c351352314c17d85972d4e0f8a026c4b316060ddc18c800907a200a402688b918260d0c1dd840682572d741d785cf0cc2372c5d285f917fe2c0c1bb8009063218745f48abd15be136c2598671011626ac4f883451b06013604b8be9181a) (ReplayFast.packedGroup 6 0x50fa33ec641144919ee0c793f48cef0314976467193fa150a332c66504fd19ae03185f08c6f02f46da4633a4da50cc8d685b88aab02f432685548c5f3e0cadd441b88364f32312c0bf22de016a302cd95108a31c400746038ac21d8cadd460180da53ac6b345ff854617ae0a884228bd351ec46845e7905e2c422f2d5a525d9175647f840f11e117463f687eb025505660ac89b0833b402c58f92e716b106660ce8199193e04aa2e6cbd11bfa2e522ddc34b04e5168e1a4812a8b3712046438753054a159a2cbc2ff02550e06259821b01a618bc1c08f41236e288c44b9202811747240454595a3924ada164c2c923924c320f3c2c92392079a040d1c90592020228ed1c90a390bf68e482c905f916368e482c92399098616491c904c1010e16491c900850ec616483b083cb472416481e48b170b248e48b568b0b472416492108b070b248e491ca8afb472434a4573a3925a3a1adc2c923920d6a2b7d1c91441159e8e4961e86cb0b248e483648aa70b248e496d88aa3472496e454585924724b60453ba3920b2457545158592390a289d1c91285142e1648f928a0b0b248e48c7c89f70b24a8a44eba3921a5a1e6d1c9079913768e4891889af47241648fee80eb0b2403a44bba3920b242d144aba3920b2471b44a5a3920b24aac44a185924762244d1c92235120e8e4944288ff472416489e488db0b248e4927288d747242cd4461a3921f1a22ac2c923921bea225c2c9217910ae16490668847472487d441f8592400220ec2c923923552203c2c912550f96164892487770b244944349859224821a3c2c9239230d218bc2c92392254217fd1c90592253216ec2c9239224ba127c2c92392251a10fd1c91259085e8e4894880a7472402941bfa39225120a4d1c918a504ae8e48940822304444684113a8f63a82086cc1f028d04263cb8582820f50d48df40a78f62145a022cb7316ca35fc5b14025804a132400b88c10db24fb437388b710a657bca249437014e22fc02240a7804a4fb426488530f160b5420886e70db2005c6558649287a17c42f99299092e23945624045913a56c40534025804a22fca1b80251dd6132400b80450f223e6ca2e88530f221e249529413144e1da424c8fd52c9a22dc76c40a79fea22945418cf52e5e57acaba4045804a230461e8017113a3bacad888b72e5e57ac6f58bd8804b30f400b889d0992009430d943d1b865314046403b8f3e3e82012c0170992186c3ec8025099205fc3cb8eeb0f1200ec4ab8229262a526ca04825f2e4100ee26487970f123bac9b692a4804b227461e812c802f005c01281b50cae00ec36780450c2500ee0128017007606d432b8407257900ee00b80250076526c05380cd92022f6a053c12b036a195c6508007083a0d1a01dc025002e06d42d88c9317b5009600b8ca107ca00ec01280a7075a5cbc74f8bd8816f06a40738120814f0d340538059002e195c00380b7041612641ff84c108e2154428c81bf069d02de0ec8017194200ec012972f07ca001c44e81ff03a60744083810d021212a405b93ed0cfe22fc066410997b64fb4208867f0211043632b84c90c2e4d8c3c580e711d61bba084c89d0cae1edc450810d19c62a0c544844f007a28fc67a893505d23e7c12d8b1d1642344c58b410783fe005c650803b004a5cbc32b83e5000e2274083861323e2132426288bf001e3cac0664107802e195c1f280070c2612a426480b6819b56acaf58ea0814f041c00b86570c2e044c00b8025014e042432b80e70dde03348024113820e044c00b4107802e009405381090076195c1f28007113a12a426484c1098a052410b81af00b61854083835903f60d520a4c6ef0c2206a40c7811d08a6113c05c8f59122d042608493ed082205240d7805b05fe087a086c6570c2e04346714149a7da104437286571942001c229844f11fe0bfc18b805b017204741aa86110a2e0524a0d848f049d05269b5820a8213195c650861323e25b2430a84c506b2003ca0d8f2b094a0c5c29080cd82120d3a053c0170cae001c44e80a7035e06a402d80cd05ba184c0a484c507750b760d7805b27da0bfc208821f91ca11420a4c149099213eca5387b6819b00945ed40a78076005c32b889d014e13042628505049e048409180e70172003c02d82ff03f6113c22c82dd082221ec48b40a7804a005c32b861317b64fb420888e508a5009644e80252d7a029a012c0252936005c01d88c119420f94053821f118a3ab4066421fa93a016a066c8a1150633d47ef80cc808b230400b865707ca001c44e8044842f085c1274025804a087c05340458952132426080b7049e0114a0d424f815e0d6408e421f802e36dc2d9889d2d7a230400b865707ca001c10f811d049e145c25484c1069202da127c8c107ca11cc24c88c51cf222841a88a8303b228fcaeb421f8b662274b5e88c10cae320405b84a90a3e06fe0848616804b00ec44e88c1002e0f9400380a72d7a06fc25484c9098200940578217a83602da012d3590352005c262800f060a2274b5e8ca107ca16cc1a788c1075a112c44987dd004a3e9c60941bfad7a195c0df85b30a3e043430b41bfa9360d3c32b81070c2d052632b8619020e0d3a089c6570c25029e01d889d1182023201dc8bb07ba005c32b8ca1116e00ec48586bb069e550c40985b311c2157c05393e1194a)) (q (ReplayFast.packedGroup 6 0x45c5e892ff03b9045e0388af30f3a045c6be8bba822f01c4579811703bb26045ca4117810a2f3430f94670b9e000ca2540eb8a022eea038c0fb00e22cc407585cf00062f3c08b8b950f6634543338655179a2eec8ee800924aa3e045bf8bd503ba2f4439b823d1d7a39bc3a88b4d146a563420c8a1d1d660daa11ec7ef033e2abc364823d146a29a454c870b0bce487c8e083c7083d08f63f78ef5142232147178e6083bb045c5ca8d150cce2f343d9800924aa2dfc0cf8f8117aa173c32a91dd177603ac0018bcf155e22fc11e8bd30bd22d3439c8a99153e0df449d850b12721b243638437062d045e08b8bd51f02002208bc003179e03ac08b88cd0b9e37bc0018bcf0ca250145dd411780062f3c343922717aa3c5c5e840eb8c3a18ec68a8b9481532f34042c02f001101c60518003179e02145ca8edf00e203ea042c0fb00e2382c7b08bba80e3284454c804f1b0637cc5bf404f80062f3c9b78bd480071174001803d96fe23ec004400388ba2274004802f11ee00f45ca87a70596000c024804f1e12126c877404f809e22fc004404f807a2e543d38e8d177600240178bcd175211744798003162623dc5ea8bd917a6009c43e87e12cdd000e0018b31007a2e543d3800908ba23dc2148d15040a143c35d403d80062cc44d6845d001223dc5ea804f17a200bc5e68003166200f43328af30c82067c4798bd9162600fc1c985230d0a01c44549019010a2d340548bbb06ea365a054c66509b219da042c393007e0bdc10d84f904b101c60018b31007a19945798b1308ba002447b8bd5005e2f3497181d90a11013e004802f179a000c598803d0cca2bcc32084db0096117447b8bd50b3a10a43c791d7162600fc1c988e3050500f622e800911ee2f5421488f300062cc426d803d16260bdc5ec802f2e5e2f3437b8d96807b08147e886bb0096045c1a8400388ba00244798bd911ee2f540178003177600f4179824315362e5453580a8807b117400488f717aa00f45798003177619647e88b1305ee01c45a6837311e62f641e1802f2e5e37cc5098a9f012e24e421c81932aa9000e0388b4d08ba00244798bd9078600bc5e68085153226bc74b81d9009e5cbc00184672275013e22e800911e62f641e18071169a021454c89af1d2e076450888f717aa00bc5e6842901d62ea479a84730ed21ea43c795c5009d03ae22e800911e62f641e18071169a021454c89af1d2e076454d8a6b11ee00bc2338b95015322fc35e4003810a2a644d7803d15e601c45a6831908ba00244798bd9005e2f34557868d2e5e1a24347939716260f040014085807a2bcc0388b4d08ba00244798bd9078623dc5ea802f179a2abc46a8129242630fc7d1868d2e5e1a243ee9397226a2c4c5ca86270006276c9cc83e08007087c4b0831906e60f0c4d789bb143a4cf474b8e170152077400180850aa500f60388b4d0632117400488f317b20f0c47b8bd5005e2f3455780fd033e48845d480eb1776069c31581fd07ea0fdc01e88d5242630fc7d1868d083e1f740a49135083a0d1c5ca8709095e28d450e91a8807b00240178bcd033e0c641b9845d11e62f641e188f717aa2a6454f896d135e26ec49c81031d2e0d846d58439007a07641088b1305d21ea413640eb801200bc5e6845d11e62f640388b4d063248845d48373078623dc5ea864b01d628e41798a99135e4cf474b809703b217c4233868507c62e52179c8bf025103ae1b983c3153a26cc46a8cdf267901c6004802f179a11744798bd9085201c45dd80eb15e60bcc5d4972f1b390bce2148009005e03ac579845d11ee2f545e688f317b2192c7e88b13009236ac22f89df05e62e52075c2cb0cb23f4403c80eb066901c617e8ba900e21e3c26a938f15e501c617e8ba900e2126c5ca847308ba002447b8bd5005e2f344798bd917a23b444f98cf504120f8409444d588ba002447b8bd5005e1e3ca8086b7162501c617e8ba908ba002447b8bd5005e2f344798bd900e21e3c4c1938f0fba2bcc61f8389033e2a7c49c8dab29ce4e6c589407185fa2ea422e800911ee227426a8af30d8219f45ca8f0900e11b0645f80268cfb117400488f717aa00bc5e6859d11e62f641e18f510fba1d9433e87a9162513565e8845d001223dc5ea88f317b24e5c58992411b2d0bf62fc845d001223cc5ec832b11ee2f540178bcd155e1a246f2861f1be62a6454d8a9d142229ac51c92591e6a2944ab194a115e611cc04b82cb172a16749988e830e161b1c0c985052aaa22a426a8bd1225e39343fb82fc89ab0b2c63984d48d7708143d4826f04e60b54953834c88bb0024879845d26521aea22ecaf3005e2f3422e8b7f033e3f4c45b8bd9076a2f5445f8bd30fc2009c7b48b1305ee0e4c5b646bb917e2f4c5e8802717aa00bc5e6845d16fe3da48588b13172a411c5348e7f1d223c8c5dd46b7979a22dc7e98bd9041227646d5445da6522f4435d8b950d6e00bc5e68429117e2f4c22e88b7115e2f545ec93070fc22ea4532864b17751af65e98bcd17aa009c3f08e4e8d771adc3d392548d6f22740048bd682fb01b4034810e828305f40a0411b8356500c08d46b58f1a023a357c7250e4e376a356d193093a019a354d3a50be91a9e0a794c28d47430c7758cab0f2e210c9ab469d833e0e4c1d394d102091a5e0bf844e8d2b313c80f46818b0e) (ReplayFast.packedGroup 6 0x416a133c05b293605841a7425980d2504c92940a5813a02942d14117807e095408b869c84af00244608002849b0c343cc827d0f05090e20996ea847b50844318e0483fb30445d28bff16062c8c5ae821b2975079e05d8f6a83bb2fd460392b3181906de45b81971c7e2e943168bca81530e3c0544197a8de18a486a889d210504a602384650e85045e4b2831681d7131c2d6851e815307a46684085808e013c007822b00e2016c24b85210ab617b2040c0e51f91013e023804f00b64f142468071044e5694a69407184de0ac4138404f892e1694290403d86ba23e2017c3c526a63e9a013c7b11f79006e3cb88410536538200ac00317ae2f645d48bcd2e5e17ba001c0092022002445f801b17aa000c5e787ef002a2c4c5e98027007a2cc40178b7f1cce1ef4533402f8036009c5e98bd500062f3c3f78009005e23345e6801516263bcc30e804f17525cbc7eb930508fe2a6454d8a9d172a3bd44b68a6b147219b4987959115e6092c1268196809f0024461958d1de623ec0018bcf17a61ce400d802717aa1fbc0178bcd002a2c4c44e8aaf20463c246768af30b3a1af401f8bbb1ea243645348a67077e0ef43468ef513ea295c0958fcd220a19c43e6403d80362f4c5ea8003179e1fbc00a8b131d92317454d8ed280370054589801b166200f45bf838700362cc4a338bd9001200540278b12807b006c5988015162600f4579838d28ce2f64004804f80062f3c45f8fd317a629fc6618246807b00248c48003179e573c5ca800927122ea4240802f28ce5cbc00a8b1300362cc40f48bcd17761dec39b8bd10f2a495200dd46717b2002447b802f00062f3c00d8bd1007a49543d68b95009e2bcc9c48e9117525cbc5dd83151bd1013e004803d24aa1eb45ca801b17a200bc00a8b1301fa013c5dd88752d160e045a6404f801200f492a87ad172a000c5e7946717b200bca7488bf17525cbc5e98dd709023f345228c5d199e2a6c76f88d9012e1c4201ec01b17a2000c5e7946717b2002447b802f179a00545898aaf16fe013c3d68b9500e2563401e8b4d115e18740428af301522eec3258ba92e5e12044cc8cf5010102a60cf8393076a02a4346868f01d6276c51a84350872095487683f305e2165a075c4b3007e067c1c9873712da27d473f8257074e441472282cf03be079a054c3b513323a749858a990d8a0fb473f85a111e102165bf80712b1a005402787ad00f22e54004802f179a519c5ec8003179e23dc42e8e9117525cbc5dd84811e1a266201ec0712b1a013c3d68b9500062f3c00d8bd10e6e519c5ec800911ee00bc5e68015162600f46328af309663a445dd407191860022027c4e7001100f673e93e2805b0e341bb4015a8ce00b400a80852e5d00b60548009005a2bcc9c787af17aa000c5e7871317a21cdc08b9023002a1a144798bd90fde00f46218e4f177629a452092d6807b00b4579938f0f5e1b02016c003179e00f45e88737005a59745ca80a91e3a33b45ea8bbb00121b046218003179e1fbc808403d99fe00b607e802d16625254025803d009e006c3ce8f4b080a378c16b9676809f090c5e880a9005a2cc407e94950096045c320803d01d6000c5e7811717a2525400a868509be26dc96b8f11203e2f645ea8473017e16743f793df036e002452293ed13f2237a01ed49501fa0054342803d009e2eec96b86951e21013e0018bcf022e00f45e88b4d0152190400a8aaf28ce2f64346868f001223ec7c08b7f17aa067c2b7859d0fde28d453490ed1c9a3434282403d805a2cc408b80a90f3a33bc5dd92c700062f3c00d8bd5155e1fbc00488fb117e2dfc5e9819f0f7a14ea016c1dd005a2f44375804f177602a45ea803d169a0c640018bcf01fa0054557800911e622fc5ec8bd328f604a4346868f159e1ce454c81eb03c6256c018c515025500b6054804f17760cac37a801500062f3c1218bd5001223cc47d8bd916fe1a34347802d06ae52540188fd2805b0f0c1c4819f177603f45578b4d034e07f41fa83f7005a276c534843905ea141420f882d22b100b63158ef512da2874a7c810326e600b2027c0150d0a137c32592d717b211cc9138bd1047a000c5e787ef27be002462e88fb153631045bf4015815201c45d480152cba2e5412c879d17a2013c67680eb9776002437a80eb2021096600a88ac809f3c7400ac243258e02a401e8071175200545e8804f153a28e43898af317aa0f8c08b401597aa000c5e787ef002a2cc40388ba9001223ec5bf8527153629ac08b8bd5001200bc5e68f371b2d045e44e8b951e12345200ac0711752000c5e79495172a045c12c84df136e00546778bd917aa2f3400488fb16fe09b41f18af310ba549c05e8c1904ce157cae186be84db1fbc2314259822e090c0428bbb022e4b1c08b803d17aa000c5e787ef119a01c45d4825917a21c4c5798bcd292a2e5408b8aaf0852067c48e853b117e33d4853425980e22ea4a4a8b95022e12cc00488f317b2169c6cb411780e22ea4a4a8b9500062f3c6768cff115e3c745dd8bd10cba2f5439b8bcd01d62f6445c8bd3004e1f7c62140eb80062f3c5e68bd500121cdc3f786c1188501c60018bcf00e22bcc0428bcd022e22cc5ca8cff1e3a3a445e880eb17a9090e47b8008822f045c11ecbd503bb23dc5ed4117a8ce2f640428bcd00e22bcc0018bcf0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x761da800317ae2abc17b83951d3e228400e8a8315122a342e78cf514d624e4277825b00be108a05ac0d706be05ec76a409f87fa093c4e840938f22352424d87dd185250c430e86610cc6027c6648e750126201440482d1026a02d49dc80c307da22fc0ac40c3826a0b443c88d49013e024c40480c30ffe201424d8cc92862198c330861d2a6e30a43ee8115122e04c209ac7911a92024c3ff849b2d5e1f5c0c041319cea02d49dc815d02b2114c47a4115917e024e04f8e7509361e44a1886612a6e5adc6a48749026a517c9dc813102b602d446180930229056e3c8849b013e04d43b484c30602097c76b4131813e1e446a4849b2d6e04d4a2f93b91cea04c40b1879109da0fb4a1886630936027c6648d492d6e04d4a2f93b92216025c330861d2a6e30a43ee934f01261a0c46588ed249e5a14a3f841302b6445a0c0c09f0f22126c3b484c30602097c3c34163813e1e446a4849b2d6e04d4a2f93b91cea058c098c0571db202d445d81312d5d058e3c894310cc6126c04f8cc91a925adc09a945f2772025c330861d2a6e1f743a4809322ca3dc408a88c117b2056e0ad8a991551056e68d815b1aea2f5a0adc8a32e21056634286a52b0a07947dc88d0826b1e446a4809f103a030ca188661093633244068adb1cea198c30e8c292d6e1f740ac92cb02b604d40b184c3016a04bc5c293b9012a2d0c34286a501923f840c588cb1082508c8cd94d90422306c1b089b9138233d454688d703c9058e04f879109361da46a496e31dae21bc7da4135919204c4b5780b5026a02540c583aa82b72114a3f4131aada14fa061c15f1c364ee204fc7912862198ca9b8c2909361da46a4809f103a0b440c081ff03a607440618db928e2568c46481631bbe1ba409883ab02b606420c0c09f0f22126c8298d49215a20720acc2df0519027e04f88b705a21e4461494310cc2352404f8d0109365adc35985f5017e067440b876903b20564b2488bd168606020acc1d711ba056204fc7910936352404f81b7215a3252180d53709361e446a480df2d5e15e4ac941b78f22126c3b481ff2d6e3524a2f8ed90bea4d3cb578062813f1e44a18866309365adc3b48d492082414c04f945f1db21aa204fc791013e35220c0c09718220d140db8c672b2d058e6ec87912bce0604a0f82e50f12130c536849b0ed207646a487dd2a6e50c43ea88ed0c3a198c42d880d15b6207443688710666058c2fa81d70602116467a8e33182630fcb24416382c659ec7198c132c92471c18c8ace8667506c0318f7c85a31e445a7849b2d6e1e443b48d49045e08d482094310cc601247be80bf00c65c8402d427990722232111c30d08a233746f38181108907be865882b068d07966078b5b2e122c020e2caaf17521a440a44053951a24e45408c4907ee5c2c21a404d9752028c0018bd7072234b431c8cc5009a177c2f084750d2638249988aaf0446014c44b81c922260d0c1e48149037e38044be8989151607bc4b88dcf2156348a029cba90d2633147048d2d19ea000c5eb8391155e278c0e38333063e0d242be88d2809b295c6968aaf1752000c5eb80a304462f3c1c88895113217142e392651f3a0d141e4804d17aa071423e805303ca1e9458941c5998a000c5eb8391175218e413c88a280a70764557847308fa1db40df80530fba1ffc1dd8a0117a607143e787d30ae2150a026cd2d1752028c0018bd7072222641a281d924ca0f247ce85c70b8a225467a8cc5155e088c5e7863928b22afc5448a8b04f207940a481bf149e25c423985d316260eec46881c30fba1db43c98bd10eee1dd4270804d04c109e6696800317ae0e445d480a30c722abc2f085e3112a22642e285c724ca1a443499113068a233c1e48b7f03ca06fc58983bb038a09e45ea8ba90d221a4c557805314022a245358a570a3a164c29287d306f909e669680a300062f5c1c8834503b22abc1118bcf09b603f4025827884470e4431c8481114a2a0c66282230bc10b162d785b5122a56cca4d8cdd030206cc69b84fe84473b7c3498639072222945418a89147e27dc164417782ee0bfc15f8a8d127217e42a787ed155e1a4c10f897f04ae2f5c51587e117aa233c81988cd2e5e1a145ed86cb11fa1b7476a81a3086a0b1421c41a38326068c07e94f282ef2ea43498aaf0ba105b63278374811f023c41c82d881570e64450401d872a228417b8a8d127200742198077876a3ca200ec39505ee22845468939151229ac02f801d2b220df202fc3c72add007616883ed072a22845448a6b04b60bdc49a801d151a24e45408d79150633d481980ab00be05dc0b6817b07ee10e45ed8b4d119e0f1477f80770256263c111803f09ca13a4579860920962eea111c39511422a2449a82f70446209c6cb425b8fea52fa00ec01d0042096a055c2d1072a22845418cf507020bfc055812a870320a41becd9717b50dde1cc908881c306d41e7840308a62454070437589921e5c72b8cc1018a185a1b9c15109d503b643c80ec866b196c18bd43521c1013e02796bb001d0c5605c8c7685fb16d42d794eb22590bd60f48e5c85e70c34a42420384064392178d19102550b5e59c80a315f505860b08734859706ac0728120853740a49f64283aa3a186a13eccbd19921264a4d42718b3e014c504426f8b0e0db40c78d368477074411d426d901e) (q (ReplayFast.packedGroup 6 0xf3c9478b952bfe2f44240948b17a900560018bd716260e641ca838315e62dfc0708b4c8023371c0668bcf009e00440018bd716260e641ca8383169a070c5d488cd2e5e2f3431a889f150628fc662812900e612045ca84010e9611ec67a87f928f61fec540801517aa2bcc5578b670e0e04ac27d81c1068247748f380c682530eb409441c396fe2bcc05e939514f606de0e8811fa76a2f6a066c00317ae0044589839516fe0e645798bcd009e047c1d6949b02522ea415680bd093a2a0c67a80cc825318d4344935e823f013c0018bd700222c4c1c18b4d072a2dfc1cc8af3179a23340e1834f069a52748dd809703fe18bc5d483ff0926047c5dd8a511b160b4208fc0c701d24e8c8258ad31fca186a042c205023d00460278085179e08140018bd7179a00445d48635119a5cbc08fd361069902ce0018bd706fe0e145bf800715e502160018bd7179a00445d48635119a5cbc44f8a8319ea511c5e98085133245fa042cbcd000600445d48bd70c6a227c5418cf5119a5cbc5bf88d10fde2f545e6800300222ea45eb8635113e2a0c67a8cc5147e2334b97804f11aa0eb40398481172a001c579838501662d32039c5dd0bc6025c71085d68023000c5e6804f17ae00445ca8073169a0e145798637273e2a0c67a8085230251ea042c0bd0e22234a039c011172a013c1208003179a2f5c557808517aa4e7c5418a8919ea29ac08f8af3072e01cc5bf8b6700ce1c1c2778541042e26a40948bcf28ba1e4c3568bd11e6e2f4a094c59d0fde456472682c705f1047e027863723763d945e74085809e2f340018bd700222e5431f9539179e4e7c5418cf50f7a2f4ca7f8bd10e6e02145bf839715e602f48dd9395075a07649888473019b485c2fa4085810a10a40279539179e00445ca800317ae2f349cf8a83147e1ef45e994ff17a21cdc7238cf506ae09041958aaf01fa49c48dd839b16ce0eb44e2870711a61fec10f40858166013a008c04f00062f5c0428af3072e0e145bf8b4d00222f54059ce0d17b500460018bd7009e0214579839716fe019c2a08621179e2f3432184db0b9e2abc0088b67113e1fbc98f8a830d1e28fc67a84ef11a606fc1d689e9069a07647a64085800e198c09483d28023013c0398af30cc60042039c04f00062f5c3218397070a2dfc5a68cbf1ac6100c7a58bcf03b201cc5e8404f80062f5c598838b071e0de41c88b1315e603340598003179a2d345bf8b3117ae0b7c26d866303ce02040278bd5010a1e7c3d58bd1179e06dc5ed8333032e03a48f5811e86671fbc44f935d2a9e2a0c0f584dc810b198c0f380810109013e33187b1009d02060d4808085bf2f340018bd7172a18fc44f8a8300023ca2059c0cd00062f5c1c88af306f22d341c78b1307162dfc16f8bbb016600045b384031e96343c5e88bd506662e54954837c8667000c5eb838b16fe0de45a6838f16260e4457980cd016600045b384031e962f446878bd519ea28fc32f8127036e2f3c3f7875501c70ce446940b385be06d454180e3066602cc480954c81c70b7c5dd865f036a000c5eb8eaf172a079c071805b060e37d45ed43338dba2f6a16fc65f0e0103360018bd707222bcc1bc8b4d071e2c4c1c58b7f1752033492480e916ce47ac0008a8305be0c5e9028f8485bf000c5eb8e8b179903365d480cd05bd0c560008d9e819b000c5eb8bbb0c46367c0018bd707162dfc1c78b1306f22d341c88af317760c545ea8cf500022d9c20180cd1f2a0df2066c1b5075a0334229431580062f5c687840316ce0004b7a43019d8223545ea83ad05ef0c3486642df97522334b97800317ae2eec3118d9b00062f5c3118a9911aa0cec50791f885a3000c5eb8b13278e2bcc152838f16620ab473b8ba8855b000c5eb8e0704fd0a960019152851b000c5eb828d268e2c4a146c00317ae2eec14682d111464824156862d1752204415242d180062f5c1c5839716622bcc10283151b690ab60018bd71776228c904861d032e18b45d4831717290a961db8b94851b000c5eb87a31d5e2e5212dc0cf05fd093e7168d9683cb2abc0018bd709123f4a0ebccf5147e1fbc5578ec10e7240544f18e3d0bd5074e3d582ac838f366400b40ab80062f5c31886450c7a02ac5dd8b9517522c4c3d58c28815718740018bd70c62191431e80ab17762e545d48a83093644f467a960527861a14b568ec117a5070e0018bd70c6a190c5d491bb15e506de39b82fb179d01365ed800317ae0e2c4508a8300024042002c00317ae2dfc57989e1150633d466285cf03b2001402683c3187e2e548b087dd0f464eea002cb7f007a17e40018bd715e627845418cf5266a2a2452789f7072e01dc3a48cf50dea21840ec800317ae2abc46a8fa70fba0a9483f812b0292085c2ca8bd113da28144c5873f03e607c400281c7038605a43bb89e31062174c93f84b8833b23f45ed418180062f5c450816380062f5c1ca837f1626226c5a6403d80062f5c4988691133200f45b3415b80062f5c31c863d02b32e5400b8af2826b026c2f041318fde000c5eb8a3f19ea33140ec88d324660eb404b833f06aa2cc208ac00317ae1fbc5dd8e77150633d498e8f2881872a046bc8a8914d6432c98c8f3d2349017e460800317ae2abc2448b4d00be2a0c44f88a107160e5c5988af30272226c5d486231775017e1da88c10a71) (ReplayFast.packedGroup 6 0x30b2045cc61009e2334060972e810b000c5eb863501162f32027c429002a000c5eb8ffb009e021457981c3237609fc2aa862f075a198c24e96ab1d3d02160018bd7002a013c5e68b13010a2e5401f864301a207646518211023d03460018bd706a2025c69180c9016502160018bd7002a013c5e6864311462a0c67a8085069a0d44add83ad092e234c46a87dd0d0a439c06880630ed61f745e7947b0fde14c498d8bd481a32eec0018bd7179a005432188a3150633d46b18b670e0e56ec2a08a8101fa467c0e087dd002a000c5eb8aaf042208d45e8876b179e1fec65c8737025606fc25a85152a6a0eea042c00317ae00540278bcd0c86228c5418cf5010a0d3c1d6949b11aa125c7244085836e0d2c07e804f1ff6018c24680850c5e081c64080f501a253ac03994b7293e01a4a13836e81a312fc6884085891a07640278bcd00062f5c32180fd002a2f3c105920d05622f4c03984bf1eb501cea75844f0a6e05fcaf4404f9ff62c4c00a800317ae013c8dd834f069a2bcc024809703b201ccae4862f00b6018caef8bcf056202140688b95091a17b43428eab17aa0bf4af193cb074244b2068c003041a2f5a042c00317ae005430e865b114e2e54545803f297625c410895f480e7076457986f5085200540018bd7155e1504039861d0cb602145ca803f1cda2a24545893512e23fc4080814d020a0a7c0b581a5043e25fa039c6ab03b22bcc0018bd7041a347c5ca404f9626000c5eb83ad07b2526c1e794350a822d9c0278af300e6025c04285ed092e2e543228541010a1bd42e7801500062f5c5578e6d007e2a0c5458cf512e204140c981bb17aa13bc74f814b0845021637a85cf085200540018bd70c3a191c32d8bbb172a39b401f8a8b12e2041408080d113fe3a7a039caf30a8250d437a85cf002a000c5eb8aaf06a2041c0ec8bbb0c6217c432d8b951cda00fc5418a89151633d449a89711fe2234c74f82a10d4e108a027c3d9286a526c0da80bd0cbe3a8c2fb849700f100560018bd7009e004400a8ba900762dfc0398b1307320e0c5798b4d036a02f432f827f272a3a8c1a782b7269201e4a4d94351e7616c49574073809e004400a8ba900062f5c0398b4d070a0212039c04f002200545d4803b16fe019c03986ab024e089c08f4073809e004400a8ba900762dfc37a800317ae2abc30e86470cbe196c5dd8af3172a3abc1c28a83169a33d4033854100e6234446983ad0bd60a8c1a683bd040a2d9c5e78cf3251e2f42039c07317aa013c0088015175200ec5bf87ef0fc22f3c3568bd280e7013c0088015175200ec5bf807317b5045603386ab05fa24548b4872b022a10f49be81279a0619aa08ac067061a1144a759109295103860da865f0376526c8dd403b80062f5c1ca83970075021609c8af280e723f40018bd701da2d341c2838300772bcc09c8b12802b0044027800317ae00ec5a6837f070a0e0c5bf8af3162606d400a8bd51a1e0c34aff949b028a2f6a00ac00317ae00ec5a6838515e6013c1bf8b7f002e2e54a2c8a83147e00545e784810fde04c43ad401590c2000c5eb803b169a0dfc5bf8011070a2bcc0da804f002e0e0c58980150b9e2334102807317a233243c996fd047e502c40485610f06526c02d80d9060e4b64480948480e700540018bd700762d341c28af3009e0dfc5bf8017172a51645418cf5157e2d9c2778a89149e29ac1c18b1300222abc5ed88bf17a60c04a3287e1104e1a4c28988668077173c008804f00062f5c039808b00762f3c04280fd07322c4c1029315016733ac5ed408580e6004457980b3010a033644d807920d1021657980b3172a013c0088073011600ec5e7842906ae00545b3832b00062f5c5578bbb019a0904042839b06261a4434989c31d5e2f540a48a8319ea13ba066c0730022030402740b3809e0044039808b00762f3c09380c08117000c5eb86230c7218f45dd8b95038e2bca01dc073002a2d9c008804f00062f5c059839900762f5448a80ed17b500ee58987490656000c5eb8aaf10c21fbc98f889f0d221a4c5418a81147e33d4277808b1c7a2f441a08f4b0ace1034132909900762e52059c0730022013c57980b301830ea45ed40b395e601cc2148357002a2d9c2e78011009e0cac0018bd70482226c003839b177647745ca89c309023a04af9889f038a2a0c3fd83bd152901ce466801516ce173c008804f0656000c5eb8aaf16fe0e541cb83b516262bcc0b18bbb23ba188c0398bcf022a2f540138b9509023a04af98e7701821a445418a8117a628fc1a094ff201e166a039c2051b6a40f404b876b08e6368200ac5cf0022013c0018bd7002a01cc5e78205197e0d445bf809706fe0e5c5a68af3113618845dd91dd05262e54a2e87a50f2636845ea8bd108e64aa48c98bd280e7013c0088015073a0cac0018bd7155e01cc5798397070a18f45bf8b4d079e100c9478bd101662f5448a8db281671cdc44f8a83147e2a8467a87ef263e344c469869305460f32039c04f002200540018bd700e62d341bf80b316fe2e540da83cf02b657fc44f8bd515061fbc0988a3f213101ce07e804f0022005412085cf0dea000c5eb8aaf11362eec8ee862300e62dfc08a8bd5004e2e542408eaf1d0257cc5418a890d2233d44fb927d02925872039c00317ae013c008801511362eec3118007036a))) (q (q (ReplayFast.packedGroup 6 0x6c5eb8b7f17b623f4a9d8af313c22a0c67a8129172a00544618b67076a18f47d387dd00a62f3c002804d166250ac1b18d6f10922c4c99194bb042253c2029cbdb00062f5c00580fb002a014c4518a8319ea1d245bf88c3117e2d9ca3d931c80a703ec00a800317aa00f45a6801b00be2f5c30e86230c7a18e45dd8af3172a4e9c074816d042218649318bd0807b2f540018bd700162dfc1bf801b0262228c5408c491506272467a8aaf17b622dc5ec933524ce00f45b383b507de0c849bd90fd074a014c0958087193d04a62db8bdb11fa002c5bf864f24ce04a2098c00317ae006c0058b7f0c3a188c31e863917762bcc5ca85b703022a0c67a938717b22f6c93388fd0253435c77e8b66807700ec5bf401b80162dfc00d8b31007701347e9401b82862ea401d800317ae22845ed8f27151625c45418cf5175200ec5ed88b702962f3c0018bd717b223f400d8b9500be002c5bf86f5155e0ed44cc931d02521f742a783ed11e220ec6b7813f17a62c4c57987ed0262108a0a5c00317ae2f645d4803b17b623f402f800b16fe1bd4557874911422a0c67a8dc716ce0ed44cc931d0252375c1f696888077002c5bf800317ae0e2c01d414585fe497425d41318336053c098413f8cbe09fa098c6451b9904a65418a8d025233d449c931311a504a6541803319ea5774211401b80362f4437a8131027e2f3c39b8145270e04a45ec414597aa22e40a5413f82622f545d4813f028a20640a5cbd9003a2f6a0a2c335175104fe19a849b00162dfc0018bd7027e2c4c1ca876b0cb6002c5bf800317ae07641038b311c7e361c7588bd9012e2a0c1e19354827f1eac101413180362f445d48145179e1e8c24d912317a61cfc2db865b0a2e12a402f813f17b200540018bd711422a245278773104a2f6c47e813101da0ad4a64414580be2ea409f8bd9002a000c5eb81451d3e1a140ce92cc828b1bd4005805f175204fc5ec801b17a21cdc0948b7f076a45fa094c00317ae00544508a8319ea28fc3a48aaf17a617a49878e2d202a17fa00dc12902861e5ca80801b02872f545ed946717b2007600e8f268253002c5bf8b4d02521e5c0ad8bd4825305345d4805f0b6e2f6c47e88411112532415a88908037002c5ed85b711fa006a02fc05f17b5037606e866a80bf000c5eb800b16fe017c5a6837f0dba050c09488b717b23f4c4508a8d12722a046248a8313920fbc0a5405f80be23f436e81451776050c09486c500162dfc0018bd7116e230c45f8bd916ce00541da93d31626058c5d491dd0c4648246bf8fa7150212a43ee947b1af25b8c07685cc82c7002c5bf804d16620ed400a800317ae2f4c02f8145177604a437a8aaf0b9e228474f8a8315161a1467a89712c364c7457987dd0a9e1fb4a3d863101da108ca7a8b9480bf05145dd814300062f5c5ed86dd029a017c30e86230c622ea4579816b02c62cc20b5d18117a6002c5bf8bd5009a2d9c45e8bd9260233dc03d4163a7a602f41a891bb056e0da413f934880bf058c5ea401d80162dfc37a805f003a2c4a0b1cbdb00062f5c0058b7f116e22fc7e98bd917a60ed400a8fb682b7079407d414d80062f5c0058b7f169a0dfc5ea8aaf28ce2f6403d84831fa500ee01d8b3082970c841da8f1f20060e8c1088274828b1b645ed414391de2f6a098c5b70f462242094c82500162dfc37a800317ae2abc5ed86d90dba2eec4248853109e2f545e88bd3116e2f6400a87e12552447c45040ff861a050a076c5b70f462222055cb3101562f6a005cbdb270e2f640058b31015701ec54183111e4d01ee00a82a48017002c5ea891501f600540018bd717b603b45a680ff162601ec5e8821b11422a0c5448a8119ea293c6248d79020a041c36286d90dba2eec42483050156433457981a71f323f3a083c8f12dc22094ada8bd2820b0fb42048c7e80f703fc0058bd5122a2f6c07680fb002a000c5eb88bf10821b7c080807b060a1b741eb843b08820d3439894130d0a508c089407b80162f545ed86df020222fc5e98841122a03ec37a88910f2e1e345ca8bcf0e7201ea080c9150b5e16d4007949b1e56104418296a881ff2f6c0058bd5122a0c3407f8bd110821b7c3cc8f9111221214ad940ff80162f5448a8bdb02ea2e5407d86f506262f3c39b918100f7000c5eb801511422a0c51f8bcf1c8e33d45578bd328f617a4716807b261d0306206912c81570eb4a4d88d30b6a1f74af1407b9c0a17fa005cbdb1fa602ac07d88bf17a61f8443080c1179e000c5eb801500161cfc03d40f5ae160692005c0ab169a03ec45f8bd30fc221840608bcf00062f5c00a8429155e002c03dcbd111422a0c5458cf512e2234c1d6890101f600541a6807b040a06d46ed407b800601ec5798bd7069a0d3c10280971626376c0c9810501fe00fc0d38025172902ae07d88bf17a61f8443080c1179e24040018bd7002a103c12e8451075a41b47d380ab15e5002e3f088a103f2209c5418a891d42002c67a8a6b149e151c46984ef10ce51940a88512818303ec19584290dea365c0018bd7002a22845418cf5147e2a045578f9525661ce49878f0302a20a8c80a84230256075c1e6847b064e13ea059d2051f750216027808523ba022e07480b2810b000c5eb8015009e2ea404288a315063314045800317ae013c5d4812901822f32068c657098a) (ReplayFast.packedGroup 6 0x118422a835f02f60bfa01ac005179a000c5eb8bd500360d5c1958429155e519c5ec804f002a1f8403d82111d422a0c5448a8117b61a3c3468cf514d6293c6248f9518a22f44012822d172a2c4c01a8e4f02920f3441484a52011013e0028bcd00062f5c5ea801d00361f045ec80150fc201ec7508a8315121a2451f8cf514ae29ac5278f95075a2f6c2698bd103f2574c74c8fdb1e6e15a45898c79197a004200ecbdb28ce013c20884a900362f6400e84c917a21cfc03d8a89149e3a647d5877317aa086c412830511fe2c4c14790070aba0faa00ecbd9002a014c305804f082201b400e84a900361f040028bcd00062f5c5ca863f11462a24527805f0cfe23fc04588c317a2128c7d5801904360a4458983d91b65022e5ec800317ae00540028bcd172a18fc4518a8319ea28fc4299423002217a423986850bda5cba02fcbd9009e000c5eb8015000a2f3431f88a3151628e45448a6b150633d430586110d8a0afc5578bd507d22a143f08f951c9e39340c9972f10520a7c54b845515e5014e02782bf095217e42148005179a000c5eb8aaf116e3cac5ec8bd5002a01ec3f08a8315123a8467a8a6b13ee293c342972f0d1e1a3474c952d17a22bcc2648fd3172a1184277859d1c9e39344f685131052272a027c4a900360d5c0028bcd00062f5c02784c50992005c5e88af30e7e190c1c288a71512293c74c877317aa2f6c41293ed11fe45ac478404f89522e540278bd100be014c5ea405f80062f5c00d84a9172a00145e6863f009e2f4439f850d16260c4c01ecb9517b622dc01e4053800a2f340018bd70c7e311c74c404f972a00742688f15009e00145e6800317ae18fc3e08053179e00f439c83dd069a07640fd8e6304ca397c5d4890b0fba53ea029c1ff21d20d346b1948e809f133c5ca801b0f82000c5eb9409009e2c4c03c838300a602bc875405380062f5c25484cf000a2f3431f88a7151224d44fb805328122bcc01f84f30b3a2f5402f80950312061c07794d91195017e00180052812018c40586e717b5014e1ee9409000a000c5eb8dc3069a018c05781d910162bcc7f8818f030635ea027d705179e00f439c8052807b00145e6800317ae18fc5ec801511462a0c3de8bce803b12a400d8005179a000c5eb801d09a2133c3c084c90efe2e5401e908d009e2c4c114945d179e1ce49cf8a8300a61ef45ec405380062f5c1ee8dc3069a018c0ec8e631751013e5ca821100360d5c120823900f2000c5eb801b0706059c0028bcd0c7e10a44538a8315122a0452b893513ee31240298af306ee00fc02782e909e60b1c1768f890582163c5ea889725ea1f3a029c00317ae006c1c18005179a18fc4538a8913ee2a0c67a8a3f0352039ca0d8121179e19345d48ecd288e2614a108bd517b21f742c7890b111100f60028bcd00062f5c5ca863f042210a415f822d05b608cc1708b1300f20e0c4538a89150224d44fb8c49007a2d9c190900906c20fec064804f15e602bc08c8095035e0502027c63f29760ddc01f829d09e616442ce8074807b0f3c1d58091069d007610884a917a23eac5278a8900f603ea00dcb4d003a084401e84a9009e2f447d58c891502006a027c4d1099e08d411b94d7009b00dcaf4401b800a2f340018bd71d16006c5d48af320be161c9d1403d969a00f40058bda807b2f445a6801d042200f45ea800501162bcc00d8a89149e56d45ed882511fe175478393ec807b00145e6800317ae31445278a891d16006c5d48e9315e5007608f8b4c803700145e6800326ea2f5a008cbcf17a651ec7e6400b9fa6002c4778005116e2f640018bd700160a6c0cb801511462a0c1048b31002233d40be8f4b0035004600188b717b20054005829b17761b145eb840f06d63d2c064804f1daa2ea2005c005002222dc0018bd71b2600145ec800b046e08bc4618b67179a33d41048b310036103c02788bf29b22ea45e9930917a9006e0028bd916fe266498e972f0fba22fc5e98dd70fc2024c5ea884115b641fc3c696e3040e40ac9b8400b91862d9c0058bd5108222dc2ea942317b22dfc5e78015076a0a945418cf5049d002e00593b516fd002e002800b00230044808400b91862d9c002800308522184152800b2a52007445f801a803b544c266878a8037230c5b38005179a000c5eb842910c22abc5418a81151a33d46bc8939001654a41f6801b15e64e9c5dd819706da0324ad281c11cb212a43038515116e11845ec401b800a2f340018bd7009a2cc44308643033e522421a8b13075a5b4c1a681d904c9002e5468939151229ac0028bcd00062f5c557882510a2214c20d800f1e963cbc5898af32086532c1d89044800b03ec5ed801d00062f5c00d85cf00be002c5bf8bd501f600540298bcf17b623f446188bf16ce2f4c1da800517763794146862315062a245408a8d1f4e33d45278d791272266401e843507da0fcc478817710822f4439f8c9a807b2f5407d800b16fe000c00d8053179e00141468a8319ea4cd42e78bdb11862d9c5eb899911fa22fc5e98015076a2eec3118fa70fda07144be8685150235e46f2805f0dea068c626915f02de05da002c00b16fe03ec5ea803d169a2f6c4618b67076a23f400a800317ae006c02f953b15e627845418a8d19ea24e44cc8685000a0fb420d84350b5e4a4a002cbd50016000c01e8b4d01f6)) (q (ReplayFast.packedGroup 6 0x5be12b8b5882d7095c48d416784ae303a0b1c2571741056e12b8bc682b3095c60a414f84ae19d20a6c2570cf1052e12b8bb48287095c59e414184ae2bfa09fc2570f6904c612b8bf0825307dc3df411f88160daa086c0630cd64c5c2f9410784ae57c40de84a680ef01dca96410584ae303c6028bf318162edc0ab92b281f716c428d40f78ab23ffc2dc40ab815a025204fc83505ba298a043c397160501ee424800e80ef549c2af91bb272a54ac972945080bf198ca18403b8f720684001402fa8ce57aa00ec01100110056352800280232304001400b8ac64422004c009182100161b6936d25d9000e0018bd7000a2f340088b7f155e2f6c01d8b3100ee2f3ca338bd9002a021c0058bd100f62a0c5448a8b151a33d4527897112723f4c4cc87070d0a5cbc346801d013e02f402f8af30192067c84588bf005e0fb41f883f317a604ac1b882ff0e7e08444188774813f0014a338bcd17b200445bf800317ae00ec5988077179e2f6c043800b17a201ec5418cf51fa62664b978685003a1a343838a8d12722a244fb8015155e36d42fa8b13093612545ca809f15e652bc2f2409f833e422c12a803f005e0fcca1d8596810f3f4c0558b4d28ce2f6400a8077179e00ec598800317ae00145e6801116fe2abc1da80ef15e602f431b809f11463e9c043854f021903be321925727c502aea338bd9002a000c5eb8005179a00445bf8ba92e5e426c5418cf513323f4a04fc005179a000c5eb861d0c7e361c5ca408786420fbc5418a81151a2724624893926f60e8c1d2843508660a5c0438198812322543a78da081170d0423d84fa810b1314007407780222dfca338bd900ee000c5eb946717b200544508a8319ea1d245ed88d3117e375a02fc01116fe00145e6800317ae025c05e8af30c86497a01dc0110075014e0008fd2807b08bc7e29478806b1cdc5418a3f190e07a454489f71a5a3314240803500820e448ce8e19059100d639b8a83147e321c0f181eb1c0a2a244fb8cc5090218fc27a84f10a9212b425580a50d160b242f0401181f60044055401d800a2f340018bd70c7e065c89e8b9480230df40018bd7000a00440cb801d179e227c5418a3f19ea4e1c9a68bd8803b03ec00e8b4d17b64ed4108800b17a2103c008800500f62a2452795b518a220945ea83130baa0214226401d81f61d240018bd7000a00440cb8bbb06562f34557801500f62a0c5448a8119ea31246bc8025003a090465f8b6706421c1c00d93b3042e262c0f980350e8e21fc13d91dd039e08746ad8bd0806b1c1c00d812b06421454029401d80062f5c0028bcd002a009403d8a811af231245418cf506ae00440cb8bbb155e2c4c00e8b95002e069c01a887f1b8e2d9c19093b300a500d644c91dd06c2024c07b401d962601ec5408a83002a007401a803d06f6000c002807b150235e45eb8011032e2f345dd89cf002a00946248a8319ea0d5c2148aaf2766014c5b3805f15e62b0c0d38c5b095e460c04f405f879e0054466800500062f5c938834f17525cbc04b824880a7273c383801b0aa500f60018bd7000a2f3400a802500f62a0c67a8011032e2eec557889923ba17242e5851507ca00f49388b670e0e006c095403d8006001403d8a8b12e22a046248a8913ee00541ab8bd7032e2eec5e68af3034e316c01f9183220a440c1a3403598920d5c008832304261d1c4a9836113c609ec029401d9626000c002807b15023124541801517ae0d5c008819717760cac0ec803d006a084c0e4836113c60074029c1a723ba49c45b3403580062f5c00a804f0e922abc01a81f10a2a261a027c7ed05463e9a01ec3211ac62d9a01ac1d900062f5c0028bcd002a009403d8a811af231245418aaf276641245e880350fba1f8483f8bd4806b273c7508fa70d1e0a8c2a940258d1a1fac750401d800600140088bbb00f62a045e68bdb15062f5c19093b31626312454489f719ea00541ab8197155e17f44f18bd123ba172c00e83ad2d362bcc0d38c5b007e0d84882821307ca129200ec003002a2f5c7d38f950fba06145ea401b8fda0ef47d34011800a2f34557801b06ae007401a804f004a2e54a338bd9002a01ec5418a891502346c5278c4917b63f4c47f832100222f4439f9465209200f41898b131d0e38e410d8c5910620414083836107f61b1404482ff0b1611ac13b81db039d00f6012803c8023000c5eb8005179a01ec5418cf50e0e0c8447f8a81189228fc00a8b950f822104b71824d0f162f3c0088b1304221ce49878e4708ee0aac1b0808908d9009600d8357009e00d43e0800500062f5c00b8af3070a00944538a83147e33d4189805317b20f74485920b03723372029c8cd000a014a012c01b06ae000c5eb801715e60e1402787c1000a00944538a83147e33d4a338bd900a700442f484730d0a439cb97402581f6000c5eb801b06ae005c5798385009e229c5458a39150231245448a4f006a1e8c5898005179a23340128bd10e7e3a1c10d8bdb104a041447f88f118521b149f6972f0e060c14a6f402580062f5c1ab802517b5013e0028bcd00062f5c31f864302b100d65ea803528ce00145e6800317ae007400d8aaf17b200543f0807b1d422a0c5448a8115162f6c342972f19ea29ac6248a3927da54b47ca86130c362bcc32480c9172a230c7278e4d16ce20a4415829f0642) (ReplayFast.packedGroup 6 0x13e02794ff2c4e20e448a812f8f2e16dca558fe722e631c444494eb098608d442c8803025e00dc0d682ad0321013e027804b2c4e022e18687991bc5013ea338429033208dc20c804f01162eb45878bb108022edc3f282f48153519c6098bf51646301c0f4920c8117519c11b84190332022c6028bed16360b5ca3d82f5112e02a2045d467046e0664045840917e611268f6840fa4ce2daa204d46703321ce417a8b2110ae228c7d38a830792102457180a18882028418e831f04ad022e2db8797122a1f740ea958f1126003c18582ad035a0e140dc404fa8ce066459f8b3521922ce45968b2f081e51eca338b3f15ca2a8c20c88a7014234747d3920d15062a040278a3f02560f340458fcc84cf09b41334343868616fc761431b83d20c6cb338a3d1356321c744816307be0502203c739114a2a0c51f8d2d2166101c80d44418c7a30ba199c1a5002e129a137c61d034a0ccc61680e904de412a01ac035089624fa21dc1ad081a115a21ccdc9211e07021b9ca83147e33146968e3510aa3b7c1b99290886f4f240258de2886b06bc05c81228867125409b43b1a9d60e0a11dc2dd04764e9a042c0e918aa0ec48f5808488472bbc1c88b2c883f025c517441d97da2e7416b923288372dac5b18e0516c11066aaf81f6882b2b9458291151655104e2248391160610460da954d062d103e59685c3165d10161f78a82866f2fbc6008739196e1d4a188c8392845027e2bb809e85ff02bc1a84021947e008442a8cc50e7242cc21589e3063e095c2f083372af1008e18882fe804338d4202401f8046007c01092f1154505f60be8aa283e707cc5554409947e33144f1962d0eb105160bc8144880f38d442a9091085604aa202c85502550fd6152885e877330f41dc83f4880756fc5bb440197621ce45d643fd96f62e1c5c18b7d168a5b6c594437f86fe2d721fbc64f071313241f64271a096105418b4189a3ee09c20bdc17b071206240a0889b03010fb6150861285c30b841f6428d851a15921fac4c92cfe481461e43f18e7602921f7ca3f198a278cb168c86847b1cdc6a084b304790fb6138886887d74ecc2a943e99d4e07721f2ca8d127210d4a728b0287c72e3c5818b5d16ee39045e543e197ea4d745ff4395971e0e5459143dd844e467a1ecc2bf00c506ee0da865f03750f5e035868084d71e4426492a482c3016caa1834f029e0582134c26904d61ec402543d3a90e018a1d8c1a907610f3e7bd858b0ef10f1e4228782878b16fc0f343c18ea61d6c39e82a304a90ae602387b1268a0ae413940e3947e33d4071875a876713440ed8612867b28fc662833d21310ec607386571f9107e600881f880f723fc1868de71f7e01ea1d5c29928710ea6195838f03ed017e3d5805e874f20546064383a7e60e0a1d0c2052b0502c630e80b101e50e76420800882670ab40f381332c56000a1cbc2ad03710e4e422927918e2003c2d7959911190c9619284fa87171e34302438786160e1614d829f00b50e0e943800e870306b4422437d855a0a94007437b851e003a07fc91501fd0b8e18282e3111d0de63c6926086eb16bc152873086e316dc763436fa93616d474a43638266079a1afc46f22490d66150861486ab3c2c0f3427b99023ab4aa141cf84f608540e74349a836031a1a1c78d23be1d9219fc2b70006079a078d2a501e255f219dc499091e526c776862e866b18bc24e82c118de17d419a8676839321140e494d686735934990410b8b66042a19acc8109264ba415f9019033e2b6c238860f25d90cce30e905d02b10c9e0ed81c086470e340a0419b8286066c0c4927903010c4639f92392aa50c1e39f883119650c06252812485f31e5c5a742e190ce152443442df8c9e48147dd800e85bb4e9c170904a85b70a847c242d183620a7c396408f8f1a023a111c799044509de44b91e8808712cc02141f580aa09da001c1f5000504de09b8002858f14d400142c18d42000a099c13300050afe2978002856f1b8c00142ad8daa000a152c6d100050a863678002853f1a7c001429b8d36000a14cc69900050a5e3708002851f14ac001428d8a66000a13fc019099e4a92047c7ff011d010e316804284ef5514004407f80da01fa13ac7970765028631e80a084cb0aec8e141679e8a059a083c10702b1098e31c932a8053196c01440a5803e029212ec7b1299d01f63cf807c84af008c2c142558042159a127d60902cd0936af28008849353ac13140eb8f2e03aa11bc79f2a01075642181d484671e4477340df8f22037a10bc841284505f6552817c82df0a640b742139b4605f2104cd250e2d080eb81817a83fb2b740b341f9ac4a00220bad60702e907de358818083e736b40be41f1880e264a0f6c84524f101c6023879f00e1079e341800283cb186c0edd481000501c6117870d00e2492c7a541d780062304b5041d1967e059c1c58b8c83932234444830502d502ae1ac80aa838b095c0fe41c384ae07b2046c2570119070612b880a808b095c022412d84ae04b20dec257223106e612b94f281e7095c07941b784ae56c20d3c2572aad069612b95f08347095c30641a184ae1ae20cfc2571839067612b8fc28337095c610419984ae58da0c9c2572c61062612b8e9a830b095c635418384ae19ba0c0c257163d05f612b8ab682f7095c5c5417784ae19ca0bac2571805)))) (q (q (q (ReplayFast.packedGroup 6 0x129c04e889f25722a0c5448a3f198a00044fb8d4b01161a240a591e505922d849248aec81172bd49248b6880f7022c03d804a806b519c0528021009e07e40eb964907220ea4580807b28ce2ff439b8ba307222c045f381571576129c9cf8a83147e0274860924903c60cbc5ba80352cbd01ee11781ed081a541a00fc8a3150633146968cf5232201ec51f801f014101ee44b8090809f519c01080b303ae07e40278b2d176e0ea47aa8159062a2d8a027c0b303ae058c59a83a907221ec41868af7009e2fd447f824300f5058e01080b303ae07e4b2483a902b200440b14159834a09740ac4163804202cc0eb81f92c920ea411b839120ee2fa45ff8b0302961cdc12e90af1a15052e3448331065a34cc22340b3a1260296a3380212c9202945f9957b17ba448484d8b6b150633d446385e8805b228c5418d2d19ea33140169648814b0084b2480a500220172052c01111462a0c6628cf51a5a00b683b9191005a5a0c04880a0805b228c5418897113200b2048c8950e7a1cec11080a501220d12054c915036a552c18b4051861a004c48a843b04d208ac05992fc804300440108008809f0c3415c402d947e331467a90b313c646446e2831f04ae34d42f0402180422eb40278b2d00a2069c149802d03ae07e41d4807d81d247ac18b4051a8ce1bd45538b2d00a22eda027c021165a013c5d6802da8ce2edc55386f5005901460b1889e809f2cb40a58422804300440104041a8ce2fcc5cc8639008100860108bf48083227c5418001081d008643086f500422d0403e809d00a20104027889f1142069c0eb81f907522454208404f8e6e02745418a89147e27dc6a580a9009e18e45d240a999ea37146628a3f2166463c0fc83a907220b2444d8aec80832ad45cd86390902227c0208a83112a1cf439d8a3f198a33d4b66962f23220292028d4670dea218455d8ba302ae2ff439b80418c72227c7318a83151207a40f181eb147e33141f789f711320b242158051127a280c255923702a247ec020409d852602a404e8737113e4ae45418a89147e33144fb8d4b009e463c2e182c9172502765e08ab51736170c2408e772572098cb668a830d22027467a83ef09420bc2054d467142a2e8c0ab8bfd0e6e0fbc541824e80fb00845a0807d015241dc0a5817397fe1cdc55e88a1150628fc67a800121662a848c88dc516ee04ac21589e3063209c45ae40a9968201f40a58021015241da0a5c1d707521ca403781730cf6343a054cabd17fe2f2c39b86230143229454190b3009d01f65a0802128ce304c55e8b03072218f444f8a8319ea464466292b92166013c44a88970e6e08848f280a115f1013e44f8a8319ea464451f92b9154204ac2158d0b063e095cb23931080430044004801128ce1bd40108aa7165a2eb45db804f005b058c4504021ab8a519c0108b41005a187431c81e11b6e2e8c5cc817528f61ce472d817d161900b65a0804f00fa51ec22480211682013c016807d0ca605f4054814a80fb519c03e8c0482fb1e64062d3e526f20d6203ed46717e62aec062404f809e075a016cbf5005a51ec5a0802100fa052c0be947b1f4e0eb41e182f707f905f611781bd03da3e9ca83841721a1052ea3d88a5150628fcacd960319a901f6a3d8021015201bc263807d1f4e0f0c11b83fc815351ec4518fa715060f0c51f8cf50bd21a141ef8b87048e2c2a016d46716822f2460296b3142a519c01681d1009f07e40de83a8805b519c5f986f5005a013c0ab8ba3080a4372027d4672a1208dc5ad402da8ce2fcc55d8b21228a229417a940f15061f9c3f4831d147e3314696858d0eae13ac2ed81511ce10086008800928ce013c01681f9168200845db80a923ce069c45181319506000409840a9a8ce2edc5d6840128f6396c58780a90772069a054d4670295028e4638b6a804357145fa8b41005a013c010861d0712069a010c1f9014651ec0be88a31f4e2a0c1e58a3f198a0a8461e80210839028ea3386f515762d6c6028b0101460a8461e8ba306e64372016d467009e1bd40b681a7015200b45538bad15de2edc7008163950615cc0008f87176100b60b6816329fe10644528a83118e519c0168b6b00022fca016ca3f005a00049f58b0915d22d846829288805b519c5808ba3005a2c820b1d46702da056c5f98af728f60e44224415b82b651ec0b18afb15da1ce47014163a8f60e447008fa715060f241e58a3f198a33d420e835d0bd233e4050c0a10255056ea338abb180a2c041c880c5880e3dba054d467009e05b40d385f90ede1bd44308b3f166a2cb45728b2b0902227c5418a89147e33144fb962f015253fc41c8b05082a020c93f84a90ad2280c3c591111cb227b4a7184bd08b60312054d467166a2cfca3d90c91c09013e004804f2b8a519c0fc8199168202a40a5cbad17622edc3f291ed02633d545b140a983f22fd460390af16062d7439c80a88143228c5418d2d198a028c946842b0bc209dc05040a986321102027c04f001257140eb81991682540c054412fa8ce2e0c5f9947b187d013e0cc8915009e04c40a1814b0282056c05185c3037a06040c8838d199a20e40978162837b2454186843b03d906460de814b02b6170c0a080a3026224540cc8181071a33340b187970b6e064444888890616377418d8fd283232454422840d035a0ab40dc928b0709) (ReplayFast.packedGroup 6 0x18bc24e8c6f0aca0f642fa41a58002506c21a881d0c5e1d94249950482171e8c0de81770092042c00081bd00921e8ca4d862f1dda123c29093c5034a1d920dec0010f4609ea0ddc0011ff62074317849d05820edc0cf40cd9b320332002c00106260a8416d82fd000a4e849d88677040e0e144f7862f27ce0afc0f340c7869a000200cc05705ba4e8c11d80c71e62076c147876b00324cec1e241a180020c4c3d183492836012433b848f0982068464087650a360b1ca4d81a5910601ca0cdc6470542048c14c90190be2184c1eb84a283030004189816b1ff6207419a417b80c63f520b5c5550001059e000849b227a0c2405d86250d0a0d4a0b1ca8319ea09145bb40dd8002196c06e415f84ca0e120a1c00105fa245421d87dd28f620fc44741418c9e42e411883ec827b245400086472c0a42e40a094eb08161b5c6de963b027a1aac0fd95ba8283000417e86472c0a0da48968059001604f417192048247191c14c85f10bda0a8485c83ed2b8e079cae28f0b051e0d7a07fc5750949033e03380bb858245e2056c001017a54b400a82c1145d029e83b806111410206000823b2729018654195c517ea0004020c7bd180d00b61958001802200240208001171e2d0483b8eb1150633d461f806125a9007629495ec80030044004801120ee000400e808103f22d045e5802d07522e9494781631d5d020e152807d8b56394a028c0b502d5007604081f9003a0ea45a0401d80020144636801d07a20ec202fc7f50b323a842a5808280030a1c84e964924ce00440538391071e0ea403e81f906ae01445bb95f7157a2c0c0008a4b1506227c16d8bcb1cee3abc5dc805f2caa1cdc3f7939115322a6c77a895b0586344c2fd85c90b96078c0f88d3e80bf2e9402f8b0281570d1c17682e0814f499cb24801102cd026632d82fa80fb01046b84053843a3dec1b080cf04c10146008812d0083057c0288053008201440af81f9037a07dc03e955f0646050a03ec15f03f2014402081bd122a02b40da801d2a9600d432f81bb00f2048c16580bb108a003c02d85af0616458c39a8e1b2199014e0eb839d0335010600880090022057c02881f92a060ea40204051802200245a0805102be0e441d481d716062454186815f03f2343c17981b529d602642d787a5003a197cb8e87351c36578a028c009168201440cb807d113d01460af81f90156029c0a1817b0286057c0fc8915015205041c68181061a10ec02880530039029e0e48b4080a31e9407f805100960c0c7d89205001e016c2d7829f13dd01462db864f282206940288763014d07260af80ab03ae07e448a8412815700245a0815f015607420d2c4c1098a53ac56b40ab8392057c0eb81f901d249240d281e101564ffa0f0c15f03f2075c07481a503920ea4055cda5061a1e9407481db0c36412ca758589099615ec446881d026e02aa0e4cb41003a07240af81d187222c0a0e4c15f03f203a482f81db034b075c08f81f8834313047d4415d8f1a2114a5c8c712dc6053c00784cd0b0e52d439587331112057440e40ad837a24540da954b015a01ac12440ad8f1a211400787852dc616bc11a84cd1112569440e80ad039906461ad803f043210b43bc417d845a48c2062c3f70c3a03140d34179896a35fc907817919361b2a010c9150f4616dc3ff802106e206b4156830b070a1cc20bac9150542138c0ba829f103905d648a82a109c60e1c1b84173922a0dd4a75845680431ffc010416b90fe0faa03eca8300fa41da012c01b004a05220b3c8a102c72a0c0008b7682bf0044040800882b7519c0e44159a8ce11a20abd46728a1052ea3381568263519c112412fa8ce059a082d4672d25038ea338ed881b7519c81e40b3a8ce4e12052d4671849028ea3391b88143519c0b5409da8ce2c02048d46717450236a3388208117519c40d405385322454323805305421cbc3959149259a06cc2d785c109464d6c2fb40858ff6234c151875480a7191c1f64021922a20fc444888b0b5e008201ac65b0f2e16dc01a8053286a0aec15a8891108a06b41ea40818022519c6098b4111422a0c03ec0011aa101ee14c872d02a6079cae2956d1e1617b2029c9150f2e00d42db90f12869013e2db879705b1010693393fe806b1e5c32d83df2c1a012442280eb1eae0086182800e803b004400e8008803f519c010401da8ce007400f80218022023200fd093003e008459a81d728ce2fcc4508a8319ea0004051812e8043007400f8011168241dc606953f171d007e0088bf5006a00845a0809d003e07e41d4839100fa2c0a01ac021168200d400f8bf4806b2d040fc83a907222c0c33481b5010a0204a8880471f662f2c06480970b86188c0d08da1095211cc28c85ab0b62003c06d805b02be180200fd077003e18f43118b0302e62f2a010c035004201045a0403dab8a51ea01ac0211682007401a81f907524a3c027803d2792069c0ad404faad62a0c027800127d23dfc071404fa8ce55ac54182931746055c6058a15067a5b341f7918f0fe21fcc1f84035803a00845a088a11506014ca3395c5020900865a0802d00422fd2016c1f9046e0ea2010c3f728ce00b4311801d03fa10c44508eab1506176451f95c52aed007600e94670042013c01a8bab165a2edc5c88131273d00d6b2a8021014a075c0fc804f2c920ea401a807b0722)) (q (ReplayFast.packedGroup 6 0x11ccac441218f2e20e4a7f907318e2222c444830f0b660aa4a0c41178216034c05080050f2e132485491e7036e228c5418cf5110a044461587dd0a0e4d42085c0d30142001404986a3032e228c5418cf5021651ecaea8b76821700043cb883929fe45cc8398c71046a130ca70806309fa13dc2f940ed817a38a453d40d3800200143cb80d301da0ccc4518a8302162ddc08b8bcb17d221f45dc411791462a0c5f48bf516ba2ee409890af2d8d042e00080d3000a03b419980170f2e13248f380ff1f3609f46ca8c810f1255f4952949b144e21b4438843881ff228c5418cf505d617a2076c0ed01fe0f9c08540ff800209d407681770f2e38a4a80804901d62ef4af440ef8f2e38a483994ab075e130c02640ed8f2e38a42648ee51b2a03c2069c001000a024c07680170d46065c4518a83150233d452b8c4919f22ddc5818bcb01de034c1908c5b23062fa45fa83fb0e0e57142f4947b180e1a34469873900360e7c0a487cf0fa615c41a340ef800a2d74076c00101261e5c351819701da0eb4a4d8fa70b661f74a3d8839281903b600082750f2e38a40499501069a52ac10582b100e50016008800481ab1a142f440a7914233dcb094075aa720002029c00116d61ef45b74023805a2dac04283cc800b41dc0028023006722845418cf5004b5714052402380020014053802500a62ffc55e8b77171e2ee40118b5d2b5a0c840928b231ad2301c01990dd13c22e940e98b0280671cfc19083b515062a040198cf513924124624931d0746171480485d1039613ea011cb8f076a2ee455e8bff0dea5714603873f004642bc5e592090c462a0c5448a811f4e33d45278d790dfa174451581790649008e6038b8f076a2af416d8b030c7a27847d38a8315122a343ee8cf5149e24e437e89990ba201d45d280d5060e008a06ac3f3032901d634282db05421e8c32785b70c261cb4262815306aa1d92029c025000a525a012c00110c2029c01286f507560a64b0d819b01e6228c5448a81126a27dc5278bff174a2c0c5e584b32a722c8c01f8c4b09e606442b6856b14b500960008005014e2ffc5bb8b8f17d200945ae95ad064203bc0928b030c6e2c8a012c00116ee2e3c1da8be9157a54e45919347028e2a2454086850d1e293c0d1805317963464ae28c07295a00941a384b70d8e20c452d405380022ddc0a3868503464d1c5468939151625c45448a4f17d20d5c1da85f90aaa57140b38b0307ca301c5d283f3060e045a002c00520ed010e0008ffb03c218ba002cb77157a2ffc0538005181a22845418a89150233d45278c491af213bc0218b5d064201d45dc86fd157e15440a480531796188c05a80cb84c20d92029c00516ee2ffc60688a1150633d4053804300ea2ee437e8abd09de2afc0df81490aa22d741908a8118922a245278a6b198a04b43a48053174a032459184b1060103266068abd17fe10a412095c525aa301c1d3886728ca144a04dc001293632f2029c00113d22af426d81c7160618f4029842b23fa1d042438135077501d6000812d07560a64b0d819b0041010e0028c0d16ee22845418cf509de04b455e80a700862ee437e8abf037e01d404d84db0041026e053800500862ee40968c0d16ee22845418cf50dfa2af42778abf037e01d45e58623215e2a245358cc50dea571496a83a710ca030c0c4407580022ee455e8bff02820b6c5d28b03034e4ec402e8b23274219dc01f81d908b6328c106821501360eea02ec00105b64ec41508141040a36d438f83a12b764c540aa94e305364d0c0f34043825a0eac0918021ab8a064a002c00116ee2af45ff80a70e9221841898b23000a2d7419080d51772017403a8bcb215e188c4528a83008641245d28021180d01d6591821b0642218455e842902ea2e9403c90dd0c722a24540893513ee293c6248c59276e0fe41fd80c9013e2c0c03a94ba813f06d4329812080eb0ddc065803f053a01d41e785750ada13ca02ecbb904360c8455e8be900ba0bac45081251d3e3a845448a8b07f20fec1df83bd149e28e407685950a9215343818ecb013e459a076c8a11512293c0128fab01fe56d206ac001062621840de8bff16462d7410d8321157a2fa4450812515020fe41fd8c491af24edc0768bcb032e035426b85fc81db2ffc59188a1151227dc49a8be916ba086c214816b02ce2c0c5d28185038a0ddc01f829d287601d2002c001014e0c4c591886116ee2ffc3a48181177204ac00280ed05fa03ec5e590af174a595c31790dd05362a04981819c825700045dc8abd00ba0bac4508e9f1d422a0c5448a81075a0efc1de8cc5069e0d34869809703b2178c6fd854d059a22540958595039e13ea0c0c1c9030206ea0f0c49d00b2201c014803b8002585c3b5820500750586ae381e680ab000402b805503660f6c0b041d783e62a9a076c0fb01d906f60008915053257140e8881d037a31bc0ff849d1fda00aca4d830b057a0a040eb85af001e0ab4a0041d7922a458c1fa872a837b07440de881d03ae05ee000849d092a1d840bd41d780020a643b585f50c4a018c2da82bf22f50746000829903660f6c05f81650bea4c8421941bd84a2000207dc001122a015c0d9829f225a0dd4a7540ed80020c4c0de80492b8a1e8c17e8915103a18bc1b880ed0536126418280fb0aca160442f41c980020bf47fd8299103a) (ReplayFast.packedGroup 6 0x46c35a90b70621008e00895c5006222845418cf5014a00c4ae28023001a0fa2061c00104923cc4ab682a503ce571c1a740b5977a029e1b6836b0c36103485240238b9e00c4ae280a711422a0c51f8cf50852008c1de947b15663a8405a86f50bd6152c0ee40b5806204b2055d47b147e33d44698f2501560ed45bc8b83130a2dea055cb6b0e72106a018cb7700625714a3d88a1150633d4aea409f8002245486681b5060a0c2c1ba8453001e062c1568119033a02e4aec409380020bf40ce82ad054a1df2018c00d2b8a00c44508a83147e023e7538fd88113245413f85bd0b6a155c39881ad24c101ee00082a1122a0bf439881ad108a01ec1c1912d051e4b4203dcad3050500c60068089011601ec00695c528f622945418a3f156633d42148fa71d42008c1d68151077a023c5fa8c0717962d7423c8fd9261e0aac2a581df0061023e00091bb010501ee0068089011637e403d408b8002065c07080f280f70004ae2947b11a60eb48dd807a8113345c00084292b8a51ec00685e911a61a141d681512a5a01ec4508a83147e008c0418bf5174a11e46038b0316ba3f649878739064211cc2a5847713c617d423680970112348a041c001069a0d3c0ec809701064c3c5cc8b17041a2bda041cb9d15f6083458d4023a8f62acc2f488d302a22dbc5b58739202a008a03dc001001a012cae280050f320c3403282730446076448a818511462a0c51f8cd880df000403294790e3e019c42580590a5a1f6c950828b272a0f72029c8390f320c34a0b8801111a40ac839404f80023fec41c891501c20bf4142958f22c629ec145805b00c614c43ed4047974a2c8c1068b02808b4fa401688d111a605445b88b6116c62dac55f8481078100ce32981b52ac2027a006c011001a00cc0088001008a1f7400684db000a011cae2808b01c609f40278017036e228c7d38a8315122a041d68cf514d631246bc88d119f20544029826b025a1bd45bb8bcb1646301c60690af17722d741de80c30d220c840a480b503de02aa029c3390001013e000808b04fa1e4407187dd0c0638a43178105181222845418cf511a60eb41a783ff29260124abf95e8808f011400680050126571404540458002013cae28045001a001402380530f2209f4b8f87670932123c10381ff00b648ec09b809504d6096407c405397ea014c5e58c0717722d7439c840280a700140db83f701fd011e0008005008e001400695c5009e01140db88a3150633d4540806f147e51ec2f4961302a208dc02983bd00f62fd45918c07215e2ee42a28329281d01ee5f78bb32b5e300419b940f06820ca412b406f87ee04b2027d5c5000a024c006812d0cb60a642f6847303b9011e3c8833b2e3d011600295c5008a00043c8971f17121d9a022c001002e0014124800d28f63a8434280830259003600880e50002034c2db8117011e01ec0238005008a36dc334800d0fba013c40e8233036202e414f806f1f4e0eb40b29321026d01be0fa8bca809f013c076400d8002200c05c81b10ffe1f74210800505a20a7c15682a50e6a220417395df001a013e101806f01ba4c72022c117000a01ec06f800501a6045c023804f00f6023c2db87971b6e19a4075804502373ab40004045a8f603b4101804500de1a140a340eda8f60232075c0d30cd200146db8117008e013c03d808f0b6e1e5c0758c8100b60b4415682a5108a52cc00740eba8f60e14022808d9dba3e9a022c005040605bc022872d0356211444682e9258201be7f48b62808b1b1415682a5108a003c44682d505d21e1c96084a90089013e2db8797107209e4839804f2c161442023c0d3000a1e5c03795c501ca00042db86690c42011cb5185210ac20232037c0d3000a01bc072c117000a01ec06fc1b711462a04624808f01a60fdc1f1406f800216dc3cb8669008e01bc9fd80eb0986037c057811a80f70014069811700f5037654c8d1b049901ee00085b70f2e196c14c960501ba586c2f6802903f601ec24b834d25c20ab415993d881bf2114a51800e811f000408b80d30b6e00143cb814101ca0124076808f1d5a320406f83af2956016c29e8113870a0ab41b140ed822e001406980ed01ca06dc09040e58002001408b80d30b6e1e5c33483af1c5201a40d58f2f01ca3ce408e872d015e1a14261823320e6044a076c1410cb603b402480eb0cb616dc3cb829900f603741568dde828308bc17c40ed8002024c3cb823701d9045e000800501a6045c00b85b7028209f402480df00021e5c7568c8100b6526c7764141800200140698117002e245401a81b711462a0c67a95c5021251ec2f48fa70d0a0eb40928049025604d63cb884524c23d5c05183050616016c00785612afd04ae48a81ad072d049600983812bfd00d6000803500ca504208bc0d3000a045c060c001122a08dc01a827502da057464080c0822f245411b803504ea05b40cc80ef28f63e9c1d680010f2e38a413a8bbd069a57a4aef81d481a70044069410b908233ac2ea948d031a083cae040d3800a034c08b810b032e228c5418cc519ea04443ee81250255042e08b80d3021600143cb84c90f1208446db81b716ba228c5408c49093e2dda08bc0d3022e0014049812b832e04860b188a2822f1a8c002410b81a60284002810b022e065c4518a83198a33d408887dd02422214092cec30247))) (q (q (ReplayFast.packedGroup 6 0x8e011800500623c3a01cc001293656ccaff8c1705ca00e2018c0010046011c00c8915002e038468782f705260f6ca4d829b0b6a067436282ad084e32944018bff16ee2d745e58ba5215e5994603402380020c4c00c830d0286011c0308bff17962fd458186310062008c75383e08047000400c941102be000400c8047061a0c4c0a18bcb00c22c0c31880fb05fa008c01f403180021cdc030830d122a10ec17e8299022a00c403381730e2a2e942598041147a32243b988252bc615842ab81610be901069ef8c8508e607642fa82692b8e08ac1bd81e6804700045fa83e1113e11cc5418023008100fe07d803e80c3000418681b505ee05cc14d949a808f00140238443008e006400280cd00a32c8c1cc8b02809b000432981b51a1e0bdc026818f084e526c2da825322d1011e0238019000a0a84787804d80020dbc17b404780020c4c1868019122a04f4066814308761c7c16f8bff17ea2ee47538b03174a1cdc3a98a45199e000438f8025240a033409e80fb008e1a1414d841f1dbd011e00080fb061a05cc01f828f03ce05549f3834f087a0daa01fce13000100f6221800480573c3c0024019800200640cb8bff113e2a0c01581bb215e0bac5dc95c527de22d2015c197005500c6000806705820c343d884970bea17b4018834b0b7609a4281822700c600ce15f84708063000403382c1092e17d41e982bf0e3e11c425f95e929d61a5c007402390060a3200ec03d11a5006600280190062110a00cc0010062007400c802b03024ec40d08677029a227c5418cf5004600941828073075a0bac46a4023852e3d7200cc0010062007404082dd274e03a49d1823b01a2076c108861b113e12a45418a8919ea293cae280232b76203c00c403180020074189802b80c2227a011ce7900463112012d26b2bd1008e09885e8803b0004002801d00463fd400b8ab0804700041998023015a0612011c0cf0001007600e800104de328405d8ffb293656ec02d82b100e60a5ca8b401d830a129c07493a320be161c6df40058022001483b401b823e076c053400d922a00d2002c011000a22845418cf5003a0092002c023001a00ac002878d003a006c018803f011900c600e800d0222129c6fc401b8002008c006802b000a1e3496d8031023600743ee96fd1d865964019803f11462a0c54089c91892011cad68abd16ee301c5dc8b8f16ba006c1da87eb064239441d2804d19ea1bf2026c21f02e1011e3c6811b070a41fc7618133072500fe0628292806702844d286328057345cae2802b003a0292015c001000a008c006878d023600c456d805b017e00542fa85f1092a18744518a8319ea00ac0ff9321267241fa015c137012a16f40f3961126ae0634b25401d802222845418cf50039007e9f28205047d007655e88a1151625c45408d7918922a2449a8a6b15060034026802b003e011c00e87dd11a21a1401195c511a60eb40448079012601a45bb83bd02a21bd42148c0716462e945dc8b5d0aa22afc190821f029225fc07a803f160601440da82a10ca600ca049c61d034e0a4c0da82a1006700cc3968ecf03cd022665e800080d30134606405fae0a000200ec0010fba007c015804d000a008c30194a711420e145418cf511a60eb41a7801d069a05549d8875f2b8a038c08292e903ce524c276836a808f2af4000804d0056003401180052dfa22845408c49008e2a0c67a805f11a2234c0a895c508522a245358b77077a30341d68a8b12e235e449a8079003e1bd45918ba5180e2ee45ae86910c721544190821f029225fc07a803f160601a4028d0af00a22f2a01fc03f0b0a040c216882904b501a600082a10ca602dc063834f05a607fc057405f809a0bba023c001001a008c00296fd11422a0c67a801f2b8a017c46988d1075a1a141a7834d012e0764023801d80020d340ff82070492030caa183ff0ec2007202fc04d25a900ae000804d0022003401180051ab600ac3ee8ea111422a0c67a88d3003e0a64b0d8cf90dea173c5bb83bd00bd00ae000801f0532586c0118005001a01346ad8011114233e45418cf503a21bd42e79617005601a40448c6f1d42234c24e805b052a017e2f58d7116062c8c02f8ba4805700042fa85f10ec200aa044c04d00220bba034c0010532018c0bd900d203218941a582bf0d5e45ea00fc01f009b008c00680050062034c0268001122a1e3408d838525b601ec044829311462a046bc8092809b000400680d3094e0014011878d25b601a44518a8319ea013417588d0809b000400680d3094e0014011878d25b601a44518a83198a1f743b2804d0245024e000878d25b601a403f807902360e1403d8089179642bc049881d07b606cc04f81b90d8a39a2049c78d0eca596406e4069800201fc3c688ff042e042c034408980fe1e34150827f011203740f38137103901ee03d8092809b0004026878d0eca596496d807f1b2a03c413f8343209e0cfc0ad404d80021e3408d826700021e343b2965925b6037c072804d069e05540f39611021e03ae0c695e8809b00043c6876529363784249940d1086013442240e59b2a0d9c1c140df80fe01e43c681a5049236540c140dd8f1a1d9408d891506f20ab40d681130afe016a03fc0010f1a5172034c23900d201fc080890281a70014011800115b6526c3c6811b00b602fc1a740318f1a) (ReplayFast.packedGroup 6 0x331467a89f7149e35e483b8bff16462fd460686fd047a344c39b90f90fde092c64d8189085d002e003800500a2001c0058079001e00040da933e80170a9c0004007800a003478780010026002c120800700be005400b9076802b000400180070016004c02f801520ae052c0489459150628fc0104017805a0a4c001889f150628fc6628cf517962fd48578bb9174a3a9c6068cb10fde4cc400b40158002001c009800b001e194c00a8793003d0056000802d000e004c120800316ee2fd45dc8ba51d4e30343f7863928b246c498f8a83077e1a4451f83c0802700140068013001d0036000800b00065c140068015036e08dc44f8a83147e007482b814b00435714059401d800200340059705002a06dc11b889f150628fcae2808e802b0004016800d00165c141ab800f048210a400280fd000e03341cd89c320ee000c149889f150633140eb8cf5147e01145e58bf517722e946068cb12c5e13bc0a4400d8002002c7a5840d28f233a4b82800f00060f440138ffb00ce01bc1ee942700b21aac0179493005202c41a78351075a07648d8812e8017001400590771e1e000c0058015003a00340108293113e2a0c5448a81198a33d45278c491af2075c5ff8b7716ba2f2c8578bb9174a30346588ec526621544277814901ae032a010c003001e002c00a801d001a00845bb8b5d17722e9460692d5180e18e4a2c91b11bda2a241df83bd0d2229ac52780c8804300043298205036a026c403876b0ab2157c249872d05fe48141448128803b000400a800b0482000c0028b771e1e2ee40038ba520ee51645418a3f19ea1bf43e1802d28b22a0c67a8a3f0c722fe45f58abf09021fbc00bc3c123610056005800f000a004e0138f0e8017000400580130c42000c010400b8016004c02e800e801700040098cbd29360f6c00780030132010c00586470325004e007824100062ddc0098b03002a2ee431e80171796006683b802d0b86227c5418cf5198a28fc5408cb117fe2fd46068d130e6e0884042834104a9005e38f802500d60b7c83b8b03177218f444f8a83147e298200ac0010006019c00786ab1ff60164014813f0026012c9c181270c8e0082009c001000e033409c8bcb05262ee444f8a83151228fc4fb8a4f17fe2fd45d2823d1819003e001812c801b1884000400b893a002c01d4003800a000c00680228007000c006803c80070004007800d00321e641868003122a0054009804b058a22444498845007201942b181ad029e45a2009c001122a0494a088013006a526c2b1812b108900560008915061a1e6400380e11a1e0bdca4d85b51f222644422818f0339000e006802b001a003c00c807f002e41dc0018183002a51ec5f4803717e90056000830d0f32014c40180b9035e30e408e92c913a9000e000800d001e006400b8031061a1e64032801d111a211400a800100061244160819e8007000405e94030005005600081a9017a526c5179687030e00540b2401d800202f400e8a2f0b7206bc60b8c38803b00042ad8559033d005e000800d002e00140068f0e801f00340028443000200643cc807f061a007400789150212012c162817d04e62244449920510722114051820917ed003e00e801900621e64020804b2a9205f4019814d0766003c1578326806701340008065061a01fc3cc8067008e0124007878128121244019404d80020194186807f0f32019c024878103c9012600080472c862234031810d0ab603dc2fa4047908616a44464041803a00643518001099200c41868799008e52ac020818b281205fc61c8c9701b24ba4aa3825f06a1011e0e084c9052e0adc020c8452881007600c800d009a007201bcc07174a3a9c634401d8f3200740739379078d007600e8031800208a4a12401d80020c340038799003a00c4422800f2c865744964822d015e55a41a78201087e0a448f740318062133c15b861a8063000405780038006025200ec7991b29006eae280aa801b0064002800d2a060e52006c0010032006c48a82fd0082003400e878d0236030402a805b103a09b4444819d108603ac422401d801a0064002801b0082540c0188285036e012400e8037113e2a0c67a804700f500de00080ef026a01ac20695e9225a00dc24584c3252d00c6018801a801b000400c800500360104a81800d039203847fd808b113e2a0c51f8cf500c2200c0274061803a05647b3808280830004054813d00820ec4035884309a21b5c1c58e590169006e00c80050036540c83b8bcb00a209d45d28eaf1506331467a806101be54c2030c00123760eb4a4d88d315b657140ac4047ab8a035200dc019000a010402880e9003501063cc8ee5061a10da00ed1010732027200cc00500320074011402782720002011c37f171d007600c8005072a0064002803f000201040118241003a218407e802700ea2ffc149889f150235e45448a4f13ee1bd45e58bf5174a42bc5dc84b31d8a1cdc6fe8c9b059e0512020c0050032007444d803e804700040028019003a04e401f401d800a00641ca9077003200740838019113e2a0c67a8b77171e0bac4cc401d8002006400295390046065c01f800123760eb444f8a8319ea0072011c005004600fe0438b8e804701dc0004019a0ee008c00284430046006400280510063000417e8915036a552c1be873105360e14a4d830b2199)) (q (ReplayFast.packedGroup 3 0x3314222400d801609040018b771772003c44d8bcb0c460062005c001000e000c09c81c2800f00140038051000e00142219077001a004c02b800700160924798800f036a005414d82a5051e079a00ad5c727ce0732005c00b000e000c00780cd157a2ddc5918bcb1772303473b8a8315122a0467a8a4f0aa2571455e8bff102a301c0b48d5d0e7e13ea009c0012a8218ba006c007000a0144003800508860034007800300160334124806d20ee2f2c5fa8bb9181a188c73b931f15060df4ae28685147e01f4047400d801e1bd40058007000600145bb800d17960334221400d977239dc10985c30c462a0c5448a81147e) (ReplayFast.packedGroup 2 0x2200249338011000a001c1ca8007000a00fc00280070046001c001800b279201c41178f4b19d2109409d878b2c66003483b80012e0a0a4c44f8a83000e006a006c001272a46ec0ab950e80170004003800b001a08146da862101b6025c3b58473001e226c149889f1506)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h45 h52 h58 h59 h63 h64 h92 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3670,Z882,Z882⟩,⟨(R Z1560 u63 63),Z4158,(R Z1560 u63 63),(R Z1560 u63 63)⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z370 1),Z2900,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z3858,Z1031,Z1031⟩,Z1707,(R u125 Z2318 125)⟩,⟨⟨Z551,Z3300,Z551,Z551⟩,⟨Z1194,Z4030,Z1194,Z1194⟩,Z1833,Z2450⟩,⟨⟨(R u71 Z720 71),Z3473,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1383,Z4094,Z1383,Z1383⟩,(R u71 Z1997 71),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2804,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3722,Z919,Z919⟩,Z1582,Z2225⟩,⟨⟨Z434,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z434,Z434⟩,⟨(R u6 Z1073 6),Z3881,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2360⟩,⟨⟨(R Z578 u92 92),Z3317,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u57 Z1229 57),Z4046,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1851,Z2476⟩,⟨⟨Z760,Z3521,Z760,Z760⟩,⟨Z1433,Z4110,Z1433,Z1433⟩,Z2034,Z2684⟩⟩,⟨⟨⟨Z162,Z2837,Z162,Z162⟩,⟨Z951,Z3778,Z951,Z951⟩,Z1621,Z2241⟩,⟨⟨Z468,(R u125 (R u121 Z3143 121) 125),Z468,Z468⟩,⟨(R u7 Z1113 7),Z3949,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2380⟩,⟨⟨(R Z630 u69 69),Z3372,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),(R Z4062 u63 63),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u57 Z2502 57)⟩,⟨⟨Z792,Z3579,Z792,Z792⟩,⟨Z1492,Z4126,Z1492,Z1492⟩,Z2063,Z2700⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3823,Z981,Z981⟩,(R u1 Z1649 1),Z2263⟩,⟨⟨Z503,(R Z3210 u122 122),Z503,Z503⟩,⟨(R u71 Z1153 71),(R Z4014 u63 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2419⟩,⟨⟨(R u70 Z677 70),Z3417,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1346 u59 59),Z4078,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨Z852,Z3619,Z852,Z852⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,(R Z2141 u58 58),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3696,Z892,Z892⟩,⟨Z1564,Z4162,Z1564,Z1564⟩,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z383 1),Z2906,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3862,Z1043,Z1043⟩,Z1718,Z2341⟩,⟨⟨Z555,Z3304,Z555,Z555⟩,⟨Z1202,Z4034,Z1202,Z1202⟩,Z1837,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u71 Z2003 71),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2809,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3746,Z928,Z928⟩,Z1587,Z2229⟩,⟨⟨Z443,Z3095,Z443,Z443⟩,⟨(R u70 Z1086 70),Z3918,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2365⟩,⟨⟨Z592,Z3321,Z592,Z592⟩,⟨(R u57 Z1235 57),Z4050,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2480⟩,⟨⟨Z771,Z3550,Z771,Z771⟩,⟨(R Z1453 u61 61),(R Z4114 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2040,Z2688⟩⟩,⟨⟨⟨Z188,Z2841,Z188,Z188⟩,⟨Z957,Z3784,Z957,Z957⟩,Z1628,Z2251⟩,⟨⟨Z474,(R u125 (R u121 Z3150 121) 125),Z474,Z474⟩,⟨(R u7 Z1124 7),(R Z3962 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,Z2389⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z4066,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u1 Z802 1),Z3591,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R u57 Z2078 57),Z2712⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z2884 u52 52) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z998 u92 92),Z3828,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1661,Z2267⟩,⟨⟨Z510,Z3247,Z510,Z510⟩,⟨Z1163,Z4018,Z1163,Z1163⟩,Z1817,Z2429⟩,⟨⟨(R u7 Z688 7),Z3432,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z4082,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u7 Z1965 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z860,Z3635,Z860,Z860⟩,⟨Z1531,(R Z4146 u63 63),Z1531,Z1531⟩,Z2158,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3710,Z898,Z898⟩,⟨Z1569,(R Z4166 u63 63),Z1569,Z1569⟩,Z2214⟩,⟨⟨(R u65 Z399 65),Z2910,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3868,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1724,Z2346⟩,⟨⟨Z562,Z3308,Z562,Z562⟩,⟨Z1212,Z4038,Z1212,Z1212⟩,Z1841,Z2466⟩,⟨⟨Z735,Z3500,Z735,Z735⟩,⟨Z1391,Z4102,Z1391,Z1391⟩,Z2016,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3758,Z935,Z935⟩,Z1601,Z2233⟩,⟨⟨Z451,(R (R (R Z3102 u92 92) u122 122) u123 123),Z451,Z451⟩,⟨(R u70 Z1095 70),(R Z3922 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2369⟩,⟨⟨Z609,Z3331,Z609,Z609⟩,⟨Z1272,(R Z4054 u45 45),Z1272,Z1272⟩,Z1884,Z2485⟩,⟨⟨Z778,Z3568,Z778,Z778⟩,⟨Z1483,Z4118,Z1483,Z1483⟩,Z2048,Z2692⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2849,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3791,Z972,Z972⟩,(R Z1635 u92 92),Z2255⟩,⟨⟨Z481,(R (R (R Z3179 u58 58) u61 61) u64 64),Z481,Z481⟩,⟨(R u7 Z1130 7),(R Z3977 u63 63),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1789,Z2410⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4070,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u70 Z1935 70),Z2560⟩,⟨⟨(R u65 Z821 65),Z3610,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1509,(R Z4134 u45 45),Z1509,Z1509⟩,Z2119,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2889,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1002 u92 92),Z3832,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R (R Z1687 u105 105) u113 113),Z2271⟩,⟨⟨Z519,(R Z3262 u123 123),Z519,Z519⟩,⟨Z1174,Z4022,Z1174,Z1174⟩,(R Z1823 u52 52),Z2433⟩,⟨⟨(R u7 Z697 7),Z3437,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4086,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2613⟩,⟨⟨Z870,Z3652,Z870,Z870⟩,⟨Z1536,Z4150,Z1536,Z1536⟩,(R (R Z2166 u105 105) u122 122),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3716,Z905,Z905⟩,Z1573,(R Z2221 u123 123)⟩,⟨⟨Z424,(R u57 Z2928 57),Z424,Z424⟩,⟨(R u6 Z1063 6),Z3876,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2356⟩,⟨⟨(R Z574 u92 92),Z3312,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u57 Z1220 57),Z4042,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1847,Z2471⟩,⟨⟨Z749,Z3512,Z749,Z749⟩,⟨Z1395,Z4106,Z1395,Z1395⟩,Z2023,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3762,Z945,Z945⟩,(R Z1613 u64 64),Z2237⟩,⟨⟨Z459,(R u125 (R u121 Z3136 121) 125),Z459,Z459⟩,⟨(R u70 Z1102 70),Z3934,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2376⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨Z1280,Z4058,Z1280,Z1280⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨Z787,Z3574,Z787,Z787⟩,⟨Z1487,(R Z4122 u63 63),Z1487,Z1487⟩,Z2059,Z2696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2855,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u52 52),Z3806,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1639 u92 92),Z2259⟩,⟨⟨Z495,(R (R Z3183 u58 58) u61 61),Z495,Z495⟩,⟨(R u71 Z1146 71),(R Z3997 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2414⟩,⟨⟨(R u70 Z670 70),Z3401,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1324,Z4074,Z1324,Z1324⟩,(R u70 Z1944 70),(R Z2566 u58 58)⟩,⟨⟨Z845,Z3615,Z845,Z845⟩,⟨Z1518,(R Z4138 u45 45),Z1518,Z1518⟩,Z2128,Z2730⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z2895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z3839,Z1013,Z1013⟩,Z1698,Z2275⟩,⟨⟨Z525,Z3296,Z525,Z525⟩,⟨Z1184,Z4026,Z1184,Z1184⟩,Z1827,Z2437⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1379,Z4090,Z1379,Z1379⟩,(R u71 Z1988 71),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z875,Z3658,Z875,Z875⟩,⟨Z1545,Z4154,Z1545,Z1545⟩,Z2170,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3689,Z884,Z884⟩,⟨Z1561,Z4159,Z1561,Z1561⟩,Z2192⟩,⟨⟨(R u1 Z373 1),Z2901,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3859,Z1035,Z1035⟩,Z1710,(R Z2324 u105 105)⟩,⟨⟨Z552,Z3301,Z552,Z552⟩,⟨Z1196,(R Z4031 u63 63),Z1196,Z1196⟩,Z1834,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3477,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1384,Z4095,Z1384,Z1384⟩,(R u71 Z1999 71),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2805,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z3724,Z924,Z924⟩,Z1583,Z2226⟩,⟨⟨Z437,(R (R (R Z3075 u58 58) u59 59) u64 64),Z437,Z437⟩,⟨(R u6 Z1074 6),Z3907,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,Z2361⟩,⟨⟨(R Z579 u92 92),Z3318,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u57 Z1231 57),(R Z4047 u63 63),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,Z2477⟩,⟨⟨Z761,Z3524,Z761,Z761⟩,⟨(R Z1450 u61 61),Z4111,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2035,Z2685⟩⟩,⟨⟨⟨Z163,Z2838,Z163,Z163⟩,⟨Z952,Z3780,Z952,Z952⟩,Z1622,Z2242⟩,⟨⟨Z469,(R u125 (R u121 Z3144 121) 125),Z469,Z469⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2381⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1292 u58 58),Z4063,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3582,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,Z4127,Z1494,Z1494⟩,(R u57 Z2067 57),Z2704⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2862,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3825,Z984,Z984⟩,(R u1 Z1650 1),Z2264⟩,⟨⟨Z504,(R u125 Z3239 125),Z504,Z504⟩,⟨(R u71 Z1155 71),Z4015,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1804,Z2421⟩,⟨⟨(R u70 Z679 70),Z3424,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1347 u59 59),Z4079,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2586⟩,⟨⟨Z854,Z3620,Z854,Z854⟩,⟨Z1526,Z4143,Z1526,Z1526⟩,(R Z2143 u58 58),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3697,Z894,Z894⟩,⟨Z1565,Z4163,Z1565,Z1565⟩,Z2201⟩,⟨⟨(R u1 Z386 1),Z2907,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z3863,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,Z2342⟩,⟨⟨Z557,Z3305,Z557,Z557⟩,⟨Z1204,Z4035,Z1204,Z1204⟩,Z1838,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u71 Z2004 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2810,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3750,Z929,Z929⟩,Z1589,Z2230⟩,⟨⟨Z446,(R (R Z3099 u122 122) u123 123),Z446,Z446⟩,⟨(R u70 Z1089 70),Z3919,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2366⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3325,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1269,Z4051,Z1269,Z1269⟩,Z1880,Z2482⟩,⟨⟨Z772,Z3563,Z772,Z772⟩,⟨(R Z1475 u89 89),Z4115,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2042,Z2689⟩⟩,⟨⟨⟨Z189,Z2844,Z189,Z189⟩,⟨Z962,Z3786,Z962,Z962⟩,Z1629,Z2252⟩,⟨⟨Z477,(R u125 Z3155 125),Z477,Z477⟩,⟨(R u7 Z1126 7),Z3967,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,(R (R Z2406 u45 45) u63 63)⟩,⟨⟨(R u6 Z648 6),Z3380,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4067,Z1312,Z1312⟩,(R u6 Z1923 6),Z2547⟩,⟨⟨(R u1 Z804 1),Z3593,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1500,(R Z4131 u63 63),Z1500,Z1500⟩,(R u57 Z2080 57),Z2713⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z2885 u52 52) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z999 u92 92),Z3829,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u65 Z1670 65),Z2268⟩,⟨⟨Z512,(R u125 Z3251 125),Z512,Z512⟩,⟨Z1168,Z4019,Z1168,Z1168⟩,(R Z1820 u52 52),Z2430⟩,⟨⟨(R u7 Z691 7),Z3433,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4083,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u7 Z1967 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z863,Z3641,Z863,Z863⟩,⟨Z1532,Z4147,Z1532,Z1532⟩,Z2161,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3712,Z900,Z900⟩,⟨Z1570,(R Z4167 u63 63),Z1570,Z1570⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),Z2911,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3873,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,Z2348⟩,⟨⟨Z564,Z3309,Z564,Z564⟩,⟨Z1213,(R Z4039 u45 45),Z1213,Z1213⟩,Z1842,Z2467⟩,⟨⟨Z739,Z3505,Z739,Z739⟩,⟨Z1392,Z4103,Z1392,Z1392⟩,Z2017,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3759,Z937,Z937⟩,(R Z1609 u64 64),Z2234⟩,⟨⟨Z453,(R (R Z3103 u92 92) u123 123),Z453,Z453⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2371⟩,⟨⟨Z610,Z3333,Z610,Z610⟩,⟨Z1274,Z4055,Z1274,Z1274⟩,Z1886,Z2486⟩,⟨⟨Z781,Z3569,Z781,Z781⟩,⟨Z1484,Z4119,Z1484,Z1484⟩,Z2049,Z2693⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2850,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3792,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1636 u92 92),Z2256⟩,⟨⟨Z484,(R (R (R Z3180 u58 58) u61 61) u64 64),Z484,Z484⟩,⟨(R u71 Z1139 71),(R Z3978 u63 63),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,Z2411⟩,⟨⟨(R u70 Z661 70),Z3386,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4071,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3611,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1510,(R Z4135 u45 45),Z1510,Z1510⟩,Z2122,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2890,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1003 u92 92),Z3833,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1693,Z2272⟩,⟨⟨Z521,Z3291,Z521,Z521⟩,⟨Z1176,(R Z4023 u45 45),Z1176,Z1176⟩,(R Z1824 u52 52),Z2434⟩,⟨⟨(R u7 Z700 7),Z3439,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4087,Z1376,Z1376⟩,(R u7 Z1976 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z871,Z3653,Z871,Z871⟩,⟨Z1537,Z4151,Z1537,Z1537⟩,(R (R Z2167 u105 105) u122 122),Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3718,Z907,Z907⟩,Z1578,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z425,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z425,Z425⟩,⟨(R u6 Z1067 6),Z3877,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,Z2357⟩,⟨⟨Z575,Z3313,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4043,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1848,Z2472⟩,⟨⟨Z751,Z3514,Z751,Z751⟩,⟨Z1396,Z4107,Z1396,Z1396⟩,Z2025,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2834,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3763,Z947,Z947⟩,Z1615,Z2238⟩,⟨⟨Z460,(R u125 (R u121 Z3137 121) 125),Z460,Z460⟩,⟨(R u70 Z1103 70),Z3935,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2377⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨Z1281,Z4059,Z1281,Z1281⟩,(R Z1900 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z789,Z3575,Z789,Z789⟩,⟨Z1488,(R Z4123 u45 45),Z1488,Z1488⟩,Z2060,Z2697⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2856,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u52 52),Z3816,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,Z2260⟩,⟨⟨Z496,(R (R Z3184 u58 58) u64 64),Z496,Z496⟩,⟨(R u71 Z1148 71),(R Z3998 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2415⟩,⟨⟨(R u70 Z673 70),Z3410,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1339,Z4075,Z1339,Z1339⟩,(R u70 Z1946 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z846,Z3616,Z846,Z846⟩,⟨Z1519,(R (R Z4139 u45 45) u63 63),Z1519,Z1519⟩,Z2135,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z2896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,Z1701,(R u125 Z2305 125)⟩,⟨⟨Z526,Z3297,Z526,Z526⟩,⟨Z1186,Z4027,Z1186,Z1186⟩,Z1828,Z2439⟩,⟨⟨(R u7 Z706 7),Z3469,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1380,Z4091,Z1380,Z1380⟩,(R u71 Z1991 71),Z2626⟩,⟨⟨Z876,Z3660,Z876,Z876⟩,⟨Z1546,Z4155,Z1546,Z1546⟩,Z2172,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3690,Z886,Z886⟩,⟨Z1562,Z4160,Z1562,Z1562⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z377 1),Z2902,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3860,Z1037,Z1037⟩,Z1715,Z2329⟩,⟨⟨Z553,Z3302,Z553,Z553⟩,⟨Z1198,Z4032,Z1198,Z1198⟩,Z1835,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3483,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R u71 Z2000 71),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3742,Z925,Z925⟩,Z1584,Z2227⟩,⟨⟨Z440,(R (R (R Z3076 u52 52) u58 58) u59 59),Z440,Z440⟩,⟨(R u6 Z1076 6),Z3909,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,Z2362⟩,⟨⟨Z580,Z3319,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4048,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1874 u5 5) u45 45),Z2478⟩,⟨⟨Z763,Z3545,Z763,Z763⟩,⟨(R Z1451 u61 61),(R Z4112 u63 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2038,Z2686⟩⟩,⟨⟨⟨Z164,Z2839,Z164,Z164⟩,⟨Z954,Z3782,Z954,Z954⟩,Z1623,Z2243⟩,⟨⟨Z472,(R u125 (R u121 Z3148 121) 125),Z472,Z472⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2382⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z4064,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3585,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1496,Z4128,Z1496,Z1496⟩,(R u57 Z2072 57),Z2707⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z2880 u52 52) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3826,Z990,Z990⟩,(R u1 Z1655 1),Z2265⟩,⟨⟨Z506,(R u125 Z3240 125),Z506,Z506⟩,⟨(R u71 Z1156 71),Z4016,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2425⟩,⟨⟨Z682,Z3425,Z682,Z682⟩,⟨(R Z1348 u59 59),Z4080,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z856,Z3629,Z856,Z856⟩,⟨Z1529,Z4144,Z1529,Z1529⟩,Z2154,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3707,Z896,Z896⟩,⟨Z1566,(R Z4164 u63 63),Z1566,Z1566⟩,Z2203⟩,⟨⟨Z391,Z2908,Z391,Z391⟩,⟨(R Z1053 u69 69),Z3864,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2343⟩,⟨⟨Z558,Z3306,Z558,Z558⟩,⟨Z1207,Z4036,Z1207,Z1207⟩,Z1839,Z2464⟩,⟨⟨(R u71 Z730 71),Z3496,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,Z2005,Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2812,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3756,Z931,Z931⟩,Z1595,Z2231⟩,⟨⟨Z448,(R (R (R Z3100 u92 92) u122 122) u123 123),Z448,Z448⟩,⟨(R u70 Z1091 70),Z3920,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2367⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3327,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1270,Z4052,Z1270,Z1270⟩,Z1881,Z2483⟩,⟨⟨Z775,Z3564,Z775,Z775⟩,⟨Z1481,Z4116,Z1481,Z1481⟩,Z2043,Z2690⟩⟩,⟨⟨⟨Z190,Z2845,Z190,Z190⟩,⟨Z963,Z3787,Z963,Z963⟩,Z1633,Z2253⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨(R u7 Z1127 7),Z3973,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R (R Z2408 u45 45) u63 63)⟩,⟨⟨(R u6 Z650 6),Z3382,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z4068 u45 45),(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨(R u1 Z811 1),Z3596,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1502,(R Z4132 u45 45),Z1502,Z1502⟩,(R Z2086 u45 45),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2887,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3830,Z1000,Z1000⟩,(R u65 Z1673 65),Z2269⟩,⟨⟨Z513,(R u125 Z3252 125),Z513,Z513⟩,⟨Z1170,Z4020,Z1170,Z1170⟩,Z1821,Z2431⟩,⟨⟨(R u7 Z694 7),Z3434,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4084,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,(R u7 Z1968 7),(R Z2593 u122 122)⟩,⟨⟨Z866,Z3642,Z866,Z866⟩,⟨Z1534,Z4148,Z1534,Z1534⟩,(R (R Z2164 u105 105) u122 122),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3713,Z902,Z902⟩,Z1571,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2926 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z3874,Z1057,Z1057⟩,Z1727,(R Z2351 u45 45)⟩,⟨⟨Z566,Z3310,Z566,Z566⟩,⟨Z1214,Z4040,Z1214,Z1214⟩,Z1844,Z2468⟩,⟨⟨Z745,Z3509,Z745,Z745⟩,⟨Z1393,(R Z4104 u45 45),Z1393,Z1393⟩,Z2019,Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2830 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3760,Z939,Z939⟩,(R Z1610 u64 64),Z2235⟩,⟨⟨Z454,(R (R Z3104 u92 92) u122 122),Z454,Z454⟩,⟨(R u70 Z1099 70),Z3927,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2372⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨Z1275,Z4056,Z1275,Z1275⟩,Z1889,Z2487⟩,⟨⟨Z784,Z3570,Z784,Z784⟩,⟨Z1485,Z4120,Z1485,Z1485⟩,Z2051,Z2694⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2853,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u52 52),Z3801,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1637,Z2257⟩,⟨⟨Z490,(R (R (R Z3181 u58 58) u61 61) u64 64),Z490,Z490⟩,⟨(R u71 Z1142 71),Z3991,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,Z2412⟩,⟨⟨(R u70 Z664 70),Z3388,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4072,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u70 Z1940 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z830 65),Z3613,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1512,(R Z4136 u45 45),Z1512,Z1512⟩,Z2124,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z2892,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3835,Z1004,Z1004⟩,Z1695,Z2273⟩,⟨⟨Z522,Z3294,Z522,Z522⟩,⟨Z1178,Z4024,Z1178,Z1178⟩,(R Z1825 u52 52),Z2435⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4088,Z1377,Z1377⟩,(R u7 Z1977 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z872,Z3654,Z872,Z872⟩,⟨Z1539,(R Z4152 u63 63),Z1539,Z1539⟩,(R (R Z2168 u105 105) u122 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3719,Z913,Z913⟩,Z1579,Z2223⟩,⟨⟨Z431,Z3052,Z431,Z431⟩,⟨(R u6 Z1069 6),Z3878,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2358⟩,⟨⟨(R Z576 u92 92),Z3314,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u57 Z1225 57),Z4044,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1849,Z2473⟩,⟨⟨Z755,Z3515,Z755,Z755⟩,⟨Z1428,Z4108,Z1428,Z1428⟩,Z2028,Z2682⟩⟩,⟨⟨⟨Z141,Z2835,Z141,Z141⟩,⟨Z949,Z3775,Z949,Z949⟩,Z1616,Z2239⟩,⟨⟨Z463,(R u125 (R u121 Z3138 121) 125),Z463,Z463⟩,⟨Z1105,(R Z3937 u63 63),Z1105,Z1105⟩,Z1772,Z2378⟩,⟨⟨(R Z627 u69 69),Z3351,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z4060,Z1283,Z1283⟩,(R Z1901 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z790,Z3577,Z790,Z790⟩,⟨Z1490,Z4124,Z1490,Z1490⟩,Z2061,Z2698⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2857,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3817,Z978,Z978⟩,(R u1 Z1644 1),Z2261⟩,⟨⟨Z500,(R u125 Z3186 125),Z500,Z500⟩,⟨(R u71 Z1150 71),Z4003,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2416⟩,⟨⟨(R u70 Z674 70),Z3412,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1344 u59 59),(R Z4076 u63 63),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨Z847,Z3617,Z847,Z847⟩,⟨Z1520,Z4140,Z1520,Z1520⟩,(R Z2138 u58 58),Z2753⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z2897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,(R u125 Z2310 125)⟩,⟨⟨Z527,Z3298,Z527,Z527⟩,⟨Z1187,Z4028,Z1187,Z1187⟩,Z1830,Z2440⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1381,Z4092,Z1381,Z1381⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨Z878,Z3661,Z878,Z878⟩,⟨(R Z1558 u63 63),Z4156,(R Z1558 u63 63),(R Z1558 u63 63)⟩,Z2185,Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2785,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3691,Z889,Z889⟩,⟨Z1563,(R Z4161 u63 63),Z1563,Z1563⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z379 1),Z2904,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3861,Z1041,Z1041⟩,Z1716,Z2340⟩,⟨⟨Z554,Z3303,Z554,Z554⟩,⟨Z1200,Z4033,Z1200,Z1200⟩,Z1836,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3488,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u71 Z2002 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2807,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3743,Z926,Z926⟩,Z1586,Z2228⟩,⟨⟨Z442,(R (R (R Z3078 u52 52) u58 58) u64 64),Z442,Z442⟩,⟨(R u6 Z1077 6),Z3917,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,Z2363⟩,⟨⟨Z583,Z3320,Z583,Z583⟩,⟨(R u57 Z1234 57),Z4049,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1876 u5 5) u45 45),Z2479⟩,⟨⟨Z766,Z3546,Z766,Z766⟩,⟨(R Z1452 u61 61),Z4113,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2039,Z2687⟩⟩,⟨⟨⟨Z187,Z2840,Z187,Z187⟩,⟨Z956,Z3783,Z956,Z956⟩,Z1627,Z2250⟩,⟨⟨Z473,(R u125 (R u121 Z3149 121) 125),Z473,Z473⟩,⟨(R u7 Z1120 7),(R Z3961 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2387⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),Z4065,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z800 1),Z3589,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1497,Z4129,Z1497,Z1497⟩,(R u57 Z2074 57),Z2710⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z2881 u52 52) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3827,Z993,Z993⟩,(R u1 Z1656 1),Z2266⟩,⟨⟨Z507,(R u125 Z3241 125),Z507,Z507⟩,⟨Z1158,Z4017,Z1158,Z1158⟩,Z1812,Z2427⟩,⟨⟨Z686,Z3427,Z686,Z686⟩,⟨Z1365,(R Z4081 u45 45),Z1365,Z1365⟩,Z1958,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z858,Z3632,Z858,Z858⟩,⟨Z1530,Z4145,Z1530,Z1530⟩,Z2156,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3708,Z897,Z897⟩,⟨Z1567,Z4165,Z1567,Z1567⟩,Z2205⟩,⟨⟨(R u65 Z396 65),Z2909,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z3866,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2345⟩,⟨⟨Z560,Z3307,Z560,Z560⟩,⟨Z1210,Z4037,Z1210,Z1210⟩,Z1840,Z2465⟩,⟨⟨(R u71 Z732 71),Z3498,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1390,(R Z4101 u63 63),Z1390,Z1390⟩,Z2011,Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2813,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z3757,Z933,Z933⟩,Z1598,Z2232⟩,⟨⟨Z450,(R (R (R Z3101 u92 92) u122 122) u123 123),Z450,Z450⟩,⟨(R u70 Z1093 70),(R Z3921 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2368⟩,⟨⟨Z607,Z3328,Z607,Z607⟩,⟨Z1271,Z4053,Z1271,Z1271⟩,Z1883,Z2484⟩,⟨⟨Z777,Z3566,Z777,Z777⟩,⟨Z1482,Z4117,Z1482,Z1482⟩,Z2045,Z2691⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2847,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z965,Z3789,Z965,Z965⟩,(R Z1634 u92 92),Z2254⟩,⟨⟨Z480,Z3178,Z480,Z480⟩,⟨(R u7 Z1129 7),Z3974,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,Z2409⟩,⟨⟨(R u6 Z651 6),Z3384,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4069,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R u6 Z1925 6),Z2551⟩,⟨⟨Z814,Z3602,Z814,Z814⟩,⟨Z1508,(R Z4133 u45 45),Z1508,Z1508⟩,Z2117,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2888,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1001 u92 92),Z3831,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1679 65),Z2270⟩,⟨⟨Z516,(R u125 Z3253 125),Z516,Z516⟩,⟨Z1172,Z4021,Z1172,Z1172⟩,(R Z1822 u52 52),Z2432⟩,⟨⟨(R u7 Z695 7),Z3436,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1373 u92 92) u123 123),Z4085,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u7 Z1971 7),Z2594⟩,⟨⟨Z868,Z3644,Z868,Z868⟩,⟨Z1535,Z4149,Z1535,Z1535⟩,(R Z2165 u105 105),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2796,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3715,Z903,Z903⟩,Z1572,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z421,(R u57 Z2927 57),Z421,Z421⟩,⟨(R u6 Z1060 6),Z3875,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,(R Z2353 u45 45)⟩,⟨⟨Z568,Z3311,Z568,Z568⟩,⟨Z1215,Z4041,Z1215,Z1215⟩,Z1846,Z2470⟩,⟨⟨Z746,Z3510,Z746,Z746⟩,⟨Z1394,Z4105,Z1394,Z1394⟩,Z2022,Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2832 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3761,Z942,Z942⟩,(R Z1612 u64 64),Z2236⟩,⟨⟨Z457,(R u125 (R u121 Z3132 121) 125),Z457,Z457⟩,⟨(R u70 Z1100 70),Z3933,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2374⟩,⟨⟨Z613,Z3337,Z613,Z613⟩,⟨Z1277,Z4057,Z1277,Z1277⟩,Z1890,(R u57 Z2490 57)⟩,⟨⟨Z786,Z3572,Z786,Z786⟩,⟨Z1486,Z4121,Z1486,Z1486⟩,Z2054,Z2695⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u52 52),Z3803,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1638 u92 92),Z2258⟩,⟨⟨Z493,(R (R Z3182 u61 61) u64 64),Z493,Z493⟩,⟨(R u71 Z1144 71),Z3995,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2413⟩,⟨⟨(R u70 Z667 70),Z3390,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4073,Z1322,Z1322⟩,(R u70 Z1941 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3614,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1513,(R Z4137 u45 45),Z1513,Z1513⟩,Z2126,Z2729⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z2893,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,Z3837,Z1009,Z1009⟩,Z1696,Z2274⟩,⟨⟨Z524,Z3295,Z524,Z524⟩,⟨Z1181,Z4025,Z1181,Z1181⟩,Z1826,Z2436⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1378,(R Z4089 u63 63),Z1378,Z1378⟩,(R u7 Z1978 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z873,Z3656,Z873,Z873⟩,⟨Z1540,Z4153,Z1540,Z1540⟩,(R Z2169 u122 122),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2803,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3721,Z916,Z916⟩,Z1581,Z2224⟩,⟨⟨Z433,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3879,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1741,Z2359⟩,⟨⟨(R Z577 u92 92),Z3316,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u57 Z1226 57),Z4045,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1850,Z2474⟩,⟨⟨Z758,Z3517,Z758,Z758⟩,⟨Z1430,Z4109,Z1430,Z1430⟩,Z2033,Z2683⟩⟩,⟨⟨⟨Z161,Z2836,Z161,Z161⟩,⟨Z950,Z3776,Z950,Z950⟩,Z1617,Z2240⟩,⟨⟨Z466,(R u125 (R u121 Z3142 121) 125),Z466,Z466⟩,⟨Z1110,(R Z3938 u63 63),Z1110,Z1110⟩,Z1773,Z2379⟩,⟨⟨(R Z628 u69 69),Z3352,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z4061,Z1286,Z1286⟩,(R Z1902 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z791,Z3578,Z791,Z791⟩,⟨Z1491,Z4125,Z1491,Z1491⟩,Z2062,Z2699⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2858,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z3818,Z980,Z980⟩,(R u1 Z1647 1),Z2262⟩,⟨⟨Z501,(R u125 Z3187 125),Z501,Z501⟩,⟨(R u71 Z1152 71),(R Z4013 u63 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1801,Z2418⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1345 u59 59),Z4077,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2580⟩,⟨⟨Z849,Z3618,Z849,Z849⟩,⟨Z1522,Z4141,Z1522,Z1522⟩,(R Z2140 u58 58),Z2754⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z2899,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,(R u125 Z2316 125)⟩,⟨⟨Z550,Z3299,Z550,Z550⟩,⟨Z1191,Z4029,Z1191,Z1191⟩,Z1831,Z2446⟩,⟨⟨(R u71 Z717 71),Z3472,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1382,(R Z4093 u45 45),Z1382,Z1382⟩,(R u71 Z1994 71),Z2630⟩,⟨⟨Z880,Z3663,Z880,Z880⟩,⟨(R Z1559 u63 63),(R Z4157 u63 63),(R Z1559 u63 63),(R Z1559 u63 63)⟩,Z2188,Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
