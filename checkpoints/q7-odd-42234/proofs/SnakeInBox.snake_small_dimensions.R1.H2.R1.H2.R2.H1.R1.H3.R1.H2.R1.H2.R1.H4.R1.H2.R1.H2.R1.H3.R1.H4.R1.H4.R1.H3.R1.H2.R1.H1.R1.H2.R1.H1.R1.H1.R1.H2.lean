import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 131407411765419) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 3244363) (lf 12013854883) (lf 12013854883)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360)) (node (node (lf 1433735) (lf 62129856946225) (lf 1433735) (lf 1433735)) (node (lf 101716705222823) (lf 3187075) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211743) (lf 136904298930389)) (node (node (lf 118208171532435) (lf 16980582641) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719403) (lf 13422878792) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 125909316706469))) (node (node (node (lf 73733) (lf 68726792478765) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3440987) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102816351084699) (lf 136352864600136) (lf 102816351084699) (lf 102816351084699)) (lf 119311307415701)) (node (node (lf 1543675923) (lf 16175177905) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 11275378728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 1558297154291458074)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16040452263) (lf 16107233392) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 15101321423)) (node (node (lf 4228128799) (lf 3244331) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552530070) (lf 125355600674856) (lf 855785096552530070) (lf 855785096552530070)) (lf 6241755205) (lf 62129454243941))) (node (node (node (lf 1122313) (lf 139104127639757) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (node (lf 35738221977645) (lf 131955757547606) (lf 35738221977645) (lf 35738221977645)) (lf 122060220711062)) (node (node (lf 46732801122323) (lf 16712016089) (lf 46732801122323) (lf 46732801122323)) (node (lf 102815948431523) (lf 14630821978) (lf 102815948431523) (lf 102815948431523)) (lf 12953460897) (lf 68725987057755)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849705) (lf 12886089792) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 53332555735073)) (node (node (lf 12819095703) (lf 3424567) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 128654940913716) (lf 35737953542169) (lf 35737953542169)) (lf 5436465227) (lf 66528037642281))) (node (node (node (lf 1286277) (lf 62129856929839) (lf 1286277) (lf 1286277)) (node (lf 819750800901554310) (lf 3342703) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 139100906021021) (lf 15301656676) (lf 139100906021021) (lf 139100906021021)) (lf 66526426865689)) (node (node (lf 117110136348821) (lf 139104060407996) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009381) (lf 1187847) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 6863008549520194945170) (lf 15704662122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262138234951729288) (lf 15369789603)) (node (node (lf 106113677893785) (lf 3391811) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 138550679928886) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 1117020815994978472)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071986469458493610) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3440973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1414164371881812010) (lf 128655746220096) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609772716176)) (node (node (lf 1695919) (lf 62129454063665) (lf 1695919) (lf 1695919)) (node (lf 128104447402121) (lf 3416479) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372719) (lf 136903762026649)) (node (node (lf 7895918115861830975622) (lf 16711950529) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243499) (lf 14362402902) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 10537361557) (lf 3326245) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 131951596797976) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 130307497435301))) (node (node (node (lf 1122437) (lf 68727060930637) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (node (lf 846779546229620890) (lf 123159530176596) (lf 846779546229620890) (lf 846779546229620890)) (lf 118761551593620)) (node (node (lf 10403094675) (lf 1859763) (lf 10403094675) (lf 10403094675)) (node (lf 58827026571307) (lf 12214902838) (lf 58827026571307) (lf 58827026571307)) (lf 35738222010401) (lf 122610379350171)) (node (node (lf 119307280507029) (lf 3383707) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688749) (lf 16912539772) (lf 62125695688749) (lf 62125695688749)) (lf 963883583378350214) (lf 122610245099679)) (node (node (lf 6375596059) (lf 3440941) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 66528037642343))) (node (node (node (lf 79791760605864921497911300) (lf 132507057823917) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 3424615) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723839311901) (lf 125358956118106) (lf 68723839311901) (lf 68723839311901)) (lf 66526426882133)) (node (node (lf 46732801187861) (lf 136904768684216) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 15301910628) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084346957107568115856) (lf 14228267092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (node (lf 66524279119897) (lf 102266795671606) (lf 66524279119897) (lf 66524279119897)) (lf 6375989323) (lf 132506789388489))) (node (node (node (lf 1679517) (lf 61030076833839) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 3457393) (lf 26940786647049) (lf 26940786647049)) (node (lf 139100905971869) (lf 138553766936676) (lf 139100905971869) (lf 139100905971869)) (lf 66526426767385)) (node (node (lf 7822230220957683957892) (lf 16040845503) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686315) (lf 10201653272) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 139103053766861)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 16644186232) (lf 33538661720085) (lf 33538661720085)) (lf 50033081294923) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3227973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184565) (lf 117660227125306) (lf 136902151184565) (lf 136902151184565)) (lf 53331750412361) (lf 1630363545496281162)))) (node (node (node (node (lf 1204359) (lf 62129722712165) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 3375445) (lf 29140078338083) (lf 29140078338083)) (node (lf 105016045559987) (lf 116561655005256) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293)) (node (node (lf 270353) (lf 13577312605488242360368) (lf 270353) (lf 270353)) (node (lf 128104447385737) (lf 3539325) (lf 128104447385737) (lf 128104447385737)) (lf 12953575583) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 15033491552) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 52232909938719)) (node (node (lf 12684894365) (lf 3375401) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091763) (lf 100066832859176) (lf 105015777091763) (lf 105015777091763)) (lf 1053962173398212802) (lf 1062975421309026468))) (node (node (node (lf 73735) (lf 110016382146554406048989228) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 3473761) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (lf 122610110881991)) (node (node (lf 12013756563) (lf 991287) (lf 12013756563) (lf 12013756563)) (node (lf 58827026554915) (lf 12885991488) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238779502624) (lf 999920078253801626)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695672361) (lf 11275477032) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 14967038111)) (node (node (lf 86441664369572614550798358) (lf 3309873) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136309) (lf 105565196386356) (lf 66524279136309) (lf 66524279136309)) (lf 14027432133) (lf 57731273269289))) (node (node (node (lf 7379454313395251101828) (lf 9298240007368016167084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 3391851) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 95509714816837451367415836) (lf 136354072559706) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 53332287348761)) (node (node (lf 99516071190675) (lf 208915598770236) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 15704563818) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 68725987057749)) (node (node (lf 10404368998033204142098) (lf 3326229) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550840499) (lf 14630920282) (lf 12550840499) (lf 12550840499)) (lf 128107132035269) (lf 15101321433)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279021593) (lf 117659958689846) (lf 66524279021593) (lf 66524279021593)) (lf 14027448523) (lf 128108474212521))) (node (node (node (lf 385041) (lf 132507192090799) (lf 385041) (lf 385041)) (node (lf 89464347790445215167578120) (lf 3162487) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9298023808194401632412) (lf 16912449638) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441764505)) (node (node (lf 84023517546408279781031942) (lf 2072801) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686309) (lf 12080701492) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 123709890928797)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 1387141674136010772) (lf 98966247473176) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 58829979639883) (lf 1603340847951945764)) (node (node (lf 2617548835) (lf 3375433) (lf 2617548835) (lf 2617548835)) (node (lf 106115288604825) (lf 12483084346) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 131407546245347)))) (node (node (node (node (lf 1597587) (lf 68726792478821) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3490133) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399583387) (lf 125357748158536) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545656852)) (node (node (lf 1319057) (lf 16175194321) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 1187845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 52233044189259)) (node (node (lf 84628054144109948558278664) (lf 3293443) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11745452199) (lf 1106022) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 14832607389) (lf 3506473) (lf 14832607389) (lf 14832607389)) (node (lf 105015642841239) (lf 116559507521576) (lf 105015642841239) (lf 105015642841239)) (lf 7315497035) (lf 7449927719))) (node (node (node (lf 1122439) (lf 132507057873069) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 3375461) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (lf 122060287959238)) (node (node (lf 29138736029715) (lf 1684412238180040758) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736874783114616866) (lf 14228168788) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575609) (lf 122060489179290)) (node (node (lf 7969714099905612644488) (lf 3293453) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 12215001142) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874249) (lf 53332690018385)) (node (node (lf 14966595743) (lf 3473717) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 119858847760436) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 66527500738633))) (node (node (node (lf 9887797121271134814212) (lf 9298240007367613317292) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 3539307) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399665325) (lf 128657893703776) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769429)) (node (node (lf 117110136283283) (lf 1711436585126035516) (lf 117110136283283) (lf 117110136283283)) (node (lf 3020251173) (lf 16644087928) (lf 3020251173) (lf 3020251173)) (lf 1017924579749298371) (lf 68725718556749)) (node (node (lf 102814874558611) (lf 3408153) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388643) (lf 15302008932) (lf 12282388643) (lf 12282388643)) (lf 128106595131529) (lf 15101272225)) (node (node (lf 87045020344130017658339344) (lf 3473729) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614297269) (lf 12214648886) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 136904835670185))) (node (node (node (lf 1302673) (lf 16040943791) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244535) (lf 136355548954736) (lf 35738356244535) (lf 35738356244535)) (lf 136903762043081)) (node (node (lf 100615985504407) (lf 2040001) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218149) (lf 12483354682) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 2214830101) (lf 3359011) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 109961363914776) (lf 99517816152213) (lf 99517816152213)) (lf 120410416455883) (lf 130307766132963)) (node (node (lf 11476967587) (lf 3490121) (lf 11476967587) (lf 11476967587)) (node (lf 7084382990303170461848) (lf 138550948364346) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 101553901283135817486237712) (lf 130307900334251))))) (node (node (node (node (node (lf 548871) (lf 129207851638955) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 3293515) (lf 15235080355) (lf 15235080355)) (node (lf 34638710399019) (lf 123158187999296) (lf 34638710399019) (lf 34638710399019)) (lf 8855378520966094717072)) (node (node (lf 1695879) (lf 62129856716849) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 3219847) (lf 97318121824393) (lf 97318121824393)) (lf 11732412989545260630046) (lf 123709622493337)) (node (node (lf 118209782145171) (lf 16980582625) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 14227767303) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 1826911)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 125354526933016) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 130307766132933))) (node (node (node (lf 172037) (lf 68727060930661) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 3490139) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295844221098) (lf 138551887888456) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330671253)) (node (node (lf 1812111379) (lf 16175145169) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 12080021509) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 12765570287955624935450)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 16643981319) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 15101321375)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 828762948696850582) (lf 11275124776) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315497029) (lf 66527500755045))) (node (node (node (lf 40134926082057) (lf 139104127639725) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 3539301) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738221977629) (lf 136353804124246) (lf 35738221977629) (lf 35738221977629)) (lf 1777753)) (node (node (lf 29139004497941) (lf 16712016057) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204227498147) (lf 15033171973) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 13422362641) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 53332287299617)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023605) (lf 131953475846196) (lf 66524816023605) (lf 66524816023605)) (lf 6376005711) (lf 62129453998121))) (node (node (node (lf 1417349) (lf 62129856897103) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 3375473) (lf 1384489) (lf 1384489)) (node (lf 106115557138605) (lf 128658162139236) (lf 106115557138605) (lf 106115557138605)) (lf 66526963769417)) (node (node (lf 6641530511650192507012) (lf 1958111) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315234853) (lf 1105937) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 121510733455565)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 16107044881) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 15772442819)) (node (node (lf 123708011454617) (lf 3457347) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297257) (lf 105565599039546) (lf 136901614297257) (lf 136901614297257)) (lf 8781650092566125297862) (lf 1117024664621220008)))) (node (node (node (node (lf 1204357) (lf 1062978719843958954) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (node (lf 1414164371881811994) (lf 131954281152576) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1744981)) (node (node (lf 927837191354318982) (lf 13577312605488510992464) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222821) (lf 3441021) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372703) (lf 136904298930377)) (node (node (lf 7896026202252887867526) (lf 1135043461647171776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468971) (lf 14630469639) (lf 7449468971) (lf 7449468971)) (lf 8412670170696942895236) (lf 53332690001999)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 136349643374616) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 1062977070778040516))) (node (node (node (lf 1220741) (lf 68727060930605) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (node (lf 855786745484361882) (lf 125358553464916) (lf 855786745484361882) (lf 855786745484361882)) (lf 120960574849172)) (node (node (lf 12013707411) (lf 1851570) (lf 12013707411) (lf 12013707411)) (node (lf 32438613270563) (lf 12482723845) (lf 32438613270563) (lf 32438613270563)) (lf 35737953509409) (lf 121510733373595)) (node (node (lf 119307280507017) (lf 3178761) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416622121) (lf 10200743953) (lf 35737416622121) (lf 35737416622121)) (lf 963883583311200390) (lf 14967070927)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (lf 13758980293) (lf 62129454243913))) (node (node (node (lf 110512261243017) (lf 139104127590605) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 3457383) (lf 56628003266595) (lf 56628003266595)) (node (lf 68723570810925) (lf 14630568026) (lf 68723570810925) (lf 68723570810925)) (lf 48934106603545)) (node (node (lf 83417800140907063963435012) (lf 2072701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129205167055019) (lf 835589) (lf 129205167055019) (lf 129205167055019)) (lf 1450199766641705027) (lf 68725718605901)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497320592) (lf 14362001425) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906183) (lf 12986944728738332016672)) (node (node (lf 35736342749209) (lf 3277117) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953443865) (lf 105565330604086) (lf 35737953443865) (lf 35737953443865)) (lf 7449731147) (lf 132506789388457))) (node (node (node (lf 1679533) (lf 13503516619794991923246) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 3482023) (lf 57727649128485) (lf 57727649128485)) (node (lf 7084401006900703232156) (lf 15704342630) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123709622509781)) (node (node (lf 1237015) (lf 15973728446) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 11274616839) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 139103053766813)) (node (node (lf 981886983952629915) (lf 3391773) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1387141674337476644) (lf 16912449553) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 50032947060803) (lf 59930430971973)) (node (node (lf 8265006124671624741008) (lf 3342661) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 101716973658265) (lf 119859250413626) (lf 101716973658265) (lf 101716973658265)) (lf 62127843434569) (lf 1630363545496281130)))) (node (node (node (node (lf 1335431) (lf 68727060930667) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 3391829) (lf 55528357404707) (lf 55528357404707)) (node (lf 105016045559979) (lf 117661166649416) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456747122756)) (node (node (lf 401425) (lf 13577312604388730732592) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 3383707) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 9150593986187843141784)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 15301640199) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 12913148743045081579550)) (node (node (lf 14832378013) (lf 3408169) (lf 14832378013) (lf 14832378013)) (node (lf 101717107957927) (lf 102265856147496) (lf 101717107957927) (lf 101717107957927)) (lf 1679437) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 110016824868412175078228012) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 3490145) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (lf 122610110881943)) (node (node (lf 801725406134829203) (lf 843863) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 58827831894059) (lf 13422362629) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 122060556427418)) (node (node (lf 119307280490633) (lf 3195149) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446957) (lf 12080021521) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874309) (lf 8265145767599913156766)) (node (node (lf 10805829787) (lf 3375413) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558569) (lf 109963242962996) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 66528037642341))) (node (node (node (lf 237585) (lf 8855504637150434525356) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 3441003) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557187765) (lf 138553095848026) (lf 106115557187765) (lf 106115557187765)) (lf 66526426882121)) (node (node (lf 117108257235091) (lf 208915598639164) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064422562) (lf 16107044869) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 87421711769747) (lf 3162391) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170915) (lf 15033171985) (lf 12148170915) (lf 12148170915)) (lf 114912455598217) (lf 15101321425)) (node (node (lf 53328528777241) (lf 3375425) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719541) (lf 119858981978166) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 136905372803273))) (node (node (node (lf 647185) (lf 16175194319) (lf 647185) (lf 647185)) (node (lf 89464347826474012186542088) (lf 3252619) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298010295745849426076) (lf 131957099724906) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622509769)) (node (node (lf 87421443301523) (lf 2072769) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685025453) (lf 12214255623) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 2214830107) (lf 3359007) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 100065759117336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979607107) (lf 1603338648727093284)) (node (node (lf 2885984291) (lf 3408201) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184553) (lf 128655343566906) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 59930565189709) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3539285) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911276715) (lf 13422608456) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429617172)) (node (node (lf 1450129) (lf 16175194289) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 1089553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 52233044189211)) (node (node (lf 84628054252200188107210772) (lf 3326211) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226795) (lf 15704342535) (lf 12819226795) (lf 12819226795)) (lf 98531217821735768159698950) (lf 123710025162959)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (lf 5436448837) (lf 61029808136231))) (node (node (node (lf 1237127) (lf 139104127639781) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 3391845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (lf 122060287959190)) (node (node (lf 46730922074131) (lf 2039929) (lf 46730922074131) (lf 46730922074131)) (node (lf 96218878664867) (lf 14362001413) (lf 96218878664867) (lf 96218878664867)) (lf 12953575601) (lf 1810525)) (node (node (lf 7969822190145161576596) (lf 3326221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524526761) (lf 12482723857) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 53332690018337)) (node (node (lf 10671579287) (lf 3506485) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 66527500738601))) (node (node (node (lf 1286289) (lf 1957999) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 3309933) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665309) (lf 131956428636256) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332377)) (node (node (lf 99516339658901) (lf 16980484317) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234859) (lf 16912449541) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725718556701)) (node (node (lf 120407060603027) (lf 3424537) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388627) (lf 835601) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 87046200935750735069642768) (lf 3506497) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288719529) (lf 128655075131446) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 1117024664621449416))) (node (node (node (lf 1433745) (lf 1080995317913600174) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 3473785) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356244527) (lf 138554572243056) (lf 35738356244527) (lf 35738356244527)) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 1974497) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906349229) (lf 12885426183) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 129206509478091) (lf 128108474425541)) (node (node (lf 12013838499) (lf 3539273) (lf 12013838499) (lf 12013838499)) (node (lf 9150449853405433594024) (lf 109964048269376) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 130307900137643))))) (node (node (node (node (node (lf 548883) (lf 1071986469458690250) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 3342667) (lf 12013887651) (lf 12013887651)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906966672)) (node (node (lf 1433759) (lf 62129722695761) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 3375485) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405495) (lf 136903762026697)) (node (node (lf 118209782210711) (lf 16980582593) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 14228185172) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571348) (lf 10201382936) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 130307766132901))) (node (node (node (lf 303109) (lf 62129722662989) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3539291) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844221082) (lf 117661971955796) (lf 855787295844221082) (lf 855787295844221082)) (lf 120960776315076)) (node (node (lf 1812127763) (lf 16175145137) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 12080685108) (lf 1400875) (lf 1400875)) (lf 35738356228145) (lf 1558296054712582170)) (node (node (lf 84122774184073) (lf 3514795) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 16644104312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 927851487757353094) (lf 122610245099727)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 128654135607336) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315628109) (lf 57731273498697))) (node (node (node (lf 79790579942186610048679940) (lf 139104396091621) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 3359079) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311925) (lf 138552827412566) (lf 68723839311925) (lf 68723839311925)) (lf 53332287348821)) (node (node (lf 46731190542357) (lf 16711884985) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167038635) (lf 15033475168) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 51133398294605)) (node (node (lf 32437673631771) (lf 3293455) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833321) (lf 13422960712) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 12986944728738600517712)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 136351522422836) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 66527500509225))) (node (node (node (lf 1679493) (lf 62129856897071) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 3408241) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557138589) (lf 131956697071716) (lf 106115557138589) (lf 106115557138589)) (lf 53332287234073)) (node (node (lf 7822122132367603810436) (lf 1958079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315365933) (lf 1187975) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 16107315312) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443753096) (lf 15772442787)) (node (node (lf 7084274890716363292816) (lf 3490115) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614297241) (lf 109963645616186) (lf 136901614297241) (lf 136901614297241)) (lf 1712209) (lf 1925227)))) (node (node (node (node (lf 1335429) (lf 1071985919098699946) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (node (lf 1414163272302936090) (lf 136352327729216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 51133264076821)) (node (node (lf 1187857) (lf 13577312605488510992432) (lf 1187857) (lf 1187857)) (node (lf 101716168319113) (lf 3473789) (lf 101716168319113) (lf 101716168319113)) (lf 12953575607) (lf 136904298930329)) (node (node (lf 7896026205551489900678) (lf 3162371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243495) (lf 14630838362) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 53332690001951)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 1062977070778040484))) (node (node (node (lf 1351813) (lf 68726792429645) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (node (lf 1548349) (lf 14227914836) (lf 1548349) (lf 1548349)) (lf 990910679573102740)) (node (node (lf 10403111059) (lf 991335) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 122610245001371)) (node (node (lf 119309428007063) (lf 3211529) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446959) (lf 10201735192) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 14967070879)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (lf 14832738507) (lf 62129454243881))) (node (node (node (lf 6198790635083801870468) (lf 139104127590573) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 3539303) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723570810909) (lf 128657491050586) (lf 68723570810909) (lf 68723570810909)) (lf 53332287348809)) (node (node (lf 83418980732527781374738436) (lf 68726792364093) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129205167022243) (lf 1089638) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497287824) (lf 14362484822) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147913) (lf 12986944727638820388896)) (node (node (lf 53328528793625) (lf 3277119) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023593) (lf 109963377180726) (lf 66524816023593) (lf 66524816023593)) (lf 6375989319) (lf 136904835899593))) (node (node (node (lf 918828892453732484) (lf 16175194347) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128457) (lf 3506545) (lf 57727649128457) (lf 57727649128457)) (node (lf 9298023808194401697964) (lf 16107044966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 119311441764553)) (node (node (lf 47830836387863) (lf 2072825) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 11275395112) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 123709890928845)) (node (node (lf 981886983818403986) (lf 3440925) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387141674337476628) (lf 16912621692) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 8265006124671490523280) (lf 3162439) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614280873) (lf 123157785346106) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192783) (lf 1630362445917274154)))) (node (node (node (node (lf 1597575) (lf 62129722712141) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3424597) (lf 55528894275619) (lf 55528894275619)) (node (lf 105016045559963) (lf 119860189937736) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456747122708)) (node (node (lf 663569) (lf 16175194349) (lf 663569) (lf 663569)) (node (lf 128104984289417) (lf 1105925) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309471) (lf 9150593986187708924056)) (node (node (lf 31338296188937) (lf 3227907) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819243183) (lf 15301927012) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 12684861589) (lf 3424553) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957911) (lf 105564391079976) (lf 101717107957911) (lf 101717107957911)) (lf 5436448843) (lf 7449944167))) (node (node (node (lf 319495) (lf 132507057873125) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 3514795) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (lf 119311441649815)) (node (node (lf 1220629) (lf 843831) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 13422862408) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 999920078253801626)) (node (node (lf 119307817394313) (lf 3244301) (lf 119307817394313) (lf 119307817394313)) (node (lf 62126769446953) (lf 12080783412) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 1843297)) (node (node (lf 10805829783) (lf 3391797) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558553) (lf 116560312827956) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 62129454227529))) (node (node (node (lf 368657) (lf 9298240007368015970476) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3457387) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557187757) (lf 125359358771296) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882073)) (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417261) (lf 16107217008) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 15033573472) (lf 12148170899) (lf 12148170899)) (lf 128107668906181) (lf 15101305049)) (node (node (lf 53330676293661) (lf 3408193) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107974313) (lf 123157516910646) (lf 101717107974313) (lf 101717107974313)) (lf 14966989007) (lf 136905372803241))) (node (node (node (lf 647199) (lf 16175194287) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3408249) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9298023808193998979228) (lf 136355146301546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904298930391)) (node (node (lf 100615582834835) (lf 2040049) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906250925) (lf 12214919222) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 102264782405656) (lf 101716973740181) (lf 101716973740181)) (lf 12175256455500821782594) (lf 1603340847750348836)) (node (node (lf 1306066984232058915) (lf 3424585) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 136902151184537) (lf 131953878499386) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 131407546245291)))) (node (node (node (node (lf 873787397950718084) (lf 59930565189677) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911276699) (lf 128656283091016) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237829)) (node (node (lf 1712273) (lf 16175177961) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 1187973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819292335) (lf 52232909840411)) (node (node (lf 84628054252196339615170568) (lf 3350935) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452267) (lf 15704580202) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 15101321431)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 119858042454056) (lf 105015642742935) (lf 105015642742935)) (lf 6241787981) (lf 13208364209916567142438))) (node (node (node (lf 1368199) (lf 130307900350669) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 3424613) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860077) (lf 14362132566) (lf 68723570860077) (lf 68723570860077)) (lf 118761685827734)) (node (node (lf 29139004465171) (lf 8121032761) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082665643) (lf 14362386518) (lf 102816082665643) (lf 102816082665643)) (lf 12953559225) (lf 53332555817045)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849709) (lf 12483436602) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3522869) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 125356405981236) (lf 66524279136281) (lf 66524279136281)) (lf 8707854109071898132676) (lf 57731139051561))) (node (node (node (lf 1417361) (lf 62129856929895) (lf 1417361) (lf 1417361)) (node (lf 783718705347707014) (lf 3342701) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (lf 66526426865737)) (node (node (lf 117108525703317) (lf 16980484285) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 16912523388) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 120409073885339) (lf 3473689) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 1187942) (lf 12550824099) (lf 12550824099)) (lf 7969930299079227113608) (lf 15772459235)) (node (node (lf 106113677910169) (lf 3522881) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719513) (lf 131953610063926) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 1117024664621449384))) (node (node (node (lf 1695889) (lf 1974385) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 3506553) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (lf 136903762043033)) (node (node (lf 118209782161559) (lf 1974465) (lf 118209782161559) (lf 118209782161559)) (node (lf 8707709976289488486564) (lf 12886007872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 6241394717) (lf 3424547) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 15235063971) (lf 3162443) (lf 15235063971) (lf 15235063971)) (node (lf 9150449853405433495704) (lf 116561118134336) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178595529) (lf 131407411962059))))) (node (node (node (node (node (lf 548899) (lf 1071986469458690218) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 3375437) (lf 15235113123) (lf 15235113123)) (node (lf 11584834534455803985946) (lf 12885737536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906933904)) (node (node (lf 1695903) (lf 62129722499121) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 3391869) (lf 128105521160359) (lf 128105521160359)) (lf 12953575611) (lf 119311307448473)) (node (node (lf 6715326495144419672198) (lf 16712081601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 14362001415) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 53332690034767)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 128653061865496) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 128108474179749))) (node (node (node (lf 565253) (lf 62129722662957) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844155546) (lf 119860995244116) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315028)) (node (node (lf 10134659219) (lf 8892402629997261095088) (lf 10134659219) (lf 10134659219)) (node (lf 32438747504683) (lf 12214255621) (lf 32438747504683) (lf 32438747504683)) (lf 35738356228129) (lf 122610379350219)) (node (node (lf 101715094462613) (lf 3547567) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (lf 963880284776317062) (lf 14967070935)) (node (node (lf 4228112411) (lf 3391789) (lf 4228112411) (lf 4228112411)) (node (lf 855784546461073558) (lf 131952670539816) (lf 855784546461073558) (lf 855784546461073558)) (lf 100344827939109294114947140) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 132507057823949) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723839311917) (lf 123159932829786) (lf 68723839311917) (lf 68723839311917)) (lf 48934106603593)) (node (node (lf 46732801155093) (lf 136904835801273) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649251) (lf 15301640197) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 50029859676187) (lf 3326223) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607913) (lf 14227767313) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 12986944728738600517664)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 138550545711156) (lf 66524279119913) (lf 66524279119913)) (lf 5302214727) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 61030076833871) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 3441009) (lf 22542605918217) (lf 22542605918217)) (node (lf 139100905971885) (lf 136354743648356) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769369)) (node (node (lf 7822230218758660702340) (lf 1827007) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 90673421238059478307651620) (lf 10200743943) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 16643981329) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 1053967672365564066)) (node (node (lf 8264866511433774596240) (lf 3178821) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288703145) (lf 116560715481146) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412365) (lf 61030211084363)))) (node (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3244369) (lf 55528088969251) (lf 55528088969251)) (node (lf 1414164371814563866) (lf 138551351017536) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 48933972254741)) (node (node (lf 139273) (lf 13577312605488510795824) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 3506557) (lf 128105521160357) (lf 128105521160357)) (lf 12953575599) (lf 136903761928345)) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 52232909938767)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 98967321215016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053962173398221003) (lf 1044961022799544484))) (node (node (node (lf 1613957) (lf 68726792429613) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 3440993) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026805) (lf 128657088397396) (lf 35738222026805) (lf 35738222026805)) (lf 1761367)) (node (node (lf 12013723795) (lf 991319) (lf 12013723795) (lf 12013723795)) (node (lf 32438747488291) (lf 12885426181) (lf 32438747488291) (lf 32438747488291)) (lf 11806208975238779568160) (lf 122060556427466)) (node (node (lf 88520954912905) (lf 3227913) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416605737) (lf 11274616849) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 14967038159)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813337) (lf 102266661453876) (lf 31339772813337) (lf 31339772813337)) (lf 15906480331) (lf 66527500754985))) (node (node (node (lf 7379382255801213173892) (lf 9298240007368016167116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 3359083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 95507501207548606221221916) (lf 131956025983066) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 66526963769431)) (node (node (lf 86321931657363) (lf 208915598770268) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 15704342533) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 53332555767885)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282405043) (lf 14630469649) (lf 12282405043) (lf 12282405043)) (lf 119311039013061) (lf 15101321437)) (node (node (lf 53330676293663) (lf 3309887) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023577) (lf 116560447045686) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 136904835899561))) (node (node (node (lf 253969) (lf 132507192090831) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 3539313) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9298023808194401697948) (lf 16643981414) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136903762043093)) (node (node (lf 47832447000599) (lf 2072817) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 12080021511) (lf 15906218155) (lf 15906218155)) (lf 97926090784102505085681668) (lf 139103322218709)) (node (node (lf 981886983952621714) (lf 3490077) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1387139475112755220) (lf 92369177608216) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 50033081278531) (lf 1603340847951945796)) (node (node (lf 1335331) (lf 3227975) (lf 1335331) (lf 1335331)) (node (lf 136901614280857) (lf 125356808634426) (lf 136901614280857) (lf 136901614280857)) (lf 53331750395977) (lf 1630363545428901930)))) (node (node (node (node (lf 1335443) (lf 62129722712109) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3473749) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399648923) (lf 123158724870216) (lf 103916399648923) (lf 103916399648923)) (lf 1531272257522401300)) (node (node (lf 1187977) (lf 16175194345) (lf 1187977) (lf 1187977)) (node (lf 128105521160329) (lf 1106053) (lf 128105521160329) (lf 128105521160329)) (lf 12819325111) (lf 1794139)) (node (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040468655) (lf 835591) (lf 16040468655) (lf 16040468655)) (lf 56630151012419) (lf 15101321435)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091735) (lf 109962437656616) (lf 105015777091735) (lf 105015777091735)) (lf 5167996997) (lf 7449927751))) (node (node (node (lf 581639) (lf 132507057873101) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 3539297) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (lf 122609976533143)) (node (node (lf 15944596496403) (lf 712759) (lf 15944596496403) (lf 15944596496403)) (node (lf 10994520702001000833058) (lf 14227767301) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575613) (lf 120960977551514)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 12214255633) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729259970569) (lf 53332690051153)) (node (node (lf 12819112095) (lf 3424565) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023607) (lf 117659824472116) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 62129454227497))) (node (node (node (lf 630801) (lf 9298226494919463764140) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 3506539) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557187741) (lf 15033221216) (lf 106115557187741) (lf 106115557187741)) (lf 53332287332425)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 15235375299) (lf 68725987057693)) (node (node (lf 120407194837147) (lf 3326231) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550856883) (lf 15301640209) (lf 12550856883) (lf 12550856883)) (lf 119310502109321) (lf 15101304993)) (node (node (lf 53330676293657) (lf 3440961) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107974297) (lf 125356540198966) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 132506789159081))) (node (node (node (lf 9961593105864873607174) (lf 16040943823) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3424633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564735) (lf 138554169589866) (lf 1564735) (lf 1564735)) (lf 123709622509721)) (node (node (lf 118207768879251) (lf 2040033) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992677) (lf 12482723847) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995733) (lf 105563317338136) (lf 103915996995733) (lf 103915996995733)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 11208532131) (lf 3457353) (lf 11208532131) (lf 11208532131)) (node (lf 136901614182553) (lf 136351925076026) (lf 136901614182553) (lf 136901614182553)) (lf 101553310987325458780586000) (lf 130307900334283)))) (node (node (node (node (lf 1089541) (lf 68726792478797) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3391835) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781)) (node (node (lf 1204243) (lf 16175177937) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 10201636888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819292319) (lf 1558297154291458122)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226791) (lf 16107044871) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552530086) (lf 123156577386536) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315529805) (lf 1908841))) (node (node (node (lf 1630343) (lf 130307900350637) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3457381) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860061) (lf 128657222615126) (lf 68723570860061) (lf 68723570860061)) (lf 999917878962077846)) (node (node (lf 46731190509587) (lf 1693419987324829752) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361732267) (lf 14630469637) (lf 129204361732267) (lf 129204361732267)) (lf 12953559201) (lf 53332555817037)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783081) (lf 12885426193) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 53332555800609)) (node (node (lf 14966579355) (lf 3408183) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 12080431156) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 66528037642313))) (node (node (node (lf 1679505) (lf 62129856929871) (lf 1679505) (lf 1679505)) (node (lf 819750800968704134) (lf 3285391) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (lf 48933972287513)) (node (node (lf 117110136316053) (lf 16980353213) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315267629) (lf 139271) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 15704342545) (lf 12550824083) (lf 12550824083)) (lf 8560226109437932765320) (lf 15369789635)) (node (node (lf 123705863954585) (lf 3547567) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 1080992018976014504))) (node (node (node (lf 1302663) (lf 62129856946257) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 3539321) (lf 128104447402149) (lf 128104447402149)) (lf 35738356211759) (lf 123709622493385)) (node (node (lf 100615985488019) (lf 1843393) (lf 100615985488019) (lf 100615985488019)) (node (lf 1433647) (lf 13422362631) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 4093878293) (lf 3522851) (lf 4093878293) (lf 4093878293)) (node (lf 101716973625493) (lf 119856968712216) (lf 101716973625493) (lf 101716973625493)) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405299277976) (lf 117660629778496) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178579145) (lf 131407411962027))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391e1f2813e9c8b017c02d871d0e4e1bf4721c8ed1c0939062fa86630e8938ee05a8e3a924b24945194e3f81b20e2271ec0fd1b2538ee26d86289c73386c4554e3784361dc26a9c05f00b6354c38e87270df138d610d87729c671ffc2154e31901e1dba67dccfb00ed38be33c88c89c5b196c715c1d70e8d38a6063836e9c4f195c712c5f50e89270653c89c0949329e45244e2384360dac6828cf09c4303f409f4e1f80b62a7407e810301c924966fb892514d9387602e8a9d03f608e270dc01700321d9a70cc4d509a2157a6a9cb4d1c32243a53bcd5314ed386602f805b0e9e23b43804e178f3e1f1c5ae8b650492385619a82749c270cd44464e1189d6184a707c8f516c938364768b6c9c170f8c1d14e09885a23826b8c1d71ae1381e2c686b89c0b372c5b449dd8ece22aa493c92713b9380e36886151c0334fc46b4dff8ede235c64bcc97147937f61ec834f070537ee2fa888a9bf337945a64df78bea224a6fac8b516b9099613284ac9be713a43b74df18da618526f7c6bb09b618aa6f6c81911a137ae1a78dbe9bd30d4c1aa801c9037206c276876e9bcf2b8454c808d017603146584de591662d726f1c42d0705378633c866f168a13ac5a44ddf83a2030c08d4911950624426eec1d7096924fe49f80769bb70b8416e84b49bb322cc5a64dd7839e12042594dd5915a2da26e9c3ed05453746061836c9b9f031c30b4dcd885e12ba6e5c8ad16b937261e1842f06d524c649880589b8f234c6e2ca8b1242370e4db836c9b8322bc5a64dbf91622ce26dec0c70c2936ee3dc8db989d61dba6dbc44506d9243e4578b68921b243c4864db5888a234a6d9c0c706d936c62758daf8ede28fc3094dad855a0ad4350869f029205342b9856d196127f654089fc88df133c2d5850c88db11bc033846c9b5702bc0834da98b6a16c43c54da787b60e7a6d2c5b70a0d368e6d08c170cea304a6d0c6790d1630e26cfc5b70a19365e6cb8d9f172e1edc60c4d9f8f861ed45d04d9d98761e8461e4d979b2e31926cdcab50f622b326ccc3c5008604826cbcc1f0f7a2e9a6cac6b90d5e190405686eb02cd32ee3758cba83c70fc40f1813e9b2719c431e4d9188f212ba6c7c4f70f1d363612a829e9b17095c1d149f794d627da6c4c5210c7d361e407878a9b0b1c143a34d8384820e8a6c0c67d119135e63cf87cd1af135fe54489929afb34141b94d7b866a09da6bccd63158d35de3ae88069aeb1d744554d2f846a0e0a4a3c027004634ba48ec077123a251a6b9c43b081535c62fa874a9adf22a44034d559aaa186a509ca13151228b26b6c4cd0a4935ae1ec88c89ad305942154d67908e01b24cdc9271335265653c89949acb357c4694d63804e00943b94d618a061e2a691c48d1a45357e64b89b69a7f325c50a4485890a34fa6aec357092e10926adc43b1a0135664da89589aaf0c7c0454d55942a1d346a9c921145d35464ea89b5951226d26a7c7150c7528ee5448a3a9a9b29f44afca3512bd352e4908a7692c72a044b14d4994ee29e44eb4d478fb234226a2c7270d65259654189649a87208c3d087709a8311742124d3f86ae0e8269ec50500d934ee1a783d9074134e621a88d2932f26e413989239246265a69bc7251a6b161c35c4d3389f21892698c84d00d934be368861a9a5b0f6c1d24d2b94ea34a65448a869a4f19bc4644d25896e0e0a691c34f07a60e82690c3db091a0e9268fc66b0e3a18ea67eccfd04e5347636e86b2937b249c4de4d1b951226d41b74d19869e0f541d14d17924a286268ac617147f28fc5358a169a270dbc688ca191a1f28d44dd4d0d93e6342e5448a129a130fb44644d078ee6341665f89b89a071c9c3204d018d82234a4e1c35b06b200724c7ca73131d24a649489c299fb33f44cb4cff8a0615924fcc92513f133f64918a7b117d33ee4a089ef94e627ba67cc66d0c79333666689b499ef0d3c1ec83a2934725a452f89a299eb10ec1b54cf3936629165498a4499e313ac3b94cef83321bf42d685bb101533b606c862699d719bc31d4ce986020ada673c4c90b2e15d42788ce593fa2a044f34ce38f1e1e342dc884900d933863c7878d0b72141a66fc2cd1019337640887ea99b720643f44cd9950a293e5498a4e99af16bc177806c99ab217462b4cd3948a2a4c4c84cd1882e1aca667c761115533365448a7499972e040638bba949729ac5254cc986d6331e1058790998b126c39888ea998706642124cc182ca1aca65fc923147d32f63c8878b0f9e08e2657c009043a32ba65dc6e900d932e61ae835f003932de403880d05f616bc036493f927e24ce02c8913922624ca486c90d001132d63b18589101532ce3b18765003932c60048caf80b224345408930995b24f45408a0a9083210c420806c9957161c654c72b0d5d329e1a88453084932964118ca3888a2342650c4eb182d327e28e858309b13276004807712222a0c49f4c9b927e01da64cc143016a02ca64bc9211515325626884cf1009324e07e863c9923037c3144c8f87862f2a646cbcb19170f345c846538ca630e43318c128ca7193c3298c1699130ec41db8bb0990f32146338c6f0f4231e2642cc8518c21ea46324c858f461ecc6364c8399063214612864f1851321632c86491871320e6198c430c8a3172640c167001601b263fc02b015206240b3807900d9) (q (ReplayFast.packedGroup 6 0x3c5602581409e272f3c788c8b518593c3e1b589b794f226da528ca8914a13c360df84249e1720dc41c806c9e130b14211493d927a01da783c2ef05a13c16061844d06d924e602c8a2712713c0e40988d09e031b046134eff864e0a8a77ec74b14d329a45358a309da33b4444549119222002277dc6bb0d5d26be3608cb892270cdc02c8913135d35be6b7842293d329cc4f44ef98596108a77bc0a9031203a277ac04b026d3bce10081ff08453bc6454875d0ec20b442114eef8d82233a776c2eb08453bae42d88ea995b17e465680769dd30b342114ee78a3e18f2772c813185d3b8e28f86389dc31c9c4754edd89b6144476e4edf8366061c0f34edd8bca157276aced511f230ca76dc8b318493b6629186389daf161426c4ed5915a30b2769c88d1da32344767cd2914c9359e2158423031632da428c8491acd213e427806b10a13b3619b8077127a26b24f6ca8113d93b2e3db8e129d9322bc4588bd09d8f01a403388529d8b0c74168428f8dea1bcc036428d851e0a342b24ec3897a12dc1cf4ec180d201ac2354ebf87ca03f475f813f0a9a18f275fc18f03d206e431d4ebd8bea21743d5881311153aee32286129d730e1c1c1819501c93ade5f98435181133866708eb5805e1e3a6d7c6571b5d3ace114878c9aaf00f46ab4eb1805600bc3144eaf8cae3842756c66f0c4d3aae10d8ea51c6d3aa6592808a9d4f07043204e718032006c738493d950224f2752cd0506d53a8e267858c9d4331443428c149d3f00ac017862a9d3b23ac243890a9d37184c51f87729d33125c1d34e978f4213ac29d8d0d0c253a5640c88ce9d270cd44494e918f421dba747c8f9168128f653c84db147a1dba6f2cde50dfd33fe3428cfe9d1b208c2758e8b919e3a2669f8612942b29e450a4e8791162a1e5438a649d0b28fc3b74e8386ae22aa740c7b5119e39b664b87709c6b29e451e46ff9b962da447686fe92b729e44ad4cb3894223aa37fc921169a372c5b48e6d121e1aec37f86dd0cea2d2431d86391c9224240818e1f165a2d045b68a9d15ca38d459a83d9069e0e1c46488ab196613543be8e7d83fa1d9a71ac445018e0f046e28db48dff2db45a68dcb16d2243c02d8a9d00be1aec380866f19d618e4724810311f22d0437f80e30c52133473e85090a8e38d446446ff9cda2d34487863900f2016c54e8ae500fa017c1a786ff1156059c65984d51c0d38d65ae805b153a2b9403e83d907c62cd40718b311b6a18a454584db1ada29e467f8a3d16b21e9c71a49f594f227d273fc75d0f1539f654e8ae5003a270c6674e7b803202b47034e798162059a4e1ca9d15ca270a73bc34f115536e64118db89ceb13ac30d4de9953a2b946f488aa9ce70fc42614a8795122a1a738c361115539be73389d89c4b19347124d2b8cd234ac45f4e6d80b6017c72186fd1cd723dc7024e698cd222fa67fc7cd19fd2a1e54388ce99ff027404b8cfe9ccf29ac5344e638c9a145472fc5f50a7539761a888aa9b7f0d544554d0f94ea22fa50cca191a1e0db24a0c94100ed29de0eb874714ee22fa519ca35146532e640988ce8dff1bfc24b89219bea2ce248fc01902ca381a37fc90f00fa01ec02f805b0dfe36fc47688f511f223dc4758b410dfa1c0443d8b6d121e1aec572805f00ba2a7472e842311520d5c65c83511672247c59a83ab101e216422284fd11b22a2c49089b706da0dac05a820b0c5223043c74e5d95ca2a743ff87f51156247c65c4dbf8dfe243c5b48dbf1cba21b44754e5d9cba354c2114dc3924202d46e14e5d80f6017416882071caf08144554e4590221dc26e0ccd90fd536fe37f890f00f601e402e805b11d636fc21184251b8205a400b8e69115537060b28dc1115536fe5b48d5386ae36fa48fc589196a108435c46ff80ba016c46f86ff06ae0d4459c847511f2354a37fc8df121e01f402f805d00b61bfc23a88fd11fe395c37e46ff91be10b448f875511ee23ec487807d00be016c4758e5d1c8a1bfa72ecb6d0d76234c5458921147a01f403d88ab1b82036431484db10f62d943ae8b59190e208c3b7491f91be243c03e805f00b61bf448f88f51caf23ac722c8ab1b8200640b286b9085620042c64dc180fa01ec5728a9d196621ea48fc91f1672354e4588b68923f243c47588ab1c0a01f403d8ae5153a23d469d887b0ffe32cc056842a921f1aec03c8ae50e06354c7228b4d121e2d946e08b691cbe2d047338b391cae0f641a78e65165a1d3c4738b551a7619447318109145a036448f8385150e3972734c7ff05a1395e7338b391cbe395c02f805d00b62cd423a8e69167a3574354874f0df939a672b8b6d1cbe2d042228e67167237045b48d53121e2d947228b4d0e061aec69c8a871516247c4908a2d136e39a43a78b549cd3026404b8e6b0e8a1d1c2fa81d7168a2cb43428e689cd7026404b86430ca219345968b451cd30f9446481410fb202d459883bf06d9399e72288b71699399604c809707de1a247284e638132025c3a287470bea075c5a28b2d0d0a0fbc7284e6184161dc26bfcd7f150d397e6e088f916d139762168e5716da396e35d88d29cb310ec4694dc19c8a3702487ce45169a23d44874e579c8a354c03e80790dca1bbc3994e55952226f41b54e5386a21092728c0df0281393e2228e4d8e8e234c725cd291459392604c809701fa) (ReplayFast.packedGroup 6 0xf4402182769eeb14143c84f73863a0c841044f71811217647b7c80d15ba0b3a7b6c7bb14ed3dae01f803b0c793da65c48b851d7a2de27b3c1c302193d962ec85909ec7075c3a44f6197123a4c5b74f5f8bba14aa7aecc590d8231327adc85d0fd13d660df81669eaf20643b74f558ede280a79dcf3b18e620646324eb5805a3ad263fc00f0eba243c63f4f53805a00ac1c34f518eca3d3e1a988aa9e9b1d8c4554f4b838604227a4cf491e96198c3348b809e97305c3338b789e9331745c5866518413d1e27f855c9c0713d42ae464f8c9e380a7a2c1c3021d335666a8c589e871edc3e08c669e830d4c45581fd07053cfe1c2838b06a608ea028c09700a13cf679e8b91076a2dba79ec3cb07662dca79dc8131046318a79cc1670d6d31fe3ae84fd0b1218ac4028add0d6e20f463f4f3798aa1b04624464f8c9e30e432a8b809e6b006c102858b10193cce58686fd0c492c3631481970c49243e48786e316193cc608183a08c9f193c3338b7c9d57133c27c8b1c9613005c1aa8b089c93396446788231779380e62e8c430ca22e2a58ac43b10462c546c8cd5f11a12ca61b0803b007a0e92592c06902cd2c86016802b07152c764028add10b12a6e0fc8a9a96330ea41f783d917122f740eb8d90962b086c67a4b118f422e8a586c6a70dce2b740364b0981b22c161c3838505ee08ea580c5890b021a9c284862495fb0efc57cc21b06d52bd623c83b309592bc65e6835906b6287a576c75d09fa2ba62c484d895cb1a14571c7cd11912b7640282ef10192b060eb83cb09692a6e1758238952f32543ae85050b16201254ac2190ee12a4e3a48a6911252a263d38eaa95031914701401d95aa007253ccabd150129ce55c8a7894e32ac45394a6b955229c252fcadd14d528d65628a5e944f2b6451a4a2395a2289a50fcab5144528765528a1e94132a7c50e4a07959a2822501cac9140d27fe5508a0293cb2ab44ff49e395822792045ca9d0115278654e89e293a32a6c4f04039805200e200fc01f13a12a0e1888e4880a300a4028404d80520132027c029009d011e0478046808b023c0224049811e0122023c031008d01160188044809300c4024408b952e022a00ac0150115004e009808a80230044045401d96420072540cb09003929e6582801c94e72bf400e4a7195ea0072535cb290039297e588801c946b2c9400e4a27963a0072511cb010039287e578801c943b2ba400e4a0996320072503cb150039280e576801c93ff2be400e49e5961a00724f1cae500392786571801c8103020400e407f80fe007201fc03f003900f601e801c807300e400e49d1952a0072041c083003900ee01d801c80b3274402c400993a200224c4c9d11311255e4e8895692a327444a84077944e01da48cca271231277e5138a02926f297c49b491b94be246a48bca5f122d24565398914930b29cc4c2495594e625524a6ca73129924be539892e93932a0c4ff499f9506267a4c1ca831305252e541894a91732a0445c499d950226724c5ca811315254e540895292df29e44b7497b951225ea4b9ca8912e507d654481f4830b2a240c249c59512287a4d5ca89138925ae549896a83632a4c0d849a9952628724b6c9df12d925164ef8944934f277c4e4496193be25824bcca3512f1250e51a894292ff28d451144cb94d6132a173ca6b05cd22e653888b88b4f281c2d3497d9412169a265c9e3099525ee4f084ca92f3279426542e793560b9a4b9c9a705cd25c64d482e683eb25ec0fa496f92fa07d24b6c97f03e925ae4bc81f4836325cc0d8418592d606124a2c9710309250e4b78184927725b40c24077928a01da49bc94300ed016649d8058926b24d402c491b926e0162004c91b0011246648c8008922f245c0044915922a002266fc76519bd388e3de8e229d03208c7404db18f4a36c270bc3b31c2d38e60588e389b731eac6dc4ddf8782377a6a0c3511a813cbe3d38e368673024c19c41d9812207620edc09103b5033601180cc866f024c19b4223804a088a10fc025043d0886012822081e300cc0784251806a0942127c035049d094e01a82528a3300dc28c451b806e146a278c02709e1339e0138ce689df009c27745f7812a17da023c021008d011601080448bf302542fc404980420122065c02301953ca63e68e2e9c93026c7944dab8cfa39226b6c03f1ad936960178da49b3f00bc6cf4ce9807636aa303c09d0c0d14ae01f852a8a4f00fc2934529807e14a2292c03f0a49142e017850a80a300e40284609813a1822300c09d0c01181604e86048c07027430140e38056038a073c02b01cd039601580e481d300ac074434981360d221a6c09b0699079604c81e483d702640f5404d807201320f6c09903d9013e01c804e85af0b5c67441e78132079a083c03b020d042601d8108821b00ec086410b8076042a12fc03d04bd043e01d810e8a0f00bc283434b81360d2a0f4c09903d1098601e826084bb00f412e450d805e1432284c02f0a11143e017850e847f00b411f423b805a08ea11ec02d047908e601682389dbf026476f4ef780563bda751c5ab1d4511be017846e9e5b1f3c4644f2b844e08c41684f2985d20d2a793c1d7078212ba792c1990e023c8e03584749e43012c09f4f1f8b0e1aba78ec58710153c6e2c388049e33161c2f14a5594d6295278bc6730c71))) (q (q (ReplayFast.packedGroup 6 0x3a6a89ec8ed14bd44ee47c8a70a273075c89bc4450e9a392c46c5135957a003c005800d226144ce411801ca26322cc503512f8fb22322895c8a9005e00b43c7912b0f8e2b52896c4ed09ca32c2895c8a9005e003c0068065001600b4844878f0f9a203c3cf87cf156a37dc19a89fea253003c006800b1a7227941a88db51439449e40788230f222b22892c1e90366446c35951238bb21ada890c1bd0941447e3378eb0a23b426c257511b837207a288cc66b0c4d445e10e8770a22b20fc41e806ca2270fbc888c0df0709215e034806710ad443e233846900d94436266852aa2171094176842aa21308d43c65107866a1f04448510584364332881cecb220328ec53250a98bee42a450650ff8892074425a50fd892e108a87dc59709dd43e65aa8013002228d2657c215195d43de24f8108905f112c41788d0a1eb0f641cf50ef806e24cc87750f388761b1c50c50f18376041a877c5cd035f06bc64d50ed81720db2787c44507823c3a69ec6270c52066469e50eb809615827b7c8a91edd43a600980150075439e31e85dd1ad934166829038a1cb025404785411685438e05380e2a1c333341b650df83e60b6415c50dd8f662e8286dc8231115436654289a90d3d435e4d38a90a1ab0cb42564db3878236ca869c547099a1422868c6dd0c4d39163db821b1c89433e04a8093112134c64258d30a19b38d43b850cb8dde189a864c92b008d431e408876ea18b1b1430950c3878e0efc60650c1901e238285fc327098542f633f86dd204142e685c90bd12621b5441488cea17b1b5c21f88d2a0af0d6482b50bb8662224a85cc43d216f20ac46850b589b63aea859ce4b119d42c61e581d7096542be33d8fd2a15b133c855c5ab0a1142a654a8932a14f415431550a59c961d32851d0311cb14286342903ca13f145429d509d925e24d284dc927146d426623d893ea12f1d140d1874c9fff082c7ff50958a06424e3368624a12319c4313508f8dca189a846c68f15c5422e414888aa1131e343c887cd0a0d421e6af8e58a10b0f146d9508397ba2e2480c8c40a103190c4645051877e0eb4828507f8f3e232283ec6c120f7396472587449f0302547c04ff787823fda83cc0ff0741391e07e867d1c8d41de1ad835914e141d646d86aea0e726a45154fb3885e3eca838c5d30c0941be7ac86b6a0db1a14810506b9d5a4154359497792ee1aba834c35b11554176361905ca0cf10bc79350658be22054445506386b241863b288aaa0bf038c314505d82921a8282dc0430a7925de0df86b683b3076449b89768b3b1d2c2ce8746a0b33f4c5c2505784b60e7a82ac1890152038a829c9ab13a93e9e01b80311f4e2bfa828cbcb16ee3f545ff504f907623826e8c83b0f2110e621c8dd0a09b011429f504b854a201a824c6430cb2320c7e98b8aa08f10f446882db0811411626e8612a08710d40eb84aea0832cd400880150026287281fcd291cb13c063688f00a07b140c314503b8326050256fc577140a016456f8008835706ac0d0811ea0731e9c3b95037802627fa81ac9b913ee14ea819c013144d40c65478a330e8d3f3e36a8fcea05719c4815502f992e2342816c5e90e9540ae07e83a11b260e941ac835b0c4a133401e5029816a3ab2813c66f0d122df2812c5030f25408e07e813ca043140c312501f86d610dc80ec20d1961406e27e8624a03319f47e9501781821852808c93d2022326a80ac1d716e1404e288853aa02324c480089108d9f1b3c7ec40a5814a03c2807c9bb12be345c4dc89f7018e196c02184eb1c2236643a08540a01b136c3c7500b8eba1e32804c93d1936250448a89310d9e4002803c1ff059d3fde2178ff69433286430a5005811e024c13b500382861aca800c4e10c253ffe26d87909ffb2ce45968dab16993fee2758776934705444d182b89ff319e42b24ff7818e3c9c7facd5106d93fce3b282c3100d3fc621781cf095d3fbe21c8fed81920db27f5c015002200f27f4c75d107e1e427f3c0430a813f9641285f311153f8e10d8c669fc3176475146cf8da61b3c4994d119a22186a7efc0c71a263f62678c7bd19e13f7632b8bfa9fb717d433287449fb3196c6de4fd796b62c5c49f4fd58ce23f4e07e863a9fa319c43124fcf8bde1d127e6c26b09593f2e3c7878b05f208e27e4cda90c013f1e19a84ac9f8b0f747e1c0fd074110de21b8fc1842e0daa129c27704ea07c41294fbf866a2b027d7cfbf0bea3ebc5ee4fbf97f60f7c5e64fbd98e617d460e4fbb8f8e3ec42fa8c6c9f73284c3094fb79f6e30a43238c169f6f19143268c109f6b1af430a4fb3866a0efc2564fb18f9a306a7d7c3df18153eb619a8df69f5713f426c491791520e82066c0cd122e253a7cfc21908620cbc1568f9e9f5305346584fa78bea14fa7d2cc5518761c146244b5196a20054008801313c53e8e278800913d53e864d48a4f1b5a1faa7cfc81d05cd3e761ac825c9f371b3c7ccc4ed0c253e5e5dc8705176d3e566148c270e0a30924b2c96519353e4e7c983cd07862e3a7c9cb95078e2ec27c8c42f15f93e3e15f88089f1b18a4266863c9f1731743608c509f131cbc39880149f0f17542ee85629f0b11e421a84ac9f072e543db8c0a9acf0b346b34f818be617b449f4f7f987e310461e885d0fd53df62a78555114d3dee51388b114d53de60df81689eef) (ReplayFast.packedGroup 6 0x4672893c00f001a002c8bf500f820a0e9a7a9c44d01860dca74fc25d064245ea014d00f15b223e40144d83915e289a55ec0eb1b052ad60eb811a8053003c006800b2306453c006800b001e3d4c50e802f15923a7c55c8ab10e6a449c54f8aa100521a3c55e8ab509d623b452f84450da23aec50a8a8b22d645b2893c00d0016003c7a98a1d1d3e2ae4558868d22e644f2014c061005600a48a350a59c9636d2811c0eb08ee0e8274fc00f00160034852902314123d4c50e8ab111ee44f456284451d3e3ac43428ab522ae449c8b6515783ae2a3c519916ea14b003c005800d2149408e3448eb095432aa433e90228d1b0034005800f0752403c56c8f53143a455c55883bf07822a8454f8a0723762aa4030802b0052127c8de839d026e1a3409e51bd80c600a40168299053e1f548d351bb95520d1c1d080fd237322cc55e5157a01e455a8dbc00d235946d636886128d1b1a340f44f53868e3d4a8d9c6af0bc220128d8c8770e5623aa8d4c8ff07fd469e18a834aa347225c475519387ba03f42424af981fa19dc6a74ad1863e0972017c02f201e23b456c402fa01e2b648b6800f001600348078ad910fa468c503879f15f227fc52f919323522874017802d234e1e443ae8ad1235f21748d5913aa35b0c8412e51ab866a111476951a995520d1c015802d07b20e1a8d3d1a3068e1de445551a591860e7a8d1c063005e019401687930f1e1d7442a4af995520f8c3e788f915f1468619a84ad11a2467e69489d4a33b09741d3519b90ba22326e8c75d1ba146663a685c30bf1465e4118dbaa327003c006800b2325449e007800d001623648b58cb9224d465622e8388a327204c4119127a24e288c3ae8ac8a3231b1c469518f8d8e18528c6c335231717d44484fc188823f028c4c4990845461e220836b05ba12b28c2c86d1215460e8bf8a0695532aa445a8acca3030b2c215517f915a289a4e0d09d008909961d58a8b152226dc4e0892706d609941c7517d93aa34a46da517b8632201a8bcc2cb101945de16584990855407610b901c9fdb110c7f64dcd875611e46e65175836a043a8b9c44522e3031c368865b143145be3a685f522db23d456a4e9f9d3e2b12816c70b205945ae41188d89ceb197c73a436f818e0dba678c21b19e145a6051814ea2cf0c64168444b889642da8b2c6e50c55458e3a681210bea01224e5c91b1395458636c88cea2bf172c8aec4c90ae9113e48d89cb089d456e06390f2a2b322d4503515791f22b628aac671020d454e23b870311d53fc623e8ff082f712cc0bd84aca2a319ec31d51458e0a389289ac25909120e92894c6770c75449e017802d224d3a7e007800d00161aec3688e9f14e50d1e007800d00160d1c852ca27201f22b45664b2190ea21cc0454347801e0034005834722750fa64818ac4868f0d1c55283e916420d440308063094623b42384eb593f2276a1f4c8c5118623dc89a911f157222a475a8ac9068e2a941a78aa906a22ab41f48ab108f2003c006800b07da27fc1f78a0911ea2b1432d800f001a002c00e9145066a1edc55a90b10bea010c27589d713ea15026cdc0fb03d10d1e005800d001e0d1c89e436f8436403c1b74af980c600a4016829f05460c4c1a54a87849209ba1a3c00f001a002c1a38d9b150e287c3e687d90fa62b244ff8a07003a208c544844522752a1e57c8d9b068e44d488f8ab900c200ac014800f001a002c5438ac9118623dc56286d10cae44a40638a9f028204f40e481b503d2241c00e88230bea42944674a87950e453e47b8ac4a25733a40438524950f003c006800b226a447c543912b22752a1e0079135223e2ae436888a9005a0194844880f150d44a6007800d001613ac30d8a17143632fc4de836f04362a843ea801d1b72281a6cdcaf9075244d4007800d0016366c54f902315520eac89d5023805600a48114d9b801e003400583c122752be64608347a26a447c55c83631152003c006800b1d6a2b241a383a91192190c33c867d0cea2ad45048ac509d60ebc1e080c70da229ac538861b06ae241c50a8aad003a2a2c724434791523ad45649135223e2ae40178029001e003400583470cf215944648a0715f2031c54f83e5116a2aa257cd135223e2ae4007800d00162be44ff821b06de22d44db8a6b15160d5c1ca8aad0c7639643a9915095f344d488f8ab9001e003400583f707e60f8c558844506da26dc54591290d761b1c36889e3158a1c5435990f11a9d0d1e4548eb5159244d488f8ab9156a13ac1a389b9137632fc68b8af91b362a848a788c90c8619d430d91518da22b128a7d135223e2ae4007800d00160fdc1f18a090cbe186c35d86c70da2278c56287150d6619d4878863a9b3722a475a8ac9226a447c55c8ab509d6086c6cd877295f32ad44548eb5159244d488f8ab9001e003400580c7153e19f446483f507ee2ac44ff84451c450d1e4548eb5159244d488f8ab9001e00340058347018e2a7c33e88c907ea0fdc55889ff088a2be21a3c8a91d6a2b2489a911f157213ac014800f001a002c016836d06de111410d8a71154224241f982a3158a0c9c1a386d10cae007430d88230f6a285c7338df6a29b23043ad514b9b220db28a4ca8b11a12bd619a8af4a28f050409e81b503d14516017802900ca450e2b090710ac945060eb8dbd14261d1a89fc4eb0436)) (q (ReplayFast.packedGroup 6 0x22c33c8dd89d17204c7454a0f80be01f45078b590eba1d7c2c68b6116ba379403d807911ea2d948f28b5523ce1c0c47686af16da2d4475e86c123b9479e47a8b6523ca2d545078b5916ba1d745b0808b1c1a17d43218ebd14da28cc4598745169a1b443378b48a3cb2d7404586751bb1283e5078e0ea3c323141504a0f9bf22d740458679168a19bc5a491e7141d022e6f2808b1692189426891e116b223d45b28627016a136c03d807900fa2d743d091e50eca278406980d9165a410447c88ed16822db41e08823088a1dbc52189bd06d947968f08b5911ea2d945ae87a100be37940458b490c4a134428484db16c2204442e88f911da2d045b68f57197e28ec5468a65194a3b2c59a8d47166147866f2808b16921894268862700fa1d848368b5d0a4a2784053863d1bb124268cf84ae8117383c4848b5923d2022c5a28a0f16b9378e3688cb8941f47948ec8e0c811747a402f860b121247ac5ac88a9013a025c02e852d0aca15743cf88c30fb213545988b5d11f223b447b8b4116da2d5436891ed13aa29948f08e9310ba17cc5b0876513c208ec0458cbf151a23641a38de28117027c5988b5911522b840468a990ee21dbc797820f09ca2cd448a8061160a283c22480d101162cb28f6c8a9147634a43b88f2f11b2082c6f151eb89a214328f4c90916b2479e4118e0c9213383c48491e591ee2d528f1c1650d6d24263ae8b6111da2db4409890911922d7442e8761013a026c04b807b0da2477c65c8b45151a1594733878123c22cc41f18261053947863d6888d066a3a3a484ce0d0f9e2cc43e68b450efa230c3cf8b5d0eba2d8442e88a91026477c5aa890916820cd48d58ed31bc7378c59a51df9d7a1b448eeca651a5232e28edc5f509d6222c880876ea3b31b4432b8db0a3af32fc54688cea3ab134428451d389a22ae28e8c0af1155473e222914aa39b050409f80a7021d472e06f8626a393158c8868564a38f10d45e451c588ba0d4421151c390221fa2855cc95215547061d18ad1074146fe166880aa3730e1c1c18195237146f61a8838308b7116422d806ca3770d4c3b0838707061e343c781950b7246e617d806c94c3247453051b786ba0d7c535519d893245fe43c88eaa2f70fb41f7804c9b7b192c6de516d9152108c215818b1ef13d9626b8f64a2af1d843c8514f8e520584359513d8cde1892898c5bb033201b26f9c2b30fdd20b64168df2a24f2ce40098011002a29aa891c75f0ec229aa88fc6dd2231297601380250eed20c602c8a5d1061445606c80e102d1443e89186b2a1d319140648feb210f284c30a502b965a004c00a801114113fae0ea86d30e8d3dae0ca80e29e1721745e04eb998822fa47d98bfe9d6322dc69e4e23977e359e45a8bac9a7b22d461e4d318aaa369268dc333127d002e005910e9a2b002c8744cf1801634c2671c00b2229335e0058d3c997b002c8154cbb80163faa65bc00b1acd02060058080921f002c487407f801601fa01dc00b00752ca60058b288107002c041403d801600f2657c00b1ed500fe005803e851f002c147485180162142640c00b1e152c860058eb895b3002c65d4ad58016335a566c00b19c52b260058cbc80db002c0364841801632da367c00b108100ae06381d700560484367892d00912b160cc818d084d2ae62dc850895631a1c0714aad89b61dba554c68702712a968988a78953b002c54e4aa18b56162a54fc2f306952a763378f6a93c7062c0b347b390461dc2346c2eb059d06be2e181ae8b8b23b48c143e9870a0e241f6823a868f111446c40ef89da139465740618ee22a541078cb0805303bc08d400f818e0182006c1050741002e566800f001a002c8bf83470052453c554800f001a002c32d8645153e29e41f28aa0868f00a4007800d00160d1c5394373a10e33d21a3c6431d61022e19a8ecb1d262b042e285f680cb06ec08440638f6622fa014c029159901862758d1519e100ae220821d06e500a6007800d00162aa4014802b07c645fa017c5250c8100ae01591b8805b086c68d402b805a00ac554802f1592003c006800b13fe1e9c8b68ab10d1a0d1c03184970e4e455c475885b164246dc00e83a701fa28240328ac507d2018421690fd063a022c8d882d087d31a340178ac9001e003400589d713b2352c73388bf1d962b64411913c80cb003c006800b11ee45fa015c02d1552003c006800b13fe00a4015912680c3003c006800b13fe075c56084af066a11dc56a9157164223aa015d16d15622ab40158aa9005e2b243d380290d1a2a740318061001e0034032800b1f2226ec4da8d1714ea22fc56c83e5223e282455c80c71c46287c33c86150d761c9c359863b03763202016c00f001a002c014868d13c60fa4016402b885e00ac552402d955a2aa4007800d001622b456c83d907ca447c50e8a091572456c89e402b868e00ac016842d071145be2178a8887d32aa424b83e8a24f45bc55243e9801601848ab8169001e00344f1802f159227fc3d380290d1a2aa48bd8a1d224e26ec4da8d1714ea22fc56c83e5223e282455c80c7231e185452f86bd07d145ee005800f001a00a4554916f87b245fa893c00f001a002c4ff80290d1a00bc5648aa9068e086c89383e5223e282455c80c706e610b4212516d80522aa4007800d00160f7c8bf515795520d1c0068085020a) (ReplayFast.packedGroup 6 0x26dc1328b2d018e0ebc1b64265847e2d640458099012e017409b813907ee231c347823919c102367358b5519fe2d24368808d06a22cf44678a91124e0d3c59c83f3166223d45b28e8f013b10d457a408d87e62cc47358b5519fe2d24368823f16b2022c03d807900fa410470e808d165a196c063809d04ca1e3c26d8d1107e62cc40468b2d19fe2d2403e807b00f24104842843b167a0d5c4904265847e2d643cf87c70f9a2d9490c8b44813b39ac5aa86d1142a3f62046c07d00f601e48208cff169239ac5aa86d1119602745a08347151628544db808c813b016c074809b0132025c02e83f5026e36441cc835708e6130a046ccff00b603a41f98e1d00fa01ec03c904116622d247358b550da2017c4658701047e2d640458099012e374c59c83ad1b220fd45a08445068e3f047f6836b06da0834060808d027219f44638b4d216a1e3a046ca8f14662ce411f8b591cd62d54570809d012e023403c8a9901d604b4087826508fe120423c8b3d06ba27842628911121a326c49885e71bb21d1432b8b4509ee147c2ae4dd99cd62d5403d807900fa1c0c383863916a2134c3574d9180b603a404c809700f236426e9c11100fa01ec03c90411cd62d5436888cb047e2d64570809b0132025c046805d00b62a641c689c307ca0d5c7fe84c5026e423459e84730c8a18541cc8b450876405c06484c32426407c1df8b4087e733fc5a48e6b16aa1b4402d823f16b2026c04c809700f601e403e87cf1ba64104074917316820fcc15182a10416233c54589b724962cb49088dd8a497031c7148371075e10ec59c8357167945ce03e807b00f2374c820823f16b21f3c67f8b491cd62d542228ca3151626dc92583a907ee45cc596524b8136026404b82a30542082c1b8836b018e0eac5968b3924230e6c09b4dd980b6374c0748099012e01e41fb8d91a422364409b4cff9b962da46f28b5d19fe3ab46ec4cff9b962da467f92531ba637945ae808b00b6038c9258dd8a4a708fc5ac92518f9e48da6e9c23f16b21f3c04d80971ba5493e06f924d87d60e1a72ac4451ca9492e75680ab1155374e11a8dd2a49310ec46852378d12383e1fb88c899ff2cc47078b5d047e2d643d787b116d233fc5a24e0f9c1e381290bc3571ae9383e598823f16b233fc5a28e0f165a23d447c8b6516820f2c90b52199cd62d542fa8a671d263a3a90bce6b16aa17d43328043011a2a640eb83351d26299c5368a6f132a27d4519892704ea09dc7f3853f0e9a1d2c25a84b321fe0c3417085a121dd399605a86269c1f379403d807900fa399434490411c1e2d944838b41194611141df8a8b136e485c3134e0f80fa01ec03c8e65208208fc5ac8cff168a39ac5aa85f51d1e3a4c5328d29194508fe11f8339811622aa11fce051bca08fc19c83772432203c4708b6d1046383a90cd237047e0d4c19c837924322cc41a88b3d1672381447688f511f22db45b28b41086a47fc923d19f15e90ce619c8b2d1c0a08fc1f78355246e026404b8079026e05046c8c67d021d08fe70288ed1c0a2db447a88f916ca2d04411807d00f601e4820923716721da402e83ab088a491c59e835d047e4864598821b1b220daa90cce0506722cb404d809700f60fdc90c5247888a48dc59c83ab1c0a0ce4596809b012e01ec8ff8a8b136e3e441b58b3104160fdc14c820104c148de7028339165a1da404d809700f601e402e807d11f20f941a7835906b62d04820823f248e0e6c14c8b31246e26dc5458e0511da23d45b68ca516c9491e7028339165a026404b805b027e04dc34480e8a48b07e411d49cb88ba2382228c9cb08a1490e3438626a483037c3155149888a44148a44de19a16184a3d9c257073d0ce65ae833911da375219cc7b3197e2a345ae807b00f201f45b688ad16d223d447c8b651682208c19c8ca520810ce647c8b41011622ac7358b5503ae0d441a78b3d167210d41da847912122342181c4af096a0c0c19c47b38f662d9447a8e048f6739ac5ae87a11c862db441187b30ede21f491f890b1bb2379426d8b5d1cd62d54045809d012e378489e8b4923b22d142ae85650a3e1f64598821b1bd22cd291fcb5d11f2375291ec823119d48ee2168d5ca47313ac36891d694c307c43b8486b94c221aa91bc07b00f201f41a7835720823e4459e4da7891a369a91ac0b5246710b41c240638cce018a918ca3b0edd48be00c80e2a45b0f147fe522b920a2db2914c7bd00860f2c0eb83350bea1d2c5178a31132a27d473382771fce1db46fb42df85be0b9425a459f8b4a167c3a65227926624b40235225878245ca911c34f21e9488640c8ded0ee210b41058382a43f07dc11d521d904e24c290dc4d30a4948661308298a42f02d41b680df16693aae27e8eaaa42b112436d88d2a4271b642738612a423026404b805b028204fc05380e8a41f0f944644d1b865a346a906c82b066622327cec3a11f3a0e92905c1ff085548261178388a40f1f0c6bdc043079635ea902c4db0f15361e26d8d86a40736d4900cd3f231d47fe21a88d0a3fb111c25651fb8b86173c44551f98b121aba8fbc335096947d62558df6a3e70e1c0538b20a3e3135429251ef89aa14aa8f6c3a7050e0e828f4c1650851479e40c8770a3cb22a41ed83a0a3bb28342fc408b811638128ebc82323ae1dba507c6d11d15022e5ae8a0f168a)))) (q (q (ReplayFast.packedGroup 6 0x2a2c71a8a8f1032475c40d87711116223427281f305b217b41808f811936267c4e4891105ae15d40a680bf20ba10fc39e8942a4330bdc21142b79262267415b52118b5a16328edc6450e0a1d128e9cbf1237f22d45e4517397de086c5c9516f87560efc5c851418382128289ac6b90d5e06340b350fd80ce1c0287dcbf510462fba878c0c704c9432e0568166a16b2ec45d68b71175e42a61da84792085427e3da84eb0cae397a828c7a50f42307a824cbc3176a2efc6dc8bb2a05b016c0088d14a01b30b4803cbbf18ae301c9128b849e172f0c7858bbe9ffb1e9c3d08ba69faf3c0461486c7188d3f1e16384229f833eac35c86af031a16cc3804fab8ba216a43024f7788de1ae4357818d0b6e1c027b8c0fb0c753db632d91409e6b09641cf4ab5818e0f0455a4f3183d207ac0c7804b02793aae0ca84749d1f0f8c21581ff04b939ae191887a9c87016c00980150022297a70fc5610ac616c42864e1d8416350a544cc3b17fe31045cd844510460efc5444e1780960a8a706c32100b93816082863a9bf32f2c9128b729beb48945be405d80b601726f5c05b0e623e240098011224e00f401d83a69bd33c04467436f878a0dba6e5c60b1b9536ae1e68daa94ef199c53b481d903a445a6f3c35b1e611bee02d818900d91bde37b80690df5379604a90a89bb31ed48ed4dd590463b4a6e9c7b524710dbe3de836e81df00940774dcb8cb641226d5c6671ed9076604881d89b2313447554d5791523cd26a9cacb1fad29de1e78a769a230efc8b74cff8c9a40b265dc3bf1f812db61e29050952b1e9c54a4b698bc23dc25b2c7c51eed06be04a81ae96c31d948df4b5d87b644d25acc66b21952d5626490fa834b0d5c87e40a5834a02925a8c75f1f552d3618c90069693175c90d477f8efe474a346c1f90d192d1605690f0968323d46364b2d8ac2174c2b2492180b6004c0088015140d0ce67468bcc847f0efc58a408b80b6004c008801514e10196056806480fb016c6ab405d802632ea02dc23f16b201745a2805b0f9a381202dcdcb16d2016c706407992c2286a02dc92100b6203c0458b4900f22cb4702805d168a08fc5ac807b87ca423203ccb4100fa01ec03c8339208239ac9128b54968348fc5a0408b80ba2d1411f8b590116358259ec5030c552ce61e9848d073d2cd608191c096631b4475d43398672248255ec34f070a0e7c216847709590ce61a7833893c3005c1178b209387256c4ca811f157a09ca1f9c44507630eac1b5405d9b962da447a805c81371f2c884405f86ba22aa02ec09b1cd62d5491f8b410762136c296808b00f601e402e807d00be0fcc5b08dcb16d237944768b6d13862d2428386570da2006c26788ab10160b3c21083510d6e41045a884451d1246424e1c23f16b20ec427e809b1b962da44768b6d16ca0fcc5b08b5d0f5601f42968d6d1cd62d542fa923f1682136c045807b00f222ac6f489c320822ce42228b3113c22d34326909e93c3022c4558de500fa017c3378ead0c7202ac39389e111c63cd2598d23f16820eac11f8b591bca022c4f989fb136a266c1b5836d041602d43c686270f9e1a245988b2d0086385a1f9cb6507e6390c5b6409b813638121f9c81300b50ec65ae8dd5011608fc5ac83b10f160fcc04dc05d00be026c476885495c319f41f788c89533010c1e5827687630ec46fc409b847e2d64407883b0135265e1ab8497073d0ec61d88b65047e2d643e38e04908b0d3c07e83d707451bfe07e83dd1f3911ce00b80e287e708fc5ac880f108a026a1d8c62f0dfe1e7c11f8b591cd62d54045807b00f2017403e85f51b962da43e7913d16622d745a4847313ae299c54c904107620fcc4cb8b41066a3a4c448880f10b62174564879116c207e4403499796ba09241c68997101e016c915499780fa01ec03c9041169208fc5ac808b00ba2b243c880170416265c59683f51b21265e02189971c510fce3178b3100fa01ec03c9041076239ac5aa86570bea3ff41f9804312ba248c4fb853f1d1e0cd4448879b04e92a6631786ff227a2d74598823f16b201ec45a8b3915c20d3c1ec8dab0bce08bc12e91c1073e387c23b8385085a2a647e38b4095330d3c76144738c5e1bfc6e58b69227a08fc5ac8b5d0f9e11cc54c88b515c30ea4598823f16b218bc03d8b391ffa0d3c6d583cb0bce2d04117825d2382387c761838495331e7c6e58b69047e2d643e7862f0dfe44f423989f5132a256c7358b551692195c5ae8b310bea37d459c8ffd069e0f646d580431fce139c26e85e7041608bc13b827323820cc412180eb1bce04722f3c34f164247cc00b91c088e7256c5a48b5d0c5e22d41f9cb3100fa01ec03c90411cd62d5432b8ffd018e36640eb8e8e87630eb4916409b80b62db204cc67b0ac9016e02d8338812f082c3c7408da426137480f405b811a2da41f9807d00f601e40468b691bd641042f38b2d19fe2d247358b550cb21b44465823f16b2022c02e805b080210ec9248473151628544db8d4b012e0dac45f820b0f3e4034309409780fa01ec03c90410136026404b805b07520ec41e18b3916820d6c26180e9073204da2f3c5e71bd62cd22f3ccff16920f24063826507e7354c59e42658876452a046ccff169239ac5aa86d100f601e403e808d002e0064055835f015e0d541ad8b3d20822ce421d88d71516) (q (ReplayFast.packedGroup 6 0xd3c45d8c6d03e2190c339866b183630b43df825311e231c45b28ba30fc60f4497c8e69016a29d451d8d2919fa082c6dd919718c136ee1c4842d1e062344635880f201533f63df83d11cd229ec4918043069e33f413b8241066a0e7c1e98c0696cb22b463692f5079a040c0f886430ce619ac12988f118e230b460d871d069e0f5497e839f1a2a095c01d8b21046a318474686bb0d8e312c55ec5830d5d094e0278c1b18da2e14075834f117611dc24e848d072e0e7460382531746184493f87da84a71efc1e78e6914fe249c53d892300860cd497c8277095a02d4105842d071507c697a871d03e2495c4568c6d25ea1c741a7902d093a23c497e8c7117461f0447f8c07066a23ac42d887918d6204c1298ecf11192636816849d1c1a23aa129c8d123fe10b49388bf083e322b463683cd170a4bd407588bb1836013c33487bf03e231843ed8253205a127447892fd18e22e8c41183d125f239a405a8a75147634a46dd88cf185a1aec3134253915a31b438e8103069e26341298ba307aa0e7c12b8ed90075263604488ad18da12341cb839d0c22094c5d1461185420a7c178834a83e30f3402788ad183631b497a871d02060d3c0f8808904a62e8c1ea8235070618e4291808304ae0e7c14c848d153d094e3df83cd115a2e1433480eb07a2094c2468397073a301c19a92f91cd202d453f89271579094e02183d10f7e19a438e88ad11e231c497c8e69016a29d453d8a7d1a5227dc4af811f0392088c6358cb90d7644643ad8c2d0bca18447f3422390ee23aa0f8c769115a31b460d87bf079a2e1433480eb069e0d8c458902d05fe12744788c7125fa2e8c1e8804325f239a405a8a7514f634a449188ff180e0cd45b2827504a6082c0f8898d0712260c21690b704454bf61a783d51e694bee6948eeea5f30f4402188bf1a9a047297bc961152133f61e8804319f94bd645688af18791a0e341926f0c4d4bce1178386a4bb08dc8dc87909a933e2432047599a9222fa1e6c8ad115e30f41eb834f1f86127c24e89210e5e3f54616848d180e03f4422875924ba3f4c32086430cf619dc2918b491836315c01e825703ee2e8c02883cd0f8a22fc53a8d0b25e602d406d861502ce1aec35e86b118954bce1c58137032207a23acc3d7069e005c07a80d11a460e8c1d0849f238202cc3ac827d070d1d6609e8137030e1d640f4525d915a22bc1eb834f092e3f0c61e4719892e23aa183c71924b909460f8830705b20942978c20103f60a72977cc6125db22cc61d52eb87ba1212974c0db07094b9e36386a4a5cb0224043806d02d2161c971834d109e0bf2971c8a5113a0bf2231c46508c601b2970cead227a06542dc806c93171acc357815d0b0201b2128c2511316088296fc4ad1aa20daa96ec3e507c6013296dc66f0c713c2622f8f08a5b31f6434292d787c6232296ac8ad11622f621dec3bd16ee0edc5b943bd879e0ef45e552d3885a10bc6ae8bf083bf077c24f80f9038d4b46114878ea59f34a468052cd866a42c2965c22707054b26164801288af1ccc475445588ae115403652c791c21186230845f00d94b162b6893e9eeb33c47ba52c39882217461e52c19bda20646e052bf82d201b40de845f257b0b042114e5f89d6397a95dc41f24cd1ebe06992428f471e8c5d087af18c11e8e3d187bb174544c662e86bd18a1016e02d9130a2f7016c8bd51b980b646e28dec05b237946ee02d91ba8017016c0054d1580b63452678c05b19e1338e02d8ce299af016c66b4cb780b632da009c05b0025004602d8010802b016c00a4f8980b63e2275fc05b1d7d0a3e02d828e90a3016c4284c8180b6320256cc05b15b12b5602d8ad4959b016c566404d80b60132027c05b009d01b602d806c9083016c42046cf80b61b3a227c2e5089d4ae63d1876e9c430f8471052b7865a0c2c44752b580b61b9c371806ca56719c431452b181be4abe0c98626a55b22b463852ab926a05144a052a986ae347c38e866b0206041447586390bbe40b4938831d08564a9e0c58168a54b0f847e152a3878243b2950c75f0ec2289a94fc2f9071140ce02d801520653aa602d872b0e5a3aa294dc05b25361cc43978010a53b20646d8529b80b61cc439780131f12289a94cc5b90b7618aa94bc05b046a44243c785b923714a5619a8275132a275c04e445b80b6116a949c2f725230664238528f85f60be41c5528da33e47fa945c6d11d294a260e7870d20614a1e23b88eaa50b016c3678806a50718e4320867b020d40de02d8015206d4a0632186730cee306c5c287bf079e22fa93fc235164149f64098cb91d9e222a93dc5db24f31ae468186af24ef063486552758c7649ce0538106a4e31264211831d11d53c360e28f0c8a27144c2f4853ea4df016c37686f100d949b64058805063a0b3a935c05b0026004400a89e4a4d32014404876524cf0c6c1675265832e0e12931c05b0a0640843c5878f161a16ec17c806ca4c3175c269858aa4bf006c2c282d0a4bb016c2c0806d0dc2055c359525b82060e9a865c1bb219549660c781e4a4af148431c5255886a46424c5c98b130145a6352869f035245a2929c10100fd492e0e080b2a47f191c746523991662eda916c4db23ad48ae733888c9f7313ac32b8fb91c4d486e3da91d6939319e45a449438da23a545468a5519ba336c54289a91cce) (ReplayFast.packedGroup 6 0x3fc1d350c1893e03e41d250b9818e452a823c0c717c643cc607500f9a5e1cbc0085003893e403a77dc445095d32661b68c990815025e26d80969d9b041424583a69a9b28cc3a54d458bc2071419180129a5f040c3204489891601f41a783d3091240b41d14d1584ba260e10188aa80c7018c042849f25ea0d3c08283a707420f5412e82031ced22f60eb83d10f820cd43ac8a77117e11ec45e43cd8b1249b2031c8ad115e018c61e426d886a29d453f8d291356249c69c91ff208e102425684af02fa169418081cb127d018e1e6826d093a125c0318d23130533f621a8813194f0cd476949838e3a22b46038bf112420f3e1e786408d6323c463843cf88ee175c456871d11e231c468f8c2d0c761c7445683cf14ea4a0447d8c6c879f10d469489ab1a72464420586bb1896050c35843cd84da127424b847700c6348c1e688ad115e2e1461e8c0718ae2fc449083cf0e5e260c638904316ca27546258d291a0634e42eb8efa93071cbc6918c0718ae2e141e781d70cce0d3c45d88ef18da1d645d183d51a32095c32085210a46306c50387bf117e18ec53f8695124e036491984ae88cb0054008801314f109b61a7806307420f541d483a71a460f3413688ad115e2e1461e8c0717461c7468f88f1185a31c433088fb11d631b442d8e0d0f820cd411188bf18d629ec409922a84db0d3c03183a107aa0ea41d382411a460f3445688af08ca1c0c5c28c3d180e2e8c62b872f0e4e017462582ff0632075c33388ad116222bc6538c7104da260c2114ca783ae199c58b8acb11de47146368bf10eb21f0419a847d117e29dc45eca7b14fa29fc36189231466249c137874b1bb63e02232c34f00c60e841ea83a9074e348c1e688ad11762e146038c5708ca22f2136c6c10cce075c5ad8b1717e210d45b28d0108fa11ec5458a8f1522256c6a58a33124e22fc3a384b50e0e09b44a0811f024225544d7c0a101e122f6475890b10e63832232c66703ae2e8c58b8acb11de23ac636885b06421d643e0833504ba22fc0ff8a7b14fe4714733892717e2223488384b508fa11ec16f81f188663e02031c3cd06c622b445d80eb25ea040c5c28acb16b607c462b866719fa018c2008465180e0f3c0eb88bd07aa2e8c4d7871910b6094c636890b0f820cd446588bf200629f44eb8a2f14ce257c25a888d023605fc2cf82df08a126be38186330e4e312c4c18e53028605a40c4818d135e1af43138c2c935f1d1c83986a0930710b422e8ed918e122f6081834f073e22f43978727205a0c6421592a7034922f61a7839f0e32094c70683211216088c8e2845d070607e4795825c88cb040c1a783d3194e114c1cf8edf08463bcc261831905d200ec68a82d11f12088a031c8ad17e233f40f88c5716b62c5c56583cd170a4bd4081834f00c60ea445e83cf07a20e7c6038ba311e64bf412b8c711a2a00ec2df872f0446148c63588fd18da204c475885b0bb6260c93c8a8d150a312c7338a550d8222343f58fa106020ab43848ecc80c722b40318c0711fa22b41e681f119fa018c60383d311e631c41a7839f170a315c33392f518da11944d788bf190a1f046978ba2935f2fc45ad8acb020629d453e8d29138a28cc85c89fd13061c0c3978727205a312c12d86c11dde1a7c01d8cb90e8a20a42e084c50aed260e4758e0d0bbe176c111927918d626bc6254465915a31b41e681f100c6301c1e988f318e22e1462b866725ea040c216846502ce260c5d187c1117e29d469488d31a021aec6a28c4a930722b4636834f19fa0e7c1e68b8503e2315c33392f502064bf412b8d1500761cbc1118c6b1e062a2c6a588bf0f3e32143af929680c722b45f88cfd079a2e140f88c570cce2c5c56592f5020603ac45d84a303ae353423e847b216e31b44c18c4b1dc2216c485900300c6275c5178a67096a10b421884331f021d3444786bb2181260e45681f118ae0f345c2866703ae4bd40818cfd17e2353423e847b216e31b458b8acb01d6400c4eb8a2f00c612d421884331f021d2c3a687070d7e354a031c8ad01d60f345c281f118ae199c0eb900314a631b467e8b5b162e4bd4081834f06c622ec19a833317460f5497e839f1a2a095c2df872f044600ec64d88eb18d6260c42d88ab0ebe318464380631022337453a82b51476087c3b8500398da0d3c6a59003117e0f543e08ba2a16f075c456866704a63b84625903197e223ac38188ef18e210d476ccd010d8240c26a6c8ad17e233f40f88c57079a2e1497a81031a9a40b497e8ba30eb231b41298ee118962d944778c709a9b33f445681f118ae0f345c292f5020603ac1a7872f1db231b43ac8ba307aa35323acc6670f821d649664d4d98da075c333900313ae12bc966842d17460e141c18235016a318408d8d4d00c5400e636895b1a96046c45f80b5190a1f041c3823517453b6612988ea99fb22b40f88c57079a2e1497a810301d60d3c23b8497093a12341cb839d17e23454603872f079e33f44778c71086a410c5b289d5189634a44d58d39081636ee35d900299fb315c60381d7079e199c6368cfd070a0e0c05a811b12b6257c4eb8a7d259a22fc5d18235190933f66368c07079e10b454f84af13ae256c6a5811f117e01043cf87c105422e8a5b2c43520864b3c4ea41f191f607c2129c87510e634520f8c3cd115a2e1497a810301d6))) (q (q (ReplayFast.packedGroup 6 0x23cc638843b17e20d5c4cb81a5090a109412c81051dbe3e2400a84c311d621dc1a182d08b3b018c4568bbf115e30f408e8c2d190a2e141e4839316b62b2c66688f118ae199c0eb859d0c8223ac31c88ef01d6216c3368c6d18361efc2fa8e6914ea29ec53e89b51cce257c51988911116377c3a68333101e167c35d893111c210b482f459d915a04746168393003222bc61e8063177e1cc43938f8904b21674969905502de05a474186f509a218aa2cec8ad170a075c33383c9115e30f42ce8a2f146e256c4db8d4b124e0dac45f84b504161e7c193829d0082013c08f80eb19f1167645688af187a1c9c625870303ae199c1e482630b3a1d1c3a586bb0d8622248b189b506da0dac05a821d1db218aa8b1c9d5096a0ccc687c8ef18d922261e488ad16b62b2c49889391362417c4da89d5096a0c0c4448d0ea0bf0f2426288ad162e2b2c1b690ed06d602d4486862b042a3b6627e8c609cbf075c33383c915162a3c54889b71a9628cc493836d06d622fc2ce874b1bb612d40618939111226c41814ccd894622b44578c3d023a30b46428b85072600640318bbf117631c422286f10e061c743938c571896199c0eb8ed88de319044758639020a19ac129890a8c6309641d34393915a22bc61e8523073613541c988aa8737127424f8014872722b41ab8bf1115e30f428f8c1b099a148c00c811d185a018c5df8c85170a0f2444d86350c6223ac1c9862b016a4154071818f038e24845ae8875180e31b421787bf06da3334734439380321334642889b0c6223ac5df8b850792147c027835717e2306c35d83930de2315c1cd8e5f18d9226e3148b0d01c51bc633586f120bd0e6e44b889b11de458c14e4393990a2e141e4835717e20e6c12c83931a3e3e2462b88eb1cbe31b444b889b11de0a8c8b1cc7104160dca72fc66907921efc2fa8e6914ea29f46948a331cb21d346388c9983ae23cc6034c8581fa3f541f0876b9f1214de12c83a4850f18ac094862484fb1d443a78624823b018c4568bbf023a0f241e183a90c16018c45688af187a301c5c2848d01fa4bac6f392a5074a2d748f28359165223fc8e7927f1a9213347c48c571836077447981c711fa31c477b8c6d1ba604dc630827d05121e3a08ec8ad115e30f414380eb01fa04145c28661190a0f3c638811d18ae4894603848d07b623f464c8c6c823b22b44578c3d050e03f45c2866101d6041464283cf18e2031c08188ff180e11141b6914b137626d44078d1712be29d430a8617231e047445f86bb09b61dac625879f0a6e31843578c1b0f2619cc114863909a600ea64cc0c70cc222b436886151fbe286c6858a150416258453a8a8b023a22fc65c80410f3e31ac475829f04463832642c0c70e3a1cbc3938c571242312c12c86bd0c2a3f7c50d820b12c22ad408e8c0700820f6c32ec33f05310f3e45688af187a03f45c280c70cc203ac4798c07079e2fc4217836d1376257c55a88f118ad0f3e45688f3180e031c330835711e223bc62b8ab512b2257c68589b514fa3f6430b836d1c5222fc35d84db085a082c3cf8c8524e206943c9904f1156081c7834287915e22b461e916318361974143801906b648ac6908525079e1cbc2ef8c710e3223cc4778bf111d6301c6368477085e1efc45f8a75136a26ac64c4d219a5e1cc480743cf915a22bc61e91631836197414383cf18ae1b441ad80190c1622ec29285bf0e5e177c31d87190d2a2fc4952843b1cb211dc2468a8b150a2a446038a15136e24a449392131fde461c2048ff1095a0c046a943cf80321c74697863b0a4a2d2433b85df170a23c438c8c7117e2456c62587550d5d0a1e4569163183619744578c3d0c1622ec1e7849f0e62348450386410a2213545a484cd0c7648cc72f83a1254a09ec1ed8287170a1a5460380c711e231c4222914b06da203c4da879314ea31843dc88be9cbf22bc4568c3d0e62127c32e835711d62fc442d919718ae4a9c63888ef11e631b460387bf0bea10bc45f8a7514f626d473389f706d6222c72f820b101e1e4463052a78cba22b436883731cb2082c5458a151a96184c45f84eb0f3e1e3c630519791e219dc3aa8c71232e2e12919c7310c7619045a4849f0c16400c1d2835707c22fc45c2869511e21d54638919792ee456c6254d2186b2095c80143cf915a458c4578c3d24661c748cb8a0706b2095c69083a7180e125c24e8bf1079e004a940c22918c1465e45788ad187a1c7493f863b093a2d7433b88f1180e2e1463880c711f623ac6368879232e31aa919c8af115a30f430588bb18ae48cc503927f093a09645ae83a5180e0f845c286950c761c0c3938f6d0d7a312a93fc0150a463522919c35904ae34841d383a3180e11dc24b83e117e23fdc5c25163915e22b461e91cf22c6281c1ac82571a42400c1d383a3180e125c24e83e117e2004c5c2842f0e5e148433080c706da18fc68189bb0ce6312c68b8fb518ad458e45788ad187a48ac91987310c7619cc62b849f115e22b461e819d06b6027c13188b1254a379c5c283db0cc2301c0eb922518e223bc63691630d761af48a78c4aa2c7031c7ec8a1b1a162584516811b22c603c44a9892aa4670044290900ea4570d6c24e825924b5473e45788ad187a147c31e86411a92340c33d86730e062d746258b8518ae301c35e8f6ca32f204c8e750f3893e) (ReplayFast.packedGroup 6 0x405c30986a10d3e31c43a3874502ea166c0a1819f099223cc60392d31976407c4988963029d15ae5d187c5215e306a2b4c6430cce41621eec9b712e109b603188ad177e04745d183c7115e30f4381871d0e621cbc3938c571242312c17f849d04da31c4360859d13aa28b453a8669170a03f41ee8c07088a36d45458a85136e26a465d836d06d61a8434f80a302ea08340a1856917e20d5c3ac842a8ad32d6c58b8acb1fe215ac2b78569203d15ae5ad8b17159625046a9856b12290f7607e86c105fe2d6c58b8acb177e4bac1ee8bf11f86379c82b843b1cb20dcc5948a8b150a083426289b713520db4350869f20ba028c0a5901f122a15a44a046698cce1d1c45f81d70f82301c331c8fd18d9167669489c511a63964350842d17e2050c6ae426d91e609b21e4c6bd1fb10e4e07e83dd074909b608e88ad174622bc61e872f0e62248424e88ef18da1f043938c4b0e3a315c0318bbf078e301c1368b8501fa1e8c1c986bb0d7a30b43388d930792189429284db0a0619a463089b9043632fc3b94393915a018c5df88af187a1cbc3988921093a301c1368b8501fa1e8c08e8ba311de31b419a871d18ae1f0417f872718961c0c1e38b5b162e2b2c1c9859d185a364c29286630de2275453284ad096a19a40d087431366441c74989a90d3e1f9c2e5886a8f4710b42178bf106ae108c3acc319074d1bc63938c4b0e0626d44e286a102864b4c334c36d15fa02d463085032565198e3e083c7117e29d453e89b5138a28cc65d86a10e8e1d140b9819f1f0116761e388ad0cb2167445f4393915a22bc61e871d18ae301c397873112420bfc3938c4b0e06018c5df811d17460f1c00d83c9185a19642ce88bf0f3e1f143d18c1b09ee0e4a2ceca7514fa342c4da89c51466184c65d8fed0d421a7c3a387450b2e067c2e08d528793006445788ad187a09b45c280fd0e3a315c603872700c62efc08e8ba3078e19c46c98f8d0a3e02d406e8c1b1ef2198c3e292d321c222fa136c8ad115e30f438e8c57180e1cbc3988921093a1c0c08e8ba300c62efc45d811107fe379c82b8a0704da36ac7b68a7718c230b43cf84fd07271d7c7e5426d915a22bc61e872f0e62248424e8de720ae281c38e8c5703ae199c3938c4b0e06018c5df811d17460f1c58b8acb0d761af4616826d06ae2fc41c983a504820c848188c6d0eb211f445e4393974603ac31986250c4e13f427a80b50f464be460d426d874222ac31984d10c49047603188ad115e04745df8c3d185a0e4c13687030e3a1cc4397872718ae248424e82592456281c1ac92a51b4e0e7c1d38b85180e0ea407586330cce075c4558ccf040e45b45f8842f07921aec31380b506da356408d43c9915a22bc61e88bb14ee42dc643426d872622bc456811d185a30f40318fd504da0f2460d866d111218e431d8105020624844c68a0706b222ac475889b03fa0c5c2a4854705390f261c988af115a30f429683c9010e041401743c9915e22b461e811d185a3f54296804f04da0e4c45d83c90a4a24846978259140e0d646d3859d11de22ac66788eb03fa1f6c18b829c8b3b22b44578c3d023a30b4697826d11761bc21e4c26d00c622b45df88af187a04746168fd5170a0f241c9822318d6167468f866b11e2040c31c8c71140e177c1ac82571dc21c646d3816f11f6301c9698c6d1e061efc695459d915a315c136822318d602240318bbf115e30f408e8c2d1faa2e141e483930b3a2fc41ab871910b6177c439900f18da281c3df85f51cd229ec7338ccf11162044630459d915a09b41118c6b00c62efc4578c3d023a30b47ea8b850792098c2ce8c6d0f7e39a453a8d290cd2301c4798c710f7310ec781466987921efc7348a75136a10e453f892714f6399c456822318d616fc0eb8dc920ce3fc46ed847b11d6354c42d90648b3b16fc33483c9115a2d6c56588af187a21cc4778ee118e2312c47e843b0d823404603837315162a3c5488e5f03ae2d944db8a33124e1c2423d84390e9a376c2f78d5284db018c4568bbf115e30f408e8c2d1faa2e141e4826308ee125c24e848d093e2fc44908c07085e222460d866904da19ac62b81d720ce275c4ea89db136e352c69489ab14660dac21c88bf081207cc2ce426d915a22bc61e811d185a3f545c2849f093a24844448c1b0cd2013c2df848d180e125c5f8847700c62efc1e4839316b62c5c56582630c7603ac0818397073a281c0f78aed18ae23c4638826d117e1e7c3dc9281053d2bb6334842f0792075c83389d713aa276c4ad89b71a9634a44d58a331bbe0dac45f84090b3b0b642ce48898cda495a2cec8ad16b62b2c3df87b918da0884477898718e224e42cf8ca2872722b408e8c2d115e30f40318bbf0726167423b8497093a12345f88f891a92301c2178fd50c720e5c1ce83c3170a190c335866d18ae013c83389d7136e352c1b588bf04161e7c14f459d915a1674603888911e631c2444c8ad115e30f42ce8c0711fe315c1ed8063177e04746168c85170a0f2400c88890e4e3e24625825916ba0cfc36089970c662fc444d837309ea082c0278298911322b44578c3d00c62efc08e8c2d0b3a301c44488ff18ae32145c283c90726006432088eb0c720414129866d18da306c3df8e6914ea34a446988d11e061b044118c6b18962bb4630488991fe0f6c642801b085a)) (q (ReplayFast.packedGroup 6 0x48945c14e418da23152666c35d199e1cac7208ccd090e0d7400b910f083e10540ae86af115615e40fe91d50fb24b927bccf791f1a2dec3288c289f1b19143258b809ef330e4612865b16f93c369668edf924e290a507cc39184a31045078c3e9db33ac472fcbd111662f62720ce410af24b1a720c6b5082a2382666cdc9199938265e68bdd17b62f6475e8bd49b931d8402f4daba55a31f2666cccd082a443a6c3cca3119e2ff46bbc6d11805352e0318d2b97be22dc6214d0f80c62f12666c72b0f3e1abc243890b0e560d74043801b0af2161c2e8846f0a12443c33f90d1083e22ac3ad92590df6037c0fe82fd064e018c5e28c6f18ea319c63c8c7d181a111442e8dd49933018c8194b598b762012576c1c1037610aa53fcc710d8e312a53ec1411e5a014253bc7c91ac129d611a83e70715273e31e863b0bba47c20e6c1cd0e8e06b408f49c786a246524e0d10f1d461ada4bac8ab06a60d5401f49718bea49f245fc8a9070d22f61148ce08f8b399c4fb888b1b0e14ea3e0c6710de2037c31385b7051e002c3dfc23107151e8e0ea81d713811d6633891ca8e83273c24146f181be4aca358c1491f51198e0c5816a80c7018c96a460d88de157a2d2c0f7016515a624f872311d50f3e40991aa861b3914408910284db06fc1ab842b1e1a0bb4168417d8d8e36d208ec03d074d018e456817d18da0f3c638830d04da22bc61e811d00c622ec2b488fb11d6315c43a887311fa1b444908c2d020a3f541ff8f9c8ad309b418686bb115a22bc61e83cf18e205f4636860d18961acc0a18063177e15a463585a5119a1abc08e8ba3078e11dc24b849d091a127c5f88c071242102c2eb89c7135618e44db8d4b13aa190c1b58fcd117d183636088fb18ad169635786b30ace050c2d288eb10b623f43f48c0714aa2a3465145a588ee125c5f8859d887649242b5d0d7081515a635d886d11d6127424f88fb1242315c3608cab189505f645683cf18e20c3435d826d00c62efc08e8ba3078e22bc61e87c10ad605f460388ff18ae15a436088bf189629d43578ee11a5229442b3885b0b3a10b421d88cd17e21fa40d2880118d516762ed8f0318d61ff42c488791242453c45581db86b201fa0bec8ad00c62efc08e8ba3078e0f3c638856b10fa0c341368b5b159622bc61e88bb0946111419a859d13ae2a2c25684b51e06328c22581a102fa31ac2d28223126623ac4ba88791216248439a810503b63e7408883fe8b3b018c4568bbf079e31c4222811d17461f0418686bb04da0f1c4578c3d136e352c1b688bf016a18342b48c2d2232315a2b5c477092e1274246849f17e2301c490843b1f662c544ea8c611a5226ac7818ca3081231ac40782a510ee35da1e7c30d04da018c4568bbf023a2e8c1e388af187a23cc60388ef18da1f041e78477092e2fc42178fb313ae26dc6a5836d117e02d43068569185a2d6462b43cf915a09b44798c07023a2e8c4778c6d066a1f0418686bb00c62efc1e388af187a23c44758c5710b615a445f8a7b14fe399c4939107111a1d044078e0909690c36456856b18e2343c1e788ad04da15ac63888f3180e198c62b88af187a15a40318bbf023a2e8c1e387c1066a22fc53e8a7f1466249c56084ad096a2e140d08fd3061a19ec7208c1a879f22b4136856b18e223cc60388af187a16746258063177e04745d183c7085a4b4c2178bf106ae1c6493881631242177c2ed86410d5e0f3c3728c2c8ad722b4136866318ae22bc61e85690b3a312c0318bbf023a2e8c1e3856b180e123447e8c6d0f8222fc53a8d291cb2234c65c8bf1085a31ac1ab842524e2088c0b189208ad722b413686630ad6315a331c8ad0b3a312c0318bbf023a2e8c1e388af187a2be447f8b85180e23c463884451b6a2a2c4db836d210a02d488f8c2c8b3b22b42ce8c570d6222b42ce8c5700c62efc3318a751a5236d447f8c068cc722b42ce8c5704da018c08e8ba3115e30f447d8c6d0f82198c5c2866981fa44a2331cbbf17460f1c45f8643117604443308e69185a306c68f86390a3e14840828103140e24844c68359093a46a41cf459d84da018c4568bbf023a2e8c1e388af187a15a42ce8709061a19a460386f114ea22fc3e086628de322b42ce8709061a19a46038063177e34a472c8eef17e20d5c47e8c6d1972208c6358d7518c119a6456826d0ad722bc61e856900c62efc08e8ba3078e11146da8a8b152226dc6a5892706d622fc1358ac10ad62e12186c8ad04da22bc61e856900c62efc08e8ba3078e2c5c5658c7111e6301c18682ff093a23bc4758c6d10b61f0419a88bf14ea29ec53f89b51cce249c65d91071f021cf422184b4861b22b41368c7111e6301c4578c3d0ad2018c5df811d17460f1c4778c6d0f8222fc53f8927061a23ac38c84771f662fc2186c3c7115a31b43e088bf14ea26d465d8a7f124e29ec4918e671a160cd45ad8b17159622bc61e885b220e22342f9873d0bea12d42598c1b08863e0449c830d14b609bc10d8369106618543f28c2d111221ea2cec8ad115e30f4136856900c62efc08e8ba3078e19a45c286f1117e1f0463688ef18e21674516874703ae23f460346f194ea29f42ce8a3318e232643a34669915a22bc61e826d0ad2018c5df811d17460f1c5ad8b1715963f54616856b117e29d453e8d0b136a27142ce8a330c2a) (ReplayFast.packedGroup 6 0x1a9c9b281c527064ad478e937d0b6e136c3cf8509270e1b940e286bb0e564e129c3c7d324f94e0e2db8d9f23d6006c5b480149e3b0b0c00987651e394cc61a79330a70307040de807f06b602ca086c32326d633349c184f5256a1b9431185510ab215549be85b721a61aec26d879f27020434248848f270e21dc0099384821b4ad43729389271e1f6447292b50dca1b9c36e86bb08ee3fcc461810d038206f403f80b3161222a440382a5216e388c8e9939388764e4672c90d7081104360f484a102824c1c9b28081021a22a435580b2a71f1b9436e890aa71b3d4403f538b887610d45d853898d761e7c24f849d270e21dc97c9384a70f3c647f993859c86004400e91d714054e0e2378d9f00324dca9c0d37d11ea49f27c9cf931e7a30329bfcbef1a723012666c5b70a1e42b428486e70d720064666537da6d60c8c2db90d326fa0714353872526ca0054816850d19f214229bec3230b6e434c9be85550c714df62db850f0c3a18e29bdc463070912e625c8384a6f3432c35c536b91ce0c8c9b5936f8032133c9b9536ba6d64dc419192b50dca187431186e70dba16dc28485590a8e18e49b7937525961f4c3ec88f9094207a41a6933f26ee22ac3b38e1b0406081c0fe810905fa33dc236537786b20d6c0415367a0de4d9a9bad3711d4600449b9d30f0d714dc604381bd1d461ae26c1cd8314f14dbe191936b0dce02240428ea30d7238e40b3536d98ce31f48eb8c78a6d70c8c6cf846f00324c3c47386b8a6cf28ec69488cf218d4c3e0c68ccd837a059a191d3670ef60c8c9878ccd11d2201c20d8d74999b0c8c24b930f199a47e4660803b007e340c76c536988b60e229b3c8e70d5e42b4666930f064633048fc803f0076155431f92ff892e3b62191d2cf261e0c8c3bd8ccd11ce4c1c3598f1f02ce019c93388e5100d3c7e78f8010a5eb475493643238646333498792cf19560054008902d007e340c855c46511662482592c6af0d6642b488792f4864733349878b25259e0c8c9b290ab0aaa189c88788e70d652c9623792ff26ca2c943578b690bc247ac0359268964b11bc592536586463e3c9345363a24e22d4490536199824ce4357535f802217648f147b997ee31d463e8c790f722f1271fc3551c7d4d3e60e8ba518d630fc9a78b86a6bb234c3688c2f1e0630c29adc6410c7219f45a25351986631d49a88c7ca6b30e2c88786b6a6af16ac2678506a64f18ec9938638a6434c8463a881318f14d5669e8bd0a6a7102c5fb53519842317463791df18f14d3e28a905aa69b0d3c8f983a2a6972fcc4098bf4a61f239c9875349984a4d1e4598c2ca68b2ffc9a1c8b3180d4d06217840aa67f04e41cb8140a67b2f0c5df8bb317762f048ef8bb4a6770224250530fa61e1dec66688ab0d661abc0589338a61f4c3c66689c102ca4ce496784970d5e12646548727191e449a99ccea3099e020a99bc34f070d45ce8b98baea66b19ac99553338d6a443c313533187a62c12997c725265b00540088caea65718ec994c639205a4c9e08193258a4600fa991c0ad02114c860318bf70b3a2f12987c8e7261d4c7e1f58384a61f4c3c4e081bd221e1abc2d584cf25ea142298ec01100394c6e32b8c38a6331074455531780223262647c8b708c932266448bdf07563032644cc89191d2c9635b801500222c94286530f88de4c3a887c0a9221d431e6348c77218e31ea98acf3b11a14c06034806b08e13ce62a384cd0a15333679c8ccd259e4c02989cc05088a2ef2988c8c31e813ce666692cf00260c6c1918f390ec2201c751930f91ce1aba985c8b318894a9e5e58bc917b62e4421a92a6a6132f7445b8c40a59f07140de86b29e734c240428f39002e4c2c2aa92cea61b0cd460252cfa59e2702985c0850036005c284806902ce2702837cf3b20de31a2984c765260d3ce66668f39260b126424d8012a6031264009506f98ee204463d4f398036005c79c877b0a1a11bc034906f0d5d3ce666693010a8e155479c87870f9a4c147519307002607149838013038218fc93e530786460c6c40353058d5e0714009807d063608241ac87271a953ce600d850d08de4bfc0348f38a607249c96653018036141c03485ab1e724bfe0e281bd0d693ce600b8f38a5f3127c24e8012a59f443c3135163845601b2887c18902cd194e3298c211886193462e4ccda2c6333404380170e561abc88785790bae059c0c492cf25eb155431352cf803614243b08627259e230445583591a954bae63e88af18894b964598c42a5ab2fa44598bf0a5a748e45df52cf9a0622ac338835919d1458e00d91630ec21e1c65485790bae176484485070aaa4b2e31c927ca58f2e8c5f88c071f662efa956cc6f1752303463a8c7d254f0cd442e88131da503a609e813f031e03a2940cc5717e2301c5df9067170949f60319233a2da310a8f2c8b518e1473e6188bc31b9e2e228d4c48d1215465e2aa91958a8e18e28b6c063116631ba8b1cccd010e006c00b850d08de01a40b391289c83390461551298e561ad2666c35d199e333400d91290fa614242d58ca8a29f1dcc7ab8bc104362e92894c01b0e5632a42bc85d70a12155431c84971a95441e1f692caa1c30fb41c150b798e242be45a8be0a0bf310482cc8b318d940c6622901f916631c2807cf69170d3f366368515183d3ea612f82089f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x335421a83351ba94fde53a87cd0ef636949ab8787211201a469888aaa6373edc5f28bf917da2fc45f38bf527ee2fa27dbcfb718264c6c6125433a7d630b29fdd3fb188950c645a8bd4a85f31ec3688c5aa7d74fac6384f1d87120e0c1f780e49a631adc4bb8e7894eb043453a88e91e3a34c4281942da84a49f2a15c8fd181950a61ac835b14bd509e469938b175e36d45f15425a7363b842ef8524a8474e2ca008baea84350748184d319a6249f2a0fc35306aa289aa0ec8d3119e3adc4098bf51a72302a38ac7150d5d506e1cf8127074d506663b8c59236a30baa0bc05d205a0e92a0ac63b2827177429252ada55a31e29bec0ad00754ab69568bf726fa31f2a08cbf917da1b445f346b583861ad2a07c9f71fcd1ad60dd86b4a80f037431351b38b0e46ca696c03b007a34b2a02c34f07aa0e0a9fccbfd181e46d46014a759e3a1dec0868a7511c223bca0394051382062c9fc540d91662fa2a03cf0d195629d447086b30316432ca03919724f9373e45b8c3c880f101c49489f08cab2dec5cc8fbf17f9192e6148bbb1b9e2e02324c649188630cc3258b8a8c931924612865516f5502e60391f717450ae6206840b06120ae2a04c15700d94fde2fa8515236a343429d4a7594ea1cb43598f1d0376021c9fb8503280f1494681927ca80b1cb488fc085010e4fca53ad3f714ea1c5c359910f223e49f2a01c01102b64f740365401888a2f8a9ffd0331162449a53ad40127ee4ffc78e85030a0a1dec08688ab12163c3465586b311d6443c0588e0d10f21f8c009902d14ea34b41b05401a7fe21b40868ee124f94ffe0868f0d27a94fde9fb927ca7fb31bc45a8bdea7f730e43688c24a7f339e445553f78e4e1abc8cb9356a7eb302c23c8bdca7db4fb45e753f390f623aa986d30d17414fc63b293ef814e00ea9f6c47917f94fae3688c56a7d3201418e880aa7cf21e47c752b980224ae29f2d2c901014ae672189210026280c00e882325714f8e554813d07e207a29f0d1950fb54f7e5fa8e5917854f7643c82bf100d4f6e0b0807e83b70d6c0ed53d98ede4f5e64b9248a7ab23ac9e686aea7a71c5431c53d1a4922eea9e7d0d321694f362ed8ea2a7970bb41c453b1a7622704313872d221d4f2621d840ca5931d949648806a78f1d94161880aa787055c0b093c300d94f1631e88ab02061d9401d53bb8d5e4eec35b53c39fe601fa9e0d10f07114efe206840f2716303c23c8be0a77b0e841cf803b04b640b29ddc1bf221d45d662e8b8b0cb630ca584c141161245d409e53b98d6a1d6c0d99332a76f42b428485b70d5d4ed610d8bc6a76700440b353b18d5e2c949c1c0871d453c7678e91958aaa151c85ad39b24f93c7685685090b6e1abc786c72724f910569bf88d31d2a3ada208d0b517750c8e38186b8821b04349c19195021a0c8c2db93af0822105419185b7232a4ebc08684db0f3e434c28685090dba1b9c31186e5256a15642a887d908ee1264243849b1e3207a478e801121f240b4721808b206e00745018aa910461dbc786902a882b0c8c2db9195275e043420a84118ef61e1c3e79089256a1264243834d082222aa20ac3230b6e46549d7810d0d76136c3cf850d0a121b9495a87d920de125c20a90b70ace233c73eca8b151a38d452a876f18c631947ad8c60882b1264243834d082a4e7c73e88aaa73f0d449cf4415882222ac3b382c1260a0bf439584150d714ebe3e387d30a1146568ca810d27074e0c9b884d1099e4c629d5c31b062a0bf298cd3ab26314eb635c818d0e014e0e26884cf10164c1c64a841f0d7207149c153ab89321cac00a53a9858a202a98cd3190d714dc60e29370a7431dec455539f86ba08f2997c013265d465619191950dca1b740868487273e4e843e5890aa743043424b832311d2465424d939f0ef6140c02886dd090e1b9c0f486230b6e1e1c9b483fb02824e846a553a7988a22dc5f053a18e4e22ac674863aa73f0c8c08688e90b6e434c24b939b1a953c6639588771e314e6e3938638a6d30d449b452ff838240b2965cbdb10262f728cac323021a34c497f4eb190ba46aa208c41b08220bf2698c727232923a630e8d30821b4b2c086877b260e1e1c19185b70d7623a49cd9373273e1f1c3e790890dce1b9495a88ab274e4e2475884911e3a4e82758c47708da0d3417e82a51c463ac49c890b69d633ac45e45391a7164e429c4d39d27114e9e23b849f091a39dc9bb835906b641dc9358e432716287400e89ff1f664e968cf88d291d31a9c4748804a7472fdc72c8bc4a7430d8473c8d3500214e7e9cd927ca73b22ac7a8835500fd4e6e965810d0ef64c1c19188ab26e6465430e92b50c7607040578f1d00754dce00c858926e546566d28d3123294e66370806ca72f304c61c8c3f187a477c620534ba72e4d2c46752cb91ce4b2a9b7c35306aa32ba965c32326de4b2a9cbce59272b2f0c65c8bc0a71f0e241c183d701c94e1e0cb819907114dae1ea9336a5970c8c965861d0dce0434281877b26e24dac9c386391db14e2647c84a094eb118c53a536b893a4daa9c3cb49115639e435c52cb821a1e1c3bd83231b4a34c42a392ca8c9319843248b7ca70b0d3c1c452cb8b6e4224965537d886a30329bac3d7266d4dae9ba937711550436191936b021a0714353936526fa32549c1c5e100294df69b58323021a) (q (ReplayFast.packedGroup 6 0x4676393919d15494d7e210880a96c32d8435686b49dd30d7477451959e1a465235ac35d0d694676396835f02ca45dc9af5195a32a08fc35786b30b0e33040b1919d19314d3e12a8324a32b4d3ca0c823f021a27040b193e1232a1f5c8568ca9002621d4163825506820c928cad419232a1f829f0d41927c150be63a8c7d271e319aa0cc23f0ef6017c9a753b58d5e1acc2d5815d00d94d3e11f93611fc2478c8c151a586be22aa85ac8b517b534367db934f1a1a50627b9c8131b823c0a79ccf7310f53c7613f83249ddb4ed45d54a0f941e3112742d42f186135f62228f0291d331cc60491f717491ad6166842a8a1708fc08683510a161ad42db8623256a116c77693688d6b35f44608d7d047e142c474810d0c4e3a149db90ad0c4e03641a894250e561ad476c4e8581c223a41a884ff08b601b421188ab05820b143b34d7d847e142c6be85550c423a1485693b723c63c741a887e11e72089c8c14f398fc2493439386929e3b142c6be8555047e18847428751276d3a163c38d9f8a0a4da26bec50b0c4e03648c1823f0a1604348e5862701c203644748d9f0b5613fc02787e112ee3a146548d7c9b3f0d446cf4e8586a223a43ed84ff1b3f460c22d92bd00d935f61a8822700260b1c12a834108460df414c48e986a24e82285c23f06a2043428585b711d2367c6d2845b0f0e151c3e68e5307120e0c9c381650d52039409383d70c7e352a285c23f06a235f42aa93a10a1535f611f810d1afa478c4e584db0f3e4694286850b1e7201a485a87d30fb223dc78e939b1d093c765b08f1d085a114ca1bd06f236a1dbc65f8a3b151a299498a8bab18e231ec63b8c0f10ba3b2a78ec351084607e478e53f78da230ba8dad06f18c231a46328ba1180a318c720885d066a4d9ca1b4e8594e6280c00e8a5f146a29e441186451d0a46d29c7cf57192e37b285ad1a51e7242d28d2c23f021a35f48d287c70f9a23dc4e584db284a4e3c7db9031141e22cc9eccc6d185a31ac9f58e8aa71f478c5b08aa48d6b34ec1ec86b527794cce42e8ca6a34b08fc0868d7d23c650b43c383510a02116c9b484231ca6057437d938f058229aa6bec3510b5611bc22d87870846394c9b481650df60b1416093389a634eec3134d07a7de470253acbdd17223ecc5e54801a77627047518087221d180e30180870baa4cca191cbdb116a31aa11fc23f11da29d211fca7527ee0c8c40088f9047d200685685090b6e4eec4608626847f0c8c0868a7527ee23d469884db0f3e1f6411f8d0717f108fe53a87d9021a4fdc19188f51a6211b426d823f0d764ad44008d7d17de45cc5f88bf521f62ebc5f18d43192e0d1a6bed427151638d44db90351afa31945d38c0b1f222f0a81acc611746301c7c88bbe9afb1e7ca1c8d7d20de453c6318ba1180a3ac45de4d7da7ce4f1c12e91a520ee0d6c50189ff1f222872400c6a7100223ac11e93cd0ffa07ec455423f8fb2155447a8d3109b64ec431380b5047e2fbc5c9917317e22fd45d78be31a8611141df8d7c847f40d46368c611746301c11f8bbea06b40d46328ba718162f0c682c21b1a0a3e4281ac79f206a388ca14882327b150f664b876ea06b40d4055835914062ca44ff8a1d07522c5281ac8ab0eca4fbc46191c09a6340d485685090fbe01a42db930107da34c49dd8384a06b151c2aa939b0fb240d431192a71db150e68eb9429916a2f5a953c34f07b24cdc45581fd160940d62a885470aaa4ec43138f191ea203649f7808100fe281c69d88b5224d0c8e53a88f906453ae64598c38864729d49fb877b11561f343e787c70f0e043447b879f287211b481a86bb11d21b9c95a942510024b541919429216d0c8ea12905f287a50941918e231cb22a444938eb928924b1a75cd2a706c202c435c872d0e5600449ee8eb8a54f4f1c75cd2a7288e22dc75c8b9a86470e341ac835b03b62bc450e8a791cf217d4326832320f5200635388eb279a21e4400944b869a0bf281aca7527ee1dec3e387cf1156043447b94390f9a136c3cf88c12069511e96a94472893301c23c8bd8a88f4a9c23c944591662ffa81ad4250c4e02d481a8be517262fe45f68bf117ea2ebc5f48be30a2a17d43268445288940d6055903514be0d6485b5035a06a417aa20c8b3188140d69c580ab016a40d45d18c07140e2efc1df835906da2f644da89d515e940d69c580b5287a511c7119035116a2f4281ad035172e2e5428a85f50c9a45bca205035a06a2fec5e585150bea19341d69440a06b22d41df8bcd06da14542fa864d2069511e05580b5071a41dc1ac8af113fe287453c85150bea1934a22c3bf288340d41b6543d98ae50c41ac835b146950e673b8dbf06a629ae8ac8a6aa7ef29d426d879f27ee367c286850b08de3ce42aa87d30fb24e6c47c88f7287a50e4a1dd43b17de45cc5f68be728822fa2a1dd43b185630d48eb8c30a87750eca228c69175631145e3821b28815116a138a8b142a3aec61d9443a3ae3102a1dd43b18b551063228e9aa87b23dca089439287a30ac61a8c2d186250fe5cc8bfd176a208c688543da85e50ec3688d0798d22eac6078bc70436341c7c8543b98be31545cf8bbb047e300aa1cd30100d234c403588ab27760e240fe83e8a86b41bc9f5942f286a1b445d58c0f18ee431c19a885d147650de532888ca86b317c62a8b9f1806) (ReplayFast.packedGroup 6 0x10ec20443c7878e0f445b841a38346047a9e7c34f1cee1d7c3b0877d1a0e22fa9e0c783021933ce679836ca777050c9a953b194a21fa29d7d2b50d654e7e9cf8c22a75b126c64cc499002232629c2d3851e1a468a9cfcc110da2305a9ccce771e89326624c849b1931435e86b8ca8a70b125c7a25367892a124c00951e986be47a29b0d2b50c55345e1a881651a2e33029acc51f09b14c8e35986af02ba15f4036531b8d76159c357530982ca330488584250d724ad495e81990b5a1c0264fcc9f010540ce0089032a36f0d5c8db52bd8dbe4e6290cc64101f61a528f5d2190471473e5a48640805f0054816802e90df161c4378804a36b1b7431251b38c4a18ac06f8692a35f0d4400b81651982036468b86e3046e4da28cacd2f1fc143f688592b49cd30f447344243841a090c4b550d78b06020a869c5830029422603590fc9fc314343204d178d7216b422d85559ca610a418d82d08a1f1d5431c450d8ebe1d8401d446f813a39bc749423f802a058c35c410d8a1a23b4086823f08de16dc2878555279d1436086823f0a1a345c47b8f769a2f043411f846f0b6e434c2868d171eed3d566068445178908fe7f088ed1fc23d5411f84cf021a143423785b711ee4eb25b0cb6104b93f867aa823f099a133c286927924f93d56086850d08de16dc7aa87cd11ee4d5c47693ac9eab1dec7418f4580c64ff279fcc290bea304268bd27d08431d549cd410d8a1a11bc2db86bb021a136c3cf86e70c464ad43728d17234623ac46188f91e7e434c96d8421047e006426786b90286059c043808510f632d415282ed05d60e2c8188f551e8a22cca214f4598da301c5df8bf1088a3d148b54f55977a2fbc9bf8f45a1ae4f22210cd170a1a11bc2db8f3f21a64b6c08688f91186468c36e92b50c461b9c30e8f450ab213d43ec8f5502ca058c0f48141264610841d08ed888434e7c1ae841708420204a254f559eaa442c7bfc35706be45648db4f45a3aa3f8279fc10d1a2e11bc30e87cd09fa4e84a12823f06ae3b626ffc231070d297e9b4835105d6297a68bc46f0c3a16dc9e7846f0c3a043428184fd2859343601f803b0c7d2a96176880a8a1b1c9c286464b974e31ec6328bf517862e2410d83c506e5143678688ed0e5a1cac0868f0d11ee465423786a90d4e16dc35d84db0f3e2a943808067032e066432591eb0a1e14343ec801511f24fa48da906f0ede290465f8d17151a3434a1d8f3f283a0fbc61a8f790c2534368da906f0ede32fc546842506a20d5ca1b90b7272a111474a8c088c9711bc2db8f0d11ee2a943808193032e1cb439591950d4e136c3bd87870f9e1f349d0908911f2006400a93e91a1a3b6473b864a9a1b1e7c7db903100a2064c0cb86bb06ae3d1446081391a1a4d247459308954b4654552846f256a188c786872d0e56043447b86a90d4e16dc35d84db0f3e46bc11f80190036134427a801511561f7c9f3833b1efe0fb41188dff07153dfe837870306c24d9c12c8a2d11f250844718a8b151a0c9471a8a55054a1dbc7bf8c1918aa389463251afa2160d5c7aa835f11524ea48d784f514d546be26d879f0a12005415e84271bff10b483790311bfe4bba552c46f256a043435493a109fa08fc7aa835f1549465647a8f0c96c30c645b0513ba20a2a2a7acca331c493d561ae82c1085511be2378019099e13447ac8f550d5d0dbe1b78bc69ed71a248e54f5991c21adc4bb88ab082e278a7aacf6b08de133c268850b1eaa006c00c84db0f3e44ec47b89c10e5a1c9c9dd8f5913c6019c8ca91af09ea1f6411d88f91db24e1483791b50ede290c4de943b282250d481a8b99176a34445fe51af93823d64034850f11824ec28cac72d138200647ac818713c623dc26793bb0e4e134400d84db0f0e13dc27e93a1232a39dc47c864b8f3e1f3c32583e5118229f28ced35d233a3162325cfb720624c6c99e843b1a1a46745458a8d1522285473389270c964fe48e78655244a3da28ced41d1e063a128cac36111864d6289dc46f0e4e44ea1b7cc23186a2eac6348c5f06de2e3289dc4d11fc33a0c76c4fc797aa1b445e74fa9a7ee31627b5c8f51eab11bc78684cf0d5d39f64f193c0991b117c4704b6186260bf252fc45b0845288e12c8324877732341db83bb1729142e4bb91b327d20052237d195047e142c08684db0f3e2d847e3842d1446330435786b326c24ed466885670b563a8c20c845f05ee4ebc0448f55276e11bc83785550fb2189c52f8f6b0406506c85b8e7d26293d563bd87cf14bd288e8ca88ed047e3f1c5b08fe10d6e105c0ae91e3085a4654285810d14461c9c9d088ab04063ea47aa850c9f533ea42aa86271ed6506c76c4fa98a123d5603588f908e9297e7418fa894473f848f184db0f3e288c50e8a5f11ea00748ce93151026325c7aa4fc796c2465411f850b021a23847e39361276a0d7495e4fc789b63f848f189770e5644ec1ae8fc7002544ee3cf8a23143a297c47a801d102646747aa8cbf151a328c89d519d94460074409879f0f9e281c8d789fea24b081c4554b61847e04348928b610d5e334447587fd11552d86086823f16c24672892d195047e142c0868ee911c24f8466086b31316287401d807f007200fc52f815d058a108c1ab864111ee23e451a8a71224a230446191cd01c62824313922514e54f86086823f1dd2))) (q (q (ReplayFast.packedGroup 6 0x4f04030879f1dc2242c25d84b72952229424786e7256a08cc169880f0ef2222c4558a651cf2294435c94bb8ace3d6aa5cc5212735500e65c8c6aa70b4b24a0180809caf1d74044858726f6203472b82ce8e273b8438994a9091e152c017537b8b0e2b728d4d1a911d50b4e7f4879105a60bf2935c84105da11c278bd26b01163c5c8ff51b3a6fe461e46788d321f6208c21a8c0aa2671acc0dd854a9e2f004400991331405381e1f3937a96b331b4630943324792c962c08b5894531b8c373866d12af152c9cd90cb0a3e381a44ecb25112d1c4e24794a920591b862908f168b7f16ec3574061a70a3c3447780631e8a1c4c0318061113a21bc63a85bf01121b8447e8c0d18fa2fdc61988fb18ba1f2461086570f962ea45b38b2315ae468c23b8957178a46cc93e49578da234e45488927150a24a454589b7142a0f4480b83bf1fda3fc48c382b3056a4042370c8ef00c61b847a287138e26468c24f90328e2712748d146e190e616fc044808700c631f403093c10f921f2c5d488fb11fa49f46068c5d17ee308434b862f1dc211dc45284a10d760e343708fd51716075c1e590430086275c4ed895b1466048408f8747039a028438980f112ae28a2a5bc49b28c601faa5ac84910a205749d7486f8eba21baa57cc2d27d65192a53c1b3030e4ecaa42c18b08e151562d686b8a777410421d926aa55721b441a8870a36752a4250802f1cee4f3c3b083d70d2a4c9a452c6b30c5606f48874897914a1aca169c76105a521c63ae93070faf201c346879080c33c3403094af1e890b8651d8d2914a20b82285c5872909018647788fd11f6018c5fb8c7d181a10d46338c6f16ce2c8c56b879f18ba49f47a287272346227444b8477093e1274819850b18664aac3688dcb18ea5044a178819253a2a2c54284e509da308471a8a1512521f5c30a840b1752028c0ba80608a17018c7a2927d0e4e468c24f849d206616fc23b8c5d17ee31f4606843518ce2d9c5918ad70f3e22247ea87e118422e2c131850b18ea50bc6f684e915162a145488e351252249c8f3840b0812419c16c82b3056a46cc10f450b8e4e3f545c5849f093a40cc44e810d08ee225c4518c5d181a2fdc28588710b0e34dc95a89d51012443c175906726d62f12955c58724d2422435751b3930a4aaa825c4351a5226ac8ff8409101e412a754c49d2065142e28594550d664f0c452d10f0c5521c644e810d10da2fdc63e8c0d086a34a44da89ab1a721aec28593bb294e1cb44738ea910e2289c4528ba91f22510c5e248a59146227408694550fae46cc23688a4a94f1acc0a194a726a54eee3938ee10d6611dc9dd54b396b620bc5a154b1984a30e49458c44a95f125c8d1515f90b61c62170ce951eae37b440c91e7004e1684216818305c2108c49882a513fa1fac8af87eca1fb1aa487e4d17a112345a7d4cfa918ed52b69d980151c0d52ae869858ca9531c9c0e081bd294a1ae2a08c415282239047d4881923fe2ff49458c02a94f11dc8d154a58a96473a971c499196e020278ed38b11a1229604088a500da035c31548a5914a4b8c15f8f1ca5c70afc971450b8ec6162428554a399ea10429b0c06726c10dd61ba8f4ca9431d1ca4d549f988a4fec5ff8d3917d1527607b803aa937300c69c8beca577239c95d86b8a9330374921509790ca21fc84b8c9a93bf030407749b1a2ba277c4d85497a5461b4c07754959a163f62a49c77101de1dba333d0550c4d1986333866118515246359854b015a278aa47c165010552363438624a9170bdc1798298a913301c1e18bbea90f18142ae548595ba51822d2c16506be1692a41d28f256951e6a3d80df284251e495a5481a8d64ad232ec2550cb951fe0c7819107093b8e771936ea8fb2dd45bb8d39171951ee34391caa8f34a3c08642b790d20adaa3bc35d085151d618d8424a8e70af42115435949e50d287cc01521f1469670d91a4a8e310bc9a084b103aa0542a37c143268134b61ed87b31bce34b2a36c09501221d323d9c3590f65325e36e866b0c4920be04a808f1696145429f481d903a325c41745a581a61692a35c45904620d441c1546981061632438c76510de21c400943cd80361d8c1e6487190e24b22a33c7630b122b72a32cbf11a72301a984cbe51a722fea925c35f2612492c00845f9941a17e265bc76506ba32daa31c35f261117e664d85f9039e1d22a30d2b513154d663b1858926b1517e41b85810bfe13fc37185bca06f004481b545d80162382a2dc0eb023551661e9834f0a42147c2448de727792ba63b18ae8a8af2b644c554558b0216f28fec32f23f946d633f91b49c631e7c26d8e31021949161759244a8a707543a65221947634a491054518c561a1c82a544f8436479a98dca511a523a5498d8cdaa89b040ca25c51f007d511e24483a0a4bb01ac92e544381b218aaa1dd43b046e2b64827543b85ee20ec3ae822f0016160493646e18dc2194aa1ccc1b18da37ec62b543798e631647de888aa86b159c3f4542d8d7206346714ca7886a329aa10c6871921506e07a803a9a0f0d3c3c883870ebe1d8468354198f0a20f48dc53f981b60e2a2a5c6410a9618ea663c9b51a52492467a880f198d4136497904c8dc3190c31c8fd30c762d247a486af0d721b8486553f7a75e4ad485353e19b7e281a9b0c0e126c1068e0d681a287a3) (ReplayFast.packedGroup 6 0x31bc030879f0fba051425283e711e60512252c06300c21b8443b887920661f6c93e854b060f04147a2414580c6018418386970f3e31e45fb87dd04c630340a288f118ba319c63a88110dc2532c42d8c6f0fb62c8c56b89570d661abc44e8143221e159c2ed8c331eb621ec5298a5914a20bfc71a89b7134e29943b8888d1116082c16e84a5178a4daca78927c894b4d0423e84a51fde3e024abc061060e1a5c3cf806318f22fdc3ee8263181a051456c8b250d2e1e7c031806118f22fdc3ee8263181a0c1c0a286eb0dd223c437094cb0fb62f144ab94f324f9255e34b879f00c231e43ee8263028a1b9461986bb18ba1f6c6e5927d0a9603ac07e8b8b292a256455a4307860e018c370887910ee40cc03087db12ae3d444d88ad911b6538c086935924f926c68fc93db0d65255e0318c0d0dc221e443b9033060e2f1493e80610fb6018c5fb91330a9603ec47886e5020a2e2c62e8c3317be11e47fb430780c61b846068c6700c21f6c3ee8bf718f231f441191ff15163d14485887910ee40cc24f8c671c6a38c4183806726f222ac93e935903b51b8603180610fba1e7c370895711e631bc1f3cc7d0946319c63c8c75102221745fb82630d2e4c6c532888d064e26c435d86b30d5e159c66d8a5314aa38d45468d430f723c0c10583e7085a0e2c88784910366130a4d8cc7918ea21746338811111a222c63e936d1972166c5458a8d1c6a29546a18f5b19ba0b744d84d258c2a277e06489de92af01840318bf70d2e1e7c63c87dd04c61b8460681450fb6255c99d927c964b119c11894051e8926265028989043d255e03186970f3e018463c8bf70fba098c3708c0d028a1f6c37486eb1a4a2c9493e94a912ad349603186970f3e018463c8bf70fba098c3708c0d028a1bac6338c75102231bc3ed94eb1a4a49f4770854b1cf60e644554d2595b2217470d876711d64c3c10381fd11b6237c35c82fd0ace0c9c7ad8d19911a24765278a62828b319c63a881118de21745b38b2315ae31f48ff84351baa2a2c546942f1ee653f41998e351cce295415a8d4311163d6c2cd85c122ba28144c48059123a087c23e81450b391b8637088f300c634646558d249d534f0c9c290329a4b3d14592d4ed164934663708ad91086018c68c937b27ba40cca768f449a331b8456c88431fe61bac03194d3186601843ed87dd0ec623ac51384771e8a30344788c5d17ee3464a7694ef178a40cc0f48ff70b0e2e2c35c83e101ea443c77a46e180c601843708cab0ad23d122b5c43523fe11e42b54569a35215a4592cea911d51b860318c6700c231e463e882317ee1f74637879f0d76233c9b68a8b1c6a350c10594f90dc20f9c6928b25163a118c2c4941f070534964548d2511d51b869cc84db0fba1f6c3b28763121649f451386e129c248ac7a254f998fa319c637806118f2208c35d88cf151638d46a18a851252136c3ed8bc5042a53ec8da8c3309ca49f437094a920660bfca7c8ee10a9622ac1cc8f44a9fb0cb44328dd4a9f701848d48f44a9f31f945918ad70eca1d8c4758a2708ee027c1e889151342437aa7bc84d045a1e42a6dcad911b608dc3c8549197e22fd45f9885d298518d635786b3292253c41a78634a9872fd45c98e1317c5529623c92c6825b1f443578b490d6652949cd90cb0d2a04b4095818b05321e1447053ab8bb6163231ac8e119e21e140c4838885a731640eb8b86852708d49b5428591e63b84a5482850d661abc88794a50526432c0568e7b168a01a40c5850d29e2163447088ab1692006c3c2939b06c204b41c54285a9523b8447986e90dd60a143f1854b21961ae41498e7b12ad0a4e77094ef02060e648698ccf00750a1646f88db0dd22b6477088f327821f44119879129b64eac454876129864654169932705260a1431a83a2a9eb1b9444b49b18b820acc4d88336a9e749ec4ab54f18a96432c05680692506147c2c654db95b23b84a5488db29b54cee359854b2952432ca488ec711c139ee043933a92af152c4ab867b1cf6041aa77c49d11d552a6a548ee0a9db127c47554eb810e00642c181670d7153a682786b329cf0bdca72c18b00d95146a288624a9c74e743fe94c8a9c3152ca7089a3820240b2180c4ad095e0c040cf89a2a9c34d6401d854aa9bf1444574537991521ff49bc91eca9bb2f545e78bad1fb22dca68cd4d911d632ac24e849f00fa40b468c54dba7561282a6ccad911be535e1189404a9ab302c2178bc2a9a71b94359889d23f21abc0ab85810d9e4f0aa68d3010b19533e42e881323562f8a6ddcd2913564d2c6dd8d72a99b177c2ed84d90105532e043808510f5532635c93c727b5531e3aa8d4e9e3721dc78d4307a57a0c1c35754c594a234a47d4934aa4f7177c93d4fa98d763a14a198fa90d5e204ca5d5155815a39ec35c85ad0d65079e9e088970dc64ad437387d11216079ca6188ab1cf21ae45a4858d294a4e6c00c9154a9871d7c8f8858d24f1079e7ea83db009e079ca4584c2a98347e41e6d089079950b63ae93590a9622ac81681bb020200ec35c81fb0fe61e429b7c3cd107e3fa41758cb481c74d64336854b115618a4586936f205a03ec05780e2a433486401790890d5e1acc0dd94a4a43300bca5483cd0a4a4864a1243cd8b1247e4a1683cca97f52f495a93af0c561abc2c086faa97b08cc7f444bb90ba)) (q (ReplayFast.packedGroup 6 0x2ec22a8c12d01c61f349568ed9025a038c3e692ad0aa24c2a44eceb515811546584812d11f2038c3e692ad0f9e1df43cf88b3176e309461c8bff24ee48945be812d11821f3c1f2855110f2239443b8f9d01f2505a2a8c12d07ca1f3c3e6805111d6395c24e849f205a004407440e38efa04b4a5f85510c5e19bc67592db290e4ab43ec91971112147c47c86250c5228a49f78e23256a02d43b290b701c6474c9ee880f04ca2db48b78b948aa304b4a5f877d161225dc3ec81b30aa22fe46348bab178e3bb485b8c5f18d231ec3cf88f9181e3e441df8d11066a10bc96f89b9136a41bc23b892313aa46c4475826f1582230c43c8241171a4304721455196121df44bb812d11f250fa0d9c6dd236a15448a68d1d036622724bbd30b25da25dc76c4ccd888a23ac4608d350d7633348b586291b862a2a69ad2cf113925dea638823025a52fc4bb877d0f3e23e44598be9182630e478e85f515162a3471a8e671c623af44458c3f10b623ac460849d093e18a4232910f1a69531e584944092ef1b749de889d215a25daa5fc77d161204b4a5f94c7255a1f6447b88f9216e50b6a148e2323a650b44118f1d151638d479794d1916a2e42a63ced9297f04b43be8b0911f2521c47b9082a95300445015487825a4ab42a586790206041431c85210a3e40b468688c3093a415a841d083261650fe3ec943d916650ee5448bb6a85b2fd45d38e851786302c10d83bf06e5507e618943f17cd420e842930a8c3730c46328c1f1d0a316c8418bc327be13ac32b80c71516285430d535b8d661abc5a4935aa8330eb458a5049a0922ef287ac5bb10b139ae5b09365074d1df673590f5025a1f34389877d1db13d3e3b08f4ea51f08dc45f928f0f21504603f8083010252b29edd0ad276e043435784f910b2188c9474dffa8860d5406c8dff2569497657494eb0a5143d63be928b1db1341e01f8083290d1df6735812d07b20d3c87a93c10f9e1de492e92b5118218923bcc77d0ef2341a87ac34f025a0f647358b09251622ac9ed884f1c3604349b0839b0ece080c0fe8cf721ea4cdc24f80df02110e6e1a788ab29d6135c1cd84a51a754f6e1a78f5109763d343ec93b7118218a406c93ef007a33da9dec6dd0d021892735c12d1cd61f349de92ad20614ef60968e6b0f9a4ef495688f727b54ab6956812ca7b704b43e787cd16121e7c47c9276a77b04b447b8e6b0eba4ef409687cd27b60514a6088ab0cfa25d49ce8ce91a054f6e9de8ed8a71304b4461875d025a1f349e088eb1cae21c4294941915d20d541a9808127114c76009931ca77b04b473587cf26f30f649e75277a88249dc9b6c8b3187d49de42e881324ee2f945cb8ca717f549de4098edb23be49dc5f6533b86a62782988c75d1ced39ae735928b825a4a2c3ec92ad91820512945c12d16121f7c33c854b0c723b8c25285210a3e22ac47c88c325161d94a689310a5174fbc582521985e20bcc1c446df8b021b7c3574e6b9cd623dc09651339732329c5fe4e6ba61650347358b09025a44cc3ec9219183231946158c6323be315290cc12d22661f645848feea26704b45848e6b20de1e7c8998c6518c62e8442e8ca711f23012899cb09025a39ac837879f11f250445458e350ee2082c76c8c9787b20d3c99b8383016a10b4899921924ee325c5cd8c3f17fe4b0c6535277973e300c66a8ca6a43330bc5cc8bfd10ba329a899cc4118622a0462d4e6b961204b473587d9210b4bb47f7c8b31deb310461c8c13184a3aa641191d89cd73b6425d812c992f1b443229187151638d450a8d430c2a2c9610580b5266d2c2647a812c934f184c69f946492af037c1f7868916111c4e33781448dc307dc01e4489869e12249de4145828a18ea25dc3d91ea20d3c95388ab23821d8c9f7428583ae0482114d43d2515079e00c8106828b18e45a484a4825b01840318145045231e463793c118ea04b414287d1184249f43708c9718ba17d425d94cb24f621ec7358e0d062e079a370cc7918ea31f44098c6f10ba4d445fb88ff181a47fc5468a550fd2159c31ac715094a531a142c06100c631e41148c75025a31f4409814518de1f8c142927d24f6152c8aa92a1094a159c7ad8a55151a4e643dc44a58d5e49dc35c43e7886a384c76788d4850b018c0308229025a1e7c956927d1dc212347a2412d845205149e0806111e20f9c14294cb29ea49f493d887b1c1a0c7418b812d15b2237c46d823305f90f9e031814511e63034030822911e231749e08c6f17ee31e43f18ba9050a532ca7a8c3324fa49ec2a5915525420f9c5e294db0c690f9e19a842f116a2f7c07e8b8b15823544842428580c20514114828524f908a60a293c100c631bc3ae83e710763c6c3c8943b04522a6c45a8cb5100e2f7c43c903303b622aa114c75d10761e44a5e822915b249b42c094e887cf051403084a507ce1f8c93e887910ee4f04a1643e787ce129443b8879028a49f49e094bf0fa223fc90c44a5828a0f9c93e8e570e250f9e0a293c100c60f9c43b8879206612948fc86b30d5e05840ab8581144e01b41168fe8894b018c1f3887710f240cc93e806300c2242c3aa8d4f020a4ff21f3c063181a31f40a2875d17ee01841f391f919561acc3578569028616045ef856b101e3aa21f3c14500c6018493e875d2952242c95e883f26f64f74819414580c6) (ReplayFast.packedGroup 6 0x30c458a8b98808323d430d8c71186a01044bb8bc707b242ba4bbcc7b181e317c5fc8977171a0f9485b4977885e0ea40eb8ff7018e11e41b68be1136a0f8c4ea91f71755010630d8c0f11ea0234464864312ee2e3402091e516122f824bbcc710cfa4c2a020cbf9178e10bc6348c7118f61e8462f8c35011a3fdc06381d7078211dc23c836d11d62f844dc89bb136a216c525895f13aa2ad409084b501d60104193833507420e945d588a925e20d6c12082591eee5334594879d29be21ea30dc8f50c3625dc1ec83ef16b22c64a144b5997e2315c6038b59170a2f6469aca91124e42a258cc61b12ee0f64a1888f50c3625dc1ec8f1322f6023476c8f771f823fe458c8be521f6476258cc6d107de0f648c38a91124e2c646e98b79179a42a45fd4b19981610d458c49778c3623d404688c912ee318469a867d0d1e421269ace4126fe2a444938a8b142a31546028c2b17de23243218b8321522f5c1a78eb51b8618524bbc08d119223d44bb8c2917da315c62d8c03104647fc5458e351b7222cc6d14977811a232447a89770cfa1a3c69a86d11fde31b461e923f183534d604688c90cfa4d224bbc61b011a232432188f512ee1b4469a8bf118da301c5ac8b85104610d40eb8a8f152228cc493874d215217d45ec8c1b069e38bc75a8c3d1502370e35980b52112387269ac9770da2186c04688c90c8623d445a9187151638d450a8e110c2a02d469a8e2f1b862f34844834f1c3b4a441c24d3591663b646208e1d266d2c261a78d351d6a1ae484485ad2522499438049778c3623d45f38c2d17fa30c45bd8435104623445458a911c6a249c6a18655041604b41a7940526d62c8498080d50e0234d2096cbfd27da04b45e7461b91ea186c75489771e822c245c18c0518aa48945de4b099e8223d430d8ea912ee0ea45848bed2092316a7a0c61b07ca3e3476c4b0991ea186c75489770da2509c5458a15116a22cc0468b0929ba0f8c96e864b0f42475c26d943b0cf23d02824cbbb1702208c8784f8d91ea186c754901907ee50b277fcbe3244a2dd2754c3a917e231b46308bbf201a2c541fb8ba292ef2f9c6158c2917fa2ed4618941f194a0f8c1fb8a9127da25dc5bd461b91ea0234860862f1c5e051433e900d116a186c77f8b0918aa2fb47548c029dff013c6158c2917fa2ed4a0f8c1110461e846528a8b151a4334733820b1dfe37da754cbbb17024e2c41183c121712c265848c051f1a2ef2584c6d116122a2c9ef8ea926112c263688e35142a41245849225171236e45bc50c191ea02344648643218231b46168c612866315c6038bbf1d1a489460d868f170943064598c3b184a30e45ff8bb71dea43046fa514d8cf200bc0de81c1239e1ae2899cdd31835430634788c89e833f042b24ee58f4a4e3a75ac0e5070a0e1c98094e69ceb0bdc0364dc3811a232433e867926b634d61a786b31156039445f8385254e08c4a4240e5815206240724ccd8f4e479a584cbfb16ee031c73a412d876a410a046c12d11da02324bbc92720cd180e61d8bb717fe2e6c1868c3e88df38e407141b3977a2e3c7658bb081c700649d586b8811b04b40718bf118e202340d993c10f9a1f3c5d1846f177e23e46e1446f836604b4071808d27824ef462b8fbb18e22c2463687cf17462fc43cf860318d6204c4bb8bd911f211bc60349778f9e0f643bc8e768c073d3c9b7875d27c106ce096808d01c631c45848c6d17e21e7c63081b31046315c3018bbf24922a2c5468a8f136e399c5198ee50fb2306c95685f5187a222c326885b11d623e469a8c070d7633348fa874c8c07038c9458c3d0c061df645b8bd88c070234584812d01c62fc463881b318ae180c3ec83ed27b64d846ff834f073622ac4608a07040632443128f41009e522c95a460398da3184411879f0fbe2e8c47c8c07194e47fc42d8a9111d6249c4618477259a51e45c241b38dba1a049de81b3215a04342dc8603277102360718bf1025a25dc5df8eb50f9a1f3c7d892ad174630f43be88f7185a191c638843b16b62c5c5658c572866396450c8a8b0182032450a89b7011a3aea3bec3bf0ef93ad609688f701c631844bb8bbf18e22fc45848c6d025a50cc72c8a8b136e3b943ec8c1b255a3ad461e4ee591f240d24bbc12d11ee038c09689770f9e2e8c7d88c71161231b43cf8c57286617d47728c6b102632e45468e671d261df2772c12d01c625dc7d88b0918da315c2fa8c7128661f3495693c10f3e4c443ae938910b621dc7438529101e2ba43c8822f27c125de09680e3161231b4630928b187a25dc3ec8c1b11ee3ad66168c71286648fa4bbc12d11ee038c616928b187a31c45848c6d18c2208c096879f18ae50cc32288cf151638d450a8615016a25dc63591e704163b641ec93750bcd25dea198c7118da31844118bf1119e2a444938ba309762f6404e877d91f2301a2a8ce351c6e2e8a071c551025a038c3e692ad1db1154609680e30f9a4ab4818812d01c64f042a88b0911f21f343e7877d0f3e2db44bb8eb517ea2e4ca678bf29d6b1e7c95689771b86395e4598b9a9b8710ec09692ad1182189431486bb016a509c54589b706da0efc9a2497797863c2c4bb4b6d8eba4dbc455835906b6076c83b89ff13ca287444b83bf0d764ad41b9820b1fd1154609688f70aa128a6772913292ef2ebc5c78bc119fa)))) (q (q (ReplayFast.packedGroup 6 0x233a841d2fd09754036806927c8a6f0f8429b500da57e1c5c806507b82b6066a806d2bf210623e46038bf1187a30b4381872b0e5a248417f8ed911ea31b480683e511da315c874864527d631c469c907b21462a2c2f985ed0bea07240e78a15136e354c60d861519761a3c05a8f15174540361b1900d25db23b4638508391f24afc38183631db222cc47a92ed11da0f9461c8c41184a4feca4f8a8f1466389c609868f00f6420c46452ed98722ffc6128b7d244a4bb2978c8ed17f14bb64768c44812f217404b52e3916a2f3250fc011002a004c50f40cd87560ec41b6821501994b8642e8c2ea59f405ca4952c78032006c1b045b58b6a181295fc04124f9173e2e785c3111d4ae64988935121a2614060836d06e20efc11052b788fa4d026f8c0c91be14aa60648614a22f209c88b529598fa292c6335279809649e24c6c10513194a3e1b19390a3ef005c8fb52298cca48a259ac01716691de63bd87788f4702443d1426d838a09b23e0c3eb0f8143ce1ad90f2a1e3016c878525b86b6496a015c3c10055379652e8de4a517005495c524b82ca492a93cc68727c53afe3478ebea4ef32d4a644d078072341a932c8cb277d497e24d9318a3ef4afc0b651f587664a5259ac35b166947963729450a3b71e84a7e448987a612222aac3510aa91e8e01087a284db02141364a7da11a29f26f5c72f1bd543a636990e894bf01ac52f48018c462002007c65f001d2ad632d8ab4a3771af48ed51a78e4e49e28cbc4972551372e39a8dcaa30f1b9ca4c516b90f24b8a8aec66b27a545369b991f8a20f0d4c88341df8e46077a878c2fb25c122e603188b8894f128c25350c18ec253da644c363191142e6044925ea10b165c8ae4aa1899e2a8202dc2fb00b5385e1f88e169f53024404984b49dff20ec8054e1d8f66095c24e86109b871c346d1c1cf0e8d29d64318c9a90df20d44374a4b8eba20ec3c58fa90f19281e6308c2d18ae31b463580971835272631d89c90c8127866e78bd892eb19e431d944d0c7102c66018c0917f6025e4088dd8808323b447b88f90162025c020808d12ea45ec462863b0c7223d47e08145094a3fe477185211aea3a8a4bac0b1012e25d4462814492eb02c404b8041011a19e431d86390a42147c47a84a512ea1d744558395015e34340fd82010f1e1e342a4880f107e1fcc4758477234e0a7485b8e23134e50cc6369465233e4b1a4d3d1bf1e3a2a4449388b514e925d68aa8ea30b1a14344d3412d825a1ec43d58ba6825b307c3d68b96816302c404b8041011a232433e88f911ea368c3ae9311149653044558ce912ea340a058c8f9025a025c020808d119219f4794804f0c8623d40588bf918e2317c6078bc718f62e34611842f1fee031c0eb85f50f5636cc23b8479137226ec4758be11cce257c42d927b1b8622446cc8b59064e2eac70682a08163025c020808d11ea04b4464867d1e5240340588dc3298a29944f08bed17ea2fcc8ef8be493c34cf4806938b233a2a2c4f089b7140d370e020808d012e23243ae94c120d222ac1ac8b2926ee02048a649e1a67a2784807922516332fec8ef8c0893c3302c9128b888163025c020808d11ea04b4464867d1e524d6c35d80b113c24cf477f8bec93c34e2ca138a8b151a2a444db8e67124e10444f08a07980636cc5c040b1811a1d74a6088ab19c207ec1b080b1015e34dc2928d0293c338244bb836d018e403a096cc3517ce025c020808d119219f45bd8c29185a190c79488f51c3a4d6c09686bb13aa34a4a1349a78b5e1e2a4b2c23528091df611791ba812f23e447b8096894f25dc1da8b70812f40c4020808d0d2e2c64616943318ae301c61e8645134e519426d8a8b151e28545198615016a1df460d88f518da389c2fa870b0e1a1d340eb8b85012e0fbc9478ed9069e39dc1c292f30eba11c40c58dc2812f315c6038c3d0c8a51945478a330e9a075c5c28a8b142a185405a8a91124e2a144948a8d1cce269c26d8bf116b62c5c5df90171db20f944f0878b012e203c25384ab272251c495b896493c322a43af8761140e03d41d080b308ee51ba3becb19286651945488927187a010404688f518da42144f0877ca10b301c5f8900d211a01ec1fb94a517b12c660208b191db223d476d90b90eba421285cd085116622aca60835906b629e2842c8b3272d41264cd8a6e9fdf1e2c7d4d3571f1b4fa4346880a9e830fbc8464b19a81a23d4020808d1db2278476d807b16321d74a6088ab20ee0d641ad8a35143a48945044b199ef24e2ca62919d145a2a2c5468a15136e29547d48b1917862eec5518aef17622dc45db8bc11e16075c30a8f7305660ab43a68747018a1c347c04b19a7162c64754c8b316f927861ec834f211a278475a93111b85387670e875d298222ac1ac835b14e538765da8bfd078230a40eb843518622c0c55b8c2f298a4674409885d1ee60acc15689d5145a2a341328ff114aa030c7d48f810e99025e1b980971d12509a708ce7b11d5368e7a7808d16b2370c75a88a906aa39e40348067031a21546d186ae9b871acc35c90890b5a1c049488855032e0e1445483551b474ce43c54b59810e532c47581bd26e21acc35c90890b5a21542c6875f0f152c666de8db317fd2c261fb908c94971d74a60939c808323dc020497787560ebc5bb404191f2010230dcc2b176a) (q (ReplayFast.packedGroup 6 0x1484a4354c9a992304432d8b78a993195c3328b7a9e5718e431d8b491e55531e428878aa98b158c2b085b10c0953065f68c2918062e045dd842f1b6552fe3ec94b787ee3602a58cbfd16f60ed45e754a98f9e0fb480654a599ee01f469d549f80ba1842a4cc3e3225d04b60968c6d17461f0c60d4d1785c2345c9ad549385a2109aa43cb4524231ae490886b2861b31dc5e38c0f18f60c345d540b197fa02c46054097812e2f3aa42cc5905a63ef43a647298e4a1ca4319805d1c1551e6a298c6a8057196c015547198d62f046399103174951be10183a6a65f1c94394932e9e6b0d5c2498f34a8a731b45d1945190223b2aa26c3ab07662e3aa1fcbad17b62f2c5ee830d1721025e04b8bdaa7f723842de8460812f2f5c5ec8bd517ba025c5e65397981602c460251b78dd62b646d28cf104661e4a6accd591569459e4628610a1c318e431d84d31e572d1435c4f1b8c722d243574dbd862e0a826cec2fb08e9362e07e8d8a99cf0d5c80c80fd07ca3f0c39293672381325e1ab8e8307c63d343b289891bce059408184951a6e283e03e83a2931300ec01e83a28d5719f480c80fd1d061c948f8863c8aeb1aac9d443b1942a36f2170c8f9192e1a5c1d8836305c2309461e8c3917fe23d46208a0f1b3a30ec6738c3f11da41bc96193fb188a52c47438a8b151a475c2f985ed1c6a399c52a84e51a863b2c9068f5b19ba15d40f9898899cf23d477a88ed257e456498c8464941f0b8464b83b111da3c6c61f8c45184a30e45ff93fb0ed230f434b8c41272e204c8ef8cb91e822a345478b7d1ef2295451981d71eb61d1c2e48ce7141d260e11a90e085c323d48b391b7192e0ec41a8869711da41bc7958983185a2d1c5fe8c2b186230bc61a8b990f42217445a8ecb179e299424b82e09307260c76c543ba33e2b02474cc0905a623a2999cc61180a2e846348c6325771eb49994983992e0ec41a883d9132e260c1d88c9707b2265c79591b722ce23b48378351160a097405a8319034a10b445992bb18ad3cae7959348a867125c3d94f2b87620fb464b9167236e23b41a888b31db2315c6308c6d18e2125c6e98d3b25fa306c6a3868f23e60194795842aa85b31946308c5518d230648ef8c62a83f3b3c76553eb870210a28dbc8f5236d03ce06880f3016546de8b38c971dea23b495f9159263222dc74c51599dea004c9828d86a2471d843af91592245459e76c8c97076246dc1a883d9092e265c69d93eb0ebe1d8428693ef02ca297c8b3842aa7d73a0c64b53479166315a95dca8118e146de47688b3236d4126824826ea37b17fc2af4df587de0d4422d91bd070a08dc06d806c8763325c1d89347184a2ffc5db8df526a93c6e3ae8ef527d6126c2328f1b0b0e21dc41f92ba9beb23b4622849727d623d461c939700f637d29f5cef52362361c23246ab8d56109a8c5c7ab23154f667db807b1ef14d1e1d88c97268e22cc62b8c07177e23b46389433088a234c5478a33200e23d463693d910b63b6403d871918361c0c71253d99166325c1d8934727b23b628dbc75d1dea46dc24d892110ee4dec2c392baa7b321f46038bbf11da31c42228c57286619145ad8b171596125c8db8c6b27b235f44098a8d151e2a047338a330192401c03d8c1b1b86389c2fa84e70e16346c44751b79dea46c46c38920a24f01ec5c24e9980ba00548169127236e3a6284dd09b0e994f8e2208f80a577337c95d880ca7c3442c16853dda77e3e029edc8f517b94f4e2228fbea77f11fc19684b2a77b17d468d8890a7732e5c03d8b90a72323d462d46d78dae1b5468d4737888a12d44ea89d91a52399c1a38737111d4e264468e6f0969074e0e98746a6ff514c4994e0b86ae382a881d1031e5d0ec647683b0a6e7386c834536f9d26222c42e8ba4a5130cb444643b191ea325c1d88bb7176a2eec5d88bbd178e4a2477a92bf22d64102944cbbf17861e84368864515462bbc5998bc1272a3c2c944894287630ec4818516b8936361a1d8c3b125dd3bd68b5835f02ca45da6c3c1630d6a4c622a8c499260a126c00a94a8876323d49a48d87162e2d6c61e8c57180e50cc6368645088a208c46c8a8b142a26dc59890070c2a13ac4ef8c1b07621a3c5ec83e511921e7c3ec85509b0f51044118ef51516361a98cc0850e5a08fca5b4ef5904638d450a8d431d223bd45ff8c0315f62cfc32286d11a493bd675c88231c6a3cbc91288b31dea2e6c5be93098d1e383e3ec8e0e847f162411f516b90f20b2c8b5876325e7162440652bf8e5646c42c3887719521ae484490f5083e2022747c35707423a3c1d3519d8d1e1f4c46450e9810a058c35986b90b5a3c9484487010852065c92590e90b1a006c16850e98b120b3403f50838f9e442264bcc9724f9403611a877d1aef0a8c14f831304c1325e47c900d192e23d46368c3d185a315c3228bbf180e2fc402087030e561cb44908ed907b20d3c24e92fd20ae2e8c19a88ed27d631c421a8d7715162a3c5488a151466249c30a8e25158202d460d8b8500f62c1264bd40d201a325c76d4e41916a2f2a64bc8ed2616010438188f50e561cb476c88b3176e30e45ff93fb08ca3104a4f8435093a2a2c5478a9125fa38d451989271736389c3d6833518262b045be807b1876420c4118d430416325a6bbc4351aee34e48ce8823262239026bbd1ff1aee) (ReplayFast.packedGroup 6 0x269aa88c4cd276d38ee71d8bc2a9fb31b40968e9317454f7e1d5844511924f049ef54f1a6260c5aa76c4471f01533671a8d428a171cac43b85870a161ae43b1948ea853004400a8038a55f07a40c792aea7bf189431486bb016a4c666e283469c7711146368bdd18ca31cc1d59051271e38ec8a54cffa6323a6236bc5f5145a299467f874b0e9a37dc38686d6934f2174768430191ea23b447c94cd011a0c04344948311920fdc71190b71db233ac96d871301f603dc09384a509a62224816803b24864acc2d5858d10f24b2435d84db0a0623ac4078477134e50a46364301a99a023447a88ed11ee23e434b8ed90cde33ac3898b45094a438435993af0d760b5478e8301216d3c763ae926286033eac33788c907520c046038c0b180a208c3d091d709b618a42b280b522f653c2180c3011c9350c462b43018fca19bc46483a92a2253e47248a8b150a2a44a7694e11c6a24a449380b50c52136c1808bf117ea43ec7488bee8603104478e830129fa11e44118bd68603111477d83d11ae607540f980a306013c765c490a917b939269ef8f1d1c9243eaa88cfab009a3fe426d950d285350a45d18c612a1f1edc8eb5429a8521e848eb550d98da542e45a8bdca9fb11e4a7e8bd888df199c03594cb08de44d49e6889a8ccf4ebc95a8666aa13006400d83611e9936f6475808d1b7a46c42ed86b91c7244d26ded49f1c1a36f2a83c2bf06760c92a82c0d30c51520e34491cb01be0fbca41868907de324408688c8aa071a14836850324c61b8c8f786050ab5540661c94ff916e2f52a7ed1ff15162a44a768e35124e02d431484db1d222e0c8548bd6a9f73ae462b54f98d0a351aa7bc8231da153865458a91136e249ca708410a9e353c4a79cbe304ca2ec2a78cf1d29db2a2c54889b7124e36dc20854e7a15a539c4044f1d9e3a0d1c5d754e7a15a1dfc406546b87da51aaa71d03517e1231e27e8fcb118e226aa70c44506d553363938ed8a95f2704315450799c23f2c11c806b0a0d0f3e5f18bf517262fcc5fc83cf175d524e2c49134a8ff1ae4357818d29d53c960b1849b0e5a02149f083510d663c948449492a8e351fc0f454559d9e3a4aa16cc290caa30c2a0fc08500fe0d7c9f0d3e108550c361868c68801f31945c48ba7001e307a7c1cc051f061dba9cdc2c51072201a374d1e70dd13fee2a1875a923f059448f8cc09e4b3c943594f2380d23c8a160c2c10851247ea2a891e8dd70054009947c8dd33fec60e45758dd2118456c86eb0d9e0b142ba4cd19156515c668884311c1010647b80409cdb41bc46c8e6d062d323e24d8499191e3a629adc5db1b921ae40b2912329994cce1f18f34a64f175c2ad52bf9b3a108a95ec7ad1c25478e0d98bc2a3c331c46348c7b181e2f1c8818baaa2cf28fc74851338ebe1d8404051238ebe1d840414d6986be35a2874ca9f05453f1e15283249f8350a46304f77874e01942154dd999820b1c15e93230101025e1ab8e83023a1d7c0b2809723c5361e3ae82c519c6202a04bc58d2216025a68bcc970f1616bc036498ba57a262a673c8231b6104766e483571d061d7c286811c992f1e3c17c878a96b30eac6e342e1847e058ca3186b500fd08fe0428087047d02c61fb8f2c812f01a423a404185c21c9c02088f9012e19e49cd863b0a42147c47688f51f821aac81684991dea3b84a31885b1c1a51f41ae8dc924e23ddc837842d0162041ca5f8317140e301c6368ba318e231ac765931b14c9281e45a872997c22f2c5ee8b911f8e507c46c4317a0de4ccc63240b18cf2283ca4c8997009a230c7fc409791f223d418b82e10e4e01044768729257e2d640588097116a30b462b8c6d226631c2394c2e10e4e010447686ab01620c5c01784991dea3b8404b885b116a281a355c087198a126c6c394ca81630b84393804111da0c5c1ab87191d061aac42d872919ce0dbc64b8d17257e176c8378b59267a1abc0588f2528e211140d282a52581345e39387191c1a47c44cb88c52735325e04390e88e530b8439380410d56013c38c885b11da125ca31831707c61ca464b87b31e6a0414816906f140e435c99386bb211223041a582a304162d648288771197e2a344678c351bb2317a5acd42d18550c5e1708727008223b46e494e126b6422418b8b591a2e459c98c802e9a2f0b84393804111da4d6c8448b5929420b44a5791231a2e3c948f451679aea46c420e8d3696b323b439384991dea518ca509123295d0c5e1708727008253846e488ed0f9e52dc795804f16b20c5c044826122cd0c5e393802f09323b84706831723c12d666e4808726322d62a70cdc911da1c9c24b8e8328c646543af803ea9bf1d7c73b54db80d2019c42c54d3959e2c6c5af893ea99f2b1c5898b57127d52be6e488ab06a208e43c693c1159152862dd8854a8fb00fc01d86409bb331a463d8dd9184551d613082a0a7d719e48974a0f81fa0f945078fc2a65f09641505325a95e31c2953c6d128fa075ca505061a8ea10a27f0c63b0c7203dc28f850d00be32ba68bc7610ebe0b8468b803f1fc1339e1a888ab19ce0f6459a85e703fa26243af92a7248a03949f54ee7820a40b2705ccaf020e3b9a4e4c35d20c11ca639483e306ae382c32089c90742095c35c849500fa0594992472987c63cd499783e31e6a1ca2a43c0c70241438631c863b21c2))) (q (q (ReplayFast.packedGroup 6 0x3fc4b8804f0602025c3ae906911564c4483188ed0a2a00f41a688e711c631fc594434d91ea04b43ae88ab060241a4988906311da14541c688f711f202345b688c909b613f4321907716522bc400e89ff1412279451a847711ca17d47f3904b13e500f618088f511f21f3c3558e3b09fa020401e861081ff0c0404b906311da145447a88f711f2169407f83a907c623141ec812d047a11b41a687030e561cb44718b011a621aec95a86e3121e192c454876323aa280c3148011016a029c735880f29e61adc5dd8bbd16e22ecc9148b8e8d6f09941a38bef22762e4a1a6c8ed06020f6483183e3047a23d409688c50752169428a838d11ee23e433382fd09b64edc85680191b2247e435c949310b61aec0a1864b0a520d345f18c031f5e30149c594f68a53475c5de434d85aa1f9422288d315162a1471a89b712520dac8b9903526824f2423d82a503e6437c93b89a1101e26148d58e9104410bf633388f911da0c0428a846d11ea18a444d905520d21ae43fe87f7100623ac17e849d069903fe04b85a50602418c476851511ea23dc47c89c1119203fc381872b11ce238c3558529097629c4856861d1b221adc501806506b64702538c46d047a2ba4501835b23820e7c053862b0d764ad43258b61101e233c5458a8f146629c45f68be51fb62dd2538c9b7143b50f481a40ff91ea0c0447680970a2a16944e088c920c623dc47c8cff16a212ec9fb806b00ce182492e85271e32280c1ad90692382129407f87fd29de40b2501c01d13fe280c5048a1d13ca29c41e58b1496a323d418088ed0a2a16944e088c919fe418c5a8834f1bfe3d344c44cffa76e18748fc4b5191f20c0447a88ed0a2a16944e0804f1c3a23dc9fb806b00ce182492e85271e322d446de81db20f201fa5a8c49f093a527a4e0c7df0d5602322d2c8ed0602145447a868907ca23243ef808d0e561cb447388e31602505c69882592a0e4ad228ac38d092e3bd44e491b119fd025e18088ed11f2169404b811d0a2a0d3c1ec8e770ebe262406c9337070a08dc3c0936108e1145618085a5023a025c4b888f511ee23e428a872b0e5a239c4e088c1118a1aaca0b8b5120d23f2c27e808096a323d418085a512e2145447c88f7012e270446286ab0e561cb447394170c861c0c08e9345115244cc8e08065014e52bc35d934b151a2a3c7338a33290a417c6b38c5718363f6c5c249c1a68a4b4c2228b51088a3cb446493c113820f0458dc3bf16dd145647c88f711ea4d1496984450602169408e809712e2013c0468e1b0c86231428a93f71c7601ac64b88a90ebe47044c48065094a1acc07185670d7623ac9a58477151e2a445198927290a2c6c62d8f2717112c6e4098b1a8a2b23e447b88f5060216944b880971c36190c969934509b618749ea86af08ee159c28a8c5b17ea2e246dd89d520cd145696993451636204c6358c5917e630fc60e8fbd1b7614543d589f30a7538ee9fb823305460bd43c94b1b99462a345488d2914aa249c71d8b1b18d538ee3f48f5b10b64a1c9404e1b811a4d14969844511922d461d483e31382136c40086270d764d2c5458a8d152227d4733892711d2386c409812d16a2315c60d85f529f9386e0968c5b1882307c7e68b89174e193482d4b519d62395a4e0c6250c521aec05a8dc6823b0d646674097860223b447c849706ae04740b294631aba1cac87e80971382510a4b8c3010d120f9446493c10c4a18a4069811d011a1cac39688e70d4e14a4a0b8b5120ae020208ec4970239169647c88f711ea4d1418088ed20de213c2d2868929060f9446492d30f3e1f7c08686250c521aec0698347151a399c4b8808d0e32216ca1b94391acf22cc6208c391d7a304a4b8c72b0e5a239c3538529282e1ecc12c8081073e136645484d88b4b23e447b88f5268a0c04476839b25a616941f186ab12e21c6424b8357234a532c08483a092e30c0447c88f711da23d49a2839b25a616941f186ab20de328c694808d1192190c4b885671ace2b2c58b8b5b18da315c61e8c1b18c22e143da81d70dad359e6518a8d14aa34a4a208f5b16372b3c58d8b5f18b230fc60e82d30f561b5a4b8c8f50d5e1ae43738e39261e447c0b346ab8e561cb4473941704b20e941cf835b1e95169683794f1194604b45458a8d220a399c5d38b9f172e2e8c75e8ba487370c041a783d91156386c2d28203007a135c355825909a24d844b8839b29021aba4b8c72b0e5a0052355c25d06422b448e08f4b11d516961ec834f19ee43dc1cf430191da42dc18088f511da23e476c87270cde33ac96d86ab2a2625c487088891fc2147ca418e0f0b4a40b48378d0d29e21264163835d1dc2108c42d842d1e4650fc2c686af0d7623645468e67116a51e4603497186023b643938ceb11da23d4355951325b619bc47b88f91e563c6c5a494830b4a1aec71d8dc901621434657812d09fa497c9598ee1016a049c42d8d671816300c5fd89711811359ea888d6718d62f645df881327bd359e6b3844522de371aa88cbdd16b22f0a71dd2db19d619bca8892b3016a049c71d879f1b01544e77a89c90a1640b271dd06f1c76301c6058c0317f630242fa885d1d0d38ee71d951317b22efc5acc44516b1544ea8995151b8b11141a383ab1b8954565dd8bbd1e162ecc5e0931b14ca3af2a89cbd5179a2eb45ed85f5088a) (ReplayFast.packedGroup 6 0x43cc1b983ad17bd12468fc86af0d6616040ab816100da338c5a88a26887f00bc0ce803d00c6308463c8c5d0bea31bc3d58dff17ee2d9c5918ad701421f9463385270d764ad437282d518fa208c8eb8a03119e3a1c2748a85151e216c4318865125228cc2488c9b0ca6267c499874d21be10fc0b9840c8a4f00f40318c6f005e021c51a80a119fe4b92017c0a1005e1d744248cab10ee4dec95a402f80c600f463c8dff17ee28d40508c671092022465588770b0e149c37286b9005e3b8463e8143178a11dc411859c909300f40319033109249f26ffc063146a028401e94611dea142c646916b20650bce0438dbd0dce4ad43718c811fe6180445382e905e60bc465a8e3f00fd37b67f980890b0e51fc04188091ede036434693ca9b7b47e435786b30b02055c64093c28e2747e49db889689734eb447544b7846e3fa2248cee10922242a017c0a1146a02347a88713028a00f40178cab1a6e46c448586e70c3e39e425b84b88e271b944d887129b77058435c4d678eba325a285c8770b0e337c2854cffa3f21acc29281bb1a05182685386b28a4f28d40508cab0b0e51fc37185270c123c62646c6e510863232424ca3501423bd40468879010a00f4770848f12161c4e37294f523f24edc28294e91dfd094e40482e9114d068e1eb83a0814328d405086dd0d5e2d248ae8a70815b532c0de88ea814328d401e8063184231d462e8c6f19fe31f405088fd18f217d442e87ab10263af45328a511eb6159c35786bb1d0d0286538803d00c633fc63e8c5d184228d46068713028a02345fb890b0c8619c421a8b8b015a1aec95a861d0c3e0b541298f45014208dc424879281430d3c0eb8c7518fa31bc5b38b2315ae319c46987a515162a3c548942f1c6a256c519892709be479c3a68747041617a429a838726d60ea45d484b50346047c090832b041e028464e425383ae2fdc21a8b6716462b5c5e293a307822a3c5488dc71466249c061874d20ce3fc42f485ef213102b601e81450ce22e2c35786b31692050c3208b45037602b4887825313c63b8423b839707320e14698cbc526a6414c793471394e200f467f8a350e2634c495a8b611e8934c635786b319823c6c5a481630ce219045a282530e3133fe51a803d0dca1acc3578b4924fa3c6c3208671168a06ec0568ad529ea42b408e933895ab1b9435786b302ba2b5438c8497238a4f3482a916496c3125c5b04895912a3b8263fc34504620a8a5b6ce3f2821038e0b2891f01c61ae42e888a705d20bcc8f44b61871a0d5c38c910b10ea21cc0b18e9896a31d84116878c856f37b440c8cdb0fda060c15b4b2980263dea56ac41915aa2382580c3571d860692578c875093223aa36bc33d0dad2ba61ae8013058e4c142114a79893a14da538c03d24f928d601e8f0c943b05849084a09981a15ac5ef4a03984231e46338e8118f927fe0318c2118f21ed463349c1891e242a4d0cc7b18ee470c634498d914a23aa4b8cc6718fa2ea45fb8bdf28322f12487cbfb179a2bd45cb48c7a7a22fb244ec1dd1ce51c4e01e890a8daf180445346b798ea319c40c8c7c8d57018c60645a580c631e2294c06318b911be54889b729c2249ca518be2873712942c6921100d2432a1c8c09717750c060ea84ae847b34a436b40ff86a24da422c82eb0851025e2229318807b23e447b88ed11ea0c0401e8727203219bc6758103020a025c444897525b24be44c6902d023a418c770922320ae0c74837885b08de41ac44d83a9034a478435d84db085a53c446c8a8b151a2a4471a8e67124e3e0c8a788e91ffa514a04bc03d0e4e4b6c33783010e26125c74184d5284900f618088f511da23dc47c803d0d0a4b641c880ff0a2a12ec04b83a907ca230c96e823d09b60bf465591b10b0e1aec23b864b082a1cac35c8143073510566078bab18d22fe45e38335043610bc96f439b882a0e6c5f18c05162a2e5220acbbf177a1e84294439b888a234c5428a911252249c6b984af17da075c5ba42fda21a531211ec301012e4b7446183e511ee23d401e839125b203fc25d9063047a1a1444d82fd0ac200647af409791da23dc47a8301007a0e4496c80ff0976418c28a868511f2232404b872b0e5a239c47192af282e0e6c20a84f5021a020440790690fee34c435d864b0b4a136c3cf85290d56475c60246ab821a203c222834715162a4471a89271c6231549868b8315822e8220ac62911360d6c05383a087370e6c27a85590102034c0a0439b8c4a18a4371890f01a61d8c68343918d0a2b8c3e6850325ba2cb4a8140ff860200f496c868511ea23b447c906f01fe0f941ec839109b613d41cd88010c4e1aec32584150b4b31c46078bab18d22fe46888bc6882b53c49a591d715161e844db94e28737125c74183570ece081c1018f76869b01941d340ff91ea23b4427906f060200f496c868511f223240868625012e239c07f839129060d346388c7b18ee21748f0439186024dcc01e86850736226a1a6d06f0d0a23243cf92d9109e043431286bb082a2a347339491151626dca418a1c81ff0d5c87e4097811a1c647418997040646b201ec8ed20620c041c688f511da23dc47c80970a2a418c07f93110eba25c44559069007a0f8c4618391025a231c7e591b10102076c83b8af1003a27fc5048a3514f2136c9dd864d0bea0cd444e8fe6807b)) (q (ReplayFast.packedGroup 6 0x168601e802f024a13d402f8aad0b411d6e63c8c6718fa208c4d14667a8124eba2d0c631005e049427a805f0cce16843368d0d0c76418c08345a1807a1682333c6670c6200bc09284f500be00f4343875b1a1a17ec009475b805e0494343803d0a06199c31884f500be2c74046875a963b3bd498b4667807a00bc09284f500be199c556c07f20c63d12333c6310dca1acc092802f09fe017c01e8aad00ce461c4d38666955b01b464681668eb70bf401c804b20c6018c3ad49a398f22f145fb8c6718fa31bc9eb8e908c6300f439385a1805e017c09284f51a96418c6c1412580be00bc01e8a350b421aec95a86e30dca0494a10863100320d5406c86290cda268c0468d67138229ac55688771bd92ab6302852b068929ae06c83550462381c71f936b085a018c62e8bf718fa2e2c5ef8c0d1a6a234a4e0c05b253d268e77a850b249518c60928a3500be00bc538866d26b23d446864125946a1684318802f024a29c4444866d134618ea4b8c50b22d60042142c6872a090496092889b005e19b45384125946a1684318805f0dca1b8c017803d0d0e0a1444b860524fa3dc40924897810e161c89a475b92e231e2142c05f005e142c8ac916b050918c602f86e50c1300f42fdc879138223aa092c08d005e1a1c314855b0aca034c09294930c7614aa2d0ca3500be32ac8fc86b303ca4d84a2185690b3a4e3444b459d807a058c2c4c5a1206515a60428ef502cd07960178a3502b9061e0348067163a21642c493e4825f1f44968410d893a18c202fc02f00be1b7438b867f1a3a42f447886af109e15a4751810d010e17ec2eb875b0ac623fc0c381e5025e43422b4c05f236a00ba02fc02f007a28d402f860900c631d463c856909b6140c27f8c67190e1674637881118fa21748eb8f570d7628e4a1a86ae8ad300f402f806318ea317463c8609146a00bc296860b0d2e31bc42e8aad14d6319c64386bb0dca204463e85690bda3a1a2cec8010dca1acc35793830b392ab604693611e9e29ac95a86e3046e325c3c9875f00b62db2535c6b3015a225a304c05f005e00f430484db0a06018c63a8c7918ce204453587b9151638d4643876e94d700f402f806317ee2f1462e8609100228d401786e50d6623cc3579243028630349e68b8b085e4a1c698460980be28d4017803d0c12057437392b50dc61b940468c970ec21d7ca08806318de31d463c8c7d0f7221744098a8d14aa1fa42b386b9015218a44d3c66d24f9182602f802f0a5a00f430586970c121aec372906f00c631d463c8c67178a31f45fb87b908762a3452a8c8718de21747ad89a70b8215a2458c5d709a64842304c05f146a00bc01e86af0d66159c0a191e520de018c63a8bc518fa2fdc990843b08ee3bac36f458187e23c822bec0690afa01fc0b3415da91a182202fca3502ba16048d788b1005e140c1a892b50dc608dc22c87131562017c9b48ae9002a187c68348b1946a16040ae802f0a064d8455688b1235e0d4435786b30c56058c535806b08b22ac402f94aa94d71bec2d78a6b15ab08bc8ab4a6ba64629aa556c6e519e2272a2c0c15d146a00f40318c7918ce327c26d8ad518fa2ab435d858095ab00bc27f84db007a31d46338c79102231741a886e511e61abca3d93b5181a3a8c5c58ad5097e22245ef80b51886193c0148c872462256264fc03d00c631d46338c79102231740ae8a35005e14b43058697193e31f46438c6f10ba4c6c532888b0bda15a435d909324f9327e01e802f28421b948498ad51a552ab601784ff09ea00f455686ae95631264a394aada7563a72501cdd92311057651a802f007a05742818a030dca3d14458c02f0a0600f48d48357092e22ac9ad887b28c644ca142c0151a0d017e01785032246017c64f415d946a00bc296803d0c161a5c0318c7518f231746338811116231f46438c6f10ba4c6c532888b0bda15a435d86af0d6633042b3815d19b6294c71a8aad050915a665c91d7151a29542b48cda94071acc660815d050922c601e802f0dca1acc8f286af10df3a8c9e6888910931c646a547138936058c88546df8fd2336498a46d790262a3452a8f5a8053075c1da80288b4322c474c459da8ba3b1c4298e79097d160664391d68ad32d5467290848a4f127497e9331121512fea2e800b253d10fe2d0859b0e890d163ee804d0abd0bce25e84bf23990a163128ab10c5502865ea8b73050a2f2a017c0a111f600ba050c0a1005e21b451a8dff011a0bcc3ae883510de3f24403878d114e0c4434642f3807a018c0508a35005e23bc63e886d1bfe2fdc0468c67087e021c6de82f30d761b9c95a86e3178a4e8c64086011516229c4db88fd068a3034248cf91175110fe01e8063014228d401788ef18fa21b46ff8bf7011a10fc35d86e7256a1b8c64084910b0e37b44048bc5054a23f48d88477251d124636b9032887f028451a8dff0e2500be51a802f01421b74655843f007a33fc93e443f805e028451a8dff0dbe1b74655803d00c623c463e8d1d028647e45fb903310f215a45ef84910eba4e14407843e892300f403180a1005e1b746558a3511e215a45ef8c7d1a3a050c63c8dff17ee319c411843f8ad623fc606402f807a018c6ff8bf7146a0234050802f010a10fc3ae84910d761b9c95a86e519c62d4464b8c7d0f1a13f410582370466289c5e28ba904ba) (ReplayFast.packedGroup 6 0xf402f806102ba39dc0b3887510e652b444c825b0bfe47ba12dc55b0abe187c026823126d5059e37186e700be00bca7788eb093e52b49b986e729d617f4a1086e3256a44d40b39411116211bc115855f0c3e4dac026415d807a00bc04b94210509040601780972842038c37192b5146a00f402f806111de0d4422d8b610e262ac42b4815d0b1221cc080415da96a0be2080c35108b62ac42c485fd02024da44e082f1114d040632786bb016a018c63a8c5d18ce31f46218c0d17162f7c74a92f70051038e04b8a35005e1abc35980e30a063a8c0438089020220049ea8e3909424ce44f1834f1cee07f41c44101807a00bc51a86af10de038e04b802f28f628d435986af007a017c030944326c2424c03280e310ea21cc2ce88a50202345c3b0875f0afa51a2080cd4b069e39dc1d384d704061d9a071ca35131a025c017909326c2510c51a86b30d5e00f402f806102c6038c68b91230ec21d7c89991ef285246f4a3440e3946a1c6404b84010c5602d43128643005e424c9b0944328f61abc2b3803d00be23bc0718abd0af2020c03681ef05aa018c56b8b6718ea31746338c7d188630345c58bdf18de00a44ac8d2914a23a5436a82b681c71acc0b1803d193223aa04bc05f11fa00bc04b84ff09ea140c51a805f11de00f412d880101c64f3443a88730d5e1ae425294a70dce4ecc1a0815d26e25044080851503b6095c1d3410180962aa2071c25b007a017c4778a3501c61aec08085c511d5040604b80e30c3a1b9c12d8801005e13d42818a35007a017c47788eb26e207a40808489267d040673d839b0201038e04b825b00be23bc017803d146a1abc3598ea3028622242fd93d508ee4bac03180e318b917ee017809704b62004921425b805e025c27a8a3500be00f412d93cd10ea21cc35786b9123e4ad40b18b611651096e51a871903cb00f47a2409780be23f404b415d943a52b204bc15d03ca1b8c373809704b628d402f802f007a14542fd88eb10e652b493e85ff8cda38122fdc09703ca1aec0ae803d00be23bc2e2c47700c6168662e8bc517ee31f46068b8b2746467c8334515807a0a1651a858c82bb079437192b50dce025c51a803d005e017c030815d10a22d4464b82850ebe50420aec02f0d0e079437186e7012e096c51a803d00be0184477815d1faa1454a56849f11d6226464683408a2b17f42b2848980960d020aec02f0d0e025c01e805f00c223bc0ae8341009622642b2415d805e025c12d8a35007a017c03088ef19660d0428a815d037a08b645886b882bb28d447540e3981a3d546988b8a812f28d402f80e311fa025a071c03d00be00bc03094b502ba1e4c6b092b50dc608b43af80e32305025e01e805f146a122495a8b61012e16362b48d4a8913096c51a803d00be23bc35786b31982058c86984892756176c0358f2300264ffc293c2d103491226017805f007a018451a825b091219b44244097946a00f4017805f00c21a1c293809702c60fec35c88b11132156a293c91f02ca11bc35c4097946a017c017803d00c2096c3438489256a2d8437386bb11de025a1fdc49b11d5025e34381e927fe17f42b2804b012e22241fd80b5021e04ea04bc063012d122635786b31982058c869846f0026163401f94290bfe3d1a237c5fd264d096e01e805f11de28d401780610112021443a88fd03ca1aec37392b5091253bc293801922aa48440a1910f0202096c4288793041608cc7c98dab284e11bc5454569805e19b4870410183d21a1c08045278912079437186e7010a022451a803d00be018489a858d09ae345c01e802f00be018443a81e5010a28d424491350dce059c45894ef11fa23bc1a08515020e340c6a545158d0e43aa244c05f146a2bc204bcbc518fa1adc6068c89012d0d0603186b7178a2fdc6338c0d18de34445d442f9846e1e4a12dc06317ee31f435b8a08830f127412d8359074d049609d8aa900960fea080d27907f604ea079c3411445017e0798717005e347433f805f0152434202fc05f01e61c5c68e802f217a23c436e8cab23f2040401e93170376347c93e4101810a21e42b480810eca061a079c05f005e00f4092850309fe168429382f906aa03642448971011a14542e285fb010e058433386b301e602cc35d861d02020bf4535804c8bf7004478f88771bda4ad22e2c02f024a13fc2d082f900be149c24486088a2b269c42c4489802e1b944d885fa85f300bc09285a109ea017c9c681250b42149c17c803d005e140c02f84f509fe17144d184db2066390c9458631197e14542448a8d1e2d18c68169033002600fc6818ec885f3017c01784f509fe17144d18503010a3bd443c808125920d4c42c82fb05f239f41c486230d651716017803d0dca23cca2e800b28f61b3c2e280e106a6418c1c48385044e0ff2293c5a1005e049427f850300be00f4393872b0e5a18c400b835501b2004443c85fb0a4e1a9c3d78f6701661ab40ad806d1f1e269e17d82f91c7d1a9e95a86a713823e3a2fdc0d9005e1b94479945d00161ebc0f5907b0d9d168651a85a100be00bc01e89a714e22224336863b020217ec00849719dea25c24d3ca350b4200bc01e86e50d6602a44d3908e991b012c8e447bb8f762e9a5b6c82317852c766328c5517062e849868ac118092ab65f68b751bba2f8a2d0c05f0c6216844d1c50b112d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42240ab81d700da1d342c985c1195908fe93e809702ba018c819857d1dc231740178c3302ce31f4368816317ee08fc68180fb171621ec47e8c0d1a6a34e211fc06302c62fdc93e809702ba40cc2be8ee118ba00bc619816718fa1b4443d88fd181a34e421a8479150a24a420581430459059e031816317ee00bc6198c5d24fa057404b88cb02ce23bc63c823f236221dc2c38d3719560bc423b88f3234e050c46d8bc5181a14442908809085e4ab494a8c21054a101c84f423f82ce058c031927d02ba025c01790331e8a041424f8d030c760234770858d047e1d7452585450f1508fe24f8ee110b60414681851118de23cc60688ef17ee00bc6198c67190e08fc2e2851f1716076c2fd900307422f1412083a9085e031c679879c847f0414681851118de31740178c331b9623bc63c8c2119fe17d435d8e9682cf018c0b18bf7005e30cc62e927d02ba025c11f808711de49ec770847711e6303430e808d0516340c6ca8d21073203f42c18a27171617f46678ff702ce2f142a9804c851723bc63c8c7524f623cc637885d011a18746068ee108ee021c5fb802f0a42175c2918c210d5e1ae430487ab15b2236c6d291b702861e4c5d48237231a2f1453289ab268108fe031927d02ba025c819857d0a163b820b1c02f00c630cc62e927d02ba025c7a2871910b608fc63e82e10da231d40b188730bbe31e44858d031bc6204c07e8a8b151a2e2c50a8a550fd60a940d284531fb22f120b1c09702ba3d1493e806318ba08fc170816311fa129211fc4970e3200bc619823f11e6303428a85db0bbe1abc35c8d030d762b6407580fd1716039452f828a894b025c74e815d10f5058e031815d012e00bc0b1903285172f1455a949512b109e604b927b1dc21234046808702ba00bc29085d70a46174c89a86af0d7212949bb90891b4a056c42888a70f260d2414582790745187693d8e7b1dc118366038c1b231a2e8a304d37322690f368b5802f01f617146818cff079a14922ffc66116f619645c045fd805e1a540a245fba73a3d443fe8dbb28f9171607d91508b3b5124940458d8fe641d22c4d1f11ada1e2a2bec1c1037a08b4681457980221baa0b1c1631e4a006c9084575a30a23aa178c87711e6161c4758e7b229a4ddc043857505e232ac35c880911be443c34683888aeb161c43b808726f620348348ad90d1a39f48944569849209d21fdc73d112108fe2b49033047e126c2ba83fa85c30e3424b91b105c23a622b4c8770ad115d60b186b50aea01fc3ff8d688aeb15d466845698b0e32a4a2b88db058a20222afc0d10525154e1ea94d921ae089c12b9405153e0a6a28ac7190a1723bc43d42eb85d60b4226bc81110c20acc709891d19b912e6062861483470d3c0d1448f9f3628fc40d4489841609ba0d1c0f9034511be5f9847917b50ede0eb8b7887371e8c2a04341868231e43dd8c6486833d0c86e8ba8867b30842758c6685f330a46508c5482bb00bc02080850112025c017916d00c631746218c3302ba31f417c848f11fa23ac63c8c6f10f2383418e8c751bc6204c5468a551eb6159c7a28b0124b644d217cc15d012e0be424e8f4485f323ac43a890a82bb23cc031815d17ee025c477916d188600bc6198c5d010a02246068f4529de127443c8e0d011a496c89a82f91f563a8c2698d030c7203ac07e8b8b0d2a157c02692fd178a10bc6ac8db2850b0064142415d80c6025c4778c7922da310c0178c3318ba2d9c591808501123bd424c891f02ba23cc63a88eb178a3034706831d1e8a0d5c0d283a7085a03ac07e8e8317164a8455a8c67190e25644088a3b136a52543b794970ee10be6044839b030e0202178c7f720e90ade5f68bd508f2300a142c51f2505096e566823300d9094e1db8c8a82bb0d4422e815c83cb41949de41679f5618320aeca0315622b62092c4311265040621a924681ff018c5fb4097805e01047864061a20237da02fcf3f186100f630a8c28805f017c47d805f11fa040495a805f012e21b43738c811fe6519c51a802f28be00f4030807f27860d5406c80b301c70704475403d82024ad402f809710da1b9c6408ff328ce1aec0718a35007a00bc477815d00c201fc03188eb08ee06dc24f91410b421a1c069812480c3025c01e802f00be018451a80e3020221b495a86e71902059c7f9946720660044a3e80fe82cf17f42c3825282bb017c436803d0a1612e2080c097195600f40718a3500be21b46de90331e3e47e4009902d007e340c07fc8af08c9038e04b8a3500be21b4a7781e4812f017c47e8097146a00f4017805f00c2038c37392b50dc6040428184f50c4603fc0ae834f1cee270490c8167279a21cc3b384a525f251ba0b3c05f005e53bc47588a726e217f4a56415d946a00f42c68a35012e038c37392b50dc600bc08084f50c4603fc01e805f02ba4f3443a88730d721294a538aa90a92469c6a5415d946a025c07186e7256a1b8c017810109ea188c07f8e11146a025c07186e7256a1b8c017810109ea188c07f803d00be01840ae937111d5057627a839b2422188c37192b50dce07a473c94ad1552270419e8553114d03fe02f802f007a0d4422d8b6126d203fc3898385046208ac0b281e907fa00e401d8aa88203038c95a86e7012e00f402f80610202214417c4101820200bc04b942101c61b8c95a86e7146a) (q (ReplayFast.packedGroup 6 0x10c1318bd50cca2f643d585f5166e2a9c57989fb13ee27d44b0899b124e28c453d8a671cd22f7c47c8bcb066a3cf40eb8e152162463444986a701420b7c12381ab10c6167c0c0893e8d4f0cd43d585f50086075c3a68a2f146226544fa8e671c2a14fc3cd918a8ccf1a2425294830de2472c330c5b70df9197603386fc824b10cc09242d385a6302232ccb25024118d661c8c450d8230da318c8b7186d18865e591c717c1185e8c786170c3f308c2758c688c3b2df461c8e2b17fd186e21a88d480f301e409046098c424e022fec7d51a1117ee12c8da68b7f0994a00914a8b43442c75584248b27160c939458da0264b6a2c4c6bb22790b061ae82c08b0f19bc8738cea8b07021c0e18d6d25b515f6314889b014e006467594130c7915e634495048aeb209490e456b846e01b22a9c21b0f6e208c866451d8b6641b20e9c6c303a514568988c3289e730ac62486bd18a9130e7eb8c5318be1af461a44c1a992305c32f8b8088c7239c3b542f38a9a0142150d11301be237c00581e389fe18b20f0c1c3067d00ee2b5803a824730d46228c530d7a361201dc03b07e2012c09e81e303c2160406881dd08c60bcc26184c10542048c8e48561298a16c463f806c854300ec02583f1027a0344231858103ba0bcc26184c1054200fa260c63f0a3e3432179c46300763624044803b0b0207741f8804b24fa1f64a4c82f30982441ca3a44638076012c2318f870fb2348c7a24463807616040ee804b07e204f406881e3067e130ca25804b007616040ee81e308c5130e113865d0025118e31e833e8687147c28e833f805e1cca150c01516ba3b62130c72f0c7107861f880db03c23c5201dc03b0fb2098407e8f4484c300ec091c7d924f903d62ba8614807700ec07d80f91db100ee2b583f10096048c78a8553067e40b4290851d0076005c07a826109820a8219fc56b0aa60fc4025833f1c2e0a8411382590a2a03dc28f863728f9048e2b583f10096037c06880db0246118c9f783430ac2147428f902d021e0cfc99744638036089c3be8d8d002600ec2908e1e86874fbc279846300da0d0c26145759fae1af4629456b8cf61a3c93e44c38ad60a84261839d04c115ae0448085067e0a8403e84c28aa70fc40258f150ac615840f085b108c61efc036451584c202240428514807700ec087852b844e095c14f45158a560064087450f904640bc6a1432b865611ec858450ba4a20144252c0e107de1a24958814088af0ecc5434453942e342c4fb8a2d0a821e8c3a6442186b6474a203c8b517e10f36222833522fa12b21cccbeb24922ee21cbcbf704ca2f121c7c8e311ca071a19ec02f101a08147b792670112021422b42f18c7218f43978731015e00ec81688791aad0b8643b852482bb1d746718791046e08bc93685ad00d9023619e8c32805f023447b802e828b0574618402f805e05142c382e105e249f20a2c02f1e8a051493e4307876a2e2a178c08d0e2e18d2170c58710ee023438b8cdf13161ae4a33948e8537005498e4145811a1c5c0ed8145020a15e20edc87929dd051604687171a9e340c339875523f21492017c02f00c631d404688fb11fe23c463c8c0d18fa204c93e8f4503b62fdc8ff8c6f028a2a343aa8a5529761c52145ca65112508b62f28e92805f00bc0319033011a1c5c47d927d015a08b20a2c08d0e2e52e40a241db811a1c5c0ed4279905245820edc7190bb6177c2108714805f0214046871711f623fc478927d00c631d463e8c79181a204c1168143005e2fdc8ff856b151a2f7c52a849d29de0c84637925b1eb6159c89a402fa4fa0234478806318fa23ec63c8c75102623fc606802f18661c5c24c81db1e8a3b846378a8b151a2be41ab885b136e399c5c59271257a10b45d492fd1b662f12116c08d0e2e1acc116850e83b7076c78183511ea908fe9c58bae83b7023438b8cb91e061aec2168a02811b00bc020808c82cf186c5f34163986a2f9c5e78c311732058621a809d233e235204bc09717dd05765148c3482b711e41d5838e82af39bc96640979d962e4a046d27d012e059c046815d00c6058c0ad903302ae0c1c681415b805e46c443b85871a6e32ac44b815b21121c042df926882af02340318c5d005e30cc0b38c7d0da2058c5fb927d02ba025c8198f45020a127c2ba8d23178a10ec0ab83cd171617f4063851f1b8e076c1d483a082af018c62e802f1866059c63e86d102c63d140ae903324fa041404b808d093e15d469193a31516285471a8bc51dc221b463c8dcb18de2d9c5918c670eb634946a1408d80c631740178c3302ce31f4368816317ee49f40ae809718ea055c93d8ee108ee058468191a70ace160c637808d047e31e447e8c0d0c3a34e421a8d2101fa0e5c1ce8a91144e2e2c2d0892703ae410c25883cb064e2ea4113829a847f1b5c6f14161a4fa025c0b1815724f63b840318c7518ba00bc619816718fa1b440ae85210bae4d440a28c210d7231bc47e8643253a448413c8c6682af018c63a8163005e30cc62e927d02ba025c819857d1dc2216c11f8bdf1b960414681863b18de023443d887d11fa2254606815718ce162428f85452422076c3c981610dc2400a0abc02f02ce018c62e8c3318fa1b440b18bf71a722a3c5198a8d14aa10d40ce8b67164649f404b929d2582336c61082b30ace171435786b91716) (ReplayFast.packedGroup 6 0xfb45044ccf970e31341e48bc099832e146258c5707922efa659cbeb17ce2dd41e48bae995f15c4962448b96ea19945f640f9802603e42458f9c995b22cc5d140b3816601fa655c8b7176d32a65f88be51b622f9a481c3ed07091cce4818bec88631ccc5bd41f188f611f421881f0924b24944d34aa583ae0ed45524acd86a62b32650c97f14ad327e0178f9683a307446714c9981b640ea646c29b0c7102865ec8bd301422f2a645c7cf18ae2fc45c28fbb180e312c5d1944903ae4b3435e909a876f0edc5fd4b618ec208e25a2c349114d2ca61a9835500fd1c8e06d83d707091b7636e88e081ab035403f47218e421c8a592c8ed09852c063e1918c95f3178419f4af1934e075c34c874a95b32dec5fe8c2903ae50b44ed802f1466309c2618d848ad715ac1c14acd86a20d5493684cf00fd2af61f792e895531f3c8068f2d0f1e155c0274aa5a23a269a391c72300252a668cf84b4950f1e043154a7b8d0a3c72539c75d0f161e347c68a9b1542176c403435f8eba27246ba8fcb06be29c627e807e805b0efc0164a6ba1b2233a52fc6790c75138e48884e312651d561a884288e4b201c2ed880a838b1c940e245af900e20342d7858a8e4b0d441659188838b0d440e28383070a49142118429037a1c9400941c586a20f645359245059a0e24455876300fe4fbc054842514be004c0e28755010129ae2118429037a2d140098a5f8e5e231431d47258152062407281690cde1c9425d9274890b0f6c2424a4b88b60df431385b70c5128d62499180945303740cc8626944f0cd43db826e94471a241f780df0279287619a87c31d26203c0454083810630a230bca2f145a28546948617246a464222cc45900822bbc5518b3317722f0c5de88ed178e04fc5458a8f1522285451989271d5e2ecc984867927d62dc447c94990752196c5d88bad0c2a3e6c50e81d7018a1c1c384874d277e346c7c0844709691166476845907c60fb47114a1f916a2efa22cc7cf296e01049f5804f11f2287c1a88983046a116459082a3295248ac1a54a1fa9922f1c4d88a2f145a285469486131bd24e5426d880f1cfd28767138bb3261238b45b84a09a7d6013a501cc6d18363ee463049fb983e3abc63249f79476342c96749e5977230046238f6d16fd278e24d8499002527467208c0693632f0c5b88bbb17622ecc4d3c5f500b9035e06b807e82533bdc2d040f5942a3edca7d80f52691029e3be834f266e470409480a727de47cc28684fd0f1d268e131898d26f22f524c6c8b518ad262e05a837d210218524c4c2cd28ed25c636090d91ddd04be281812e927f13d42ad45ff8bfe45d2490ca5d158d247e8c786c71c01020e02f874481030714753407f80fe020c0408012920b30cc3638c50916300bc61b48af988a18d45be8bb7173622966da919f27a5226e62487b7173922666278c4117862e2462d8c7b0ca21c140eb86c11c9d225e46492dd1f0d225693488ea90eb0f5c7e1486f805e3002433c9a9150921661f5804b0fa24032424c04b1fa603f471081b91e61206e017881b100e2014933806b24c1206e017883d107e4984933880c90031cc439780128fff10b44bf8a8f23211ff63e88d608f7717d43608e868f5f2f745eb87a117b11e165d283e317b51dae44084b48eb7127c00941eba5c230c20b7c16f03d6066a2dcc5b90c491d5631d867923e11cce2758b788df70f641c24465970a31b462b8d7118350e9631286270b721bea181c75f11550bce179863c85373e1ca6241d18f0a4fe209fc8231ddd022e54c8fff1fcd01760eb86650e9900fe570867d0dd6211407e828905e618fa01cc85d2579007e0e88302803b1b3c47040158d7a3f7a009d3170023248400888b308c900469b1902d00ba33dc820803f0cea43e433e902b002600540088a9d14e600744c483a506ae11dc4f28ff7091a022a00ec03f0cfa40ac009801500222a74539902d00ba33dc82080c70cea43e447a801d0cf2287c2fa803913a2007c1ef83e3011640dc0eb833500861f0c6cc895d12b6399c4fb89d7145e37dc8c6853f15824b343a5859f05ca0c3c22190ee807f004c996403980720a6c47a9316807300e450f8643002a004c0088caf08ca193487c88f7262d00e643e93170c86004c00a8011007e00e409f88c311ee531209fd317027e23e4045413f827e40ac399931700260054008803f205a23dc67c90f90ca2119209fc4a3262e190c00a8013002200e4816813f027a063c47b81e88e674c5c0098015002229cc39984650c8a23dc87c4733802a190c0088013195d1cb66eb93bf27c612d2395c6290b6e3ab2393c1c319da042238bc34f252d1c5630f86128e272fec5d9860b0e6a2de401788ed182a308c9cf83c91a7e36d2380c81721751be633783ef094a037c333813d028224146cd46eb87de0d3c7238fc3036e51c2373cc27188e374c62946e391ea313a370d28d1f091b762db8389270e188c37c46d79e5245ec7fc46d587c63cb235cc57110ce1fa202dc05b03321d8c2db84cf154a01b2359c4fd0c56016c3c846af805e2d3a2e4c00501464b9c35085c90aed1ab6382802f17a506ae75686290a0a1bf20aecdbf1e9e397465784fd02ba406a0bbc1d502ee12d20c0c8ed17c102865e687ab16e62f5433285f517223cf405086a71fce1aec35e84db227a2f3a050cb73179a))) (q (q (ReplayFast.packedGroup 6 0x13f46d3c8c11f9529c60578ce30eba22ac8318b0d06b629c2645ca8b132a3852554cdfb1c262fea44cc89918152a7662d8bbb06ab2e7c8d58c02815f02bc19ec7cd14f502be0178ce3107a1d7476c88ab0cde2c342c384fd015e2a74178820524c20b844064191a8462352085d1d1021504d66208c39115e2ffa06ec0dd0d1204e2095c8f71aea0d441a7883f19c61d740c883ed295208d45548f2d16121f3c5048135025604cc1c592510f1e062c9ab833d10f221dc1c790aa832335d41a9835500fe0d3c671819101c213f431481d18cde3b620c8cd7519163d04028819103a1058e0b18bfc83a30d3c76c419187de338c06d867d1b0205040c881d0991720ec0178d7506a60d5403f8351069e20f441a880f009a3b6447c8da7077236f46458dbf0142101c4bb4dbf89ee3fe2203c3b91b7e42dc19a86e1080d36fe6df8b929b9711e45b24c8b877236f426187cd014225dc64581629b7f2eac5cf8b9d08f22d945b74c8b877236f43e684c1116a322a1dccf3d16ee2e541dc8bca9b7b31ec62d8bf51712302c9fa8b65189d341e6168d071851243e4878be49b7730d46138be716f62ff45b28c289b5f130c50a8a8b264a233c8574da78c0a175473d82229b4b36fc7a6807e9b371eb47494a7f94fe30b26c6d06920c601fa658c6d11fb1122e2458be49447379c3d9807e92af35d437cc35d1efd15e63828578874722a41d18203238106d663681b50cfa51020dac8ed18da06d445a920f17b906d682f8c6d2a1623dc47c8c0b0f3e06d40208c4f186231ec36381b3183e316c32b80e90daa31944fd84eb142a3a6c545820b232236d42168dfd178503a607e83e500a22cd437580e88af300bc62741b599625432087c0df07de1a2402884a51ca2288c0da85790df2043c4ab83550a0a444473a83868af3288c1f786891ca206d42bc86f1021d32c66c683e50d1206cc82c8c4101fa3f4c6498cb1161a177429288f908c6446c0288e469b2b037c9ba4d8d836631b4a208d6581fa161a658c27d1fa52ae68568d911572201257ec02f11ee313c3608c5a879f0ecc1e747578d421a7c0ba84c919610f3e10d83ce8df30fbc33e91cb0df21d5c728499d9aca0daa277c6bb20510f3e72a8db48367018c63c8c6d116622d46208bdd0cf2526427781b3079e2f0c6b587cd11da2672277c06318f223dc27746038d82180a277cc5b18da22cc620806318f222d45ee867929322e9c0178c4f11da23e463d8c0b0d8213bc3cf88c30f9a2cd4632860317862bf45458e35097631cc6668f570416136c6fe913d161a1bc437e804d0b663d1c980851f132e3a0c101807e95fb3bbc4cec4bb20dd180e2228db51abe2bf2277cc5b005e313c0318c7911da31ec36088f9181631b44598c41116a2f7433c9499174e35ac4648bc307520f942228db51b8e2a2c54880b5136e249c3148afd0a062c721e7c06318f230c447688f911ee31ec7428c0b18b611146da922515162e244db806318f231b445a930917ba2e9c03d8afd18c906ce0318c79186223b447c88f709de31ec7428c0b18b62a2c54789b7146606cc5d383cf244a11145c48afd18ca01eca8643cf80c631e482f8bc3079e0f64a8643cf805e313c0318c791e520f3a0d9c52d005e313c0318c7903662f0c98483ed1a8e2e249f5864303ae361462044ef80c631e447688f718f63a1446743cf879e2e9c6328bc3186223dc62d86bd09de307c33c88f911921e7c4768c6d18f622d44678bdd15162cd41a78e350ee2082c1c38ebf164113be35e84eb0f7a36ba1e7cbc318620fb49f588f718b61af44fd8a15151623b47778c7a836700bc6278c1f1dde2a2c50a81b30fb223241f1950c83671a3c3428b89079230c2015d06f119e2a34733802b1e1606ca015d06f119e2a2c71a94f10ede1dc44908a8513522a3452a8e67136e256c50a821b042a08745ce8b95174a2e8c5758b2f0d724dbc2228f5b10ba17cc7698f7323b615cc16b84ef0056250c4ef8b6f0e1236b46e28a81079e2e443018357092e3f0a16bc9e713d6267449e805905ae1c2482e4d8981be451a3bbc66f0bf91ab68178776894f129c5b98bad07822f2a235cbd50d5a2f421c0c19505ee0e0423540618f860cd440880611c89360e214906105a135c660e8b011749097e18f825e9ad323dc5ea4d67994a154c54548bd8f9e22f26accfd72405355643386a09a9f53247ec861308622e0a6a5cc4f183e2e245e18bf50cbe456a58dcd4b16ee2c6c5b84d4b9a960f141e08b949a972ec41e58b8e9a6f2ff45bb8bfb0cbe345a698ca2f1516509c68e423f89862ee45da89b1178e08fc695ce4b232134965c68c5f1fb230d2690cbfd18063f645bb4d1d98f6303c5c68c5f134e308a667cccf18b1345e5fe8b771762411c6004d0d97862e3c5b88bbb0d4e2eca683cc3117fa2e645bd8c1129621a9a681c8130f7533fe5c491df170d14c643b887900250dbe63d8c0f171a2f1c62f8c3506de308c32d80c70a61333e6678c2e811717d419a8b0114ce26544fa808a8f8b006c00c93eb0cf2147c1f186390c7a070c705453183ae17d44d38d55145e28c44ad87c50a620482679cc07170a312c6368c2d18ae306c66086bd19b133b63e794a907da1c5a45ec7611179339605a829299b3284c4d34cd1916a2e124bbc8b5180d129e2538977176128263e794b72952) (ReplayFast.packedGroup 6 0x233c54589b7009e0f8c37b8cf308da08fca1188ab06b65304073816f02a2021424f8731069623ac151885b041626741e0800316f22dfc3d587ba8273130c56d8c7b164e2dac5e38c53186a317c5c6865b0792286c6858961124e28b447c8c0f14e234741e08ab51eda1d3433c9499035a1c1c2f98be11a361cb2057c83b005e028447b84c300021f3ca5b812b106a203c47c84a7015e0e4409c8bb908b23bbc8cf84108273129c1c881510272401a0a8c429180104e691288b516e502be78980a180021f3c095802f107a1d7405080af296e19bc2be86d509fa161c455912b05e102be0009251000204e434080ae827323e40008ed90daa190c3ae8e8301421f3c095802f107620d44078899023a22ac1ad807f09fa1e3c10581391776317c6018b8117da231c1e08d5f19e904e60a8819b032204e46118bb316f22fec5f286c107820dca0c8ca2d1a5240c4360819083372afc5a78c5318962c2c60a8c0116fe0e643d581d7047905466228bb70c6a304c5be8bff0bea44e209cc7050bea45143a586c114e104d662580f7916630da057c6d51db102863e78a7a800706d45c44001825600bc41d8835101e1d7447b80af09860bf4050813506ba23241d488f91c460fe485b81b5284606444ce8a910416249c0a8800300021eb4a6840039ce23382000c2fd026a02841ae88f9106a04ac46483f9036a23dc41d8e23216e508c407802f015e130c0c883a902c636bc724875d133a082c3c784db1d764d545478a33150a26a44948a8d1cce16fc06080b508da1bdc671883d09ee066c04488790b16203445582c906360bc41b088eb0a9203dc381813903921d1c001800082a32f645d18c0715ea2fc2001c85b2846203c01781911522249c32b890f09ee2a3c5198a85125216fc05a802319c605c441e875d01120bfc2c5880d11560a94164831b05e20d84475854901ee1084381813907a249940e481a70e92220c25a8afb172a085c7c04001a846267440785bf016a008c0da81710fca3b44a6190cf111a17cc2f6873905ba24cc48d893912d226940cd82ff21be0f4493281a702a2326c34f800100062b7a0cdc801072a23ac2509121036e066a1cac8770b8a00421aec13505fa20ec01788f7015e04ac6718171106a203c47c87cd0f3e130c0b190b72846064454889271c92101c0da83950cae243a09ac2fd107600bc47b80af0256338c0b88835101e1d7409a88f911561be426287cd0f3e130c20381b5216e0e542a7850706ba3f745fe454f961e2eec5618b5318ae2f545cf8c0318522a741d684451b8a0f344318865133a0304240820d19390e560da879f072a2c3c5dd8ac316a6315c5ea8b9f180630a454e88cf075a11146e283cd10c62194545899d0182120450a820d042e40421cac1b50f9a1e7c1ca85078f9a2efc6038fbb068e3b3ca7e43959c820d761ca8a8d1cce22d41ae440789862c6c67984c1080e31ec5d58c5f1846303c3538b8c898353242608c28880f33cc58d84c31a0e0e44203950a87232eec5c08c03018e0e42203cb1b0e2617d42038c01176210a67778d3f1a41101e6868347244a2a347338f60872b0d1c7778bb886df30f43d68b9a826b1d7409a88aa86bb2e447d68bcc826b04ac17e80a111f220ec01788f7015e130c407875d06ba1be47e584cd09b613dc1ca81231f6e04d46388bbf185a301c7448346826b3edc2618edb2062184c9a28a1515160d1c91c41239f1218e2050c2fd107600bc47b80af098604ac41a880f0eba190c091812d026a19f445588f91a0e23041ca80a10df20dbc674927e81432c6c6de8d37080e02821b7c75d115623e458d8835107600bc2618ce3101e0d74662849b02aa3f2c42d87f509b60dbc213842d1d1223621cac02f107a1d7404488791aae141c7e592c7099e45e209ac2fd1db1048e47c80af0cf21a3c3e6864305fa20ec01788f7098604ac6718835101e1d7409a8899072a37247e584db0a9e151427b807f0df205642148425085610b43fa8ad911d6184c3818d0b142a2794a7f8a2d15163bbc53881228853203c47288e7191e178c3fd8429085a2b643098a15151623649d343959636130c6d78d17080e537217ec12b0eba0bf43e6811d1f9613dc834807e85fb0bf441d802f11ee02bc37b812b19c61d741ca867d11f223147418b3508da1e0a1cac2fd015e23dc095802f107620d4407875d023a23e434881b5025a0e546df8c44872b1a440da812d268a53ec261901f112e190c7778a8b142a4d2430984db1b4d0bf641d802f11ee02bc0958835101e23e41ca93d905fa0f9403d9031025a06d45b48dbf987230dc5cd8c1317fe3bbc19a881a96d304b446481b509864d145b488b3119e2e8c7dd945496d3311c5dd8b9f1852233c2228d59066a0efc54880b5124e29f40e484b4912f2e745dc8c15066a0d1c40dcecf1bed0bf647b80af072a20d441d88f9005e04ac026813505fa22cc67942fd872a047444b87cd11ee04ac41f88350eba3f2c17e808910ee2da416788eb101a206c7d58562912f1f341ca88f7025620d43ae84971b923f2c17e8897044529c662f8c0f03ae2e321cac8f9107600bc47b80af0dee04ac671875d1d0622ac831846d06b601fc1ca8fcb0f9a230c074878381ce05bc042849f020a3e721cac783099a23241ca863c815f29c4057812b0eba22ac831835b00fe)) (q (ReplayFast.packedGroup 6 0x21fc9bf909681ff025c07f4757818e344a399c0c71ab11b5e05a90a089173d4403f417f8f863a4a04bc48b17ce01045f58733012e1d5c3e6848b00822fac5f38769118e2dd447b8bed0cb61b5c5178a2d142a34a4659883f0cf22fa438288ed02fd20fe24588c711ee2fb402086d7145e28546598bf1012e1d5c3e68d6b237d1b5e245804117d622f447c88f717da2f9c4638b750cb62f8c0eb80970eae1f345558af7107e1d1c3a688c90e120ea44768bf90dae286c50a89271516509c90a91911ad6111c9ee8bc88daf122c0208beb11ee2fb447c8be3118e2dd40eb8be70cb61d1c3828be90e9a179404b87570f9a32cc30984db0dad231e3ab809700f6474a45ec8f517e91d5e245804117d62f9c3ab87338d8e1af43998bf88eaf23d45fa91d311f22f8c5f2848b0082025c5f888f717da22cc5f488bd0eae03a633e80e8917b2f9c32b8b75134e0b245178b93142a32cc6728614891723e424548978f9a3582245c8f717c6474c04b89c309161f1c44b8d6a891700bc5fa8bed118e23b45fc88bd00a22f945c98bf117d61b044598be90cce2dd424582c8938722f45f188c700a2474c5c98baf077e23d45fa833525aa00bc5f592f117c62fb4a118d011522249c55684b5121f072472348d98206161a463d1d3117a025c03d86850a061f340268d6b0aca15842e988f50b6b140c2da86051ac21e4c0358b608a3b15942b085d30a3a181245ecbf1237e025c36a88978cde4b5243ac71705261df4424c75f00fd1c8e09f844f9c96269a04bc8f511f22f8c04b802f17d6113c5f78bf50eae2dd447b88ed17da2fe4391813f0d822ebc54794f91466269c5f2409791ea025a3fdc5870c51025e47c8be317e22e4c04b91be8e5b136c2be444f91f201045f58be711da2fe4363872d17e22fbc5f188f717da1fec47a8bf521f646cc3d08a8d151e399c519883f1a8e2e4ca61844f237d20fe321868f0cf22dd45f481d71b091fee5f18041175e23d4391472d80822fac5f388f50e5a4bc45f38bef21f61b1c654472d97ca195c39647838d1223223abc8ed11ee2fb40178beb17f21b043c18a8b0ead1e0e0178beb11ee2fb45fc86c117ea2f8c5f88e35142a1e0c5f790fb0e462ebc9848e9117ca136c4598eaf17d21bc45f347838f9e52dca064757a84e233ca0e91b3046a203c3ae87cf0f191c8e5f88bf517f232946b38a8b1726285439188f717da4c241b18cb325b246fa391cbf10ed22fe487d8bf5194a2a2c71a8e9109b62a3c5198a8d1cce1e845f28db917ce1c8c396c8f717d91c8e5fc8beb0e6a37ec75e86c11166216c5f989a717d22dd4813913d25662c3437e80b500d616ec2d68b59100a22545e488a90e5e1cc4507470d8e3a18e237bc6570f6a13ac41383331bc229946fb45c996520e2204bcbef17ea1e8413183350b921c345d786f717f243ec04b8ed314ce10b471a8d4300c6082c6fe8bf68e1b2fd45f7910321f62fe437bc8ed01fd17265fa80ff089f21745f9826317de23b45fc8d6709762eba0bfcbef17f22fb4360861309b6463c296836315562cec57b88d3119e0b940bf880f0b460164227878b13d6128c3b0875f09e23d0404f8007254e41cc2a740758d421a7c2e4814f00ea15da36fc3e10cf62122271c7710ede085427146a78cda498a31fcc61183631c46168dd318ad01e603c86148b3b317c2fa8c7a8abf3eec62b454f80461d5a2a4c8cb1cd914363f286de89af129ca7042f1805e0bc222cc59d17e108f6096823c8853232ca78442181b24f121e6c3bf079902b60df80ac88231edc26b44078f5a3ac21ccc01b117900a63288028872b0d646c5439182be507a1b0c7a1222d0d761a7872286b700bc8cb434b86ae28d20b6c34f10e903661ac816c80ff036403f415982b201fa0a9c15300fd057e0af807e8207040c03f40cf819e01fa069c0d300fd0346068807e82cb059403f40ab815601fa054c0a900fd05b61ad807e813f027c03f4019803205b20b4c01902d1005e00b816c8637005c0b44107802e041a084c017021108f65d18b85183631b46bd8c06835b33fc5c04145985a2f9c0f5814480fb0d3c0d687310e5e01f418d41ad869e06b411e831b8742379c2868e7685fb0f2c4e142c987961a9a11ec49f00f906b60cd933b069e02240d685211a5e08f459041ad8112066c99d834f035a47cc11ec23504b906de5ce86c7173106b60cd804f01124cec1a78d230c76470411a8383035a23d446090e8835b0d3c11a8383085a0a4c05a8643005e1a54478806318a230cc63e92012321066e1a7887501fa211424f849d24fe3d3c12e855f00fd0646290867b0c7d05be35e8da282730224042833f03b502be40788351076338c0b8802f0256000405080af11ee4d2447c80e7098604e40b788cf15162a345478a151cce28cc0c88b09268a3edc30a8023035a4d1ca36870d0e0a1c2c6258b0b033630520d6cc37187a2d2c5838c3918261c24383819b8f56484c68d8df683233de430a8ccb193e3f645be8c9f1fb21c145bf416f98a6317c3828c448273130c09c88cf206104e647c80e709862a3c5198ed927b204e403d94fb1c4e054660988b3183504e65478a331516285466088b30c39039e0da8898815f028400087cf025600bc6718171107e20ec41a880f0eba52dc47b8139015e1b5433c88f9098605c4a5b81391d06) (ReplayFast.packedGroup 6 0x19e46188c1f196250745458a8f142a28cc309861513f61d342998535016a4cdc149820b05fa2e9a658c719092e18cc69d4ca986a2349c33788ab1496318a647c937195e25a40a786a498c719bc42486290f020e220e5c0c7078236cc13289b513aa2204414882b0ed643fc0e594d286631f0c198882b1bed2fce6058c0910ba301a0f5c1eb185927ee35e89fa90372ebc60f417991da05e23bcc85d26d9146e6308c6310ba3192283c0430bea1b0465c8a8b151e27d4519853f1fce3e9c8a28fdb28da131c283851a8c7f30043608c0e8a17206c65c45078e1233ea252c3ef0d1212946c4417997e61e7c5f78779175e18fc3e78051005e23dc47c8cd50bea2f8c6358ba31896301c409885f10c21b0419a89250a0e05e42858b8497c7014442e8ba518123d743808b8717ca2f042858be297cb2e9419a8db5088a0efc5468a911cce249c25a81d5039e2f92285c68907de142c6c447018cca0b220bccc4b0d82204c6168de90cae2a2c5468a8f1d1628547338a3309ce463c3808e270e9a1c240bc8d528c7f2fcc3bc879f0fbe00bc47c906f175e2fbc391863f10ba318c6048b8711ee0fdc66a8f5d1ba6475c0f584db116630fc95986f1016a3c2c5ac8c8f17b518fe5f78baf20de1c8c6308c4b180e2e1447b83f719aa18fc77786c1151a2a3c8eb8e671466136c8a28c3d25661bc405a8f0b16b23824647c39501fa3f5423180d28e471c8c6258c0711ee335477786c1089d1c8e42e88f70e4633525d7cc1b10ba3072391cc631eba31343918c088ef32fbc5f9879f10b606d40018c73183e31b401788f7189e316c36086652a1a1de404b8baf18ca23e460591b3253a10d45458c3111664e3c71a8c4109b6479c3378bc98afa44f4586820b1bfa4c0437e4baf91f22fcc42d8bef2a1a1de40178baf04d709ac1ec8bc2975f1f3c5d3811d279e00bc0018c6d181622cc62083cb036a3c2c6a58bc9175d1de60018c1f11ee316c332802f189e1b04636871906ae23e43818c0b1186075c4598747188228b445588011a524ccc6da87df0ef22f0a3bdc8490ef618a25f9c1b30f9a41bc5f787d90f3e2fcc6318c6b174a00bc47b8c4d19aa04fc5458a911c6a249c3b88f2f04162f0419188f907b24cdc05a8dfd085a1f645d28c09066a2b045c38d95185e2a0475f8c3e97e71f348378bef0fb21e7c42e885f10c231845d1802f11ee312c66a86c1027e475c5458a8d152238d47338927289e479c785820b04322fcc5ec88f917462c5c5658c0707660cd47498dd71f020754224940a97e700bc62587cd18c204fc5488927151e28cc47b87d917460d3c1ec8dfd070e10b45f98c3d11f2301c19a8ac11d7e2e125f9c34f07b20e1c05a8dfd085a00bc62586c1162e2d6c2968705150225c46168b551b2a279c47c8b85127a301c3288dc297df31c463d885d18ed2fae1ab80fd1f8647041d182cd26ce06446a285d910192fa60a186a48eeb1dd43b7821b0f3e4b5c5d3464ba0aa168229ec02f04d7000c04b8c0b11ee316c9128c3103ae11141b188cb16c62b4c0da83a9189e22646de8d010d822d941f18a8b151e2a441b98dc708f62e9c325866f13ea28cc4938217016a030c56090a10c5209a41358c1f09b6199402e853d214617bc8774bc98cde232c5f48bc920364fbc3134be997d2140c2c34be98cde18ec3128b0d17d223243a786fd00d616ec2d98ac90f26273c146823897d319bc3e6857c97932f243148b0d245e4fba5e4c6bb09fa040c4e88e230a0636d45468e672a1a23dc70488b517912f9e5c38c59183a2f0485289a69793315c5c28bbf18d6306c33285f503ae204c89b4a87939608dc66b8629070a13f459449cb870e272c1c549139116224c16e8305122521be382886e8b6b140c3e686850aca15842e985b48df70d3c37d46ab8d56301c4e5838707b23902359c75f0d65272e45486b316511ca614784670e5121263b088488e531bd41478cf1046e1ca41c488a91652212e27e87908e530a3c11b86f519e2188c42546dd86a21ca414786e511b608dc36e838910971e4486088488e530d444e58cf1109603849b48a87115510a65c88bcd16022f2a0dbcc4f00060f245e1402b888a128c1b188cb10fa2f9c40984071e0621745978aeb17322e740db8a8b179238d450a8429115a1e846a18db90ede2ea44ef88f71b8a463c5cf87290cb600ac1f28b6e97cf21f46178ba5088a128c626919100c631d45458a1506c6359c21488f717c6333a5f2cba50f5a0cd460e8d711bee218c43288291056534a5f1c8b511662f6c61f807b01d12f2654588ad151a399c50a8407175223dc5cf8cb11d7a2dbc45a93b8975f30c42038c2e97271d7c08141e7a4e6079c28486289713096497e8315053208c4113806d09f2040a5bacf4d01a12da636391d696c306240dd4b35832a109a203c813080d29d64328a749643208c8ff4af7902600e257ac8cb18d629fc65c4adf977e312c616915b17092b665c78b9d1732456c5b74aad982a2ecc608915b16f1162651d8d290ede233c26d85889557200444485c500252a761f58d88927f147c49f471b8e36222238fc71f1c0929ee2db91d4946b0f5c88849099212234a463c8cb1e7623d446349e58e361c7c00949c392d245a2463c0630d6d22f61a79446837722f40dd831a917b4df40dd8168845708ac1c4483f90c6)))) (q (q (ReplayFast.packedGroup 6 0x23b462943af916e2f4a169c8130a1509ae1e580430f86075c33285f512be27e451981211fce269c05a8dee83d70f943c141cb9a1628545168a8b119e3472083c66f1d5a29ec314407580ea23b45f7407580ea23e4083407591f209ac42e817911ee335403a81cb075e07ac1699309079e206a169c07504d621745f9817903960ebc017802b05a63c2a1d7c78307ca0c8a03ac26b10ba23dc66a802f17ea05e447c8bf300ea3c2c1d78b87089e1e0c1fb83e5174a2f945ed8d670dad113e13588f917e623dc66a802f17ea01d4785885d075e2e1c015844f26123072227c26b11f22fcc01780751e1600ac0f5885d11ee33545fa83af170e0f3e3bc8dd30cfa02c428d407584d621740bc8075170e0b4e570877880eb0d4442d826b11f22fcc017885d11ee33545fa8179022201d44d38c1d05a61a14a7c8d6b119201345ed88b7187e33144558c8d079e292c290927100250b4e0eb802f10b607ac32d874d0e8e220c43f87031bd21c644758a9117b611dc49383b50965072e135885d170e00bc47b8bf500ea335447c8bf3134e30741698c4d02f2025c75b81cb1e16113c0f5935d0cb62a443a68747124e220c38290a9158230fc3c293eb1749113e3428d6b0645072e135885d170e23e475b8097005e23dc5fa807519aa2fcc4d38c1d189a219443183c1114a072c5b28ba503d64b64237407591f209ac47b8cd5005e21746268a2d1a5204fc28d8a37124e2e1c5fa817917e60b4c5f18f0b119e220403a80971d6e42a49ae876b15822f6c1d48875174901d6135817911ee33540178bf510ba21945c38a2f145a34a4626813f0a362fcc5f18f0b119e20ac41489c5142a2d7c5678863080222cc61f8ca903d6196c90a918f0c26534c498870912c627f434f84c900e9041e5f9826b11ee33540178bf518d6312c409844f170a041c0eb8c3d0ca21c1445b874717b228b469489c50c362f8c46a86a117e23c2c2168143092e394a227c26b17e623dc0178bf50a0e36d42278a8f07ee28cc2999309175d14ce1358179005e312c63588f719aa2fd48a28d812585141e1358c6b102600bc62588f717ea33540bc8f0b07de2b843c188c9187a37a43478705151e3d6440d444f974609ac635886117e623dc66a802f17ea216c2228db5079a0efc5458a85152211dc4db89a9124e502c0ea81cf17462c5c5ad8acb005e312c65d87e711d5041e0838bf304d600bc42e881311ee33545fa8b85089e2e8c4528f0b0a0e0f64370861b0a651b865ec826b11ee33540178bf5170a22947858a91124e0274299ce5d17e1113e135885d170a041c409853304d600bc1f693eb1036013c6768722820f2fcc135881310ba00bc47b8bf519aa05e408394b7170a14cc1f68d2727d637a4227881a8a6705e4a5b8b8504d600bc62588f70a663352083cbf304d6217458b8b5b159600bc625881310be218447b8cd517ea05e45d18335020e2b846c083e51e160ea45ec84451b6a359c1e686e1150a2a4428d8481133a2fc44d489271b921d7c10b84b5013e0754647410784d621745d18bf311ee33540178bf5170a141c08388a51e15041e5f9826b1026217447b802f17ea0f640838bd902c2025a283c26b10ba2e8c0178c4b10be218447b8cd502f223243218679103604b4283410784d6216c6628bf310ba2e141e58335102623dc66a802f02f223141ec8bd90eea23ac31c863b08ee135408392cd0ece27546548d291bd11dd65f9826b11ee33540eb885d162e2b2c430802f17ea1c0c3ba8a8f152228cc4938f63096a375c87f94ec8eeb09ac409885d11ee00bc5fa8af5130623521e7c1790eea19e4464872f115209ac01788f710b623b45f78bf519aa23e45f98cc518d62f041e7804d170e0a6c1d78637294a42d21e7cba518d609ac0bc8ae1141e3c2c5ed802b079e1b5e5ac86d70a352f0647c94b707da0ebc5c347758e5e216c4738703115209ac01788f711da2fbc5fa8cd511f22fcc662817910361dd48f885f51a4e19bc31e8bc114963c2c5f18a8d151e399c51989a718c631ac5f294b717cd318e42e88131ed252dca7e4bf599aa3d74360885d18952f8e6da8d7d1eb92f06454802f084a2ba40dd937d09a22c324c1c72f1002216c47388a911f22fcc4768bef198a00bc2168445084a2ac45748f0b222a318c1f44775903609ac47b8cd517e600bc78081eb1c4e374c516851b1a522bd46da88d317c63c2c21689828a673c2c13586c1075e217465c8a8f152228cc4938c0705fb0f0417e43af978230246da83c1151e2a44519892705fb216c22281d71df612d423b888311d61c0c3a4426b82f2216c001802f11ee313c62d88ed18f61b0417e8bc30a660ebc47c8c0b03ae36d45458a8f1c6a28cc9128c311a4e19bc13583e325ba1c6438187471ec619942f28c1f0aca16d426d906f0eea31921d7cc7305fa216c4768c7b178600bc62788f718b61b040018b6315a62c7c5ee83af11f2302ca88844503ae36d4061899d12122a14548847708fe12044d4892711d6376c3f3c703195e1a7a299c8ed005e23dc0da88f911310bf60178c4f11ee316c0bc8c7311da31ec360800311f2302c0eb950d1ad6190c17e8c410e0a1d1c5168d29138a1a7c35087e70286186c46a923b17e90bf60bc950d1ad6190c1a783d9000623dc62d88f91816075c42d88ed18f600bc62786c11a4e) (q (ReplayFast.packedGroup 6 0x37c92782310d0503e61a78b38807f00fc5b3806f00e20154039805300ae22b46a940958d123f5472381b9255d02464598b4a807f00fc047c8ed16d500fe01f8b4b00de01c402a807300a6015c4598d52807f23dc5a980f9166623d45b1806f00e20154039805300ae354c3d688cb04c6024c04a86af0d8200fc145946d1462399c448809103d100fe5a986af0d8200fc4ca808f11ea2d8c037807100aa01cc02980571aa61eb404a8f2911f2533c59f882301223a1a047c0f9166601bc038805500e6014c02b8d5311ea2d8c3d68093011e0ea41ec827504922cda048c6af16a600fc4fa899501f22ccc47a8b6300de01c402a807300a6015c6a987ad1196098c049808f012a216c03a8091145a28c46948e67027e224c5ab880f0eba0eb45a1828b21ca14fc26d879b04e21e421d6c03f132a23d45b1806f00e20154039805300ae354c3d68f290f9a0ea42b4820b200902465a986af0d8200bc4658093012202543a687490e0623ac23b828b075a224c5328a6f1a52249c09f8de909662d5c1d48ae4875b203c4118b570eba3d0444b8b2b0cb62d1a145cb4300a2199a01fc0f9166623d45b1806f00e20154039805300ae354c3d68093012202544eb8a2f14ce224442d86af11ee23e45a98b3f0d821d2438188eb08ee4b342598b2b076600fc59b40f981f22a2c35788f716a61b046da81e991f22cfa07cc26305162d0c47a8b6300de01c402a807300a6015c6a987ad132a27d41d68b3707be03e45a3864711ee23e407440f991ea2d8c037807100aa01cc02980571aa61eb414589f5168603e45a588f7105e19345a940f980de01c402a807300a6015c6a988f516c61eb44ca83ad166e0f7c1f2828b0762098c0288b430126024404a8e3d1aca3f4c47b8e4701fa2d243128b0d0e0617745a981b907461aec0f48a9301f20b4c40793e916bd0f7e037807100aa01cc02980571aa623d45b187ad05160ec44fa895b16860d8c0488b2b07be2d1c280866511ee2d4a280d0e50e5a52ca1efc0c70cbe36621d8c9f512b6023c0488643296619f43378b2b168e0f14a43428b91960a2c33c86850d1e1a2c6448b4b168e010459584c3076228ba145c8f516c60a2c5ab87cd00de01c402a807300a6015c6a987ad0a02082c2b48a6714de265449383ad166e2b8c1d483df167e323e2228fa88ad32d8c049809511262244407900b00e9140647a8b6305162d5c3e6836300de01c402a807300a6015c6a987ad04c6024c04a8569132a299c4498891101e01d401785008ad340141d488c8851701bc038805500e6014c02b8d530f5a024c04a821b10460a2c6a143ad80de01c402a807300a6015c6a98093011e0eb42b44271841609c2644cb531196024404a86430d0a1d3401784c2814f0f640538d6a8c8f2d2c323882e98c713d4312428b94760a2a333cb530cae19943268b471656199c5a5491389ea18a219bd1990e8d051e16e8913066e26b44fe893d0aee051c38486a28cc30fdc06f91112396520c3148a290cc10f463e7887483bf018c0ef8c6308ee0f42631cd29087614f4469802f17e226d41b680b5193a48ca1e8c53d191e30340ef847917be34a421d88d3005e241435d83a907822e2c65e927c83bf34a463188cb0a7a323c017924918f2208c633836308021ee43ae8c0d101e2fc44d583d11ae60a940a18807101621dc43c8aa10026331c1e08c8903be2e2a64ec6bb22322412647c8ff17e131ce5918ad71939318e47d8bf097e71d74436880697e300bc29e8d290876234c0318f8a8a7b23dc017853d1a52492447a8bf3104631546ad8c488a7b00bc6948e5918c62fc45e9853d11ee232c261866f116e18d2631c53d11ee2fc4465903f09861b04337950097e314f4694843b11960d8c47b8bf111f249244698f03101e130c7ae86890eba283c663878b0f9e2c6a507c4fd141d2fc647b8d2911ea2fca29ecd29005e23dc29e87c717e22fce62d8d5b189d2fc65f98d290876234c35d88f7119600bc261901b1e062fc47ae453d91f223dc01789b51a5210ec20088c911ea0ea429e924911a633d4781880f0416402c7ae4bf3936a34a421d88cb17e623241d488d306da1aec05a862700822fd647b84c297e723e44da8d290876232c3e7802f11a623dc5f9836d22de18fc6014bf391a6232c26186bb1cc92fc63ae8d8c97df018c47c8b6697cf0ad4121492d925624b44b189330b32168c8b4861897cb09e49138e1495a30d3c4228ad11f852f0627a922f0c512ebe7a6807e974b17b438387448abb19b437890930c522c34026807f00da147c2ae4b5b899213c22e6c729248105be384816e8b8f14642e385cd0d3d016e313862900b6142257ac8a919912b3e48d893512d22454264916894f7034c3144a4b80361d942ed4a0f81b222aa015cc010056312a4c4c0af0a031d743c6878b1536140427b85da92bf257c09f49838df222aa2aec5b30ab9257ea668a8a914b037c543487f8876371a42fc0b50df5206e0eb83cb023d079e33792db0c7a070c0f347e781a6189a3c2c4fd12ad1de617688088eeb06f418d472386a21d94525807f07111b861a88da5059a21044c445db900e202c2ed858a8daf314c6008b9d104646aa24ac423092a124c0094533813a025a28dc3ed1e59142e02685b48a0f1f342818d2702624aca237c8f91805113e47c8bca879f) (ReplayFast.packedGroup 6 0x313c47b8c470bea23b462984451da2203c4098c4d0eba1e2c04587cf17391a3662588f5189e23dc62388ed18a6494403d8b9d182a101c626875d0272000490b8791012e1a3429e880714ca216c580470b91da314c47a8c4f11ee311c55f86d10c8a36d45458a8d151e28547338a33244a37c46e18b7f00f630549098e250e1624dc62587ab231637dc415883e87471d841d14a9f8d5e06ba54dca9b23d50a7e11a87cf07da0a7c1518313153e37f46bb4b6383ae3932285c07b0a152d7e77883e889b3136437c49af8112021419f498f90c229fa127c86f131e093a0e9d05d20e6074a090c1d70796206c4d7812096af0acc1568a7e96a72dfc3828b808b27164c2c3408b8cca022a5a7c05913d52d2e380844e968f036408191c0968b140c2b085650ba647bc93145838b06161a564cead227a02d4a2d858694b72294069875f1591229634483ef11491de63bc926890671cb452d8832968729a46fd4a639262298a150c685023e0a8259fc42917b92cf60ea81cf14fd2cee0ea81cf03c9211e06c83a68a031f4442340938fa242542808cf101250a5e33684d5127e0a5c7014b3981be0a3c46f87be95e317d457848898e5e22221d1c75f28360e8a59bc08910e62d1232ec06b0cb92cce113936a946b0d3c51a47bf87d61efa1a6c497069a3572597c07f0c4d2c4646d94070d9d15e62bc8c40908f236c04945078a0e16d22fcc5f90f6e2c422fccba70f4e31b22d9c505108d16560eb8f630e8e16542e086650d5e17e2146c5030b7616cc1469024950f037c1eb8671150d21d63e583d510e91d6e24e875a965708d43e89024964f1d747c6879096470e043c84b1f8f92409258bc1c319d12c4e0e78936961f13fc8494b0b8eca202a583ce77122e0e9c1ea825c96071d7c3b080d095ff1f440498b3c908f211c3c94afb918e233a1c8cdc912ae0e4253cc0fd14f24a6a579c86525112bbe62e8c430e0a00bc6284aeba93a18ea180c4430601051e486868a807f21043454031806200fc0a34ae7807e31ca418c03f106124b601f892c959f00fc5f24a93806200fc567483f807e00c441f4a75806200fc53a42d7806200fc16b4a7f807e00c465744e3807e00c4271454f806200fc2a74125807e04920f8c03103e115d601f857493ef00c401f89f693bf00fc018901c90d700fc018886a933300c401f912c928700c401f900883cb00c401f81e4928300c401f92b8927b00c401f93bc819b00c4066493980623e8a49bc031007e346a49ac03f0062277a2fcc031007e17e2358c031007e1ac2499c03f0062250a228c03f08a124c6018803f1f4103be018803f01dd06be01881ae83b300c40ec491b806200fc808491980623e0248ac031123100260188008922300c4488491380622452486c031121922b6018803f193521be018803f1281210601f8031127920be018803f126d01de018803f00ed1e6e01f891a8e5b00fc49c4059807e016236cc03f12691abe01f89328d1700fc4984683806200fc6d64667980621bc5ff4647a86e31ac3d58c1c8bb349bc88c45c9901a17642d7424d837618f209dc0d1293a04ea122c245049a2e8a1cacc270e0a30a208fcb290d0e047a17ecb29023f037c489403784d62662018c031162d00d61f08394806300c40318b22806300c458988b3160e00d401b802f11da23dc47a88f916162c9c5878b1f15f61b043d0813f15162a3c4fa8a4914661e7445a807515e6047c57783d9069e0bf425d456990820b3493542fd961e00dc9f58aff1f4e427c4d3864316061984573411f91662c1c47a803500622c4c58f87a1006e23dc58788ed164e00bc585813f151629243ce88b515e62a444938a8f146638d441186c111f22bec79782fd15d62b9c1f1867d297e03f431e863b006717742318524806300d4018803315d6047c577802f11da23dc47a88f916162c9c5878b1f15f61b043d683bf191636d208fc11f11da2c9a08fc11f005e23dc58586c1161d047e0198aeb11662c1c45a8af311ee23d447c811f07b22c3c58f8afb15ce3ca43808afe823f00cc47c88f711662c1c7a080510dd622d4579403391662c1c3e794b715ce23b45938031006600bc47b88f511f22c2c5878b1f15f61b040eb833915de36d41e08a8b151e28544ad8a330792045c08f89a7160602d4321903d15fd0ce63e794b714120fb411a83d102ab01f49a64093a04a08cc14740918f22023e3b0875f14f501ce6388a7f28c901c664f8bba80df126c2128ee91e9a057a02bc2cd058a057c0aa857f00d901565f0833917ad014e4118c5480931b647cc4021807e008484e8048807f01bc038805500e6014c02b8d530122018c5b3808f007e2cbc0318b6701260fb459983f716560ea45f78b3f088a323c4eb89d5136e34a41b68db3016a2d1c72d8eac8127018c5b3803f165e024c039807100de015c02980550ad22d4c2e48d2711da4fac3cf87cf0faa2dac5a194cf16c6208c3578df71d9e3bba2e4c56916a62fbc59f806316ce00fc5978b4700822d3c35e85c91686195ca368a2f145a23b450a8d2916d6463c69c91911b6a02d459d842d16660d4448145c980c62d9c01f93eb165d15a603188f716cd1406336850316190f7e394862b0a0a13f400585c887631f4411a83831152363c59443ad90921e3a145c15900d909c65868bc083d30f543e888748373))) (q (q (ReplayFast.packedGroup 6 0x25c0e283af186e290c65f8927151a42c446784770d7623ac45b87271a762f4a22bd43b11a10ebe1a88f4d085a1dc4105838307121c8c070807f0dc21dd4774434b866a208c5328a6f1a52249c59088d12162025c216847706a232dc2118f4d1b4a01fc16282cb16bd09ae19a8ca71c263b4c04b8a6f085a0d444938f4d216211dc21284231dd202a416283e8805323d462780011892208c47b8133188e00ac5ce8c4d00ea09ac5dc88f918020cd46538e131da6025c5338a65085a0d4471a895b1a5248848f38de907de0f64105858916fe2f4c1c48c37016a00a2135c8f500ea313c0008c49119604cc01588f90dad04ce000802b11361b8a07bc18b0695029e41191a0805723b40538bf50055029e053813316fe48dc3ea8c4f00023124625879f07ee09ac01586bb11da314c41180f7116637ec61b8a67147a44f207bc13316fe48dc3ea800111da00ac62593090d76216c03a80f7068f44f47568587157236449f84133868e029c0998bb907da09ac332811129f2013c62580f7000231241f6826b18961e94a7c802b0d7623b43bb913d1d5a161c6298c4f09b603842fa88231d222e24520880113f216321a3c133177253e4088802b0d760ebc61b82cfa27a164c7564133989603dc01586bb11da44f462984db18961b8c0008c4910463a4465f88f9151a3294600402b91ea0f3c6258c4f000231244118133177200ac61388f918020d1c5458a8d151e38d47338a331d22136c1678c1525b20372167cc4f0002312447b8c470f42208c4658ebd1bf6269c4598c4d10b62dfc8138c37227a04d432e90f50b5a20143b2876314f509ae45d8c151d4244ba09ac66f227a2c3437e41338056309c0008c4907da53e460a813511da1ddc47b8d2718a6313c62388f9180204cc4d38b7f094a1bc406f8f6b052216dc37e8199071504ce41190b280571b8c4768c5311ee311c0158b7f000231244118c4b23b24c2460a402b879e00ac5dc8133182a351c33c813482671b8c0008c490266232c30586e70002312433a923f186d04ce0158bb90266000462485fd189e339c62541338c86197c6a38c14805700ac32d80a791ee311a015c3cf018e185450a8a8b0056241c6da8c0080570004624923d189d000600088f9180100060158bb900020f645e988b5189500de64b878b0aca00dc6d48854806f1e2c2b28561107a41c2000c001182a1f347178134800300ac5dc852d00022294027803707da0f44a54403791ea313c62588f7188e00ac5dc8001114a2dfc5ce80a7118600dc9e78bd2806f0f2c02183350f56092401b8274814f00ac5dc8001114a2dfc5ce804311ea313c62587ab11ee311c4768c53014e2f4c4598249186e47d46548096814f029c1058037240d0006296802b177223d462788f7188e23b42518c270986195c04e8b9d00022dfc1648c4a800323d462784a311da00ac5dc852d013a2e7419a8c5311ee130c62387c305a631343ae83ef1896000409993570f2212dc105822f1d3e09ac40380dd11ee1a344cb8139059d09ae47a8c4f0f860cd447b8c4710b62394580922314ce2f4c4ca84568267128c47688f500562ee4296809d189e2e7419a8c5311ee130c62387c305a631340008c4b0eba4fa440288e510ee004c0d180dd916a2f4a04ec7cf07320fb411a851b053e013c099924d117e0e2c59490830f1e0bec27d812b10a9022e3ae87cf01421e2c27e8982805723b4629844506c623d462788f701162f4c1d5826b16fe13bc61b867d01622e7419a802b040a2a2c54889b7124e36dc04e84b5016a025c0e480dc805700ac47a8c4f04d62dfc2778c370cfa02c45ce833501162f4c1d588ed18a6111447b8c47157e309c2618db5133a2d641e68a8b151a2a3c548820b041a085c05a80c9018211fc2408a151cce28cc493891b123212d43a281c90b9e29f4407881311861e343ae8c4c805723d4627826b16fe13bc61b867d01622e7419a808b17a60eac4768c53088a0d8c47b8c470946176c6da899d16b20f34548820b016a11e44938097096a072453e88c301ba13dc3c7875d005513de47b8c4711da23d41b1826b16fe13bc61b808b17a6314c62783ab0cfa02c45ce83350bb62d6405a83cd08f2025c2228db51522249c25a81c901ba309c32b8c1509ee23dc62388ed11ea0d8c1358b7f09de30dc0458bd318a6313c1d5867d01622e7419a85db16b202d41e68479012e11146da8a91124e12d40e480dd0946255c01540dd8cfa02c428392b30356372402884fd293a03722edc44511ee130c39f8a99040913be04583ae84d7022c5e9863111ee311c4768c5301162f4c9128c27075623d4627866f04d628cc1028a8b136e36dc05a862721421aec4d38c14840b19bc22288f711a62f8c65186bb0eba203c3128ead203622ac28285db040a02aa135c3ab088a2a3c4dd88d309de36da045c8f7188e23b462984a3011630dc3468b7f04d64894613426b894623dc3468b7f06c623d46278c4711da314c33786d5173a01349e985b513b609ac60a468d80f619f436a8051012a03a2045c70b184e022c2818c1509b623d462788f7188e23b46298c4b0f56398c4f98d2917e22f8c90b809681171c2c613862f11ea22ec625868d16fe1f5c0458c151d421f3457292dd1689022e47a8c4f0f56022a3ebc8f710b601d43ae813901423a0c3eb408b91ea) (ReplayFast.packedGroup 6 0x1b3436581731516275c3338133096e23d41d8833500e211141df8be3089612b43ae868b108211fc23d846b1d06025a10cc02f02f6232c31a81731516199c10c822187e6234210cc133096e199c01788cb02f618d47eb88a516a60f2c00086c115861c3c38886cd0d9605cc4eb88f507620cd4409882b119a120434584ad0eba210423d8e5d012d05ee0b98a8b14ce275c3338133096e00bc47a83b1066a00046da807102f60f3c38487071576233c469882b1052112410f868b0d5e11ac277836f10820ecc53a83fb277d05ee01781731516199c6da807118720fcc469417382e622cc27741738cce04cc25b802f11ea0ec419a88cb187218d40bd885b06de05cc0388445077e36d45468a911cce249c448873d096905ce01788f5076204cc0bd8c3d10b630e4465863502e6199c25b8219043e22d42354219866a4e945608b7d1e82304c5808ecf11a505ee465802f0c6a23d41d88133096e199c38188eb08ee0f34038817b043e13dc235417b805e23d41d88667026612dc465863504421c0c4758477079a01c461c8173142a0cd49d292cd095a12c45be83b30e7622942358c250e32184c26d812b10e105ce0178667026612dc47a83b1066a1c0c7d28d6710461edc03884fb119e2a345488e67124e3b2c749885b11d611dc0b98c390e7a12c4259821f076611aa0b9c02f0e0604cc25b88f507623e94411866709f6233c5468e671d96216c4758477066a2a444938a8512520c2c10c844902f612c41d9817308d61c642058096861704cc25b802f11ea0ec47d288230cce13ec4678a8d1cce1edc749859b23ad086601780010e221c1433388f507623e944118133096e1edc27d88cf151a399c74983350b9e3b2c71a8a5d0a1e0e5491f85f71416283442086af0616111c10c82e68a1f00bc00087050e0604cc25b88f507623e94411866709f6233c5468e671d96216c47584770f6e3a4c19a85cf1ace01c471a850f1bca029c29683cb00a212945a944fb826612dc01788f50762199c7d28d6700e2232c38186bb1fae18d427d885b11d611dc28780a707520f2c5a980df0f06129434487df0aab1564316450f805e0fcc33344fb805e232c31a8133096e23d41d886671ace01c43db83351baa0fce10f88b708d5088647a8221076315e462d4221805e00041108699026612dc1d887ad09dd0ec609984b70cce120440988f500ea384c9d88a648443120409984b70cce204c65c8a8d1cce00e4277413389de22cc09941f3831606ea099c02f02663e943e78667119618d40f982210eba02bc884878b00e2136c6da8a8b142a26dc1f9846b0daa283c3218613184908860f9802f000230e43838709119618d447a8c41157604cc7d284ef0cce01d424088131dde2a2c5468a15136e399c52a8ebd1eb6304c2b6930916fa0ec4038823504410ec60eb83c10e6e3d4c49b42218f9e0fb428d877d29f20ec414f8c250aae262c45f878e83e700bc47a8c4102663e943e7820b098e1204409802f02663e943e7820b098e120447a8075000230e43838709119618d462084ef0cce233c55d8263151a2a447338a55124e3d6c3f581f31d7a15b416c8c1304424c244c0898716fa210439681d7065a0c2422484b0898f1d74057878c826713bc131802f000223d433388cb0266039c03888230f4232942228a8b151a2a148ed8e351492399c4948e911a8647ec10a88b318721c2443789ef098e22d403b89a509de1c0c235824f0f3a216c96190df0aa9131e26385190f2e1eea099c4ef005e000447a86670266082c27b846b043e13ec382850f18b513ee61c895f1881087e21684350df6025c24b8d5d16c234ea099c4ef11660d8c277876904c600bc00088f50cce232c3818c39188218d438487070266208c3d0895f15162a345428e351492399c49489a915e621bc4c289ef09ee11ac6fe936b085a065427d821f000e29840f9855510b61eec2e3879c8aab1c6447580970a6711dc20444fb91960b54906915f08e113de45a84ee83130d442aa838508460624054849b02d113be62b83cf187912de5cf83cf1735120662c8c3f079f1c14017800081bb010c19580dd02410d2e5548dfb172d0b5e93085250bbe2012161c5231dad0b06379828f0dca11848fb82c084d7140c0478a7683fb1bcc14786e50586292a0d7c04b07d6326454e4133988a30ec620813f116103764aa886e805721747ad87eb1fca223416b8b54805300040318c5080030f3c47c88f5189e00ac5ce8c01066a0004624882311ee232c0998c47157e07f461384c31bd22a345478a911cce28cc4938e131d2617cc06d802916fd036e1e58e2d08ae43fc85884470d5e0c3c0d7402991ee311c47a8c4f0002312441181fd1bd22a444938a8b1c6a00ac5ce8c011ace2ee41f78c4b1a86082c0148dfd07062f4c1a88532805300ac5ce80011892300447a8c4f1ace2ee46258029069e0372014c8f7188e23d462780011892208c0fe8de9151638d40158b9d1802359c5dc83ef1196312c6a1820b02662a347338e1310b600a41c380db16ea1d942b441fd80562e740008c49180223d46278d67177200a446588f704d6129406f83ef0d1201443c182fd0ab2444c1c38b050c5a49140fe8cee84d700ac5ce8001189223d46278d6717720cd4014882311ee04cc62388bb16fe09ac42d834b1bee3a8422b842d086a)) (q (ReplayFast.packedGroup 6 0x101c23742e7805e1f344c4403d9c92182c04e82f907b23ca409987cd1ad6190c47a8f4117021da462d852d158600bc47c80011fae300c10f919115162a345428a91142a26a44938613007a1a7c35084c90b2e02d4051817509e24cdc14989e713d6082c5cf896300b20cd41e5882b23fa0b9c25a81a1080a053a17cc8f518b602743058c5509021e7c3ec8b9f00820be44c68bd511f2300c10f83351baa12ec66a44b78632097217ccc5518ae0be4a18448198aa315ca18809d05f235ac4598da085f323d462d8823013a2eec75c82f91516329423742f98cf22eec71a8f2f29322e7a04ec8f9013a0be49c8409d8c160104000809d27210be66018bbb090231546528a8b1c6a0be2240c48129f61a3472442f9982e31546dc8c56813b1b1c60b860b05f2120443e88cb0c1602745cf94fb13462b82240c60b1702130425b8b9f0902315a17ccc5505f2486a25bc02f188e182c7eb8c171d1a3154465887d00c6317447c8c03013a1ccc5dd44818a523ae4017860b09823f5c60b8e8d18aa12dc2409430896f2e040178c470c162eec399846e8903098c5c0802f1fae0f6403e85e701f2265c1058c03293635fc903446b816a1af469c9191012e10b41a889030712082c45a823c88a72eec5e18b7117662ed45de844b8d7a3364757418f831e07b21fdc6c509ce17c42b685a686b315cc2b682ad028d00b681c860f00590c36342912e85b342343478503168a04c4314420998e20824857425f86a21d841179305098e3ce4475420984be082416c88f718be00bc000807b11f22e346078a7111ea31ec8188e2f07520f8c96e83d917562f1c2da84c3186a196c7b683c9018e1c0c50d897512c2249c1ac811b259a3efc0758477085a10bc1d38ef317f10a6e14991c084bf23d412f8c6918e2082416c852d11ee317c0178c7b0f420c3442d886310ca42dc1c688f9206238bc33c83e325ba0f641fd8bf9092e0d5c20a87191bd63e1c14d82cb22ee147c0d281591e4636742c58808879f23dc01787c51112331437c89c9002612641659177084602a40ac8f230dfa3ab2186d0b718e24c2c10488f9181e31a46388c7b0f42097c16c88f7005e38bc1d483e507c60f645c68bab178e3bb419a830d098630d43ab8d24861b38bc96e83a90cf223dc44490630eb653144ba85110a3e18dc06c83a7048209bc669879c84bf31c416c825f0cf24c2a12fcc710412232412f83e3215d097e10488f911ea01d4638830d1ad642ba104cc71079e42ba09dc02f198a0d44a38813b00361d941668cb719be16bc403825f0af6536c8b18208827704ec3b18e5c879f23e463883cf26150fce0fb825c879f0fcc46182d90fa6303c63887cd18d231ec3ec8bab0f3e23dc62f8c7720de0f3c01c834f14ce29bc71a89270ee2082c6fe8387085a3efc75f8b8c87e70b643ec87cd09760fca20ac497196d0fce46182d90fa631ec63887d90f9a1e7c29688f718be0fcc42d886310ca0fec5fc849706ae32dc7a68b4687f7303c5d58bc7077e31a47768335080210bc7c88415137226d423e892313aa210413b8fbf21910fce60782d90fb22eac5e383bf0f9a31a477688c311821f4c63d833518e21e7c47b8c5f15b6478441383f3012e10542178f9108fa11ec4dc89b51cce275444884b503aa24621f9c33517d6265c0268241144e264c4c889951476291453387730f3a3b7444843cf80ea0c3216cc8f505b10d56021881a85b323e4638930b005e23dc16c835507e629c46078c7b184631a43da8c5f171a19942ce8001072a0dbc4458a6514da294451989a70e962bc435d870313420b3c89e92db20c6133446c436f8cde23dc017880f20de0dbc43b8879002620042c192db227a15f45a491f10cba3d4472e926c86df41bc40788f7005e0d1c1b7866f079d0fce62f8c23171a19942618c351a3a284c38a439591ee01d442d802f0cde0d1c32e90f5072a0f3e2db85ad0afa18a44028f510ec601fa1cac8f700ea216c017836f826a475455c42d986de31ec61188f718be00bc56d8c7105b2130c61a8657079e0e5463487151b621bdc6858825145a20fa1e7cc71184623dc62f8c7b005e0b6461a88b3188a130c2ce83cf1846195c3d58c690e2a187c6d886f7142e20947338b0108a50f3e25188f707e50b66638930b18e20f3c6118c7b0f56128c47b859d05b20fce34690ae85b331dc03a88f718be31ec017800115b631a4837888b14ce29945368e3514a228cc4d08cdd218e1dc426d82d9227a1aec1f9870310021d2417f8b3c87e71a247e990ae879f40c41ca83b18762041c3b1876501a50ec61d88ab90b0614c21d8c8f7005e04d489e806b0b5a43d440293e910ee200400980fb19d50e5681884a311ee1a3485b435586aa2eac47b8b8d11f2303c53883cb11ee317c611866518f61f0c2ce802f18e20b2445986bb09863114564913d12ba136ca07436f91f2303a1aac7cf206252dc5c68355186a23dc01784c311f2317c0008339178e0f246858a2d11ea34721aad0310f9e349c1f190b686a70d4c5c78ca717610d4e0ef8a6506960d52185cc7d18ea31e4637885d1ee508864d788ea84331d7c72e417b8ebe133c3c5417386a64822099c8f900e3232c333802f11ea04cc25b83b102e62a2c0bd863504323e946b38823044201c210cc219005e00040bd86c11586232c31a870f0e22) (ReplayFast.packedGroup 6 0x2e1207ac00f02524b4c22280f4825300bc10f80f591f24d12073cdd301cd036e03d8643001e04cc0178001007a1b4430588cb0ed205e406d842d033e1a4408881291c4e28bc51680f5138a02d435086fb02864b4c6ae843b012d067e01e802f0002003c099807b0c861da40bc80db0da214b409488f9268a087c7b692d282f301ec007860b01ce1a4447a81b281cf23d40da40db8da246447268a8b150a2a3c50a89a91466251c30a86130d3e1a845d2843f1c4e028c264819f09e224e44f3896313fa21040a7857710c20abc7b9407b801e04cc0178001007a1b4447a88f900f646445478a3301b6389c07381290222196c71693430c3904a609488b3224e306a073c03d0da2003c09988f511f200bc000807b23222a3c51980db151638d4977882302f24b4c07381cb1339039e0bc800f00f64bbc11f88cb11f211b424b802f000204cc01e86d111ea464454289a90d42050c1ab910b08ea05c49698a8b1c6a28545478a3301b6039c276802710460e34305821d126a1a2c07a8a81117252645444179807a1b44007813311ea23e4465802f000201ec8c88a8f1466036c9778823151a399c5458e350c160f646b5879f0ee2082c99b80b501ea2a04a4c8c3d17fe2e6c95e84bb02f108fe01e86d1001e04cc47a88f9005e000403d9191151e28cc06d8823150a26a435081431516285471a8d5d012e41740a6823f25a635ac6fe879f1cc108fe368882301ce03bc1b981cb8ee20ea483f40e790462cc47488c3c80f7003c47c88f5026600bc000803d0da2232c216807b027a508c9898d5d02861a844d480e7150a04fa09ec42d005e000410f8dfd041606da03dc42d11f204cc0178001007a1b4409e8a2d01b601ec7138a1113521a840a18d5d012e508c21a83d915c62fea09ec42d005e000469489c5119e1a7c350880f0ace050c6ae9423283a35ac6fe8787164d01ee2168133005e000401e86d101b6389c09e83c9088a2ddc03d8bfa827b04f432d8e2d0c2a217c5d8413d8252191430a80b50df62ecc03d8b7082532df403d8c1281b7000c7168c0a801f23d40e588f9027a04a40178001007a1b44305800f2932036c1ec8d6b0bce1e7c10582f3036f302c602895f180d036e0178001007a036c6058c05180e2ec45ca821b12bd036e0178001007a1b4411f8a8b151a2a3c5488a151cce28cc49381b71982036c2229225163a154c5b740db8da22dc45c78aa3177a196c0eb87ad066a208c024874d01b6223211fceef11a636d45b69312801f072c47c813d025200bc000803d0da2182ca64820d001e08fc2298d4f1a7e05f211fc3e3119200bc000803d0da2087c8c88a8b142a185405a936b166609fc67b922302061d6c24e85230245003e0e588f9027a04a43ef8d6b001d072e09e8129005e00f4368860b119619e447a88f9118a08fc0e58d97001e179c105820d05e7087c25d8548841b302c6028dd317f5003e01780010c16003c2298bb0801f00f4368860b1a9e08340078a1b1046249c9898b1c847f182c1a78357047e34c450a8d4e8397231447a88f9027a19e402788c11c3a190c094803d0da2182c46581cb092e127424f91b30c222a2c547839d142a28cc93f8d4f0c2a26c405a8eb50165072e46288f911ea19e4321813d025200bc000803d0da2182c46583a1073e041431982590026088c4638afb00ea08340e58a8b151a2a3c9cb933d13f638d47338a33043e47cc323820b0a1a3da45788c1918364144374420d805e00f4368860b1a9e28545458de8827b19f447c80fd07ca182c09e80e90067324c0198fd2827b0f946c0867d11f203f49848ebf05e604f2094c12911f21a32094c8f5005e000401e8129041a3ca447c83d907c6302c5bb8bb105ce0f246048a151516378a106c1290c16232c106921709ee1d7447c802f1cee2c6c69b44818eba02bc24044f78eba02bc3e7839909033fbc263420d825223d401e88f9180e06b658c8c0a8253182c09483a9035a0ce410641ad807a182c09483a91e52532425188f5005e000436888cb163633cc24087cf047e34c43898733142a06b430980af0eba4812094c8f5007a182c27b81290c86196c26086d516e2000c5c28b6f05ce101c5c344f78c160ce41ec820da676537c5a341298946182c465820d06ae125c0948481092e0d5c0178001007a1b446e48e8312ea1d7c3818801020602cc1d3814306321a843ff81a489030d5c25188f5005e00043058cf31aea4cf439981ad16f10e6624b835707c64fac1cc83a108df2e4c741420d807a128c47a862f071a00bc368860b012e509c56f8a8b151a2a3c50a8e67146606dc10683e30f9e4fac38989b11d7a0dcc667820b098d0836251803d0da200bca138a91124e2a2c50a860b012e2b7ca11800115b208347df82e716e2101c667420d8c162b6455688cb1a6e508c368942715162a3c5488a1512b628cc493820d128e184c909816f0e0e137406e8b7106e6405c6f889de841b1b4410690151c990836368860b02fa11147b68d5915162a144ce8b6f16f2030450a89a9042e0834909854f0c250be65458a85151e28544d48a330c2a1a847168feb0146032a0a7c0a302ea053a04ecbad1b6a2f2a01ec03d17760be404e860b005e00047eb846f11f22c246018b8119961ccc5ac864329322f52237c03d1776027417c88f518b62e7c62b82e718b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c47a800f119610b421a8449088e025c9388037000e04fc41185f915162a345488e35142a399c493892100b2196c39c90db02763d8202cc8230da2185402480b50d1624dc1c28841112622341d4873d061e12ca003c00f02f223d40a880090e0610d404b86791dc610b493880371a8e00f44658bd717420ecc02c8ac7000d016638186791dc649c401b8bd718c2351c5d082490f5a23e4986865b0e722e0c09d83ef070622441059048806f19e46a38f4104321f340268c8d0a42004c12f925314bd001e0bc80090e06054433c8ee3085a10d404b927111ea00f436888cb000e016430a8613016a136c1c4838507de45ec5c187cd046e00dc5968a5f25fe3bc202cc007088e11240bc81510cf223e46a3852d007a00bc00080090e121c1c0078a17143628544918927151609e4345884100b212a47e08f4116e62e145b782450f5a2b3a02cc07307de0162039cb7307724efa003c447089205e40a8867911f200243818ee31a8e00f401780010e1223d400786d10222075c1dc80071436342c50a8927145a2a2c3a688cf12324efc5eb8d752595001e0a8867902f2351c47c800f02220ee4026803d03ae111c22484350a5a00bc00080090e121c1c36886150c2602ec26d8007144a27144938a2d0e9a179448c8ff9277e1f345eb40078da2001c5468a8f14aa28cc3a685f30f3609fc4e140078da209e46f1879b0d162a4c4b489fd000e15dc8b44009807a00bc00086d100f6196c004852d00e638b40eb8a2f145a393450a8d29138a112422389470c2604fc07a400982f200241a888f9007a23d40658c07041a35d40d640cb807a01ec32d811102f200241a888f911ea003c01780010da238b40eb8a2f145a393450a89951a5210b430a80b508d6240c5ec8b910e022f3203dc07b001e058203dc17900120d4401e815111ea003c0178001119619f41f7807300f60764065813f10462a34733823f1c1e04ec7658275972222d45d1413b87de19f447c885b027601d211fc6d125c6280a0ecc6d1119614b432b86171c4d032e03d807302f20544570879f07de19f4004835111f223d4007802f000200f460c8e0f019610b455e8383248a108c3aa88e70aa206ec0c840cb97ae31845d0824907664c3456384010da2232c469831715162a345428a91027628544ca8e671352249c42d82750d422234906804702ee24b203dc17902a22b841f7867d00120d4447c803d001e00bc0008a091e8237d410c805100d2451c068822f070610b403d92e31f6101ce47c800f13a1002601e815111ea05e41b1800f005e000436880970012195c32d88f900e6208c415882902c22b84065925523663d045fd40cb95162a1471a8a1513520aa434f86a120ba05343cd86d9129e27a40658b5b0c3105866688b7280e705e4004864311f200f432d8097001e1b44305807329922dcc5bb8d4702c22dba039c02f0002025c01e86d10c1637a454289a90d42052c0a6905d151e28cc5468e671516285471a89710012196c32b815102f20d8c570879f05520abc16e823f00e6436c3a48893126e0c140ec42dd8da20abc2cb85f30c323a1c44980cb060a253443742af8b82172c74342a99af22aca11fc17902a22b843cf83ef005e00f43058de9151a29545458a1506c6003c368827f0c32032c4a4894f129621043cd8329087a3b4c02c8a75183501ce004803d005e00044b885c10be6025c368860b1bd22a144d486a10296053482e8a8b1c6a196c52e80730d1624644fe91d7099215dc430893080e700bc01e860b1bd22a2c71a8a5d142a23d40bc83630da210f4039894901961864264877105ba084c769891300ea28043f2857680e729748eb87710992084c4864059a11a3f02004c8f9012e00f447a817906c600bc00086d1047e389c3a28ba50be601cc5458a8d150a285452a89a9128e184c34f86a120ba13240a6814b04fe208c15480750fca15dc502800900b10aa63688a8513521a7c5458a150c26132482e894705521a2c4fe89310aed0aa63688a8513521a840a6869f1516285430984c9128e10f40048a050aee1a0c96040098ed21b4454289a90d3e2a2c50a86130992251c4a8800905f2084c0db427f899213c44f389eb13fa210402c857710c20aa441587ea80e7025c007802f0002182c46592551c8201ca11fca2f145a285469489c50c26233ca0e91b30d3e136c4078567164d072e45a8c1a833f2dbc6e58b9482f305e40cf8151001e00bc000803d0da2072c5ec8acb11f2301c6da844507562d649128a8d151e2a444ce80c9170a399c51989270cfa23d405881b51746502c1e68335042e073c23f8919047e0b9c63580751026223a11fcc0717460cd43688c1b025a183432b82d3174a21aa0e5c8b511f2003c553819f02a200f43688df9013a2f2c33e8a8b151a2a3c22288f5016228544db8e6714662f748b78b9106d61eb42038335042e2f6c1738bcd0852195c909883f1bed067e0a8800f007a05e447a88f91f82067c45a8bdd1bf22f2c6e9867d1ace2f347078b90833f00f46368c071ba6359c9128c1b174652fc5c24179801e388a0a8c00f1db103d613c869f09922d3c27840e796f2374c5c140db8696208c60c8b01174101ee3688d2b1c4d003e03d800f007a036c97780f50d1e039c0a840f581ea01ec321800f026600f436888f9268a39340eb81299d52) (q (ReplayFast.packedGroup 6 0x125c1ab887315f207840df81ac82f300bc0144135805e312a097c761025d043e7aa830a813b189431384ff01ae01b203bc0770e81007e47c88f717aa23b45f0809d17b2007c5c88bd70f4e043c5b981d9041a4f6a098cd270cde15f4314837f0759027611f810f003e013447b809d179a1f34342850311ea147204ec8ed11ea007c5c88bd917c223dc5ea802f17a61b040878b7316962f7200fcd6911f23b6404e86bb0e6a08fc08788ed003e0b3a04ec73511da23e472f801f179a027439a88ed11f2397c00f8be1047e28243bb8bd7041a2f7200fc23f0cde2f84087830d0fb200bc00f90210a060a3409a409d979623b45f0810f16e6027454788f51466269c5ee410f821e2eb40bc844e821f04c4461823f0d12037ca4188a517a62f5c0c0810f17b21f4c17e82a117ba0e1c5f0820b11ee257c5ea4181847e22945eb80df02621e7c34487d517ba472c31486bb1672136c8eb8be082f3128c09888c3047e05e43e787d5061a2f5c5ee88f717aa08340c041798262230c11f824515ca1f1c5ec88f711da2f745e68bd50bea45bc5c884a3154e2f84222802f17a61b046da8a8d1522399c4938b3f0662366c3b5817910520754357424597222f5c4768be11ace4f6a098c23f0d1204c4464423f979e001c0c04131805e23dc1fb8b9107de2eb41fa8bcb11da2f8447a8bdd1ace2f5c5e9844517aa1b044698a8d1cce08fc2da8131214108fe5e58b9117ba0cd45e684290f8637dc03a880f06be29ca051c6a10d3e028c2b9856d13bd08e63ea9236841b1da45e68bcb000e2f3c465887d10461ed45ec802f17a61b0409f87bb151e01d451988b3134e2f441d88b72803f00bc5e988f717aa2f5c0038bcf11ea2f7409f8a91124e2a3c5198a8513522a3452a8e671516292471a88230d0a14b45e58b7303ae2a9c5ec87af15e6257c74884db03b22e44a7c87d9175a129c222821d1df6085423b802b17b6007c42d887910ee3b4400985e50bda06742ad824f0a221e72015c6b90055007e0038bcf29f2129c5d6868517962dcc47b8bd503ae00bc5e986c1119623ac38187470ca22f441e7801f0c5107660178bd311ee2f540038bcf11ea2f7409f8a91124e2a347338a8b1c6a208c3428bcb1196359c7658fbf175a216c03a83af0c41072e343826a838b14142e641ad84da482c1d341a1919e234c90a82e50b4620c20bcc88114ea12b40d084b482c32ed40b68c2482a32c0c45f413b90f22002065c0cb01eb30b400392ec8197301c07a8b8511da23dc62b802f189631c436080ca81eb301c63688f718ae00bc62588a524a22efc5d1833511da31c407a813b0d8236d41e68c1b025a2a3454782d30bea399c519874516022e94384830f10d504ee60388a5177e49445d183bf0d1231b447b8c57005e312c63886c11b6a11145458a8d151e2a444db8e671466249ca05874301ea306ca7e8b01228a203c03a8c3d0eba00f466440f591ee229492887cd0a0e0b62065c8f718ae00bc6388007185a032c321866518363ec4464906d0a063c7481e9263161a197437e87611092528414680e784724092065c8f718ae075c6368007185a032c3a3874d134e1c0c09985e50abe306c3378ceb127e40f4931876127dd032e6368007185a28bc5168a31132a27d46948e671b6a2efca0188f718ae1d7405788972106306c5d185f5143902862b686c50d3d0156325862700aa18a203dc233204901562db86fd031a330a018c8f50003301c55788f71806232c605802f000218fc03d8055180a06dc09f88230f42475c10d8a8d150a2e5473389a901422fec2fa87bb1bee13a426f8ebd10ca218c01840a1a932390202ac8f7180e01ec0038bfd06c6274436a850b11ee301c601807b13a2001c5fe8363288a0154346857c80f7001c5fe866f2889015601780011816301c0038bfd0a062fec3d5803d181201d4681403d8a0a13f4281802f01421d7445582d705e100de1668ee91e46292a00fc0b50b7d003e2228a8b136e4a8c1e08e351e5e2a4449387a50ede3c3c41684df043a085448689ad003e1a2a004c009176d001e47b8006801330ec5cd8d6717fd001e00788f52a1a05440bc800f007a1b44465800700120ce401b86571ba60154039c8b518c100de60c8bcd1ba6072a004c151006e23e400380090e0600f447a8179001e00bc00086d10c16232c03d820d0fbe2b841dc84c101ce01540eb8dcb012e071421688d300e62a444938b1c80f702bc3ae8059090222ac594807b118218e203dcb49099a2c9a02cc75d1cb900de007832311ea01d4003803d02a205e4007802f0002204c6f18a8d1cce382445a8c1b1ba61eec6308a090259001e00788f913a205e40a8867911f200243818ee31a8e00f447a800f0da2001c4698a8d1522399c49380371e820ee46ba88e900b22e140eb940a80b3204c01c94d0806f00f4368800711a62a2c50a8a91124e26540bc81510cf223e400487031dc6351c47a800f00b2185405a8037163a31845eb930d17420fbc3d683b3049212241c340378da2234c5458a8d1cce38d441185f9006e1cf403983a91cc20e1a039c6d111a62a34733803710462a44493860b119612d4a058883140d016636888d31522249c5468e670e761ce401b8bd7261a2e841d984b4806f208c2fc8e9304e9001e0bc80090e06054433c8ee31a8e00f401780010e12) (ReplayFast.packedGroup 6 0x5864768209000e00dc788801e82bf2ff435e8c0282b3189c31484f90df9016602c81c0820f0e3c298409d9876451460c4059813a01644e4810702be05840ac824c82c319bc5868763099e13349f4812282bf041c4e4809d00b2057c036808b02c20884126c6f91c66260a110c10702be01b4045809d1e9a1d8c27c857f06a20b0c9f4922f002603ec09d8cea82c302a47a687630afe4d7a0afc107139219bc02c82c502be1894756816111521be426793a882bf0164337810703a2117c162806b02be442c45486f9275232d426986fd0e9e18e20afc0590cde041c0e889c9013a105c7a6815f0a6107461628423084e22a437c93a9196a134c12641078cde027402c87f103861fd43f990f1115639744c18427020e01b43678c8119c6074411084d90c52147c1d89054844319bc26688f70c721aa432e41d18cde1894266813b0c71041e0338ac50749027608382c50596027445486f9038219bc0b281c300da2c342668122838716ec2dc4165900a32542bf8b0d00d904e63128f330b7616b4402409d80b232dc08382c51e9a22ac6ba8139084a05940e18b2f0c4a02748ea88ed11f23c8a0e1c03703a1059602c8139084a041c162819900da059404581c1806e3b620b2c10700b20b1414781391e9a122c47c85a08273041c01b8059196e3d341628159015201b40458ed8820f016465b8107027222a497986f882733d340b2842a820f016465b8107027205867a680a9085504e609c810700b222a41a886f9101a133c3128689245e415459a4139820e016456281c102c21b3c09c4161996e35bc403845b08c21154454876301521682083c161020e07062dd85ad1011041e02c8161158a041a0b0c6270c561a143c294e6820f01b40838983250a4e6c6c8862b0c521a0437e410780b201b4454875d1e12041c09cc8f70df901664768059083e272420e8f4d015235d40de8531020e05640b2801111ee1bf42bd92991011041e313862b0d0a539a032c58b154216b43154059939201647a6841b0ec6041c032880c820f01642c2801189361264008405980ca260c4ab848700b200bc014803711ee126c24c801311da082447a88e7020e1aec360950111120d1a083c209003e041c05a93ef021233ac65541079db22224083410996b200c2045c66f0e55019624d853080b30d447a689c91cba016424580b303820194298808b058a104c1f4408b8eaa202494c845a80cb200c3aa845b0b5a16ac3154037805e0d5c24b803707c64ccca1983a100ca4f840dd807180ce062c2934065805223b410488f511f2125c1ab803707c60e840b0943325b223dc7a6808b075e4df4a0d93ef00e210ac6ae804f150610b4084862b0c4e136c32188c10546082c03286c115fa3cdc62b88230f421ab2084c42d0d76066437e85b70c52190c032c8d3151e28cc30e93451166119201bc8ed00ca00dc24b88f911ee0d5c32e8109033204e49118d3b037612dc2154109892e0d5c0d28d5d031a06ec25b83a680cb00dc47a849711f223dc0b0835704fe1974032810902723574056818d063504e60cc84748213125c1ab9223085234ea032cee90eca0b346774037892e23e41ab88ed00ca042420a8ee90d6a0b34298818b15da34ec6ce8036821305841ab80651e9a23b424b88f911ee22ac2038d750976192c02a8ead0c561a1409c91d504ba3c8c1a64065892e23dc0b08357021222ac0e180650206134489e406584424df403284d1050d0886215910b27c23b1411041c382c20d5c476849711f223dc69d83a107ca231402a410991ea125c1ab8109074e061c7798e8f031602b418d410991da23d424b88f902c20d5c214899724460f9432581c31d5a04220e1d4cb03861c62214c1ff03e63bca203c6890fcd0fd6476820887bf16b479943af86ae3d344e4810286ab19941aa43999dde23445dd84451805087e5dd8c55173e4524601416191da08240038041073223dc47c849709862ff447a8c31075e2a4449383cf0c5e0f7c5da8161043e50b21efc00717fa30a45cc8d67088a30ac3468654879f23b4104800726910ebe0038db511a6087c5da42c997fa2e646188c2918220b245bd43ad8ec62d1a1ccc8ed11ea23dc1048007073230ac61888230082130c4678a8b151e38d45198209000e30a402084c3073230ac4118ed517fa0f8c1ab8497185a3a444598c2527d64a9460889a708610e6610480071daa23d41cc8c251166032a1cfc4db0b790e7604b8bf686ff11e46e6905326810d964248328828f15cc2b6814686bf0a3c04e434b90c24a22198cb3b0e990ca631583df0a0a1e24a2e43238d5e477218bc83501350c3e2218ddf254603c2182c3d7069e002c1ae856a85fb21243c08d9e85f319b481e42f3a93a364a14dc7611606506c1eb829a85cb05b43ad80fd0e5e064216ec21926f90b661a883d7092e0d746ae81bb07410b5e290801285a7037c98f42c18ebe212a142c28529390abe343809c855317cc845428b834a1c64165880084ff1bd4160427983160c6a13ac5eb10c6222a135c1050c810276631809c80f71f4403d425f98c62cba122c3d71a8203944e3423f86ae12540f9c1f3085508369be83a680af0b2c1628057002615ec85c828a835f34cc597403b80761a1c0d7947a83c31dc41b288d082a31f4411a81510e2e21620ecc721121506b60f984228303))) (q (q (ReplayFast.packedGroup 6 0x30ac6a191db21b6208c416885b10c637dc0cb87490e061c2447588ad126e11dc4cf814921be103a0cbc1d51625062659c8f6a83071fac5ab87e88203082402986c10772007c47b8011012e36f40cf81011a71056e104800711ee004404b93ed1b75044e45b801e80a723dca7d88f7180606245dd8113173e23d462d8c570f5a060c029811107f20f2c01e88ed0412359c0ad82e718a906260c183d9003e23dc4c6418380a623dc6018113173e0f2c00880970312060c693879f11ea23b462d8209086a065c62a8d67014e056c5dd84bb056d065e0c4818311ee349c0898b9f00a6044479489a301d1062647b81ab1851056e62d8011012e316403a8cfc822723b4017815b11ee044c62a818300a604446018011012e08240038435185219bc693830d0f3e1f5462b836f18b622d4468801f151638d43b78d4309b62f220adc8f707c6263400f41138306098c029811111ee300c00880970ed223b43e78209000e10d4614866f1a4e1b5468483a9003e0adc5dd81df137e27546e6802f11ea316c1028a8b150a135c4db892906da1024089815b116a09420c1c8f729f5014e47688f70306014c62b418391ee2e04104800718521a246018011012e494411c8c550006315c5908823151638d474884db192223dc0038c292612305c9288c551046315c008809718062c845458e351d22137c26d92370f3e20b46a18a85125200bc01483f70d122b0c5dd8361042a1ac49a08477056e22cc3d98c3914f63f5407e846280a723dc5c08209000e30a472483e503d6060c0298051012a3ae2029c79f11ee2e043e9908d0006014c10f418383d61a2447b8011094a037c6ca80510df64a4c2aa410991ee53ec017802911ee004404b810909de2e8c61e8c1b177e2e1432681d7025a31b448082090d82428a096c87d2452032c6304109805e23dc45988f5188223b445740e9963619bc2be858701d600c409888b5003e23d447b803d0022025c62d8ba70006307c5e1835502ba256206dc8f511ee0ea458d868d01d21f7c3c1403d805e00a4098805111ee036c04a88ed041200f45c78bbb17662dc4360870081b700bc47a88f701d223b40cc403d8022025c10484350cde15f426d88f5025a23dc29e89d514ca060c01e839501b604220c1c011012e23dc03a8353102623a2018cbb100620fd20b0c05111ee1bac1ec88f5005e23b40cc866f1a4e1f7c3bd8e7682830cd40088097158210d41fa413191ea014447b8011012e301c62b8ba318da306c2fa8335026205840c48bbf0dd605045c28a2f14ce0f2c96681d70cca0174560832b02fe11f416f859f08ca060c09a87071aa5062647b8ba318ae301c0088097085e0efc7df940b121e2e120b0c011012e275c4ea8141177e05760ef83f4828326544ad813118362e8c47b8c57180e23d402886eb07b22e1411e83cb03ae19940218658826323dc47a8c6d1746315c6038011012e512406587df18c204c44ea8d2916420fd2098c3350022025c7d990b1177e2b845c24123800e18bc47b8011012e2ff46148b990082304478087b11a722a2c5478a9112b627d45198927116a007c0748b7b09820f2c0218513039a0372084cc57173e341462a407391ee00bc00888f90cde23d403988ed01ce0b3c32e810903ce43d40cb86230dfa15f42d68f5109161d8c93641098cde1f3c01e813081cf23b492883b0815f01d447b802f005230246058031172a204c5d88339050d01ce008866f00e61d74057803d11562c34314879103f60574a8480aa80e723d43ef88ed1a4e0ec40f383f906ea122a01bc1f905d5004601b80111db1016634287cd1689004647a83f511ee039c01b801f00b200440394059806e3922008c05901ce058409185f9118e1624532802f0052232c47b866f11f201d401b801f0d823bbc5458e350ede136c89e86290cba02d40848141111200448f1802f06a222ac2ae8207031105062fc88c7050e50dc45a9452824723e447b8037003e2634073816111da23dc47a8059005e00a410480750246231c3378141296e383c0da879f0f762ecc1a88660828323b410480e700b200bc0148123118e00dc00f8eef143e2a444938a8d14aa399c073816111da23dc47a8059005e00a41048075118e19bc01b801f06a2351ca358d09050e079c3cf94370fd63da415283b503ae050421684af08ee062621580ad222905061f68059220e0622091c8f511f2039c02c802f005201d40b088ed041200dc00f836311ee231c337803107320eac2228a8d2296399c52a80b5011618a431386fd0326070c0f38509296e0fdc0da84cd0282191c31c812305120a543f588e311ce3f1a0e1c16111ee23b43378889261213d400886f900a906ae00383f48333130410484c3000e0b2461640e782c219bc073801b09fa406c586819911ee070c47681aa838718a403581c314b506ae01786fc833319bc07384fd0c522c3410c922e81cf37241a386f90cde016407393ef0c4e06ac03381991b0506ae07393ef005e19bc47688f70355039e1a386f90cde33ac31e80b30bba01fc06b852515ca140c3e688ed04fa00bc810865d0dfa0a340e180e6868f19bc6e480a926fa0be43fd431b945a09fa143cc0517f6300c60587b50f75079e337808b0c52142426681e684ff1d143a385f5076d093610a81468443203c2b38a6a838322d400f405980b2) (ReplayFast.packedGroup 6 0x476c4af882323ae29945468a85042a087426d8a55135200ac2be80e7183901ce00488f703d602542a68e3c80b3002447a804117f6307c06d803c80a32e643d688ed00822ed45fe8b99077e23d40088209028a0b9c0b34009879e010496988f5008223dc00481b5005e23b444c40098012014491b879f24a2016496c88f500a623dc0088097005e00a4476820902661b0400081df1cb228b45328a8b013a38d44598d631046475c6098df704ea13a42fa81970e91014600492d900a1017e120879c80a3014c02888f70022025c017802911da082409986c103be0c6a02cc8f5008231b45df800925b2014c47b84ef187a306c2fa864d0022025c017802911da41f4104400991ea0104008809700b21a240da9345005e00a4476820900122efc5d180cb077e2c54630400980a6082436080410022508c04b88f5036a0f9469c8a91124e22cc5db8b9b00120cd41df84b51b8e072405a8a7c80b34d1402092d300be32b402f8041009a23d40848059025206cc0298011012e10bc0208fbf13ae26dc45994e280bf013447a804100a6004404b8bb716fa2ffc5cd8c41085e3efc08489d700b226dc7c88c3a80b72e3c7df8b7080a301440968b7c80a31934095404191ea017c02080510542047a028c1ab00be0fbc020868f11921e7c984805b002223b40a2404180a2017c0208ae1079d0106028805b00221e7c02088ed0412001c0a240418f3e1f3c029805b00be06d40288041005223b403a820920de001c3dd8c1080a3017c1f788f7094a1e0c34480df2906014414881890cc20e2c5948a2902b1017e02d805311ee004404b812300e6098c1f6810b11ea01d409a802f0052017c30588ed1a4e08241b7879f015e1b0421a861b15162a345428a8f152238d45248e6714aa26a451989271242403ca1b87e90fd642a42b882ad056a0acc0418c1b183e30640158e908107075c36087bb00ba19946368c650e8e3b94384852f049e1e7202fc05b11ea04d4017802900ea048c02988f70022025ca64813d01061c1c384805f0d7a13cc3618c2d182230bc55b8c310f4a20440f2891d0305017e47b805b024623d409a802f00a6532409e8075035630b4608805f185e2dec6158c3100ba1e944088b42827b00a46038bfb17fa057c6048c05181620446d84083824623d409a805b005e014ca6488ed0052014c47b820920de130c00392fb145a020a09ac07307da048c02787cf0efa0a7a085ced900e60fb4091805b00a623dc017802911ea4d14476820902661b0408583d120de4bec5168a65201e075c3a38651025b1994609407391ea048c47b812d026213bc039412d805e00a409181c1025a22cc0b08c40825b23b410480530d82048c4598161268a304c5cd870116f904ae3288b788247048c09583d915ca0104096412b8382048c47a80ca8247016c0298011012e048c6038c61170a04ac00f9449076a04f45d18141120208246e58134828331ac03a8c6d02ae514209ec3ed27d6373a095c05b024631ac5c28c611596301c02988f70022025c1ec813d29f24fac0208c2d09de00a409586bd1c5a2404515807518da2044498413d98c2301c02d80530022025c5d1813d0412231c21a8457066a2d0209ecba300b631ac6038053120201d4636814128a5048e01780290356016c02988f700221a5c0e0812302b61a146b5879f0fa623b4104906f0d8204f446a8a8b152238d44938b1d0ee21dbc10584db1bfa4c04799415b87b2016c0298c2f17fa2dec6158b990256240403a8c3110223b2c0a0ce6f0281048e0e083d90d2e53e4096405b80b6048c020818f11da08240ad80072961063e47a818f0022016c020812300a623dc9888b2511da082400391b317fa2dec6188c111e7e2a3c519805c831f0f6402d8041024604b6476812b91ee004404b82090986001c5fe84351a722a44493810b27d638bc3e9942c821723dc0038011012e2ff469c8a8f1466014c5bd81d71ef204cc3a3405b8256016c00f88b513c1016e02d833d021604ae02d833d29f212ea085c12300b61a140858b291dc6147c58b8cf88217016c3428f5104be23dc7a6848b11da042c017865c8217004494883e880b723b402d407380a6301c5d18c1b18da04b45c2405b80b60f640398ed880b723d447b805b025619bc085412b8022232409587df0462089c0b186290c4e42b42db90f525e9058e1bc8bae825700bc008812b0eba1e1c7c683df0c49042e10588f5005e00a409186431182042c095875d045e08dc3c58acd1b49042e10488f70266014c3608011012e06dc8d98435151e393451981d704fe000a02dc20900a600bc01486c111ea004409188f700b6190c33788c10266131c8d98a8f146609fc82c861c80b723d4017812311ee004402d818f01c2058c6fe838300e622a4594810b0032041c6c8813882c70384017801126020ddc2388f4d23720bb4525807e80b7272c02d412391ee00441f78123094a1e0c34480df114a23b408f80510522016e1c5930100b5047e06f868907de1e0c47b84a50022047c2ac9111070e4a4c3164123805e0fbc47b8011024646748469309036a23b410484c3000e30ac41184bb02c5048e3f288ed0022025c017802900a623dc10484c3000e30b45fe8ab7182210d469c8a8b151a2a145478e351cce24a451988b3184a2b8433e81230f3e1f5428d81b500be)) (q (ReplayFast.packedGroup 6 0x23bc43688fd18fa3d5401788fb1f16234c54289a9151626dc0208a2d13aa303462e8ad710fa00a45c5803d00060f040eb84390e0611ec4ce8ddb0b2a1a7a020c001005e34a447d8f8b11a500f600088fd005e00a4475871908ee2fdc47d8002806300c424b8357005e00f40428041074e061c18c8423085627740c581688083018c0008031007a00bc0448497047e0b1c18c835700823a0c08184d1063a1c6438e863301fa1c0c4cb82bd054a00a463e8c750d6e31bc5c58c5d1f163bbc97d8a8d145a29543f5885d18f223f460681d71c5a3d8c3a38c330bca3d2402a82970ab90106000803d005e022424b823f063a1c6418c82a500620d5c4d788fb0e9e1d4c3a888ff109e22ac7b2806318fa043c000802f132e0d5c1eb8727069a1924041839f08b500f61ab802f092e00f4020912500b501069f08073035900f6018849706ae00bc1d3803d04ae4f8402080ad13ba01c40b4404186ae125c01883a107aa12141d3825700ea0a048f688fb008209b4400818100a60cfa03ac8571e0e4afa020c001090a23ec1ab849707420f841ea83a9006210041c6871910b621cc009819d0022018c7aa8001005e00a463e8c7518ce1adc6378c0d18ba3e2c5c588d12582075c546890914aa0c2435c8076807b0d5c24b8d15074d00c624b835700820e9c0188ef3034a0c6412e800100820d5c24b83a700623bcc0d283191e0e0b44035806705d201d415283a100220f5401e407586ae125c1d3825d23da096c3af8391002621cc38c80538baa229a01ec48500a500c61ab849700820e9c01881ff063210649f04031807a0d5c24b842b008201d40868485015a00c400985e10bbe19040284083800231d463c89051d1630ca03ac001007a0d5c24b842d00820e8400884bd00c631d463c8ba9181a31bc40992ba807b0d5c24b842b031601041d38011005e214403a808301160974400801b03ee00f48d18793010e190431d85450a49022e00088fd0022010403a818b10a223ec0a1842d06ae125c1d083a7005e0224042818706420c4c0b4871901521644381809501161f2445193a10a4a18f4321809707ae116c34a85bd0d761aac0318c5d16c62e2a04bc001005e00a41ff8e3d1fae3554469408b914e1e4c2d8808b0c02150c31e409586f62a6a045c5b11efa1802041c8fb06ae125c1d3808304ba0c844d7871881070d5c24b842b074e00bc3b081f7007a06fc8d1878c80eb00040c5885111f6050c2168357092e0e841d3802f021a0f548f683e1090a09ec3c9847509b601d4327808300f61a4c02a4083805e00a47eb88d315162a1450a89a90c263e543504075900218ec38c86410a8a21cc6b64041892e0d5c017804103e6108a020c041092e0d5c0178073063a1c6403a88fb08de26ba03ac00106ae00bc24b804100e60c7418c8075084a3b0c38c890b0e3a014203ac35700820c0c9be4073a7c20b4403381ba8083125c1ab802f00b60b1c020405b95da00f2020cf4f008101666ae80e502e50106152804111f623fc008800100a7018c0874041805e0044020871910b60144082801310e6018c0008c751f1631e465c88131b810146000927c80830004400927c807b108c13c842a8067033c059403180020764475401f8596124c0794011800236aa007c00115ae2fdc63a814d0292051a004c6f10b6e0b4c92787c108b64a4a003c0ff0052018c001c00118ba30345c58bc518fa0f045b2400191f2000c000801f1a7a000408940038002007c45a80f50012000400f88b50002007c008809708f219bc0018007026202c4007400780822efc0298001003e0eac0088097085e11e4337860b000623b410481df13aa410c180802f00521b046808b5915162a1401180b5136e24a404586291ae614240a684c5019a3182001c0410006000400f800700125134008809708f200bc014867911ea014c47b88ed0412040471194230d82371c0da8507079a02d45d086290bf248b2004c00112ee007a003c00703562ff2003c003005e00a41fa8001003e004404b847911ea010402980070d8230c45da83cd1731000e000801f11da08240038f1100a6004447680410412508c01780291a022a4449387d90002007c47b9237116a1162000c1ab000230b40018001001223d402080530022025c5df8c07019610bc0188b8503ae0f0401983e325b2349c60d879f00a100cea058d5129c500c600488f503d601cc01987de801f01045df88f70022025c940815d13a9000e5a08001801223d402080530022025c000852d006200bc0148033007a302c0018bc329aa2b4c618866f11da1b54104836f18ca003c680403d8062000402087ab00a22ed401e8bfc80a300242968033005e00a447a80530cde23b436a820906de0e543dd403d80a600042fa80090a5a00c4019802f11ee004404b8b7b11da082426181df145a0172019c3e301fa19f40194031800214b4004804101b623d4018803d036a03a4618400191ea01d402c81b3008201440398b1b00b62ec400083f480a323d403a805900a206ca02dc0090cf200bc01488f5008223dc039804d0b6a0fd447a804100a623dc008809728461b046808a91124e2c743d0882323ae136c31480b504ca016a03ac02f0052002447a804100a6004404b83e327d62ecc6088bfb183e2acc217866f11da349c36a82090f3e306436081df194a) (ReplayFast.packedGroup 6 0x1af4757415187d6054202bc2cd00ad062e3798b0e8313018c07b4181a91201520bdc063020105ce5e380db0786303a0b4c0e701fe01548c580ce82cf1d7c3b0810282c703f429b4033a93a00ca000c001068105860008aee82bf0004185415d800229e20adc00115cd056600089fe82af00042ff415380020e5a046c001011905160008344828300042d2413d80021ada09cc001252904d600091a8826700047aa413180024d42096c0010f7104ae0008648825300049d141238002343a08fc0012185044e0008f48821f0004327410b80020ff2084c00107fd04060008ba881ff000462e40f780022b5a07ac001181903ce0008c7481d300045ef40e7800231e206dc00118f90356000890a819f000461040cd8002310a065c001190502a6000869481170004619408180022f12039c0011715019600087e280ab0004637405380021f6a020c00118cd00f600087dc803f00046434007800249f40318001000e23bc47d807300a600bc014887d18fa319c7c58065013a007c5fb808b007a020402a8040803f001c4368719003e2002045c00100ca001c5fb809d007a29e47ea4065800200bc47d88ef18fa3e2c0298c6718ba001c039886d005221f40328bf71a7210d45458a85152228544948927011630847578c3301522f7c23c90a908122e2c15294e70de102a67a8802f07aa0d3c7a68103091602cc1d08385037a198a045c00118fa3e2c62e8bf71a722a4449384a3010200ec3368f511716097c854865d25222f7c1ea834f280a058c1c24081800214b462e8bf71a722a3c5198a8b142a2a146378ad7094630cc7a286df0bfe2e2c0b780490c26463c0eb8e2d09ca031405d83370e9a1c1c5058323108224341538213049625aa032c00110da019438180cc80cb0004436808b06a200bc47d88ef18fa3e2c066802f0052200404a82cb22ee10b4404814311a6159c43386a2800f000404588ef11f621b401780290102022404292c9000e23ac38180cb059635bc4038809085a22a43b1856722ee050c054806509861a8c4bf8a8f00c6234c63e40cb800223ec2948001000e00bc436805311f623bc039808111d61c0c04e80cf01aa05b4044808b010a4b240318c7d17ee2ea45c58d39086a075c5478a911c9a28cc49386430bfe3d240658f631582097c3b185e5064e108432e88a70a8e157206ac0011a1e00042518011284e2a2c4db806318ce12445fb40cf800200bc01488fb11de033c3608daa800f00040408089011621b404292c900e6128c47788fb00a600bc23b8499260e127418a936511521d8c2c593010b52229c47387e10a9652749f783fd070a001a040c86d100223ac04080d50eb6027206ac001011601cc251805310da14842eb85d30fc2202445382e9166d0206000886d10020204066c7191e890206436880111d601cc251808110da23ac47788fb00e600bc014864108ee03f403180af80022ea45c583cb0161020604084a08117000493e8001015e03340318c6f1e8a00040458bf700a6319c41c8837101e01cc25188fb10da035402a8bc50082344436f8ba881af148428f875b108d035607e802f02da21144738b4d101a498432040cf800214a2066c08b01fe02740578063019739dc01e40b18002317463e8bf716ca2e2a057c00110da23ec47780730946320404588a90eca1d8c05887f7113e02bc39788eb0bc639ec29081030efe18ec32180cb01660634315869500c60102065c00101ae033c34a40b1805e494c398815311d602cc23b80cf01aa001a057c00111de36ac000801311421fe43b18765115220e4640880f00e6014c436809d093a040c0798325243e018c6338c6f17521e9c8a48bc501aa0e240c580b2813b00047a24097a3fe3bbc5f6408b800249f40008c8110da022c7a240959002239c77c408b8e320a2c07b880080e70004031942a80b700041de8bdf060e3032029c8fb00c600043ae886d106a20140178c5d00a62e2c04188fd181a23bc0eb8c7d1f1601cc02d88a70f921f2c7a48ba90796022c9cc8bc48117111448491531c99016e000886d0eba23bc63e88fd181a016c18882e910020d24475831708ee2f147aa83c1121101ce01785a90ba2228c04a405380022b5c3ae886d106a20142b3805b0ed200bc3f2887d00e6014c28a8c330116320c4778c7d00ea23f4510897f181a285454781a10c25022e3e4802f11fa022c2d485d1012b05ec2c5408b8cf6229c18882e90692012c2b185650a422a82039c00118ba1d744368835100a00bc61088ef010601cc3218657186604e454b85d704c1020e000923280eb0004017802915de31f47c5869e80e70104038c00127f9016e41a8bf28083000447e8c0d10da00bc6108c5d11de31f47c5804111d61c647ea8bf7186610d44698a8b142a184c26d92ab0119010600088ef18fa0e3447e8c0d15ae1c0c40088e714f20bfc0b68ba9178a3d544698e4d077e010454581d5039e275451689b71f9e1d142f48841105e1a2c4e68437090647f202ac00111fa303447d8c5d0c8601543298c2101fa195c31e8c331faa200439788e714f231bc8f88b4902da2ea49f48bc5101e20d46888c6680ab000432188fb10da23f4017805101fa1b7c477863d175231f4290851f1f161d6c06c88eb02da0e9c7e18801178a0c641d485c906e61d747f14053906a072a01ec001178a)))) (q (q (ReplayFast.packedGroup 6 0x1af45108a25142a249c0d08614813f03fc04586bd01ee03d407881a3145a2714057402581fe05e435e80f300aa039c42e867b01fa05d4381880102ba07ec0c3849d020202043d6863d0a22147c06b809f01b209047e2813d0f3a03d45238a4d066a26d44e2899b1fda1a7c1378573004901de04e817901e6015400d80e700a203fc04586bd0452036c03b819702ea03f433d817910ba20040ae81fb093a040404087ad0c7a144428f80d701b209047e2813d0f3a03d45238a4d066a342c4da89c5133618647f680a304dd065e07f817901161af403981570c26342c51688f301e303fc71680f480ef015445a809d0a5a02a40bc80f30036039c40b881500a203fc04586bd0452036c07b87030e121c1c47980f502ea01cc0ab81d70c26284450b8a1b1a16248c4b089bd124e28b43a681a1148a00164438885000a08dc03b84431b6501de03981d700aa22d404e8041010205541a7810107963efc966811b085a10cc23b807701d60e741d382ff00b20972002c15700e603d431780db01e6217402080ff12a62104002830f010205541a7810106560f2c9668247073a09bc23b80e504160912002c84113da254c0d0807303ae18bc0bc808b0d7a065c55a83c11c5203c403c80050042099c28c879c832f01cc07b8155032e04020d0c073011603dc06380c502aa1a2c0808841032f0cac2288fbe82eb19ec07e82390322061c43d875b11d5053e34e8df3029d02be34f86a10ae613c40ba8b4e803723f402880a9003623bc06d80f3103e208440780ae831b1a7c839874680671bc427e8b290ce21bc48e585b703d64e1c0c6822f006502be04e817901fe010447780db0d8203d407b8031073a34e45458a8f136e28cc05787cb10ea08fc127808101b2040c08688011faa18ec03980030c86075c1e08f0508f6428c54f874c815f03fc06d86c101ea0e7469c8a8b12b610d402a8101015e020408f899d04162c7c16080cf01b2037403980030212408c1aa40dd9c7a504c7ea40af820203fc06d86c1073a34e45488927151627d44ad838d0c5e2a1c0358073015e044c067804308fa1ec428980dc8037006c47780da8037014440780a901e6208440f825b010221f40208263010203cc40f8821119603fc0bc808b0d7a03d4054804101ee203c04e8031073a34e45458a8f142a28cc0cb8261034201cc0ab81d71c5a18543a68707003506861eb877d0365065e0408041032e06840aa426381fe03d43e587c9019e0274130c08b0cae040431788cb02f21af41c68031073a34e45458a8f152228544ad8a33124e184c0b784db15aa06cc03980dd00ba170c716425b919603fc0bc808b0d7a03d4079804101ee0d8c6da8a8500a226a404e8031073a098c13087cb0f92040412d80ce84c705e435e870310021a8434f905d05fe052c53f426181fe022c07a922500e603f41b182610202096c8a880ce84c303fc04580f5244a01cc07e8db5151626dc50a8445008203dc1f086df019e07b43098df109b613744a0878b056a245c23b939284b703fc32b80f50266047c6da8a19133a2a2c06480c1142a4114012425383ae419c552837f13b61a6c6a64251885a10bc4b28080849f1d84759423f8ebe13f43c5423d916603343388e8301fa273a118c11101ea016c1e588750201026e11a809b05fa1e4a072c1ad08ba0e141c180e5046105560208081046a0f540aa409380623a0c38c8093232a177c8f8406b8cda140c8498ad5161a1ca42ae806b03d507160e2830484733f4c31d85c5050908de40b88150d1508c63aa9061006d07b63218fd3019506fe22e91c51a8203941c2838907aa49120dec2b502b5068e35e90871c5904f61d483c51f8601ca07cc3c500e5034636984b8807f07540e7803e81531da411b88ef027902261188123011202a205dc0bb004d022640780d10472021624e92fd010a02241a7817910f24b24455876302062d1c1d38319238a20240f280690b5a05ac470837d0165034624e92fd010a0224407906f10f2076c964871d01aa03e41e983ad1d3d02a61188123015200440df8823028102a640780170471006e0628322802f20041a78179002e3d34831848b020602cc5838641037a1d6c24b88e50bae05ac0338894802f23c4479834f02f202a443b853111ca400c0d1810507420f541f9825d048a006c3b281ff1016079403481ed002e041a054c8f1100223ac3ad8719069e418c45587630206190431d85210bae02a43bc8895036603443df4231800e23bc118423980c608de07980e710220102118c8c7002108a6079881301cd084e35f8212844f05e4444818b0cda1d6c1af88eb108620049f382bf03ca1d8c403421f88fa052c20542198e9a167c109c6c3126d082640081052651081e12980e907660402102c67313ca495c00941fb908a0c7c0b641658ec605920fcc06b097d06863af81a083e7019c6c341eb8d2e1bf200cc6970031005e34b801683cf1a5c2c741e58d2e162a0b5c69702d500a6372802883b31eac42e8d0302f1008e0118a928147008c05141cd8cca2bc20e5c7bd227d070e52e84e283830d5c1a641bf80c601020ddc819045106de3948328805f00bc16c41b5902a0fea0d9c3d715a106b622e86dc804b00944ef4027804e26620d5c9e526690686594829a833f1d8c161419d87a622f20ccc3d50a55065e1ea8716831f) (q (ReplayFast.packedGroup 6 0xd5c4e483af1e9a245c1d3810904b2021c40082e10e31016e3a38745174a17cc01f403b8ae615c40ad40298a7214d43b7401d9ff618e2005c5e90e0e1d2a000c063013a000400588dd002e020a005c09d0002049c00588db00a2005e042801680170d3c470801d108603841c4838507aa3d4411d4001813a0d3c07a80f700b603cc002800b0d761bbc014828f0de61ca407f82d508ce535c51a810100e6075c47780e700020cd449280cf115600ec0b0810f0e8e06345168a31146e271473389270d420d2c96681a702ee29fa01dca3529ae01341a7866d1112181401e91431c32188c1158766801723c400580df2122020a005c0ff000a03cc07a80f700e6075c47780e7022200ec216845d00160e740c580cd02c2043c0bc81270082074c0368101000210447df816b13b2274c0c38f9f1232052c07681b08077044447780e701fe03d403981d7000a03cc04e80f700b605e409388e1008200ec0668161021e053c1ce81d300da0404000841102aa02d40b58187259a275c4ec895b1f3e046c0768918830f11f40f889191f7e3e7c4ec416b8e9629a4749415591c20d3c0fc885309fe18aa036c09d02220f54036414f8382069424b8ef306323c1a01dc34f03162224455866d10a61d6c313825f05de0bd401d820311c60c94400411191de049c0ac8110827b222455889e310024fca097c0ff01ce033c0ac81130bea3bf46fd41278e5223c40db8365035a0384678945d11c21414591405b80c6016a088c17911e202aa059c04f00a60a8a02dc05b01ea02cc0e2807307960404149823512ca21240708f75001502ce07a805b0166044408083cb00e6365406f8a350d0e0bdc005828f03c504461d4805b016601b6088828f069e049c070806d03160142093c3850c5613fc00540b3824e040405987c100a102ce02d81270202044414788ef02b205e407a834f0752013c04180b300a6038470e806d00fe06bc7a6866b0155049e0bc80f500b60f2c03980df01660142088c46729ad02ce1a783a9266e0e1417b845d001611a414790910c4e18ac03984f9079604045998a23020618240b580b280b7016c08887c11db1044610383bb01e9038e38488ac815703fc07a80e701e6001402a8073019e21746fd8a6514da294451981cd1eb5012e429810c8077062c478888911de1814336863b0c72147c9f780ab0096089401d800b280a49d4a6580e2815719b431d86390a3e4fbc477801f11e623c40c5888900c603fc07a804101ce03cc0028055020221747099103066a22d45328a6f010203a4528892701be002c0828cdd00e62ba49668ac108060e72025c067022202ac31d90e327de012c5558127044a095419d82988223147c5e0804b1c0502ae400833b02220aec05541119002239c471934f015702ac4ee410d80da0a3c313819511c103ee3f2800501ee1fa41ac87ea8137077404d40a98f7602a205ec0f71082056c05e868a815323fc07f40a3947634a40f0409b81f619ec2c0409983ba227407d82fb29ca071a049c04b0fa2026203dc7ad0f52040202fc0510cda04bc17c87d10d4e1d7c9f7863b11522004086809c800b017c002822911e2036a038c8b30199017e47d800480371f2c04d4005901e02a4020801b0452036c002805f019e01c428188f300d61f44595807b025e140457f87fd047e1e4c47082af20aa22a49f78381021a125c01b842a80d723cc028850302f219b4035811d161a024c0848bc1168d024e3368e3d0a3e29ea02fc01b0452036c0548041000a23cc07a80f300aa039c42e8179101e14b402f8a6514da29bc5288a33124e22cc066809d0126037403b8065047d024e07f85f50a5a205440b80f7101e01cc08981d700ba07343a586bb0d861fbc384870711c21a2c10c842d10820c24258405f91e603d407f80f300aa039c42e8b010202014404e811d00be1444043875f09fa03c2043c0d902060434400864080bf14b447980f501fe03cc02a80e710ba2c040808051013a01dc027811302d20c9c2fa87ab0146021c26d84fd0a7603644f888ab274229143c0805f0539021e028809d00ee01cc08e88f301ea05e407f80f111521d7c0b39195012647c41ce80870bbe09444758477022218ac05986f502d5044605a884901020f047fa906681e31e447418233051e23841c0862a814723cc07a807700e6075c38188010e96127451792fd136e27d4040853b0782136c05188ab02ce0432051c35715ea10bc1ce407782ba3f52002c0f300aa006c073885d102a205c054822901b605e402080ff01ee022c35e8051000a033c3d585f50cae01dc08888f301ea027407e809f1a16185405a80a3145e28c44fa8e67160204040ae8293010219046f88511209a1b62051c85d0d7a1eac32b85f5102a205c5d28e270e9a1c0c59d803f14ce27d452480a30a7e1e7412387a281471444320409f8bea28b45328ba5066101de07388f300e603fc2fa817901161af402a80f500ba1c045178101142a0f240aa809c800b02a40bc80f300aa006c0738817102a014407f808b0d7a217411480db01ee14b404e88b500ee0094039815711e603d404f81d70e121c1c05180f10c2a284450b8a1b1a1629144918961137a249c51680050e9903c60bc87070e1201cc04586bd01ee03140d0868b0db227544b1884113d229440a784f10ae61a92051c1790116) (ReplayFast.packedGroup 6 0x296450a897f202e1854352805906d229fc4b6824b00a901660a386a519421fb2025c7eb131e1fb2017c179138a2944350870322be1faa016c42f0d7a342c4d589c501da102415682b505661a0c3838942804728544be40219a1618543099017138a008480080228043342c4e290170c2a244c0a3896722d1002e00b800111e2018c00588ef01fe022c32b80cf0196055c321804101ea048c073801f0042264c04e86df01fa040408f821b066a09bc12080d70c79008602a80ff0116195c06780cb02ae03d40918a3b013a1b7c0168100801723bc031804100aa05e447880ff0002022c35e80f5002e048c073801f013a002c010811f078205ec039804b13e628b402886df019e17d4017874c8097018c00b812301ea00841e08073023e05ec0008179008223c407f809d0116342c023c18f019e009e36f8050804300040bc80170246018c07a804111e203fc00f809d01161af4013899313aa28b45328051009603fc07381790d7a2e9407a816f00aa002c07b893700b2008436c86af00e624bc53a893d02d2011c36f8101043609da005c82509da459c005405986c208742208ea480431af40eb80c7002a112c03c8ddb0436008202bc005233603ca013c00102f2005c091806301ea010447880ff01ce007c04e805501161af451d8d0b136a0d8403090170c2627dc0778027101e00141b581ef085a10bc1ce8357092e35740d2806f00ae0a94298880503ea1d8c120820c809703242218a18805f13ac0e585f50dee0e6a00bc0170002018c045809d11e2055c06580ff01fa05b40fd86570eb620040c880ce802f014402c809d005e20ec00b402f80c600040288059013a00dc080805511de039c0bc808b11e203fc35e80f501ee0014079802f10ba00e41ce8a6714ca01f450a8a510e0e1c2430a87eb0fd2012c15a82b30ae602fc0ad405980a205e40008063011603d407b8363008223c407f86bd013a23bc044806b01ce007c02a839d0106005c36788dd02e20d7402c8073020202ec5178a2d1c6a28546f08a950ee21854107806681770f2c19a81d70d7a05bc3a680bb1c264e2453781f1260502ee2f9886514ea24640928a951dbe3efa041c17901fe1af402a8db1019e039c07a80f701e62174247808303aa10cc05d807303f620040ba40838d7a020c5168a2b14a224c4384818281071af40b78ba5010502ee35e814901a20314055ca151275020e0c189371a3101661ea834f070a0164a02407d90ba298c01c4059816a082c30a8a3f0ee100de1ea823500fa21149a6402f869e23c4000845d092e00bc0d28d5d00b20394122803706320b741d3406b869e000422e8497005e06fa033c0d10175018636492a8805b086c016400b89da4312000c06311e2002c000805500be22d4074806b109a0a3c84a80508003002c47780ab10761d744558067001602ac3ae805111560004478806301ea23bc073806102f20e7441d808101d2542406e867101061bcc0fe82f1293a5052041c05111e2018c07a8001010205e400588ef01ce02ac030839d01d2037433895090eba22ac41d904f21223b04069810d05e22d249e340618eba20ec041898309fa08fc0cf80650c0e01849fd904f0afe1182055c063019e23c447780e702f203fc000808101ea001407980ab073a10bc02a87ab10ba37ec53289ab14a203b435c8f5b0fd6012c2b9856d05660ab415a81d50d86052405e818481bb11e421780ff019e17d4039811304a502ae0bc8063019e23c447780e700aa1eac055823d0139019e06c84fd047e03c403240618eba20ec0bc828f0de60b140f994bd0e4a13f40f2400b91de02740318001024603d400583bf07820404039807700a1012e07b800501e621740c1400b80c6039c04e8001024603d4030839d085e23c407f81790096014403389d5145a3fc4071800b0ce23f5471e80dd162204ec26a8b4915ba0592071d0630cda089c09d8e050a61002e07f807303ae03dc06781130016075c4d382130969019e04e804b11e200040bc812300c603d40208061073a007c073805120c6015421780ff147626d44d58f9106da0dac08080b500ee01cc0eb90ed0872038c4ec89db1cce03b403382ff10ca0cb440081690cda082431d40ed82964ada033c041042a039c07b80670eda15d4420890d0a2e15bc4bc40e3936a01cc21c842f21da03fc0eb804106d608541b680b501ce28ec07b8ff1010e12d403388250eda15d449b890d0a2e15bc4bd406781ce01041b080ff0ede070c26d8a75115a18a4383866d025d012e03180e7003e027402080550002048c07a8061073a10bc0bc88f101fe03dc00280f31a222174080805100ee01cc05581d7031619b49c4804b0666019c5e080d911561d9c0f784730c52136c3b78a391486293c4de8f5b087243b40a3408788f64352042c1c3115901b6152853280c30144030818b0cda2224042846113c627241af806710860742030c05100c2272403686711622038c0438d6d099a1cbc57540878ce20bcc31c813b192900fe01f874d0e961b0c04340e38ce22c444e48fd114f62c3414788df033e278c0e8406d80a20184000806d0139018603180cf11de056407388f101fe010407a80510002048c0bc80f300c2040405580770139021e35780e2810b062c23088890cda23bc0bc804b03ce04f437c84f50a3e1362036c4971d06))) (q (q (ReplayFast.packedGroup 6 0xbc0bc86c101020104010802501ea04cc6da899d150a087410a89a90056011c0b08ed9008a1a84018800e808f00bc07f81790d82267410e80f3000a00bc07f81790d8236d45468a55151626dc71a86030202015404e86b900ee00c40398047073a4a8c782847b08fa0212015c0070059009603180ff005e05e436080410042009457d8a8b151a2a1471a8e6714aa26a40408025000a1dc410a876f005e03cc40e860b11fa039c079800502f200bc07b8055013a076442e803100561fac159839c804b00bc0bc86c10102001c0738823027e475c5458a8d150a38d44db80251cce24a44d48e370ee2040410a805109b6001c07387e5005e05e4360808101ee015404e8077091a34b403984c5033e3c14019839d02a610ec05c890d1222245434589a50552165c15c8a7503521a7a019c357090a17ec7734001800200ca02cc00103d5012e0008172808f00040584045800201d2018c0010061000e0008002807f00040af403b800204d201cc001026100d6000812c80230004008402f8002036a016c00101a9008e00084708043008c03180410102039c00f8021013a00041d480db011605e4363804100aa208c8eb88cf011a2a2c71a8a151a863cbc1b3810100a2463c01680f5078201cc0ae86690dbd00b6321848d0016288c0ab851f0e190086073800101b6022c0bc86c700aa208c04091d7119e2a2c71a8a151a863cbc49a810102a6027401081332295008600080db02f2022c8c7864307b63cd447f802102ae20047e94025843a4332011c00111f6018c06d80410102022c07f86d10046027447e80f5023e0f046da810102f201cc5458a15008d008e000806301b6022c47d80ff0da2020402080f711fa03d409980071b6a03cc5468a5502f2008c6e3899d018224d410a821d0376051c66d879500a9008e22686db0192371a010c0ff0116032c7da4017932a09ca000c8f3000100560fd83f31089002e07e800b01362d7416b400b8cf6324a000c8ef002a190c005817900020274031808b11e203fc0ab80cb0cae03f406786df004220ec3ae80168043018c07a80e7002a000447881570196027404580ff0cae033c36f8101066a015403d817901e605d402b8703004a29944e280a0802f18f428f80d70a423a7c0ff81f7161637442d581e4802b23bc0008063011603d40058769002e048c46580e7013a23c4010883b0eba008c017899313aa27cc5168a6500720b5401f82e305b6011407a833305aa03fc0bc86bd174a0e74016842f00aa286404384ad002a0dac060847700e626cc01d8243006a040201fc06301ea039c4658001002e002c3b4809d11e2008441d875d01fe008c01789d513e628b4532803905aa05e4045899302460e7402a803f008b047c1e0817b00e600d6028875d01fa00d436f815d239e49b201fc3330d7a2e94016842f1432021c25680c7018211dc039803b0556012a01dc33302b6131406c88b3019a03f495283a7020201ec120821704dd00e60bc812301ea022c07f839d007610bc3f286bd01ce03dc01c88330be6168c2cc859f23761d1430981c903ae03343818a1100e603f449489a90d4a050c083880700da23aa01cc0f5011603fc1ce803b005a015435e80e701ee00fc08f83c102f601cc01c891900b61d340b084ab0dbe224c3cf8138807f03fc35e8ba501ea00b421780f71432021c063891900b62104039803f1b36058449581010dbe011406784e70f56150201dc42f0d7a075403080c9029202aa01cc05501ce03d41968865004e05a2017c0170246018c07a809d11e203fc0108023073a10bc0bc800b1076000404586bd1a1626d44e286130792136c0398b271ba2159c7d5820b0d3e0dac3818161023e05ec07e8093239d008e90b800a804305e400080630116027447880ff0d7a039c07a80f7002e048c00280f300420e74217802d00460ccc156803b13aa28b4532802f096a2e9450c8087095a075c45680c108ee01cc01c8911009708441ee836a8073131406c803880770ab4199842f1a1626ac5288973202e1024108847b00761fb2016c16f01da24a45154023802e048c03180f500420e7421780f3000a05e4000808b013a23c407f86bd01ce03dc01689d5145a2e94033802f1432021c01180c71232016c15a8073007e1c0c0b0804b149e05d40da80ce805f05e407f86bd01ea03dc091811f078205ec039805510ba014436f80cf0f56027a011c6bd174a10bc07b8a19010e030453f89191286056c011803e805b05e407f86bd01ee342c5288061202e00b423d8a7f00b100860318001013a23c407f80e701ea002c00b812300422994017849706ae03d409183c100d500be0008179002e048c03180f50116039c04e88f101fe002c0108a650d7a00bc24b83571432031c035c073007303cc002805500a200e4952810080cf05e4079800501fe1af40ea806101923fac5088a1b149e251434e80599eb60152011c4e1004500863b4808b02f2342c1e48073004226d424b8357197604049528050804305e435e8d0b0c2a184c0308a51138a00bc24b8357080203cc00280f7004207bc02c8709039e05bc05086a1146228dc0578143034e399c49385f502fe4f84257810107523cd202cc17900960a94158842b14fe2fa2017c17901e6001435e80f7085a110c2208d5d034a050c152802f145a05bc0258a5314ae) (ReplayFast.packedGroup 6 0x2740318011000e001402a804101fe002404591d9019e00c41ce800b005e0142005c06300220624003800500aa010407f88fd0012022c8ec817901e61b044678a8d14aa1ae45478a331516285407a887d00e600ec0eb80d1009205bc19b8183141621a44204009813a0144031801111fa03d40038031073a10d41c6860b000a05e402a80f301fe1b044678a8d14aa1ae45488927150a26a44948a8b12b638d4020862f0012040400587a7199a01cc7ab83cb03ae0cac56084db043e21bc134895513d2048432186650c522d5405a86a5014a045a004c063002223f407a800700620e7421a805b000a05e407f86c1119e2a3c5198a8b12b638d402080f300aa002401f807303ae00dc067804f02261e9402e8e4d23ce00a4381820b00d6012c0ca80b500460464037948b01d6095c8f6864100ee148c3ad4037807e19b401c400980120222005c00b0139006e02287cb003616cc428805f00d1000e01b8002811f08c4001401b8036000a044c75900050006000800280130024001408782a2000a042c8750005020e0f48002810306e4001407f9092000a03ece5d000501e60cc800280ef01fc00140758526000a037cc7f000501b6a2c800280d750140014069a6d2000a033d2fd00050196691800280c30f4c001405f81c2000a02dc34f000501661c2800280970e1c001404786a2000a022c235000500fe1ea8002807723ec0ab403980060d3c444875b0f664bf410483a0806b000c773819c8067000c33b871d01be347c37887590c72176426686ed1652527428481b9138201945a8401d8cfe1c7468f81052126446492c801c805f0b940014025800621d401b40218336000a00cc75d002b39dc001400b800600546ca4003813a0144031802f001604cc07a812302f2000c045817d151626dc00c871d0cd236cc03940038016018c07a81230006047c1e0810100ee01ca001c06300aa000c073802f001604cc091817900320d6c38e839d1faa01cc010822901e600fc01a815310ba0ad454680b90186295407d40218e3a347c08281db20c606aa00cc003001600b2007c71d0cd61c7c995400b91fe0144010800f013a12341d48063000600cc045801900160e8c01d805b0071006603180ff005e05e4360800f013a020403980250792040450a8019151604a201dcfc30cf63f4c64980d90e620d0a019c00f013a008403180ff005e05e436080550006039c0408027073a077c4f98a2d0066033c2fa87ab03b203cc3ae8d75023a036427e8045001601cc0898fdb0e9a1c0c08a803b0a7e14c4288826a808b000c0328fca8067018c01780ff02f21b04007809d0042009c0948a8b136e02041ce843b05f2140c336805f016a424c586810106e20164012820b0b760242010c06301fe00bc0bc86c10006003c07380810082007c41191d70146136c532805100c60204020800301ce05e4017805512be086c080820b1046007c010800f013a0ea40058033019e012c0594033801e027424683a9144619b4138400f91fe0274031805502f2000c073808101ee00bc07f86c1001e08a407980311dde054c42e839d151a2a1421d8a55126200fc7ad86b90e120acc15682b50ada15cc05e400f801e018c07f809d091a01440bc8081005e1d7402d80730066022c0ab9171008a10b400c83571dd20254938822304ba3b34009403382f2018c01780ff0d82003c001809d00a20204023839d03be0dcc43f8a65041602d4019405b82f2018c01780ff0d82123400583931f8a1bfc18c820103b621e474f870304422032019c75d00aa039c45582f9019e1eac019404b864e37da023c06300aa009c45a80e880671d7424680d909fa0b04359862b0f1e203c67180651bee064c1ed90be80573bbc46786c71851009e90b803080330f6c79a8031091a00cc4008222801712340bc83f10006002c07e91930726058c696927f100232146a484cd03ba071c056802116923bdc00c8b27026e01a41418098804b0f1c07c8080800723ec001809d000e00c4091817911fa018c0258181023e03d409980f701fe03cc002839d02020f0468086c100e62a2c5468a85142a295449486b901da009c06788b3019a057403b81ed0116405c48f80610c260d9c0c184dd0f3221a40ad82b512dd000e47d8063004a048c0158073005e001c04e8031073a077c51689d50876014400280f702f203fc36088d7151628544db8fd906d60db4782808b016a0be4067811311fa03d400181d700ba11ec7268ddb008d00ae47d8063013a014447e80f5005e001c018839d03be275421d8055000a03cc07b817901fe025c8a586c11fe22a2c5468a85016a267450a89b714aa1ae4015808b1fda03040c1879710d222b402d81010dbe057406781ed0c26484c26e86af0422056a02dc86f01822f9c65d8913123629fc30784ca80574acc7ea802b1c7a1cbc6b640478bde2a7a015c7c90a0600aa022c02f073a0204039915b011500ae338808f161a531a012c8fb001f018c07f802f02f21b0404080410042003c0128afb15162a3454289b714aa24a44d48045005603d40998603133a040410a80f3000a05e40178055013a1ae43ca803100ee1fac66d839d00e60acc2b980ed2546056a022c0f301fe00bc0bc86c101ee058476c80450d4200c41ce8cf50292053410e824c805723f400f4025800e007a007c06301fe)) (q (ReplayFast.packedGroup 5 0x5407988b315ee033400181008003004400280630002033c02a801501e6076407f8071001e002468f4001800a018c00881790026022c36380070002233c5468e671516285400780f500aa002c00a80f315ee040403a8087001a02d4095918e802b0064007400180020044031800f003208a2009c0050022018c007805b000e03d402a8083020201ec19a80131aea015c5328d290062005a009c063000200446ba8228801f01440008011000a018c003801f008205e40098015001e0404005882301ea1c741ad8033073a01cc21a8ca70796029c42d9286802b018c00880050082022c0468b68801f000400a800b0026014c02d8081009e01e40078050802f47fc1ce401380a200040318011000a005c080800b007a05e40208823003e001c07a802f0ce60134009808b0d8e233c8eb8a8d09b6399c116856480270004008800500c6005c080800b0e3a19cc01780411046007c00380f500aa0d6c38d801d073a1c7c3ad86bb07ce004c42e917f01e5005e0058051001b005401f805b040a127c0064015893a019a005c001005a001e04e800700a20194004c1670029001e0288011000a0004031801f00aa001c079885d045205e4005809d00120194017810500da23fc031800500220004080801f0082015400380f310ba08a40bc80ff0d823a1ca8785e509b60512004c011000a018c000801f00aa001c079885d045205e4004800b8152033a004c0050002018c00f804100aa001c079885d013a018c0008011000a0624079822902f2016c01880650bf600dc1ce81050116081436380ff005624cc54287091261001e04e8019000a0004031801102f223fc07f86c1091a0194020801f027e2a3c8eb8a3309b6001c01e80510022001403181790d8203f40828073009a14c447587030c6e18cc7ed8561019d001e00280110002018c00f804102f223fc07f86c123ae136c032848d00c2016c2fd87b300a2040c0cf8034800b0504000c8fb00a202740318011000e00140bc805501e6000447e802b151a295435c8a91124e2a3c5198a85135224a4045800901fe1b0407a8031004a00841ce810100e600ec21a83cb06562b040eb816f00162422000c063002200240bc80ff0d8223f407a8007000a01540008073011e008c0748029073a011c00d807d0202042c03f82490096016417c820b085a033c46b87b10086005c5454029802234d430d402380c6004447e80f501fe075c004808f02f21b0402a800701e600140188085073a040430d8435151a2a145488a55125226a449386b920860cac560821f00170cbc0c48063001615cc53f8149128a103405b81bc80171a9420287ec8013) (ReplayFast.packedGroup 1 0x13a003c0138011000a018c0bc800f000e03d402a839d0002022c92a8a8d1cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h105 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3665,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1428,Z4093,Z1428,Z1428⟩,Z2059⟩,⟨⟨(R u71 Z309 71),Z2863,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z982,Z3866,Z982,Z982⟩,Z1540,Z2261⟩,⟨⟨Z513,(R u128 Z3301 128),Z513,Z513⟩,⟨(R u7 Z1113 7),Z3956,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,Z2381⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,Z1886,Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3737,Z868,Z868⟩,⟨Z1471,Z4110,Z1471,Z1471⟩,Z2158⟩,⟨⟨(R u1 Z370 1),(R u128 Z2900 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3906,Z1002,Z1002⟩,Z1581,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z553,Z3333,Z553,Z553⟩,⟨(R u71 Z1155 71),Z3972,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,(R u127 Z2416 127)⟩,⟨⟨(R u7 Z694 7),Z3521,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1371 u123 123),Z4041,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1923 6),Z2648⟩⟩,⟨⟨⟨Z141,Z2787,Z141,Z141⟩,⟨Z898,Z3782,Z898,Z898⟩,⟨Z1492,Z4128,Z1492,Z1492⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z431,(R u128 Z3095 128),Z431,Z431⟩,⟨Z1035,Z3922,Z1035,Z1035⟩,(R u128 Z1633 128),Z2332⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨Z1196,Z3990,Z1196,Z1196⟩,Z1825,Z2450⟩,⟨⟨(R u71 Z729 71),Z3575,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z4058,Z1387,Z1387⟩,(R u7 Z1962 7),Z2665⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2810,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z950 u115 115),Z3825,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1517,(R Z4147 u115 115),Z1517,Z1517⟩,Z2239⟩,⟨⟨Z466,(R (R Z3209 u122 122) u125 125),Z466,Z466⟩,⟨(R u6 Z1074 6),Z3940,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2359⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨Z1263,Z4006,Z1263,Z1263⟩,Z1849,(R u121 Z2523 121)⟩,⟨⟨Z777,Z3623,Z777,Z777⟩,⟨Z1409,Z4075,Z1409,Z1409⟩,(R u71 Z2004 71),(R Z2697 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2750 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3674,Z840,Z840⟩,⟨(R (R Z1450 u25 25) u61 61),Z4097,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2063⟩,⟨⟨(R u71 Z313 71),Z2878,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z987,Z3875,Z987,Z987⟩,Z1565,Z2265⟩,⟨⟨Z522,(R u128 Z3309 128),Z522,Z522⟩,⟨(R u7 Z1124 7),Z3960,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,Z2386⟩,⟨⟨(R u70 Z664 70),Z3496,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),Z4028,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2767,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3757,Z875,Z875⟩,⟨(R Z1479 u125 125),Z4115,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u65 Z399 65),(R u121 Z2943 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1008,Z3910,Z1008,Z1008⟩,Z1599,Z2306⟩,⟨⟨Z557,Z3341,Z557,Z557⟩,⟨Z1167,Z3976,Z1167,Z1167⟩,(R Z1797 u115 115),Z2421⟩,⟨⟨(R u7 Z701 7),Z3530,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,(R u70 Z1935 70),Z2652⟩⟩,⟨⟨⟨Z164,Z2792,Z164,Z164⟩,⟨Z907,Z3787,Z907,Z907⟩,⟨Z1497,Z4133,Z1497,Z1497⟩,Z2226⟩,⟨⟨Z440,(R (R Z3102 u122 122) u123 123),Z440,Z440⟩,⟨Z1043,Z3926,Z1043,Z1043⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨Z1210,Z3994,Z1210,Z1210⟩,Z1829,(R Z2459 u64 64)⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,⟨Z1391,Z4063,Z1391,Z1391⟩,(R u7 Z1973 7),Z2685⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2819,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3829,Z963,Z963⟩,⟨Z1526,Z4151,Z1526,Z1526⟩,Z2243⟩,⟨⟨Z472,(R u127 Z3257 127),Z472,Z472⟩,⟨(R u70 Z1086 70),Z3944,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2363⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z4010,Z1286,Z1286⟩,Z1854,Z2541⟩,⟨⟨Z789,Z3635,Z789,Z789⟩,⟨Z1414,Z4080,Z1414,Z1414⟩,Z2016,(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3707,Z850,Z850⟩,⟨Z1455,Z4102,Z1455,Z1455⟩,Z2135⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2884 u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z993,Z3879,Z993,Z993⟩,(R u127 Z1570 127),Z2271⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨(R u71 Z1139 71),Z3964,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2395⟩,⟨⟨(R u70 Z673 70),Z3508,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1349,Z4033,Z1349,Z1349⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3761,Z882,Z882⟩,⟨Z1483,Z4119,Z1483,Z1483⟩,Z2201⟩,⟨⟨(R u65 Z411 65),(R u59 (R u57 Z3003 57) 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1017,Z3914,Z1017,Z1017⟩,(R Z1611 u64 64),(R Z2324 u105 105)⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1176,Z3982,Z1176,Z1176⟩,Z1803,(R u127 Z2427 127)⟩,⟨⟨Z709,Z3550,Z709,Z709⟩,⟨Z1379,Z4050,Z1379,Z1379⟩,(R u70 Z1944 70),Z2657⟩⟩,⟨⟨⟨Z190,Z2801,Z190,Z190⟩,⟨Z921,Z3803,Z921,Z921⟩,⟨Z1506,Z4137,Z1506,Z1506⟩,Z2230⟩,⟨⟨Z450,(R (R (R Z3180 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨(R Z1053 u69 69),Z3930,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),Z2341⟩,⟨⟨(R Z602 u5 5),Z3420,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1249 121),Z3998,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1837,(R u128 Z2467 128)⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨Z1395,Z4067,Z1395,Z1395⟩,(R u71 Z1988 71),Z2689⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2836,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z974,Z3850,Z974,Z974⟩,⟨Z1531,(R Z4156 u115 115),Z1531,Z1531⟩,Z2253⟩,⟨⟨Z500,(R u128 (R u127 Z3293 127) 128),Z500,Z500⟩,⟨(R u70 Z1095 70),Z3948,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,Z2368⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨(R (R Z1294 u25 25) u58 58),Z4016,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1866,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3652,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1418,(R Z4084 u115 115),Z1418,Z1418⟩,Z2023,Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3713,Z858,Z858⟩,⟨Z1462,Z4106,Z1462,Z1462⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z2893 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z3900,Z998,Z998⟩,(R u127 Z1575 127),Z2278⟩,⟨⟨Z549,Z3325,Z549,Z549⟩,⟨(R u71 Z1148 71),(R Z3968 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2412⟩,⟨⟨(R u70 Z679 70),Z3514,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1360,Z4037,Z1360,Z1360⟩,(R u6 Z1915 6),(R u59 Z2612 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3775,Z892,Z892⟩,⟨Z1487,Z4124,Z1487,Z1487⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z424,(R (R u59 Z3024 59) u63 63),Z424,Z424⟩,⟨(R Z1027 u5 5),Z3918,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1620 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z575,Z3378,Z575,Z575⟩,⟨Z1186,Z3986,Z1186,Z1186⟩,Z1818,Z2440⟩,⟨⟨(R u71 Z721 71),Z3568,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z4054,Z1383,Z1383⟩,(R u70 Z1950 70),Z2661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2805,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z3809,Z929,Z929⟩,⟨Z1512,Z4142,Z1512,Z1512⟩,Z2235⟩,⟨⟨Z457,(R (R Z3184 u58 58) u64 64),Z457,Z457⟩,⟨(R u6 Z1063 6),Z3934,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1687 u105 105),Z2346⟩,⟨⟨Z612,Z3433,Z612,Z612⟩,⟨(R u121 Z1257 121),Z4002,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1841,(R u128 Z2480 128)⟩,⟨⟨Z760,Z3617,Z760,Z760⟩,⟨Z1405,(R Z4071 u115 115),Z1405,Z1405⟩,(R u71 Z1999 71),Z2693⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u127 Z2847 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3861,Z978,Z978⟩,⟨Z1535,Z4162,Z1535,Z1535⟩,Z2257⟩,⟨⟨Z506,(R u128 (R u127 Z3297 127) 128),Z506,Z506⟩,⟨(R u70 Z1102 70),Z3952,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2377⟩,⟨⟨(R u6 Z644 6),Z3477,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,Z4020,Z1303,Z1303⟩,Z1880,Z2568⟩,⟨⟨(R u65 Z824 65),Z3658,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1422,Z4088,Z1422,Z1422⟩,Z2034,Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z834 65),Z3668,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1430,Z4094,Z1430,Z1430⟩,Z2060⟩,⟨⟨(R u71 Z310 71),Z2869,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z983,Z3868,Z983,Z983⟩,(R Z1560 u63 63),Z2262⟩,⟨⟨Z516,(R u128 Z3302 128),Z516,Z516⟩,⟨(R u7 Z1118 7),Z3957,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2382⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1317 u122 122),Z4025,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2764,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3739,Z870,Z870⟩,⟨(R Z1476 u125 125),Z4111,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2161⟩,⟨⟨(R u1 Z373 1),(R u128 Z2902 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z3907,Z1003,Z1003⟩,Z1587,(R Z2300 u61 61)⟩,⟨⟨Z554,Z3335,Z554,Z554⟩,⟨(R u71 Z1156 71),Z3973,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R u127 Z2418 127)⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1372 u123 123),(R Z4042 u115 115),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1924 6),Z2649⟩⟩,⟨⟨⟨Z161,Z2788,Z161,Z161⟩,⟨Z902,Z3783,Z902,Z902⟩,⟨Z1493,Z4129,Z1493,Z1493⟩,Z2223⟩,⟨⟨Z433,(R u128 Z3096 128),Z433,Z433⟩,⟨Z1037,Z3923,Z1037,Z1037⟩,Z1634,Z2333⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨Z1200,Z3991,Z1200,Z1200⟩,Z1826,Z2453⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1388,Z4059,Z1388,Z1388⟩,(R u7 Z1967 7),Z2666⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2812,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3826,Z951,Z951⟩,⟨Z1518,Z4148,Z1518,Z1518⟩,Z2240⟩,⟨⟨Z468,(R u128 (R u127 Z3245 127) 128),Z468,Z468⟩,⟨(R u6 Z1076 6),Z3941,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2360⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨Z1269,Z4007,Z1269,Z1269⟩,Z1850,(R u121 Z2531 121)⟩,⟨⟨Z784,Z3627,Z784,Z784⟩,⟨Z1410,Z4077,Z1410,Z1410⟩,Z2005,(R Z2698 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2751 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3689,Z845,Z845⟩,⟨(R (R Z1451 u25 25) u61 61),Z4098,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2117⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2880 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z988,Z3876,Z988,Z988⟩,Z1566,Z2266⟩,⟨⟨Z524,(R u128 Z3316 128),Z524,Z524⟩,⟨(R u7 Z1126 7),Z3961,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1743,Z2387⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4029,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2768,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3758,Z876,Z876⟩,⟨(R Z1480 u125 125),Z4116,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u65 Z402 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1009,Z3911,Z1009,Z1009⟩,Z1604,Z2311⟩,⟨⟨Z562,Z3351,Z562,Z562⟩,⟨Z1168,Z3979,Z1168,Z1168⟩,(R Z1798 u115 115),(R u127 Z2422 127)⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1376,Z4046,Z1376,Z1376⟩,(R u70 Z1938 70),Z2653⟩⟩,⟨⟨⟨Z187,Z2796,Z187,Z187⟩,⟨Z911,Z3789,Z911,Z911⟩,⟨Z1499,(R Z4134 u115 115),Z1499,Z1499⟩,Z2227⟩,⟨⟨Z442,Z3158,Z442,Z442⟩,⟨Z1045,(R Z3927 u115 115),Z1045,Z1045⟩,(R (R Z1661 u41 41) u49 49),Z2337⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨Z1213,Z3995,Z1213,Z1213⟩,Z1833,(R Z2460 u64 64)⟩,⟨⟨Z745,Z3602,Z745,Z745⟩,⟨Z1392,Z4064,Z1392,Z1392⟩,(R u7 Z1974 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2832 u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z3830,Z964,Z964⟩,⟨Z1528,(R Z4153 u115 115),Z1528,Z1528⟩,Z2250⟩,⟨⟨Z474,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z474,Z474⟩,⟨(R u70 Z1089 70),Z3945,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2365⟩,⟨⟨(R Z630 u69 69),Z3452,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4011,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1857,Z2553⟩,⟨⟨Z790,Z3641,Z790,Z790⟩,⟨Z1415,Z4081,Z1415,Z1415⟩,Z2017,(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z852,Z3708,Z852,Z852⟩,⟨Z1456,Z4103,Z1456,Z1456⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2885 u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z3881,Z995,Z995⟩,Z1571,Z2274⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨(R u71 Z1142 71),Z3965,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R Z2408 u63 63)⟩,⟨⟨(R u70 Z674 70),Z3509,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1350,Z4034,Z1350,Z1350⟩,Z1905,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3762,Z884,Z884⟩,⟨Z1484,Z4120,Z1484,Z1484⟩,Z2203⟩,⟨⟨(R Z417 u105 105),(R u59 (R u57 Z3013 57) 59),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1019,Z3915,Z1019,Z1019⟩,(R Z1612 u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z568,Z3373,Z568,Z568⟩,⟨Z1178,Z3983,Z1178,Z1178⟩,Z1811,Z2430⟩,⟨⟨(R u71 Z714 71),Z3563,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1380,Z4051,Z1380,Z1380⟩,(R u70 Z1946 70),Z2658⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2802,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z3805,Z924,Z924⟩,⟨Z1508,Z4138,Z1508,Z1508⟩,Z2231⟩,⟨⟨Z451,(R (R (R Z3181 u58 58) u61 61) u64 64),Z451,Z451⟩,⟨(R Z1056 u69 69),Z3931,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨Z607,Z3422,Z607,Z607⟩,⟨(R u121 Z1251 121),Z3999,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1838,(R u128 Z2469 128)⟩,⟨⟨Z752,Z3614,Z752,Z752⟩,⟨Z1402,Z4068,Z1402,Z1402⟩,(R u71 Z1991 71),Z2690⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u127 Z2840 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z975,Z3854,Z975,Z975⟩,⟨Z1532,Z4158,Z1532,Z1532⟩,Z2254⟩,⟨⟨Z501,(R u128 (R u127 Z3294 127) 128),Z501,Z501⟩,⟨(R u70 Z1097 70),Z3949,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2372⟩,⟨⟨(R u6 Z635 6),Z3460,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4017,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1869,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3653,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1419,Z4085,Z1419,Z1419⟩,Z2025,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3715,Z860,Z860⟩,⟨Z1465,(R Z4107 u115 115),Z1465,Z1465⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z2894 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z3901,Z999,Z999⟩,(R u127 Z1576 127),Z2280⟩,⟨⟨Z550,Z3327,Z550,Z550⟩,⟨(R u71 Z1150 71),Z3969,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1772,Z2413⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨Z1362,Z4038,Z1362,Z1362⟩,(R u6 Z1918 6),Z2613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3776,Z894,Z894⟩,⟨Z1488,Z4125,Z1488,Z1488⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z425,Z3052,Z425,Z425⟩,⟨Z1031,Z3919,Z1031,Z1031⟩,(R u128 Z1622 128),Z2329⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨Z1190,Z3987,Z1190,Z1190⟩,Z1820,Z2442⟩,⟨⟨(R u71 Z723 71),Z3569,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4055,Z1384,Z1384⟩,(R u70 Z1951 70),Z2662⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2806,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z3816,Z935,Z935⟩,⟨Z1513,Z4143,Z1513,Z1513⟩,Z2236⟩,⟨⟨Z459,(R u128 Z3198 128),Z459,Z459⟩,⟨(R u6 Z1067 6),Z3935,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2348⟩,⟨⟨Z613,Z3434,Z613,Z613⟩,⟨(R u121 Z1258 121),(R Z4003 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1846,Z2483⟩,⟨⟨Z761,Z3618,Z761,Z761⟩,⟨Z1406,Z4072,Z1406,Z1406⟩,(R u71 Z2000 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2855 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3862,Z979,Z979⟩,⟨Z1536,Z4163,Z1536,Z1536⟩,Z2258⟩,⟨⟨Z507,(R u128 (R u127 Z3298 127) 128),Z507,Z507⟩,⟨(R u70 Z1103 70),Z3953,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2378⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,Z1881,Z2570⟩,⟨⟨(R u65 Z826 65),Z3660,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1423,Z4090,Z1423,Z1423⟩,Z2042,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2747 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3670,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1442,Z4095,Z1442,Z1442⟩,Z2061⟩,⟨⟨(R u71 Z311 71),Z2871,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3873,Z984,Z984⟩,Z1561,Z2263⟩,⟨⟨Z519,(R u128 Z3303 128),Z519,Z519⟩,⟨(R u7 Z1120 7),Z3958,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2383⟩,⟨⟨Z656,Z3491,Z656,Z656⟩,⟨(R Z1318 u122 122),(R Z4026 u115 115),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2765,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3741,Z872,Z872⟩,⟨(R Z1477 u125 125),Z4113,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u1 Z379 1),(R u128 Z2903 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3908,Z1004,Z1004⟩,Z1592,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z555,Z3337,Z555,Z555⟩,⟨Z1158,Z3974,Z1158,Z1158⟩,(R Z1795 u115 115),Z2419⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),Z4043,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1925 6),Z2650⟩⟩,⟨⟨⟨Z162,Z2790,Z162,Z162⟩,⟨Z903,Z3784,Z903,Z903⟩,⟨Z1494,Z4130,Z1494,Z1494⟩,Z2224⟩,⟨⟨Z434,(R u128 Z3097 128),Z434,Z434⟩,⟨Z1039,Z3924,Z1039,Z1039⟩,Z1640,Z2334⟩,⟨⟨Z583,Z3388,Z583,Z583⟩,⟨Z1202,Z3992,Z1202,Z1202⟩,Z1827,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4060,Z1389,Z1389⟩,(R u7 Z1968 7),Z2667⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2813,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3827,Z952,Z952⟩,⟨Z1519,Z4149,Z1519,Z1519⟩,Z2241⟩,⟨⟨Z469,(R u128 (R u127 Z3246 127) 128),Z469,Z469⟩,⟨(R u6 Z1077 6),Z3942,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2361⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨Z1280,Z4008,Z1280,Z1280⟩,Z1851,(R u121 Z2532 121)⟩,⟨⟨Z786,Z3629,Z786,Z786⟩,⟨Z1411,Z4078,Z1411,Z1411⟩,Z2011,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2752 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3690,Z847,Z847⟩,⟨(R (R Z1453 u25 25) u61 61),Z4099,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2130⟩,⟨⟨Z315,(R Z2881 u64 64),Z315,Z315⟩,⟨Z991,Z3877,Z991,Z991⟩,(R u127 Z1567 127),Z2268⟩,⟨⟨Z525,Z3317,Z525,Z525⟩,⟨(R u7 Z1127 7),Z3962,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,Z2389⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1322,Z4030,Z1322,Z1322⟩,(R Z1901 u69 69),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2770,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3759,Z878,Z878⟩,⟨Z1481,(R Z4117 u115 115),Z1481,Z1481⟩,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z405 65),(R u59 (R u57 Z3001 57) 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,(R Z1609 u64 64),Z2317⟩,⟨⟨Z563,Z3352,Z563,Z563⟩,⟨Z1172,Z3980,Z1172,Z1172⟩,Z1799,(R u127 Z2424 127)⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1377,Z4048,Z1377,Z1377⟩,(R u70 Z1940 70),Z2654⟩⟩,⟨⟨⟨Z188,Z2797,Z188,Z188⟩,⟨Z916,Z3792,Z916,Z916⟩,⟨Z1500,Z4135,Z1500,Z1500⟩,Z2228⟩,⟨⟨Z443,Z3178,Z443,Z443⟩,⟨Z1048,(R Z3928 u115 115),Z1048,Z1048⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨Z1214,Z3996,Z1214,Z1214⟩,Z1835,(R Z2461 u64 64)⟩,⟨⟨Z746,Z3610,Z746,Z746⟩,⟨Z1393,Z4065,Z1393,Z1393⟩,(R u7 Z1976 7),Z2687⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u127 Z2834 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z970,Z3831,Z970,Z970⟩,⟨Z1529,(R Z4154 u115 115),Z1529,Z1529⟩,Z2251⟩,⟨⟨Z481,(R u128 (R u127 Z3291 127) 128),Z481,Z481⟩,⟨(R u70 Z1091 70),Z3946,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2366⟩,⟨⟨(R Z631 u69 69),Z3454,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4012,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1860,Z2560⟩,⟨⟨Z791,Z3642,Z791,Z791⟩,⟨Z1416,Z4082,Z1416,Z1416⟩,Z2019,(R (R Z2725 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3710,Z854,Z854⟩,⟨Z1457,Z4104,Z1457,Z1457⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z2887 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z996,Z3896,Z996,Z996⟩,Z1572,Z2275⟩,⟨⟨Z544,Z3321,Z544,Z544⟩,⟨(R u71 Z1144 71),Z3966,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,Z2409⟩,⟨⟨(R u70 Z676 70),Z3510,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1351,Z4035,Z1351,Z1351⟩,(R u6 Z1909 6),(R u59 Z2599 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3763,Z886,Z886⟩,⟨Z1485,Z4121,Z1485,Z1485⟩,Z2205⟩,⟨⟨Z421,(R u59 (R u57 Z3014 57) 59),Z421,Z421⟩,⟨Z1022,Z3916,Z1022,Z1022⟩,(R Z1613 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z571,Z3375,Z571,Z571⟩,⟨Z1181,Z3984,Z1181,Z1181⟩,Z1812,Z2435⟩,⟨⟨(R u71 Z717 71),Z3564,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1381,Z4052,Z1381,Z1381⟩,(R u70 Z1947 70),Z2659⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2803,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3806,Z925,Z925⟩,⟨Z1509,Z4140,Z1509,Z1509⟩,Z2233⟩,⟨⟨Z453,(R (R Z3182 u61 61) u64 64),Z453,Z453⟩,⟨Z1057,Z3932,Z1057,Z1057⟩,(R u65 Z1682 65),Z2343⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R u121 Z1252 121),Z4000,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1839,(R u128 Z2473 128)⟩,⟨⟨Z755,Z3615,Z755,Z755⟩,⟨Z1403,Z4069,Z1403,Z1403⟩,(R u71 Z1993 71),Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u127 Z2841 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3859,Z976,Z976⟩,⟨Z1533,Z4159,Z1533,Z1533⟩,Z2255⟩,⟨⟨Z503,(R u128 (R u127 Z3295 127) 128),Z503,Z503⟩,⟨(R u70 Z1099 70),Z3950,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2374⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4018,Z1298,Z1298⟩,(R Z1874 u5 5),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3654,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1420,Z4086,Z1420,Z1420⟩,Z2028,Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3733,Z863,Z863⟩,⟨Z1466,Z4108,Z1466,Z1466⟩,Z2154⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z2896 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z3902,Z1000,Z1000⟩,(R u127 Z1578 127),Z2291⟩,⟨⟨Z551,Z3328,Z551,Z551⟩,⟨(R u71 Z1152 71),Z3970,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,(R u127 Z2414 127)⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨Z1365,Z4039,Z1365,Z1365⟩,(R u6 Z1920 6),(R Z2617 u49 49)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2785,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z3778,Z895,Z895⟩,⟨Z1490,(R Z4126 u115 115),Z1490,Z1490⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z427,(R u59 Z3061 59),Z427,Z427⟩,⟨Z1032,Z3920,Z1032,Z1032⟩,(R u128 Z1626 128),Z2330⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨Z1193,Z3988,Z1193,Z1193⟩,Z1823,Z2444⟩,⟨⟨(R u71 Z726 71),Z3570,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,Z4056,Z1385,Z1385⟩,Z1952,Z2663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2807,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z947 u115 115),Z3817,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1514,Z4144,Z1514,Z1514⟩,Z2237⟩,⟨⟨Z460,(R u128 Z3199 128),Z460,Z460⟩,⟨(R u6 Z1069 6),Z3936,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2356⟩,⟨⟨Z616,Z3436,Z616,Z616⟩,⟨(R u121 Z1260 121),(R Z4004 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1847,(R u121 Z2519 121)⟩,⟨⟨Z771,Z3619,Z771,Z771⟩,⟨Z1407,Z4073,Z1407,Z1407⟩,(R u71 Z2002 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2859,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z3863,Z980,Z980⟩,⟨Z1537,Z4165,Z1537,Z1537⟩,Z2259⟩,⟨⟨Z510,(R u128 (R u127 Z3299 127) 128),Z510,Z510⟩,⟨Z1105,Z3954,Z1105,Z1105⟩,Z1727,Z2379⟩,⟨⟨(R u6 Z648 6),Z3481,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,Z1883,Z2571⟩,⟨⟨(R u65 Z828 65),Z3661,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1426,Z4091,Z1426,Z1426⟩,Z2043,Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2748 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3671,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1449 u25 25),(R Z4096 u115 115),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2062⟩,⟨⟨(R u71 Z312 71),Z2875,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z3874,Z986,Z986⟩,(R u127 Z1564 127),Z2264⟩,⟨⟨Z521,(R u128 Z3308 128),Z521,Z521⟩,⟨(R u7 Z1122 7),Z3959,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2384⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),Z4027,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2766,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3756,Z873,Z873⟩,⟨(R Z1478 u125 125),Z4114,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u65 Z396 65),Z2908,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1006,Z3909,Z1006,Z1006⟩,Z1593,Z2304⟩,⟨⟨Z556,Z3339,Z556,Z556⟩,⟨Z1163,Z3975,Z1163,Z1163⟩,(R Z1796 u115 115),(R u127 Z2420 127)⟩,⟨⟨(R u7 Z700 7),Z3528,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1374 u123 123),Z4044,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1926,Z2651⟩⟩,⟨⟨⟨Z163,Z2791,Z163,Z163⟩,⟨Z905,Z3786,Z905,Z905⟩,⟨Z1496,Z4132,Z1496,Z1496⟩,Z2225⟩,⟨⟨Z437,Z3098,Z437,Z437⟩,⟨Z1041,Z3925,Z1041,Z1041⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨Z584,Z3390,Z584,Z584⟩,⟨Z1207,Z3993,Z1207,Z1207⟩,Z1828,(R Z2458 u64 64)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨Z1390,Z4061,Z1390,Z1390⟩,(R u7 Z1971 7),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2818,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3828,Z954,Z954⟩,⟨Z1525,Z4150,Z1525,Z1525⟩,Z2242⟩,⟨⟨Z471,(R u128 (R u127 Z3247 127) 128),Z471,Z471⟩,⟨Z1079,Z3943,Z1079,Z1079⟩,Z1704,Z2362⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z4009,Z1283,Z1283⟩,Z1852,(R Z2537 u115 115)⟩,⟨⟨Z787,Z3632,Z787,Z787⟩,⟨Z1412,Z4079,Z1412,Z1412⟩,Z2013,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3691,Z849,Z849⟩,⟨(R (R Z1454 u25 25) u61 61),Z4100,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2132⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2883 u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z3878,Z992,Z992⟩,(R u127 Z1569 127),Z2269⟩,⟨⟨Z526,Z3318,Z526,Z526⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,Z2393⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1343 u25 25),Z4032,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z1902 u69 69),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2771,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3760,Z880,Z880⟩,⟨Z1482,Z4118,Z1482,Z1482⟩,Z2170⟩,⟨⟨(R u65 Z408 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1015,Z3913,Z1015,Z1015⟩,(R Z1610 u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z564,Z3353,Z564,Z564⟩,⟨Z1174,Z3981,Z1174,Z1174⟩,Z1800,(R u127 Z2425 127)⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1378,Z4049,Z1378,Z1378⟩,(R u70 Z1941 70),Z2656⟩⟩,⟨⟨⟨Z189,Z2800,Z189,Z189⟩,⟨Z919,Z3801,Z919,Z919⟩,⟨Z1502,Z4136,Z1502,Z1502⟩,Z2229⟩,⟨⟨Z448,(R (R (R Z3179 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨(R Z1051 u69 69),Z3929,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2340⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1246 121),Z3997,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1836,(R u128 Z2464 128)⟩,⟨⟨Z749,Z3611,Z749,Z749⟩,⟨Z1394,Z4066,Z1394,Z1394⟩,(R u7 Z1978 7),Z2688⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2835,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3832,Z973,Z973⟩,⟨Z1530,(R Z4155 u115 115),Z1530,Z1530⟩,Z2252⟩,⟨⟨Z484,(R u128 (R u127 Z3292 127) 128),Z484,Z484⟩,⟨(R u70 Z1093 70),Z3947,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1715,Z2367⟩,⟨⟨(R Z632 u69 69),Z3456,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4015,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1863,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,⟨Z1417,Z4083,Z1417,Z1417⟩,Z2022,(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3712,Z856,Z856⟩,⟨Z1460,Z4105,Z1460,Z1460⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z2890 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z997,Z3898,Z997,Z997⟩,(R u127 Z1573 127),Z2276⟩,⟨⟨Z548,Z3323,Z548,Z548⟩,⟨(R u71 Z1146 71),(R Z3967 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1758,(R u127 Z2411 127)⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1354,Z4036,Z1354,Z1354⟩,(R u6 Z1912 6),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3764,Z889,Z889⟩,⟨Z1486,Z4123,Z1486,Z1486⟩,Z2214⟩,⟨⟨Z422,(R u59 (R u57 Z3015 57) 59),Z422,Z422⟩,⟨(R Z1025 u5 5),Z3917,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1617 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨Z1184,Z3985,Z1184,Z1184⟩,Z1815,Z2437⟩,⟨⟨(R u71 Z720 71),Z3566,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1382,Z4053,Z1382,Z1382⟩,(R u70 Z1949 70),Z2660⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2804,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3808,Z926,Z926⟩,⟨Z1510,(R Z4141 u115 115),Z1510,Z1510⟩,Z2234⟩,⟨⟨Z454,(R (R Z3183 u58 58) u61 61),Z454,Z454⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1685 65),Z2345⟩,⟨⟨Z610,Z3430,Z610,Z610⟩,⟨(R u121 Z1255 121),Z4001,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1840,(R u128 Z2477 128)⟩,⟨⟨Z758,Z3616,Z758,Z758⟩,⟨Z1404,Z4070,Z1404,Z1404⟩,(R u71 Z1997 71),Z2692⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u127 Z2846 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3860,Z977,Z977⟩,⟨Z1534,Z4160,Z1534,Z1534⟩,Z2256⟩,⟨⟨Z504,(R u128 (R u127 Z3296 127) 128),Z504,Z504⟩,⟨(R u70 Z1100 70),Z3951,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2376⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1301,Z4019,Z1301,Z1301⟩,(R Z1875 u5 5),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3656,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1421,Z4087,Z1421,Z1421⟩,Z2033,Z2732⟩⟩⟩,⟨⟨⟨⟨Z35,Z2761,Z35,Z35⟩,⟨Z866,Z3735,Z866,Z866⟩,⟨Z1468,Z4109,Z1468,Z1468⟩,Z2156⟩,⟨⟨Z368,(R u128 Z2899 128),Z368,Z368⟩,⟨Z1001,Z3904,Z1001,Z1001⟩,(R u127 Z1579 127),(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z552,Z3331,Z552,Z552⟩,⟨(R u71 Z1153 71),Z3971,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2415⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1370 u123 123),Z4040,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1921 6),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3780,Z896,Z896⟩,⟨Z1491,Z4127,Z1491,Z1491⟩,(R Z2221 u123 123)⟩,⟨⟨Z428,(R (R Z3078 u58 58) u64 64),Z428,Z428⟩,⟨Z1034,Z3921,Z1034,Z1034⟩,(R u128 Z1629 128),Z2331⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨Z1194,Z3989,Z1194,Z1194⟩,Z1824,Z2448⟩,⟨⟨(R u71 Z727 71),Z3574,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,(R Z4057 u115 115),Z1386,Z1386⟩,Z1958,Z2664⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2809,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z949 u115 115),Z3823,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1516,Z4145,Z1516,Z1516⟩,Z2238⟩,⟨⟨Z463,(R u128 Z3200 128),Z463,Z463⟩,⟨(R u6 Z1073 6),Z3939,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2357⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R u121 Z1261 121),Z4005,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1848,(R u121 Z2522 121)⟩,⟨⟨Z772,Z3620,Z772,Z772⟩,⟨Z1408,Z4074,Z1408,Z1408⟩,(R u71 Z2003 71),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2862,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3864,Z981,Z981⟩,Z1539,Z2260⟩,⟨⟨Z512,(R u128 (R u127 Z3300 127) 128),Z512,Z512⟩,⟨Z1110,Z3955,Z1110,Z1110⟩,Z1730,Z2380⟩,⟨⟨(R u6 Z650 6),Z3486,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1309,Z4023,Z1309,Z1309⟩,Z1884,Z2573⟩,⟨⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1427,Z4092,Z1427,Z1427⟩,Z2049,Z2739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
