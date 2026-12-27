import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15973834922) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3391835) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026805) (lf 128657088397396) (lf 35738222026805) (lf 35738222026805)) (lf 48933972254741)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 12214902838) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260913) (lf 104576584825608357357961290)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 10200743953) (lf 16040583343) (lf 16040583343)) (lf 5302198343) (lf 8523604047)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (node (lf 12282290327) (lf 100067638165556) (lf 12282290327) (lf 12282290327)) (lf 6241787981) (lf 131407277777063))) (node (node (node (lf 172037) (lf 13429734147099646853164) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3359079) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187741) (lf 131956428636256) (lf 106115557187741) (lf 106115557187741)) (lf 6376071191)) (node (node (lf 5570207763) (lf 8389615723) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118384) (lf 53332555817045)) (node (node (lf 101715094462601) (lf 3195149) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 14630469649) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259986953) (lf 123710025179297)) (node (node (lf 6375858207) (lf 3473719) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 109963377180726) (lf 31339638497305) (lf 31339638497305)) (lf 5302214727) (lf 66527500754985))) (node (node (node (lf 1122313) (lf 110620845065368920025317422) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3424627) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808194401697948) (lf 136355146301546) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120967257)) (node (node (lf 29139004497941) (lf 2072764) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 123709890977997)) (node (node (lf 50031738707987) (lf 3211543) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 1187966) (lf 29140480991253) (lf 29140480991253)) (lf 128107668971721) (lf 7181492323)) (node (node (lf 53330676293657) (lf 3547567) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297241) (lf 125356808634426) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 132506789404841))) (node (node (node (lf 1417373) (lf 7584211025) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 3408255) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 136904298930389)) (node (node (lf 6641530511650192507012) (lf 8523751521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 15033171975) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 8265136760400524181660)) (node (node (lf 1286173) (lf 3457315) (lf 1286173) (lf 1286173)) (node (lf 31339772796951) (lf 10201579544) (lf 31339772796951) (lf 31339772796951)) (lf 113813212455107) (lf 15571132580)) (node (node (lf 8265006124671624741008) (lf 3359055) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 94902964506261946789871642) (lf 138551351017536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8855378520966094717072) (lf 8855486620552901755048)))) (node (node (node (node (lf 1204357) (lf 7584178277) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3277149) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504365) (lf 14228111444) (lf 33539064504365) (lf 33539064504365)) (lf 12544182333624451366932)) (node (node (lf 139273) (lf 1892535) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 12885991488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 104576584825607806998102042)) (node (node (lf 819742003734659206) (lf 3326211) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416605737) (lf 12080021521) (lf 35737416605737) (lf 35737416605737)) (lf 6912794691) (lf 123710025195679)) (node (node (lf 14832607389) (lf 3244337) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (lf 761933) (lf 131407143297191))) (node (node (node (lf 1220741) (lf 62129856929895) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3506535) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021045) (lf 126459138850916) (lf 139100906021045) (lf 139100906021045)) (lf 5570617367)) (node (node (lf 3422773267) (lf 8523833435) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 16107217008) (lf 129205167038635) (lf 129205167038635)) (lf 869298094524989600) (lf 68725718605909)) (node (node (lf 101715631349897) (lf 3326221) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 15301640209) (lf 3959857203) (lf 3959857203)) (lf 99135164195684672269221896) (lf 123709890896033)) (node (node (lf 12819112095) (lf 3211577) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023593) (lf 125356540198966) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 66527500738633))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3252619) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (lf 8120901657)) (node (node (lf 83417800140907063963435012) (lf 16980345020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 12214255623) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 139103053766869)) (node (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 102264782405656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 106113677910173) (lf 3342661) (lf 106113677910173) (lf 106113677910173)) (node (lf 101716973658265) (lf 136351925076026) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 136905372803301))) (node (node (node (lf 253969) (lf 132506789224625) (lf 253969) (lf 253969)) (node (lf 57727112224777) (lf 1105925) (lf 57727112224777) (lf 57727112224777)) (lf 106115691405487) (lf 136903762026649)) (node (node (lf 1237015) (lf 8389599329) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 15435874311) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 2214830101) (lf 3309861) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 105564391079976) (lf 30239992635415) (lf 30239992635415)) (lf 129206375243971) (lf 1892455)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (node (lf 94905178115550791936065562) (lf 123158724870216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933443) (lf 1925227)))) (node (node (node (node (lf 1335431) (lf 7181475885) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860061) (lf 128657491050586) (lf 68723570860061) (lf 68723570860061)) (lf 119311307415701)) (node (node (lf 1187977) (lf 8120901689) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 14228168788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 122610245001371)) (node (node (lf 84628054144109948558278664) (lf 3514795) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849709) (lf 12482723857) (lf 132503030849709) (lf 132503030849709)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 2214846487) (lf 3391797) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 126455917625396) (lf 35737953558553) (lf 35737953558553)) (lf 14027432133) (lf 62129454243941))) (node (node (node (lf 73735) (lf 62129856897071) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 3309933) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557138589) (lf 138553766936676) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755513368598)) (node (node (lf 10403094675) (lf 8255135803) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 16912523388) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 15704342545) (lf 3691405347) (lf 3691405347)) (lf 99135754527527676485861384) (lf 1013431976714764448)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 62129453998121))) (node (node (node (lf 7379454313395251101828) (lf 131407411994799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356211743) (lf 16912466044) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865737)) (node (node (lf 117108257235091) (lf 14093884496544365527102) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 119856968712216) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443753096) (lf 55531981545509)) (node (node (lf 123708011454623) (lf 3408201) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184553) (lf 116561118134336) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 136904835899561))) (node (node (node (lf 9961593105864873607174) (lf 132507124760752) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826474012186542088) (lf 1187973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 136903761928345)) (node (node (lf 3691192343) (lf 8389402689) (lf 3691192343) (lf 3691192343)) (node (lf 11879702695) (lf 16107044871) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 6510338127)) (node (node (lf 6241361941) (lf 3375401) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 123156577386536) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (node (lf 103916399583387) (lf 131954818023496) (lf 103916399583387) (lf 103916399583387)) (lf 679955) (lf 7449960491)))) (node (node (node (node (lf 1597603) (lf 7584129101) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3424613) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810909) (lf 14630764634) (lf 68723570810909) (lf 68723570810909)) (lf 118761551593620)) (node (node (lf 1204243) (lf 16711884985) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 15033475168) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 999920078253801626)) (node (node (lf 84628054252200188107194376) (lf 3211529) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 13422362641) (lf 106114751766697) (lf 106114751766697)) (lf 1035941177416278150) (lf 123710025212121)) (node (node (lf 4228112411) (lf 3522869) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 138550545711156) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 66528037642343))) (node (node (node (lf 1122439) (lf 69826438324303) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 3342703) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100905971885) (lf 136354877866086) (lf 139100905971885) (lf 139100905971885)) (lf 5973385289)) (node (node (lf 29138736029715) (lf 1024061) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 1105937) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 32437673631771) (lf 3178773) (lf 32437673631771) (lf 32437673631771)) (node (lf 92484965266054652776169490) (lf 16644186232) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 8191210140627843104918) (lf 3277119) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 109963645616186) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 128108608659657))) (node (node (node (lf 9887797121271134814212) (lf 1076488969238724782) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 3219847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 53332287234073)) (node (node (lf 99516339658901) (lf 8523849793) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 14227767303) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 139103322218653)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 128653061865496) (lf 101167217803412) (lf 101167217803412)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 123708011454617) (lf 3162443) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405433594024) (lf 126456722931776) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178579145) (lf 132506789159081))) (node (node (node (lf 1302663) (lf 1007699) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 11275378728) (lf 128104447402149) (lf 128104447402149)) (lf 864796144299262110) (lf 1117012018828214424)) (node (node (lf 84022336846697872777953286) (lf 7584096321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 16912449543) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 8523604059)) (node (node (lf 10537361557) (lf 3522857) (lf 10537361557) (lf 10537361557)) (node (lf 12416639127) (lf 131952670539816) (lf 12416639127) (lf 12416639127)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 119860995244116) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369477) (lf 58830516477995))))) (node (node (node (node (node (lf 548883) (lf 130857655943338) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3440987) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (lf 51132995510293)) (node (node (lf 1695919) (lf 1666398938913718322) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 12482723845) (lf 101716705222793) (lf 101716705222793)) (lf 35738356260897) (lf 104576584825608357357961242)) (node (node (lf 711652314142883974) (lf 3227907) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 10201735192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 8523603999)) (node (node (lf 14832378013) (lf 3457327) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 102266661453876) (lf 855785096552431766) (lf 855785096552431766)) (lf 663629) (lf 15638257831))) (node (node (node (lf 303109) (lf 13429788193594112835628) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3408231) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472891) (lf 136354475212896) (lf 139101174472891) (lf 139101174472891)) (lf 5973270551)) (node (node (lf 1812127763) (lf 8389615707) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118368) (lf 68725987057755)) (node (node (lf 101715631349909) (lf 3244301) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 14630920282) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933166948361) (lf 123710025113761)) (node (node (lf 86441664369572614550798358) (lf 3506487) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119913) (lf 116560447045686) (lf 66524279119913) (lf 66524279119913)) (lf 6375989323) (lf 57731273269289))) (node (node (node (lf 40134926082057) (lf 110621361578709332567638062) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3473779) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401632412) (lf 138554169589866) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6510288921)) (node (node (lf 46731190542357) (lf 16980345020) (lf 46731190542357) (lf 46731190542357)) (node (lf 401453) (lf 11275395112) (lf 401453) (lf 401453)) (lf 111063963566275) (lf 139103322218715)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 92369177608216) (lf 31339638464533) (lf 31339638464533)) (lf 119311039013001) (lf 6913024067)) (node (node (lf 87045020344130017658339344) (lf 3457347) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703145) (lf 126456320278586) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297862) (lf 136904835915977))) (node (node (node (lf 1679517) (lf 132507192074449) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 3441023) (lf 22542605918217) (lf 22542605918217)) (lf 96114251527134608856825886) (lf 123709622493337)) (node (node (lf 7822122132367603810436) (lf 8523751489) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 15033491552) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 9298167940976811344028)) (node (node (lf 2214830107) (lf 3522851) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930775) (lf 98967321215016) (lf 34638441930775) (lf 34638441930775)) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 8265006124671490523280) (lf 3178833) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 94905178124558541550665770) (lf 12885934144) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8855446076609906966672) (lf 9150634525732254580904)))) (node (node (node (node (lf 1335429) (lf 8389533803) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (lf 12544200348022960848916)) (node (node (lf 270353) (lf 16644882614) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 13422362629) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 12080783412) (lf 62126769446953) (lf 62126769446953)) (lf 6912860231) (lf 123160269275294)) (node (node (lf 8117414157133615939732) (lf 3309873) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 119858847760436) (lf 31339772813337) (lf 31339772813337)) (lf 14027432139) (lf 15503777959))) (node (node (node (lf 1351813) (lf 69826572574827) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3539303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021037) (lf 128658162139236) (lf 139100906021037) (lf 139100906021037)) (lf 1540282755513466950)) (node (node (lf 5570256915) (lf 8523833403) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 16643981317) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 51133398294557)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 15302008932) (lf 3557187619) (lf 3557187619)) (lf 99135754491495030974873608) (lf 123709622460577)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023577) (lf 126456051843126) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 66527500738601))) (node (node (node (lf 110512261243017) (lf 132507192058063) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 3375481) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 16107159664) (lf 35738356244535) (lf 35738356244535)) (lf 53332287332425)) (node (node (lf 83418980732527781374738436) (lf 8523735135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 12214919222) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 120407194837147) (lf 3522841) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 105563317338136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614280873) (lf 138550948364346) (lf 136901614280873) (lf 136901614280873)) (lf 101553901350691461298487312) (lf 132506789388489))) (node (node (node (lf 385041) (lf 132507124957392) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405471) (lf 136904298930377)) (node (node (lf 1677910035) (lf 8389599297) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 15436144742) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 1826911)) (node (node (lf 4093911069) (lf 3162407) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 109962437656616) (lf 34638307581975) (lf 34638307581975)) (lf 129207314784459) (lf 61029942616103)) (node (node (lf 6644080675) (lf 3424597) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124557991190806554) (lf 125357748158536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933395) (lf 7449960547)))) (node (node (node (node (lf 1597575) (lf 8389484621) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (lf 121510330671253)) (node (node (lf 1319057) (lf 1693419987324829752) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 122060556427466)) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 12483436602) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 6510338141)) (node (node (lf 4228128799) (lf 3424565) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023607) (lf 128654940913716) (lf 66524816023607) (lf 66524816023607)) (lf 14832771277) (lf 66527500755045))) (node (node (node (lf 188423) (lf 69826438324327) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3342701) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472885) (lf 15301853284) (lf 139101174472885) (lf 139101174472885)) (lf 1540282755110715414)) (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 1032197) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 16107044881) (lf 3691405331) (lf 3691405331)) (lf 114912455614661) (lf 1013431976714698912)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (lf 14966989007) (lf 66527500509225))) (node (node (node (lf 237585) (lf 1080995317913796814) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956087) (lf 48933972287513)) (node (node (lf 99516339626131) (lf 8523849849) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 12886007872) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 139103322218709)) (node (node (lf 102815008776339) (lf 3440925) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 1663051) (lf 7047258181)) (node (node (lf 106113677893785) (lf 3457353) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595529) (lf 128108474212521))) (node (node (node (lf 1302673) (lf 1085498367650955440) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582280) (lf 10200743941) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 1117015867454554312)) (node (node (lf 2080563219) (lf 8121098337) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 16107233392) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 8523620447)) (node (node (lf 6241624093) (lf 3408169) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835849238) (lf 125355600674856) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314768067) (lf 56631493189671)) (node (node (lf 87650737709102135901454371) (lf 3359063) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 6107586627) (lf 7181459531)))) (node (node (node (node (lf 873787397950718084) (lf 7584129069) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3457381) (lf 125906229436579) (lf 125906229436579)) (node (lf 95509714830349899919622172) (lf 125359358771296) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 120960574849172)) (node (node (lf 1543675923) (lf 136904835801273) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 15301640197) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 120960977551514)) (node (node (lf 88520954929301) (lf 3227913) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 13422960712) (lf 132503030833321) (lf 132503030833321)) (lf 1035941177349128326) (lf 123710025212113)) (node (node (lf 6375596059) (lf 3359031) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542185) (lf 12080627764) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 62129454243913))) (node (node (node (lf 1237127) (lf 69826438324271) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3482023) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100905971869) (lf 138553901154406) (lf 139100905971869) (lf 139100905971869)) (lf 8120901717)) (node (node (lf 46730922074131) (lf 8389369917) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 105181121531399715726917660)) (node (node (lf 32437539397651) (lf 3195157) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 16912449553) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 1318945) (lf 3309887) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 116560715481146) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 128108608659625))) (node (node (node (lf 1286289) (lf 1974385) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 3416479) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705583) (lf 66526963769369)) (node (node (lf 117108525703317) (lf 8523817073) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 97926681115943859833552900) (lf 139103053717709)) (node (node (lf 837756402579759250) (lf 3244321) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 131951596797976) (lf 103366241058964) (lf 103366241058964)) (lf 12175256455500821782594) (lf 13134550210374361710628)) (node (node (lf 7084274890716363292816) (lf 3195211) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150418326558640242840) (lf 128655746220096) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353741) (lf 136904835670185))) (node (node (node (lf 1433735) (lf 1007667) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 12080021509) (lf 128104447402121) (lf 128104447402121)) (lf 864796144030826654) (lf 1117015867454455960)) (node (node (lf 87421443301523) (lf 3162371) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 16912539772) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 6376087583)) (node (node (lf 12684861595) (lf 3162411) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 136350717116456) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 93469629776035) (lf 3490135) (lf 93469629776035) (lf 93469629776035)) (node (lf 103366643761306) (lf 123159530176596) (lf 103366643761306) (lf 103366643761306)) (lf 48933972369429) (lf 109412288176132714901618730))))) (node (node (node (node (node (lf 548899) (lf 15772237994) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (lf 12544200349672429731908)) (node (node (lf 927837191354318982) (lf 2040039) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 12483338298) (lf 128104984289417) (lf 128104984289417)) (lf 4362592317) (lf 104576584825608357357895706)) (node (node (lf 819738705199775878) (lf 3260675) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1450033) (lf 11274616849) (lf 1450033) (lf 1450033)) (lf 6912811079) (lf 105785658228184424664121374)) (node (node (lf 12684861589) (lf 3178801) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (lf 6241755205) (lf 128108608413863))) (node (node (node (lf 565253) (lf 13429788193593710182444) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3424615) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 138553498501216) (lf 103916399665325) (lf 103916399665325)) (lf 6376022087)) (node (node (lf 3422740499) (lf 8389615675) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305052832) (lf 53332555816989)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 15033171985) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 57729259970569) (lf 123709890961617)) (node (node (lf 10805829787) (lf 3522871) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 119858981978166) (lf 66524279119897) (lf 66524279119897)) (lf 7449731147) (lf 66528037642341))) (node (node (node (lf 79790579942186610048679940) (lf 132507192090855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 3506547) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298010295745849426076) (lf 15704506474) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120901705)) (node (node (lf 46732801155093) (lf 16980345020) (lf 46732801155093) (lf 46732801155093)) (node (lf 368677) (lf 12080021511) (lf 368677) (lf 368677)) (lf 1613893) (lf 123709890977949)) (node (node (lf 10404368998033204142098) (lf 3375385) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107132035209) (lf 6913024035)) (node (node (lf 87046200935750735069642768) (lf 3490115) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288703129) (lf 128655343566906) (lf 106115288703129) (lf 106115288703129)) (lf 1712209) (lf 136904835915945))) (node (node (node (lf 1679533) (lf 132507192074417) (lf 1679533) (lf 1679533)) (node (lf 31338833174537) (lf 3473791) (lf 31338833174537) (lf 31338833174537)) (lf 96114251527134608588390430) (lf 136903762026697)) (node (node (lf 7822230220957683957892) (lf 8523620417) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 15301640199) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 9298167940976811278492)) (node (node (lf 1946378261) (lf 3178789) (lf 1946378261) (lf 1946378261)) (node (lf 31339772698647) (lf 100066832859176) (lf 31339772698647) (lf 31339772698647)) (lf 129206509478091) (lf 15369535652)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665754) (lf 116561655005256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 696403) (lf 9150666052579047833768)))) (node (node (node (node (lf 1597573) (lf 8389484645) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3318163) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 12544200349672429617172)) (node (node (lf 401425) (lf 2039929) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 13422862408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421873) (lf 122610379350171)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 12214255633) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 98531217785703672605851654) (lf 122610177917086)) (node (node (lf 1302559) (lf 3195187) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 123157382692916) (lf 66524279136309) (lf 66524279136309)) (lf 13758980293) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 69826572574823) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3391851) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021021) (lf 131956697071716) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755513466902)) (node (node (lf 82814444134824463330082835) (lf 8255266907) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 16644087928) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 15435874321) (lf 3557187603) (lf 3557187603)) (lf 99135754527523827993837576) (lf 1013431976714764496)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 128655075131446) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 57731139051561))) (node (node (node (lf 6198790635083801870468) (lf 132507192058031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 3408249) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769429)) (node (node (lf 86321931657363) (lf 8523735103) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 12482723847) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 109961363914776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262138234951729288) (lf 6778806341)) (node (node (lf 106113677910169) (lf 3342663) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280857) (lf 12483280954) (lf 136901614280857) (lf 136901614280857)) (lf 114912858317001) (lf 132506789388457))) (node (node (node (lf 647185) (lf 132507124957360) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 1187845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 8389533793) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122169894) (lf 15704342535) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377215173) (lf 6510338139)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835947558) (lf 116559507521576) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416439491) (lf 57731273252903)) (node (node (lf 2886000675) (lf 3473749) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 126457259802696) (lf 105016045559979) (lf 105016045559979)) (lf 745555) (lf 8255299691)))) (node (node (node (node (lf 1335443) (lf 8389484589) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3375461) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (lf 120960776315076)) (node (node (lf 1450129) (lf 16712016089) (lf 1450129) (lf 1450129)) (node (lf 58827026571307) (lf 14630821978) (lf 58827026571307) (lf 58827026571307)) (lf 106115691323553) (lf 999920078253801626)) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 12885426193) (lf 132503030849705) (lf 132503030849705)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3473717) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 131953475846196) (lf 31339772715033) (lf 31339772715033)) (lf 14832738501) (lf 57731273498697))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 3211631) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472877) (lf 128658296356966) (lf 139101174472877) (lf 139101174472877)) (lf 1777753)) (node (node (lf 84672462880915) (lf 1024123) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 1089662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 16107315312) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 1013431976446263456)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974297) (lf 12214845494) (lf 101717107974297) (lf 101717107974297)) (lf 16040730831) (lf 132506789404901))) (node (node (node (lf 368657) (lf 1080995317913796782) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3539321) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 66526426865689)) (node (node (lf 117108525670547) (lf 8523849841) (lf 117108525670547) (lf 117108525670547)) (node (lf 846773498580123812) (lf 13422362631) (lf 846773498580123812) (lf 846773498580123812)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 120407194820755) (lf 3522847) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 58829979623499) (lf 7047258149)) (node (node (lf 123705863938201) (lf 3490121) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614182553) (lf 123158187999296) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 136905372803273))) (node (node (node (lf 1433745) (lf 132506722107568) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678565896) (lf 10201636888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 864796144299327662) (lf 1008925627771322520)) (node (node (lf 3691175955) (lf 8121098305) (lf 3691175955) (lf 3691175955)) (node (lf 16040468655) (lf 16643981319) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 6510338079)) (node (node (lf 85837127663781805736280084) (lf 3457321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579116744491030) (lf 126455112319016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 981897982156300482) (lf 13208364209916567371846)) (node (node (lf 11208532131) (lf 3408215) (lf 11208532131) (lf 11208532131)) (node (lf 104466222637226) (lf 138551887888456) (lf 104466222637226) (lf 104466222637226)) (lf 6107586579) (lf 7181459499)))) (node (node (node (node (lf 1089541) (lf 8389435469) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187765) (lf 126458870415456) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 136904768684216) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 15301910628) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 122060489179290)) (node (node (lf 119307280507029) (lf 3326217) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 14227767313) (lf 132504104607917) (lf 132504104607917)) (lf 1646665) (lf 123710025212065)) (node (node (lf 4228112407) (lf 3408183) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542169) (lf 102266795671606) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 62129454243881))) (node (node (node (lf 1368199) (lf 69826438291535) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3359091) (lf 56628540203047) (lf 56628540203047)) (node (lf 7084401006900703232156) (lf 15436071014) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973385241)) (node (node (lf 29139004465171) (lf 8389369917) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 105181121531399715324264476)) (node (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 16912621692) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107875993) (lf 119859250413626) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 136905372803303))) (node (node (node (lf 1679505) (lf 7584211025) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 3359103) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 66526426767385)) (node (node (lf 117110136316053) (lf 8523817057) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 14630469639) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 981871590655615122) (lf 3277089) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 136349643374616) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 8264866511433774596240) (lf 3244363) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433495704) (lf 131954281152576) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353737) (lf 9150666052579048063176))) (node (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 12080685108) (lf 101716705222821) (lf 101716705222821)) (lf 860289795624386718) (lf 1794139)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 1032199) (lf 12819226791) (lf 12819226791)) (lf 4899528771) (lf 69825364451407)) (node (node (lf 14832345243) (lf 3195179) (lf 14832345243) (lf 14832345243)) (node (lf 12819292327) (lf 138549740404776) (lf 12819292327) (lf 12819292327)) (lf 630859) (lf 13208364209366475784230)) (node (node (lf 1351717) (lf 3539287) (lf 1351717) (lf 1351717)) (node (lf 104466155389082) (lf 125358553464916) (lf 104466155389082) (lf 104466155389082)) (lf 51132995625029) (lf 131407411765419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130857655943338) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3539291) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429731860)) (node (node (lf 1187857) (lf 2039991) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 12885426181) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356162593) (lf 104576584816600607743361050)) (node (node (lf 819742003801809030) (lf 3293443) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 26941189365801) (lf 11275477032) (lf 26941189365801) (lf 26941189365801)) (lf 56630151012419) (lf 123710025195727)) (node (node (lf 14832345237) (lf 3211569) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (lf 630853) (lf 16040911015))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3457383) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665309) (lf 15033417824) (lf 103916399665309) (lf 103916399665309)) (lf 6376022039)) (node (node (lf 5570224147) (lf 8523833451) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 16107044869) (lf 129204227498147) (lf 129204227498147)) (lf 869299194036617376) (lf 51133398294605)) (node (node (lf 101715094446217) (lf 3293453) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 15033573472) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877828) (lf 123709890961569)) (node (node (lf 10805829783) (lf 3178809) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 123157516910646) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 62129454227529))) (node (node (node (lf 79791760533807327459983364) (lf 132507192090831) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3539315) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298023808193998979228) (lf 136355548954736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 5973286937)) (node (node (lf 46732801187861) (lf 16980345020) (lf 46732801187861) (lf 46732801187861)) (node (lf 499757) (lf 12080701492) (lf 499757) (lf 499757)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 87421711769747) (lf 3408153) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782356) (lf 100065759117336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 87046201075363972919820304) (lf 3195205) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184565) (lf 131953878499386) (lf 136902151184565) (lf 136902151184565)) (lf 53331750412361) (lf 128108608430249))) (node (node (node (lf 918828892453732484) (lf 132507191877809) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833158153) (lf 3506559) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405495) (lf 119311307448473)) (node (node (lf 7822230220957885309060) (lf 8389599345) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 15301927012) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 9298154428528259072156)) (node (node (lf 4093878299) (lf 3227941) (lf 4093878299) (lf 4093878299)) (node (lf 34638307680279) (lf 102265856147496) (lf 34638307680279) (lf 34638307680279)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 2617548835) (lf 3375445) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550600218) (lf 119860189937736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107603027) (lf 9150666052578913616040)))) (node (node (node (node (lf 1204359) (lf 7181475917) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3342687) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237829)) (node (node (lf 663569) (lf 8121032793) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 14227767301) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 84626873552489231146975240) (lf 3482023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 12215001142) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 1843297)) (node (node (lf 2214846491) (lf 3375413) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558569) (lf 125356405981236) (lf 35737953558569) (lf 35737953558569)) (lf 14832738507) (lf 1908841))) (node (node (node (lf 1105927) (lf 62129856897103) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 136354743648356) (lf 106115557138605) (lf 106115557138605)) (lf 1540279456575832086)) (node (node (lf 10134659219) (lf 8255266875) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 16912449541) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 15436226662) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485877768) (lf 8302034753247350751392)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 94300641436780481776779288) (lf 131953610063926) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027448523) (lf 66528037642281))) (node (node (node (lf 7379382255801213173892) (lf 131407411994831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823350956091) (lf 16644030584) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332377)) (node (node (lf 99516071190675) (lf 8523604031) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 116558433779736) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443769480) (lf 6778806309)) (node (node (lf 123705863954585) (lf 3375433) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288604825) (lf 109964048269376) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595533) (lf 136904835899593))) (node (node (node (lf 647199) (lf 1085498367650955440) (lf 647199) (lf 647199)) (node (lf 89464347790445215167578120) (lf 1089553) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372703) (lf 136904298930329)) (node (node (lf 2080579607) (lf 8389533761) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 15704580202) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 4093878293) (lf 3309863) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947542) (lf 119858042454056) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 3422871587) (lf 3490133) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 128656283091016) (lf 105016045559963) (lf 105016045559963)) (lf 680003) (lf 7449960523)))) (node (node (node (node (lf 1597587) (lf 8389533797) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3391845) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (lf 120960776315028)) (node (node (lf 1712273) (lf 16712016057) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 15033171973) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 122060556427418)) (node (node (lf 84628054252200188107210760) (lf 3178761) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 12886089792) (lf 132504104607919) (lf 132504104607919)) (lf 1035937878814244998) (lf 106389051217826615441096736)) (node (node (lf 2080595991) (lf 3506485) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (lf 990906280989769924) (lf 57731273498665))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3285391) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472861) (lf 131956831289446) (lf 139101174472861) (lf 139101174472861)) (lf 6510288981)) (node (node (lf 1220629) (lf 1024093) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 1187847) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 68725718556749)) (node (node (lf 1269787) (lf 3490067) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 16643981329) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 1013430876934635680)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 105565599039546) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 136904835916005))) (node (node (node (lf 630801) (lf 1080995317645164718) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3187075) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 66526963769417)) (node (node (lf 117110136283283) (lf 8523849825) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 13422878792) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 139103322218701)) (node (node (lf 120409073901723) (lf 3178785) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 126454038577176) (lf 103366442524820) (lf 103366442524820)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 123708011454621) (lf 3539273) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084382990303170461848) (lf 125357211287616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085556937) (lf 136905372803241))) (node (node (node (lf 1695889) (lf 1007715) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 11274616837) (lf 97318121824421) (lf 97318121824421)) (lf 864796144299327646) (lf 1117015867454554264)) (node (node (lf 3691241495) (lf 8120967233) (lf 3691241495) (lf 3691241495)) (node (lf 11745452199) (lf 16644104312) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 6376087631)) (node (node (lf 10805813403) (lf 3506473) (lf 10805813403) (lf 10805813403)) (node (lf 12819308727) (lf 128654135607336) (lf 12819308727) (lf 12819308727)) (lf 1053955576194228418) (lf 13208364209916567371814)) (node (node (lf 11476967587) (lf 3424599) (lf 11476967587) (lf 11476967587)) (node (lf 104466222637210) (lf 13422805064) (lf 104466222637210) (lf 104466222637210)) (lf 1744981) (lf 7181262891)))) (node (node (node (node (lf 73733) (lf 8389435437) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3539301) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187757) (lf 128657893703776) (lf 106115557187757) (lf 106115557187757)) (lf 6376071239)) (node (node (lf 3422724115) (lf 8523849851) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 1810525)) (node (node (lf 119307817394327) (lf 3178765) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 14228267092) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 123710025179345)) (node (node (lf 6375596055) (lf 3424567) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023605) (lf 105565330604086) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 66527500755017))) (node (node (node (lf 1630343) (lf 69826438291503) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3391859) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808194401697964) (lf 131957099724906) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6510288969)) (node (node (lf 46732801122323) (lf 2072796) (lf 46732801122323) (lf 46732801122323)) (node (lf 368683) (lf 10201653272) (lf 368683) (lf 368683)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 1032209) (lf 31339638579221) (lf 31339638579221)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 35736342732825) (lf 3408193) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 123157785346106) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 132506789404873))) (node (node (node (lf 1679493) (lf 7584210993) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 123709622493385)) (node (node (lf 117110136348821) (lf 8523817025) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 9298167940976811344076)) (node (node (lf 981886983952629915) (lf 3391779) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (lf 12175328519692063703115) (lf 15571132612)) (node (node (lf 8265006124671624773776) (lf 3342667) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 9150666052579048063144))) (node (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 12214255621) (lf 97318121808009) (lf 97318121808009)) (lf 1581121) (lf 51133398278171)) (node (node (lf 100615985504407) (lf 3195139) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 1106046) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 10805813397) (lf 3244331) (lf 10805813397) (lf 10805813397)) (node (lf 12819292311) (lf 11275321384) (lf 12819292311) (lf 12819292311)) (lf 5436448837) (lf 16040927463)) (node (node (lf 29139809902627) (lf 3359067) (lf 29139809902627) (lf 29139809902627)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 46734814781461) (lf 15973834954))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a1c53b8885153e2acc11c84531a6d360e31a86691b05362e422886a9aeb1f4454d4d5f9b6235d26acc023003e08e43d1827093ef293c4fb4d5399e629cc1e68023003e354c6af878f1ab2221c4428ccd14fe2a7c5478d5113d227b4486890f12e6286c6818a9b0fa229dc11c82709ab333cc53983cd1abe19a4338866f151e2a2c6ac8a969abf227444286690ce219bc54f8ab3151e2a2c54b85050bca357c3798d61993218aa6aeca5f13e535666a889e9121a35646c54d5b99e629cc1e68d5b11ca2a5c3378ccd151e35444f6890f143636c46b04d5b913a19bc6ad8ab29aa718d41e6889d110e22146668a7f153e2a3c31c8a8b0fb635746a94ccd94da007406e8ccd06ae0b4c1ac4db3861609d26c6cccf1429354e3c787cf0f8636346a94db18f1e1ef43e48d9b9b662a7a6c6ca9f1b362a6a679cd8d155633cc1d28a7b1b622aca6d9cd03153533ce6c68aab19e6008c0108ab31b6e29ec46e88d3155e36cc5478d5113de24444cb8d4e9b7324c451b89b89b6f36345598aab1b6323744698a971b622aba6dac5c50e6536ce5578cf1152d36c6536801d117e1b5c36c80671b5f10e44604dad8a0a1dd26d5c4231b531b0c4624da7844234a26d2c3c31a5924d620e8354921701c448589349b4710341f24da19442297c4e74d5f804a0084306869f0d6622fc5574d5993a225cc0128023003e1e3c6af82710a6229dc2e48d589b3f0c9c1a44d9d8852231a6cdcd7f1a0536660ac83fc92f3108c4614913922625e26cbc98f0691365650a875a9b27346c6644d9180ce13bc3b24d03804a008c6814d8f88ce0fda6c6c0f11b17221c53f4cf799ee28a26c4c7390ee9361e2828d858e721de26c1cd51151d36064068a9a99e703c453f864919e535fe50b89729afb0bf40424d7b8dfa20e44684d79936a106a6a9c023003e1e3c3ed8d529aef296c4c84d5f804a007c3c78d5f0a6235d62e48aa69ae71e7c4494d718bba1f6418f88729adf17743ec88749adb274450bca5b142d35ae21988c89ad331f44b84d67942625226b2c8330ef9358e2748614929b295c4a64d6191c62a9a6afc7bd0fae2a7c6aec23914ed356e4728a969ab31f5c5534d57863e175443a4d5588520fda6a9c27114ed354601280211a91353e1a68d4d87fe23026a5c4ef00cd35262f2860892eb243c4ba4d479106263c52f8a3c9a8b108c1fb4d43884623026a0c4e30c2934fe48989f09a7b0c7c2524d3b8db622fa69cc41d094534de0118021064e0d241b68d3598fa263a699c90d144534c618f84a699bf337c1384d2f88522302696c31f095134ae35f86969333244c4cc4d298f9a1d82693c3d1063e0a3a692c43500cd348e2ee88749a43182468fc91113dd34763ad8d1b8c12346650d8a3b13d9345e1a48d1593de344e50989969a232744687ca5b13d1343665589949a1708843b04d0994be2972683cccf1495330e66188929a0b140c3ba4d038e721d6a680c9d3147629424b6ca4912d933fe1f189ab922a26aa67ec6d3118933ee01180210691337e66f897499f3294c67bc52d19eb24444ea4cf3910e2aaa678c6d3117d33be285862b0b561dd2676c8d113ee33ae5278a62939729244e54ce98e82220a673c5ed0dee142c3154ce587623362671c69f0d0133864e98cdf921e29444494cdd922a292c4494cdb9982264266cc4330951335e21988c099ab0ca4206834499a70c9c1c4823906921de4668c98f199f297c5104ccd8c2e18641ab8189199716540334cc989a61d6a663c58f100933161588806996b297c4b84c8f8d320fbc461492d996a24b460f88a1191d330e50b8cc194b6293265fc0f701ea31d265ecb53018a2e3265dc36d0eee32e64d08cb79476289a65ac92d183e228461288ad18161b345938a990d9e019c64bc42b1181325605b8606925b32c4612892d192e0aa45938a99192a10b40338cb38b1e22fa64acc951963227c6134caf87ee06dc34b4cad82b21a5a655c90f143532a61048b70994f03c41b74ca5870a328e11c836c993f2d4c3388be8993718b43038c99993e27ca64bc92d055e0aa45938ae31532325c613889f11523094605815702a2021403387ff0d9a17043494c97993624b41548c97164e2a6434d8c27113e309464c86cf00cd326e64d8c26994324344c88346993f24544f34c9d8eca1d7c3e882249903001c1058c80993724b41f882a9164e2a6444f88a9184a302c216806719331b3434d4c938d9a019a496cc27192620141fd889f184a10b44964c93992605ec613892d1009325e60588a3192b23046124c9387ea20040d78b2715c60c040428c918b762012647c8bf184924b65938a99113e22a46128c0b085615ac0334921925a240602c89011241323641487769917202460f4c8991f6001a643c573100932160638c83800e320602c88fb14ae247a63fc00713c6295c47d4c7d94be266a63dc92b14ae278a63cca210ee931de20e83f698eb08ec11e8c73800e01c447f8a59125931c6496807098df205c6104c6d947a297c5254c6b897e1ffa634c1fd0ec9319e06b861898cb084c1ac4c6389da1d7a630c0dd0c31317e1cf8b9e98bb2ffc3cc8c0298b719043228be898b3315c5cf839f1701315e1c683931709315662a8c2f18721e446234c5598aa30a43cc8c2c98ab1e4c3d28c3698a7314c31d864117f5314e60286371845) (ReplayFast.packedGroup 6 0x397606b835a87b30f6406e83dc9cb7131430c4e5984121d6a72bc7bd10e939563e488749ca71edc42b4e518c0a393e66789e69c9b03141a44e4b84721dda699c23911061ddc6998a3e9c93298c4cfca4f133d39165318e43949e2892720c209068a34346644e3d869218043ad4de1812e0254449878f11b637826f1c655018a378c4494ce5812a024c672491180ee01cc5a0870b0e1a1c643618911167a234c59c4e37965624545974d3f93f6326e50989a2957727d452d8a3e922b179428284d30c563264302490d8c76179404a80931496293448a890d13e627a471a8e25161e031458583b109522d042198a7191a62cf2488cb1f0122326c049891102662c0c31e85e50dd61a7c04a809300ee01d40398887161e2d04385870d1c6a1b0c4f98b3d122a279c71280c51c6e2c2c46c8b17094e107423e491199362c7c375869f012e024c04880771576016c53883851c7a2c2c7208b03025a0f041ea83d3016e03945878b07162e005c1938911110a2cbc28d8b410472153c2298b1b06da18e44d28d3f1c49244658f8097012201dc55d805d14e2390c59584f704120d244cb891113de389431c8b1b0f86146c2a44e438bca1f3c3db8b1b165e18e42828d619ac23892720ce3d1616179431e8e1d818a38944f3891513e6387271fc209069938f61c285e5110e0f341e583c7161e2c0c5838b1701e218f431689fb1222268c4428b2f168208e422983729c3313ec2a44de79a9a0d1a64dc0e9163e1794375869f012e024c0488de71616326c59c863b0c5a38f44f980b7018a245458189e7149604d43028385098a224c3c7855116361ecc58383cf1c322c5a64dcb1f0d3e1bac6f38b0b01d2179471f8b030c7a031464d4e3f9616024c048805b14e238fc07e83c101ca04d271fc0e9163e179404b8093012201cc55d805d14e22c3c0848327002e02bc09a838507aa2c1c71f89a3122227ec31686330c7213ec58d854f0f9e13dc2a44e3f86e208e44428b2e9bcf024c0488073157638fc6f38b39110e041c1e681349bcf03a42f28097012602440398abb0c7618b44f9891513ce292c30284c51bce041c09a83850792390a6f3c4c50c76390400b80fd160639146f38b1b09a62cac1ac8221160e391e1d68e389bcf025c0488077157615442a4878f0a36379c4494e45812e02441c283b31c87224c583878f0f66154458d4e41812602440398abb020604241da81349c7f03a40398abb016e02bc0848887167218ec71ec5e5193538ee6ae8a4a9c731ecc4494e37816e03141ab8b0a9c6b03c43164a5d93f629744494e3393ce03c448a89f30c5938ae71583469c63134c3024e1d9c3a18b2717c5e50c0938b641387749c5735744c74e2987762c3a713c3ff118d38962f286069c471e4c636c88318da224a710c5770d39387e41987749c3b03c44438b0e9c3714143bc4e1991be2d0270bc44908b212942118b129c2b20cc3bb4e13876212a2708c5ef11f9383e0788e0d88960dba705c69f117d382611c87789c0f17a42f58c829c0b045c701c99b14be2512700c6c9117d37fe317851f022937f60df80c1022523fe52c88fe924324840384dfb81e20dc26fcc32706dd37de3fd857d0ab537d606083469a9303146a44df391a62d0248fc91f00b137c637587329bdf025c04a88749bdb1bac4684deb8bca37a606286069bcf1f1c1d68b06991311241fa48fd91fa32226f2c5050c55378e5298d1f0c0d378643a8b349bbf03141a34ddd852e0a6c3418681027a05042ac85551905276652b89d8888312fc2c684f6887f1104030843e9a77230469d8d249bb71ce439d8c39108a31026ecc5db10e9375e1db824d051d349621b8d249bab16443af4dd19ba2374e36b88be9ba322fc46086d91a49373e65985749b9b16542784dcb8b2a13da6e4cb3511c22d026e3c78f005600b454687ad0ec62a726e2c8bf118210d46494dc38742370602181189b7f36f45f687ad16e936f63ca879716d5324e3678c929b7716ec2d788729b6f0f3c0ec81329b3719b439a4d8388660d5a660ccc1112534b60ec8d2c9b030374331812e9aeb0c7c3e088749abf0c7c2504d5b90ea34de17a886a99ef08543b049d39476274a666cd81154529de6878a4c94bb24445294a1b85a6019a310caab0c4234dc4438a7f156622ac44f8a83155e34bc53d83871a862a1a310caab0c4234da487ccf70ee91dbe687860c8c430e146c1878f110e221453f8a9f06ca0d8c1b0862114f60e2453b87d10fb6366c54d46219566221454f8cf314e6357c3c780e914da29a40128021003a333454785e50ede2a5c31086091ab627b4543890f03b2286c0998d591a0635d402846218c72188454587d51ab22a9c50a882d122a2974468476f8bca009401086370de618244f3891513e628f452e862b11061dbc4684d5f8f1e009400f86350cd219c43378a8f15162a5c6af8d509b070e146798a73110a227454f8ab30c6a19a4338866f1b062a3c5458a9713ce179428286f3122a27cc3154d9b95161ce42828d031b1a1de26acc78f0f9e1f0c6cd4d379a6e2aaa6a9c91514421de269bcd5314f633cc5398023004234dc443888514fe2a7c1938349132226544cb890d121e24444b98a1b13de360c44e878f1a062a6c3e787d11516356453b4d5f93d227b4486890f13a2286c6af85309a6f0f041e983d514fe)) (q (ReplayFast.packedGroup 6 0x128c1fb81771d313aa644e866b181223845fd4ea383fa1d9a749c9490fa62c7c54884a10842107c74c499b9d362e8c4a48eb317120c9c3e98b1f1522012c7678c051d260e344498a4d14b626444cd83191d3210840e984a2944f02dc1a3499b89423adc14849499d362e8c5fe8a27169e03c47588c050c920e644498a4d1496294c52d8a5f142626444cd89491d523a8a75fc6d91185271e52c89c69d473a6c5d184a1094e0ffc20e81bb17123b0c19383451d460dc2758ca2717fa3a6c56d8b1f152222143ed889d0cd63aa425084a7083a108420f8ead03ba0ff403f8ecb1d620a22513cbfd144e3aa618f8ebf18053a4e0258a9118a63a4c7544a279d9e30140258bfd1d362e8c23f83df163a2b6425084a707fe10740ec8b89064e314c1c68a2711253b3e3ed8eaf8ce22272751c1fd1d5d3a4e33681d9026a3a8c2514a27949a29445258a5b1476297c4c88a2713360d140fe8291050e1f1c3ec822f17fe300c1b88e9306da1ce407b882f0eed3b36058817901c93b2e0fb822a9d93012c0954ec7864e0a4414781fd045e0d1469a83709d8b03c45a74ec38082012c5a780f10732045a751c0af1d4536e616583f490632034600482f905e20c40388db908c53b062ec88749d7f205c75ecd43180d3aee75683f698f731ec0384eb985620fd275bc3ff03fa0d1275ac4e10ebd3ace11089349d6307e412e4eaf845e0a1a74dc3b7110e301474d8c089d5b06940bb81dc9d5707440ab81b89d53301431a8c530c922d3c0258db69d3f3a7c3ba4ea7863e21b2752c80b18013a566018e95180d3a8e20e842101c93a862f68bf89d3f21f43174e9d8bba21ca74dc8db11a6300c603831f0846128274cc0671d2f13ac3af4e95902e2ff2749c739105a1dda748c817180511de197845907c911d623b807f08e93a3e07886470c5d1b7636e86db00cd1b6636b86d900cd3a36031806508793a2e31b8e2e9d130d641aa818501c53a1e01687629d0b0e3c197844b06d93a0e51f888299771d0465d490f8086243a6b6cd6d0a5927a611c89e90ee935f601e8d7c9d0300a401686189c63192c2f38e309cff082473ec4d31a3139ee3e487669cf30b4421e4e7785e621b273ac329064e2e7272cc7390e7630d26bfcd7f04e124ae52b892a9cab12fc2bb4abb91062aec3154e37805200b430d4def80e203e44988a371285372619483449a331814688cd190eb5336658b862a944308e41c4877b13d332e41b6405d8f22134c2938d110c09016e02d80730d862c9c6e4807300b61b2458f8cd916561b0c5938637110a2cbc34f8b411bde1bcc3ea89151635016e0398b3d00b61afc59388d71681016e59e888500ee025c049805b00ba1a7c58f86e90e6a18d4337866b16062c6c4f48b3511aa2d024f4cb2f0bca14144f48cd9165527a604b80950e72134c3ca860513ce27a452f8a5b144227443ba852d102e209c0218b35160e1f5c4394c7994be31e264dc2b1100927ce52f89f30c5d27ae52789ea9433293c50c49d599362752716c20919a538a639c87971cb1289627d8a249c2f1d044198e4a934b27044d24a259c5a1ffa039c077012e024c02d805d00e6289471b4d558a0a33ae3158775162f32dc4fc4a25944a2ce472a86d31ce928965a08e550da62c9c51288e5162d289672a86d3164e238459a88851cee2c8c37788a91aaa23446758a249aab025404984491c2e38a42534a25944a35545958097012a2cbc39c88750f1e1f543ba8505163539de04b80951cd5385e04a80931c2d39560398077012e024c02d805d1ca935560398077012e024c02d805d1aaa395639a86e49aab39546aa8b389caf13ec3154e5599b201cc03b809701261cd46e48b269aab01cc03b80970126016c02e8d551c6f1cd43704d559aaa1b4c59388f3166938762ba88049aab01cc03b809701262d0466c8b390e6a39c2689c7cb18c5336604b80951ca9330611087bb0ec527be4f78d13068d2c4e66089e894cf293444943ab81e20e4471a845300eb34fc1b7407387562ce402e805b14ce1984373866f16062c7c59185ed0c6a01d4039869f168222a437c8e1d1616336458b8887161e11ec07883911c6a114c4fa89fb14b6284c50089a30d060dbc09b832f1aaa2c4a66cc09501260f1c66c4de198fa279a1d5cb2307561be45a0436b86d61dea672c36f197e0db2497c92f00e12436282862e8757299c59185ed16820eac31a869f11b6237c4698b35162e2cf43698b1f19ca19b45818def0f1e24344494ce5963e18d434f8b1b1bc229345258a5b14be27a44f986050c561314269850516562cbc538c7b50ebd0eae5a08a670c6a025c04a80930d3e0e1453886d3163e0eac581866d1636236c46f8b35162e12a4219887516160e8c58387cd0f8238da1d5c3ab07320e9458b8b0f19ca2c2a533cb2300b601743708b27012e025473a8b390cca2c6c2f686ed168222a46e48e570c6a025c04a8b2f0a0a18ac4fd8a1314ce21c45a08097012a024c41388d111ca112443a8b171136129a73ace71168139ce3e588749ce323745934cdd99ba266a710c01702b23882737c5750ffd39b62f68e34996b1edc3b04911910609c465a8a3c80ef244403b80730e161afc3864e6b904e21c2704c7391c1139a642b87fe9ccf037409a4e659052398e3a087749cc30c9c1a24e5f826e1a0a72dc0b71cb5) (ReplayFast.packedGroup 6 0xd641ab82d3044d29a62b9856b0d1613cc30a4a5f86520e6c52dc209068929662b984c294af0b2c1124a4f98d613bc73749158c72245200dcaa9003529265488a48948f2a245234a4595022912521cab11485290654c8a40947b2ab451e4a3b956a28ea51bcaa5146d284e5468a12941b29f45064a0594ea2812500caa1140127fe54e89fe93f729e44fd49e1950a27824edca9513b527162338d44937b29bc4e24039804e00e2017ca6b005d021600e89bc80a3009c028404d804e0132027c027009d011e0448046808b0224022404981120122023c031008d01160188044809300c4024401380260212008c0110109003e007808480372bcc00d4a4995b6006a523cad300352916565801a94872bec00d4a4195c6006a51ecaf7003528ee57f801a946f2bbc00d4a1395ae006a506cac70035281655f801a94032bac00d49ff95ce006a4fdcac300352786567801a93b72b7c00d49c59572006a03dc07b003501e603c801a807f00fc00d403d807a006a01cc039003500be017801a937b29a400d407d80fa006a01dc03b003501664de8058800f26f4003491d937a2472038ca0d00e1241e5068906924b28dc4924909946e2422482ca371209240e524890292cf29244b3493d949224f248dca4912350ce652c8338938729644ed497d94b225f249dca59127525ee52b897a92d7295c4b54955949e25524e0ca5b1d0524c652d89309367296c50049ad94b626b24a9ca5f12a516b652f85ac931b297c4ff4929938224a20d1c9c10345260e4e089b2929727044a54933942624ca056ca130159258e5098a0492c3284c4fd44bb947612ea176ca3b05d907ce51d81f29107291c441495f948a220a4aaca411105254e51e8882926f290c44145ad93c216b225dc9c3097524ce4e284ba8673263419c42ed93060bb20f9c96103e524c64af81f29253258c0f941a392aa068a0bac95302e902b649b80ac80e324cc0384925926201c202cc92900b1248e49180589213249402c40079212001a483c907000d241648280069207240c0034ddd915e3772417c82d105d39063d68e40997f00cc65f4c75806a31d26f1c3a51bc523ee01188fa9bfb0e746fe4d658e823592767c3d51d9d0c36046830c8387022c0e141c78116071a0e2c08b0389032e01080ca841b008c106420f8046083a07cc03301f1090601a8240847f00d411f450d806e143226cc02509b1135e01284d689b7009426d4047803e011a022c01f0089172e04785ca8093007c02440c98042032277ec3c712693ace1e18eb29b9b00b46e64dcb805a372a28dc03f0a35145601f85148a2f00fc28b4519807e146227ac02d09e9014601c80508bbf025c2ef45e3812e178a2f0c0970bc1038601480e081c700a407140e580520392191c09506450c8604a8320864b025419241db8126076a0f0c09303c1013601c804c83c7024c0f1404f8072013a0eec09303b9040e01d8102820f00ec08341058076041212dc03d04b5095601e8254821300ec08444f1805a13c2073c02901cd08b6015822c83bf024c0ef4259807a096212ec03d04b9095e01e825689ef00b427b44f3805a13ca27cc02d09f108ae015822a844f00ac1134229805608a2112c02b04493ab60498eac9d9b00a47664e558b1a3952220c02d08813bee109821d056923ee39c87430e8a001c10788fb14ae259277cc04b02653bde2b886929d9715c44024ea983b21cda674c7330e5a076433c4a3f94b628fc67449499d9625246048adb163e11a423580851d520c7c3eb8ef09de717042d988729de321b42da88749dbb209c4364ecb98123b2c6014ebf8ae2213c3ff4e938096153a62ec38b194d2526749831f0632300c4a48c5d110a301262ecb1f152223cc4738bfb1d7e301a4a4ce93063e25245ff8c5d1de2301477b8be49d273a4c4428edc9d533aa46024e9392921e3c5ff8ef117ca3bdc6028c5d1df20f3c6918b1f17f63bcc7494ef98942108c6918c0711d22fea77bc9490f1e0f446a1889d180e30243358ef591ae2fea779c8e90846301a778c9490f1e2c7c548879b0f3e1e546018c0517fa0c7c1e884a10842107c0338dd510e928be51d8a2e9ddf012c09a4eed843e0a424c9ca4f13253bae37c8bf89dd3087c3b04a2d94b628b2773c17709453b963798eba9dc70a841814ee18ffe16343af4edf83620fda4a4c9491dbb30147548c089db7176c3994ed985520fd2495c92b00e13b5e2b287fe9d3f141474f4ebf88463afa731c5051cc50bae17582e906d93b560608419068d3b460b883469d8f07dc1fa492780b228344934ebd8df23a6e2f6862a8d471a8c5fc494992923a6c5d18adb163e2a441e88d43180e3af46048ed118060c7c25084a707fe10745c488d717f607645a7804f01e20e2c7634ed38e5621d2768cc091d97350c46a8c069d8706ac2534ebd9a86301c3e887d71d233a445fe4ebb864e03c41c583711a7e18c2754c8d31d7925264a483d1180a30247548c03063e1f6446e8d2317f53ade0eb84a49d631ce45fe4ea992920f4460288db18113a6618f87d910d923fe47f80069d273aec252499b85ba0b6c1b64991855e0fd24a4ce9b17462c7c54889490fa63acc5c4832713362d3c1c58e93063e0c646018ea9180a19244498a4d14b6264474c83ff08420d1403381fd09d61d8a74cc9490fa63a4c18c8b1f1522))) (q (q (ReplayFast.packedGroup 6 0x42760ec87309bbf0e746ef509b8bca2db284cc6bf0c2d425e0b681c6a12b0b344005093910e2eca848c7491205423e68a8608a11b3f1c83d508b8cd601dc3e78e6f1ba142261048270a10f3f4c1048b28a10b05fc39b5083899e149a83dd07d1ba101de03b907aa10300a40168a910da6187203bc093012e01dc39b507f8d8622fa83ec02b005a1d9283dc093012e1cd283cc037006618ba83bc92b20eb245c023507384ea09c416d830ca0e31a243408141027a1a9c641506f8b8a1cda7fac32908163fd2053c645014d408e4c080a3204541b61d1839b17bd41ae52f8c0ca0d3031430450678eea21f431542df85be0ba413950658e8a08cc3bb5063897e41862c684f298c71ee4631505f902e30ca82ed0470a4d416e63584f0a0b3179c302505789fa412a16ec2dd04e540160f89004a0ab205c60d4e578bca395a829c58d0d35414640b8b72a09f1d843b287cf09e141361d08ddea09717bc3155049902e2d52823cd5d139d411644288871755410e40b8beaa083205c614503f8bca18aa25bc4b70a1940f63e78766a0770e846fa8f8d120140e62d885e2a06f16dc2bb5027a04e1a4a81acfb3187140ce3b2902b94ae2012352c6a5205540c6620873b185d40be4048c40a05b0a4c1f1502b827a1a0a814c0430a59409e0d8869aa04b05e405880e09eaf00dc0188f5715a93b46194840b1da1408e14f83eaa04307fc1a44df58652102c6fa501f996e1dea80ec45d08b631c27b5c32f1ed5406e2c585de96172c2c007801300222832351c6b30d4540660cb80a30289064e0ce8193022d405e39c87970eb540564c989aea02700444fd5011802228f2053c6310c56029c07c500f816e0d2a806c09b0be218b2805c31d094d402618e8874a00f20cc61c50058fea0a7a801c9971ace0452800c4ed0c293ffe6e48f8d1ffb07fc6414ffb8be2028c3164ff989ce18527fbcd77144e185a67fccff131d3fd6063834a9fe717ac05f86069fe332dc49b4fef8e7239027f6c5a90c553fae40f8fe9903a320a7f3c7a30ef53f9634f8e269fc7134c2964fe18e7e1cf447f4fdf8de63f027eecc1d1fa320cc60f4715932e359c68f899513a632ac062864f0086134c7e88dc30e2a14c27edc4c50ec53f660fc82b29237246c119804704e13f5e5f1844b17693f564f78e249fa7022404682749fa3134c3d6860510fa33227e7c2df05d209b27e6c4b31381132e2f484cb0c093f2e4168bd89f93065c1b74fc780b622fa7e2c5e90e8e25527e1c2a710013f062f2862c9f7f17944aa4fbd8652102c7ddc0c7068d3ee60d584a49f6f004c007803c9f6b010c2984fb38f6a1d827d8c43511813ebe2dc8e549f5b1edc3af4fab898a31a27d4c3a31f1b0ca47c645ff869221f42ff875a9f4f07fc1028e069f4b34d452f4d17818a345c6f44fa38bd217ac47e4de98c9e37a27d0c5f51205208e4118059146524c614d89309f3f2cb457489209f3b082472d4f9b8f662faa72dca171aee1d6c72d83489f3302dc30c4f978e8e3e562f989c09f2708dc1198c729f2313143af4f8f9baa177a7c6c4091f1708141a24dcf9b9e3e2636e88be9b9f230416982cd0eca200440284e70b76373a7c3c9af140637741f14f858c120d247c1c4c51d453e0645f88c10ebe16547bfc1890dc13df67be8bfb0c722fa27bec6370c7e2f927bdc761117e230416986dc9ef307f43b04f778e8235527bac7c90ec13dce22c8ca29ee31edc3e78bec9edf0f4c44e4f6d8712328a7b5c45906dd3da671a8bae9ecf17147b2c82710d53d8e27687cf0ebd3d863dc875e9ebf117422d89209ebb389c6e44f5b8282320a7acc589123d3d5e2e4852e9eab306c3768c0c96472c8c009800f0022276a7a9c4d9000e27227a8c9a506d93d3e19489c09e9b20246244f4b9206253a7a4c8ab116230627a3ccb30986165445f4f45806e1684286800713993d0e3588f4189aa181279fc55d1e7b240c4ee4f3b8e72270279cc60713d6280a79bc5c510d53cd62f6862c9e673ccc1d4839f16c53cce5b483a317093cc6798839707462e02798cb63071a2d9252fc40114bd3cbe45588a917793cb679686f30df2302a796cc270dda3062795c32f06d93ca615188029e4f16cc2de854e9e4b27fc4068a369e47037c21883569e4303c43184f1f9e3e2d941d68b469e3f0e641cb8b429e3b184c25f869a9e372eb44068ba89e330eb402182749e2f30cc3d58b7e9e2b06ac0ee4f1385f60bfc0fd4f11985e3c3e4068c409e1b0ac44004f0b8f961d7a784c5b90ffd3c1e45288a117893c160da81069e0716f428d4f01914622846084e158e82385277fc44f08b22e7a743c1b102b53a0e622880d18652bae5758c3f101a30b2737c02b1d0d38266198b7f187a38245da4d4580fe1c2a57fc02b00520d6257dc07d00f21c2a57bc8a5113e2f32579c1b502052bbe43c887b0c5a196e69f83708cb3196432d86570cba2d4a32dcbe90cb62d3232ccc2316ba19645f94adf89d21522563c4df0a91024656f8ac680a3024402841f383e62682575c80b102e30aa573cba915622e02571cb5101e22e9256fc6410c922d4a56dc619030e185256bc32315a70b244004acf8c822902552c01515492b2e40b8b8e958f308c3218b5c95872e343208b96957f018c0ad46298c520dc255cc76514af07dc52b4ab184123352552c0d7152b) (ReplayFast.packedGroup 6 0x292470089daa1f308e43a1837101ea240a879c3cd20ef03741ab50698c5e416e58b8778a08f14143d180430ef236866d0852e890f08e407885050f46010c74789f913fa25d44a589a504e6045c24383729ef71f542a84ccb8a0a191c0218e8f208e14ba50dc5090a1631ca388c4390876019a25dc8c1117e10e421d8cca821f221461e8887176a225c44c838516822ad487984c5021e12ec5b083d516fe08e47bd907718661c445fb84eb0edb230445f87610312286a388cc09098a147428287a30e221de43bd8741104e3114770905a8e2318e42f28a231452343c67a89611c5e149c315869f0b8a1c443b64f7b898a2d0455a90771ef630ca25dc10f21e6221461e8887176a225c1c284bb17c603c4262832720d243e460485e50c7a031422886090907279c4f88c7d12960dbc2418112a1f330cc39c8b41156a380460c85ed21f22f344608f8988563e2287cc44b1e920dbc878c9a5110541a62628b41156a41a47bd8c08a0d30c9c6a684508977221c5da80f1021e43cc2628327110a30f41c28b41156a0f4425d8b7f17ee08e41b8899d1a1e41dc6198dc5211613b460c8c27181237f62f386a11bd1043e87984c5110e2ed41938885187a225c44c838518a2043c61987611bfa2d84078906907a212ec5bf8bf7047213b41b88c09133a179431e80c51a1e1822834cb6103fa13145da832706760e145a08ab517c60f5c20b8215043e11441a28c09131e13b427784e71aba2fdc0338a3b0a0a3a3c06a85ed0c2e1b2c60c4dfd821e30cc44b876103fa31444438bb5064e0cec4428c3d070a0f541e98b7f14ae2f8c11c8417068a263c63e836d0892112c5e683fd07ea0b4c87c49d58bca18f4834476d8dd61cb461344bb910a30f428290f3098a221c5da8327070a0f4c1e88b6116fe03c432382390f46010c1b889d50a5911462f2863d018a27bc30441758bba153a087cc51070a221c44290f3098a41dc1e88be3176a0f545b080f1064e105c44c8c3d112e1db425d8347131e31f41b7844b179a11244cb8d671aba264c1058203167e2bf4559881d02ea043c5fb85050c8e3a3c6fe85f121e1043e1c28887110a43cc262907704be1474024810e837f12f428d410f910e2ed41c2888521e6131483b83d117c60f545b080f1064e105c1a3898f18fa0dbc22882e7132e359c44b8899167e2bf455981bf102e20746258901021e166463850fd8bba1cda25dc20b040603c439c8327167e2bf455980c1017243f44d18a2905ce0dbc40e875508a2248c480890318e217bc28487750b4a16ac25d89f90c6543f60788b3f15fa2acc87850f78c861bc479050f192c21ce4406881d00b2248c48f89df120617bc28486331266168c878855f133a228c4e0476d81e231445f1841704be30f439c84c5064e0e1459f8afd15660d144ca898f132e264c6558c7d1aba359c3ad837105ce0dbc40b881f103a1e543b6823b0892112c2288c4b17ee2f340ba8049037e240448f8c710b32043c05c88fd0bde12ec2d18632821f0e140878115038218f46138c090bba137c43a851b0506153a0dfc0c1037e043a0bac417067624644808161018206fc87f8137116e05d283bcc3d0e721d2c5da8327167e2bf45bf823904121e5c80b8a15143e333c63e89131c121ddc1b882710a0a142c17580f701e241da879c887176a0c9c4428c3d112e0e148798c5121fa0f541e98b7f17c608e487b8417068a26544ba8cb70ebe30cc39c8797102e09b43bb8c4b060a3b7287cc17b088d43ce4438885112e22641c290f321f143ee5118776a1f32dfc87b8c3d176a08e419388c10ebe0ffc61983450f2e26544ba8cb704e243e470450f3910a30f44438bb5112e22641c283d107aa43cc5f150f783fa082488050f3864e0cec5a08ab516c203c48799107179a44244a3899d06de112487b8c090c7a43ec0898483068d44265b090f31aee379a883c32708961004882c36f220732844ce51018ec630ca87ec89916c243cc4438bb501e20c9c19d8885187a225c1c28c5121fa263c87d8c7d18120dc41b7861915b608e4224902516fe0f4487f8be308962f3287fc3f707fa0b3422350fd910e2ed41938897070a0d241a381fd082e1d8c5f18c3307a208245bf50fb8c7a17944c789971aba359c317811521f313ec28280410a9a2fda87bc6190c2a409436e90f587ee0b341fe50f3816e031430c8c08853b0b840f6829ca1e30dbc1738451125543be43f8344a1db426435f90250d2e29a434d50eb8356076a874c92d11622efa873c92d177d43965938011001e2902640c2031901438e39f832b1381436e01b890121b5438620686a921bf0d1c68a8606a1bb0f1449a50db8b4e068463842e786de0b9c1b850d98bde13f431750d781720cb41a34d4b8c2e18640c48d4aa1ab1f4c869c04b0a9932363a08c8ca1a31d742cb50cf8dd61cb2866c011002600ea865c1d9026943260c28444a18f062422250c58f921d7a861c875059e1d82860c3491a1a405a85fc4ef14e1365e4a98d96a17b176c39b50bb83b20ee409a50b9894a1ca443a50b7863a129285ac5e70d0542ce2c3875aa1630c7443850af99b60d1a856c63b1f8142ae0f482bd053d07ae0f5820e8c43031408a401f8042007c3108cfb200629ca854c117214f252c4fe50a583da09b2851c80b1881406680c8fc0a143182484fcd1f12bd)) (q (ReplayFast.packedGroup 6 0x141475d4feb805a00ac81e4aa1a2222ab47f58ab494f3002c004800d00561d8c8888aad1dfa283455a8a81064e29e450f8999154227ec1c482090692031453a8feba2e245aa550c00d001600241e8915e94f3002c004800d00561d8c8888aad1dfa28345408aa114ea0f4c8b68a8d1fd629e48afd15f222545c633790ca9fd70c9c5378a6b003a0e2410487ad1992423c39f873d018e02fc7f5516d87a6003400580090ce2444c8aec7d511392a86540800b00120034015876322222ab477e8a0d156a4574550508f84121eb4847515d902e2aa48ae8a7907a2457e3eb9134a2bb1ce4062838b064e082411c8797069226544c78cb718fa1ddc466836ca29720e4495513d813a050a89cc46101da0dba888d1792221445e3e68766a2231d8c006800b001242366a18a429eb3257c44189c11a3e2664526860906921d5c4494de7805a00a489e4dc7826e0fda4dbc41b121226da3b1ca81150a44446f38f5914ea2ad4006800b001228f45219157141a0e3484688dd1532371c4d28a55005a00ac31d889311b61e3c5548763153a1eac53c83cf2269371e0ec800b001200348ab8a0d071a22ac22c832f14de29ac0148027003a0dbc1b680e90256452c09683cf151a18d44fd8dc7046208d42f280f701ea224c5258d091aba445c468862b0b5213f627e8c72a22f003400580090df2440683f89daa11b2ad489c9081801200340058a490cc642027acc00d0016002451e8a431eb229247f28a990da638da7accab50012002c0068a43147a0e648ab8a0d08b20cbc016802b0caa0314846836d22023d6454e8fb30ece28043e69116a20300340058009147a2ad446d801aa11b26746878d77068e0ffc46e8a99229a23227acc027005608bc7ac83491aee2934449878f0f56457a7acc22f14de29ac013801d0056079c105820914f20c7c145878f0fb2224c5468a4d09a6343c6bb86090c1a3ef47d18f589fcb237455a4de78012002c006911114862ad45409157141a423454c8de7071644026f3cab515020024005800d2222290c8468a991bce1bbc54288ab065e29d47f285ed0c6a19c48b64de795022ad4004800b001a4444521908d1532455c5068a8511560cbc4ed8e01152218dc6f3838b071229d453c8fe50de61794767916c9bcf0024005800d2222290c5408ab5211a2a644ed8e01152218dc8ab8a0d150a22ac197915d1bce031453a86710de617948b6ca8d005a003400580090056221444a876314022a7428291638e722aea8aec00b001200348888a4315022ad48468a991fca2814880ca8508b20cbc37991629fcb00a4013800907a604d409881cd0211379e54c8637001600240069157141a0cbc55a8de714ea1794880899d1a1e35dc3038fe5068d440655a83d3001600240068459065e009c015836f06da03a4117915d1182126c14389fb04722a826f3c00b001200348ab8a0d065e379c22c832f131e31f4653508d801600240069157141a2a144558459065e45c48a9916d211a19bc8808a0513b603c40628da906de0ffc881508d801600240069157141a45c48658a05211a45ee4e0899d194d42368468a9d0e722a864428aa0a2032a1422c832f001a002c00486350cde281437c9100a1970f4c865516d8bca454e006800b001229243309080a2232a14540916d222229f48bc9153155945e64698ab4a2232ad4006800b001244448bac8d3147944468b8840d156a1164197800d0016002488886610cde2a4450280f1018a4412888d171156a1164197800d001600248ba9173001a002c00483d107a628148b8832f22220034005800913f645c4197802d01e21d7c1b78a9d133a45de6bb8ab0a22310340168029001a002c0049110a2eb10340168029001a002c004889d22ea44468889140a2eb2ad4006800b001245ce46a801aa19700a401390caa2e300a4013838507160e3453a8aad22df19bc865516d956a45ae46b8a98a2d30d64245835aa2cf12bc2ad5165934a0dc203ac0f100ea38d28b1c6432201456e2f3915aa2c303dc316515f94f20c7c145515d8052009c1e9812aa2b703148705153805200ac8a9515992a6292a8abc02900564556219835aa2a70f1c1ac5151883a0fd28a7c8290e8234ca8a6c00d0016002434f86c313b6179c303514b8052009c0ec866d0259452631d8e248b0315fc2c08e2ea28f05cc0b78e24a28b09242368382a287082c2098344a2831864524513f855e200289ec6c90c3544ee229836c8e9b343c4e0874d0c0944e646e8a98a26b009c0159134a26f357437590aca26b0c7c1485133860a171473551318e7a1cfc47e471584121c541a450c184124302897c8e5156944b63b78a22a11f134c664834910fa423a895c73d0e7e320a853d0a7022944a628280430f1e031431e85e5132a263c4cb89d31aba347c6b3852f1bca181c6e191278b8a1bac34f81bb0e65400e8018348a2231f248888a9ca24b257c891c9611d1d39962828e649c57179431e80c51c5638d2890c63d0755447e09a8131034e077a88ec809003540e62a690390aa1446e8278a9ca233082468c5117847227ea88ac77901de3e4a889c81700354446006800b00121ef43eb87d5140227ec7f78a8ca21f031c886c4d5099a320a885c6370bca38d464c8de8a2131d0467551078b721a6a880c00d00160024078836f1346258471a8fc10bda) (ReplayFast.packedGroup 6 0x1e322afccef0a12157c49945a78c5e169c3164a0d8bba1efc6c54763846e3f3c3bb411381de18b40ca8112840f18b43b1811280bf081c1008c82805b17943048209003a13341a4834d065a451c48182c71245009e751834c803b080c1958348801b0edc1c1400b81e2044a004c0090016003402f8027156a423451e90cb11be2aa4523801d076e44d200ec00b001200345568ab5211a28f446f8a4722ae283401388dd1532432c55485dd20fa2a745358a010f261ce48c589fb0746224c5288a4b196e357400e802d09f63c0c3ba872d11961b4c361862b1522179c4ed401d801600240068aad156a423451e88df148e455c506907d153a29ac500879323160e8c4498a4d142e082480b85871aee343c46e8a99004e29bc00e865f0cda2a4450280c5099a0d241a69153228e0b1c48f4a6b9112017a015c5dd10d5009e004800d0016009c556802b210242347f28a988057002c004800d211a28f44468aad00120034005802714923a0471b86d30cf5009e5468aad231641f454e805f001a002c00485f70bca134c8468a3d0f52222455a8a0111be23745238a9922ae28340158027140a19e41d28de311261a7c857402b801600240068aad211a28f402f8ab511be291c8ab8a0d0bca462c83e8a9d070a0ee41db8a05232227ea014ca770c11009e0058009001a2ab48ab8a0d1532423451e90cb155241f454e87a9231600a401381d9025603a401589fb0746330c535402b80be009c015831f050e0dec2534a6ba0fa2a74006800b0012423451e87a90bca2ab4459918b14d6007410483a322d6332468d889310ee21fc39f80bf018e293452589050e9a35745048589229a1aea8c8c0c51a352ab6004800b001a290c02f8ab511a62ab28c7c66b22b93f967f28a3ca31b1f5c44e518b801a002c004908d147a18ec8c58a48955b221c556518b8c6a3a028c4c851227d461e0218fb50b3a14b28c2c1ad0205346e3d684d31a36423a8c1c50522ff17b4376862a889b03bc8bf41a3827e11340d1517f8df63f02184c309040e09b2016d07d005a009c8bf51818f2e14142699028a2ff15242a685dd0fbd45f620c80c1069944d63ec9134a2f30744253514d8bda4532847c209211e21fc6645171860a21ba8b5c4c90e7a1d6a8a9ca6b003a0cb419588fca29b1be431651418baa21aa0e0c1c1022544be48b8044a24f17b4376862ca23717944e051118bca18ba880c69321b717043ff50cb91b62ad2846c88700bd36d608c852f037636d26f8c3b903b2127a57fc1d10e5d2a260f781e706892a161b78d3f0c5d2a0619985eb138116762ce85ca94fb131c6414a79808626744d089a31a1e274c6b389611c5e3ed408b91271f811d8e0dd8df080bf017c53e876315122a04006800b001229e419789e1150a00a4015842906b529e657f8a789f171a7c3964e7b914228fa57fca810ec62a242298ab494f31d8c544800d0016002453c8a859486236455a4a798ec62a247c5800d0012002c3b18a8914f2006c4718ab494f329e4556915300be29f4014802b15fe0d6c2148a85001a00240058359079627ec54088851cf6280454e82390e720db44ce8ab5115627042f391009ffb18f471a4a798ec629e257fc05f14fa0e1457f4e7b805a00ac73d4feb8bce1aa4303405f8ec62a2402f8f8ba25e2a62209c4131f153d4615783fc94eb220c11c8f5089070c0423d405f956a003400580090ec62a2402f88d91485017e3b18a891502114c006800b0012120c53a90cb0cde3fac1ea89fb211a2a442f28327070e017c015907f13b622a44428a0104720db44ce89c10e72446a7ddc2051ff9105620a8fba8a031c04280862aa1971d8c006800b001229e451e50af9496357452889d30a0a379429386eb0b8a1cb2846c48314ea198c7404feb8052009c0048131026a38ce0d3810894f329e45444de7a15e224a241c009001600343b18a89090628f453cc8df15692316456874112bd120e3b18a890012002c00688c51486120c4788a98918b1d8c544848315322a04193800d0016002432188c51492379c4ed85ed0dda0eac55a48c5950203c4321876315120704193838714de007406285e50226251c4a28d0f1aee31f46ae8deb068e0dbc1738fc10c5e1ac435a841321b5120e54083270ec62a241c3800d001600240788e3322a6031431e84831c5627bc1a38dff0dd61a7c4cb8a131ace19ac53c44839c66454c31e80c5150203c4193876315120e1c4628483229937fe2f2863d018a37fa719ca8101e20c9c3b18a89070e003400580091486105c71986350cc219ac5488a8d018a17946ffc451068e263c4cb8d5d1ace37fa719c76315120024005800d1486105c5408327070e00b40148e330d3e45044f7c0c50c7a27bc6f54e338ec62a2420b8a8101e20c9c1c3802d0052187454880c50c7a38ac1a386eb132e359c53cc11303761cc2462c00d001600241ff8417118a290a3b1c00d001600243b18a7921192a862f3863d1bd61be47194715818a1c5253cc00b001200348888aad156a29e4524916b005a00a4330861894f344445568a790c6a18dc31e8aa09cdf1f548894aa19532432c53a4a7980160024006802b0ec644445568efd141a2a041938a79153a2a84502838b018a3fac5468e6f0fa21edc4fd8a01008608e40788e03822a380c1b8516d847243ea8afc239207b)))) (q (q (q (ReplayFast.packedGroup 6 0x25ae4b58964a4a71d34526525183b21cd2927c97b123d44f63438681033644f2926c31110e1492e39d8c6ca4930c742545159865e4562923c05b21621b62922c05b10da21ac18e85db0db23494464524393d638ba920c1b301692c1e583923f80b60a0c026523d87aa3bba80dc5af203548ee22c832f06e948e607d8078a4032124900523790da0b2419052358e4621c2054c0a9028548ce123828ca4631164917c9c1245b2984468522b902e2e62914c5bd1af9489e16983f4a44b016c33588d911aa2e145ca87d50bba45741e983d1009a2c1a911c4d30c7217946f2921b13e948865ca921f91aa2e6a90ec4d30c72179439c85050f2a486c4fa8a231bca232c3ba521b9a1e22dc302521980b61f542ee866b22ba1cb41e983d1009a3dec2a784bd1b95485e3ea866b0a8d48564068b92a4272e0c1978b80a423163c2bb4e0d870e3832907c81717ad48365e0820916cd2b9e5738b64a4170e1c1cd8b64a41301843745207978e205c5e052058166056a901c7950f222fc2900c8171729374602d800f1ba11a8e3518bfb0d52302a8ffc5e9040632128fec4410d3a1a4c0be85950dd10706062839d038147ee0c2844699cb179431b8abb1106142c28489a519c947e617c8800a3ef18dc2f287910a0a134c2e4905d1bc947d619385e501e2031431e838b194e26744d18d0f1ace2584303869f040d440e8818ca6a3e7016c0088013001e290a8f8c51b23df15342a7859109ed47b60258290a3d7012c14751bb85fe373e02d8dce9e9b3d346185071916241c28a7c79d229d1c561d08714890f191c24350e18bce4382715c391237521561938e2a90a7016c0bc80668dc7214c04188548dbf1b7c03186e2a0e3179c838508f8f5a423a38ac7ad0e29017e011805e94df008c5374487871e121a50dc0371435438619490e09f4f008c7d34f93806a3e4a8d8c79f236146de41491b6a33715848cd51818c7a46028adc32922b5411e32390469c570e2c7154f9f953e3e7a226c63d0899104e1cd84128d4b22c43524f45896a3d127cbc8ad1f2d3c262e08f089e331ecc78c4e1f8e82387a732c79b1cc911de4558476a28b0edc8a25005857e40127ecc2f71fb12a760fb8a9ca3d330d44058c36a3cf13142a351e58a9a16c42a851e3902e30da8f0c05b0022003c0098a0095972b2c5ca51df80b600440078013148d3d367a68c42a30b02cc8c2424d96f6093461c4d7d80b635f26e7c0111b9d477600c8224a3b7252c4f851d98d66345a8ebca4d1aee37228eac32f06e1474e22c8f2aa3a31acc74551cf8d663e4474551cd802a086c6c551cb882e39861c38e60a393295c1fa50f7802e056a7efc0c507160d1a7e3c0dd1ce30f241ac46298c5238d26f9c3271ad345945154c5d83ee089a5a0c01501c92cf61e4866701ba3bba02dc05b16812ce628590f6966b1d641a64b2f802a07d46c54b1b864e0dc202dcb1b1672016c7384b2b86e235a41384b27864e317258fc4f3002e038258dcb1b1f8e2cf258dc05b11ae2c9a583cf7b037e153a581c7390eed2ade11681fa94db18dc7ef40978de6190c65380959a7e3c82043c417064e0d1a03bc2e918e101ce2f686f91bc9016e02d8b1f00e62cf403b8661010d016e0398b3d00b62d0446980770cde2ce2049c6b7099e181202dc073167a016c043cdf31671016e03b8073167a025c04a809300b61ccc3758b4111aa2cd443a878f160618f455b808714da19ac3e487d70f7a2c6c5958b07165e46042829115139d471e1c880c5082e0c9c88191baa38b295c82751c39216283c38251c181de1c0c3164fed8b563fb26d9c21b06b50e9e3d88043074e36ca8dfcf910c0946f6071835aa377114c65351b98ae61a4a8dbc79b0e82455a039c8bf0d8601ca8dac15907f546ce1198902a36319146aa51af8bca35528d6c1590d3546ae37591a99aba37928d3ca1713e946961978ff0a3470cbc8bd5021865640828d0c135026602bc084519f81ba185a8cec54f037e15428cdc4e50ffe16fc261519987620d5a314c8810c5141866359060a32f005c071519586aa464e212842700cd462e1fb83fd03120b340335115999e3574833862b0c6220f443e85ef0be24452833cccf1aba419a8b1c3cb079a01326f5c63d1bd5455e3238d549f4317cc7d05153917e325c36c51478bce19446365135a1de1d6a883c2990ff543362ee865f0e59072686584a30392019a865c31d09412c3e5d6880b175d29165878011001e004c5224e89a12a3a22857c31f10e942368408be111be3142840c8d311d62f8a539ca731602249a83ec05914662082825c74f21dd3f9606b80df02b93ede8838696940b2c0c0088013001e28127c4c32722c53a8e193838706d93a2602d86dc9d030db41b7823901e22d5a25dc4ad2095002600484ba9c6f00247c4471180121c426e8c00921991db6004876c9a9700246a54dcf80123eda6c8c0091b2137160048dce80f7002403d4afb80122bea03cc00900f100ee004803a80fb002403e403d801200f201fc009007d1b7600486dc8db3002436c4d8b80123a2269dc0091a7534960048d24998700246e24c938012324a64ec0091939019e004806699030ffc1a54ab58cce04b2556c58d0ae92aa60bd815a953b0b2c1594a9982fe1292548c18303b92a360048dd094df13542668c8094d7076c3994933908a) (ReplayFast.packedGroup 6 0x20cc88451b797ea31246218c3b236e2d7a9c0cc370a0a2fc29bfc69b07e64df6443825b03f5396672c8c2b0e8230a2476c8ed1896235c61048ed91aa23b29bdcc270c6e30229bcc1fb06fa096a476c8ed184d4d9e62588d917b91e0e44f88a11889145e04093670eba145c7db84ed09de0fcc1f7815103f6019c3c18253268e0b5418c87e48a2f145c3839377917e35fa851d0a3188d145e9b387850a2e14f429c93738e5a35fa3c0cc2723a2302228bc75d003213c428b858d19361a6437183f30f0207ea9b3cfb707de4dcc2b89366a6eb1bcc61153739f6e0fbc463935ea6e3309c3208c4ea6df1e0c0fd536d8882326c9b5c8bf26b94da63798c1aa6cf231c9ae53658d66306a9b1c35506b60f24071536191de23b45ea52b5a56a2d3c3218bfaa56b18dc31e8b528f0b323c2b192b48a2f1d7400c84f10b1a164434c85c307e6145c3c281faa6bf326c9ae4d7f9afe312462688f318494d765758f4ca6b730bc623881718994d6638481a90e5d4d5e29b93558b2213c29a9c07b00f201f446d9010a6a305440c283faa69f31d41b65113a22627fa9a6c067269715ac3ff5263a326498a9a4c1b3035a0ff29a3c2fd08f54d160d680b302114d0e61d86a9181d4d0628285e50a4e33d44af533f80c60194222533d84120e6c138533b91d2309a99cc3851126423432a83c516c14cde22a845718e135ce1d28d72a66b08dc41b8776a5ef004497b53338b22165439b533186264cbe23684a6a65b0c7c3e0828ea3ff134c50b8d0f101e33247f9860d23fe18124e2cc93086a1b3c36189c508ce055c25084a507720772314c9f5133a18a2995cfb71caa1a6a994c8f511ce2f8c6618c50a64f21c443582ef05921f341905061a0c21ffa992d08126472f7c46c8c4ea64313742a5858b09854c7e03392cb259d4c761099232a6370a9c40253198eea341c4494d9b8bba366a98bc33712a54c5611087bb0ec126ee10e835c88cb01c44dd8464a6272ebc40b8bb29eb704f47ad5311975a20245d4530f9e362eca986c3b907054c2e273875ea613301c418c83117f94c1e18982869fb73f6c304511d93fe447451b530590163142981c81718a14c0669288c8a5ff239c62552fd9a4a2302979d2f318954bee2a98680a5f31c7c43852f7801e004c51d52f58b8206dc1808010a5e73114978c80918654bbe5f188f51895259e4b38922a5db203461452eb8ae64a12974c18103b54b9e48b80488b3b14b42ce8530a5cb01342a752e3902e30ea970c06709de185296fcd8b01c6018411352dd901a2fba96dc2cf064516c62d88514a5b3198c9478616a5af086c1ac52d584461d92933c70924cd25ae0f382e1057a25aa358c3cf03b204ba0e0d10b01e2393442a86b30d6a1ac40e0820b136d4b4e3c9838d1125452e2f28abaa10720ec8a545818b02420a968c8330e8246c2967c0d906ad4b363548686a59710c42178066a5931a5c34981510ad6019a4b5c24112d6083a1dfc3c1077e0132963c42b1db143ae39b90eb0e594b1645788ad17794b0e46088bf0db61c42960c2cd056d104607f81b8881f0fac1f38335066e10442078c82a57f297c39c8d46a57b01342a442ad855a004295dc9af07c5094e12982450fc94ae6210841f00cd4ade1938e7aa56b231c959c42d0856019a958c55512414abe45f88c108561b721ecc35507b20d6a956c50515754aae4238849001d4aa69548b730f4230a2954c7930f562dd2953cc310f562df20e4cc230d42305202dc05b0391458e02d9162a317016c8c5519580b646528a9c05b22a5002602d80089c6f016c71b471180b61c4283dc05b20f51db602d876c9a97016c6a54d9180b636426e2c05b1b89004602d8010801f016c007401380b6004a36ec05b0db91b6602d86d89a77016c69d4a8d80b62a32692c05b1a49324e02d8c92809b016c026404f80b6013a033c05b00cd4a9610582c706894a8e3df884b0a261e32950c05b0d961b1c033529f830241da486c64512194a76169822aa023016c0099010a537333c63e926f10fe0dc294ccba70472307294bc7310e6a164c2f0519380b6464a94ac2d30312110a949c0d9078a0d5a809c05b0026404a76fc17d240935fe6bf88e711d230826bfcc2311da311a6bcc8e711d62f722d4c1b71dbd12066bf901685830e2411c87970e7208243ad8a15143e333c63e891313322c0c3bc836d06e21d8c1368345069216a40ce82c1090205bc4958d78a0bb417431752918c2e186c32f84f2a51f016c36886d500cd4a3631f8de4a5174a2c62888a318314a2e44f88a9182d4a26624889f18954a1640287ff05f60aca214d285118210a445f92811e5e2f32943c05b0022003c00989e0a50b22fc9408f48a5070be4159528180b61b3438888c0a4ff061c1ab527d97b6237c620527ba11a313293ccbb711be2f2293bc05b11ba234c5c68a8d1731330e02d8cc2a4eb016c74b876ca4e71f6c44e527180b60f445cd918d172a22743e88b8f102e2e644708a8d171949be11c87a30ef146361e8918ca4db14143238e6524d72c5c31852698b6e13042ba456f803215bc15a526780b615ac03386c502961a5a932c017020548160d69204a4c705441fd52618552200292fc2f310dd48ae9158b94a4bb20cc5c951eb8fb247aa92dc5f90eb548ae9158b8ea4b30e645c05257863e3bca92ac78f10d9)) (q (ReplayFast.packedGroup 6 0x170411386eb10e20c842338efd27124e5c792c8d727f22fea240c441064a3c9424092f7001e47cca07c8d3202145d6521917514753c962208692991b3c945214c5f8472323262bcc5717620e1c5ef4c5798ae317aa01d3e9117e500aa06ccc308f1502e46e8c20a813312c61388f3189d500e220832528064f8c55f8693280f1c1c24094058faa4e82a01c4410d355006009800f27ff3c948f953fd901a27fa55fc013001e2afc27b53fb8a0a452a9fcc8d717d230749118c1aa7ef004c00793f5a5ee45d48f953f39552231a9f4c8bf27d14fc69f888ab114e2f129f8cbcd115e31129f4d3e926b94eee46a93baa5ff4bfc62788d5188d0df6058837ca7df31245f088f918493c1e7838bcb115e310a9f6c5e5229d4fae6198c0917ee488c61e53e986020bcc9e98870a7c713d427c8017157d4f4e29c859109f1110e2c88870856f018c032844284a7094c9ed8011056e4f4c8fc93e2a7a71d749e953e3856e094c9ed801126560fbc463846905e60c0400c93e327ca4f229f3cc511892238c5f053e58faa21c42c884f2a7c70adc99583ef118e094c9ed801108d249ea15bc25327b6004417c8d7d056e1d740fd53e197ea310c61d8c4916be49b45d9515f986e2de45f88baf22be2d6a9efd3df25ff234c97f526d81e249b29efcc5127bb236c62453db836e4f660d78696a7af4d74647c2f3060221c215bd1f900fe0adc00c80152656056c1be8063277a13ca15bc25300320adc647875d27a600440ab81b70d2a39542b582b109e220043dc87cb10ad4f4e17e9359855607ea647c2b704a6006427b844109ea01942c88c9b0a7a323c0db80111afa0aac23493590fb61f549e48d9d156d4f269cb8f4d273f23549b35359836e0044234935924f54dde1939120a6b3231c1f7869a991f326c647869502ae0044234927b0faa1cb49b647838f064e7a15bc253279214e429e93d30eba1f3c3e582b71caa47e4008935926ed4f5657b88ab179547e618091f8856f0adc9eb81b727a94f5e34a814b27ab00446be82f903f54f4e00c84f70882018c15b53d198a24f3e9e58c32a73f4e7c62853cd98a24f2e40b8c4aa793006427880630b1a0ade15b8325836e06bc34a42b7802a056c34d4253864a094c15b853d010200547db837d0c2d4f1e5e0880d17893f769d880df042e019a1bec17902b50ade0408325010611e41298fdd0eba13bc98082b70e0e4eb49c942b79dee0204041847d111200547db815b110e018415b837ca74b316c5f9863f18453f76040832500320054279806302b63eda654c8d71fba32a49d253c5987a386c5fb53c39d064e9c9e0c8d718354efe5c688d717354ef629e86169b470ca46d153bb987e30b44068c48a6f32e445c98e65170d094e00c93790eba094c2b185af0b72413c278853d0f961cb49bb53b9826204cc0bf80e4a76f1d043bb53b58bca300a9d9cc010e822ffa94cd29916e1094e9bc875d064a020400c801504a6413c031815b0d321c1c45f93ad8f924e86476853e84a70c949bc8081010611f423c875d27424eb438385c10ffe094c27593011afd4ec696593af87620d529d4c5e51775094e00c84f104a64ea29d6c0810032005434c815b00c605ec0bb84f10a7a14e439788c71afd4ea60fd8065056d4e860408325010611e49bc8019002a1f2c66184f100c6056c34c939b8e0e4e4a9bcc3250106020423e888726f14d969b28bfca6f30c940408015003213dc031815b0882020c04084790d321c1c3c2ccc32725120638393a0864b020c1928fb707e612043ae87cd0f6a4de2240c7851f6e0fbc463832500321124262878f27361f543eb87bd09e601942c6859119361a4c3758707275207f411690f3110e4e5c9cf8fdd17ea30c45be8bb316be30ec11c8395008612027eecfdd1433396450c8e430eb64e929d4c6930f7a170438386eb19361f5c3ea8fb707de231c1ef84490f1e4ea42338efd27121e0c9cb93ab1fbb298c46888d71fb94eae50c8e43274e4e929d4c7d70106145a9d3ce5927454e966158c2917d6141470f53a38eb620345c9820916ed4e6e7db83ef118e4e6c2dc870719364e869c59396a73f227c4538c42a73b0f1483b539b864a3edc1f780190d26158c27987bf118e4e369c6927aa72b3104617880d1899401e8038c40a71f30ac4198c288f0b0c9400c87850faa1f2427a4785864a00649ca87cb0f9a1ed427880650b224e3c192939500321f2c278858d0f6a1f343ae80830f0a1a641f981fb04b6119c93dd32524f54cee99d8c50a72b0c9400c84f7088213d403285910f7e1f649ca5393a7224e2e9c59392a733313461288f717c14e5e7418c50a72b1a4c9c7c5c1271d4e4e62688dd18494e466138c4f11d231429c7c0830a2e4e36233888aa717234c46b8c228a2f0c84438437d83f60df444543258106145c7db83f3110a0c949c2c75d0fa24df2192cfb707de231c19285b90e0e326c9b6caeb0a7f4e1462443258a2e4db44428fb707de231c0a883f307be006400a84c50d26158c2b884f300ce14f429f87db0c2e0c9410b888715d64e266188af9167630ec5be8bb317320b0619382c0a70f31443798c24a6ff312c3798c20864b020c04082d5064a124424a84671dfa4684070536d8a2e020c00c936d0f9e1d743db87d109e216349bf538598a223846125383989630dc61f93812213) (ReplayFast.packedGroup 6 0x1b0c041870aa10b179468c505384a6165427c8dcb27a6414c0db93d7280e004a829c2531ca711046e58abf802e120634e832582fa06bc0ad425384a6120455f83250eba47e48298e5309ce4f6c27684ef250645a403e93f70f921edc2f0885710020aa403388950e16421430b5283a3f232b4964869700fa0aa41f7880105aa21943bf8856a0a7231c215842d07da019c2c688049ca7120419291f904a6414c0db8e530f9e4fda729d053036e120419291f904a6511c3ff85c11ca64fda829c481064a1d748dc86930ad6511c827944e9cdf464c1ad4325957e0c94463842b085a0fbc8298066864b0c949ed8abf250650748b4848104a6503c26f89ff148639bc9fb540fa0c61a6c1f98804a5074f6c55f848104a646e465686970d2601ec4ff807d07de418c46391f31476205c00d87d5281d0c9655f848104a6110419291ad0d264a0c3ff85c1002650bc40283ed118d50be27a807d27ee4f663ea87c310ad4a0e1808c6b00f52afe45f8abf27b2139c12993db090247e4a1791f90d2e1a4ca1f815b0ae201840bd9283118e20045218a3b11a628f4729c7c91ca54f662408abf23f2094c9ec81b71e12004c00793c90f9e1f2c00d943d117e47caa1ec1b7001e239c80853d989022afc8fc825323724f243e787cb27b250fc45f943ca87f3bdc007543d948628f4473801aa793511c9e484f0957f22fc2408abf27b64ef4a0e825327b650be23e888727ed4ef6349869720c60df49de541da3f2120255fc441064a39748808441157e1a6a9e4c0652509397618087fe890322fc12984810eba3974a0e93c9285e139c995942302b24fdc3e49172a85f094c240875d1cba50749e4942f0f921f3ca2391ad22e6004ca118707274145ce5219173147550be12984810eba3974a0e93c9284f4fdca11ccad28561a4aa0ec08305f20bcc72a91ad0d3601ec1f7815109ca50fa8b4c00f0b7246b272ec8bf279212048b48e5d110e11f40418e55283a1c2c330942ea83b509c823c661275939769ee848122d213bc27684e7287a4f243ae8253098a1e3c3e687b528a211f418082f300f650743758e5d27264be443886170b8a1c8c05b80d1208e0f6c25483ff28462fdc3228cf89cbb4b2c72e541da792507423e5451a87a4f24129846d27ee094ca1e848122d213bc349932b1caa16ec2d7942b029e507e8588066921f31045f98c3916f62d743a088330a0a243a67ccc4f17ee2dfc5cd8c3d16c214146b9804319f14dce5f78b77186a507c5ac51699e0e50f49e484810eba11243c7937308fa020c72a94510f921edc3e887cf00a2225c44a86930d361bac1be934522d204c49f093ed11aa516aa2fcc43176630ec70b8b7ca8bb2864628545b987e2f1c5d78c3716f22e549c083290e8220cca2cc38913d14fb65e68c451812312c5bf8b9b187a2ed419493eca8a34f249b9847d010639541798301287a12043ae84c50d261a6c1be916928a24f72a2bd36d18a151463758f070f1e1f2c3da88710b8a514ca2a8c0517e618e4a28545591a651546215453a892514aa2acc0718762fd42f292d0a08f31045f98c3916f62ec45ae8741208d51466028bc918822fcc61c9451172d514e5e68c4518122fdc5cd8c3d28a30ca43a09340a6e750f49e4848104a611b444393f726e5513e3e593dca7ef4e4c38393f6a89b1ed49ee544b8c8a18ec5f25449a8723022a23c58d097e13c29eed2ff18a24f7462653738d2639542c684bf0b5e13c429e87cb26e55116965835aa887427c717543d917e50f2a20cbc9172e0ca41f2543f85aa019aa1ec48124f650ee3e493e7a7ce4d9e9b3939f11de2f8aa1cc63917ed50966228bf7189630f428285e50e8220a4675541f8a0a40a2a00d3a9176e2e745dc8bc316ce121c5a453ff98022e8c5f28bff169e49b460153c981023954192536d988a28664058c4a8903094c24093db28024cac0ac83ef02a2231ca158693143211a49ff90f38e162bec2e085b309c6019c858936c94331204a00825326560564a1586930dd60fbc463815107e64f6c22484c5284a11ec24182f300f6137c271806705aa49ec44293c91cb207f43c1878f0fae21c411485c521e64e5c50c8bb317ea30ec5be8b5f208f08e48234a1994322364531941ea86f20cc46853ff8e0e004c9ff542b9caa12fc03e5401917e50049ae520da41a2e0aa13d4270d293c7630b837d1e39497692e8b90a80312049ed940108fa0c04a0e942b05e64be4a17542391a62f2c6218bb3173230ec5fa832f071a20cc322850528460d1aa1acc4317662e6461d8b5f10662c9ca19ce4911a150c65da838d173550be995942786fa185aa00d42b284e4f6c129846d285e1c1ca00542f890250ac86690630d2550ae9ed942b08fa505e041830105e6505a654d3c3277e285450f8ccf133232a4a16cc33179a2d845bf83a1156150ae4439392a8531cec5e2542788ea5096443927aa847419c4c7542197ae2364619541f91a22f6c4198bd8a83b020c72a86928a2b12f428a541b8166040a788c8d31e21506662188331875505ea088870a6c34d845ee88f1184150565f58ba9185630a49368b54a8270f241ab54118a7216442ef4481917e1202a01c5e519d51206240935ca7f3003c00d53e9a226290a240c25328064fa424083df08820c949e984c50faa1f5c3de84f509f2004c03286930e0e))) (q (q (ReplayFast.packedGroup 6 0x200430b94ab0ae252c4a5682a327ed52c61568800a95f11043ff4fc3829605547e18066a95b019c15980d500f552ae3498e330d35528e83187e3293f21143ff4fc39f8601e2909cc3b1bca2fd273ace752425519e22c8ba29c6706c41be4263a82e098a13cc8890fc60ecca3382790705098e262878f1c661bac9c983f3293e14f429c87bf0fb24e549cb93f124f61cdc0dd81d904c53c467888c4c84c739644698bcb18622abc57c8b3b1876310c5be8b5f10660eb43248893149a29445258a53142e32dc6848d5d222a359c3ad8b0311a21424285826308ba3e4c8068118a93f38cc9c983f30dd64fc43c784f300c61644a4f94a30f8239649cb927b063e21c44138f1129532fd461d949d1b5a529e72288d0a94b19145a654a38e0e1c243f1927b20a6528600893f6a0a72134829549f8e0e395438488890fc61a6c902842b228a49ea9e3d3c7293b2f2c22c8bb2a78f3c6c22c93c69c67516c9c983f328d52a9609a8aa51c6604c2a4dc3f3272552665e58bf5187631345d98b5f065e11646d683991972329aa46cbcb189a2ecc5af832f08b23c7c66e8ca6a8d714f429c872ca8b7418c27985950d2551661048b98a82f22fc9c6c6c91b95414e18b88708857003c0ad43f38d7e372a1f7c693277a020472a432588962f5a129c4c50f1e11241298595064a4e34a2d84bf097a3b2c82983ef0eba138427387c90f6e1f4444386e300a251ac030842b002611ec6a1841f1dfa1ba4383869d0b860fcc2e287250e520b5424891a1282e332c46a8c0717ea2df45d98b9916be0e2431c8b2701e229e2665cc3717e22de45d793b519962d6a415d459105a20ac61a5459986e20cc61f5417a8b22e6a215c469275a10ac9f343ef864a516c7658253291a1b249ae8325271a516c129948d110e4a8430986bf1d96414c00c87d7282e11ec20f83ef045243ce1e3835687df094ca4692a1064a4e34a2d88871d96414c25f84bd0d7e505c23d86c90d96006400b90f307dd5236192945b1d964e34129859509f21f54a358c9726b951ae64980670d8a4e82a2dd38d064a094c2ca948328b651ac3ae87b7209e50bc950546b84a616549c6948328d613daa2dc2530b2a4e34a41948d0eba516aa2ccc3d17ee312c5da8c4516fe1d042828829064e5162a46c2530b2a4e34a41949909ed520e3e487d509e54e36192825308ea4e349ee53ad85f20bcc16a538da71a1d7419293ad1d96414c25e84bf04a616549c986c500ce520c1f7c69d07e60fbc16a886929194e3619293ad1d964e32a4cc6c926b93b2e25f880523f231ac1f9869d036e3b2a9c6c253064a11d49c6935ca92f2ea41c68b8ea71b094ca0e938ca92b0aa4402538da71a0c9423a8252a71b094c2ca84f90f7e4e3419254939e3e5244469948f180d5246604948f8c763972a46c2d5191e21942e18012a75b094ca0e93aca8cb1f343ec84f2a0a706dc8295399a8ca4e62a45cb9917662c9c5af5465a8ca2f7c4788c22a8cb23a44758bd4a75b094c9d68dcaa85f47e41548801100a15c442b54078366374223acc9719250c961298595064a1d7423a91f9280e50bc3e4945ba8d6413a81ecbbf173a2d9c5e68b8317722f0c5a482390de618fc81e540788f23c240db8012a75b37343e587190d864f728b4c68b0ffe170442b47199b9a1f2c9c9848b9986521a240c1a90e6911e600b8573090111d6192875d04a61654224878f280e1bac0db946509c2139c9f891690f921edc3e8805108f21c1c362871d0d861c64009806705f20bcc16a8475087e11b424593ed28b6468446a943488eb221c965847488f306dc385808308f2330c9d65487a90e522461088e317a9522647088e517b9521e6138c4b11f22f8aa42cb7f173641345b05169a8ca501c0db825322d24f740db939329071c1c38d8c8f00255206a04947d28ff311c4708c22a8fb237c46d8bdca8f71b14033542f84a65074a1754798bca301aa03c253280e5192a3bc6391c5d51d61ad8355076a038aa39cc0517e618e46028bc9188230e45cb85e51c5e1d04194909ea8e3234c5cd8b7f18120e8c72e546fa76249eaa36c18703120d6aa32c253285e5194a35c6c928d31afc9d0540d81025032a33c3b306b15196129942f0d920c9435f87c92725518e0788b48a6f34de45ca4e6598862fd461d8e65189150be192875d04a6165434f878f1b9a413c3e987cb27ba1b0ca17546189261cd2a17ccc327af314c262800927ae50bc6118c4711f22f7aa17cf331cb94f5e6018bfb11f22f4272ecb131c5d394e197914e9af335e45f088f518912afe1da8358864b094c1928abf036e1a2c72e8e5318d63b2e2e080129ca70c941298abf0d1639740db8e5325421b2435f859509e64e840db8ecb0faa4fda729cdcb1e12004a55fc253157e394c35f86c927ae4e82a02d20717953b2e1538ecb00214f5e36486bf0faa4e4a889c0112225101e20684071709444e8f9800f22250c9612983250d7e50140db93d7285d51469658356a80b094c19286c90d7e50bca028253157f16548318abf09e5513e9cb943da87a30944728be0a87b236446b8bd4a85f094c192941d8d92503e35f9392a0ab4154612540d810611f2a03c017097e1202941c6411849414e04081af1caa1a72192c2530882372c00b832520a64a0c34e53d78e16020c443847ca50706dc8b4d40d036e) (ReplayFast.packedGroup 6 0x40f446b8ca908b22e9a6a2c0831a894d863ea90632906165444a9200812f0cbc04b5201a956185a57fc89726c20b4c1ab40e1a742098c9f6904707e6198484c80e10f8614e2070c26327da198484c904707e603843ea853881c3098c9f686612132411c1f980e10a73418ca5540e184c64fb43309099208e0fcc129878f0a721f6c274943b27ce221c57f946b0e6e1bac38381d703b2444c03380e1061e005412c93d127aa4eec73a82a30606209c9009469187630c45be8bb3293a1ce4104838911a2396c530546991aa481c6168c3716f22ebc5ad873904120e2422c8ca71cb62672a1dd3ed09d2098c330909904a6037c033943b078e4b2c25082cf06a950ee13193ed0cc2426406f904707e6467c29c90eaa7774eeca12d49d28694fb6131904709ea1f0c3ea8dcb088239a49ae5047a08e380482382630f9e373445f51b7a84a3022823c2630f9246dca349046a6c3225c1ac5047a36e13bc13187cf0fa21edc3e493ed26c250ec82393ef0c2d50eea1d8661274150ee4438e752202178430b80b7297a1a5c37593a10e6e0764a65915f11aa30ec5fa8b7d17322ecca1d8b5ea2bf2fc45ca8b5b0c8e457aa65cc3d16fe2fdc5cd8bb516c250ee11c8043071203c43238e02a7df52ac9958e5501020df29f6d1b709de098c3ae9361078e4b2c1aa4097872a025a734d4c9220239a29b0d43b04c546de13187cf0f6e1f243ae904f1b9a532c8db5205a252103482651b79e0e018c3e794471b9a1f4402887b70f921e3ca1d936129561a4c34d8895110e225c375920502624fb49f091b711aa4ed28dbd1b727fe23545f8863927054d863e794470eba0f1ca558358a0df30a45ba8bd914be2e4282acbd908962eaa742c4a1094a0f4c0ee49e9a0aa308238cc7c926c24fba15bc35b06aa0f34071426384c60adc4f486c90d861c6267ccd0f1c5d27a615b826327264f7435f87cb1b991a6611c8e84856f22fc13184c50f1e1a649ee87cb0f6a1f3415b94f729be4e2ca6f8cf9179231045f98b7b18722ec428288330e821164197927b13d241bc1c483950c6a2e5c8cf8b5c99f3537c67c88d329f25294a46550981e23daaa6fcc4f188a30f45bf8bf7176a1d041cb86450a0a537aa83c89314a232dca82c8d328bd537ea6f8892a9ef098c9ee87cb056e1ed43e686991e0e1e3ca37938b0f1e1a64783826327ba1ed43e682b70f9651bca7b9503979231045bd8c39180a2ec41978e170e8217947f854f789e2164493d94550dd633a2a37cbcd188a30f45bf8bb527920cbc11c874129ee24da98ccc1f11ca2f6a15bc26327ba1a6412982b7272613bc3da87cd0f961d74262878f28de49ec67c8bf3189e41bc31a86470c2e2d7406d83b903b2402c6c8506f988230e45f985051c3e28a467a890f0a4e198c0ec906e99f333e44698ff798762df45fa8b99188620cc3a086450746141498c4cf9979a31445bf8bf717360e8c322840d0652224c67c8a4d0cc63fdaa80c869094d529632494a4a9f3198c8cf42b7a726098c9ee87cb09e21644a2387b50f9a53e434c8f070eba094c15b94fd24f633a43759455179231045f98c39180a2e5c194874129ff179431c92aca9fb2f346278c4518a230f45bf8bf728924f245cd8329074639ec5268e38856f0adc1be86950e0e49ec1d894fb062e21c48dd8f13015e0e0aa7dcdcf1ba20e0a8d4cc3d18122fdca2493c90c1246a44f342b7957e19e415b4d019a023ed2059c0b3007553e634c80811caa409a7ebcfd7179953de65b93c4a9a72f2c5df86b317754fd60da93f4a95b114c5db5375a6ea313a9fac1ad0d294f262f28c088d33098c34c84ef27ba1d7412993c92726440493d93f5100252c4a698697295a42c4166831d0e461292a56c2b3295a0c5c97c8616a7eb212495593f4a9a7534c6c882a308554f26131869909de4f747e19392a64f4c9c4004fc38e121a5c7e181a510c61cca34cc26327ba1f2ca2384f127921ffc4028591108e0ab49c987090d32069439954f586321292880c571220153ce15194f1861e0b5286dc57121b553be5cd839f17c53f2e7e58bdca97b52f41be43b387660d52a65d44709e24f243ff88052992018c00a94cb0102215aa76c5710e0e1a4a57fc70915fd53ae71a8b56a9d3308447a8bd4a9cf2fec5c68d4916a55396a728c050c7a2d72a72c63b0c922d3aa71c3e907ca0b8c14f54b3914a52caa70d06714953b9e0bd8ee6a9bf2944a6eccb724dd536e282926ea9b32e846f28baaa9af0cbc55d54d597fe2fec9468be49533061454c54d380c2053c03d82b2841b259c10654d1865e2ec2057c0af0075098ea0b8262a99f031401654cd87860d62a65c15b055a170434c426384c64f72989d313175153263ff82fb1009531e1c683a5168d53161088286a9870a8ca61807aa4032e649008b8ea987090c0fd54c1980e2e646a48b5ea97f2ad409883cf03bd52f603f88571f8552ee0aa8078a97308741aa54b786261282637cc6f18350fbe1f7932b1c66185aa5ac5bb1ca90ade1ac835b056e126439b4263a82e098aa4dcbb708a62e72131d49b24f6098c81390630a7a4e4ca57c1d121f95196384939284c749ec13194af28ca1f6418f80630b1a13d4a2d869b29563a1c30b92ab25f24e4aa59c40d07d152be13194af10924aac42393f580224fd2a57c263294614f4a5784e9277a)) (q (ReplayFast.packedGroup 6 0x457c9f088d51af351248db4a4781c201142628263117e07947d791ad04a22214813878f0f921f543eb948300ca16441168a4728d2020c9be4a4787be0aac00888870e0e4e249e18a15199e231c61e8bf70a0a3822463c8d7183e4a6470a8c1c84a328dc5218a3b11aa35e400d41e584a60384128804504c6291c0f288c7235a45ca523c7c90faa520c83184f50b2246b45218a3b11b2235c5238a410cc23aa48764e4f91c2306a71bcbad10aa2d626bcc7c927f92ade90a8b8e87e31634a41857100f62adc40041e584a6038412881e507e2079412980e104c61634348844120c64ae429e8617030a43fa0f2c25301c2011413187cf03ca511c2c6869107fa4ae4154889521fe06146a54ab790ae4f643db9062808b094c0708045156e22fc0f2927b0b1a4ae255bceb911922adc6569174956f3ae446391ad204e4fb2463c69107ed0fc68d693e884a3326c348851683cb1a6c1f88804808b22fc0708e371f5e1a6c0a890270dd635e412888c703ca393c1318253098a1e3c9c9927b0e0e0044155831707ea107c033859110e2209c8dd8ab704be1f649cb939511a62abc57c8c3b17ea2e6462192d10c8a398c28285f10bde28a465b88ff19ea294448c852d1ae6011271bce4f01c2516c349946b088238dc9c94e6f98fa2c6a727c8bf04a21d744638d7901c2094c7278faf0d36409c73782a507ea0b44445943b1e2b16cc2e088709cdf0544033859126be4e4a727c6931b723954a5a82a50b5e0fd416888709b731a4c34b858d1b3b054403348c781c2508c7d791ad204e01ec45f93f6885b46cc491425184a2367421687bf0f82528a216c25101c2094c9ee877f118e4b1c3ff842d0b1a019a128c0e104c636746dc87bf0f8213d483184f328b64cac8d6902700ca08b47278251118e0fc49b742519b3a03846dc87bf28b6418c81382630f8213d48d68e4f09e60194116939b04a139961c4804301e22caa727c07b27ee38de71b88c89b7336749b54251a6b209440084d9d8f6a35e645f93dc9a7330f45bf8bf7176a2f8c2438b60991b399472794c095f7312c5bf8bb50fcf0c9c8a74719986e235461e4673a8b22df228bc2b107f9098e07082530ce6098c2ca8613254209e68c98db91cdd098e13188950ce6185c06b871901c2098c13c8d9d04a6145ca2d8afb04c603843398d9d04f21c648cf82530c2e145ca2d906319364d7406f8f1509e60194813870b010617043eb889727ca34e419047e5a82a30b228bc0d701be09e428b47198ce6098c330909901ae037c12994f901c209e46ce851720c613cca2d902700ca1644383871927d21f5c1138efd21d51c6600882ab07ea1074875451789d21f546bc42798eba13bc44b919484c703846ce86730e3214f430887e520c613cca2d91ad00ca16441318279223a3234813867b0efe1c2c04193530a2e084c73845178a2e1f9a9a9c41d273944768138ebf0e1509e63f18279042650aa13cc7e3299a4e62131c6730e3214f407086110fca516c279859100ca418c81391ad1b3a094ca7c826304f244749ee87c126a6089c54a835b083a0f729a9c7070022414c93d51bd97ae20345ed511d8ce6038438c853d0c221f9483191ad28b6409c6ce87e327da084ca66927a8fcb1d742778e6e8e3303846ce93930ce6185c06b80df233e03846ce82530fca1c6488e87bf20c613cca2d90270b224fb438394bd00220c5c875511d84a603843398d9d0e32185c3f280d7223a418c3f3945b204e1c1c8de801b26a628ea8dec213048e4d6288ec6170fca035c06f84e92326019c1fa82a9054a447238cc6170fca035c8cf91bd0e32418c3f1804f28b6409c38393d727db01ec9fb53d7842600441558243062a0fd41a782868e33185c06f84e90e3146f63f280d701be1f742748d79a326019c1fa82a527d11f9606f84ef0e33464c03383f507ee0aa415082a502ae509a339c0e104a61e3c339869f0b2a372c6e691930eba1f4c3e787cb07ee51b40ac91bd1af21b0c9eb467381c2094c9f687e50a7a13d48d684f100c61d748de8d9d284a1c6433954258fca14f427a875d01c2094c9f691ad284a226c3378d8aa84b094c07093ed235a1f9429e84f509e2018c3ae91bd1b3a49ea9afc70728d11f96070825327da46b46ce87e509ea50943ea935ea84b1f9427a80e104a64fb48d68d9d284a1efc9af54bd80220944155877f060550960708d9d284a4e4aa34c01126b23c4c1788870a87700441279358a85728f452188e9148150963f284f700ca03846ce84f504a650943ec942b044e07dc1fa841d24f550ae070825327da36748d687e509ee509427a93d32856018c93d90fd083a0764a3583f501c61c1c1ae849d10e20bec42c542b993645d2a12c0e104a64fb43f28d9d235a4d7e9af93e88fcb03843ae87e50f923bf46ce93e68fcb1d740708d9d0fca3ecc9ee5359a6b200423f2c0e104a64fb46ce87e50eba1f2c2788063235a49ec8dec41d21ba46f23f2c0e11b3a094c9f691ad1af21f94759927aa82f326c03e93f49d4b4ed42f28ea4a7eb1ffca6488569af31d7427591931cde0fd41fb815110a6038c15290dd1af228f29f6c58d0882464c3ae83f507ee39bc0ac885305520a94a1540e1a08e505c07053bb959a2c445e08b6717860b045ce53618f7a4e82131d3f50205038613193ed208e4d840704ca9a84a) (ReplayFast.packedGroup 6 0x5c3ea90630d7e1b2495086cb04a61a74a6694e902b6020403f941110b242c478e54e99e3a0c7495c84a509420f4c75654cda83a1f243ea906304b21a74022859529061afc36492a104a631ac64394c9108e21941668013034a129478e54cb8e7236b2a5ec3f1183552d695c82a91d7251a61148263863a4ae416a4259808a1654131946904b2528e3db87c309f1524660f88f917b50966022859504c651a4a3e82532902524427c84f70fb60962a48c263008a1654a34947d2902094c3ae87d104b2413aa40c48b2741096600c868b0d861b14383871d28764f9c03393f50dc60962a3ec7c90faa13e2a34c263008a1b2435f9361008a1afc36492a10d16094c78e93a11a8a0c7478a94110e1642c40d58859094a5166166880498bf30f45bf8c4517c62ed45e68c5f289f32e434c540ba5720fe2935ce630a0a49aa9fed49526b909661878887094a09641668302a7e72ee45b58bed17421a645e7539b91b6502a963c6c31986520286dd4e911ee23cc5ee4263808a098c140c6c319864df2131d39327ba01142ca86c500ce1c7438d828128761c24a0e90db0d3e094c262878f062221c442692c709f21f64131927b2736129c96583ff070a222c1dc94e527e65152131c0450b2a0a04a1d871b0d8a019c1888871109a436c3848262a58f0a0486d87830dd64ff402285950d8a019c140875d0e120064963541da83a011286dc281003201143458253190e436ca64943b002606aca279285059a0b24252937ca8ab5244627544f8552324c9c9543d8d1a462a140c0450b2a094c346918b01c1011602284bf117e0a043494e879efa2f2c5fa8c3b184a2ecc60385050de60cbc8a543f1901a307a152c6610e610a061f882a5008a12fc128828104a63a1c9d04f2581c62a52743d35d287a020c25f801709c213942f093e70d363a1c792817711361cdaa1ed3a128771c1c384801287e30a941f893a0a84f2fd46038b7d1862309438a8b5ea5bb4b745f543f1808a12fc34d8151204e0a94128870707e2004aa01c1d916c14fb66018baf10aa2d6a1f8c3f127cd4fae20e83c727c50fc61f8935ca7c70fd417784a0a3671c8425150cb97de2ddc5c98c0116b21794a15919087e31d7427283efa57246cc03342a5917e0fc415282810faa1f2402284bf04a2005c12983ef219613e29d5c3170949432e0318e870d350fbe78e801909c61f5c3e490cb110e1f241f79396a1974b2c1e390cb1953089c1aa43ef8f7a1f5c3ea87c90dd613143c783ef0cd232a21f7c7c907dd32a67838ca89e4b3b9c74343f1917e0a941f88f1da87a31446138ee391e22f8a1f8c2810f92011425f8251272e0a043eb87c9008a00643ea83f109f201941138efd054a1ef426283df0dd63c94443938887e3011425f869b02a2138c1408251054a1f24129944f00ce4ae418e889709410a9645f8045097e1c2414087d50f920a941f893e30d350fc63308f1c854b011425f87090e0e004ca64825305021ef43eb87d50f921bac00c84c50f1e1a6c0a88ee307e213e40328227054a4e8e9d193eb18a14e8e72c937318862fd460393ed18754dce46c8bd717a22f649118bce854b1c8c1ef87830dd60c5c0ec8efd10e2209c9cb88871cb24e249d58a6311a24dcc440942727460a9450a8d5d280650ae31c863d1699500e4409402a84f2fac614915716a94dce72c9373284a4e8c50a89530bca0a961528c00a84b2fac5fe865316a94dce72c93fb2746285450e895319ea4dcc2f282a4a7f72fac5fe93fb18510fc61f883df098a138c443935f03b653e49c49397237b23648de4ee3897e1a6c0a887090e0e004c3e48ee327a6225439b542391b22f5c5e88bd9282b48745e754039f820d9ca6c4ee38f7a1f5c00c866109c6221c39b806704b221a44318ee28503011425f82810d254fce78891d791a6224c5e58b99186219cc8eb53e5863e0edc24f4281808a12fc00b828127ca1a6c81393f2a7fb49ec3c7875d09c2139c27287b50f9a4fdca7e93b128dd4fdea2a8c4118722fcc602874127db20cc9b553e5a7ba0a0402284bf002e094c34d90271d0e2aa40bb9393273649ea9ebc0b728894f0e2f28c048caf2f9432b8bfa9bf72e8c6fd8b4e864b0c945e0539b8e0e129418b8012850322fc1405385a5de313c62388e317bd4bbea3e92eea6fb4dbc6278bdf11ca308a9b7d36f11be23745ea536f984e23dc5f1536b8a0a18e4a015359971208245b64281808a12fc128869b02a2409c00c825327ba4e4c93d93f7062e098c82985910e464ae42524263a6b20064375828104c613749cb94552729098e9ee93f724f60c5c131825326bf4ae41fa4281a6b200649fb93dd24f60c5c12984df09c61f8c03392b9258e0a04250535980321d742728067258f49ec9fb92b92365485620b8e40a36f03c458d51b3854253c28bacbb108a62f7a88ec65117d136e62f28de4948f2e3c90a8b98888708245bd43f185de098a152c80d180d098e15082fb0886019a128d02722020796a648012808b038402288bf03ca32b43498db90b1a520c9d0825128d6508c72a9063110a0a94041938484a30384154858d2906094c9f383f1083e3ae20f2c0e1008a22fc0f28faf0d36054481391ad0dd6098c1298251110a291c9f393a10e0e004415583f525724d743c787d10f9e13bc4438051112a225c07293450262))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14145fa447588ea22fa1fcc3f91986454c9be54a1a3260fdaa40c57309861ffc2df93f487f30fe49ee547ba542489c32b54718d2e1a4c0a8856700cd51960ac8cad21ea0fdc34e92a1244e06242c786e88a83489c27bc7330a821cc21fcc0e10f9a13dc88e93fd28e24bdca32911d27fa4bdc0ab83f90eca088c10d86970d3a15ac2b98067231651ec51d43f9a23a4ff497b81572902145c1fc548188d649ea1fcc76514ae0fe41125471a8e2520427b5493878a4c7aa40d3fd223a5194a50547189ee4ff488e87cd01c251c4808815729021d94111821b0d2e1a7493392a10ad615cc8c586e9147a51ee0d9947aa90344749fe90110eca055c52b8805290215ac9648a572902019c0c483faa9030b4c1fd5011801e4042a38c4f701c251c43b2822304364e4c4699227195a51f68dc8a42a8f7061c05a547189ee4ff488e87cb0f9a4e4c93d88d324ee30ec5be8bf523e60e8c0ab846b03a234ac0dc8c0701d2194471c8a4b1aba50462f2890ca81f0044009800f0c8a284a9fec849227d4eae8fc8990a44f1b04a3d51b1a44e089288ec571108e1ffa27bc7cb0f9a03843c784f70dd6447461e8c45189e2dfc3a0939324f61c1c38492f729be11c418b91b127921afc30a861b0cc61c8497c84a505f610749b0d02507f946c661e8bf70a0a19146f291b113f2258441389d3196e294c43893c511261714132852ea61b119c986511d89ee1bac3c187cb01c21e3c88e936118722fcc62088331cc632dc53288d1272649ec9fb84490d7e1c1c384841d18ee18540ac8721275640429b0c6eb272649ec9fb88d30d7e1c1c384841d0c2a47cc390920988d24eaa88ec4f70dd61f2c3e680e10f1e4fdc88e8c3916f62fcc6268c41172e20cc3a085051cc6288c6bb93930d7e185430d86350cc602dc6758b5d11020e8445c8346a23b1e3c37593f701c244744698c3b18862df45fa8b9910660e8c28294e11125447631a8c5b210b1afc30a4d558c72355227bc4f7272536d630a861b01ba19ea63dd0f52541261649589850619167e16992a089ef13dc3e587cd10b603843c7870f0d7e34ac65686930c2a186c31a8663016e40948238db5167e2bf461e8c4516fe2fdc5b087410a0a0eb4021889314a2294c4e98cb71ace14bc2968775266a04542cf857f01de31ec2e54db5816e1f2c3e6878f11a630ec6218b7d17ea2d7c4198505075a010c7318a291ace33d46da50478eca088c10d88530ace28f2788c83319d5397603292088caf195c326911c9b3b2dc460f8e17174d13de27b93928b870fdc1fd82f9056913de3e587cd01c2170c93d8ce90bb64ae427b8c8d9b3a1a5a367c8d91885111e16984468b871f3407086c10d8a019c93d92b909ed14f64698b9889ef222c3b28467044647221fcc2d307f109661e38a9481c3094c07080450b2a528c35f86c926c105f600981570d390386022828104b2011427b85c301c2165425f869d02fa005c0ad81a5281e4f4c27c91fd0a7a1cd22e1c5c3281e01122e1c4f7008a16541298259088213e43df904689ef5134129ce5d04a65044022859528fa3232129d4110b861104022859509ee096472e869d0d861b3c649801704a63c440ad81a5210a1f7c9be8d2529e94216a0885c3088201142ca84f704b2397434e80170d9e3c440ad807f01021b0c64990852906321a842d3d310b242c49be4f11808a11d472ece5d282201142ca85c309f213dc00b853d27a6110412c91fd0d3a1b147884e5da82201142ca85c31cba51f42208259208f47f436293fd00cd397602285952822170c27b825923fa1b14220869d002e13e429e93d31cba3c460ad81a50e69397602285952822170c12c91fd0d8a019c220949526ba01142ca94110b86110412c91fd0d8a019ca4a84f90a7a4f4c34f8253098a1e3c3ec927b2572494418e94e509420e14a2a8e5d0762524c7884e5d9cb239746028b7b185e2e5c10490849cbb51c472e4ccb97be105c5cb45c3808a170c361941119961654a3e94808b8701142ca82592822170c82384bf09c2332ca3e801704a61a740be815b00ce1ba404081a527ce4a5c44d84a305a2129aa78c895252d332e02282811995520e16688c0a8a73bfc7eb52c78d8a1c9c85bd0b700cd332e9ee85c3208e12fc12c869d002e01140be815b034a50442ca806709c200643ae82530f1e332c6358c8710ca0b34252927a99971a740be815b034a01fc040859500ce1a7c26293f10572216493d831d10e2129c16a85c5070a4b2ca29947311160ee4a728893149a343c46994c0992f0b2425045c3992e1d74a088259008a165426292c70fa21f3c8279447002e12f4443869d02fa055c033949528ea170c646c6c329011b8e9e48d388b8705f400b80e50dc601443c786e90f064d149f383ef0026170c2e287250e5204b46658c8d11aa1c646228b9b27922beaa3ad193056d3236603942b19194b1e64b8045258e325c9ee4df18e52129264bc7c92822096402285950f96511c27880170d3a05f40339475192e37c2a3ac75d232651d44454df1a82201142ca87cb288e096434e817d0dd2019ca4a87cd0d3e094c262878f24f60c7495c9483094237c41c294e528aa243c4698e5d9cba301aa74cb6d04722e8aa66c8d917b5520e18e92b9094a12840ec83daa83b0aa46435411808a1afca40941d04b201142ca87c92906) (ReplayFast.packedGroup 6 0x264695c8990aa2f4f5444f8be123e64ae4424831708d248d425254fb87ee0fd40a894faa1cf22ac873551381c2537aa88c78f259653f44138865108e212472591f3176607447095505846e20fc58154fd8bba42c42a0c06703ae1502a7dc2a900cd537e2b5947b8d82165a8d9c037006a1de28d4ceb922cf44749fe83fb035e0042842c56b0b2d317632f908493870b2c62e4339938625f419c510783b2366a87cc1a50ab705dc0ed43398672000c2ad87fb10220a72823c9c909ad408e35f90cca01f18d4a3d87310e5a075c74fc5db00cd31fe5e18833178931a606b861a808b01146618ab9a0fe4df24a0c56b25091c16384869689b723ec4e0441181fa00ea1fcc7430ee9011602293dc86d71914282836b1d3d01c65c4838d174501161fc8253008a01c426d87650446086c942856b0ae6019c2088a3a89b731445e687cb17ee1f341298b9b27260ca42068765189e2dfc5cd83a3223a1e3c0fe8a57068a20046bb88631092293497b88930e1218d432e927b014f49445b04071808a0fe412980710eca088c10d92850ad615cc03380a7147a10460a780d3016a222c1bc8357086249ea053c25300e201143b2822307f2086c942856b00ce15cc445927b11a60ec49658a4301a60d5a038c3f927aa01143e587cd00a2094c3c78071187231345bd8bf3172e2f242069393065249ec4a084111572136c4c989f71c861c141d08b5d03b2029c1c285051d3e1dec0748261201e04aa26dcb9717920ca488e89af14c651041f181370526200441388631092234480886eb08de07440dc8d2b0e6a03fc33c4411972e2f246268b7b223a112446788cd1572136c1c283a116ba076425384a3062e0c74222901102f61c242084ab98c6a18e48428c0489b71414833898f09b5283e48589e5208d25065e48b97065231342068b7b18724f545d8823908b20e24795899d134226b465b83e30526200441385050ef51c164c984db98d23352038c3f927aa01143f487cb0f9a1e3c93d927711a62abc57c8b3b18762f2c5be8bf506520e8c3228893149a29445258d77135a32dc6ae8f8d0a0a01c441388cd119620f440092130c62415c149887d0be20fac3bc81971f2501c62828d5d20ce41946d68e9f0ef6233c38187010e8608dc03890231f2506560cf819488cb2ecca4e8ca2881f103419483e285bb1d1487c40f3846e0b72053c82715722002022c7cb0f9a014442d83f90f1e3c1c022939324f61c3c26d8b3f15662bf461e8c4f179a31446228b7f17ee1d04a6f835f076214143228941106a20dc23280a70e0a2d840ec8ff718124f2450780e9033e065c079812b1bca2aec05b89f5066a46a468789ad098e133c8a488fd081e1ae414b891e941f19142828741121a41a44fa89f912c208cc6878e7b13a6294c049833711260994296852f098e31fc2e547058c8a0eb402180ef1126292c5298d5d1ace18c40cac195022d029e5fb8645187a141457e8b3f0e1e19f4485892513ca283c4a18705220e2d840538ff713ea27e44b08c091a1e274c52985811126172c2978cb704ca4f12883c3ad0086224c52889d3208f14b4297857f0b9511965fb8645187a14141d8835f15fa2cfc23f844908ca06340d0819d0c6227e44b08cb714a64f14449822f075a0e0c5b080fd03b2129c2518317063a2aa496594fb244e158c34d49418c8a14143a08afd1566398c5118a29196e343c4b08a5111260eb45b081d91fee30249e48e7b121a33ac19a833701d2067c4a044db9e0e1f2c3e680510f1e136c6268bcb16fa243c1af83b117ea30ec62188331cc632dc5288a2912c2288c6878c4d0c8a1d0457c8aaf11260eb45af81d91fee301c9fb85e50e06243488389c092832504095490f96fa2f2c61d95051766527451583970472269479544db8f961f3442d82530e961e3c46994fd09b62fcc61c8c411066398c65b8a6507623c1c38088d127ee112435f861b0c2a52ac06b90470eca1a5c1a991b289b7234c5f99167187231044198e63196e2994a7e83b106be2f2478384db121e540e38188d0a2cf191c31c8b5d1fee3012487cbf3187231044198e63145225845118d0f0a0a2bd4555870f00a219f4487810b03b23fdc60285e51cf618bc883c33501d204ac19b8941816e03e43048941098e23fa487cbf3187231044198e63145233d45118a2d0a0a1d045bd8b3715ea2d7448780430a5e15fc2e589e313b224ac8b3910689b7234c5f98c39188220cc7318a2912c22f2459b8af5119e40749fb89c70bee1afca7c86150c6a243c82b881309b553f65e48b7b188230e47838bb1065e385c11c8459145626941b68375070a0e540748b5d03b23604a814ff78d7e53e2022c7cb0f9a0fe43c79513008a1e3c1fc87cd0f964e4ca898ff7189e2dfc5fb8b9b074653f45269514a9fb313c5cd8b7f074631445e6840d065235dc1a380b70c3653f27fbd5111fee3132a8ac645112554464699511187231045bd8bf3172e2f2430a866310660ca4206861b16ba02dc1d08e6319a20d1aa89d3930d7e53f47839511187631345e58c4316fa2fd45cc8c0706521d041d186511c72446c526551191a630e46208bf3172e2f246028833065254445118e62aa23179473d550fa572363a8bad175189d54369508696aa172fd45f286b317d153de1938b8729b62d8aa7ac011056953862f28486a947)) (q (ReplayFast.packedGroup 6 0xb448782b917320e8c8eb42b987620ae4253402d8bca18ec59d8af9155e4ae420e857917320e8c4498a4d1a1e35dc4e090e31022548c0164c8d91a611b4234890e8673129415cc72103b201341298548850349ec00e93930e0e234c38491f3062e301c2f2863b008a30c461d87390dd60a0446f95132a2e212491a876f17960ae43f18bf50a0a2aec19492772596369215cc3170ede234c3c787d921fa2df43368b5f291a0eb423684a507fe4b2c8eb401d803a055614088be803b0a0402288d3272649ec61d8c31180e0ce49ea8bcb02aa0ae46218e190fb22fd4807801d21ce134c39c878f00ce4b2c0eb8b990e660ca4703401d8fb2403c5fa831f18862f2c6038045186230ec59d8af9155e1e3ca9b8b5f191a075c033912d1732204400e512d863e0f0c2508ca18bb603842cb8871191e158c42c4c8d863e54dc5af8bcb16762be455784a91b4a0e141db8b99112639d400e80c5149a102465042b982aa234c022927b27260a04a898c8d00ce1f8c0eb8731057205ec34b42b9a4f60c7c9c995370cf10556469833917964f540228c3118761ce4603927b27260a043c7806502aa310c70c87d917ea191426982b925962e64794c32919d2381e2e2934085732fd4621831d05762f2c9ea8c0718762cec57c8aaf2a6e013c5af801d173254cc15c401d8e720ca40628d73074a3d645268d77101e3ef400e8e0685730c740329547043a4d249d6847d05aa091415c4e1991a60ce45e593d5008a30c461d8739180e2cec557927b27260a043c787e316fa13dc70c81d90c6a2d7c1d685e5112629345288a4b138232dc6ae8335066e541470f91c1143505560328bcb008a30c461d8c070f1e32343f18bf52a7619145cc832902aa0b3479481d122ce1cca794d1b92a82290c955880082ab0c7439c95370cae2d7c6b983a50d2e29340aa85ff287e07f4a794c8d89ee53f40e88847109247ca19cd27b27260a0419c87d91e523234873c5db19d143960a886969e5349ec469939306721f645fa8645063e0a040228c311876107ca9b8b5f180e134c9b18b991ae6293468794c08caf54f4a3e433987be234c0228c3118761ce46038b3b15f249ec9c982810f1e19f43f18b7d0bba13dc39681d903a218d45af83ad0bca224c5268a51149632dc6ae95052a3e470463883392a26195c2a0433998761ce4a8f8a2d1aee343c2f28b3b15f22abc3c18c432832270470a8e17101e4194a6783388caf01945be8c310e720aa4aa0951128d10a061408656938b004c87246578cae1a2c375869f008a234c3c7939324f630ec6188c070e0e1c2436092270e3a0c748f9863b122a2fd43ec876f138a243c23684a5094e0ffc965838523ad27164248f288edf4ae423484a48caf0a0402289c50fc6195c34f88d30f1e4e4c93d8aaf15f22cec61d8c3117ea301c9ea86c1244e0c7c322873909a60aec8738c4328321dbc9658b9923fe288c6d6476f97ea54dc0278b5f0ede2e641e1821d26920d7411780b7225a3852873cbf50c8a2f2c34f90e717320ca42f29442a2cf218c40050e7863e489c36095472596369423c953d2a72290a4e2c281138917fe50b8d770bfe27024e2c7d90cae1a7c469878f272649ec60386c1244e0c744e28c43121e3864336872716be17946f18b992596384a4e2c6c10bba1f6434f88d30f1e53f4423884923e607446cd873516be18d4a46846f0bca4b1c6f192cb24ed195e34f804511ba234c3c791671cb2439c3f1950719261b0c15d831b1b5e4df432b8c1b183e30745fd8be9152e2c945708b8d138a2e9c96991ff1499541e02287e30d3e4e4c93d8c3b18622fd460386c50d82489c18f86452572134ca9b804f16be1dbc5cc9547078608749a4846708d20d7412e94b5802a038a3b7cd73018a1dbc52653498786087414350e7808a234c46e91671cb20f7c3c787d92692324c3618daf26fa2dc460d8c1d17f6439c5928ae1171a0c744e283a31b3a2e9c5118cb705820c9c52889c10bf2224a9a4c7d911a623748b3878f16fa4e4c93d8c0718861b0495c8e190c6a19b49638b5f08ce0eb4a834e198bba30ec3ec8b7d0f1e49440268b5f075a19544498a51196e094c70c8e1ea2cf01148b387e326921b3464986c325660c6c154952b2a7a46d45205349a72649eca899227063e4ae4154953d2a5646d452151678fb24d243668c930d864acc6d782a926fa54aca5a91b522ce29029a4d39324f61774a8986c5244e507c1548847109247cc0ab846b03a24d240dc554f977e0ca45c6554d811e0224282852ea9f74ae4a7d554b86821822aa4d5132a8f0c7c1e192cb0941544e2ed95129f871afca6f861b1f860df2aa2c2a9236a54f451e5543884a52e29b1ccad00c2109410e9362aa834474a9fd53f00214bae00c92eaaa7f2124a584a258ae62894261529180ca1afc69591b91f860df4948553d84220a9c16a553b843a0c6c030806507864b2ca99953729e60d74a1f80e2aa73074439492ab10e154de1e7953583b212a2738c0cf1ce154ce0e88da4aa630604399552f8ad6326aa96c18700cd4906a329241001d54ae2b9911d27fa05f2a94d27f00cd498e9318066a9bf176ca6f5527884a0c6c154821d05a954960708c5caa470cb4642552199363ae42b592b8aa3f20f42858774aa3b095c1c1551b88d211ac8085519a32653ea809c00f2025) (ReplayFast.packedGroup 6 0x4e4c93d801d008a1f8c62880a70e0e1c242ee92f7062e025474140a79e1e330c053939282ab199c8cf40a7814e00747038bcd18a22bdc78780451866313c35f90230fc62fdc0aa8b9b067232345b043398652103461e873915fa2acc59f878f074a19744498a4d1aee270440e92a521ae37d466a891f040638420aacc5102aa0ecc7414155aa6636940eb86bf04a631a40ad8d2a814f4e4c0aa801d1812381c5e68c5115ee3c3c0228c33187a1ce4627878f0cfa029c3ec8bf70ca2134c19c8f2917350ce600e80450cfa3c3c6288e0715ee2f340aa80a7272e544ca9d92cb00ce075c6d240a7981230cc61e8739189e2bf45598b3f0f1e1f8c5bf84f70bba07640538b61075a4f244498a4d14a2292c5298d0f138232dc6ae881d103e0cd419c9455229213340618727123d0ce639c89c1066a0cdc40e86b9123e27642fe88fd101a157a0aac01d1812381c5e68c5115ee01146198c3d0e72313c3c7869f06722e6c206832902aa2dfc3ec8bf70ca2134c709cc092792510a19cc33927251c9e7d1931711f90ce600e8e071e1e0114360922725960c7439387d92a6e013c19c93968e4f3c3c913831d0d824b2c00e8c091c0e2f346288af7008a30cc61e8739189e1e3c3f18b7f0bba029c70981d90e4e2d8402683ad1126294465b82530a9213ec73587749c27302470984a9176a4ce49e491589c0f00746288f0f008a381c9c9801d18a23c3c0228e19244d381e7418cad1c0e46e495c952f14753866741841f055254ac70c83fa814f18d432a80a69e1f2ae493d45fd899a17f44e08337066a23f270cc68f02b24c6c51d4e07995a46e451d82b123513286aa092f714760abc8da401d803a330c55c801c955306dc7dc4a75864e229c39c82090712385c15cc5ff144500b617c83f6803b011400e8c2f18724e4c93d8c4d005a1bac15c8bf3244630149ca87090e0e404418b88490d7e0384534d2f90c290ae615c8f0e88f30ca44a942b98bba1c243839011062e02564248870805b00746268045185e3c3c00e8c39008a30bc9c9927b005a02545f98c4d076648746024095989a227c61c87391e1e408c602951325724b2ca7e8bc9172e211c4248329202207442f284f71b36254c34f8b5d13ce37aa016d27b2726011400e8c2f18721e3c01682b90dd61c1c3849011062e29a43f18bf32a6e14140278b5d0c8e0254620883324d603a4078914517610256384870720220c5ca9b8b5d0dd611e45128b97095212941db8449176202545934a698e121c1c80886bf189a177432f87371e1e289618b884924690ae69c9802d003a313493d8045185e408c3f18f0f20460c7ca9b804f0d7e53b48dc84790d2e516c15c402d803a31340228c2f005a3c3a487ca2b06c726941b9402d803a3014626889f24f64e4c0228c2f18721ce4a89802d0dd61c1c38490112446179418b884917e648d43ec84a9094a1dbc5bd8385089211b45e48bb105030cbc53a402da726544c00e8c05189a227c93d8045185e30e439c802d0fc62fcc27c831f2a6e134c0278b5d0ca60a045e4836329da1a5c09b8479172e031448781d703a2019c21582a310922002487c329081a12a4252838508920d1c80a8da288f30c7ca8995491b4a54cc6be81d72692019a1b1c31f05022f24a9b8b5d0f1e1a7c913953d06722e5c20680c5065218344f389f1199e26645128347147a0e14a9c84a88673489c18f953d2a9236949a484792a7200f2140c281237255149644281a44e54acaa2402daa2653f44328847109240440e885e5095212946cd83850892546c2378b5d1792468c5d8401d803a380400e88d3008a1e3c9c9927b187600b43f18bf50c8a0a0448786eb0e0e1c248f9850506721e0c62194191cc649ac8338cb701d2292c5329145112623441b18bb286731c2438391f30dd62fd4322831f0f1e544c42492cb246a2e6419c8a6916bd0ce62828d730672292c253933118fa11245938bb294d321243318a690ffd243e140927b11a64e4c00e8045005a2fd432286bf18761e3c1d98c432832243c5548b991cc632dc5288d7316be3236331909c95531afc96585db0e6607441298c69155234aa487cbf50d7e30ec95c841d0bb62e643998e6303b232dc5af8a511ae50ecea898d2b25724b2c0bd929108890a0693d88d327260074022802d17ea19143f1831f18761e3ca9b8b5f05021bac383870923e6141419c84a909420c0491a4339870a0edc4498bb314963574790428191a649ec9c98045003a30c401687e3063e54dc5af8bf50c8a30ec39c878f0502506419c83b3173235cc5288cb71b590ecea0c831f2a6e30ec39c86bf0f1e0f0c6d295330942075ca4c83b308da08748f980670baa094c32bc5630b2d0ce66218783063e54dc5af8bf50c8a30c461d87390d7e1e3c34985531cc6288c65b8a2d14a21fec4498d7305260e145cc84a12a863284931428191a600b435f91b91a56516c1408fc28573409430d4281863e32b432b92c8805b30ec35f8b3b15f22abc3c787d92046177432f8b7d0dd61cdc0ec8b5f075a19244498a4b222a094c27d802c82ab08241d183450bfe26544c78a4d1956254c92d8892805b1c840ec92bc803b055400e86eb008a234c3c7939324f630ec6188c070e0e1c2439c91f30c76179418b82810f06310ca0c93f719d61f642ee84fb0a122df4646833907fe))) (q (q (ReplayFast.packedGroup 6 0x221c5da442d803a025c6048c51184e1acc3ea8bf70c961f2461984d30e722bdc5e68887176a0cbc7094097803a1f5c3e487d50f1e4f544878bcb155e2be459d8bf518622df439c9177054a30949c385050c7e025c5cc867306522aec2f785f1085a2d7c33488872ab22eca216c50500860e8488a8971131e273c1388f8d1bea14bc2c1842c812f2df45e588872aa62ecca4e809716bd45de00e87c9121e30c439c87d517ea2f2c84293d50fae1e3c60391772a26179431c93c1110e551421553c1973219cc1949538a2ef00749ea87d5110e3a1a552c0dd079a19a4552490f803a52a415287c9278200743ea94a9054a1f5c3c788d716e22fa45df8505121e4efc4439299174e36141c491771445243e5b8878f110e554c94c8ba716a6361422c890eaab30e249378e5b9cb6288a487c0f1072a243aaa9c0dd0cd2467c57f92a0a95300749ea87c90faa52a446c955317ae555ea0a8bd0aaa700743e4955317fa2f042f288872aad48161949204aaaf1f543e48beb0a0a1f5c5b98ba92a02116411c836316a9554e00e87d52aa62eec90e8bb8aaa7221caa955558a0a4874a918a8f163a2b645b68b89169e0e845588995131e32dc88a88cb2995554e39c87d70faa5404a99d5331bf71ce4282921d16da2e8ca748b4f065e49bc1ca8cb91bf544a6894904c86c73a3c078839506c627f2aa8c8d917a144961979124aa9325844af5545878e4b2c6c94e6596da2e8ca748b8926b239945a755018faa1f5c02883d303b219bc0998735234206cca80553b86520824a9cc953142a3322a99cb4d16d62f945d080f10bca0cbc11c90f12475548e31c8647169d546e0ec866f026646840d984a29b27134c1ab8355016e07f46c954fd83ea00f2a54c01d0faa52a446b8be9243a2fea99ccb7117f62e9c28285e5267152a600e87c927814216842801d0f92396478387d50f1e53f46289419270e221ca54551797c606945da54fd803a1f2484294fd2a234f0461954fda10a53f4406950791ae307aa7ec01d0f923a0aa79c6f31229533e5fd949991ae3022a46c6bf0cc2038430a51a59a1e4694717546791b22f5a9d3c4d3274d421600e87d70f921f543c782a528ce4bb2152c6bf1a56198415290850c2d519e44393c79e0e446c9e3946ea807519c5dd51a5a806182288dce591e0e51bca4691a51b5a52645118bcb180e446c5d951a596d62fbc5f28bb9174217948d28e16a93336b45118a2b196e269453288d12932179490e89c117520cbc5e0549997762e8ca74832f06ea189c49b548da8d251f463f88330bca14145bb93391759497692e8b9aa8fb2fbc4198bf6a8d330044198c0888572f2c5fa8b7d17c210ac5d952ed986a4bb461d545b97a22f945d1842b16d9515616782d309492c4e31d8b13229151461f88c24a87f2ecca0dc8e9174d500e0b88338a7ef176c3608ce8a77b176c965536387122e5a99cc32f262f3fc49374edf8d263b7c34e530781e20e541b84f3d9fe63cf23eec0c70fb9441607a80bf22094be64d783e4a5c74b5464952c78b7615da955cc37254b2f745d7869916f14a4604080170ada056c34e52818e722f6293bcb8f0e722e42933cbdd08022e5292dc5bf0b76130c03e51ffa44e1a5a8ebd22724ce1a4a8d4c2dd124523be61688ef17ad468e0d481b30265459e1e19450a2370cbc88d5159a76a3f0c5d7512d8632127a505d3bd1415439e5e58c07176617941978952a13b301c6f58b98a01f403c61c442b8a0a069634c8cb924dd05de0d28177085542160d2837ca05f2ffca748dfa881f2294207502390022a743b250158be21bd463a500f8d322ec223cc8af08f13f0e19789c09f730e8c5584f4f8c76301a794cb2d2a9a2c6270cc011002627fa63dce1917d51a363468c7a9e1f186c54a8359042e4a82735c77906d2254a70ccc291b722ff2703cbc317724ea46f24de796e62f5c34c8ba898bb075c3994ab9879e129a505c69706fa186a128c57304a117f6a418800803b00742fe804520fe50224e4c2a918d2321c51d47dd817e29ba0e2c1910389011600e80450fba30b446d8c2e8fbb007402287df0fba17f45058c4711c62f7c4708c23139240ba505c8db25de4e6c55c8b5b0d8635ac5ca83a50f1e03844648c5d07fe108c6018bc7018a19541948de693931b0c0708a0b2601247648e89c8997f2e0c1d28b4898d30aa48da4af391563d3a55cc3cf00961b0c0ec866d1b6e13dc383870923424cc46e84a698d9a22fa505c5d721091aee94088be8bfb00749ee455faa424fa21d9c243260d0ce602c8a0b0d750c0e61b92e3185106060bf818106ad029e36085d70e59007600e8cc31572007600e939281430edc2338382812b0284065401d803a02543ec8bf718a2029c37580451866313c61e878f0e0e1c2497b8645244630241818af7179a49ec1d98893070a157c5cd94310672500c998455f8d7e1c1c38492f729f22d841cc8bb508da4514aa48af328364cac63443b38d7e1c1c38492f7062a1f645fb8c3d0a0a1914375878f1496419c129882714d10c0e04a801d014e1c1c38492f7062a1f645fb8c4f0c8a1bac0228c33187a1ce43c7927b08d20c0c4498385094e12840ec841d16c20e945cd430388d22fdc61e850515662cfc5288a4b196e357483393c520ae18c4413822f01d20c0c00682af176a311441a8cbe812b) (ReplayFast.packedGroup 6 0x25c443805102ee0f4c72e8edfa77e2e6272ece75284e043c84288d7267105de4438e5d113a19d48fe86e9223a4d342c788490d3a3b7c0bb8ecd025547f60e98189030e128c254812b281a0c5ca034a0b812e221c72e83c7113a47f45058671009a49fc374911d25d6176428d854aa4ff10c493f4a0b8c6a0f1c72e869f00a219d498f858f26964474a64869d1dbe209c0bb812b016e44cc2e49339141636fc5f595778f462dca99ccc2518362efc6588be90e724ce2505c5e51c4a279c6678d5d2aea235c5058c32aaeb4e1c90945c9a99e301a04bc0971c02039a02ec5050b920172ab9c9ef16a555c65eb8b9f17a22da45ea8b4b04121794952c3891a2d122e5bc8bc7186e30b45ca8bdd1f4a4a92073c09720fe025c00e80e719861f24a4340e7812e41fc04b801d01ce1f5c24540e7812e007407387d50915039e04b80e7198655b661e956b983a23945ec40e7812e41fc04b80e70f1e22fc661956118f31a7c63c556198662f5c4728c1a98f33df439c921f18f254ee5cd8bf716fe4f2473f4c7998f254965f488e5179d31e639c84d31c5e245428289e7119631e290fcc0917f623945e8520591c23072073c6bb012f025c07391298e3230ea29fc38907422d1a073c01d04a6025c07395692741039e00e80e70fa21f3c02880970a7e301c5fa8b7d18a214142f293a127ce221c5d9949d252e08e41b18b5e8a7f14fc00e80e70fa21f3c0288097274255ac894929727cd44a673a878f240a487ca92840d11aa30245fb8b7f22522d82a92cbcd177220b4ab052978cde07641e9929701024682912c74109ed48165ca8bc718062de45f8920516b545de46a8b9489ef3fc46d640e7812e13dc07395252741282ea658bf689ef025c073801d27421afcab48a0b20c6409a073c01d01ce1f6c91240e7812e45dc3f080e728d613da073c0e101cd20665e58aaf15f22cec6248c31180e2df4628867329860ca439c85e527aa2bcc4418a2314c22664a82951f1fea20647af891f11a21c0c4955225812e1e3c33e93a10e1e55b495e8c4b180654ec61644f78a7e025c00e878f0fc24f9cab593a109ee07649128bcb1862301c5be8c5117662e64a6187390bca08e45798a231605489691292bd91aa417a912d3a10cd62de46168baf172a1ce41c488b72449039e04b80e726b94a465578b3b189230c45fa94c31035039e04b801d257a4f9c1e892bd2ad645dc04b853f003a1f6c9f386c52522039aab7c2fd04b9530e624882d18a1325e39c955a820f30b44168c3281cf1b1400e87db244e025c64b85710d1e53c40e881d92226041c07380b527d20844a614c97992e489aab6caaf167631246188c0717ea3144416881aa13b42745af52bd803a225c95e5225a74239d49128b7d18a22d7c84e8de108c948960268e75240e48942e8854909f655b446a8b9b081a5202ab6cc0316f230b45d78b5b172a4f6610480c519a5489673a9207279e2354912840d27b1520660489ef16c14f6660189ef16b54af604b956b27424f9c04b9481003a489c04b87e10cd6325c2b8851b257a4f6418791f9094d4af60ec872925794f663f093d915ae444c40081d1059a12a264bd3f5100a50341668c96aad7221c00e453f803a14fc129956922ed4a4652c92910a3120a64158829188955a635f95678cc21852ab1c21b0ec951be60f8be90e824ce29fcc5050bca408e11c83629b4300449fc45419b421dd229fc01d0a82094c04b90232ace14fa811d0231e0e00742a087d10f9e025c3c788872ac651baab3c7cf112a4b5491386932acb1cb42d7858b0bc1558e41588d5178e30fc3a0916ca047150404b9022aac34ea45b38b9d1692141411c8e8f162e1dea811c01d110e1f443e7805104a6225c44a948125aa1d9410d92850ae215ac811806700fe01ec0c080d3029e4684aafc1070169408e42b9022aa2f02bc54a544f89a62fda2a0d1772a2e150460351a5a89e392a2a0cc31012e312459d8aaf0e1e00743c7867d18a220b440d8bf50fb615049ae481b8bca134c31c94cb1446206c40c91a48a83025c00e87e10a824f9aa8bc09726ba545c04b955d985a2354619555b902e55665e393b517e24e045ad8baf114a3a3c8ac89f4aa2f025c00e95170fb6205c6258c032a7748745f855398ad61b043495517803a45dc04b87e10a82481c57b8739110e0a922a0c66b078e029c2a092cb06aa085c16582cf190e200440284a109524fa4180857103a2003a8bbc097274145b65bc8baf22b245b270cc00f1c310a9640b8b79175e45645ee899d0d31025e00e8097187a30ec8bb82a5285952a61d08450a85b235c60e5177803a1f2404b8c290faa2fb45ff84d3187630f43eb8b7517861e3c8bb88871756116453c9501278323645ec4a7997860cbc31c8b57072a03c453c8e80a2ef025c899cc3b210b3074216c8d71879025e00e87d50fae01443e4878f012e2dfc5fb8bcd18a230cc39c842d054a309c282863f210a2e6c1948209226619a44438bb51c120e2472d513398662dfc104850516c250b402183a1132a25d44e98cb704ea14bc89994caa10b2dfc4438bb5154a3824197823916c228ac1ca80f122c910b600e87c9210a025c619873918a22bdc5e687d517ee1f5c5bf878f181210b4a899449279245dca9d8b9aa2ef14149e48c0918661ce45bf88872a8a545a709c389121f)) (q (ReplayFast.packedGroup 6 0x37eea23875e9b7b3e4422848198ec21d7ca2382a5a9922a7440241e1831606a40f04177854a30c46038c3b179605dc38780970cfa37ec62893d510322fd43ca8dbd2521206662893d518621ce45e592190cd6312444e8791070a0eec1e383d121ce2e6440c8b7d131e3e326fdc2a5180e2f2c0bb809718a24f549f38c3118760c945fa8dbd87e60cbc84943f38c72179439c8ff0864b19ac44e83f3160d0a96192955d064a481c19282a523c5325e3378f6e91df0cbc206838b08a10a96443873902ee0a94192809711de325c44e83d3257a556264bc7390cde556a477c739114a05dc1528325012e19ac44e8385078e0f4473a91fd2442220c95e899915622de2152c32511de0c94903832523c6221c152832502ee025c64b866f1b790a9644382a502ee19ac19280971b7b22741ea83cd102e122a152c325054a478a681c32f0722383a152c8871bf61ce44528d03064a36f41e582a49bf705dc3358097113936f640b8c4b17ba2d6c5d791c71729340e748832582ee025c19283851b7a37ec1dd9219078e0f441e98e751a062f045d48b8f16aa2fac078840d1bfd340e73a90231a064ea45c18b6716922ee4a159190a04750ac8114d038e7222946df85e52856254c4e0950b142a263c4e789f51446560c40e8d0315ce3ca483c8cef2af24cdc5b5903b170d408e5c88b7516ae55545f64dfb910e05dc1928dbd070a025c6fd8bc317824ea45db8b9d0e72408c33783cd07aa0fcc5c18e7516ce48545dc5023976e2f0c04b8b4920462ee43358b06a04718f42698505090e3a3c5b389f50796343c6a48b829bf75054a108177064a408c39c88a51b7a025c2f28dfb079a0f5473a89c1133a288c1f993f30c7255e21f9c5dd1b361cb40948f7b0a9e12f41f94dfb8e7222941c28097160e50acac291251dfe560c73a832f079637ec5d04b078bba1cd4396818303b602045838874a04705dc1928dbd012e18d433588a50cde561439c8385224a3bfcac18e750796408aac1c5e50e7227044ce8a23194e55e45d04dbd97fe2ff4ac183bb24320f1c1e883d31cea2f946de8e64864b05dc04b889d0cd619bc027832517862eec5e08b4927522ee439c85050f2a562c5db8887178618d4ac38b9d16ce563e078823920d1562e44e866b177219bc5a4804f0c6a562cac6c8871739562e3ca85050e7203c4747848720d227d45b392eb845e285c975828c864b05dc04b8325110e29e2aaac5e523230e848c855339b7a2f94aaa8c0894f32274337866b009e561c53c9023a046229439c9533224956263ac834a9da70c7c147829103ea4a7476984a894f32dd45ff8c2917562fb461e87ad08b2134c53c502397fa2ea45aa8beb18662dcc2f284590a0a408aac3c31f051e0a440fa825d05fe0bf4439872b094d56165a3832f2a150c960bb8097110e0c94a0acbd9150b236461e4325913a19bc3358635282a2ff45eb8ba916aa2fac2f280f1065e0c941c8850515095056452889d0cde19ac39c9583224a2364a0a5125a7922fdc5b08bb50a0a4492ac1cbd12afb2364604550b8e722d342f28ff19fe255e2a73c8d916c14d2e1c3838b16954bae0fe8cc8a3fb205c9da4e5d865e43c434c4177a74205dc78e4cb1865e27044ce8e2a993f0b4c033417782ee53cc64f838507a20eec1e991331962309460d8bbf184e2e345b88ba725322ac422c8d351e5532c672e92eb0d6647f264fc17729e611fc04b889d0c6a4d2c6128a9715c22c9460d8bfb177e30746138cb1171a553c20687390bca2bcc4a9894713ea288c4f3898f193e1ae435b95792a1619c45a994e7018a4704826834b16e207f41058a6f063e0a4448080eb008225640e38110aaf31ce4269879529963d9c9a04c9f971a37ac90e8c9ea69744cc04b889d02ee53cc44386970d2639d49a5957d0ce255e45578af91676301c6188c51270e2e645af8bb3293a1ce49ea958187163392abed5792b014d2e44e86352afa4d2c338831f1d5a36ec25484a702f606bc2228d7d05a60a22abed57d2b0330c462887392aff4f54743557d9cea2bdc72e88d718664f24abdd3fb17ed55e63598e5ca9e7025c1e3889d0d2e1a4cabd94f3259615ac2c59578aaf719d40718357259615ac2ec95798ac621ac43a82f510b1038e058817901c553ce1ab812506fa06bc251545b910232541ab53d98e721e5c9ec417782ee3c729fdc73909a6510a9b4cbb5174253cc5d4425997762ff439c945a82ef1a7c443817704b20e141e383d107a644cc8fe8f0798362fec6138b8d16e2307c5d3879714e9096604b8259063e526212cc097113a18d40bb8e591e0e221c34f82591cea44cc9a593c71b7e30cc9b493fa84b3025c0bb927f0dd2163c2c9869d10d621d417a885901020df40ad801504b105de04b8177063e0f44a4cd4990312060c25454998dd2509e2c988749417235c5e64177812e221c50591331cea1a7c0bb934b070a0f4c8fe8c2517f62efc5c68b53081a27ba8fece751cba4bac8fe93a91706483468b8b48a697221c73a889d0ce24d2c6128bfb177e2e345b88b53081a14fc4f7534b9cea39749a593a916ce2e0c9068b490a7e345a9a5ce5d1cea47f4975cc51293a4baa8fed3bf11ae47f45da8b7f07125202975ce75155e2be459d8c3118a22ecc5be938717321ce49ea838919c947f620693be9cbb526460341779416) (ReplayFast.packedGroup 6 0x2ab203bccef166e2bd455581fd040608241058b7b1202247c18f88fd1e0e14245ae87790eea18bc07780769e0f0f3c8f6418f831e051277fc837047a4eda62fcc3d18be1e745bf4ce5a56a4ed45ad937f1ed1150ea758baa82b72f345b08be327922ed419790f11a05025e2db854e803f056c83f815b1986521c0ad8097003e29a4443812084b723945e64121918222fc64982cd190e1b0c97382d11de2146c436884905a64e342a18ecf0ce2096c44e854d0242049c40281fb0d1e02d401c4543917e230464986bb1cea1b0c97382d105a60ffc34f8cc30a864b94672920b2ae1150e43a8543070a33922a1c89d0a860a4200fc15b20fe221c00f4ce5a43e4b94a40957311ca27bc5a5401f82b6330c35d8097003e22fc9738a6915073b3c77f8e590ce222741c28e7527e23c1c5418b1117862eec5668bb7179a2e74379845319c93c1e73a93f128a63c1a973c6cd192623041688c009e0f39647678671113a487c9728385021e3bfc4728bd9150e2c545688b9f0de6339277fcf071839300643a8ef10bbd007e0ad86bb1cea330c04b8eff28a629a495a8cc30d76223445f869f192623041ff82d105a630044368ef110b20bfc1448385003e487a77fcbbb177e4ea45db8bcd16922e74379912098034b94ab8920b18023bfca4052e5971a2e1491ec8e51735300690f92b52ae2482c00fc5e5003d1c4e1a38479131d007e72c801f17462e7c5c08b47175a1004972401f9cb23004389801f25ce2d2a389cb45172648f4653401f9cb2007c2008e870e262d5a972c479131e377a389ce87220a2d4c5808abd16b22d54457847919ca279c4c787131f7a37245378e8a98032e245a792e5180129a6534876ca5cf2f6c972cb27247b22bc8785221929a05128ffccb90ef5479e8f387a30f362de28f3cbf10f3a2daa89cd10304420a44146831304b91ba65d3869916e11b3e14d8df682ef23c4613415b82ee025c0ad86cf078e1ba464b889d0cd644e496586c1282944e61aa83570446038c8ff512597762ffc6048b4f1746500c5f28b6d29d203c4282923b06c6268443e94dc8dd31ba49d04e118be23842881c21b0ec13a0627d91e68dd3025c0bb815b0d9e0f1ca79927f0dd235262ca875e8d9f221c0ad8177012e19f473a86cf0e1e325c6a48bcb155e2cec6038b9917662d7c31e838b01e23144a4e8f6b1d0e2674204840b1a1e37aca608585067135266a48e81179a421646a8bc69d03488404b8c97210a39d42068e81192e3e44a37508598123e2e46a8c029d0323545d78e8116b52a3e5478c089a93025c6a48de1992e383c88e875f0cd617740df94e725c9352604b8c971cea37846a48b1117862eec56693a917062e745e28b491cf618f4062838b01e2251c4ce89f5022a44e41738b1b0c5e169c49582390a0a4b9a6a4c097192e378473a8a8f1a922e445d58b57081a3a0622c8e869a93025c64b8de1151e179457b8e751a922e045c98b4508b239ec31e80f1133a27d41b7862f070a141444e866b170d35262f28097192e10347408b47175a18f406287411106254c4cc89e706963e0c6a44e81881a179404b8c9708b23a1c5ac87411cf6220c4ce89831b4604dc740866b21cd3a0644e918d070a3a045a14e87818a0e2c8814a8f95ee39d45ff8a8f163a2b645c48ba328063004a348b4f081a2c9c1c5899d133e35dc4d68e7b14c6435c66a840f0bde23440f482990e021c0c6394de195ee39d45e68c0917362ed48928b61081a19ac2ee838b1f1627ba367c6cf180e309431b8bb31732056c0bb809718a24e1c9ea949d1d0e383c3af9401098a2d7ca608de1164d3a1ea4e8c3b188650d43a094011d0d1b3e36793a09deb19c491e46cf82b605dc04b88ef0d9e4212477ce750ebe1d8426281fd1c1e50044778b4917762efca6993a917062e741c58d1691df4efca378ef511ae2e9c4778b52a9cf463418f853710e951be6048b9b176a23bc5b054018ce23dba367c6cf1417282c5df46cf812e05dc0ad8e7515ee533c2f286cf28020f4c7b7867129ce0c7c46b946ea9cf5264a0acdfb0d25500646b93bf174e307c5a984591cf64fe64ce8b269b770c7c1e894990d2636ec72a875e8d9f309c9bd8c450d661d047c8944282b705dc04b8f1d02b6301c2f286cf27ce2f8461d8f8d110e424c5fa8bb316be342c2438b7c8d9f4f9c4438f1d02b62e646038c3b02ee025c7c686cf1c1f383c81546cf98a24f545f08bcb0802179462186cf0e822d7c21592158cde3fc20adc1771e3a056c9f380971f1a221c8498d0b2802478e4438d0b0dc63bfc8f191fd97b22f445cf8b4b179e4fe45b451e3910e342c46c86e2a24b30f462287412249424e33783cd1139056e0ad93e68ab71ccc2ad869482b73c740bb888702b540ae3af8761288e40aa367c3291bbe263c4a987410d9e31120adc0971f1a056ca0a4ff187aa22720adce752126439c766934502b63fc45db8bd116962f3c5cf8b85080e03c41c58dfe82b719bc44e83d500a204b40ea81cf02b61d7c00b94471b9a1a4a873cdfb0d39424e70795390ebe1d842788a57190d40ee9a5839116893fc673a8ff117762f345c18b9d238e2d227f8c4072afa3fc446c8bb49fe31794a738d03133a35dc73d8ddf17253e3633585dd0e5a430c9134e918ebe1d84a23822304364a12707c75f0ec2511c10f82152509)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c3ed8d5923664af45998c4b16f230b4a8f8209103e20743ad834b1fea247c7af8601129a40641f25507992e541c44e555d8bca2aec28293812ab723545fb550786760f441dd93ed11aa541aa9cc8a5067631e4547832901fa54e43ea9532aa7322941948ca52a671794a15895f157625842828fc1169a221c0788ba0aa0f4f246a39484994b19ac2ee918d153301348ce40fd992e07641e9866f297e1f5c02891a1026a04cc07e8dd101ca0c5c2368a98951f3024603825b11aa300c5478c0911aa300c18b874b194a541c3a58c0911aa300c02793272a652a3e5fe88870f92378464b8a8eaa0f325c0ec83d30cde1f5c253805108da4682993c7d71da70f44769918c994b0c5c3ea8e9d109220c263ccc790bca4f9ca838ca517c2314461888ab089e2bcc4fa8a611b7223445fa8827283217749934ca58bca0ca420688a512be254c4418961131e26946dc95390cde556c46c8bd7179e1f247678887113a2da48f68ca5173d556e5fb95598faa5556087889caa73541446c8b4b10aa542e4438b9eaa0f4f9c2f283292a0e542c5f08c5111562bcc4a989f5131e36e452f8bf51d9e2df2a85c5e50652229491194f712a6263ca8588d91ab62f3aa85cbe317ee297c7678b7eaa0f4f9c2f283292a0e2f846288b5f080222ac6a38ddeaa0f1794194840d114a488c4a9898f2a0a23645e78b4b0cd603141a3838522b954165f18ddf16c153de97b88d923bd356e3ea85dd1ab5044618a811098f32f4460488ef91b2301a090c077024223bc60e94f7198631e2a7bd13311df53dc66188ef190154065e688d7179523be43e87390e8253dc9d086eb29025404a5f88eeaa03330c19d95010f92383c6218ef3aa0e3112477ccc306764ad4a8088870f9238dc4778c5116be2ecca4e8e351a7e2c9a71bcc43081a38da761c3d1063e3bcc38581b71d855406a888c30a9ef521c39c8f1d14d25582a48d491187d04860908c1d2ada53ce61e8cc311ae30eaa75ccc3187531e65ec88e51879048603b8c79024153764708bcc98f331e4a69ccc3274131e66618c791903282c5e54c7999861bac6409481297e3df419494d318a231e45fa54d38bca0ca44528abb0a0a2fdc46b8be8a97f0f4c338915ca903330c2e44c8199861bac2e48887190151ce6f58b6099034ad46408b53184a2e9c206885499030ca46408aaf16762be46288b5f293a2ecc45595809903179419488a51382235c4fa8a8396c238d45da425b801e004c12d41218242521a461c00f00260044509425b80222922090c121176e096c5df412180ee1bac19d8329243e3c7453488c315063df40908bcf17c631e628288ab229504867be85e514d20ca463c87d7110e04849f88abb0a0a2fdc4728be898f30cecab088bf1b7e31e2541ca690faa221c0908a8291874ad478e83290bca51cc5f18bd515a22c545a58bd711562bcc062888312a627d44cc89e70c5a1ad44ea8deb01d61a7c5378c81118551ce194840127ee0e7470589eea7ef2d4c4728b60990b0c6c4364a698f9229a2088c7d710d9039e2f78509157501de073801f18725204a5f80770e7230bc83d93dd0e7230bc3a08c41180a0cec64289971a3e04445ae8f9113a932166208c2f179241ec626840d0652301419d811116ba0314826834706962dec1c281fd063e1d9c14888750a76013a3abc69f244e181c7f982bb190901dea40907f003e313403b93dc81470c6410f8f0680ef007c6028bc9065217944528953131e279c2068077185e52fca4080e70676028c3ab935b818a27547c1834a8eaf2d74088d1071c1d028ea4094bf003e30145e483290bca22944e089f51106260c4a989e700ee30bc61c8af5166e2aac6208c4f02221d5c5ae81d9220e1cc43998bf327ee18d42ea85051b72140431788cf0e06368c207813701460a6c14c8695125e15dc25589028eaf22dc6f54111a90252fc00f8c0501ce0cec34f92271bd60c745ae8ef110da0764883885928e60c0426284a505a61d9a03bd4bf2902007c5e480e720fe1d2c1948c39189a2294206935b180a17944e089f5126e32dc4a98945131e279c1f98bf3220e17745ae94e5018a41344ea8deb068e0d2c5bd84d50d3e1ae41c281fd0eae01dc18f873301d60a440dd8041022152fea40907f297d532e27580669d2719b42ee8e92a97f007c93d5481803e1e14a4046b5818e1ad430354b3818e181aa40c01f26f9070631b81c0996322ac658436b8f3e0daaa34c04b28d101762f2805c9d0f0c9c74352758f9649d2949c431252551be3ca94caa59b179c966482990b620a26e2ce011b8936be6d7934f8db222fa40dc36f01ee03d49a741c1871607023d3c7a710353e1e4568f869ccb1e5473253418c724d02920c159248151a633394be80bb192c02e545390fe53da2c0c6390b0150d6a808c96930b02344c253e388d24f8a889c013222544862f29120a53708e494d53eb88d24faaa0ac7972a09098e032826284f3019413c53ef8c264fba8c8c653232138e63288e38a66b1d0499a4d738cba35ca966c8a3259938361938e0c9f0337147c04db98c7236e29a4c319269120a63b48828a71b0ca4a594da3914a368a998c3b726614ca63c98892a5cf236c99451838c7e460a90bc5dd242d40861d19020a3db0f7ca29503b88fe40ea7b4c6c90c29315e19d8c568adf020c2b74aad897e) (ReplayFast.packedGroup 6 0x8028b6cc312986446e39c922e8403179419788d515e22a9c5998c2d16f21ce411c89c122da25cc4ce89f5144620f491d8ffd0ef2207c07b80f51256261450d89170402011c137508599864f4253cccc3003e1c2438383c714f2478470792ec94f3007c3848707110e330c53c90849c1f0c5c4248a2509524b2ca89886c94f3007c38387851986096437585e51c1e29e46dc863913ea27f44fb8d0f134a298c6a8911b065e11644e088d10e721d0c3a28771107a20fc5948ae5247645de07b80f518e5446e5d99223175129e666183c7003e1c1c3848ba117ea230c22c8a79062e1e3c3eb911b144a544c96584a89c1f30cca248bf7176a1ce470750858f0a0f1c12d888717fa2f943ca8c071812500c53c87d7223644940288a25203319bc8d0487782b62e6c455908519862e648bb815b17122e4400f87070e121bac44380fd203221dc73a8b930e8254ca842c01f02b61c1c38486eb171e42145ca881719862e62842cb8f17122e4466190191732488c5c3415b82b654e23c2c7d51bbd056e3c2815b0d7655b4842874127ce007c38387c92126377c74891e3188542169f3801f0e0e1f2484988871bbe478c685842a9bbf19ac2ee889d22c64672542c7d11a15056e3c2815b17b22a1435d8c3a82b71e1483f825902b61ce46ef4259914a22ac628415ba7ce096400f86eb110e17940ad908517c22ecc197912113822d7c4ce90930d321f5c5be50858bca23645eb8b9f24462f3c3ea9093169618f403b415b97c62ed40ad832f212627043eb899d0d322dfa12cd07f003e1c24383825b26123a5442481111ab6221c12c4ef3970a23645cc47859736119483f8b9888cb23645c2405b80b61e142324de19a1e473a640c8011881282e110910303570a4414682f104b9016e2328cc3226611940228de10356330c00f87390e82282c6188c4327420f1c02d4a0b88ca330c9d08a0b110e011423281ab1bc21d0439c887f10fa007ca8887c91d860f1c3e4889d0c6a007c3758c81297e3a447794c818cb6235c5d38b5325322dc422c83951c6a34fc1b6465b976a2dfc5b08a8304720e54078865a80b744743e4875f0e163a4427581b72596016a0d5c1ab29e630720d5cde119864e846618c81110e330c00f94810dd6179499381ab003e1c2c2e085b3210a4ce63e4886aa10b520445285e51986007c37590850fae1f547be93390d664da41978abb0a0a46ce46b8bf6a10b06ac00f870b0b8216cc43541aba902330c1e3801f036e06ac44384a3094e10c4965842f2366007c37585e5210a4c9e6128c51176655fc31b88ab00ee4ab6a5f8b5ea3671f243af84eb288e16548135085863e007c37590850f1e1f54432934d278d421645285e5113a18d484294bf26721acc46b936918662fdc19783f2a10b22948d988d7210946ce5da807716c142165d3807716a541ee511926e9c1f0cbc9564de199863b7a6efd4211861119602284649a472d545d48a8f9c6a34fc6814a6992720322232cf1d0d764b9203bc32f2a9238d2022c0770242301461c8bc908ca1c243839011189e01145348a8f0e721d046178c4120f64f7463cc317109221b2547cc4f008a30e483f8c4f0e121c1c80886eb27ba179457989f51b722fcc18b8d2294d30484232907f24f511960908465189e330c9c54465a6fa048603b833b024229a42328bc3179a1ce43a08bc1178a41fc5e59539210a21de3e48de08eaf2f2c38ccbcd11b22eda232c7070e121bac63c8cc308ca30ec206871917fe1bac19d8dde88cb330c43f887706761ce43a08a8f0eae11947078e37264e530c5fa8db913ee298c8d95327881a23545f88db913ea35dc724805116f241345ad81d907a655ca724c7d1110e325c9f64e378e7255e2707c33b01fa392444387c91c1e38da724c04f067630c45f58b55081a36e44fa8d77209a4c9c5b94465867619ac80c92732af21f3c4438c97113a0e14abe949d29862df44688e4908c955f620688d527d955e661888d5185949ce1e892728eaf0cec6618a8f0e8a1d0c3a0873910fa2bf45598b3f18a24bdc6198c45081a55c45fb94491b7227d46878d7701261d5cab8887f06765324128856b288e413c3af81fd0fa243bc0289485070a0764ab9c66f110e4682ab8c66b0f9e555263cd07f18f255b661e955b97b2533646c8c3a98f30cec39c874118f24f9caad93d50f92383ca668c42aab730cc62287c91c1d31e6383870927ce0cec63c94eb04fb19ac3ea889d0bba356c43a876100220b3c13e8224a9d71ce49ead467186131e66ad92f694d301dc09087070e121bac63c8bff178630f42f283291156254c4c78a6929d62ffc5e1833b081a1c646efc0fd16ae21548224a6986522ffc19d8bd90802377c47188d916ae30dc61d866f14d241bc7f8c7d71fe131e603b81210e0e1c243758c79179a54e46618bbb06764f54aad8bb90a0a18e48a588871ce9556e5e5833b20324212a9ccbcd20fe541e5db88d9179531e6090907f18f14af644e888707ad356633590fc98f30ca403b81210e0e1c24375833b18f22a3c6ac8c510bca22ac4af89c112c229846dc8bf52032530c8d9c8d1110e527280cc0fd0faa32926acc33b0e121c1c3758c79151e0ca433e88a52a7217944af89611b723564aad8bf09ab3229419485e5126e32dc441898312a6263c50a895f12c2103433595070f1e)) (q (ReplayFast.packedGroup 6 0x157e4c78e6088eb11d42af935d0abe0704a008475110e47a4360922726f2014494b919526f2221c752537987a21f4418c821f192e496e0278290a3d31a4ca23875f112a55928dcc3d303b219bc0975195878e47348ca4ea58bc23a943c185e1161f2c3c61e8afb988a2bec5cd4b0f961e47a4891c82b139246e49bc8b87168a28a42829122a3730c9c46a8c3f244a2fc22f0cbb317320c9c3c18c3b18a2312462194190e8252022afd401038211d42f0855f0d82489c95c942f244e31a475c925a8abf11d42f09401195a46e42af846b08d25264889455f995a46e42af4fdf864e3f7a824d04916b517860e0940122d252b48dc84f1282e15c42f0872d112a1d7aa0bd1b9195a505aa56d169244e0aa4a1794950d1e502a9f4c22328e9496e9f4857323721b0427c87ff14b2496c28c54998ae2505aa40cc0717ea17943cd84f6a8a350bc9ae529182ae1c12901cc3b1862480c9488c3aa80311d49f353f598762fd45af8b7d090e2eca9dfc17d02ae519428b807882fb01fc040817c94830c5c4364a3b9476290c46b8a4085732dfc5da8c331c120e24104832705714c9e4068aa395462bb45988920a5db2a6c5728b2912414b265cc8bb3064e2e645d98b5f255b0e2c72652ab990e4fa2952c8d72979484618a91b384920a3a374cbbf0dd22f5276ecc3b18621ce476e513391ca4bda782c2b702a200b601683fa9df721d443582f50641367660e8b710f46367238acb9f179e2d2c5b48bd7170a0c9c38a4ee3980e30c45fa84d327113b763ca8cc89b1b30c45fa8c430f2a33246c68e149d972d644068b549d873b8c6284e918a9e15342c885e29bf34aac5e34dbb86de3daca564ca192ca083a505c7d10796282a4e4d1e7186e2dd43d88bec8b931a749088696870f0e1c1c78b62885b0e1c6fc43f19dd2324a116c2d30459098e16993aa83bb270c1fa41c19d22330c8998e91198617247488cc3085a272460d8c250e720fc42168c1b111a016c2f28e9103823bf4a40924104c607741138dbf1efa2fa40329544939317940e08e91078e223402d841d06ae52049f58efd085a330c31b89c919420fec07194bf1d8636ec6ea91b299433bec4e149c98c6e17941e3841d1dfa330c92081dd1d86328411388d713913b0e6188dd517e907761e3841d06ae3bf4a5f80e307f607744e14dd58e72196e3ca8d92838310b47488cc30cb64bb432d8e912902330c216888d00b60f7c44385c928a2070446b8e828cb73a44661865b22650776661831f0fae0f447619499223a4b2434b806500c2107c0ab93fd10ea12a46e785df23d6077232dce9119861724a408887085a3a44661885b08fe223402d85e50cb62e344968ae11836309c6128ba70e720c9c4e08973133a288c1318b71253208243cb8389282a207c136836d2a3e11844c2426399860c7c3eb83d11d86526465691b914824b24158821104c5196e2f29481110e10b47488cc3111a016c1ef863703821acc6508dbb0e72196c3798b9b16fe2ed4104879707120c9ca9d8d17297e2d8232dcca10d6618dc2f28915277e235c5fb94bf264e196a6ddc8d718653286661831f0fae0f447619499237244749648697083e055c46b8ca0838318dc5cc8c31155e4e1c39c81c1297e2fd42698795271246bc18f87d71db9070659d8bb316be0c9c2f28ffd13ea27f46bb894b038110b6748888d00b6330c2168efd083a0f1c10d822329021f2444393eb1b76170c9fa81591baa1d7c43584e500fa21626ddc223043644748628ecb1b764a9446b8a411e0a2712952ca3b1e0a32826ddca431e0a47ca216ce912902330c446805b254a36ec2e488870f9217942168c1d171a309c60f8c2516e24a645d383271cf60e244ce8a231636367407887a316a650045f4442d910e18dc956842d110e18dc95685e50f92534c9df88d7064e31145bf87411cf60e2411c899d14462c6c0788b6128022fdc3d193c49b773a443e48cc31d8636eaa69c88729a54ab62f2878318762e649c38c4317660c9c3a0895f12c255d47fe92aca54b221c3e48cc3223a43149fe876129ce40ac52b94bf1d2e138495c91b52a6653cc952825b2a522922a79c9c52a522902952c5e50ec207f4a7986b311ae2e6c5bf8b61064e4a92a99d1f3148654a62359520a9cf1f2418f94e71f1e21d2a79cbb329a7235c5da5481a9a63a42765c4e51d965462a28d4511835490615893fd1002211c008815707f654bc8c94d618bca3582782c159010253cc7828353236a16a4a404f0582b202d47829240a9e7033c07d80b4a903056496494650d3a0fb42b59528a843088c3b053f5a326019c0a885c2a32b464c8ca83570446038c2e151ada35a28ea9f6c3cd278d45a62b594c927ea39a48b4919b0d3a0564a0b53c7a32646541ab822301b2019a757c7cf1d5d4ce63b280e10ec1247687a82b487f314241fc44d98092247426c5327864e2ed28f1c32712a9469e8d38cc8a39f00dc019803520d145b635c8e2482fb15cc0be5085903e248a748c88d00b611d478e47dd8fba0d1271bc8e5138929e633587cf11390c0e00f8707078e1f243c2889d1d221c8438f8303062e129c18088728607216499c4201803e1c24383888719861bac53c911306060b5c66183c7210a4c4c22c832f1d2a09642f2916d040238dcaae88d50c722fc2100c47f0a3a19ac939889d0f1e) (ReplayFast.packedGroup 6 0x21c4a95847b064231a403c465b83820a148a9842702fa196c43b8863110e11ec0d488950e6921de32d81c1050a454c213888708f6055c0d488770e6621c491382d105920fea43bc3df022209e414281c122a6109c4438ee31402196c23d81a90366020422480510bb64a4436292270e4a498471080e5025a23648fe465b83820a148a982790222109c0be878f07be196c43181cb0fca1a7c4438ee3140253dc42384f52aa2519c26993a7143a347ca3b465b83820a148a982790222109c0be878f07be221c7718a010cb6111c43b4a01987a30245fb8be318662ed45cd8b7f082e0e1c1938fee90ef0f7c77181c1113e21c42e285d51c32230c12d91e1148a2c2c39c84d3064e4d023f2c8770cde1cb232dc3df022209e40e09153084e221c77193bf1d0607048a983df28463b8a27ac8d9179d109e3838709048505f60888279050a070421388870cb611ec04081570fca21640be924109ea4f6c03c94df244e464c63447e590d6176c8c9923707f5196e0e08285084e424c443811122a6111c43681cb1de22b5a213c11104f20a140e091530cb64af43488887084e11ec04081570d2e1a74913872510d621d442c87fd05a20fea348cc0718622fd45cc8b7d0d222d7a3a8ca0520263864461825b16161a462f291908cb704440e0915304f20f7c3378887113a3b8ca11810e884f109c223cb0f0641109e43681cb1de253da0e5c081277e2162088c2850382454c3eb9215009e072c383870904860c5408883cb113a0a3c38f82ff10e5044614281c122a6221c3eb921503961c1c3848243009e1f940884243a3be47cc46c92f68397070414287d7242a013c4439153039601fc18a842707960a3c148934704860874a32807b244e51c2213c285039601fc44387e5050a072c0e087d7242a013c088d153062a1f5c088807f01060bec8dd83fd07ea0a2c0a884468397070414287d7242a221c8a9827903960f2c44e86350d2211eca328d8b043a084c913947113fe29245098a01084e1ce42f2865a8d23055c34b92270e4a0c6c43a41cb83820a143eb9215110e454c0e587510baa29aa0e5c285038202040e588590fae4a4464292268397070414281cb0892055c3eb9215110e09e48a9869723ae0c6c154887507f6171439283ff113a1a44087c10f17351a462f086912aa250ac2f28acb1d0e32b646c8b4a95972d145c38b91171e03c428284d30f2a4172348cc0717323a1c5af45e19766156e46c8b9e8397055c3eb9215110e454ca3281050372072c87f427983820a143e488870ab61c1c38486910bc22b5c5658cad1bf60544071827900ce176c69b8dd89bf70fdc1fe919305de3762565c7090f924af438f8acb0906497a2f0c6910382156c38487070dd6221c14287c9212640ac2f08acb195b120c73b4acba2a62b2c0a88761088e4722565d0ff0d8a37ec34d45e19186096c31c85e08d230a140e09153110e156c38487070f9248540278a0b0ea21a443f2c48302211a4614281c122a6221c2ad87c9242a013c50587090e0e1d4418a8dd90fca0544348494198122ed45cd885516c11a4608882fb07f9156e44382850f920704348855b0106175423d8acb128221dc9138ef1161f0b2416883f4959717543e4921514d721dc913831b1de121de39990f90d2d156e0e082850d22156c443915310ee25045658ad714d61b0436292271c424fa2535ccad084e3c1410d822314d50aae65682ab054229aea38807a884f464c21385db14d52b5e8ef88c304b647845228a0529c2404a565c9410f92454c3a892bd21ce05443b0875f088e295ca2383f50d261c94647494180a21f248a9866f2126439c0a893451d9a1d84096875f088e295ca2383f50d26120c23d82f30e5221ca43bc1c10f9248540278a0b0ea20c546ec87e50d8a43923f2c3150f92019c088821f23760a2a3a8d1df23e6096c97b8a45140a471c585455ba18a511ca958dcd09e2176c396866f0ab51a463e4815721cd178612d92f70026003c00888c323c2404c51b85e50a0a1e8c884428583822234142812102b611d444385e10402330ca0245e183822234090815b08ea0f1c00f87090e0e1bac6618e49009e473450589c9224a17849f08ea50bca50ac46a93828bc3178434891f909420bd417788008d2311f442b8ad709411786965842f128111d643b8b82850b070423a87070e12500444382850e3a1b0436186c5244e0c3c889800f23e6096c8f092f7148a52b4724937927d2227c2f29122861f0c3c3b74285838211d438387092802221c28c86eb0e1e19f44bc85e122263a54989846927d6480c9e7889f0bca0a148248ffd13ea343c6bb8acb13aa0c9c0628855071613144e0834907fe1d443f282af14b23ae48da89fe850b325c1e981d90cde46843f08285094d17860e0940112f211d438488870dd61a44724901927d611a47248ea50f061784587926d11aa457a936c3d1296d406638487070dd650ec0078011118647845228a05003649b451b4e49992e0f4c0ec866f23421f440284b0f9d4a0ffc58788d51c922e52587c051193a4ffc2f28b0e993b0f4c0ec90188d2350048b492b90d223bf41e38eb327d6088c96d835700ce05fc2544691a80211d48b492b903821c243838e6929f6511c348846907f600441548c9ca3d30f4ca8d519597e2238c5e74ea5987a2fdc625879b1af1))) (q (q (ReplayFast.packedGroup 6 0x1d843af822500ca13c232bd2df152904460888bd08bc7214440341818302077a27cc5930bc512062ca84f888f724741fe447597362ed45938b60864b04a40264303992e19ac2a7927300990be6a158e2e857351cc60442b78f1221ba155c885003d0a1674b806685072e3c1938ba884b71c545ea42018a0a3e220add2b909450486a3e8bec81cb1f5c90a40a780960f549dc401f8382223407280a70242007c0ad84750e0e0f1c661878514f20804a0240a783820394335825b014e4574a5f87d50bba0f1c65287072432518414140a78382096c072866b24e6029c77e841d078e4fac96d8a7909520d5c4e181d901c60fea053c1c104b636ac072866b014e11ac234828522261c1c2e8872d28a2489a142c46908d619ac6618a7905561c1ca1d8284855711a423594610ba2004c142c011001e45ca13ec66b24e6325c54c40a784b6350c13e80a726b903f68248b5e814f096c0e08d4304fa03f4053870722260abc6cc95212555029e0e080e504b619ac05394fa84fb070412d80e50cd649cc3e78c97009a09f414187070e1246742eb8723257212941fa82ef059253d2141c66b0f9e49cc05392b90ebe0fd427091c484fb45a4a7d425b8382039433594010faa177444e888704fa096c6ef90930e0e2c1a13ec2850e12120212dc1c101ca19aca0087d5113a177413e83250e0e467412d87d5050621d213ec7d51f1a1c1c384827c850b120c92f847a84b74af40948d590d8250f2121c3cb1139072e5cf88e3175d04465cf8b4b020b17947fe40fd8e124efa072c1c1111a0a140728121003e056c23a86eb0e0e1c241e3830304022f0c5dd8bcd17724a1c5e086390f2a1ce47078c7f235d03960e0828501ca03f477e841d078e0d5c08284670396090c02780e307f6270c3eb81108487325c8f487d700a1072e1e3810508ce11ac77e8e490446038c913869b288e4312082c41d18ee128c0ec80e281fb039414281c122a60f7c07e844908d6119c234810504f20144771865b0ea20adc3f285d50486211c32b81ca8487109c72c878305720aac92e8877175a47d45ac410583821f24724804f0222041438382f903950416082825a839717543838873063a12549138732820b281446191e11616291480980f10c7a03141c58043064e08e470140fd850a07048a980e5020a020c03f80fd039609e434888870fca090c41388491cb21e0c21382ab0571109e6df842717d50aae72c86e30556408c9d38a15199e36b2121c28501ca041412181c090ef4e3c41990228557179415542b9987a2fdc5cd850505710aae6148b8f14d62ea2121c31710e2176c95c876f0e461ca415583f483970c5c0e087c90486376417d935e820b0a140e0915301ca0f7c082882710ee09e402888871dc6196c15b81cb0ea217542dd88470f06284c3c7886501c251ec95c84a1070a226c3f28a751d051f965d18b89064e1f9253ac6e31cb23c6c4068c29171e1794535c32709ed284e14281c122a60414072887704f2221c028865b056e072c17c875094032fac6148ba929b62dca44dd0cb18551b8e3718b8690ef070444387c9192e013c088902b10b21c1c17cc5bb1de20c749138692820b0a140e0915301ca090c13c805105f2221c32d82b728ca041475586570ea11f965ff8be51cca2ff2371cbed17422fbc5f58a7516d5195e2ea90b101c2489c39981d70cae019a32dd4350e12327217cc1c1048609e48a98c97110e0adca3281051d5645043a842b78e0e1c243a842798fae3b4c90a804e8487070444387c9192e013c088886b0bb64ae40bed1c91ee904461e895872319039614281c122a609e40be80e50222212417d830105ea39641fa91930bb61b043f286eb10ea1e3c43b411183820a1413c811101ca221c0be915304860bcc17c886d0f1e4ff432d85db2326498c9d681fd0dc60adc72c946709ea55446648a15199e4dcc46c88cb1b5a2f62371ce59180e30ec6288bb316fa08e46c6465b850a07048a9817d01ca09e40888c8f04850ade61e8c09279250e45fb8c330dc60f346ea424383820adc8c985db04861bac32d878f227e4e8a43bc87726e63a0a43bcc07187631445fa941926d5196e0e082b72326111e2ed886a856f0fdc1fa815102b2270c15b4427aaee30a2072c17d02220a140e0915304f20f7c0728849110e3b8c5009551088e36fca3340e581ca1bac08881c122a609e41ef88871dc64dcc50040e582fa04440e0915304f20f7c072878f084e11c417c8ee31402200432d442781ca1e3c0be80830a32044414281c122a609e41ef946504864f4c21388871dc6280432dd551088f519c46c8bd916d22e145ed8a75173d090e3f2924d244d03960be811100a20a1473b81c10486176c443807f22a6519408484470d8a1ca439280e5025a4af2223c69702a2019c188886c884f3c3452c807a848721cc18892270fc90776178886c82fb044413c82850382454c213817d0cb6221c1218863088e11eca3287e50d821b148c981dd28e9111e07088630102072c28c885903524904a898a590e66464c03c8c69244d090e0e0828504f2044432d888722a6109c0be84470bb61754121919302ae4a441fd86c5244e270c1548e21056d111e43b889b08f6111a44dc081088e06a439987350d821b14913866f11363884a3a82171e49111e223887090ef4904a8991932a32) (ReplayFast.packedGroup 6 0x17746ef8a7922c621ac2df854ea4b319ac93944bf831212fa926c1890eca12fe2ca84bf28b2019a920c3c32a8546b633483d3297e221444e918d17ee30f43c787c916fe141448e8c328b4709448d640039146000c04e92cd216a168c2ae5237836a04ca90cc66121311b9603086e4a41f0a641f14403880a100a681cbd5174e2d4c6818bbea4072d845a988e5169547f646c8b5ea3f717945fd51f18df240fa241c3fb07ea06bc24151ed88920fd47ebcfd723da526a8f4cc0d182e203460851c99fd618248dbcbf509a630c2750c5e51d4146ce5f086a917a146be5a48bb916ce4ea41b15167a3b6046289cd0f523f60fda2e8c7070ba21cb2896cba711ca2e7a824d4b900cd3d860788643224d21de33488769deb460c60c4ee5976a30f4748c2391635360e1118066967b1f3c82f478b89fe140c639410d864e285450f8c7d1226266458d8271021a0d223c3cbfd181a1a8460d46a38d46305c61286a1180d14d629a805089bb0e3419387a9228d11063a489c087673e844974313979a2e745df8b831dca2d2215bcc0927921822115c51109c2152a066c04b079e3b2418f932d1e0e373c0e680cd05a612a2066c04b023e0c7c1e7932d1e0e091c15b806704560334a7e84e11ec103361e780cd235d0ade03285d9045613ac15b854a823f335c01e866d0ce24e4a07dc3cf00964124147403d81f60f3c0258db70882335c01e8313023e0c4c01e80fb1ad2073402583cf026203743e393151d92004c8f7411f823e46742a68e910b222c3c033431381f6012c66b8db7023e03ec6b4804b079e04c4067803d039a0ecc01f85110026451418981ab051e0d4c6be8122807b3b3c66b80fb00960f3c09880cf1b6e360c6bf83cf00960c7c2e9828f1e0e153c0fa850f00790ece10983b3002103ee66b80fa88830f3c06c81d31ddd0e069a4806681f703ec3ed87d927b9047e3ed8d82823b143c2a4411b8bca1e2c30340fb81f604741e7804b0236020407f81cd22722cf408f801923e1047e08d811d079e0734777804b01f603fc0d581b306a6128a08dc11f01f604741e7804b019e036408d8381015e11042a6850f1ba2042418991b2888302bc26e92cb00ce0c643c340fb823a0f3c02587c71d9203ec6e885130882033c444810881f71f1c1e7804b263a047407d81b3039a01e4777851101b2153c2a68591259644b40334ec984960c4c1474d838fb235fa4ddc4332725047608e866d0ce20f3c6c193928f171a8c3508c168f0f1e1c147849f06f609723c3c08300fe0c4c1478d7d093d11061e7804b1dde153c2a681d30b224b2c4dd80668703042410982450519047e02583cf023e46dc147411f879e0d641098357083a459c0258277023e04ac1c08ef504961e2c9908ec9235e11f4253411f879e0d6413b821306ae10c4217841d22ce360c685804b03b20734767811f28d21e1c2208249111511067ec8dcf0b9a11042a585bf23911106220928510ea4d723c3c3cf06b209dc1ab8d831a1610bc20e8fd90f0e4726400886d26b9047e025811f2392092c3c58dcf0b9a153a8e4c38104ba020c17f886d1d22146c8e2c01702113bd61e7804b1dea04ac1c0888aa36f0f3c1ab8d83063e126c7678eef0cda35fa764c3cf009600eca7e8ec909360a3a8dac1b308f946be07d81cd1d9146862da85c10e6942366d7908ca2e70f1c7914f8f81be0f34334929f026934e65fb8be316c22ed45bf8885187a34e443e87e48a6f1d7c77888750a6e3e3a8b4c5e7183145861048d191a3602fc063912aa27f0f2c08751238fb6342a888c7650446086c942858f00cd44269ee9109189e311c470907f18452ae622481d9157144269ee8cc325dd43fe9cd9408a1f308bc3c650e78c762f42872cc09289e30ca776ceed18092b4e569886c9b43004c6d050d39dd2489a51bc013001e004451b50cb8fea0f8a848c1cd1571421e4c98e60a0df258431745c982ae17221f0c32908020f82306c767098a1832374c6e918391f766878d770fba18120fcc1f904a9417611c8272a0933c1c815c1f504b9408e5d7838d17294066491874721213be6491891f12063be407a82e69f1b23f4481891f129e0a5c204814507d13d2e16582b4879308841e483548de3142c3784f259e960512782c0370066444277cc92b11fa03d42d346f18de240fa776cbf309a630ba771ccb71b093b4e3b0821f00cd1bd637a91608807100c4804eab806637ba752cbb708f22e12565cacb17da1ea46144e7780ee2d72732cb43151e2d9272dcc1d17f636e45f44e49863a21b2710c34716c5048e25281230941383e2e9886a8ccf199c8694dfb877a012c9084dab9612421c5824d999bce2f026c6c04b2339362e6188d89187531665af8b9917660e948db4c5798ae31645cb4d87a98e49645a24d69879e3be269bcc430e7630c2652c04d0a9532165fa8d87186131fea378c1a81cf1d0c0734c6986323bb2587c31b043a0a42583c04f05152b5e028812a95971e4c3cf8bea843308643b04a9998921e946184a758f521eac5b54a6b84961e32509d1a103be05fc0c18616923b1ce4193926f0412396a44dd463173921de068861890a32f749078be0900f0f2caa147e58d222204243478597b22d2c5e78b690d222e7a215c42b18751c568378bc28dc71a44282887d1d1d1a462828239072a03c46b4926e8cb7)) (q (ReplayFast.packedGroup 6 0x4afa01cccd90ef500be0088013001e00fc01c802f118605d44e2810d2266477a017c10d110e004c008800f00721d4432b8a050cd200bc4fd80e507aa284a017c7510cae2814334800f0022004c3d28e19110a478428287c9110e291408691df25ee114c11c802f034a49bc4f08a2b134a3a8c5858c6109de4fb2017c2390f460e3c28280a70026004400789bd010a00bc43e887f0e8a1d0c89d89a1134625d465b89610ec21dec317850103fa3f3c8bb44878fca21f424347a58f4a281432bd2f70ea204348ef8887148a029c0098011001e195c5218e01164617b437c8a8f13c2454c71b47a5801e004400987510cd21d2c08691df110e291401c888523c21e542828ff120262a941c7891d16151d460088013001e29243d287bd003e2c8c3a889ff23c2221c522810d23be4bdca7b8a431c1622a42f380a70026004400788e527f62714197932c8f4b4bdc0098011001e1d444ff8a490f4a0aac591888523c21ce43ca8887014e00e44ed8b0b079606ac0fe91a700e5276e1558b231152004c008800f0ea227fc524888523c2221c522832707e51e960098011001e1e9415589da8f4b04348ef87a5226627123d2c0110026003c8098a371486454c4f087a51b5e2c2a3d2c887148a0cbc08691df071e004c008800f0ea227fc52484011fde1e9251bc0110026003c52485e70ea227fc80987ad021a477c4438a45071e134c05386a90c0a27b44f88cab133228dc5858209082e44d251bc9ed13a6279c66780130022003c3a889ff20261eb452484d3110e2914053888521264784502823916063d9c7da47518a3a1d423e1c0651df51d460088013001e195c52188bf1b9a431232bd4f7021b373c0098011001e00e42a69013110e29140868b0b110a195c3ea87c9118627fc8f087390f1e08e497b80a70026004400785051b0a28a44b0807313b6007caa98a050d22220474746579b9e004c008800f007215340868b0b078e22148f08cd725ee404c44e86570ea2007c3308a3a8ea3230c28287a3110e291411c80a7164601cc4fc8cb71b0a385c3bd8e19146e209c86287ff149e511a32bcdcf0026004400780390a9a043458583c7113a4bdc66b91f3110a221c522803f02ea52fc33289c5140a292432b801f1d421bcc7fe865b9bc227d22a6c7d71a4d043619d92f70022004c08682ab1646153437c87510cb638623a8c8c30022004c0078a49110e0cec01c874b0ea232744e286a1122a1e9644291e08cb71f2432d454da5ee04341558b230022004c0078a49110e291401f803902ea52fc4e28a050d422a82086c887148a404c1c480110026003c01f8039110a478411c87a511861f54a5f86650a9a3d8c50284c513fe08243cb810d202d1e964438a4507121e8c28286e3140a0f4c334889d123a1f2470c46e384720e2419380f10dc60f0669f8b1a82eb19ac0ba40a78f4a221c1e080a725ed0f063e18a0507823684007801100261e9401c94bf193a230c31f89c4814f477c71b91df001e004400980a711b233c452147c3878236840078011002618d43d2803f0072191c32188c302ea27121e0c3c111861e940098011001e00e444392f70c7e191c4e28a05193a238c8ef43c190b61e940538f630782477c69d9112814f1e9431a80110026003c01f80391ba2292431b86390c7a27144618a0502ea006c053813303b2477c1e0c8e325ed029e008800f002600e401f86350f4a292431b89c50c72230c0ba801b0c7a2814053838507a60f041e683d523be29145859013064e0c2c56f87cf0f8627fc8f0820904721ce41368973142e35dc71e4adf8f4a0044009800f149218f450283cd16160f4c8ef8039007e18d431b89c50c72230c0ba801b23de238cab841758faa05d2567c4011fdd075606d81d5025928f62eb8ade8f4b004400780130f4a006c80888db25ed1e9680880110026003c3d2863b14911e96808863526f21e9480880130022003c00e8acf0c6a0044009800f007e00e451e940f0a9317742a44a3d947a19245024a3d947a18d40088013001e00e46e886d30c2647cc09681d911d6477a51ed40f0e1a51aa3d2d011281e18d40088013001e00fc01c854f0bba4c72053c6350022004c007803f00721e3c3d291e1014e40443c9879f0f324e6a053c7a523c21e3c31a80110026003c01f80391ba228f400d87910f361e7470c88c313f6153444384ed14162924053863d140928f651e88c30c6a0044009800f007e00e43c793a30f4a47844ff879713f6153c2ee89c51d9e190c50253a3947a230c31a80110026003c01f878f0072153c2ee89c50a9a13b431b8a48947b1e948f080130022003c3d189fb0c7e191c4e280e514091e960088013001e1e944428a3c8f4b003c0088013007e18d43c78039281e4de431d854d003629243d284ed1c314e6e6d08e19118615342a784ed0bba292432689c4a6f30044009800f007e00e4a078acf0bba1efc2a75373992e40949afc3c711394d2646e89c50022004c00788d31486237c9a3ca8d23bd4cb68a989e0a64317bc3a389c0a63b271497b88dd20214b7e96f8c24a05740ac14852df8e1e3c72966c1890dcd4aae2c885950e654a7e3318ff8a52f30243598c50a50f205c60b526d910e325c0ec9435193a0204a78526394c6234292fc63d151d076e8ce80811e4e1cb439a818303b5377e442866b0f9e) (q (ReplayFast.packedGroup 6 0x216400c8e1c9c5721b441388871cea3f5c4429473180251d43708f2d0cca227430c8385021e02dc79788d114c6264c4cf8e211d9e44b41a38b451c562e12710ce750e2a296c6518e2094b72e045d48a5b16c951d64428e01038151ce3e48a3ea8e32e6c5a28b8517162e0c5c086f9151d077617f81dca8cb1f2c74b5249a8ca36645bf88d31b5e2df26cccd9928c9426e5bb880d16e5374e92486d89b332d8c1d28b431e660764798838516fe234c46d8b7d16f24cbc6e989bd0baa366492486d921361cca924c4352491426e2ea85c121621b64464848d1e2936661c28f311e662d8c1d28b4316fe236c5bc81d9265e234c5be8dd3137a17546cc86d7217a50f4399866316d61bac2dc85c121361ffc5bb92d111122dd26e9c1d908de374c6cc532f862e4cbaa34c953142a279c66483430c1151965b888dd16fd35ae0ec83c5086612a418e86d91ad550f60ec866d0e6d4d563a289c103de1de2967c3eb285e1a1a827c0f1072a38d469f8f6a9eff50f4827443b8f9e5084142843b259d35e67968d78946722fc7bf88c0904b28cc41251119a5e22fc460800903124442069c0d300f114ce2999354a8c3038c1ab54598b821c2aa28c6f911a14b3e1e692cea89f128c25482f30645413e46088bf0312019c169924d209d50f645f943b996650e62ca9032a86b460c5fd542f92c626c2a11c5bd036a26f2837d06f12bd505e3309554921f0e941c5890f189d503e3af8761054a295ca02caad0b762002a00c847109226f248dc7971246246c8864437886e2a346134437918210dc21a9401050b1f3c14254019182330c2118bcd1e92349460c86ed0c6e179c5fb8885110e22fc6598c3d176a165428294d70eca1d041528c44a7db0cbc8788f2aa7d3302c46b8c189923324440053d3836e26f27a8c4711ea14efe06d81890c2d4ee633483cd01ba04c29d6c6691edd4ea63508c18a6f31f6c9bc8b9b275230243329554a75317dc15585f70fb64de45cd931d26f6309c60c8f2d0d42221c7678e3ca6f31f6c1e58d2f179a22147678887113a30f45b08bb50c6a199433593c9003e448c7968f4918661ce403b531d8cd65552943cd790c5a20ac676523da50e304a821cbf120862fd2718cbf11c6230b227cc4f923391b7e15586df1a5e1a7c9a39379110e1f5c75093a9247a2e9c7fe8ecf110a2fa460e8915147e306a91ed3a9263a4d1c44393ad0d3e0aac36f8d2f27720aac36f8d2f247a4ad434f88e51c794ee65c28b9f22162d2a9d6d3a905561a7c36f931d268e4de43eb8ecf110a4eb45e78bd9122a28fc5eb53ad91ca2fdc61e8915147e30ca9d4d31d243d4e9e4438ba6a747221c5d7539b8fa228fa9bcd31d290d4d266878e251a9a1f727fecb8d16a637ac64c8ffc918b304c5d78c37187e0c9c462534785563cb2996cbd326472394605531d8556350c36f52f78d96007a06ac661234e185c7fc80d500f14ba630a861709d24094970d2b907ed4ab619392aca57f18f48538fc094fb179c3298feb0c0a024c06180bb14f9497e446863518b6314c9ce80dd259613a430c4f958e863e528f7c48f25d147869918c4c98cf13cc6338078a3bf52948ef8b5c8cb3539432c8b5d18c6477e3238bf28cb319643dc94a4a34f4a3c9704659a9ca18d46318659226a45de3b0875f044613bc033513581be1b5430b51339b961cb2889c46b07e9423e23589bca0eb2d841cc8bb480f71f0418f828880f301e403d504992ae071a03ec3c31e464b2c824407b80fa01ec4de4781a1ca1e02835c14b0d3540ae9478736a02721144364f119e224f7493d9011908a3fbe3e08ea69ecf4ae423584a49e23313c78888450f822b4c753934f26dd3c4662792ef151a5022751c1d90cda35a2686c0c50ca608241c483271c9a34348474e6d8fae19a4443804f20560a3a71ed3c9057232645414e3798121aa460c4e19980a1aa460a4de1909a212c4de4dd18e661cc42ee86789b9f1be460b4da1a03a540c6384d999a4a128a25cc8a3135e280c1f283e30d0207c425c857d057e3d6a6b9c62b1aab548ca158be49a630b241914d278c9239b2691c65f2001195e336804b0cad345e0788ca71a7e453266cc1f504a932e61698fb298c325848a64155a5420552591ce171972230a585c033006a2c6c5644aff879e34c24bec97d11fe0504a714adf8bda13da527c5e70df23552522c5f7003e2e945d587390bce18e42828a4494931be47884a45a2a62e744588daf176a39d437c8aba9487424ca7c80dd15fe4a3a51fc8bf0ebe28ee2ca876c946f2fc45ad8ecf16f1284e5e9906b16dd28165c288e3172927fe4cf89550e7236624fdcbd71a462f024f0cc5f1895276e040815f2abd27165dc8b4d17ca497c5d049bd801e4bda4dbc349068a05bc16389b69267010c50748c3872e08e48e947e590fe0cac19689031f2624bc41f877686d722b451f40f3949631f411c839714a232dc3d0877710fe0dc41b6819d0e861dec8328d5d12ea0dac07880f5143623f483a80f28f4b1ce471147518d42179c68b40299ae6031401446578bba1f642a7410d8db22322017ce3b2651006e18f8d6e80271f04499400f801e4d2480840119c02007a007c011001e004c017801b25ee235452188e1138a238c9a340ad92c218b2053c7d122a62062042c3290bda050407580b921ae02b44cb403f8652) (ReplayFast.packedGroup 6 0x3ca472d83091e0a0e24651836d06de2a7c5f68c3d0dea14043158235046203d427e4413a80221c21c3c1df1a860b04004899d142e36c44d189611342274c6bb8d0f0f7a077c3ea87d70f1e51cc54688bf11823df4a6a8e5b0d3e0ffc7948e0706123fcc78286b51e8618144a08af3071212cc7ff430996d637945ba42c183be51cc5c78283175230cca3980090f7a30a43eb8b73071208e4160836d08b2350c5e042c1a8e600243de8c29151a306c12d8c0d0faa2fac4d1896123050a064d08cb712ea267450b8739047249bc104933d0a3e405a0efc25b00121f543de87d728e60a049578e7503be2fac5dc8be717da4fcc2f688b10e7243c20efc281255e096c00487bd0fae51cc0ef8bc1181a30a46f389a312c2460c45f86d31835077e14092af1cea00243de825b0fae51cc0ef8b911786303c5ec871520aa17b44588401131e26ac4c6895307c6396414988bf100a1a7c97d41df85024abc004825b0fae077c5cf8b8116ca2e745d285ed116200fa0efd47300121f5c3de825b03be0a0433492af0582141439c8e7524de2dbc5b38b6916c617b4458844b070e10041008953110618fc4c789a516e2388436980b70c2d0b065118d77058217b45c58a1317790b0651589a5145225849468cf10dd10a0600487bd04b61f543eb878f28e63a84140915305822ff45f28b6d17fe2e8ca6a82390a0a3b8c4fc42c1850222fc34f80090faa454c7be83df04b63a840ef810b0f7a1f5c3c7947310b622cc4fd8ad515162fac5c38b6b16322f3c5d08bed17d20c9c1c4823905821ce426a8413132a263c4cb8975196e254c68f830916061fb435a8822882713541048413082a0d249a480bf12e6246a4fdc281117e1a7c00487d522a63df43de87d70f1e51cc4fd8a9b15ca2ca45c7828316e62ea45eb8c2918f60e2428289f513f227f46b08d0f1aee274c65b89a5018e160420991a9140127ee14088bf0d3e00243ea91531efa096c75087bd0f1e134c71789e713da27c46ae8cab13a6266478294d91e5237940048db109a6096c3de87d70f1e2e445ec8b75064e104c1c391610af228ca3c3c8b113891b7e7058914850351cc00487d70f7a096c75086991fae3cbc4ff8a6311a2209c4d787d5138a1e1c45982812ac24b944fd86de8d332e6c6198bcd17c62dfc61e8f49007d0a0612d8ea100121ef43ea87d728e63cbc3c389c50c720a045b98bc117522f5c63d8c291a7e1a62140d47300121f5c3de825b1d423cbc3ea89c50f0e27fc53188d1104e26bc4598a4513f62d8c5c18b8524ee2e441c7828093f7134c31c8e75277608045ec8b75070e10048168e41100239624e2cbeb170e2ee45b58bcf007e2fb23c3cbfd17762db45ff8b89007e2f4212dc0090f7a00420efc0090fae1ef43ea94731a72096c9578fd719e21e1c0ef8a63133e340c31f93f283bf4abc79788c111a2077c4138e89117d1e1e52d8ab5207a1b7c5a88a8f17a5096e75089c522a622fc3c3869f15ae096c5f28b4f16da2ffc3718b8884b7096c4728ffc938b2714a159124938b27ec4e28bce93f727ec56b8e75160e2d145a78b4916862d2c5ab934b159d2c1e73a89fb1c6a27d46bb87150e721a443c28e6516cd2b5e5c08b6517462d1c8c88ba0956b40f436f8ad717c62ad45b44ad78dbe2b5c5fb8b6116fe121c61e4ad78dbe39d42f683ab27ed2ad62f6904f2405296e2f6932c93b732ac664478798362e3c5fe8ba916aa1e1c8854711810201fc42c40b5816a01e236fd12d176914ee5c18bc117862efc5de8bb90dda080224bc4fb21f112065d59369174d04065e68329173500ee080803a87af4b145e288b1182109fe8b48c0883c722145c883272089077e796888511a24c64419956a83bb1164a1b418187960d5a004d473117e23041ff8189110a221c0c080090b2a019c69292b3059a0b4c1688e751fae21d44368ef1104e078c700860f0da6184c7968aad03ba22746008805070a043c29d93f110b22344145807f14c60f5c0ef8993133e2ad452d80e91b75078e2ca8481003e17743704181910e221445f88c103121a7ca39871100ca32cca1386d70d9a1b6c2c98ea110d60bd424b8cd71a5e3bec1e5889d0c6a1b7c13f818103c6020409288590e4b0a941ac46df979a4de46198c09187a2ed47a4832f2af509fe44388851a5e22fc3668f2f0dae3cb466b8fd7104e234453189f713d60f2c6978cd7117e1b6c3668ea10dae3cb465988c103121a7c316862b01d213ec7a3827f016e389490f427f85ea0d64152821304fe216403c812b13b5125e43588271d423cb4443888507fe1a7ca3986df1a86125c18f849b113a18d44a08f2f0e4925065bf8c33181230f44a087970e7252fca9d47258c6a221c73a88850e4a2e445ff904518522cb45748b7517860e247ea84590fba48b2392c8870e4a2e3c5b98bc117520e2411c845928663caa392c635110e39d439c895f1382347c4b08a6111a2500c30380b70c6a40fc31684fb01d21c94a5f8ca48e4b2b5c33a46df83123bec36f843c8e23221c44288bf118206241ff947300ce1c4469292b3059a0b4c1688fd71cea21d44368ef1104e38ac36986c30e4a1774750889d021e3cbc0ee8b0713fe298c4688e1d28ea1ce444189c1134a288ca3793f2a8eb1be46074e1d8df230324ffce75132627fc38a4b0781ca2c1a0eec1dd04ba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a49478c1306322b7ca9b8827212a20aa3f6c50518961b4c7b48c2126fe304c31f85ed11523e22311c7d10ebd138e33480dd0c3200f444381a70c4603741e686691f8e41dc3f6821d00f2138c9df80668c4719a400a801710ee39c48cf82210b2a319a0d3c0dd079a01447c781a7154a13bc83b8c9f06b1069e9dc83cd0cd2399c0d38877021110ee06e8abe8403038460941558bda080201ed3a3087600f46098885003e3d8c6168155172a30dc338851d0216188c51b8b3d864e1ce41c487971f39188e21d803d1826221400f8155172a0c9c7b18c2d1896147461b810b133a288c51b823907121e5c311415587a6055406e842f06ad2cb611c83890f2e422201ec885186e10ec1e98eaf185a1ce401e8671113a1e3c4438baf0216147451b838904720c9c62588a90bda27044ce8a230c470db44668b02807b10ec5ca8cd7110a30dc21d83d31d5e30b439c8671113a1e3c62586f90bda221c5d78b95007a2de411c88a916662a9c62493a103b2290c60186a916562f1c197845922b248bc4ce8a23107e48ec3118d849657107449a93eb25b612a2311c0e901ee03d431191b9143602dc1988b07a13e3892490c13f12412b3e341868102ca12bc641443b98964e7c6248bdd0a3a221461b810b08762e5456793b5003e304c7678a37110e482c5d7823918962b5e5ca8327115244ec4ce89c106d61ce461f8f7f185910ee4428c37087630b439c8d2f178e3b3c4438df9133a4b0c00f8f4922b12b3e4438f630676221476792af09152ad6074914c8abf0c9c10489530abd2a4645c90ee951734546f54a5b967a312a522ca5b183925064a087d70556198444e82ab07aa0f2c5224a5b9fa2309a522d2192ad21afc812932a94271f5c753459f879619a406e919f2826167c1ac4097a0c639542d7804b012d28069d093e70cc255a41e880e1113927ee5a9838b174d27166f0878c86130c245a38b81073a2e7a4a0c3d726b923e625484a103522a423f6c3cb18c90a0614083d70f051ef65ed88a717c50f5e70082aa85030a0478087bd18850a061eb91530fda0f5c6a182808fdb0f5c6a188ad17a6002447c87ec925b112465148f9915a228460b915311f224b2498cb7d123b23645b4491b90b64f9a3a8cc27181230645b087511769244646b8b708fdb304c4568c3e8f7b22b460b4751864e1d423c3d3a918111e1600494868c4b371429dd1111efd12063e88cf6861340ec9a58b8485030024a48425b8aae4ac2004c8870011077e194895e834b141482d8de48013189412d80090faa1f5c02887bd28e60c2429d81a5255e2a940ef8be70f0e2ee20efc53b034a00243eb94730faa01441848aa503be1ef4957862504b61e3c34c86f905010b065b786f916fd069629d84810582096c00487d50fae51cc5fe8be517f22db45d18bd10e72141493781a514522eec4b09153286914ee24082c104b600243ea87d728e634ec5fe8be517f22db45d187390a0a49bc514896123062a345fd4481858200243de8bff1a7600243de8c3d058200243de8bff0612096c3ea87d700a251cc552947503bd0c2616080090f7a0c2424092c317fd120618492c3061234bc16080090faa1f5ca398bfd17ca2db45d18b4f17761ce4197869086130b0400487d50f7a1f5c3c7848106124abc5f28b6d17fe2e8c5a78b8926b253a41d08043064e3b1459543098c4a096c00487bd0a762e445d5830928ea30f229dce7509020b04312825b00121f543eb878f0e7214ec5f28bf916da2d3c5c48bbb26b253a41d080431162244229dc4810e7239d4312825b00121f543de87d70f0a2d945d28b9d0a762e023c2c0090faa120439c8e750c4a096c3eb878516de2dac5a18b670a0a191c07888b120dd1e1600487d509021ce473a862504b608e43c28be717722e1c5a680f111620e2487883708f0b120439c8e750f0a1a445a2478580121ef43ea84810e7239d4312825b0fae1a445a88b490a7722c401f8d3b0f09120600487d50f7a1f5ca398b8f16e62fac6148ba90dc62d52160c53b151a1fb400487bd110e14ec2fb862504b61f543eb947305823cb47be8d43118222fc73a83ff0d3e25042408f2f06122e449fd8b8685831fb4443825b28e63d5416047ed99ae14ea36fc6d71a4914ee00487d504b614ec5f38bf711521ef431287d728e61b7c8a98daf13891b7e00487d50a7654945fb453b84b61fb429d8c1917a636bc991453b8fda246c697825b00121ef4443891d1b5e3cb429d88e50dbd24765cf8bd917c62edc19787391e5e1be4a7f46df8dbe307248dd47318662f5c4728daf18351fb6443862504b600243de87d70f1e51cc0ef82811e5a454c37c8698850330345b78ba5181e30645e98b8b064e08e41c782812275189612d86251d411d3611989308deb303c2f38bfe8dd330342f38bfc8c4b221c12d80090faa1f5c02887bd0f1e51cc69d86e90cd22a942f681df181a2f9c5b78b8b174a303c312838912391ba612d80090faa1ef43eb84fd910221f42f68be716de2d445d28691181d12ce2f68ba4870f17b460c430983be34ec0ef8a8d1c1651cc00487bd0faa096c16081df1a8612cc1c387d70f1e0c22259cf7d096613f45fb853b8dbe30f227ecf2f08b214ea259d40318110c26193830916da3db45ff43099efa0c9c1848d0f0e9a38bc79790e486133df419389d113ea) (ReplayFast.packedGroup 6 0x141423f83131776007c5de85e70a722d240278e8f032627d43e8848107a2282c6bb81ab170607f49564719979623545e6419397722d245b380430a0a2eec31c879b16222b3411c839528c64a6c74791af128a27e40c9882f203d0c4e443831316ce1c645db8b9d160e2f0c29c8f631772069c2438b488e332c1c5e1831316ce1c645e3879d173a08e429c8e2b1ec62d245dc8e210cc24d7c5e6948d105a2ef427e85050c8e1be401c4e21977e1c647104b0797860c4c5b38b9d0e322f1c5c18bcd11c62edc7158b49160e14e2715c3130a7219a402d8f631c622efa38cc719170614e43e48bc306262d9c5ce82391ec62ee40d387a30a0a2d24a3183950086191c94d8971139e09c47c1852c8e3300245e585390f922f0c1898b67173a1c649d68b49160f1b8c7b18bb886270c4c1e88db091cb238c5e643138a723d8c5dc88870fa22f0c44e8a850c6a19843348bcd177e013c28288e506262edc11794dd0a9a2f1a32dc6470a0a17b44e889f50c5e339c0778a0e8a73196c5e08bc3179a2c1c0048bcb110e2e7446b9507177e19848c68b671cca2d247158b8326be1f545dc86470a713996330918d297e38c602887ec9c570e2411c866128c634e658d8d15967a267229ccbc31782196c3308887173a2f3439c8bb90a0a49bc514896100e62ef484c95690d7e14e2583d207179638845df8cf10cb75634715801f179a3cbc5e18bbd0cb62d245e68bbb1a722edc5839207151a2f2a583c35f0bce2f0439c800917961aa468a8b831cea2c1c4a98635131e463490692ac9a2b0f1c8c78d14960f2e0c73a80c5160d196e5df88e111ae196a715c01f179a2eec5e18e0b177a179c5e08bcd1e5e38ac68acd15177138ae5e68bc10e7252fc5e392070f2220b45e58cd7110e3b3c5ce8e751a662d9a68ac6f90e721e5448a936b0d5220b432dcd151795016e5e1870f111a388400487c9297e2f2c7b78bb90cd2016c7968bbb0cb636e2710d4dd178d382e69c8bb68ee721fc3b9837090f3080c43c90e29c0f07641dc84a69bf31f2c43545fd84b22f3483f8f2e80df22fc2fe86d88007179c45186830d02000c0a1806f0ab937be1db84a09b8b37646928fb31192087c36c42c7858e412a6ddc32d017e0d2243cc87910fa22042ff4db1976e2f3469cc47f2a0e49e44718d1580122f1a4b7c96f0481340e0e8873299070cbc48188ff125e4cdc9074c678e720692632d1670c0d30fe4578f8c959f00845674c11a89254ea08dc5f7023500a632a802894931d0452441dd914e0772591c32722091bc63d08b228c6f18dc3784bdd8e12475a5e2c6d321990576846936e81af223487f407981ae01e20a6c14d00f1051e0a3807882a7054c03c40d181a201e2067c0cf00f105660ac8078816302c403c4099813201e200bc01702b9005600a815c820700540814109802a04225d5cb6f0d522db257bd1b317a52b5e37d80f721592afe6098c1711aa3062553cc170dda3092552d2c9180d28de01e8b5a815b3a8460b8bb3180e522c5af89a301e218f437c80ac94231aa455048c5a7ea2f822a1c54329b218b46f280f1169921de36a80d4906f4d0c5ff41c38952070c2514717a52e309a359c6b31bd1053e0a780788c47440c2e3c0d306ad096612c8af7179510a6aaa8b9a87ab145c97a8cc485bb1eac92542018692182425d8fba83870bcc96d4199872e294452580f3196e31f46ae929b24de03dc43e887f05ba3fb4175892e807b042c442803d04020f5431a866f106e2fc400f8c1318421bb46018c370d422454616850522fe25842f381990fa2342c44393a1172a3e04462419997e2007c60986ed180630dc3508915185a0664214928883332de461b91e708fe300c5f8801f18261a84282917f13ea343c74584cf098e27dc50889f9196e26cc3768d610bce2ccc5788aa7216a1a049aa8165013a23f4481895713ba070c311855d0332065c3f49286838701bc2e381c30e2d20de1ea866f184252246254429850210a47bf46239366179c85a868126aa02744818f9313ba24bc3bd88370ab90f569d18c4b0c4608046018885003e304c2f38c3710ee22741c283d5079a0f4c5bc8bdd04722b5a43bc8850402007c6098c4b1152188c60185e7007a2fc461b878f0a0a18e403986f9270627d44fe8d0f1366269443b8a8d117e308434f8e8b1c621a0426287d12222154c819487786be30dca439153178e37e4a6b87d10e7230b2311c623113a0f4c9f3436990fe18e428285e713ea288c6dc8ce70c5e36b43bc86fb014a0da41748dee8c474f9c1e98c4b110a080400f8c1318063124354803d17e230dc9d085050df218e490e8d61185a02dc3e8805122dd0806100948719e24f9a100c3d30cd2080444e44e381b61b2c30b42018c4608042718b951a76312c3118887175e0c9c4428c370cd200f42f68a370e7230b43e8805110ed1fb61e987ec946f1e3c5f88c370a0a4a2427b89c1104e20ac511906124de1f445bc4623946e312469d8a371892188c4438885157e26746bb8aa4957f4abc6fc4aa5946e31242718b95110e2ebc3118b7907120c9c3348619016e0d1c93392af178d28de459803d0c4601444438669189623645ee887787a64e843f6c1d9193a48dc9364623910e2ebc2718b95064e19a401e8bf1110a30dc30a8623185a1e5439c8c4b0fda312494493672742)) (q (ReplayFast.packedGroup 6 0x325640b80e5007931ee5c08b87168a1a445b14c6583a226f261ac00916bd2f1e39c84d31a42077a5e1cbe7174222c47e14bbd8a7e2d141ca8b809777198444e4bb98faa17743358875113a2e7691f81da966317b437d80ef0c592bae3bc82e90ee92ade03185db0b2a43aa04fc8b3272e027c8de4a9b910e4eb43eb81a6871f0344098409f9166027c1c748b5a51e3232418c5ed0c8a31b204fc8b91536396457588b3106222d47658b9d110e198404f930f231a203484d8015186a1e5c11c9397152a2adc1e3918f17712a563cb832704120d144ca898f196e31f453ece4b119a328a45ac83115d622cc44393971cca4a92418caeb116620c454a94bf0cde039402888870fd920c641888b31536007c8f485e715d63b2c45a87d50fae4b7484d8653173a027c40684d3186a486c4e89180916b22cc54a883111662a6c00f91e90bce22d472c8ccd013e203440f8aed166230d45dd8ab7110e4d7c987866b25ba141453e4bbb9536027c41888b3003e47a42f388b9116a3964575833b17064c3c1dd918f25ba09e48c8909a97070c9c6a38fde953722cc1bf8885272929060e888670bb63d9a1bfc8b306fd22863548d608dd337846be878c850721b47788858813f221461588a115d622cc72c809f1d962904418801f23d21ba43548a9b156e0314443828312a6279c7f5860b0c6a5094262918d0bba01347bd4a9b9482007c37488b323d220c404f8ecb185239645758c2b102a22845948a9b15ca0f1c8c792dd0a0a2e0c53ec63d0d5203c4747906f13ea0cc46878a7c9483027c7658c291cb22bac45988870cc24c3c8c6909b047229041e3935f231e1e3c5dcc0f125ba1a443238505110241a2520c8b3013e2bac330918d009a426c443930f1d9630a455b86e325ba093e3ea85dd02ea09f40f7c5bf10d506b60218c64813f223404f8aeb1fe22ee204fcc291cb230ac409881511422ca457288b30c6a19bc3348671297a4d94418801f25ba29042f2850523d206b41278d6113ea27e404f8d0f136632dc8e88681159e1fbc0f7877c977322cc9cb8c2911664e545dc801f23d239644188aeb271e519ca5f92dd084e293a5dccaeb1166221c9cb8b9d1cca519a5cec8b3152b4a949cb4a418de64e5a50ec31d251d22466f091410bbf378452089bc88830cc4220448d8b26177a21dcde110dd048e40a880d25d9005600a8123071f4e541bfc8d3272d099e33690fc8247048c00a838f1772042c1c2935d050252fc442805125ba39642138887261e069c418801f23d21aa413382f18cde1fb2133c885003e3a847be824f065e016c20e8d9328b62b945948c291a1e0da2127cf7d1d42510c4af84d312c206b2091c0152136048c55b41ad9eaa31ea00acb7d002a2e64091c38907462e7200acb7d071e2ee49ae8015261e0e5c9ca94bf034e22145fa8427180e18e41334015a6ba0e145dc838f110e4e546218a1d272e005409180ff23e64cbc0ec93928247005c9538887111230ec1c1822f1c2a288c687812300fe073412b84a303ea4b2c1ac843b0bb202dc6038f4f1c4a2f0c9c94123802e0e0c8dd91f3049e0bc454a812310e21764965401788da11bc4de4015943a2ee41c78887272a4a9c00a935d110e2ef42464015a6ba28742e993970f062ee41c78887272a03a45de8017216221ac1bf8c3b003a4a4ca4991e9002a31dc5e581ad24be3d3c368943c835b17b437c9395254e30c46218811101e34dc5578b3b15f20e3c8a688dd149227d4612850913822eec1ff81ac891b4d742e993970f060e1444393951a6e310c00b886b10e230eca0c801d23d21be42f68891045e0e0c224848d245e234483b8a63180e3d3c4f5939328b62f0e34f943c91230e1470a8a232726224468781d9287a19b46c0869f025e32546034bbd8b82441c9c9411b9a1e046a50ec88918764d741c28bb91862221c3f18bf5272a4a9c5be8d37188619142828267180e10ec06e81fd143a405c2628f0f23d217b45248c50943b2fd42828a15143a333c67a8c851b5a09944138f370a5d099e61d8bf50a0a30c48db8267190a09841328d6d1db9099e5118a29142e33d480b82670a590e3e5de8b7d071e2f825ded09b177a0e3c5eb4bbda13620345ed838f87520e3c5ce4bbb870a128c0ec8bb99772426c7658395075a3c6c443939497732df45af83ad072a2e769ca8b83910e4c3a5b3d2cb094612840eb8b49863a019a0d6c337066a26cc4d6888110f63d6c47f86890fee155c80e83e681670cbc1cb82dc802f1efc7074015802e06b400a4017816606b400b4b078f8e0072566c83d1a0923960ec8afe8eaf402436c4719a0124a3a29cd1490c0a3fcc88743138776227217cc76122ee088c10d8876832703ac05d860923b6045202dc8851b62064c29c805b05f2422c38c42f9977e53740c9c05b178e064ca5f8db083272d240c98bbf001254020c9c313003e2ef45dd800917961aa429c805b110e2f345ce8aa11bbe2e0a02dc05b03262f1c00487568327016c4728bb680b72ee41898bbb003e2ef42f385391786064c5e380090f92221c5e58b9d0d52016c64b94630c72141431789f51a1e0be4417c4c52189016e29c8313177e016c33a8539177e016c0c98bc7110e1f248c6889d078e40f20c9c539105e2efc02d8887032520be29c88870326325c33787d11c61064e5ce8bc31772) (ReplayFast.packedGroup 6 0x1e5c0e2812916c2221c5da8395047226fc332915d13c3312c66b9302937f03c46138643078e30f460493c9003e1e1c8348f2d0c522bbc3c2cd0f138201dca2d841d00b51e0605b84c51e1d0c2e0948784838b2dfc1858b61038a2fda3b6c2cf180110de69d9486853f1e8c14f441785b6207440f8923124e262c186841721ae2a24481430b82522dfc4438bb50616069c5cd83890eda00248d68f1c861704a402ecc2717ee18fc604805d00121c5c18587c9110a30f400f85051e5a3e4467c430b801231445fb8781184d01766048c2717ee312ca4393a1086e330c619878700ba0c2a3c0c78113ce35744428c3d003e3bd24c0c0dd1a95255e0fe8f749237034c87947b19af2521a3b6d487074f34ec9d0439b967a288a094cb7f02522fdc1d38885187a1e8c1cd8887034e0a7c5b0439b82522fdc5bf816318960e9c4428c3d0f46002462880511736505c3e48c33041214140e28b61110e2ed41cd8e0917c6288c6bb91ca8cb714144ca8d77196e2bac32d44898f4635b480b43a7910a0e9a1f0c81d21090e9e1d38c0902c6312c0048c51025230f400f8c190d520f845cd848918661f24aaa448997ee2dfc3d18c090e72304221ec9e117690f860b18c4b110e30240048c51003e3064354827f02522fdc5bf8c3d0f46512414f850516c2424c3e490e51ca238221d3c12917ee2dfc3378b61038b221461e87a3110e0a7a0b1c88702522fdc0b18c33038a221461e885b0f3a18945bf87b100a20a7c5b093e7073719843f6429f976a191c14f887d11021a420e2c887279204a45fb8c09038a2d843298b7f0f620a7c185c88518790a7e5da80f10a0a08e4747906913fa21fc4d2882a838b216c3ce81631866189409480510cde221c3f6891a82c7216c3ce87e902522fdc5bf87b100a21c3c5598afd102e31448a98a8d118236bc02d8be307fe2e6c18582090736297c4ca898f1aee32ac4ba8c7d135626fc8b583a704da2d84443866f176a3f5c7068231046a122407480f5037604b447e8907030a255c4c0843d038a0aec0b1829f07c10b260e88f6682531db461982c90faa312c0948b9b10af36bc98143138cd60f1c77e93eb083a2cac4e190f307f6444c0ec80e31fca26f435f85d0825322143b682c90faa0c4c9e8915300220cec678812886270b243ea8a8d14b63142164c885187a19ac087935f192e0c4c1648b9a8edb19ac3e795711e02043a164cb61009a2ed45bf82c922a61db43ea941702ea55c460484fb27b230ca3b6cc512ae24f3a164c76906761db46288009002255c454682c902511db63b68b7e85a3325c1e981d9094e128c99f82d100ce06240c2873722de1514028476d976a0e2411c833b0202016c41586e3133a2fdc6bb9571156230ca34cc801100a16ec2ba448b9e924a2c95785fc859333c49e8412984fe1a62087c1270cd622741c281290bae22144438ee322a636bc008876d117e230402d8fd70916043c36c86d311560b241668ea113fe2004531882711c62344238c6f917a50efe789885685933f5c4148cf11d420b22192c3f508e611c44de42c99cb20a0402d82c926224fb4160823928e904a6335889d024e394c094872d0e6a0c942a8854f097a4f9c369876d1b9504a6729866b113a356c026916302521cdc1df8885024e00f4375866b113a3b8c8a986c30da6043c7978ea10eda0b244718fca9dc7049c9f34d5b8cd6356a729c66b113a049c7298551009a04a439b86d727cd394e031866b113a1654999872d21d604a46adcf2703b719ac442919c824f1f542ee87c303b619ac3ea889d0bba049c6ac872d0252073c7938d5b1379049e09387d50bba0024442801f0dce018477d42c99fae27fc931412783b619ac3ea889d0bba0b2430c81271ef50b263ea888503b619ac44e85dd09be13a47298175024e04a490c92d90e6a0b24765c08300fe1c32164c86b234215d443a885905922012729c1ef037d076e2ee87d50cd6013444281da9af3002478e4c5f85564a2a4f0c32712a51e764f08c090f3a33c4a2b479d93c231146259305184e30246228c4b10520f5c4428c3d0e821e745bf937917ee0e1c796879b1af11e766228c3d0e820f5c6138c4b10521e741c38f2d18be2fdc6bcc5050c7e33aa62fcc4b188a3d8c9784afb81de03ac63949e1988a17dc4f08ecb28ba221c442827f189630f457d937917ee1e6c6bc4afb976a3114625828116fe2bec7298d2f00b52786625936d1dc6314478d89e125e6454c3db87d1110e317a4f0cf1b183231146258829050227845fb9153110a36bc61e81010e821e6c56f49e1910a4c749bc8b9b110e34bc4f04f1b988a312c21b92f09e034d7c5cd451581061452771c3d718a133e681f8cf913e93b2e1eb945690574c1c5da4829910a3b2c41588289d9720ac6254e8b93ce35748a6482b910a20aa744d0a92299068e07781a2905320a461e4e71a98630ea733c40d1fbd38c6266875a9c571d2c4468f170f263c4461e4caf995e00b434b869b0b7226f2657c157195d38863d0836b14cd070e21981c306a9383e323807299bf0eb432e804319bd352e1ac82231a960d5a6efc6f70df624ba6d8c5050c8e3c826c0c505179d10e636e84390dba088c1ad86dd0446184c3b24d47a2a64f9a2c8c067251e1cb42c88614886b10d49a74d2197c22ecc61d8b7d0e724692666c301280d))) (q (q (ReplayFast.packedGroup 6 0x20844d68d77114a10341948af321c61cf43a78f5b29c63fd49274e13914a0ca439c8ea1138120864108b151c0b236459f482190422c747048b370112022c6bb8ee31c2633540fe8ee9160a082459487c9110e3d8c9d68b0d16322c0459f80f12a12191c7024ee9a31a1f5c1e8831f0cd2199492d4ee39666394646a8b3e9c272cfc70988d71649384e4438b0d1cca0e2c5804e0d816e0d2c0fe93388a831414419854090432084539ce09166d20864108a31964a235c59f48219c262c842f38e0d114a01b4035806900ae014c02a8329167e236446a8b15166622147cf836b13821ce459488210f92221c5188c97161a2a845394e0d8d522c847048e13166d07ae3a781ea9c13234c59f4df389da197c30c44b189623f322cec0431f6a160c2ce4c93862e076464784a69477019403086e68b3f245c48c894d120215f42c3913d0c1507062cf8c4b038230cc51d8cc3260528ee2cf8c4b038230cca4386c32605167e15588850d7e002408d859f0cca463478e492d9c0a2c6a2cfc1c1186630f439c888702364a8418d86bf00121f5c5da8bf70f2a193c2cf8b9b125a4eb478e492d96c2013c1c580f1051e08bc6f993c48b3f1f5c2cf804f161d193e89f811a83830704443892d27ba324c913864f189e28ec4968c5103820c6c8408ef110ea0edc00b8729094d324e49693928c9f24b4327939294331e843d98bf718c630f2327c6bf1812489c51d892d18a207043278bcd14322e6c080840d264a4f7418e8ef1002e2dfc6278c51264a4f7418e8e0710ea2d84a4285dd0caa35dc5fb8a4d1c8d286649686c1244e31440e0822327624c92327d227147624b40e08a19244e5254154868f0ae2193c1fe4a1998a2311450c9325063a119c20f90b8947724b470687b7289924b63618a3b125a38347d687b5281124b66498e0905a623020e0c3f11c1a24b462886c30d920702706c01d1c1a046a6b6c65516c124b649683f11ada3b8c00f8e51254135b6459811b27b924b645983f11dd224b45cd94211a33489c9c9492d87e23ba462788b3187a2ed46b683271a324e4c91386bf063a302443a85dd17ee19443cf8893149631f4913831d10ea1ca41f88c3d176a35b4869876116fe24b4a2a4ee982363ba400f4ec38ede26f268cc8b307e2346400f93249ca71e845bf4d198d7e3c721f8cd1907e2313c9b78d1907e21b0c93d43f18236394c613811b0fa20fc47614d199a323c0477a931502353c0651d92e29deb313c99d922704464ce268ccbb517360c9c77a8cc30f6a22146278f010d7e434c6048d1916fd3c064428cc327213bd662592e7110a313a68ccc511ada1a7c5598afd167e489c15d831d10da21d44488845148217746228783179a2fdc3288e39149a343c6bb8ff319aa3ef468c88131f4d3ba677492a09dc75024729d2271ca3087c99c4e138bee0aaa706c7d10039382651d87669adb35b45cd8d792672087c649922725420aac9c94d7982362dfc1d18c4e9adb35e499c82230442324c913811b2812352c6a48d6c9af335e46278a85023535e60c3888d2672088c03392270b2a50246a5875e9adb35b48c992cb252a4ce26b6c38506ad356e5da839716fd07060e08c4f19864dba51dc0e11475352e3da801c9a33343c30289c10b0e4062608c7c100392d6e23494c90ad653ea385d0270e161a4a595c73f066a254a25fc6170c3212fc2794aef92d2083a52fc9091246254448184af227902d60c4818520d615cc05a4a5b8d7e4a420b5c16b02de04624f0c0190d311e1e169818500cd0a8e424880105464d32094c12927cd11c623881108253043c08d8129110a221c00f8cd71d420c4c62f8e9500b61e1c42fce1d0df248f23c3d313065e046c22c878711aa30c461d8e7122351e1e01e8a370c7a05da094ccd72741043e087878702520f1c42f491b8cd64d7a42fca79274104a615581288fcf28dc6018c1314222eba094c1290502043c08d8abf110e221475091290fce235451b8c0312362eba3f3cb7d18922e6462187e7176504a63c387cf10be0aac094491b94222e5242fc7cf22061d843af822309d61384965891b00cd04a63b081290ebd1e1e08793e68253295c27584e10d31043e08781290f610c2ea0288048253350c09441c59ffa2fea094c10f07ae046c02d8129110e3a8479692b502ee23845d38b71209e2d4a0bbcb7916b6413c5d7410f8f9e422c08741298f9e19c40948c97021d04a67b787b08237071418587cf147e046c09493a0823704a40e2830b02ee2e6c3d888850012309c44394bf1ec62ed45b0937b1812007ca3280f118324b2c89390f313ea02dc08d4177801207140948c2702ee2f8caac8887297e19945da8b6118121c5c9a3910a82ef0024628812902ed0c2e094830b0f61193e7a8847313790c2e327830b1a763142185c1c506162e6c32786652ab24f3a327cc33110a30f439c8b7f0f2e0c2c5cd8209038a04a46138b3f15662bf4604801f18321e1c13f87b110be31449d094bf16c20e848ec864f1bfa0cb41958d1913e2135426689991206207c8be892290bf04a43d88885003e09fc6048b7f18660c2c5cd80091c26312c443885f1e9226fe6a1805a90bf30f439c879704122ed421e8327047217fc4b8826d1446217c725430b910a26fc0948f1d061626fe61981c5137e52fc4f049bf878e30cc61e873916fe) (ReplayFast.packedGroup 6 0xc74277928f18ba019a1f0c1771aee229420688b3065237241c28a01264a4e4c6398c4f07c2177c5ae838b07422ec45bd831f0f9a37a22efc3e102ee0ca4452840d1aee37241a580b7140231cc6278af511664e4c9928021070a20844d98d0f03b2177c5bd8e1307122ec499780ff001e16644d38c050bca270477a8d4b0f961ed460a8e1917e630e41dd86f90d0218e43a187450afa3cf42ae4ef5914a30142f289c10baa2bd46878ef1063a38745f986390126399c6749227182a07ac43588471881399e2ea8e0c9c3b17548838e0d8b8221aa4d3c5d50cc642ec92880510b7a13b43e585468bbf22cc0bb9393264a07641f08329114a10346bb8dc9069602dc5008c73189e008441089ad063e1f3457f8ef10892103c6d18165013a07c4007830110d907c614981d915fe2bd468781b70366441c3588bf30c6a198c60285e51382024c0f885df12061d0c9908c39188224ee42288008bbf0afc49143e182ee0ca4452840d1aee37241a580b7140231cc6278af511664e4c9928021070a20844d68d0f142e0f7c617893b176211dc1c4838b02ca02745bd8b5d063e0764253940d07c206340db81b3220e1ac431a8663180a3bb42f28e2f1382438c354873d1e490f865ae81d9063e129c617800f1afa0c042ef8b5d23d630bc01089a70bee032c49e83e0934f2fcc6178c0524aa33222efc73918721f042ef493b865222940bb840d1aee37241a580b7140231cc6178c4f15ea22cc9c9932500420e14687893b16f60e845ae81d9265e384c07f800f0baa269c4068c41280242c47064e13825604bc33680509c1b489c9478c15180a3a8477a49a783b250f439b87330c6a198c3838c051dda3a8470c8604927705dc19488a5081a35dc6e48a0118e6313c4599393264a0e1418f893b134e37a67788cfb863e005c25381d10036003c0279210934f30443e08c1518721ce42f689c0927705dc9928a01063e097c1af8329114a10346bb8dc9069631cc57a847f11664e4c01089ad142e042c57383af0892005c4d389a91b463bc449d8165013a1e3c3ec80cb226233245f94c7391664e4c992833b07460e944698d9928622d8418f8ae7002e3bc460887cd0f820e1c6198f3b18792fe619d83a31b320e345d38b9f11ca531a573c31f1c0d289ea008800940305dc97f496782ee22cc42d93dc83d722943a4881503d524864908af487770eec60a495795ea2aac639492191d62b42487c7cd1d4d23c60bb8aab15ea20844d6840f1b460a6409e8920877730e42f68e7a83d726b47cb87f51eb60fa20e0c2c512ce07aa0bbc2e50382063c0bb88a506520eec08d8c332aaa1f1461e83871e750b960c7817705ca30cc08d8817189623b63eb8537a27e2272172c1c1031e05dc68786351832302413f82e50d52309c6f4860516c219c487241c1910a063c0bb8c3303820f7c00f83bb0c2a480440b90632ab2312a1ddc18f02ee30cc6bb93cb0cd22d843308c270236243c66a88f103fa3ba45f1418f82ee0eec08d81c1031e35dc20688b306520aac3e886610cca38345008f1d0c360c7c2778c008777063c0bb8d0f1166046c60c87d105ca0c2e4768f1d063e14da172c6610cde302435482b885c3328c11c91fe831f05dc08d87d12aa905de6bb840d11660ca41dd818f0cc20b8444382e519aa0d1c0fe80b721320c2c7b188d5157e1d8451b803d17e217b437c87d10c8e05da185c18f077619846bb840d06520b941a380b72132221c17089ad116618649898459081e027c149830a85cb063c17283bb110e0b84459895726260e2c46a8a3692af19841c2889d110e3d8c3e880510fda27ea172d36705c30eec0c7866111b235dc17082e517ae1f2444e838512ad0b960c783bb110a23641708bd91aee229420683290e7227041728b6915620e24a8542e58cc20cec072888706120d1c2f680b721322f4a170c18f077622143308821135a35dc452840d06520cec443918d1cca27ec66a834703fa02dc84c8a2715623dd460682e515ca2b9c23b845905c2103a172cf951eea30a2170cd77110e19848c68e6513f60d1c04e816503fe02dc0fe8cfb1f76240c4bf881321560b84172836d133e298c4688f750cc2426470e4a279aee103419489fb068e335467d8821135a22945b28b4315822dd45b7847708b202e47ca840f057a07a47ad88fd12ca207410749fb86762ef45b2838b1685063e1dd88d91aee103447688d717aa063c60d8a271b922fe45b887d7110e4eb44fd4bf987124e9a513c1fd04123ba45b8418f91da236446b8bd5152e2b841dd89ad1aee10343e488871ec64eb45d38be916a611dc22c80f10716191c2078b2719aa37d486b81e9134607f46b389611dd2453486c8b711206010c4a7818f022d0eee15583ba8deb0c7c80943bb910a23646bb86f507762fe46068bd327d2289c5a88e67110e2e92513cc970f92235460943bb8dea23646bb83bb17a22ff47c587c9110e2e8c46b8bfb192e2d3c1c5895792ae33521ddc8d91aee235446b83bb146e399c9d143bb881a179c35483291c26306c5eb8d771a1e0cec5138ba90776463c5f5827916e601448268b550cde42ec05b86391fd5289e7ef8b5507a652fc072805116e645bc1c48a269c2710346bb8d0f0f921d7c3b084c503fa18146e48635070a227237ace13153e2ffc5748c0f0dea3bd6406881d103e)) (q (ReplayFast.packedGroup 6 0xd1c09d809d041607c40fe8c4f00362fdc3d4831f04be2bf4085865d009e224c148828b14960edc1178c7d176a2c6c07681c0827735dc20683290156259c0078c4b02ee313c1f08821135a22941f2938d089207a415e88e516c2435c0f8801b0892239418f81fd009e0a441db813b176907c657e802318221f343e08c19186630f47ca8fe8828b197c87e413b96c203c4324825f15fa008c0fe8bf7009e0a2c1178b1b134626944b08a5521b2224c47e87a9194102ae4b3800f189605dc4d68d77114a10344598329264a4e4c18f80ab068e37d40b28b6115720f92055c967001e312c0bb9325063e22cc9c98c4f135a0cec1d2943116c22b9c22480171b463bc409e8c111831003e0bb932507c2008c0fe896702ee20844d68d0f114a22cc194833b07be0b5c4698c47272607640078b7b063e0f3c57f953508924cfc2078da303d20af40f88205185e083c3e6896512d23bc41448f071afa06dc09d89270b0e05140558141182a093460286b70c15093635f8c8c828b076457f831f079e1f341448ef11afa06344a68af511fa140c0a2413b95ea04ec09e88fd182a1d9c25584f10d7e4f6a102c9ad02ee259c62381d916f62bfc2248da3026e0f3c18f83e103fa2294459832906761d2c126820502c204f460a93950e9e110c4e08ef1051221b413d80171afa333442286b1036e55bc6958b40849b26b4224840f0526368c0bb8967188e229419480ab13821cec6ed8c80840b0f844d6817712ce311c0ec8b7b15fe112420782bd03d2368c57a8821114a0ca41ef8205049a06340e0427b8cc64f0a126c1d916f62bfc17e83cf063e2bd46be847d1de209341bd844304f623ec09989c10cc63a820f8c3e1135a05dc4b38c4703b22dec57f8449081e0af40f48da303fa008c41088a506520f7c05b8165013a07c4617820505fa0b641bd91b485b330bc57a8d0f1d461ac431a8663180a3bb471785e50d6e44ac4e0420582ee2dec1e783e103fa259c623831f15ea208445283290512110c60a813f038320740e041f1813a059405b81d915fe0f3c18f87cd03e23bc46be8288801f10344d9882102ee259c1f081fd00460b5c46988b3272608241028d770652003c1c28347016e26b41dc8bb108ee059422c840f07662fcc04e8c47185e07fc0858d0f114a0eec26d82d9182a167483e42d9988e110c16c459d8bce18e404944db95ea032c99c8939182a140c47e43bb902616721d9cc2f03b2311c57a88a50bba441c33687cb21fa37cc375869f10ea0c749138c151d421a046ee857d20f9003e0bb83e105ae259c4698c4711664e4c12f8209185e076441089ad1aee343c206832907662ec423b8389068e02dc0b2809d1c2603a47b589a312c20eec2ee91070f96387464981b5001d0eee12f8e1301d22bd40118bf300a204d431a8663180a179486c80931f750ece0bb83e105ae259c4698c4711664e4c12f8209185e07fc1028af5004620844d989ad114a1034194833b07be0ecc22187cb0f6a30540288c39077617b437c85ad1f2a25f42cc901d09b6368c340857d1eb50ece20682d702ee259c4698c4711664e4c12f83e103b2008c410832906760f7c1d980510b5a17547788ef5063a198c81545ad83b24cbc00b800f1c0e128c07f831d219204aa1d9c1d9116619b470e90fd002e381c251831d218d0b5e0bb88b327ba05dc459938b07c205dc16b88d307660b660fe820905b115063d187410a811676104820515ea008c7dd932120f9140e7ca9034876705dc4698b5d05ae0ecc5bd859d17620e2c281459d876e33ea281c8d302ee2d746bb840d0652435c76a82d707660f8441089ad114a2ec423b8459081e07a415e8b7b063e2bd40fe8ea70036013c14591bb031a070440e82d98ec230ba0e0c0231212248c0e08951120627042f9814485af234c1d983e1004605dc41089ad114a10341948af516ba110c60a82d716f61f343e08c2f1872082c1018f950e72270440e8fa11eb625fc40694e285af05dc1f08443182a1e3c4108d77114a10341948209074230bc76a90d70f961ed42ef8bf31872161c02185830afa0b5c28186fd107a16b44e7852a85af05dc1f084431aee0ca42068209185e229460a882107423b5486b85df03fa204c6208765155a08140118af503fe1ed461c8f95120625fc4d694e3027e23f44f188ff0f962fcc02185870f1e1c3c4b3901d1f26255c20782d705b220fc14989bd04e6200c0e8897112ee218c6848cf511a2167437586350e69110e6a58c11088630ba26dc17715ea0f840118821135a229420683290d5e1ab426d83e5271a0af47af44db8d5a1abc0bb8af507c2208445283290cfe05042ef8b7b0f9a1f046178c390416136a2efcaf5004608247dd8c2f0f6a3e5461c43b38baa177c469817716ba2bd43c7859901020f840118821114a0ca445b89a7182a0ecc09f8141027a23c4409881d188230bca0087cd0f961ed44388b7b17e630e418283a100863e547c9827312e2477c6ae807287670f840118821136626b4452840d06520f949c688cf08ba116c0f483b30d0523c61f082c502ee2bd4011896710423d7c4788c4120fa50041048871063e2dea4d3cd4b003a3afc04f45df91a617540bb8d77081a0ca45ae85df180a41344d345df82ee177c1f049a7a15e2dea2efc5d503fa355c5bd8209185e38342ea8ef10ece) (ReplayFast.packedGroup 6 0x154036805700d6014c034808f1546048c1bd8b3a8247048c59b820f16120eec59983a300aa01b402b806b00a601a40478fb325da08243d58fd312e625d452883a90c6a0f848a988c1164a108c47b8b1487c30154036805700d6014c0348aa30e76285c3ad84c51aee2c449f883290bfe0d247cc8b1c877723d447983b3962a0e1e5468b2482470154036805700d6014c034808f1546048c59d8009070d048e02a806d00ae01ac0298069011e2a8c036806b00d2015c0298cb50245083e107830a874f238c59f43879666202465a8b28841f023c1078b3b013e083c59d805500da015c035805300d2023c551837b8ec21ed41c3420f86f602dc107808901160e9c1ac8b1508660d541e28b010232251c6b38d0f14a60ea459486bb16420ecc58e88930bce1e3c7ed43b3887223221d4c7ab11250e9e1c283a906aa10cc58a437b86b22c54704915516750d66475837b1675083e1078358870f202c599435986b22cec1ad8433162a0dee47b8daf16490d6631a888d11ce23ac4748b33162a2c941ac835b288a0f142178499217a4a3ca72430b910a2cda047c08f16762214539408f811e0bf65998885166e0b8e46d8b3e811f023c12f82d685b3222458642d7908a20043ff886d10d62b4c177858b25fa0c82126c63f1649087e16686d8841f192431d821e811f083c3c7888511121dfc59b8b3f161a023c58c87bf11b62cca10fcb1d01ba2c02047c39700aa015c034806b00da014c976825f0112023c322889314a2294c4ba89d31ace36ac7e9853103fa13142698b1d043e0d6c30d946d0ffe20042c782cd00cd087e04580b701ba002c580420f8f1e1edc3dc8b371632222458683970c8a2cdc044808f112629444ba89d31fa63eac298420591a62cea0f8cc512832362a0f5d4bb0e0907060e88729082504ee1e295348237309c3268c0881ab0aa41fd40bd878624d2055c067251e358a02ec11b00ba02ac335925926f203549f340ab827607ac62880ab02361f440e08c0917ee017405e9215110e18d45b08bb5110a2a1461e801f1736141460c80c51d1e32647f541eba736046a0e0c2ab04fd04ee05590e5186630245fb805d023622149e48c3d003e1e5439c813b0fae312c40b8c5122a636bc5e681011e924d0442e84f6827730cc4428c3d015651249e48887176a193c604805d0236485439c8bf70f2a14145b0804f01e23a3c83492eb13e903b63af876109de085410f887700cd02ae055805d01da1e742458c4b0cc22fdc08d8887110a193c5da8387187a22743cd87d118661ce409d8b9b064e13dc41387ff20c618543699302827730cc0768c4b10ae0172076c05d0cc20356476811a817b193c44e40ab815630cc08d805d0d7e4ce410a821f01a902ae02e95690d7e198408d874b1282418c9008c9b0b45017602e811b015630cc3e88a85085102ae05e80ab086e02ac9e640bd9812046c02e82ab1e5a14dc0558c4b184e046c3e887db0f8a30cc5fb91f7187902ae02e811b231a1ec202ec88500ba1994334804f02361ec41e880ab063e153450982ff1cd902ae3d8805d0cca19a4027811b189634ec6288887017a2e6c505905e80bb1ec408d805d26f2317c628867116c24f246048635184e02ac61980ed17361acc4f38885279230f439c8887087903b608d83d126f21c5c62f8b61279230246138885110e30f400f8bb50e7230647968f6100ee27d45e68d0f13821074a2d40ab823601749bc8c510156448c5cd40bd81da02f43d840ed83fa1ec408d8ee9074d02f65da80ed0cca02f45fb40ed976a2d841c5801f0ea102f661e8b610716046c1e883270c6a309c5598b3f0a3a19d405e898f068a0ffc1d3831f142603b425040bd8a0a03c41c58c7d1aba2c6c74790d91b622ce480a40ab8fa2555405e80aa81db0c0473640bd910e2ed419387d12aaa22ccab892150cc22fdc5b08c0918be4f241c580f11bfe22ec15c89e7110a31f46ae8953187a1dcc74740ab91661f44185400f914a103445983291aee26b4410817712ce0f840fe8023001e313c57e8c4b01562dfc6bc93931f7207fc1a38c33016e03b409d8df51f7a059405e8b6118120f949c68a1903b2198c6f982e321322fdc0288fb3183204b485d8c3d01d22ed47ca8ee50472115c48189a10f1625fc65b90050ef104ee0768d77081a0ca400780ab02ee313c5bf8fb918660f840ff8fa911664e4c4b38c4b15fa008c0fe88211366343c452813b0382248c7d089c103d641f20e0c67d1af20d1c05b833b0b0e1ab42c1857d0382302413f94850d0218143758651220e2fda0e0cd7916fe37cc50c8bf700a23ecc0e08b6103b2198c09690bb01d23b944d28a552a2907a62d78aac838319746808e468277003c6bb8177189e02ac5bf8fb91866259c6258c191a963de41f040ed82ee4c92055c17701da02ac99240ed82ee22cc9c940ab92ce003c625831f015605dc62783e1104226b44528329067603b41d2943116c22b9c00b84491de2103c6d18c1103d20af460c814103e103b64b3800f18960f840fe80ed1a5230ca076c00f081a22941f081fd02ee313c4b38c4b1aee0ca41a3801b17ee04ec04e80b7063e02ac410820b04061ea40f880ed16c207641e788e51de20a242248d7d002e08bc0d98bb5025e0db431a8cdc81db0ca4452882102ee0f840078967189602ac1018d77081a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b741298afd2ad22b8431f86f30c61136e00e8af5006e00d43c7816315ca36145148961006617b431984998df20172221c037006a1e3c0b18ae51b0a28a44b0801d15ea00cc57e881715f20f5c24c4163803a2bd43c78035006e1f243e78af115aa058c570863f0886273c6678d5d0ef221f483c4163803a2bd43e78ad50f922bc43e8878f006a00cc01b8163105a1dec514896101ba2b64a46849995ba17b437c863288872b5431f8f5681bb18e4782401d8f1e1da401a8033006e223400e8add0bda03740f3cae51b0a28a44b086330df22bf206ec1e701ba2b143b4888d003a2b742f6878f006a00c4019803720f241a41bd89f90e720e8c4e98cb715ca2b043bd87cd0fa62bc456a88610a5d03762218769111a007456e85ed0f1e00d401980370c6a191431d86410c922b5456c8ae1157a079c5728d851452258431986eb01ba1f7c2ee8bc524a2122e4908af883cf191456a87cb03cd110e3b4888d003a2b742f6878f006a00cc01b90690e821ce45768ae5222210f657c843791a62bf21bdc8931c7641e20f3caf111b62bf20e4c2b10552054c0a4856900cd01160048cd7172e079c1bd81c9008a23021bdc8c1108a1ffc6598d2483cf335c0048c2f117e230451f8d250f9a163ca1c41c980122fcc46080091a7630142698c390e72335c5cb885b08462f246618329074e179c45881c903ce0c7c4a98b7b142a38a20e4c00908462f2442d8d2519860e9c4588d3b180a179c66b8b970652134c61c87390bb6308c0e4864b2885079e029800908462f2442d8d2519860e9c4588d3b180a179c66b8b97065215e41ff8c390f2a134c39c87e915562bd44388c4f104e2bcc4a98883144628544c18acd0eea1ddc3ad84ff03ce082c7ad897d203a0f92022cd250012176493a8c2f06f630e40228b7b0fb242ba1bdc84506f501160048c4f08462f2442d8cc3074e22c469d8c050bce0ca421b82090f2e011421cc9531b29011621b851d1a763494211857907fe1fa40298009179222ac3cb82090ed20ca46028aab10b622cc2f28fbf008a254c57989af074e263c4fa8a230df210e47fa904d06965054a8f88230c0202fc15f8fc107c60674755443980a608e437c88a90bce1e5c19383890412257c4e089531a3e25844b18973133a263c0828b2d04da474c1a28349008e0b0c0b786030b3d10de0048ddb0e721cec61c8c4106f71efc75382d686173fcc07a8e8a8557238c46f847f0bca17dc31e80f10722041489089f513fa27dc43d832706620ccc68789b3134a298c3028d5106e6234401a830b06f60e9c1558b971b5e4df21d3cc13001230521bdc0350d0216942bd84af120627743f7855c8617237c62682ab110a305c61d8681107a20cc2bd84af1e7d091e0e692391ad1088646a87e6811b205c3f34089851e0a44123929c80db2d1c5d18ba5018a18f437c88a080d73df43518aa7180e46dc67c40698dda190c75d40578d6e3d0202ac0f106e20dcc44081a11c69014e1bd8b3700a62cec0048b33074e2c540468b3e80a728c41bd8b3701122c147028b151ca22ccc8c68635063e1f5c1e8806900d60154036805300ae0c2c7cf921524b22eec59f8b011632013c58e801f05222c8490e85050d521be45948d6104420314584430b86f60c2a214c5db1ae90f862ea89bc87671b4485e4359863e0d621c3c22106a90dee59f88dd11be234c1bd4359879e47aa171c14d00cd0b663548e2e849b198c96c80db234d08b63d48892843b1f346ec40dd81ba3f1c10e92d8841f0c6412294c4840b374c87e408f8dd6441a044cb3f01122cdc1028089166e2cfc46f88dd07650236470838681132cfc0468b2501122cec00488e11665023659f80891676002459988e3151a2c52044c0891dc5022e06286531b8502267028b1500d201ac02a806d00a6015c0478f9f041e2c24116808b16321e8c794806900d60154036805300ae023c7cf8e05162a083c584822d01162c643d189d7122602244438b0c811301a4035805500da014c02b808f1f3e0234044838920b9022e034806b00aa01b40298057011e3e7c044808b297e221c580853f161a03c411c892c845b2c24034806b00aa01b40298057011e3e7c31a8887161a0e2411c822d297e2c0431e80f1163a2c6c7b1899d167a4bb2116c88716122c64586806900d60154036805300ae023c7cf86e30c7218fc5808b1d1cca2c92107ce05162a097c443822d163201441078635049a1fb43238b00841f01a4035805500da014c02b808f1f3e381458a8887161a08b458c8239041e01a4035805500da014c02b808f1f3e1e8c04680892a9a275c4898f7503fa09ba116c7d5123628c2107c06900d60154036805300ae023c7cf92ed0e721e5c4438b0d04722c64aa685051aa6273a091c4df0c29023e0478b3b041e048c12f82d9045a230216cc08f16760b6459b835919ae2c52047c05500ae01a4035806d00a6083c976808f264d0b66047805500ae01a4035806d00a6083c976805500da015c035805300d22a8c4068b3b00122024599420f8616083c1cb82d8841f0b8c599820f16321ecc09181fd1fa625d45288e39163a42fc59f88df11ba234c58a8b2516760bf63699300841f083c17e43bba8aa08921bdc3b31675083e4428b37167e234c93a8b3a82470154036805700d6014c034808f1546048c59d880d1652) (ReplayFast.packedGroup 6 0x45da181c8d500b901b602e8887110a007c181806d174114fe07294bf024d01b645988d50bc2235c0368baf174e2e043ea891a8607221c02e8885003e2e9437c8ba30d5241142828639122a33e45d484c511aa43145d7406d91ae2e9c45985e1044252fc3ea85dd00da13ec18145378a0a18e46b044bf8f4636b2245c05d1cea3f5c48e85e109ea4f043d1850505c110a65be8bb3187610a45fa4465a3421c3439841778f9205dc39481830f86430c03341778f924af4114889d001246844de82fb0ebe1d840bb8a3b23ba37320bbc05d0b060e140288827251e184c169812d090647b40748e7500b605dc5be8bb3187610a6a5187a305c105de1c2846502ee26741b785e0845319bc02887ed0012209c0408711039e14fc29b889709161cc4203928b04523dd43af8a57155a2012203c6bf003d08a6004805d0e624f542c1873510ce176c4138407085208a425f458389ea2fd225fd55b084e1414a378cb714ca17840d2928f05520b5425f80b70afa23642298dcf11a115f639c8b851c5a2da2214ce7500b6503c213842911b22f4c5ec8bd7179e1ce456f448b911619bc02887ed039e01743758709036e06d40d8928b025a44e47eb805b11a2298c4c9899f1c864fcca07871528de379a203c019104e222c004928b024e1cd439885db0aea27842458c9b26360a4c7ba8e751fae016c947842708523a844ff8407257514de0e7866f026614dc44e453f839e19bc1e69093026614de43181b50e6914c620e91128a0729d47cd8b72891707dc24544db901a30c46038d37236e1d6a245ccc713c110f678a872c8853348461842ef8cda32920d2c4271d420bbc46c8c3b16fa30c45fa8dcf180e08e439c863903490bbe5ec8bd72aae2f82133c5ed0df2413a102d4d1179107ee3ec8546838722349c94163883a4f8a084c2ef1a6100d601a8037911a00dc4609392806f22344dd4035806a223401b93dc81bb2c4c6034037878a070c01a82050bae099c01b8163287a163c33681d926661cd403280dd10d6151c8d094230e1a04bc08488451e060064942410986a64b0438885110f1207ec06740dd878a00d410285d7287a1b440ec866d0e6a1a7c06e811f0f1e1f2c21480b7025e06d48e281092a2d099e1e28163006a08142eb81d90cda1cd4a1e86d10d3e037408f841d094611ac4de85c110d61e3c3e58267016e10a6589837b980e234c60442058cda4b2c9ce81c303b24f7c87e8a3b2925070e33681d9111a08140e19107259636a49ee426786ba04bc4e1934507f508161e2888d0e0e1c244de81632211079e23483f505de127a0b1c5dd192500d6336803481bb03741cb81e702c623045d9416381ba0e5c0b1941a83cf03741cb843302c650fa0e1c5d70d821cba0b1c0dd072e19b401a8bb311a62ed206ec11f249100de33681d924a2128ca0681b70e1900d60ec811f078a08140e1403183b2099a00ec16315ea10f40188ad11a760072018c47f02c62bd406e801d02c633c4245401d82c62bd457e803515b2058c57a8037157a19541bd8ac115fa007457488db11a623745788af915c21f0418f801b15aa013c6eb8ac90732079c57287a919c200c20f3c31f0f82371201bc37b15822bf40b18af5003a2ba446d88d311ba237c5788af915c22b4418f953708523492018c16315ea1944018803703cd0dee57e816315ea00d41bd878f02c62bd43d98ad50f562b943d78af115fa519446988dd15f22b8469285dd0eae232224cd4652842524a1bdcafd15b2058c57a863b0bca0dec46d88d311ba237c1d683a315e22be45708ad1157a35ac56241e78f523f8a0b1c01d110a2ba206ec8f715c1021e4238f0c806b237c56840338bba37e200ecafd02c6007457a87990f3e1e4c5788ad515ca234c93a8af8803b037401b8035010e2b742f680330df218cc4fc8cb7003a12643be873903ce136c5724499806e00d40438add0bda00cc37c863313f232dc6b28aed02c600743b48827105a2bc42218ae50f2a1e5c56a8ac10cd617740729273113a2e744394443a18a21ac2ea8aad0ffd079e01b8035010e2b742f680330df218cc4fe89a5003a21fc39c8ae511aa23645788ad1192e221c55e8ac906e20e2c1ca8ac51b4e2b020b1c08715ba17b400e8035006200cc01b816315ea079c57c84990c6627e44e98cb71b0a1dec57288270ebe131457e882d15e2235c570886b0b8a17742958ad483cf021c56e85ed003a00d40198037147e079a0b1c08715ba17b400e816315b218ec78291cf13ea1ce46878ae50886136e51f8af8888718ec21bc6a91f2238ba0b1c16315c223a447b8af91a762b420b1cafd11a633c457c4087810e2bd457e816315f2237c6618ad082c7021c21b8af4810f2bf400e8769006a00c401b801f02c61984ab486bf098a021c578882d08862af426d877b145233d40088af9102e2b948008ad50c8e14b226dc7910f362b948008ad48887007464b88e315a1021e00f9219016e1afc0048bbb15f20e144438ac9088653e464b8ac515a22c2c69a80868887007c4438ac917760e1490c80b7006a00c40198037157a094c56a86471c06045444089f31289094e00f86bf243219842ee8d590ba205fc13e90ea82c72bf406ecae111c22bc400488d715f100763b48035006600dc3c7801d15ea058c5728d85145225842218af10faa2b5406e8ad909b6)) (q (ReplayFast.packedGroup 6 0x2e320d3c06d072a03c44428c1d003e02c470093a10f6209f43d1850500861b8c323929b171a25144e79173078e0454296858b0f0105e63d88885003e38049d0806d18764e1c5af823901e20e540bc8bf50f4636c437189f9173232dc8b9858b190905e60368885003e380461d823927423d8c33281cb186234e45cc40b1910a007c036805d07ae02c420393a10f6205e48c68281187630949c3941918862df43a08239034e2d7c32181eb1ec6072c6188b990f2e2cf487d41eb98762fd43d181ea834f221461d806d231a2df411c8887275a52fc3c787c9034e1ddc618839b17310a061eb88850162101c9d087b102f2463400f806d00ba221c46b8c1d16e24a641888a231456269414088cf069e2d4c9d694bf0f92544454d8b3d17190d3e078839506e50a061888cb714ca2214058840700ba235c60f8a45183a0f5c9d0801f25421ec418e86c725ee0a0403688d103ba112402d918b02ae107c742431180ba235c44280b1080e0f5c9d087b102f246345b88c1d003e221c4638d9d0f2e2fa47b18c1a82f30f5c44280b1080e4e8400f92a10f620c7436388950cca3002058c3d7110a007c036805d110e02c40bc8f1d27ce4864ab48661128202dc9f784c52656049c1ef815720c61a4c38389bd10363fdc55b885305420c44070889d06a20d3c16a481b884e4e2427a88d928ce2f642bec5050af9014e0298956803b00740298a5e901700740298dde8cb7014c00e865a8fcb00740298afa8a73014c00e85388fbf00740298c8284b7014c00e825a86d3007402983688fbb00740298ace8333007402981988403007402982008807014c20147db80a600746d047c580a600747dd478b803a014c3c544b9803a014c25c40f3803a014c07947c380a600743f247b7803a014c88647a780a626da3cec01d00a624ca3cdc053003a30fa106c05304191e6600e80531df11e4600e805323851e26029801d0fb91dfe029881a8ee7014c755476d803a38423abc01d1ea51d4602988228e9f014c3d34727803a1c9a19cc05306711cbe00e89848e2f014c00e8a0e8e2b00740298f5a8e0b007489846f3803a014c84146bb80a6007488a405f803a014c02f46b3803a014c537467f803a014c838467580a6286a329c01d1f45193e00e8fe08c9b014c00e8ffe8c970074029901c8bff014c00e8f5e8bc300744834007803a001a2efc01d1209174600e88fe8b9f014c00e8f868b67007448145ad803a23f22d2c01d00a631c22d1c01d00a624ba2cec053003a24aa2adc01d00a6242a259c01d00a62492232c0531211105e029892680b3014c02c43bf80a6248a17cc05312010bce029891e84a7014c7c941e780a631d20bcc885003e05e430a86172656038444e83c707a640920bcc3d7110a007c33088950cca4e840bc8fb70d2e1a6c6a2901b10b221aa0bcc885003e0f5c0588661112a19949d081790c3619a444c88871d5a094c81282f302ae10740f389bd09520c7403385630b9e165a179c885003e0f5c0588661112a19949d081790c3652ac1be901b0e2221aa0f5cc3b17ea50646218b5f01e249aa0bcd0630e16409c34985b328b221aa058c3d7110a007c4438f6301624e843d887c9275a05e444c81eb0c364cac2778ead04a61d843b6806684a705ec0a8814b1dce12a4179847c83d705e41eb80b127421f24442801f0c221d7a0bcc3d701624e843e48885003e1ec49d686150c2e227499583c7204902c6442801f243255a4330948d265605e47fc91a7043202c2008c885080e53b400f8a5b137a0abc0df92190022094473491f927562d6c400856b22721e1c1df80b0837f221400f86612ad2101c0df948d1ff213bc7ba80ed05f2295c0f541bf910a007c33081bf01ca1f5c5dd8253079643b20dfc885003e55a40df853f045241820dfc885003e55a420394ed037e01340ba9063204e0c0ea0087fe83974b7c1e3915c80db0174443806d176600245d781cb11c22a345d3406d910e017403688d7174d09f6509918d07a20c7c42486651cd901b64438303175e01b444285a3082e3d8c2ee853f1772027c435884704f9105e2d188870b3a2e041818baf00da411402e8ba10a0a105c3af876101da131427784e714ae2d943d181eb175a20cc7318a231452063c67a805b02fe21ac43685c5059e149c1268647168d05fe3af84ef09ce07ac3b08661110a1c44241928f234e185c9a8817f08c9120e443888505a60b3c24183f508d20a0a0f5c8850d322004203940103d608645ee4417910e2e842d18303175e01b404f85a5082e111c5698066882f41144438ba90f2a01b41818baf013e14142ce8b810cc21c3c02e882728023624511800f00b6296c2ad8ba509663dbc8c684168b4b198403180610daa2b6c30b84f320c606140bc817f00320944635928507ee11940db87308b47221c2ce8b8106062ebc387806d1166411402e878f0fae1f243ea948d17522e845d284b3082e39942f04229910e221411494008b3f41849308489a51e559a20bc053003a1be4282873916ca082453f89fb168e010c323865b0912319c88a917d099225c420b82748b3b221c1818baf00da198402e889f208a44d45218b470b162ea404f87390b3a1e3c3ea948d17422e9425986470df201cc8ab89f5104e26cc3ff90610aa6338cab3459d910e01b4330805d11664d7c2f0458b8f92) (ReplayFast.packedGroup 6 0x4ae4653844902f907ae058801f0cc244d42c540b1803e002402e888503d630ec9e08885003e02c415181eb16ea01b45218b57072a03c40088c0f0cc201749af83610faa43cc5f680b70c8e010c853914c83d7007c05882a314860044004928b0cc201b4443888503d64d7c1e3878f0faa0c2411c836121e60d540fe89c306ce2fac5a684fd0e720e541cd826d060a1284254844903524fb47f283fb00b50e6e008806d110e25cc4b88bc318fa016c644834e86cf007c05882a303d60c24330935f0faa1e3c521800906250d863309135003e0044965842f076616440e8849b1e2a1c32189c06d04720f1c008928b00ba221c44284fd0a0a0c445a88b550df21ce46c2931718ce288c5148a2b065e285c4b0891300b618cc49a836103fa405c29182708623141411c80f10c8e0e54747906913fa21fc8b24309803e02c433082a303d64d7c3ea878f14860044004928b00da0174443888516de0b045b98b4316d613f439c86470a0a455ca6b8a49104e016c2cf8b7685471f5c1e58bba83d7007c004805d1262007c09380b1148601b40f58bd716aa121c5f541eb80da221400f8127110e02c452180110012017427e81eb09ea23120f5c73909fa1414462926f145225847478cac8163007c004866100ba221c44280b101ca399429f93d50b06556c779850500da017449881db8e722cf483d40b181621b44947801f00120044945866100da017444281eb187630a4607947503c62e445ab88d90bda03c41c58bd9231a0c740268b7503b608245f68647008645348278e89200627d402d81bb016e27047b386191cb2500483041eb81624a3c00f800900224a2c330806d00ba221c44281eb08fe463418e82a3009a1be42f681db084e0a045c39277168a2d8c28286472b1d0a0619389fb05022d345aa8b430a0a1ce498b4281864e03c41408739110627044d289f506e236c411c8b6a85032dcc3718bea83b71f542ee81751d3a16fc0ed41eb803e002402e94eb110e0c24058928f0d3e007c0048011251601b402e888503d60a8c5c28b4b0df217b4193917b12aa11247eb8a031cbe43d20f5c00903d603c48fe41eb88a607aa058c885110e01740368011003e002494586610c2a131430b80b701620a040728e650a7e2f645eb84270afa2f3a140c885110e01740368011003e002494586610c2a131430b80b701620a8c2f6902505022f645c28bd706122d2c193873901e20c4444142818cc2185c8128885110e01740368011003e00249458615098a02dc05882a30bda0a048c6804d06262e4453d9277171e2d145b180f1072a08e43cb8367134a0dc41b98331066639d4224846108be4ba433a8b870c8e41a21b3c9fd1456220c319945309f605d2189c04d0bda01b402e8887110a27ec1898b5701e20c444fe914d0c66191c27d817517d90c4e44389fb00da0c9c026801100124a2c18980f116862d5410487391b2d0c4e036832700220024945831113fa220c319873909f614140ba8bea862301b4193805d133226941a3836f1ed60ffc22483f700b50a8e00f8661002201b44438885181a303c5e98b8b1cca46344fd8ae316de08e469c42818dd61be486687310e5a2f4c0ec81d70bb62c7a058c453001202c40f5c8d9187630c460b8b990e7217b419390f1085902c623f800901e2236461d8c3116be1ce4072853f27120f7c215401f99e24f9c4428cf1003e0f1c1e883d3016244a4442805d00223d8c0bc89c900da072c0e6cbf516be1b8c5cc40b1803e0f4467883c7245619841c2806d07a603f4078806d064e0174442912902f208e40e68370803f02c400f8cf126b902c600f8661113a1e3c0088cf100da017444388851ec61f4402887ed0162072e02e8abf225203840bc40b19b9e4f8200fc661113a1e3c678801100da01744438885003e097c55f9129047202c47b180510fda03846e78e7117ea528c5af85ed0c8e00e2070c23900ba235437c85ed146e2fc49c0864706c6233401c40b184be1e3c678805d110a1f84abc8cf100222afc44285ed00ba217c03691290472097c945873901c206fc4168a37072a02c20dfd4a7160503860368cf1110a44a411c825f0cc2017446684591606016c5118313167a48aa058c011251601b48bd93ed064e016c189922a803f33c402e81790cc222743c78cf124e61f4402e888520860044945806d157e44a437c85ed0a0a007c46a882d1862362c39c8a29196e2584532863311a20d9c56f401f80ba221482191290a0a004455f85ed0df24a2c0368c2d146e1ce4323915729ae3e24413805b24564184403848880230174442801f016238040708661037e4f9c008817907a2072c44e417996f223545be401181c2221400f948d016203840df8885003e3804894825f03d6479c9f381790cc24864036805d110e22749b9935f070a34ac375915f002223544168e75293a528c17041eb910a007c0708407016206fc70093e702f244a403682390cc2017469180fd01e20e540e5891b24562c6c0e6c99d167a55e20e5c885003e52340704179a91a325a070c885003e02c4700805d27421ec413e81a702f219a41e993ad297e138c028911d054603844de8615039a468c80592a0834f24445be4179910a007c0588e0127421ec413e806d00ba221c0bc88d7183a4a645a980f1072a069c5f48f630cca457460d83c71a72))) (q (q (ReplayFast.packedGroup 6 0x41e053888705e101de076801f014e02b40088ea100ba221c4428a8500ee51d45f68c3b106e30a431c84d31c5e279c6ae8c950a8501de54280ed003e029c05683c700224a2c750806d00ba221403b918d2086217c28286391b7227d44fb8a171a1e298c083805b1dfa10740fe81631db9041e22c94d711a21ce40834077950a03b400f80a7015a0f1c008928b1d4201b402e8887110a18d444a866f009e049c821885f01fa150c07889f513fa27dc50b8d0f134a298c094828d03fa3b740b1841d00b6116403b923b0ee223420b1ca85002206046ea80b71fd63032094c0a7078e007c036805d110e22141178b2f247609740b1805a824f0f1c18f854d052207d412e82ff10d903b600f80a7015a00449458ea100da01744428bff1dd62f9428280b1150a25245fe8e9500b61ce48c6863529ad02c6442801f17fe029c0088ea100da221c02882f1031d02b61e39259231e04a2053c01f00ba029c5e888ef00ba007c0538bd10012238c60140a78022017444680a717a602b447183a6815b017400881a517a5029e053801f002201b402e8887015a114c7eb915301d902b602e88a90162029c008801f1d4201b44438885015a1be409380091b5e3f2c5c288d1064e298c530922f13ee0dac39c811117b62f5c7678624824f017405680a70022007c03680ed95ee03b45c28aa1044a2d2a076c0a7003e049c4288a85025102b605380ed015a4f9c093c66b0faa090c09340ad81da0174053801f0022221c10680ad044b14fc9f3420d91b201720f5c5ad05e503b602e8011003e3a8403680091b5e238c51b8b950df24dda058c0a70022007c750805d110a2ffc5ec80b116ae14fc076803c81630044442805d28ea01b431e81ea814f004400f8ea100da017444280b1014e51d45ff8bd916ae50ac0f5d121151e078c02d8d2f2999029e0588011003e3a84036805d110e2214053818f041a08e40f58bcf17ce2d34a1584530df20d3c69f8542841b01b40088ea1031e0174443888516d22d0c22982c128560d8454788d900b634bc9fa41eb80da007c0088ea1016201740bb8b4b11c628dc46c8c34831f2db45a78be502ef1e8c18840a78162004400f8ea100da0174443825f014e05dc0c78b4f1dd62f9432383ab151e2364193805b180e34bc5c4418f80ba00440c78b5116aa2d3437c891511b21a7c45f8b5e831f50ac036805d08a6004400f8887031e0cec8e38e871a9a02b20c7c06d04be0044750805d031e30345c587391962016c69781a591b2305a0c7c39101e2114c45486f9229a44844fa89fd13ee2364471887f0662285c68789a514c60aac6a8837311a21a9c355876b02fe04845f8800917e905fe6168009186104860908cc882ef3a842388a8717a62d2c5e78bd117ae27d44fc88a90df218f428284d30e721e546338a171a1e274c48a8f890eb608ec2c086ab02430b1410640a78162004400f806d00ba2a140538bd316962f445c286f91542215434f8e2715ed029e54280b1003e0044036805d110e114c05388d90159029e54280b10022007c750806d00ba221c442800922a6230405383ff02423bac9ff412180ba114ca1594711d0e238c51b40b18162039401e805d003e04844718bd0824302c4072805d232a02c40728177110e048431c850501ca00f402e882d00221c3c0bf93e71166063c45486f919da47c20c7ca930e9e30320bfc7d1242905de05880e5007a017444280ec816319bc00f801100da017444280b1079a05dc004889d0f9206920bec59d05e505de01e89c901da20b44718ea117a62da45e78bd10df208e42828639007102c6036805d110e2214058803d13922814076832700ba20b409088e316d22f3c2828a208243351c7eb40ed91c62f62058c011003e01b402e8885001206943e487610f92007c3af80b1059e3bec11285db003213c2058c7c91bb2295c337889d070a002400f8887110a1d7c43684f1104e08a400c822505a6120c8f68e75091610a200fc011110e2214330801f01623d8c3e481eb024203b4072824d0ebe1d8410c84e7059e034443681770c2d03b609081eb003e02c43e4866101da4af2090c17d03d602c47b1801f0cc200440368887110a39948c6830906c208e40908b45170e13f42828362824301b400880b11ec607ac0be8887003e3994330918d0012073418483610f922eec1c2928b00ba22141938ca3133a267c0c78a6300b605fc1518be7024251421b0c2c116c62d0c5b58b271a7e36c20e6c1cd16f90c26442805d00da00440588f6303d605f4443801f1cca19848c6845900b605fc1b0800925160c244fe836705462fbc27e874111050d9e5c58b451c1e2e1a1b0c87f11020c9c5c58b45170e2d8c92e86f90f46455a184c661003e4634036805d08b2016c0bf88871cca05f40f580b11ec60c245c9874118f50c264d28661003e46344438e6502fa02c43e48bbb070a3d8c0368309169a2dac0788e908613198400f918d00da017422c805b02fe221c732817d01623d8c008800925162214151c4fd0a0a0a8c37193170e822d62151c50516862ddc07886470e8241ba0bfc1eb003e02c43e4801108863dd452b817e82fb07ac00f80b10f922eec1c28f6300220024330806d00ba221c4428c3b181e51d45f685ed03c64f04732918d16ae2dd4078864700864534744904f13fa06ec02d89a50766) (ReplayFast.packedGroup 6 0xe601c801f001201dc9d0408d803e00249d0407780ee023400f8011001201dc1e3915d0cca1a8c31a94bf10b617b49458f2d00da22140588c3b184a2d7c603817f015a3d82058c01f0022002435183c725163cb4036805d110a235ca678c1d16a6306c08280ad8e721e144fa408d8faa519488194212596019c8798eb501a501de1e385ed00220024945801f1e5a0174443888500ee235c61d8bf5251a27e44fb8cb714c60234a3788d118621124a4e87c9083a0fdc44e90f309460494756408d8022007c79688850012017403b88d718762fd494689f9196e0f1c0368827283202340d387a3047205dc6428b5f0f92431454d889d18d64d5c435408d910a002461d94a3003e004413e8a8500d501de0048011003e3cb4036805d110e22146128c1d17d2141403b89f913fa32dc4d2808d119a291441f883d015a09f454286a3299e245460d40ad983a141454b81a7253249bc43f87450e860dd407b80f5014f16cc2d1408d803e221460e800900ba221c63f8a85034e4a647f3407797d230746d88e5b15362d4a01cc009003e3b7a004c01f00da01740048039064e0cbc02d8d2f171a23845ca40398012004402e80391152304c7978d4311c62f4a01cc01f00721ec201ec5df12a100e600880391a763a8201cc009003e01dc01c8d3b00ba221c442808d12be2584053803d19c90236008801f001201dc01c88291a76023402e8885014e00244598c370e7205fa053c82d240902367c087d10a7501de036805d08b226fa01cc011003e3cb4036805d245e234453189f700ee041401c4077910a01dc69d8eb117fd01de008801f1e5a221469d94d527661f3c7c04039801228dc01c85f7001228dc53189f70022007c796805d110a28cc0318065050a238472d4039803e017444292050e72393a00fc0a7003e00e47d886d8807322fc00fc011003e3a84036805d00ee02b4046825f016203940288107039a03b419380fd0f4600e4354812681fb2f9c5088b4c81db2e1c0bb8b4480732214443806d002201dc056808d01ca097c028810700ba007c94580b101da03f411c8ea102122d34a1582810a0a0a8c3e48039104e110a084c06d00223a8402e8aa102ee2f9a07ec25f039a27240e540ed84be3a8409440e5815a01b4046823904be01dc008928b014e007c750805d0cd6039408583d3192e0764a5f8eaf146e1e3c42f922b105a0c9c8a780ed0a8a50f439a8a3b1d96513c19192cd094e4cfc2c7844907da06fc4028c2a81db029c07294bf03b20f4c335808d04be01dc00f8887193a45bc8d18ecd05a2129c08483fc81cb02c4056806d011a08e412f8077014e007c008805d110e22140268bbd049e043c42f922b01fa03c41e081048163023412f80ad00ee004494580a7003e3a84036805d110e22147758b8901620c9c1c480e51d8a0134817899d134627044b087390c662ff427d8175021d03961e994bf1d5e3a52046c0ad00ee029c008801f1d420174443808d1dd6301c5c48b6d24b225245f2805b0a0a0b944fa8d7301ca0882046c0ad00ee029c008801f1d4201b402e8887110a03b460b8b6f17160f4492c8be70a0a023424087d1192e013c5a881ab1d1e07f44fa8d772559023692c8b8b181a09e404640ed80ee029c00f801100da017444380ed24b22d8c5be8bab15422d0c1e994bf1d5e41443f340ed815a01dc053805d01da2e645c38b630df21aa4282863924e2245467c88951f222e3a076c0a700da01740768bf516d61aa45508b4d192e03943e8904281db017437c806d064e02b403b80112516029c00f8ea1110e141431c8db91f12452c07389f50e821d146bb80e118622df43e88761192e07f455240e18c72343c6a889b30df21aa40078feb01260c2c06380070bbe277c4a88002815b01dc00880a7003e01b402e8887110a303c5ff8c3b106e078c5c88aa116ae325c0708b7501ca1f4405640e1981e01745ff883715422d5c64b83d31876038431c8bed1ee2463c05640e18712097c607805d17fe20dc5508b5703b20f4c3379475153e4a2c750830b01c2279c4f88d5d131a26648a68ebd0d0203a48dc8133016e01441a4851d03fe3d12070c25f192e0f4c41b8c3b17fe01746078ea11fd6181405b84c522de14d4028921714f202b682087e680ef029c008801f1d4201b402e8887110a02b4076807700a2041c0b1942b0a8627d468780e1181e30ec5ba8b571fd6413c05b805b083a43ca070c01f014e02b403b8051020e03b4a1580111d42058c44288870a8627d46878d5113fa26944d9928b00da03846df81790f4608e45f38bf5169a1aa47f5868101e20e5430280bb06e212bc2bd83310ead05e600f80a7015a221403b84270f1e014408380ed285600447508163110e150c4fa8d0f16fa2eac8df40e1803e029c056807700a2041c076942b00223a840b18885110e150c4fa8d0f01c205e45b58b7d17562454302882f16e505e600f80a7015a01dc028810701da50ac0088ea102c62214443854313ea343c6a889fd134a0384036805d02f22d445a68b5f0d520c4c417860482f308e40788395069e0dc4230845f10fe0cc4199867520d1058e00f80a7015a01dc028810700223a84036805d110a51d4094c6f905822f9c093c17716a10386442805d002201dc00f80a7015a0144083817913923a840369129157e03845fa817716bd)) (q (ReplayFast.packedGroup 6 0x91e04e81650285090e1c38cc109d64b2a11fc9e7131e3e12114c5b312fd054e0a983f6844b13543538e2e844301644f24211a51e18720fcc2f703f107d60fa8256841b02fc06381ea83ff17844b741e9a0de288c1b28d8483873bfc33a41798f4203cc449409184060d1201bcbcf11be2fda008c635111a316c6298641006e306c27680110c32400436d87650f0e2302008c88d002235fa01bc6410022308401b8817250500de008888d18a634ec86d4011911a00dc56180110746190462d8c530c6a024426f8d13183608240e18619016e05e450f89991a9d05e6008888d006e2b0c3208c5b18a6344c60d82090f5602442558a970a3a18ec0bc887f2166028a0bccc5b0c82223401b8ac30022024431a8c531a26306c26f81c30c3202dc7b48c0b21d217b430a82090746097c1a4898f12a607a439c8c1f183a1efc16b40a390fe0cac196875b000e411a048c179111a00dc3208c530122553c0e186db1a76028a048c1790022223401b8ac30c82316c62986350122083460f8211250620340ff42118d92302c2f690e90c3213142768c1b0f56082439d8438841b05e44468c5303861b6c36e86c929061a620ffcd13183502460bc888d006e2b0c00883a30c8202446298c5b016e03446898c1b04120d244c781e9183e4e4c36d86dd0d920a9c4f041e9911a1904629880d0e764a0c3648c0b0bda43a44a94179911a22fc9c940a3a56623049cc40118c8218d44468c5316e2028c0088614812f209c6c440118022190431a8c5b111a314c5b880a3012213a403380db0c2d00463208b7102f24a0c31a8c5b111a314c051900106fe19040bc863518b6223462980a3200200443ec89e880230044032888d0122316c0258c530c6a025c934866703d2153a04bc63518b6223462980a3024622340488c532636034431a888d18a6028c30b401180ca028c446809118b6012c6298635160e025c0088f271ded004631a8c5b111a314c04880a300ca2c1c04b8179200200dc320870b0ae627a418d861701a20844a9e95411e0e004421f4097a002025c38585771caa130433340978096479479380970d2505e645f80a3911a024405183cf26f9028e446809118b6012c3208c530c6a088405186dd00ce4a0c27485930aa21f4c3ec8c6e8147089431a8c5b111a314c04882210c820c64051820d03fe2c1c69d817883ff012c27c808303fe03ea106cc210632019402587c718c63b24783903918360b2c10884df048e26f4289854f0b5e16d44018c8a81470894446809118b6012c31a87d90146083c06640a38c82089462d888d01221f640518c1b009608a416581fd06b207d4117847f0c6a314c11080371586307439c87931a764a0c0bc823f098a137c309875b041a04c450a8ba72ade2fe40748e6e847f012c33391e50a36321ca5e422598b62234048804b0c822f5411290db04520b4c47588c1250508a63ec831b052108964468c530dba4e62110c0db03063bba01bc641111a00dc5ea8c5311d64b0c9414213882e262a107c5130ba6153a106c3bd0262447c107841083ff012c1de81ff00ce479426f820d048a10441c7420d851a0b3c14741ff89d217342a841e397a6237c60c41db8e720e2454a41cd90e217542ed82c91379072e52b91b081af502406b947e838b163c3ff41bf8b4625b411f401f910221ec6678d5d003d06ae0e792390259069e08a81170b3a05a60b49048834b1414524402b8f7e00aa0c7d26500f1060611a80a682ff06dc914417980ca1b920bac0790c2d058e14d8714825316842cd852e824f24f41df41259b064ec2087c5b31015042606f92d500cd041e277859681fb036c0c540ed80b22092072c213017902d68c9802c8023055c00886970d92543487a846b14b63c72008c011036e06d434680b5204d004600880810b9206dc3468a5b26fa25e49c940b582ae0fdc87a856b0a2e02d403340b182b21a6a056c20512a5023640a881305e501de352825a80db3cc45bd9363176101ae10d90dc80d348841794039949635745288cb7003f39ac3174009803e002478e80110012007c796806d00ba221401c833b00ee023461d8c25015a01ac5af80b12946013c0e68069045e15349d0406b8c6a309433486710d46301ca5188e119f201ac4178c48815b007c004808d00ee00e4008806d110a02b45fa80b116be52fc9d040b1803e00246128885187617b4036832700224a2c7b089f51a1e37f46038f631e7630c2056cc25187617b419d928b1e5a147431f85051f1230c405881cd07a202b2058c3d3015b4e843e4889c811b00e4004801f00da017404680ad016203b49d088d7231a2d4c5b894bf275a2fa43e4850501c903b633488d716a503960ed8c1a81c30a9c03340b1807201b41c580f1015a023403b85ed064e0024008801f1e5a017444388852742235c058862d13ea27f473d89a5183e0dc413e92988163017446b801f00124e8401c806d071603c4056808d110e221431a8647231a2fa40d392991ec62c6c68a8c1a815b007c02e88852859023601c807700da0044004928b003e0174442808d285a3df42f683271e5a017407388d7299e396c5f489f5138239ec3a280e0811b007c00880090d4600e403b85ed00da0cec796805d011a52fc46b81c480ef0044004801f00ba01dc6054039803e004401c8c0b0012017403bc8d7182d) (q (ReplayFast.packedGroup 6 0x78a2b8c57103c5158e2b181e28ad715cc0f144078ad6078a010c87f080d0076010801c80071aa400146e586521e6a0f4c79503d1193645787de87030e0432644db8e96136a36ec78921bd02a643d80a885e30f0c1784179872e05e236dc7ad1cfd066632281988d9314fc71e431187860c420d1c6fb034506962f681a481bb037424540b3915e02ca0c9c5eb03251a9645587da8d4717b4524469d98b2122a055c65f01551a663e68ed2850b179c1424175875a05d2106c0210419151e1cf8bf885df0bbc2a3469599e61f92346c7b319bd008e01187c4819b1f1c0664025804a1eda33dc0250ead083e3df820e8cf31974723422b8f7208aa33bc65f1479075633181d4861f01941874037806e1222338ce2b00b919be87384de8cd72a642454669997e016a333cf4f09151996a4b843e80e301c42404661a862017232cd4ef00b9191e953848a8a673c5c02e44bd897a14ca321c1a923dd19066cc84f08c7f138486a462d91121722312c69503c5175e34e81e283df15bc3ec8dfb0096073c2ee8e9303de26f22e6cb9909160e7c5f040098012401a165c00905950a9e00482a68593002416445c98012315a036c00900d916d60049374815b0024056420580120812029c00900a509ee004827a8b5f00249c2459f801240c22cdc00923c1164e0048dd08b230024788458d8012477a2c5c0090cb1160e0048eec8afb00248ba457b8012332a2bbc0091b6915be004937c8aab0024674454d80124f722a2c0092881035e00480d68a7f0024a7243d980120f6229dc00926e114d6004938a8a4700249d2450d801249ea27ec00924f913e6004906c89eb00246ed43dd80120f72278c00916f513a60048c2289c7002455544df80122f7a269c0090ced12ce0048c4087b700241ed44af80122ec224ec009188d122e0048c4c891300245f94487801219ea242c00918a5120e004867889030024602447180122e5a231c00916b9114e004888a8887002461c443f801230ba21cc0090fc510b60048c5488570a2c1e7804e833700249c940a98d021a1c0cd80a8814b3cd42f680a51ff6257c4b186828853177c4a144278aa61ffa203c73d0e7e1e621f8c7d91b190f5e3ec804b0cda46720f4c7390bda20c4322850503d10f562ce881f07a704f417943d192f616b4855916a879b003c52640398c8a141401c41e9938207a21e5c009176239dc5e4415580122fcc5cb8155185d098e004939484b3175c2a542518012428a058c78301624a2a0d0c1a110010796421855b147102c612c80b104a20564158880101620964128815902ae05440f2952f2202019c4de82631e25094605881e504a102c612c80b1283a002405885731a321a6a058c00904b202c41fd82a91a3232ba058c00904b20f2c93d8009257215ac9c98cc50d8202c21e5c00904b20f2c2b887fd07fa0d8c93d43cb8d3a002412c949507aa346405841e58d1e1ffc12c83cd02b21a3c0ab81e504b20f340ac868f02a216fc1e543cd8d1e326c12c43cb94b21654a4a8066878f22a434443c18caa181430380c30f6d0ef647c88c8876b14142f68aba875704fc1f343a7801e26720fbc1f71e950e6e2f695490c590e462c78802871f163430d43899dae019a1c3c329027e255497c43818042008c1a6405b80b62f2202ec05d189d07ae2ac855503d50dd61cf914286e70cb42d941e3801230540f18c0b11ba30620e4c41d06b60d5c1e18226834307243ff419d833a0684856427f953a3eca0f1c009182a09fc0f143718b3a44bc38b41758cba3702091c12302e90d9e2ee87cb10e50d8676d9300843b0c7c10e414980ce05241fb427f951a09fc60b42e385c6349436b85db0e66126c43842e386c2176c922930110d237c20e4c2af055207244de85650ade0b8a1b1c469211d0d8692388c8807300e4449434f863e0f0c2504323903a0be2189c0e31b1d090e1e18242862301f43688281052242f439681d10622123c189824502060e0a189cd4102e90c4618f84a11e2a005a148c1d90cc60ecc965939c84ff002460a88d3183109062ef895c847f126c24e835c800b318c6048005279219f45b08b9b176a08fc6288309048209fc4ce4241976a2d84078805d189e361c5cd847505220902184c9f504ff343c6bb8deb11763f7a120cbb516c2017462780f10caa2a0c2d381a111d21e4211fc3f1117d00165cd8c6318122d84062805d189e19545da83271b0e1ee43b4851d183209fc1848311047e357423a80f115060dc414885a70c5e3cb4405896d1396143400284ad151a0904a54848517c50c463dc8c6318122e6c13f805d189e2d8432a8d87176a0c9c0628c190612314471b88eb1fd643844f389f11aba252c5cd8c0916c2031402e8c4f0caa361c5da84751c7a03c408986f70522118c25989b8861331f411f4215842a1eec91942f781a206aa178c31f0942369475381a91bc10b963cf8e6285af1ce46c28aeb037d0b4619680eb0172400a167c8ad12aa173a165cfa5201d0b2660285e706d50b062ea85db2a8e4b2c6d281a903ae35f41c042ab83b20ed420e846709450a9e00d88e50cf10a8e18e8f6685230c9c173428d8cbe4a3c80042858aaa1a9c34042818762176c2ea801716cd09f618f953683b722e40ed4279830e1cda0e7c1cf01fe04ca12ec2092559096e09e80c90bbe24fa127c98d2169) (ReplayFast.packedGroup 6 0x4b2c16ac05b08e2003c1c5899d2a120172136c4af0cc6118c30884ef091209b47d99445088611c4371828b851613c2136c66308c6183c308863509de12bc271875d05aa0c7c18e84f100ce0e54021816103ae062c17c895900ba05843ae84af01e211fc387826d112206340a581c71d110b5607886351de221b443a8e550e3e1cac25284a906c60c041c2805d00b626f4a8481af1346318431241ab89da000425e83e900ba13bc17e81ab088602c424484af09660024136828b09e21e8c11c8e17145632dc4d28a650ec2148c2ad806705aa10f4309944508e201b41938ca30ab3112425284a103b20f6a21ec55903a20764231839523a6016c15081cd137a218c21e455b83ae1b542acc4a50e6211246f64523863a21a49478d9103ae1cda145c27d0f9a0c7c487804f05060bfc145426d89de1d74136831f121e1a6414183011d6d09b63ae81fd088613bc27384af096613c43d182391c2e28ac489826d10da0a0c18084a50942075c0ec917707b509b6182831d04da019c1c2862300d906ae27784e70f6a3ecc44881d10a461b5494786130d3245dc18e821900a212a40d583da8a4722440e8807f0e621cdc5548867063e16c466c878c87d312cc00084ed09de0bf42458813102a02c425784e307fe4ae402d82050ab2148c43e87470e921fd43f9871507d226c44b188b70d0d156627782fd09164b2c23892b900b6003c53084b30ae6017430b87871f66110c0ee86eb0e5a32342ea90251caa1892291c05d09de0bf424592b900b608141ff84af09c61be422c8813102a058c45b878289db13b400044bd800212f4276ccf104c512f6000865f1a2613b4128848b0da6185222ed46528424c7a1dac5b50912148c1da40018002017203bc63703350006000843f00ee035c0cd842b8f6a28fa03dc31f085601ea125c7bb109a092c18a878d10de12f43af42318f9a33da0f9c7cd050621b418082fb07e901de2b78001087e1ad43b58077046207ca15fc55b00a6277c36742318966110c3a080090902229c27485e70dde0b2491789f501ae066c2b7831f0f9a08c4141805b08b212bc3cd914480ef15bc03b805b0966110c3a080090ed6120435a819b046201a2129c4af09e20e141ca806d08c651949e341f380d214d203bc4b309d21ad43b5848108860024278807703e614d203bc741114e138c2f386ef0d422554441922f00ee280c22e845b058a0afc85a8681028215642ab82531252014a3b5c7850a691c3663190bf0f6a4c2c44492b91f661c3423584691bc233644e285b110d51c363da8fb31d8e4c2c0e583f7029a45da242c35706aa038c24246b58d6a15ba14dc78f0f6a0a6a366c8b303351ad60cd8d430f62016a127c24f13cd00063a582630002016c31bcd430add12161fd802d03ed0a6e70b84428463229c27486ef0bce1a849178955089215bc50184231b8e42d2000c74b04c60004274805d0dde07ca000c4b30e96098c38687890f621214444800083e715bc034c8c1117e1b34692400180ba229c408880f0e7612bc22c876b00021fc42f2922e8003000423884af08b2229c39d84e30ade01a44688827107220ec7f784f100da08240f9840b19fe3fd20f9c2f905e616943298955110626bc4d28fc907d501a65318a611f8a26b454085ad07c6102c179400188e212bc22c88a70e76138c000829b040618dc2f3806903e63fbc2b741f3895e13c4036823103e63caa034c8271bc223440c68a6314c2264c4d68ff500d20faa31bc459110648bc494856f104e08c43c044858e96098c259873b102201743c4880f0f62002422188a70ed611c42f281df245e347c4b085f709d2138c24286370d6a17fa03bc8a70bce1a844aa922f1406116c22e80770d011ec6194876b08e11e6e0748a6c8f131d2c13184810f0b34ec2b74783914e20e43f88685285e17ca3c0cfef09e117ce1f483e3027a17fa0b1c8a711a248bc53085f3135a0f940b183e28eef081491847718d2638cc0f14685914e20e441d87ef0d0a05f609f813d02f90eae45387f107561bca3b5ccd70add1d5e45689b30e261564340474f8a12133467c47139366270485a83350e291c36259849d101210fa385c741106a3412054c9b3115a11041b5833303d602a204ec7490e8e343c4d98e251c5e0a1485a809d0cf51b9e6c388e500d918b6194871283df15bc2e48f33170a0e945a592ef070a18b45e7866d03dd18b62b78b85074a2d2c977862d17b23ccc31e86e70c8a1e7c5f1850d0e1622a437c8ebd13ea27e46788d0f1366274c65b8bd10b024d54383869f0db238943028ff305761f72385c56f0a1a1c2636088be8e0f22fc28646e78bca2f44678850c837f1de457581bf00021dca31ec4fb0cae3602100c5e50401008643e8020897321fc25c44db8fd2136a054c88101510bc63e082f0803f21fc00f41998a0a06620dec5e72391068e0de81a289331ee424c41938c7a064a0d0cf0d03410a1645682848cfb19f438646e18cfa1b9a34dc67d0dc115d633e857482bf19f40af41e38d36078a349c69303c51a5e34b81e282b305640f1414f829e078a345c68b03c515b62b681e28d8f1b1c0f146cb8d96078a347c68f03c5052e0a581e282a305440f1415782ae078a2b3c56703c51b3636681e28def1c240f146c58e0e078a361c6c503c51b0636181e28d7f1b040f145738d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a434985530ff60a740f68228851707dc05480ad0002098c360897883ef0174056800103ee094e46c84de84231ed44e241f7a2a6122a054c0ad0152122c0d6d1530001052690489bc8153008c24085e7015a0f7c25780010966138c04f8251102a1aa402e821109e20a2c0d6808d129a0a6c0a481d703a2224422182390152288c70a8d650f4613ec24485dd10ea0bbc18e94ca829312cc2578023015a0f7c24085e7013e094440a86a900ba084427881ad09c602344a6829b051610f4456800104a622440c6814913661be4341868102861fcc5404149800206b414584b309c6205412884af004602b41ef84810bce027c354805d042213c4046894d053610f41298891031a22b44fa8a61029212242f386f90c722344280845f0b390526145800104a212cc2578023015a0f7c24085e7013e2054354805d042213c40d684e3011a253414d843d04a6177443a831d112207dc23592b90291094e25984af07be179c354805d09e20a6c2718443098208e405492b91446482470a8d650f461224129803310b217048d091070c6a118c37c86288537138c3da829b088602a451141ad80ba0a2c21e825100020844278802309021aa4259809f1166179c05684af02c20ff42218741097a019c0d684c10f1e1f2c52784888983176c25984430e8213c402e887510d60c5c38889bd0b8216fc955825985de12243d18a4e835b176c2788481037607440ec8463009a0e5406181ad0f9613ac019887504b20c5c2df89bc897b058424085e700ca0c74370844b037607642318395018606b423bc5dd1ce506b62318481091235540d6444b8ede3d9c14181cd137a218c78a873287fb058412880010516027c05687b5112207441fe82a300cd0ff6145800104a2027c05681f78f6a224423581d100fe3ecc53881f7255606c41fe443d84a2000404f84b309c6209c00487b5112221b4435818d063a176c379806702c202321f2c7cd063e07446ec8f66851722cc286421184a2027c02e8023090212cc45988ad015a12bc00086f905160844221874107ca11c4759850c87cb1be435485e7064e2364550922f09be118c164c44911c9084602e86f909021aa42f388ad095e4c5423883271542118c10886810fe648bc22488e50af9084624086a9102620542f388ad140627ac7e289550e920834108428b80ba008c24086a9013e179c25988ad095e00243f587ef262a1a0423891e3140506ae6f58470815b12cc164848b10262054102805b27e2008c24084af09c6017422c80ad0d520a2c45c823c815b0174164848b04c606ac056820500b64fc401184af000212cc1f2844b087a1d1c3a487f50f6a224437b81d1102620542408477135e22dc4f58211016e083423894210ebe4aac96580670d86052c0c5421189020844305443d88b2220c4c184770fe210f4917447788b222e41f1443d92aa298c441898312a6279c40988150fe20a6445c88b7087a11da225c3e500b612bc02e845909660b242458813102a06ac056820527e2008c000844300121d0473d922f12a6220c45c88b714c2279c4c1847707c60a6421ec6eb0902138c38086a505f2059430386390a7e441c24443e9829618921f2c0230bca12021c3c29b09e10bf61c5846285ab130481b42c980022a3405640ed8bce03b4355813d051626bc50183eb0fee1a1a0d5c0ad03560002162c74904190a2e2f38fc512aa1d243fa87f30e2a4b3a11ec9af14c60b52056c5af0a1a0004384805b09be0a2c23884010b9212bc225820527e2008c24084b309c6179c17e83e508861d0416480ad070e18b44aa93ed1446263c06389af047a08ec73083e303fa0b143f883e9101e1d5410682f30eea141c2ce43e99a5210fa1f2c2fd04be008c24085e700b6137c145847108021724257844b040a4fc425984e30ed201741f28af308f225549f68a61131e26bc73083e3058a25ac40782d487cb016c26f828b08e21004257844b040a4fc4259859f0fea3ecc1f181fd210e26ba17ec0230902179c02d84df051611c420084af089608149f884b309e20bf41f284431f6607f4730898f1356432c23c43e58e82397217ec4f10902179c02d84df08024fc4257843f0b3e157a16ac3e507c604fc09e87f105320bcc46886fd0b390a2e0008daf0a1909b63a485ac804700040118cf10b3508462628a708047000401181ab84a22a34245402389da000401181ab00c601948d341ab804613b40d584bd000209b43b282d30f0e0842136ca710966110c3a08489095e09b4231829104fa1d943af847109e207f43c785051f32334a136ca71088612cc30c8adb016e04242388327071601743b2875f0d3207f43c784f10692334470b402389da06ac53884bd091212bc00084b30c6a198c231826d19fa122c409828b05aa008a145c4430a0a122c0bb8e8f09e227d46d392b708e1008e67e848b110217b42f785f10ae6186c05b8023021211c2011c0f109120e2c011898f132e31f46b38ca7022a002c2248043037634f427840239daa0d240fe80231f660a2a136c66308c609b42f6806900ba122c16a92b92596016c2388459001e4fe216ac88110fa198c23190bf08861a4416a426d8cc6118c13690bf088605dc16ac21d09e109b6331846305fa4ae496582d5091506ae27684bd095e000425984ef05fa122c40a88130356198c231826d2572) (ReplayFast.packedGroup 6 0x13bc244873309e2110c0e887a30c3606941be869685eb1204145805b0002008c02e801708e20bd4369928f04c632e40dc42f588e21204145805b0002008c02e801705ea4c0444481b885eb33c499f428f83a23782145c15f00024ae420f86d1116a02a20dcc0090886008c00084b304c6122c689800f0912288c2828dad097e35943c784f1045e0edc18f88e5009e0a3a013c5f702be008c000805d004e11c421982812596098c245843d044606e431a92510a7d088e3998555093639ca0dcc05d09661afc2ca86f914e202e46ec886b062e2162013c05d0bee0ffc0af8023000212cc0dc805b2572108c131848b043a10f4278822308c614fc05480c507421a7c35f85951bd61be44f880b91332009a111c5db111207646cd84430e6612243d18a4f0d7d06e619d83ff0046005c0af800109660f7c194847913ce263c11182630516118c0ec83b91c0e4cbc18e89bd088a03fc77381b885174d6c82682738f9a13c2111c5f707fe34942ed86d70e661cb40ec82a708c64134278415f8002008c0af8263086a232436c871d0e36491c18e85c1032b005c252415f80022a34245815f0f1e1f2c3da84430f9a01440ca84f100ba10f42448001004611b418b8e0708c6010c03f808309661d04375867d0b1a12fc9b5854124d6288c24085c501d215cc11180a90706016c1d8800f08e10656259874109121bac000802300ba10f49b58481032a26f42ea86c50b8242c40d2928f04e318d4754858c832b1bdc0d286350b1a0ee40e7415f804612cc444844302be20cc02e415f8046000473380170966122c44484430e82057c4de83171c0e21d42ee82810e361c8c244847101524cc402d84f1001e288c25f415f8966110c3a086eb00fe1bdc388828300ba243c019831d09e212243d181a526d61634126848081731e3c3da87cb08863ddc24440ad9192122c02d93f10966138c0568449002e01742ea8c5d0e661cb409280670376125431a847121623bc4007884b0f1e1f343e589471446298422193b71c3e13c424488d120ca08dc1d080431b86065405c878a815b016c25980ad02bd092e2ea85bb18ba507a0afc8c90916057c4de85d518ba04940338471063a42c400784a11de2212c51183b70f96110c27884890e8212fa0afc1d109460de40dc40ad80b602b40af824b00b9057e4de815f0baa3172125c8c90916074425187330e620ec42ee863508e2122400789f500e6084e4448442815b02b40e8814b216d02b64de85d518ba019c87b90b1258e1a4a054c001004612cc233897904c6122c40a881300ba10f4056824b0716363c1fa81510152019c18e82a1039a26f42e08386815302a42388979091611fc10984b2849702a42388979091611fc25992b90427087427884630742216c271888928ca110c244858d0e8214143d18043097e288c5148a2b1aee33d44899029098a1d940fe917d042641ca056c979004601741318001096602b495c888928ca110c244858d034a1e3c3d18dd9063e13c2111c31705fe21c20fbc7b5112107b618b82fb10e102b6011897904c602a4245805d087a119c23184b307ea07b418f80ac83db119c25083b7015b295c444876108861e3c3e587410bda1be48ab84888153119c1d8841d126a1284111821b062e0ad48a84023800212bc01180ad015201740fb828b151a122c128843d03da1074138824b09da09ca125c6bf0d862d24125427388c609c4260889104e61774019887505ea26f436283878b761a4a139ceb309e2110c11c84b309121e8c9db8a291456359c4898273060a376422542719d6613c420e805d09661e3c3da87cb070e110c2448a2b0472244c1f784bd00c60194276846300860e5413881fd06b6038ca5a85c289db10740ec83c507fa0d8c251427380860e5413944bd8f6a0fbc259805d070e28a46b387cb08960c7418b80670982075c1fe89bc8897122475984f1083a04ec22584631aaa06ec0eb8043072a019c08c822327ad0fbe20e86bf0d86019c18e8223027651141f780e3232e073496388591e2a175a0f6c1f7000202b4054828b151a122c128805d087a12bc2598471064e0a740f686bf0d864ae4033831d04961e3c3da87cd088613c411c85591975092e778887506c637c20f6c4af08e20c9c054805d03ee0004056828b151a122c21e84b304a2229c011848103da112412584bd08c63f7c4ca8cb709820e1c44884430e8217945c143878f9a0e1a260c1570dee1a5a25ec05d114e07641fe84bd137a1bdc1c587330bb64ae225ec0310912076418b876f0bb642f46ec905304f61e3c912844287fb17543628732849702a402e84af03da118422f844908e207dc00080ad05162a342458251004612cc27183ff083202342ce85990496076490483db937a0e2e0ab83f68497092c4de83e503a20b161ed84a284970c5c25083db049607ca0f6c001015a07dc14580a9151a122c128829d095e11c402e843d0966008c24088b903d90a7623884af00da0e2c3e6831f08c60a6e778836311c907b61938a8d0916204c40a805d114e07b47ef834708c60764018848904521794193834712a6220c91789e7134a1bac1b68731151222dc31a820d098e38ba114c747058907b602e88a707be138c4ca898f145e342463e88d106da0dbc37580e903da254c3a084430f6a22440ab81d108d606e20f6c87d0bd6)) (q (ReplayFast.packedGroup 6 0x235c46884e9104e35c47f78ea7121e1224221878f0cca141439c877906ca18ca17fc2230b92057c12c804503350bf62b587fe821b0764086818f11c90bd6247940d08fa23242468c8e85c746840e6415f84461534171815f09d107d60b18407250a078c34981b103e90aa6154949506c61a3ca0542e38cc2088c470849c855b15c41b14259844600020d1c571292a068a128d1891e1a1ffc2b8856b080e0d8c4de824fa572054a0b1c84f02c506e60ec866d0371041e0668081020d08f63ff9261080e019a07dc0fb1d31088e0a1838d1736088c46d9022844701b40a1838d1736084c2e48385063e088ca9a823c8447050c1c68b9b044608f646e8b8c8447050c1c68b9b0426172437381d9031e14f210ac6a907f9084e0a18d8705fa11c20fac9bd055a178a0dcc04b1dde35a410a80af0a2218fa0d6c14b0d2d06ae2248459093e4ae402d414382862ed20b1c5710ffd050e257816300da050c5d785c9063e12bc5c08d87070a06ac5d3854703b2063ca9a41ab91ba12ba0d1c2fb032b15c40c8c6c50d250436a9b83190219063e69284230dbe176ca068c8f27a60d820a1c143095d06266f08fee82c7234c5d9415f951a17220a1c8db0cc103ee1ac87d9063e0bfc07d884b0199041e3ec831f0106174c21d80fa81db0cec1d1864081730d8c1fb40278c6a0692000c02704a2122c05c800081931aac09e824f0c0902e654685ae804f008c01388bf0b3502b637c8db8804f009c02e40a980ca01843704027804e02b4054848b0046094a054c74b0902179434f802309be216c00084b309c622cc36086d922a6017445682bb00b61be42278daf08e2100419480ed01520a143fa8a0713060f8a056c0270902179434f802309be000425984e304c610fc2cf86c10db2203c408805d115a1be405481ad00b6113c3ab8329066e0cd453088d10fe220ec41c86851406281c4f58983015a0f9c1d583d2815b17942028403077e00942d2893d0c16068c06440a9915a255450186830d0204dc3f7922f0892113c87a805a804f008c00086d30a19008e00081430902009c369848b004610f402e40238002050c2408027251e0c7401180a91c0e1b4c1318d130ae612cc2c685ed00ba1be405c819505a61d82054c1430902000401386d304c6344c24480230daa1b4409284710966122c409928f063a0aec2b988ad09c61124233801700ba016c17a8ef1087a003c206832908861e3c3e68a23047a1d040b184f10eea419499a89550dfe17d43c54027828612040af80010046323423180a90312009c2368017091e12542ea8cfd10e2098c41385bb020e02b2013c00102861204678802709660004131818903a207dc2218741028612040af8c8d0152016c011818f137a0c5c02e84a103720ec4238418f804e12cc0008263031207440fb84430e82050c240815f191a02a402d8023010601740dc847107624ebc1a7919903ea086c0c78382804f12cc0008263031207440fb84430e82050c240815f219a122424d81910e5a21d443886350f1e009c2dd805d034a1a4a0c8c4b30002098c0c481d103ee110c3a085d5004d06260a1848102be000464680a9004612cc39983610baa098c245805d087a084c39985d5002e176c6468463094a0c5c056414382be000401185f70312050c0c887330baa005c25183b90b2506460c480010286232413185f702be008c0eb81d103b2118c054805b03ee06ac2368017092a124c14185d510e21e3c3e687cb0b7635540c8847106aa434409241ab83ae17dc0d5847105020494a328554835712cc221874103b2118c464848b0bee003c206894703561cb415384f10bca088a0d5c1d908c6075c0dd85dd0bb61224033808b063a37bc278414380022a340a1419590ea3bc439481948287008c444848b04c606240008023028606ac244419189e20e8406284890086122c058800f081a251c0c841ab8966110c3a0869f0c720b8c12c878f0f9a13c41bc882710ca12fc5118d0f0356119c02e805b034a003c35f86c3024a11c20d5ce070942118c1d881aa86f342c402e81a505f71afc361806685c7176c2ea8729002e4f9425284f1063a1e8c03386c3034a017212cc4430c7212cc3a0887510d60c7c18b882709e21e8c42c805d04b2069436141438886098c2fb815f000212cc2ee87cb0066441c43a83170a7e21648838463104e006c2ee87410916204c40a80b10d3e138c2cc85bf00ba0bbc12c84c502c21b0c717808d05f21be44f3894d1a1235744c688d11662029485a864b02850afe2a785bf23390a360278c6900cd0a2e00d804f24220a0a0c8c08b022a06442788329209a26545178cb70966110c3a084890446179c2f585e90e164cd402e8009057d088e06283a10c5906262fb815f00020a342ea8189044615543998263220e190c24d8d251d820b8ca3585bb0b2d0626000815f0bee0a342ea828b00ba062417a84430012096417d86df04c509662ea8ef110d60c7c18e85bf09e2019c35f859504b10bee2f2878f0f9a1f2c2788489097e293c51186bf25724b2c02d8af308e10bd600085d51096491c43587b504c50a2e259859f0e82088c1458442851b008c2598213804e1d04109428b83121ed47d98d49193d009e14585e5004d0a2e0af8001004612cc240805d05160bd4219828105224b2c2178263051a16343688da7217e) (ReplayFast.packedGroup 6 0x2edc5c281ef0e724ca452685e515e50afe2d7806f0041087e1c588df17a100861c58021181218ec1c58021181216bc10f87090bce454c5e693f1188a2f8c6d7865902022e6c2008315187a1d041b58e2112a629345bf898f11261f34a82879f057e2fda18ac5af0856087e010838b181218ec1c5802118123114619821f187a454c9f88daf179a1e4c39d8ab30cb204045cd9329149a35dc4e08879101e20447de865305e50b4e10488ad0bce1cec44982dd149a0cac1968a171a1e20443ad82cb004900861c588df0cde237c2d782d322a61c241c58bd10bce00844448bd917b61d046d78ea514962edc5c2832903de224c710879f16d22f3c6b7831b062a177401986d910b223242e095311cf10e4e449948f149a1a7c6bb8f5c85a716bc42d838b043e396438488a922a6237c5438bd117b62f5c5ec8bb70bce1e4c6d78b8503de3a94579832912e2263c5258a23228e203c4088fbd1126387c17c86551232261c5a580470c7a2da410490728597179c35594b2843f2224010c5af004201742be821f059600de45f80370d810b2e2578daf08e20c9c1c5848109be10fc03784430e72454c02d839f059613c438485e703be25544b08a6304590b3637b8a26845b22a437c80ad11a2122441385dd0fb221aa10fc021000100de6d79153118222fc10f8e8d006e1b62037c84500dd087e45f821f11810446328822c804304446d7802122a6230445f8e8d0db21b04166803785a63244402924d0ae900862d781111b5e01b43f4885b071622cc8a98e7500422acc5f18c0918664f245e68b9b080219c431d8893149a35dc36e841506ea16243a84021822236bc8a98e751fae01b41c588df1c160e7c5438bd117ae19bc5cf8b8500424a0420240218b5e211440082930e120084449878f0f5221ac2ee8036804317945268a4b1a1e35dc4d689c118fa35741128fbd07c62b5c2048020822316bc1c5811122a63f5c9f88393086a10ec5f18c0927922ed46228bcd187a18ec3a0832f1cba45ec4e08b7f16c229343e688930f3e00dc15fc5dd0066012c33682be88770e4c8a993f11fae0e2c46f84fd1c162f445cf8bd90e820cbc2f28707106648bc37c86c0886b36bc03643938b5e10ac088c38b022239648a993f1080a2f8c6048c3327922ed45e68c3d0c760e4c1978e22880b0e2c46f8e0b17a22f5c3378b9f17b20cbc2f28daf0f2627040368a66822316bc20285dd07161efc8a98fd727e204445f18c0918664f245da8c45179a1cec31d8393065e02cc8bd8b7f16c219b402586570aa213ec28894d71b96433a088c38b11be19bc6d7806d170a1c2446f84fd11522f445eb8b9f0bce1cec37c832712be2aec16e896109f62da432b8110880b0e2c6d788b30e1e01b4a258037086a2acc5f18c09186643949e48bb5188a2e6c3d4873b291e0c9c4498a4d1aee2704408880f082a101221ac06d11be13f45e887bd17ae2e7c5c285e50f521cec1938c6c880b22b419c440397421ea45d443ef9bc62d821f6c8a90dfa168434043e78b0e162471743db841a0d221e9c6eb1cad0ed650b8d0f1382552c66443b3841a0ce47ea43ab8dee26f21cfc8ab0bf90ac61588152871733c42b7437386560dca04bc4fb012d0e1e2db857486fb13ec16b4379826e145a1b8c16f06890d9660d87a917d10d8620381e300e301c40ab940086330e7c0f742ff81ea19320bdc18502f6186c0f18faf0d2d0ad63d48bf6832315b40c842a58ace01e214ec00928de110a14dc8d311262e641d28b5e8513076433183b2850f119c0ec8e070cc642ec1d9831d10a6543a13dc031143a381a13cc4af0eee016a12cc4651411088e2b8869284270064041919b05690686033949306ae120c13c418f8d7e0bec965831d038212a20b1c28705121f64027415f854a1dc41ae4143834231da03bc41d02c646241b183da80e30bf4786815880db0bfc03b822302be050c2388327042601b42e4838503b2006c69688e50912063c05882590d3e0bec2b982d3059a01c431c85e504f6510c00088051002511c27a9117087d09ee26291170b05096611185c902be0e1403682131a5a076403b88e5031e122c23882592572016c0078a2313ea2744a06801b09121c3c330885b0216050c12f827b1fde3a9c48784430f1e19942828d850e7251bc5758365159a002417e84f3053618d431c873109021bdc30e94b101a10a6e1b887030c6109ee11185c902be0e1403682131a5a076403b88e5031e122c23882592572016c0078a61281a02c4224801b0cc2209c18088d1137a1bac0d78731191a1ccc312863504f6218ca23829b09ea1d7c21f429b904e088c2e4815f070a01b41098d2d03b201dc472818f091611c412c92b900b6003c51180b1003612240a183270536110c42280228537141483783650ef9096635f933f07fa0d8a03bc2230b92057c03b848b008a096203bc2230632016c03b86cd02be088c109806d0b920e1469688e5053a0fb41b18c910b3d01de111831900b61724036821302be0c7c03b84430f820a6c366407784460c6402d85c902be0d8414e807686c3088c0a188a30632016c2e4806d0426057c33088b3070a0d8400d819a86c317b42388327138227d437c8489076a055405681d91a5a18d424083b325710c6611185c900da050c238815f1146198437c85ed001e27d45118a6108b2))) (q (q (ReplayFast.packedGroup 6 0x27c010811b008a310c69b947903d60b4e444806c83d700840588c310e1e0ad406691b717ea1ea40f58110819b008432b8513019a143215ac021016230c4557864716fa19cc44982d305ba293440788110656285c6878d770a721d6c19c860302e638fa0d4c0b121410116010888900da06a4245843f08e21204231805d095e471c26f8001108a01143c0428388420e2a022c021064e122c1048d0d008a1224354825c835300840d4837a84c7234c60341a9804206a4128cc310483234c61941a983ca22240d4806d0a7e09445b0859116fe2ed412083a884a3079444481a9108a234c128425d908a1efc2ee8e9d088e2b4c18b806705f6075c62e83fd07550946010806d0a7e2ecc12e850d1ae2094212ec0210a7e46dc5fa94c114ee0442128c02116be191c5be829b0483336c12e41e580422e640e1c8d31735070642282508353008408d930900da027c01080b1176630c469b8b5f28f20c9c06b4183804214320bac845005612220abc02104c5049e0ab84c121ea0bea08dc021148d02c601080b0808b2a2c726402180422a34022410d9e2a26f207dc1c10949035e32a80c51eb102561b189bd03a2128a034c2090e76285c6bb88110eb637241a484d10816049c04a40458482008406b8069008a046c011404581ae01a40c18175004234ec06b80690856060c08d80fb0386011408641838022046c07d81c3008a2dc45c6954f183e0e8c2f68e21085630720bac8dd1735046e0108045118222fca1d8d24821b03b446e8c4516fe04046048c3d0236179c71040fb9a860082034c069004234ec0e18d430bda004402280fb1866309c5cd8d7918122dfc5e681010d420ea4458925281f723745df8b8d06520114076801111ba22ac60d8b7123f62fec3d5820907520e4c52684b109aa35dc8718fa907b501a6010843501ad01160108315008a1f34227404582ea09040c18011008a01b418a8069038604342f680211866309c5da8c4517361bb419388ad0e76257c4e08961149a2a0c44980fb0569060e034805c821b008469d8cd70b2230245cd8c33184e30f435086ed0d92245407d8bf6808b01a418a8021063e0edc02e8c33080a30f43c981c3184e1bb429d85ed008a3964086843303ca0d3c604801708ca3bc43ec8bf6821b0c5421193f10bda101461e8021063e04041cd8abb01d214148a2828317ed0116010831f008a34ec66b844b18122e6c6198c2728021a84338846f21220fba034c1a922a606a46d781c30df217b40c193f1062a00840d4801b00d204342c6843b063e39d41b287c106d62aec17a84fb045e1e344e2882703a248bc6ba84490bb63494252436b9cea01b41b5942917810dae1b5873b175210a45aa436b975a10a45ac42f59cea01b42f6858d082a270417a889a86cb3964aa48542821b043401042f5933a29348e98403112506a621d81c3073e22a40c180210bda0f9c39d8d3b11ba2fec0348ba7062a06a45c68327183601b421d8011004227047ac8a4d197a224c1e783bd06c906a60108433078636941a78d4303520ef417a41838876060c0ba831506d610f20c1c021151a008418a8d3b06d6335c034843b063e00440e185ed08da25244bc84010fb23b04778869b03060e32236c8a900da39d43d2839e877b008418f87d91d8203ec69283bc88cb00842198d92880b008418f87c10809113e18f8405804223046929427117d0a0e3ec828280d30c542118021080a01a2225c17500420c7c4388e9920361ffa211c021076e108c2338d5e880b22a421d8175002222240108cd703ca112c28e88dd080a2fea225c8a908760c540ba80111112008466b81e5076e0c7c2258ef1215e005c2508d250bb210145f2444b8fb223745f4443d91ba307221dc315004210d602280008853116403a441591521be41cd44059596237460d85e7171a30745f4954f177e1ce45e39147126e0d0c4ed44019152237460d8b8d183a2fa45d3873909b90fae0e8846f094d0f9e46e8c1e873f237460d438d8042108c1c5c36309490dd63e089e713e231f44cc91d3255a08bc0fe807a86d74044010431b8cbe154218ac17501ad074e1e281d301b204d20a7c4e7029d0afe1d2862085530aa42b89494848f1a7c34b424199ae00820dcc3cf037108b619486f91a1e35dc4d689b315e64c841658fa9050a1d2433f82f90e2a155c3fc864b07d507be1c686f908b20c9c5268a4b1a1e26b44d984412642342463e8d5d05960a144688ad7038e1e6441c84090c9907ae1da8a4c838f03d48a64175951a008208ac04302ea04540e380eb0481079669d8020838701a4010403d8bce343c30386051fe626cc456803d0996007201ec8ad0bce343c4d98ff30c0e16cc0f5894f227900de68780371fe600f207cc3dd0909007e3a0801e804300842b7406f885203e201fc5ab03c900de2f38d0f006d007e52689c114a232dc525801f150211040e140379366181c12390b480430e2c2d7802109be017424081ef006e10fc03791531b5e11c402d8329089e0e7c22187391f7e17945318af3007e27d4278822d0e1107be0008021871607bc604863b004207bc2d78037186619c46d78b9b0cb20e2c6048be315661fa442d88b3112629346878d7722a62f340808fbd06ea0f9c3a841ef871607bc46f866e843f38c43e141ef8042087c01b8daf057e454c46f8bd717b2) (ReplayFast.packedGroup 6 0x110c39c84f10f2e0e84231943d220e076464984a3018e4ae4262858f0122326c000409184ae4c34a1184c30821009602b8029004a1204023c639091100960018029087e110c0128797008b13c400d8182804b008405880250bba00a402e800300ae18d421f84430e721204238848b008a13142fc86011382254c511898f11b20d2426f820909e235c404b81fa808b0084012800300ae00a421f8443090211c40d580b10e72082480b90c1142a17ec4a940258052000c21f8057037e11c402e804500420cac19684e3090213342d6891706e62624300851d0916216c40f8759004a10641a6899512ea236426f801b09e241cc023810b0a7d0116238848108861ce404888810a7e0114063c03100361a7c278860b04123442048c021064e12bc02e86350916138c42d80b7018e03141a084630eb6287c48988d9103e207428682f9003642ec4c384f1008241ca02bc029087e000c2218739090211c402b84890b061e5404880cd0bca02c4a3440cd8886008442d870f09c6122c02e85e501621e5439c80d727f6046c4a981a913a2288c35b8a15103e02fc5668cc904060162048c7950e721204066809100b90336440833d067e3472048c0210f2a1ce4240888101ae288c56689d1064e12bc194805b0916216c0488d1b1a3a13c400081fd11b2137c23388e501990246010832d065622043ca87390902122c271870f018e0d0473e86b7103e016202bc0030052110c2408471087e0174048806d023217940108385090211c42458131103e015a098c7390f2e13c40988753035104c605880b7018a118c336804b0cae04c427d80e920dd015e01080b10916120439c895313ce015c4c78a151382288c4b9806d06be1474238885b043e06a4303869f048215ecac442418062118c0bfc3a102fd087e01087390916138c06380c5017e0d0c17c875b1232261c4d48025008e23641d7941504660c341374119888604640dfc021037e110a08cc021067e0cf4196832b11021ce4240848b1a3a046401080b109c61ce4440833d067e3474266837313ba1354194805b00ba122c35c860713ce333c4c6880d0a1a006c23384f10742118ca8f91070062381c2ae86eb063a1a0417d4091804200a40018443087e120404881bf8f2e06ae278801b0a1905fe00d84f0812311c4048843e8233207c01240918042110c24585e50a1a046408d881f0121046e20c86b9018e437a048c0b10e72254c4f3898f02fe046c45c809082ff02fc7f988bb068d046e0588739004a22dca21411980421ce424584e306520c9c195805b095e119c08c84cd06e6207c26a84cd077e083408d841913e2266459a411b877e08348b641198bca0464231803111ca1a7c88c84f0823327544f68cab00361d6c10484f080b3016417989e50b5a172c26484ff0a4d00a60148c09009300841314029804209440f2800300922b2ca25811902ea1ce446993c917ee439428292230052035c4e889f514462934296941119de361444992d3033e09940df411980423144a3c8bf5236e30ec39c80d713ea288c6f288cb28dd035e05883b480930794024811b0006035c08c879302eb234c61e411b863203b4883865706b205fc4724119816200844698ab3187a4f2431d9329149a343c43c850d00621a7c40f853881af00840f280d70b9a006c07640d7816200840018c3b0e721e4ca3c866718a201240f29329149a29445258a1710f2270465b8d5d064e547c5d980d70232063438194010a1a42b40ec8031077235c40748e130d3e02dc06e4119864e046412f837d0cad04660108739155e2df4339821e81af008438781f1188613ec32b82b4809314740f280030e1e0084058853f0092314461e8b6127921e4c39c83a5018a378c06b93290d720cb452688bb243635dc359834c8093234c01080b10a7e2abc5af947918760e9406287930e724ca406b8b13149a29445258a5306560cb46878cb71aba359ca60951f238213343e183730ba2256c48c88df0092425c08c40cd863e0edc1f58163280209241f0887081130faca0040458042166a001c0cd00060004240863902e9004e2068ab108b2264c25c40038042033402e84710916011408d80030912160c444806d095e0c9c12084f104a600843e08471064e211424581d9063e0f3c472827d088e3bc40d5887306c602242e2805b0082003c4ce89d106da14a411784fb0025090601084890902179421f848b1a36090439f873d103e207410642418042122421f84810bca122c36d88bd1c81085634f82148007046c0668471087e0114444824100da000c2784241804221146b8850c80070084257805d0902122c27182530042082419385dd0cda1efc28e88450fd2042c018910704ba3a74223869f0dd60c2c18286e102c207ac39f873d0e0a001c2ef891713be2544023800312e627d413584971d79000e2f28d0f1366003c02b80031c4907ae05885e522963a04a21411b80020336010837b0c76033412081eb019a0b4c08d88d30ce2439445b948e83d7283408d40cd804202c40f282d3186251e44448bb3064e03345fa91b70f520444a478a4d1a1e35dc87189c10c121cf42c482c704190336010811b03ca0b4c4448bb3108a0114085851d0f7e1774066802101620c9c6188aaf0c8e2df43398893149a29446bb89c112ea36ec3828917008e45c413a411b8c76)) (q (ReplayFast.packedGroup 6 0x207c19140c180e2030415681e2803b008400e8250818301a403892e0803b008400e819a80d31b1c1b0401d80421534010850d01820074001831f019601a40ba8b9b019a15cc0518bf70c8a4ca45268a51001e32dc5e6946f098201c44138164819b05d45cd80690196007406080030352293406693288353003c5e6810716c2192499480b1149635745288cb70e721e4c18f825f0bda19244a990e319de2cc41938bb505ae0edc28283eb17ee50046b8417591a603020b9c871039a176c4c8416f8c8a01ca034c0c100d205d20b2c69703c648d436284071d85033632280cc820f09f414492b88197027c060c021003a31442a6850d020e00840348c3b0e721e4c55780030182032c9948a51149632dc63e8d5d1b16547c6c28ebd1196233411785730c6218ac07488810bde1dfc5d9800d032a005a083c0210a1a15340348c3b003a041c65b8a512652032e01086450195041e01080690a1a153461d8793003a03040f840cb80362fd2060c02100d230ec00d94a28147197c6b894af28010076010806900064aa405180c1020e153428688d3187a2dfc39c801d1446293499486450c922fdc5b085dd220e00c494790b1104e500472581b704f62ed200ec0210162234c5bf8209187a14342a68a171aee26cc007881f202e2f3445b88b9103a032c1a28e3f11020c9c195832d176a00743ee917d0dd62d848838051050d032e2b980cb098210e4098d40110d621b42ea8056820f070c05140cb8ae6130486681450d8a28944de40c1813e028e01080692552000c5cc867318a2153428680cb004230ec39c8b7d014626745118a4d265204c45d9832714f9028e0108c3b11b6041c5e588df16fa2abc2fb8a171aee405c2c387a711020c9c5d9846702624ca45288a4b196e357405180c11196484a083c0210fd22df4083899d149a230c9948bb302630084322864917ea2d7c096d107006209ec9478017063a3c52083c021155e285c6bb90171f5237242c3840b0ea1032e0108c5111be14342a6867300d22e6400180cb00422f2c6218c5128322df461d92a9025a288c52681f128be4ca4a5184670c92041a096c02117962abc2fb8a171aee203c3d383271766119c0518cb714a24ca4322864917ea041e13d8b5e81471ce425f83f90145032e0108b7d255200840588c4318a230ec3788bb328322abc0658a23149a29840f893292946192430f8b5f11a2112413d40cb81620ca439c8d7726422bcc4088dc90be2203c20583bf0e9a16ca060c021064e2ecc2628aaf0bee147432f827b014601345af84ab095a15243248ebd0a363c0c2b9822280d30084128802103360084060854d0a1a21147f780210182153428680030122140c03488d317362dfc5fb80cb041219141d48a4d1aee2a4401080b10c8a0ea452689b31aee285c4698bcd04121534422850d0eb6207445b88b9103e00a43ff8345069a17b42a9832b065a1a1c0b2801c8197003c5268645075101a601080c100062e6433980210c8e2df42a6850d18a20244028802117ea11fc3f485f70c8a0ea45268a511496285c6bb89751aba45ac0838bcb00d221fc8778349038200840b7864510fa140439f8aaf0df245348068705127226d4065841b1e320c1c34a40698c8a0ea45258d5d14a225d45268a170eb601a416181c104ea147c75e410780422fd432283a9149635745288975149a35dc23f885b155e1da41948fa9069202dc083857300d221f40988b5f0cc607641448c8d2176187409686f7238a13ca098c6450a021a3478c91c105b61cba034c3a9149a285c3ad858700d1041e05886450752292c6ae8d0914a225d437c85ed10624034280864f0c9628d44688fcf108103061bf80c0819b006c5fb40c1804214342a6819b00062e646288d37188603044448bb3064e041c3d4888f17ea0334023857316be03c420a410780421534286888918a22e640cd802117660c9c18f87c11d4e006c43a88271bc22fd45208bcb293a54540588a4d149627046848c7d11a2189c7b540c1804231445cc850d0a9a066c00186730c8e00845be880f102202445fa80512a2a01a60108aaf08fe216c38785f7149a29445258a531aee25d46b3810700d205cc5d981310ae6030404b865d16bd05ce19383711b3d05ae37c8d2682cf00845d9869d05920db2060c0210ae6025c0608b5f1c7e010c0b541538f821bd404f411982a626f2083c021155e04640834131816229344d98d7701820d341a4816711021be434140c1804202dc0608b5f0cc642ea048c7bf0122177438c4069804202c46248d77142e17dc3a88417077e1cec4c5875b20e61314020813117ea45ac02183730f4e01a44a941318f7e177418d411982e205cc1a6410784b21af206bc6f7035903360a2828f1ae1031e0eb8282812f0ee40ec8663265e0ff40e789bc81231efc32f8031295e01346f0820f1d3a015e18b89bc809700842a640038042000c2a640479112041a001c0210006066a014c1c1013d0096010819a800700a42408057008e0084286802500ae00a42408471087e000c00d84f1004202c42218739091608243cb85e512a628544c7875b0c0222e41a540258bba009402b86350052000c238809109be13e41ce84f108c61f64025865707e21544793850f226502460148471004a01b4240800300360ca402d8467067e22042ee8385087e) (ReplayFast.packedGroup 6 0xd041728262818f1e843cf8b6a812f00942b980131a26031c04b805b048211c402e84430912003c282899d13a2288c53080d709e21e8c70f84b3032a04e42788d13091215cc231858d2052131430d8765204a295c166869681af15cc07e80d7095e12cc0ee95090dd6323423140978026009406385731a261c3c42d815504f606b411181c1035603341f0879f0c8a224c5268a51149635dc4e98cb718fa387c13180d702ca01444618fa904a2025c10f80430d7637d4814852f0e0215fc11085ca82ab004c01280c71a26234c61e8b9b028b2fdc5e6879f0c8a003c53340c78ae6030408c8d1300a2114c0a28573098226f418b80c7012e119c0aa85db09de07b49b0861a82ab4ae403382a1064905162b986c50d26158c12541398cc6323494f86170dee54fc0684119863e087495c81f281af1f3410e85730262035c34c40fd863e1f3410e85731a260edc06481d903ae0a32064c3fd002e129a05cc93b14ae3eca02cc0710a2e20043ff823d05fa0abc2b884210231011603885d70ae202e200ec4530f9a1d7c67b930b09de1a640a6950e8027004c00e8025087e0904001804503060164808840480b313c404887ad09110116009801d004a10fc22187950f2e011424440138026060a020d2610711004e00e805d004a1c3c238843f000611fc02581390082004c02d8059095e0324278809100a203f40ec828901f60c741878f671bc2073207ec48904120c9c2f686f909c6118c2c6804301e201d416884151d12400c230870502d103ee94781d905124ae403381d5268a03f2064c153048101664448040808f119c0ec82890772056a009c01d0bda1be40128471087e09042718003001e267444484af2a123dac23180e901ea0a2402384f10122032402880130e0a075435686af00ce0aec1794047803a0904238800f133a542423180250006011c1224041803a000400e843f08861ce402e804b0272090446a802508e2000c02084f10bda032402d81db095e119c02c80fb02810166120873909e217b4064805b0e1e014414384890a0a17b437c82090e72090427184630b1a010c8ab86bb0506196c168883d139e0cac8be881f103a01620a0c65f0bba52bc01890cd009a19f42de8ac7028903261948ab10147266415a4041803a110c02e804b02721be40aa8139003a17b437c87e9087e1ce401284710482138c02d8329001e10340ef82ad0586288c4b18a15131e26bca8f8cd50416080c020869f04ea09bc40e813d02821c5425a801b01920bcc57583d10911010600e824108e2016c00789f50272009400180a3008212242ea827100e5020e0418847039904e600e81390001091619387c1063e09040078459133a0db41b78ca7045e03a4231807b0cc60a24a9b87870d61028600181070ae6130418f8467076e128412280a10836058a122c4c1049209144de847b0322056209cc003004a15cc00e84710832065402d80410886211421f824102a6200427882931562263c4d5840f08b222242574041803a10fc39c824108e2016c0078a232a3e25cc19488d508fe138c00185f7103a0104278820915621d8c4ca898f195626ac15690170bde17c41868139138e174426b82331c3504e6120847100b6103432585a502720cfa186cab1131e26ac104881d103e003c4b980cb0bfe0bcc4c3840f0eda0c348524041803a10fc39c824108e2003c511951f13ea27444ce8329004a138c001831f01461224282946f0ef2209c46688cb045e21c42e28423095e3dac6d8877f01d2118c26486631b6e01042954423863e0edc00b8e0702c60e0c25083eb0837040c94e43f588ce0fd220cc573018103ee947831d083e03ea0aac01d0bda10fc39c80250006041c18f801b08c61634244915702aa209c257841788ce05ca0a2c65f219a17740a294af00623c0c0eb9401009a19dca0f4405901a12ca058c0b11af508b6058822c83df02c40f74037816200da00fc0b1003d09e60588278819302c42f940a981620322010c0210151100e05887128537008414d409d81620272200c0210dc1029605880a483d302c40f44039816200e21e5c0b107950556058815487e702c422043ef816234ca1f3c0b116550f8e05884b087c30084a5140dd804203721edc02109b50f3e058917a802b008400a43bf816220c21dec0b10fb9077e05881de876b008455243af81624fb21d1c0b1245d0e7e058906e873702c49aa41bd804206f21c9c021236d0e360109478871702c4990437f804234da1bec0211909039e05880e686f7008476e4373804219aa1b8c0b128850dae010909c86cb02c41f94361816213da1acc0b10e4d0d360108666869702c47df4349816237da1a1c021270d0d060109418867f02c42a2433d8042484a191c02128bd0c6e0108f4c862b0084a4e430780425302182c0b122950be6010853485eb008432342dd8162451a16dc0b115010b5e05890b4859302c47e242c7816224da161c0b112a90ad60588882855b02c44a9428f81622702141c0b1157509ee0108aae84eb02c4341426f81621a02135c0b10d11098e0108c4284b302c4468425180422eca120c0210915088e0108b98843f00845af41fb8042301a0f8c021189107060108c3a837f008461241ad804231420d5c02117e906a60108444833702c41f14175804230c20b2c02116f903360108bca8197)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0b288270f4205e45898de304a202dc10f80ff0772384a073c3290386102420581d10bba07041a680e703f609ec01890fd0e66049c10f81b70fd2031415381650f422c4c44986a7149a292c1798d77136635744ec90210cfe339c2ae41c383a20d340fd81c104f6070c34f8fd513de02dc10f801b006619b48838165104e06d40bc812f077209420e1c7cb03f600c46de821e828b344c0d14133828a016c0c18013004a012423881c30912090400789f50886017409980ad090104ce0098025009211c40e184890482003c4fa899d0652110c02e86f90bda141403986330c6a163407481d901a304cc3e682310d624c2c068413389e2014409983b91ee612ba0e1c7cb0306052e0988000828b01240a58145035f066c0d641458386052c46981451879052e0a5869f0092009400985dd0f96344c0d7822303b604c40c141db819a0ca40d686f9069a07ec0e0812704c619b43a081ea835f070c01280131a261f2c0a5869f0092234c61e8bcd02023024007840d13de18ec0c18a4d16c2224c88387a10cfa495c5bf414b8092052c0f281a3187a05140d641a391a6066e0e0817b835605a63cf864514ba01ca0a5c183004a004c68987cb009204c401881e5024f14fc09381ad02932f345b0915b1811049e29f85ed01160ca4469827b0382087c0fd834104c61be40628741060a18b416183a30a16102c2048a03050a17fa045c8d30199012601280130092022c120805d024e045412941278116004c024818300b2008a045c013009200940458183022b045408cc46b024d04563da8de1022a075c08c41158f6a378408a811990d621b42ed8b48822b1b0c210811387fa0522075c21d257209f2045c183022a06b45cd8bcd001e29344fa899d081a040400980490f6a009402c8c4501162d8432480eb17ee19e45bf8889176a03c46ff91d5181208bc0a586eb0dee3c8427d89c481d706b400789f5128e103455985dd18c630249e480c508a227bc08d8347022618b42c2869f131e1d1c3a48207135603ac372408b822a004c012804900b231140d68b9b179a003c526899d081a040455987b50ed2022c0b48c0927922fdc71c8b7f111223945da84491e562c8c117807b03fa33544c789ab08f2066c3a38749053207fa08ac0fd009200940c1870f002611fc02c88d304f60334131811903f60e341a6817b0356068c10f811502ca2224128831506ea3a1c1b58307081610242678338822b031419486790f6629345258a531bc635dc1c58d5d1ace3b4481091c10229068e469801300b2033408c81fb02f606ac1a6838d0652098c13d870f02ce059471c8a4d1496343c6bb838b15e631f46ae8fbd1f521d24280819f0672133c444860904a202fc7b591d30ba203dc11a85a4833f452471784cf0451059e0d580cd0652004c02c826304f61ed43a5825f111209f4128831507fe2c8c0cf899d13ea059c7b58501045e03dc03d81fd1b92263c4d584790e8e1d24326419f865235dc4d6838b07e637240cd85e1057a2bba0bdc5dd02d2087c4448251062a47d20b4c5dd220e00c437b82fb1bc242c208cc0130f6a42fc631857303561914045821f023219e40b288890d3209440eb950907fa268c4b0814b0dd61bdc7908de1137a13ec535414b8ae642fc34c81d707fa0c7c3da817b0d2e1a4c252814b05aa1ba208cc0130116087c5258c7d2a12025e4448250811715cc3da8c8d0dee224202cc7b5127631e413f404983060124045802500b2008a024c08b012e009400980491736060c0d68c09187a1c3c3a58059188a04643a08b7f0f424f2431d8893149a29445258a531a1e39ec65b8d5d1ace0cac196933519de05a45fb8db90f22067c4864169a79206b4604870f0a3a05a45b082b9018a275435b81130cf61e4425d404981fa01240c140dd8bba0f5a024c04911a60702024c0250116016404b804901ba234c0d580d71a0e056a0c2c46703b20ee4986932f0256128c12b81851681037604b808b0026009402c811900921d2c28e81690a7e234c10f838d02ca0d0413180c50f421d0406e8893149a29446878d77051e32dc1839021065a0fe42c2867a82d3441c0ec80310d8a1bdc17d830f137901660d1836300b2500426086bf05520bea045c097004a004c0458c3d17362f340808183181201740d6800f149a056c5fb87cb081a04e49e48c450c761d0444982ad0c5a1e844c780c516fe33545b0831f03fa3c1a0adc79f0ca2224a045c097004a056c02d8183004612042f2824108e2003c4fa801302d2122431c84430a0a18bc0748db90dd61404511899d128e103419488cf119606bc231848313de1a7c39881bb03a2022c1398130835f120424486390bca138c0ed84af19461dfc2788743098e1f344728371026206bc12341db83b2141431c8241077207542788e130f4602dc3bd8fd5045e085400b838283ab1f3418f83eb026105a609c802282b7025c012815b28961c3c469827b044607040fd81ab071a03341f0879f112629345288a4b1a1e35dc4d68af313a635742c08fbd0e861d146dc88cf02d2102419c820d01b905a67de832904f637241d982bd0335056e04b80250306004c469822303820e34066834d0272098c3a084791496224c3d081558036059209cc7cb0bba04c423b81d10dee0c7417d873281fb234c1114097812e060a06bc1c10356) (ReplayFast.packedGroup 6 0xa6c1f182690a4a1362011c07b01460124040801d004a004c07580b9004617b400987b50ed21d2c469827b04460d340fd825102ca098c19386f9011606ac3d98e3905ba29345288a4b0e8e1d246878d77136631f46ae82cb050a2b5c0e38501040208a42e885a505d608d422f899b052a0bb2045c6f9064e14742ee866d00621a7c0f5830b0e8e1d2404e800713ea273475e84b709f60fb41778a03098a490a042c9b3051e1fcc137407b81460204024808500f6060a042c53f010a02fc0454085810a090205fc53f1cea024e46980e680f7004c012801d00b2028c73a8049010217b43da807b012606b402e8b9b18122dfc5e68c45081a18ec354800f1faa046c4fa8a4d017e38e45fb85dd220e1bac74d84fb05de1314717837113ce27c43a3898d13320a141c040939cea17b406880dd0482138c238848909e2016c24084af0966103422c86a90c721be42e78b23023627ac4c982c901260e0206ec5ed2896234c13d8223019a06ac0fd816504a2098c0f78e3881a31774883866d00621bac34f80231cea17b4469827b044603341a681fb02ca0c541288263045a0c2c0f5899d13ea29843a3874923a62b5c058818080f7004c012801d00b2028c73a8049010217b43da81b904fa23941ff844901a206b402e8b9b181251245da8bcd188a2fdc354800f133a3cac117807b03fa0d144c78997135611e468f840f052e067a068c01311ca112413e83ff0372097c02c8e750bda1da4068824109c611c4244805b090212bc37c84b3001e1aa431c8b23133a27d453082cf23a6415c12c874905d207fa068c0130372512c46981fb02ce088a051c8890039022e0d681491735021602d847108c6456c24040818306007400990bf004a02040e880dd111202141f2846b25720b12042c013004a012400e80811112318c06e858d010a040400980250092007404080dd1112021463180fa810b004c012801d0102222406e8c63010a11c4068805c810b097c73a8013003a01642c687690092039c4698ab317362fdc5da8c4516c22f3404585ed01e21154007840d133a27d404291d521b207fc3a480a31511037685f866301ba09f49df869881bb198c63187b500a20934985821905ed0206009801d01ba1c340404087810e234c111832704a1020606e8013003a318c01280490102163444480fb02030174278846300b6099c25740fb9cea163407388d317362fdc5bf8b61179a0f3433c40e7835a0c5404340dd83120072068c05b048a12ba045c1ad173611d41d38bcc810f234c10f8d1704a102066f087b51c92093200ec01d030500de2a9826e803b022c221805d08e2138c120808107be012401280130df217b400e84810d52021c24485050c7236e429b8cf913ea27e406284c7136632dc231826f01d6154c27887a3034a0e6c2598037031a0c0a043c24109021aa402e86f908e21f2c04384631bd600044f38131131a006c0e882d7026e0342043d10703b203ac04381b10002034623587cb0a2e0eec3b384eb09c2093a043c7cb02950076024808b0bda017437c844301020094387801310b6344c244850501ba118c2c6807313ea27e44d9897513a632dc00e818d07ca11ac27887a30086069481480fd09661314094876504d60de40e5401d9a26122402e844301ba163403989f913a6118c28285ed003a13c43d18177034a40a425784b3098a119c0688765010e072a06ecd13020e037402880e68117060c0408049004a1c3c009885b011630f45598b9b0bda03ec0c683e516fe1e840808bf700a21414322889314a2292c0cc897513a632dc6ae8bb519ce243407480fd16c2011c0c241018bda06b42ee87cb1a263024354863b291e378c44984c516c2292c17791071aba0f4a07dc5ed156606b461e80fb17ee1e7c3228893149a29445258d0f12ea274c65b8d5d19ce24346f280e90df6040460486a916260ae405b81d901d6384c5bf83b903322ed2080cc3d17ee1414387885b01ba00745b08b7f01fb1e74021823705be1dea07dc5ed035a1f2c689813118123114354874101f62d8415c8de313ce1e841568b7f064e087418f8bb52572119c6f740fb835a344c60486a90f96177488380eb0cfa16f45bf82ef0f421314a47408b81fa012404581a281cf07440238289054603ea06ec663008e041c0ec828900a24ae407d9209063a0b8c4de40d1a80226f41b1831702e5022e012808107be012400985dd0f96344c469827b038207ec1a686f9011604c400d8033031a059441387a1112629345288a4b1a1e32dc833906507f213ec01b82ef0d3e131401883068117004c37c8d13069a07ec2f381c104f60d04131801b02ca1e8471088930d462944525850b0a1232dc6848d5d0f86067412c40818306022c02d824108e2003c4fa899d0652110c02e81330092009400981d10102122437c85ed0a0a02b40398633090218d42c680e901a102060e8805b048211c4007899d081a0ca422180810026344c24086a913de118c018910701ba00840da81b709e23dcc25783b91c26128c0c381a88117060c0998049004a004c0458c3d035a2e6c5e68101001e103452680e717ee1e7ca8a40e7835a30f404085dd1a263024354863b13de224c5b087a10cda0fc45bf408b81fa04cc01280490026022c46981c102f6051446981fb0bce070413d81d1069a1be4073869f0036)) (q (ReplayFast.packedGroup 6 0x1bc025408f80061aa48cc80b7229101be00188d3156630f40038da716fe1e8405f8c0900de2ed4012863b112605e40cc882700662fda037c003011e234c05f8c090bce1aa461e80071b4e2dfc3d0885b15660d7c012870f01722fdca24948f1626056c28284c7149a2944525897513a632dc6ae839b19ce3a6ca0886fb013603f403740bf8006234c0038da716fe2acc61e80bf176a0094689829117ee2d840cc8678817f001c02b8024811f012c229800311a6001c61e808718120094047828101424f245fb9449024a02760ad86bf149646ac2aa4087813a021a03fc0030ad6057a031c00300c601840eb8431034100ee0018281076215542cb85690b72005c33e807f0076547205cc00305020ec46d387cb0116013405c80630862188c5b384e1002e143c2a540b980061f2c74b812480af000c1d882811e46049427786d12ac6186c2cb80790ac21d9400b8353094612840e88056802702e405180bf000613bc273875d002502fe00185730eca186c08480790bb6159c86840b9800615cc0eb843101be062c30d8db3029d028e8bb80028143000c1d8806303ae1b0c5b383fd002d0276001828107623c8c2b9812509de558c2cb82a50c350076001801d0249023e00183b10f96440ca10875f28ca019c27092cb0b8d022e00183b10f961172043c00307623c8c09284ef0d8e344c2bb4085818e2fb43d98b74803b01942039284802701e4a2240078306000c00981c1019a06b40ba87390f26001c12888db03e2009401f821f052200d41c6801d035500fe3248cdd2a11001e001801302ea07043c98739035a033413d83b1007e07ec1c6834d112629345288a4b1a1e26cc516828f196e34246ae83e7066e547c012804b0502021c00385b30ba2277c32580850df2089412c883f1066168c2ae813f078d021600181c10e72547c13d85d1000e277c2d9834d071a023c0c7808b010a0cf2047c34104c61a9414c834881171ce4a8f8031043e47042d1941502a9021e28483f9119640fa01fc003002605d40e087930e7206b4066802500960a4410f8649112629445258cb71aba547c01f819b0bda3af48a6865f07ce142434a8311282a059201fc00307623c8c2b9807301ae197c05580810c2e01947ee40138006009402588d311ce30f45598bcd18661ce43c98013176a00fc5b08291006a4f2400e8bf6807f0cbc32480f1112629345288a4b051e32dc63e8d5d0be217bc65391d505ce115c11d81e70cea1dd47908835007d004e00188d3186630f43c98739179a012c01283b100264f24604863b11262934525921b07ce207426690e5010e1a7c045881f051e0cdc6878ab30782100c0478b608117000c0c7809e810f1e4c31d889314961ce41f38ab3099a0d64526828f066e2074687803116c2207c17986b90781004e001804b004a234c6198c3d0f260a445b0864911262944525897513a632dc6ae80870026027a043c04b004a01cc04f40858dd61552040c0030cbe048a03dd0b1251e050201cc65f0621004e00183b105020a445b086491662339c01c800305222d8442d870f063e0c745bf928f0282004c5fb4073800615cc0ca801707622d9c00186c7080e1dc4392406d80064ca40ad8655035600d410f40498006027c1e1831f0582063c681803c808f000c14083b107d600f6209809e80730fac20940238676000a007c41f1db1000e001804a800b13040ca89bc8007000c1698004800700140368385004a008c238803d08c60e841ce84f109be0c7c01c8025004611c4002803d08c60e7426f83a109e2110c02e824100da10fc02384890b1a1e5400184b3053a069451180a1001e19a2001c43f000a0e14036831f07d611c412094010006003c20b805a800714143ca8003000a01b44fa8a2300e636142b9822f032a108a023c471000a118c1ce817f09bd00f60c18023088601742388241004a1c3c002806d070a216c01e8641008e1224028804909020204007805b00f60002040c5e50c721e8c28289d113ea288c81f85010e06232c3bd823704ca1c5a03dc005070a01b40ec932f007a119c0c284a301fe10844de9401008101260ec932f0cc60a240e78135137a036c2ea91a1283d011e002806d070a0094023802300021f2c33680311a260764098813901fe008409794652a59011e012803d004601742388241000a01b41c28003087e198c023805b001e288c096848900a210e414e81cf0261008e0f28025000a0e940768319007a2d8400283a501da0c64011803d863e001403688e503b2005c77885d50f9a000c33191a110e100e63e681d50515008e469821e803b1e7c01c40138a0a03f2002c1830146012404085ed003a004c01181ad00ba2e6c6048bb50c761aa401e800516c20ae45fb80f10612378c4f8862f1296148415f403d804606b45cd8049010217b40518bb5064e302402e863b02361aa4559807b07be004c00e87b50ed2009407580b916fe311404286eb220e2fdc3d98e3905ba29343a48815007902165bf81ad064e017431d86a9156602144fa8a4d1e6a3a6c71c80f509f62fdc2ee82ef098a38bc1b889e70e9226347a2826e810b1aa419380848047028c040804900261d2c0118087048211c42318481142212ba043c53f010e234c467822303f6087c128832701e203145508105257e1a9c4fa89611a1e35dc5298307076a) (ReplayFast.packedGroup 6 0x9841be40238006008c0d581c104f6097c6d3817507261ce405481208033000c08581ad038209ec01a811f01160d7c0b281750e72009414881d9220e00c404981fb069a0e34375869f0e9e00644fa8a2319ce02948a6941501d21dcc7098197016e3ce413a40198046343c4d9828f22920b5c19b833504b50056003803d014e00f400380150189005e00182810cbe006494786d1085e2d9c9d89199002e085c309811d00f1006600190cd01020064781867725963f748cc40158006009414080d3007a001c1c2810b052207642f6932f002a0214a2580f700c60494032857911a630f45598bcd16fe2fdc60486a9006e16546a495630eca0acc07d8865072231143a0810d011e0d4c7098815020104364f38d0f06d20ab2080c7410a0a03a4208941120d20e7c25589f5046e08cc19b810f0ead03ee00182911812076414083eb2a6a21c41a988272802384c62280e905ca2c5ca0840378a0a1ccc3758db919f227d426289b3006e165a07bd44b010a10e44698c3d18662fdc60480fb06ca343c1b440158006034c01282910bda076401e8d9b00de00c4375869f11a630f45598bcd1866302439c863b0e9e000c003838501ee18ec018869f03b2366c375866d00de0a0400a881f103a03d420193330b1e27d481f84fb05de21943ff40f783b2366c99783eb021903d6001829125962d9c200801701b232444e1835c81a700f400380d3014d03b60018291062e0c7403f82fb01da4ef42aa40d3807a009400383850126031646980988143000c04980a1062e0c7403f82fb00ce164c063849b137a158ca3086248127000c14081d9265e01fc39986bf05f64b2c18e813a80ff1b141d5403d800e01fc0498003007a01fc6d3803511a630f45e68bb518662fdc19781e8807b000c6d38025018a00f2024c0032596551c6d2940d0602319201ec003063e006c02782c1007a0122062c00300fe369c18f8025000e0e1401a82911a5a4b2c058c6bf0bb6155401ec6f70079029e4698d5a81332dfc1d68b608127234c83a407f8006369c18f804700490076001801d086249fc1ab807f01a502363e58eb4807f174c423886e800f000c04680cd04f6001c0258183035a009404c81ab0c8a03d408080eb04c605943d980c504a20c54197803f01261be414881fb11260efc52587490e8e342463e8d5d016209640e38ad705d6029a01fc32f035603ac0b287b300a21ed406d864504f6004c17d838d112600fc5268a4b043e26b41c583f318fa35740768f6b0a020ffc07b82fe81eb000c01181ab0c8a09ec0ba87a9112629345258d0f18fa2224128832f007e3dac10f80f5052207ec1c68393051e38bc304870502e229a2073c003052207640fd812b016e06f204cc003011a00940d68183009603340038091069a039c07584991112059410f809904ce0942073c003011a012c0c18025000e02441c6834d035a03344448251062a00d4197821f01ce0f3c12e837e81c3000c328865d03f60a4410f408d8306023402540b380060f143318980811b001c04680e101d602cc084c8d316fe1ecc5fb40b3800e0384075808d0f6a0424469802516fe2fdc6048e390ca2293468784370f6a1d7ca2387b50ebe036c0fb86f703a202cc95580668213000c00380e10f6a036c0469315217e014403381071126234c5258c7d1aba000c00990bf25961ed406d806701be36cc8cc9315004a2f345fb8b7f176a0a4494781d7065e2d8430d818b1056139c2f68e8f028e08bc27d8210820f000c31a81d30b15004e00190bf25961ed406d806701be36cc00986cb06ae185c1e2848682031ed406d884512763ecc3af8fd9153a14543c640e181c2027a076c003078a04ec0ec8317063a0ff425189bd03661bdc095855501b23a7a070c1830096001c070808d01da512c80885031126293468780fd91a603ee60490e505b103b6001800708fe03840469011018a009447488d305222f345fb8b7f176a2d842c686790bda0cbc07880431496294c63e8d5d1ace0b9c59885a7034d0386025800302ba000c046800701c2512c07685031126293468788450ffe200420389c325960d6c05b88d321ca0ada076d011000d0386422901101bb000c06e880105fa270ca2280df01c201e2075d31500050236046804a81bb019436381f481b75084001408d811a060a059c2fb0dee0fa2046c003004a001c04885dd0f7e031401a853f11a62acc5e693c916c230245da832f016630cc1218059284251940268c4500ce08ac0b0808c8133000c3df942128ca019c36180da811b000c45b808d14e23ecc262821b06e202643a3826c8167000c1978a0d188a02cc39d8b7f079e0f0c6b8831f089245e46f040db80061efca10946500ce075c04880c707fa37844de831706cd03463df8890818f074437b85928123006c04840c59112001a05fcd0b0005026e6d3800280df000c0458034800f060c025800300de06b406681c1000e369c0b287a1017e026c12888c3134a29541a68892813701bc04d8007004a06b405c819a817f000c03780071b4e059404d81c1004a344c14880570356087c128809d8bda05da04dc04b000601bc0d680cd0382001c6d38165010e07ec012809b04a2230c37889a504c6295409c815b0355026e001800700de021c01281fb03820a0405c80a103560494a25838d0139021e043845280df))) (q (q (ReplayFast.packedGroup 6 0xf6a02fc007008205d403c81ad001a07ec01a821f004a003c0178251007a00b4036404580fa01e403580bc805f001c03c808908ce04a2007c07101aa0012006c04b0306003c0068041006a087c05d81ad02ca22241288025012206ac33c802d949635740b5400f825a00d4020821f001a19240d6800702ea01e405d888902ca006412883a901e2294c6b382f90ae6024426081ab0086045c0dd8112801b060c00780410382003401a821f035a00b4017804504a20c8c514896102d5011601a81c1035a00bc00c804d015e005c0d7402f800e01e401a806b01d204a406280ab08ce06ac01e8168805b010446e81be801f060c020800d035a0d0400381c102ea00d410f827b05f219240078165003203e41d480f304a1003e03c8573005a0394094815903220d8a006c0350082087c0d68045001a2224128803d0c9229740b5400d830601040e08045035a001c0ba8035043e003400c80f904a2003c017816a801b00342294045800e01a403080c100f201ec022868b293d01064698e83000e060c03c80250096234c02f8035108a16449308099000a3c3411380410a7e30244498a4d1a1e3fac05b808a805b00b403f8696811300d40038d8f07ea02bc07189c3011101a6003806100d1035e10783628177001c03c8122814b2114020d261025e3c341b181250152010202fc05f013d020e01a808280bf017c025407b81f2114a02fc07b014a234c01a853f01be30245bf8c33156630f45b080990d52523c58983a90e72135426680c301762944525805f12ea32dc6ae8763089a339c065c0cb0b4902960c1800700f201f4022807f0049020e6b68c0880f701ec0c1406980d201c406483fb07ee270c06b8377014901ee00380df006a03e478f88d3004a2dfc5598c3d16c22ed420c800f053e224c0798bf7104e177403d401180f203ec23582b0801f001c01a858d002210640a0928f063a003c041836281f301e41fa89c301f9037e0c1809f00d6001c03c807d0096009405ec31f0106025203ec469055e043a006c00700d602f403c803508ce363c8c2800d04ee1282030c007006a018406f806900e2032403e806707ee02a436581e0800703e400141358342000a099d563000504c60c78002825f050c001412d82ba000a095c23f000504a61a78002824f0b0400141258392000a091c2f1000504861408002823f0aac001411d8622000a08dc29100050396072800282234b54001410fa2a2000a086d1990005042e6d980028207188c00141018276000a05ec0bd000503f69d7800281f714c400140f78b16000a03ec07d000503a6920800281cf047c00140e1961e000a06fd52700050366a36800281af0f6400140d3a596000a067d493000503368e680028193464c00140c59e46000a05aceb3000502be1d880028153037c00140a798ee000a052c3550005022e1ad800281130d740014085884a000a03cc41d000501de1a8800280df086c001406b8786000a032c3c50005018ea508002800b0bec0018071000900d601a818280c3000ca93807105f600160f18005080e02d201ac04b000601940d68007006a0f149e3841d06ae01ac06784e5079201bc5388061004a0aac031819a80cb012c0018035078a001c9e3841d06ae01ac06784e5016e0f249a9806f14e2021401281d90556176c90480950ac2165c469869f1812356c5894061800600d4003841d00de0f149e3835700d6033c2728a7108a6000c03583c5083a0d5c9e38065019e13942b384c307ea084c28c4035806a012a01cc077000500d60018007006a018401c808b00c500e6001800700c200d401282ab014d00d6001800726a60f1420e806100f206b40ba81fb006a01440d580890222009409d803901d900d60018007006a022e155802480f3000c003806126a6107403c80510a0602244498a4d1a1e009409d80fd01d90226001800726a6512a03cc003000e01841e2841d006a119c04f800f1d7232a2030c003000e0f1420e8d2d0049001e003804a8077000c09280612925001e0038182802b000c0ec8b6700ce333406c8e12800f005401d8079000d005601d8015000e0e140128081007a03ac0a9408180060c7c3e0811f0522239469692cb0bb621b4a138de1036e155203ccd5b11a6018e0b2839704a100f61288399043d00ee4448014807329345258d0f1aba2ad4073401982ca0eb410f40158306000c0038385002a070406681ad0032087c1d6839902ca09446d381750f2600e40d5865d004a00ec001838d03f60c7c1f58281043e06ac0e08da702ea1ce43c9827b0826098c1a080d725a20d8451188110dd60cdc19a8d0f0aaa1a7c1e0403b80060c7c1f582810076069420982628077000c03e86d106220c7c1f580c90e4200ec8a289bd0ac61a4a01dc103230a4994057838f0c4900e600a80070032087c1d68165006f006c01240238072000a00cc003002a06b406681c1000e0e1400c81ab0f3e008c1288397065e05946d381750e72009414880e1071a0f8414188cb06c1008e00180150382001c1c280cd003206ac3cf81ad004a0a440ec8281012603840fd932f071a0f840b781a50df227d44fc8263142e343c4e98cb70b020e6c0118165006e018c0928065007a1d7cab1803b05660e444328088807b000c26284e50c1202dc70992d7082100ee0019563007500de0d581c106f6) (ReplayFast.packedGroup 6 0x40c067838508c614fc03a400d8306000c0048005088617b401280031a26122404d84f10166015c2318177095d001600180050306000c00080030012026c278805b00ba110c007800d104e500417c8139005e1bdc2448819095e08143d1850510c611641708555070a04c2006c00f00121ffc2298407015e007401d80cc801300240c14005800200140124009800610fc02e8443005a0094006801509e21e5c00b84810df2008425980090046118c00d84af1c2e2c5c0824023800613c403c806503b2047c25184af089200c470b40218006001c37c84810d5210fc48a84890bce1ce400d84af0042118c29f810501e210544fa83310666343c4d9921b103e20741de8606804301f403c8065220e3c2404a401b80f202bc233811f07ea363c25084a31386038c0954017800600b4012800d002a01742f686f9002e114a00ac003008a0002006c003000e002c012802d088610fc39c805d00b6006c24086a90bce008c27886f9122a12240068021002a081413c834b107a20fc501881f103a05f416b4021800e000c02e86f9088610fc3cb84810bce1aa439c84630a7e1d3c0138ceb0a1600d401082c7082a32dc8328694806b116ca0a80319c8a0962013c003000e002c221805d0df210fc354874f0bce1ce441e883f00420d2c20a8371140603bc26a83d505ad008600380030df21aa419b83350d2a014c8a6813f13ea26cc16b40158bba50f401080af004e500442380ff08de00541c1858f1fb22012013c0af038a03d2011c003000e00b400d8481004a110c02e831f0df2011c00180070016179c21f8739040a0b0c50186a900b609e416b883d107e04f409f80ca8037000c02d8025005a110c21f873900ba046c23185ed0df2006c2788017095e081422c8395079d005e0018443087e13c43cb811b009a118c39c80af0242005c24484391eca455a00dc003005a017437c85ed004a046c221843f0e72008c1e5801b0b19008e001831f00d6048408e83eb004612242098795004e12ca016c003004a00b4001800f09020094221843f0e72017402d8035095e081422c803909e21e5c11c85e5051e0fbc1d78a2300120e141ca87790262118c2828031091100e60018001000601ac01a8205095e003c2408025088610fc39c805d0262179401c84630a7e031c0789401073e35c428284888073000c00380e7243a122201ac003001e0094000802f815e024c0908131018e0284209400f80060094007802d800a0002007c02508a6000c0398000801b000c000400b8006138a003c2410007002c3c78003000e07c41b987af017e0592003c183001e002c3c7800d01b6000c00380b502ca1ecc0d5946500ce01e401a804d035a23740df85dd0456040c7d9847700de12440a68062801f000c005803905e9000e0258003001e04240054003805a00f401f9465000e032402a8041001e00d4001402d80161e3c01f800d01b65194033800701920154020803501ee003c026802f004a17740eb822b2412040c4698b61176a302435480f100be01bc08580d9005a317489b89e680bf002c3c7803f001a036ca328067000e032402a800f029a09541fb92a306c500be005878f007e003406d946500ce010401a800f009a001c017815109a6035c053403d80aa00fc007800d000e006401e405591120032020c00d007e002c0078c63021100fe007800b11a614ca007c04b001a03ac0c1800f013d00e605d800d801a002c003803903821e840b280b5030500e601c8182807b002c3c78035000e036ca32808d27fa1d8419080c900ce01bc01f814d020626f41fb847307b900e6006800b000e02d44698e53187900b6005878f016e01dc306401f8152028a006c183001a027c00592a9085a003e00380450049003600581750f260702005c04b006a003c10f801f03f61954006803d1126292c6ae800b005a060c01a8251043e06b40b581fb006a087c0178343020900b6229800d803e00340c1401f8306002c016801f009500b60c1800f038206b401a821f0016001c05a816505f2012c02b8d1304a206ac04e8086801f002c01a800711a6060c0258025016a02640168c090106224c5268d0f001e30f43da8437005f0454003400f91a600d40058007030602d404c804b004a00b40418893149a343c6048b7f00f22d8400786a90bce3fac0478605016e2ed4262808b047207f43468f0b17ed003e46980350016001c0c180b50132012c012802d0106224c5bf8b61000a00346228bb50472292c6ae8c7d18122acc9e4800e805b001c05a8b7f006a2d8400f8d1317ee015c14f8c3c803f001c075870c803303ac49d87b5108a07e43af80390ffe1e347708c6b070d003e02a801e801b001c03c803506260432005c00b030500160028085001d002e020802d06360104016805f035a00d410f800d03f619540ba8025001602ec0b280190752292c6ae8097008200d40b5821e80171c3c020837f04c600d410f800d03f619540ba888904a200f44498a4d14a60b6c6b3880f1022343c01a821f03f6195413d838d07e60f0419c816d0186002a016c04b000e01e402081ad006a087c00681fb0caa05d4012800f008a00bc0b2801904a200b41d4405f801a012c01780410382012c02f8263035a0d04012800d03f605d401a803d00da29345288a17196e2c0c191822f00d60c7c0b181fd0036)) (q (ReplayFast.packedGroup 4 0x34231853f001e12242c1804f002613c401480030016001c0048481095e0e5402181930f5a179442d805b040a1164a8483cf13421c144e989e3103a461a009c009000a1f04035831f024e038443982fb018e3782007c003001a118c00484810bca009400884af00ba001412e859f006e13c41ca80d10232016c1028459079d00360038025001200140328081001a014407681010162034a006c0650bba441c649807e8013060c0018005001242fc3da80db00ce007c63180eb0026034c27880510216043408384af00ba0094059928f03ae118c30d818b04ce139c0a6805a8013060c0038003001210fc002880d014a12ca004c1830006003c278802500b601740068463000a024400884af0b1a099c004401191120012007c025030600143e0831f11123a9c43a85db009100360c1811b00490026001800502ae211406e40058306000c000800500f20034004807d004a003ca0088470022074452085a9012a023439a80650905003e03e80790ffe498409781cd00660d8c24a84910baa159409a40058306000c00080070006001402e86f90012003424086a90bce110c00784890c7202b428289f519f226cc262826f022204cc2a99284801f000c0048005001a009402e86f90902179c02d87cb0172519404680db095e0814069806708b2) (q (ReplayFast.packedGroup 1 0xc004848100161aa42f3800502ae211402e8025005612242c186390df241644f3898d084e09ba005c1830006001c02e843f0012001400880250e1e) (ReplayFast.packedGroup 0 0x258183000600440008007000a006402c4007800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h43 h54 h58 h59 h64 h122 h123 h127
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z2748 u113 113) u118 118) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3735,Z849,Z849⟩,⟨Z1482,Z4118,Z1482,Z1482⟩,Z2132⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3910,Z992,Z992⟩,Z1589,Z2297⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3979,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u43 Z1751 43),(R u43 Z2399 43)⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1368 123),Z4048,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u6 Z1920 6),Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2776 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3784,Z886,Z886⟩,⟨Z1510,Z4143,Z1510,Z1510⟩,(R u43 Z2177 43)⟩,⟨⟨(R u1 Z377 1),(R u57 Z3110 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,(R Z1635 u128 128),Z2330⟩,⟨⟨Z561,Z3373,Z561,Z561⟩,⟨Z1210,Z3997,Z1210,Z1210⟩,Z1809,Z2468⟩,⟨⟨(R u7 Z706 7),Z3577,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4065,Z1389,Z1389⟩,(R u7 Z1971 7),Z2656⟩⟩,⟨⟨⟨Z141,Z2829,Z141,Z141⟩,⟨Z921,Z3837,Z921,Z921⟩,⟨Z1530,Z4159,Z1530,Z1530⟩,(R u43 Z2229 43)⟩,⟨⟨Z433,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2357⟩,⟨⟨Z599,Z3424,Z599,Z599⟩,⟨Z1277,(R Z4014 u127 127),Z1277,Z1277⟩,Z1842,(R u57 Z2499 57)⟩,⟨⟨Z758,Z3620,Z758,Z758⟩,⟨Z1411,Z4083,Z1411,Z1411⟩,(R u71 Z2004 71),Z2680⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z2867 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3882,Z953,Z953⟩,Z1553,Z2261⟩,⟨⟨Z468,(R u64 Z3272 64),Z468,Z468⟩,⟨(R u7 Z1122 7),Z3963,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,Z2377⟩,⟨⟨Z633,Z3483,Z633,Z633⟩,⟨Z1325,(R Z4031 u127 127),Z1325,Z1325⟩,Z1879,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z790,Z3680,Z790,Z790⟩,⟨Z1449,Z4100,Z1449,Z1449⟩,Z2060,Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2754 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3746,Z860,Z860⟩,⟨Z1486,(R Z4122 u127 127),Z1486,Z1486⟩,(R Z2141 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 (R u121 Z3040 121) 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3914,Z999,Z999⟩,Z1608,Z2302⟩,⟨⟨(R Z526 u107 107),Z3327,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1174,Z3983,Z1174,Z1174⟩,(R u43 Z1760 43),Z2412⟩,⟨⟨(R u70 Z679 70),Z3547,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,Z4052,Z1377,Z1377⟩,(R u54 (R u6 Z1925 6) 54),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2807,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3791,Z895,Z895⟩,⟨Z1514,Z4147,Z1514,Z1514⟩,(R u43 Z2185 43)⟩,⟨⟨(R u1 Z385 1),(R u57 Z3117 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3932,Z1039,Z1039⟩,(R Z1639 u128 128),Z2335⟩,⟨⟨Z570,Z3380,Z570,Z570⟩,⟨(R u57 Z1223 57),Z4001,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1821,Z2476⟩,⟨⟨(R u71 Z720 71),Z3582,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1393,Z4070,Z1393,Z1393⟩,(R u7 Z1977 7),Z2661⟩⟩,⟨⟨⟨Z164,Z2836,Z164,Z164⟩,⟨Z929,Z3854,Z929,Z929⟩,⟨Z1534,Z4163,Z1534,Z1534⟩,(R u43 Z2233 43)⟩,⟨⟨Z442,(R (R (R Z3210 u118 118) u122 122) u128 128),Z442,Z442⟩,⟨(R u70 Z1086 70),Z3949,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2361⟩,⟨⟨Z609,Z3437,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4018,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z768,Z3641,Z768,Z768⟩,⟨Z1415,Z4087,Z1415,Z1415⟩,Z2028,Z2684⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2904,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z967,Z3896,Z967,Z967⟩,Z1562,Z2265⟩,⟨⟨Z474,(R u64 Z3276 64),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3967,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2381⟩,⟨⟨(R u6 Z644 6),Z3495,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1336,Z4035,Z1336,Z1336⟩,Z1884,Z2594⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1453,Z4105,Z1453,Z1453⟩,(R u57 Z2072 57),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z2760 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3760,Z872,Z872⟩,⟨Z1491,Z4135,Z1491,Z1491⟩,Z2158⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z3071 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3918,Z1003,Z1003⟩,Z1618,Z2317⟩,⟨⟨Z549,Z3337,Z549,Z549⟩,⟨Z1193,Z3987,Z1193,Z1193⟩,Z1775,Z2437⟩,⟨⟨(R u7 Z691 7),Z3564,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,Z4057,Z1381,Z1381⟩,(R u70 Z1944 70),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2813,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3816,Z900,Z900⟩,⟨Z1519,Z4151,Z1519,Z1519⟩,(R (R u43 Z2195 43) u59 59)⟩,⟨⟨(R u65 Z399 65),(R u57 Z3124 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3936,Z1048,Z1048⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨(R u57 Z1231 57),Z4005,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1825,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1402,Z4074,Z1402,Z1402⟩,(R u71 Z1991 71),Z2666⟩⟩,⟨⟨⟨Z190,Z2845,Z190,Z190⟩,⟨Z937,Z3862,Z937,Z937⟩,⟨Z1540,(R Z4167 u127 127),Z1540,Z1540⟩,Z2237⟩,⟨⟨Z451,(R Z3237 u59 59),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2366⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨Z1309,Z4023,Z1309,Z1309⟩,Z1851,Z2551⟩,⟨⟨Z775,Z3653,Z775,Z775⟩,⟨Z1419,Z4091,Z1419,Z1419⟩,Z2042,Z2688⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2909 u118 118) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z975,Z3902,Z975,Z975⟩,Z1571,Z2269⟩,⟨⟨(R u43 Z484 43),(R u64 Z3280 64),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1142 71),Z3971,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,(R u43 Z2387 43)⟩,⟨⟨(R u6 Z651 6),Z3508,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),Z4040,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1892,Z2607⟩,⟨⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1462,Z4109,Z1462,Z1462⟩,(R u57 (R u43 Z2080 43) 57),(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u54 Z2765 54),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3778,Z878,Z878⟩,⟨Z1500,(R Z4139 u127 127),Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z368,(R u123 Z3088 123),Z368,Z368⟩,⟨Z1019,Z3924,Z1019,Z1019⟩,Z1625,(R Z2326 u125 125)⟩,⟨⟨Z553,Z3352,Z553,Z553⟩,⟨Z1200,Z3991,Z1200,Z1200⟩,(R Z1797 u107 107),Z2462⟩,⟨⟨(R u7 Z700 7),Z3570,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4061,Z1385,Z1385⟩,Z1958,Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3825,Z907,Z907⟩,⟨Z1525,Z4155,Z1525,Z1525⟩,(R u43 Z2225 43)⟩,⟨⟨Z424,(R u64 (R u54 Z3173 54) 64),Z424,Z424⟩,⟨(R Z1056 u69 69),Z3941,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨Z583,Z3412,Z583,Z583⟩,⟨Z1237,Z4010,Z1237,Z1237⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨Z735,Z3610,Z735,Z735⟩,⟨Z1407,Z4078,Z1407,Z1407⟩,(R u71 Z1999 71),Z2676⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2858 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z3868,Z948,Z948⟩,Z1547,Z2241⟩,⟨⟨Z459,(R u64 Z3268 64),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3957,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,Z2371⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4027,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1869,(R u54 Z2560 54)⟩,⟨⟨Z784,Z3661,Z784,Z784⟩,⟨Z1423,Z4096,Z1423,Z1423⟩,Z2049,Z2692⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2924 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z3906,Z981,Z981⟩,(R Z1584 u127 127),(R Z2273 u107 107)⟩,⟨⟨Z495,(R u64 Z3284 64),Z495,Z495⟩,⟨(R u71 Z1150 71),Z3975,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,(R u43 Z2394 43)⟩,⟨⟨(R u70 Z664 70),Z3515,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1358 123),Z4044,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1478 u125 125),Z4114,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2119,Z2719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2750 u118 118) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3737,Z854,Z854⟩,⟨Z1483,Z4119,Z1483,Z1483⟩,Z2135⟩,⟨⟨(R u71 Z313 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3911,Z994,Z994⟩,Z1590,Z2299⟩,⟨⟨(R Z522 u107 107),Z3321,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1158,Z3980,Z1158,Z1158⟩,Z1752,(R u43 Z2401 43)⟩,⟨⟨(R u70 Z674 70),Z3540,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1369 u89 89),Z4049,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u54 (R u6 Z1921 6) 54),(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2777 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3786,Z889,Z889⟩,⟨Z1511,Z4144,Z1511,Z1511⟩,(R u43 Z2179 43)⟩,⟨⟨(R u1 Z379 1),(R u57 Z3111 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,(R Z1636 u128 128),Z2332⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,⟨Z1212,Z3998,Z1212,Z1212⟩,Z1814,Z2470⟩,⟨⟨Z709,Z3578,Z709,Z709⟩,⟨Z1390,Z4066,Z1390,Z1390⟩,(R u7 Z1973 7),Z2657⟩⟩,⟨⟨⟨Z161,Z2830,Z161,Z161⟩,⟨Z925,Z3839,Z925,Z925⟩,⟨Z1531,Z4160,Z1531,Z1531⟩,(R u43 Z2230 43)⟩,⟨⟨Z434,(R (R (R Z3207 u122 122) u125 125) u128 128),Z434,Z434⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3946,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R (R Z1687 u105 105) u113 113),Z2358⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4015,Z1283,Z1283⟩,Z1843,(R u57 Z2502 57)⟩,⟨⟨Z760,Z3627,Z760,Z760⟩,⟨Z1412,Z4084,Z1412,Z1412⟩,Z2005,Z2681⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2891,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3883,Z954,Z954⟩,Z1558,Z2262⟩,⟨⟨Z469,(R u64 Z3273 64),Z469,Z469⟩,⟨(R u7 Z1124 7),Z3964,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2378⟩,⟨⟨(R u6 Z635 6),Z3486,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1328,Z4032,Z1328,Z1328⟩,Z1880,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z791,Z3689,Z791,Z791⟩,⟨Z1450,(R Z4101 u127 127),Z1450,Z1450⟩,Z2061,Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2755 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3749,Z863,Z863⟩,⟨Z1487,Z4132,Z1487,Z1487⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u123 (R Z3050 u107 107) 123) u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3915,Z1000,Z1000⟩,Z1614,Z2304⟩,⟨⟨Z527,Z3328,Z527,Z527⟩,⟨Z1181,Z3984,Z1181,Z1181⟩,(R u43 Z1763 43),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z682,Z3550,Z682,Z682⟩,⟨Z1378,Z4054,Z1378,Z1378⟩,(R u70 Z1935 70),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2808,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3792,Z896,Z896⟩,⟨Z1516,Z4148,Z1516,Z1516⟩,(R (R u43 Z2191 43) u59 59)⟩,⟨⟨(R u1 Z386 1),(R u57 Z3118 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3933,Z1041,Z1041⟩,Z1640,Z2336⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4002,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1822,Z2479⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1394,Z4071,Z1394,Z1394⟩,(R u7 Z1978 7),Z2662⟩⟩,⟨⟨⟨Z187,Z2838,Z187,Z187⟩,⟨Z931,Z3858,Z931,Z931⟩,⟨Z1535,(R Z4164 u127 127),Z1535,Z1535⟩,Z2234⟩,⟨⟨Z443,(R u64 Z3219 64),Z443,Z443⟩,⟨(R u70 Z1089 70),Z3950,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2362⟩,⟨⟨Z610,Z3439,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4019,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1848,Z2541⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,⟨Z1416,Z4088,Z1416,Z1416⟩,Z2035,Z2685⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2906 u118 118) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3897,Z972,Z972⟩,Z1563,Z2266⟩,⟨⟨(R u43 Z478 43),(R u64 Z3277 64),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1130 7),Z3968,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2382⟩,⟨⟨(R u6 Z647 6),Z3498,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,Z4036,Z1339,Z1339⟩,Z1886,Z2601⟩,⟨⟨(R u1 Z802 1),Z3710,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1454,Z4106,Z1454,Z1454⟩,(R u57 Z2074 57),(R u54 Z2701 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u54 Z2761 54),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3763,Z873,Z873⟩,⟨Z1492,Z4136,Z1492,Z1492⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3076 u58 58) u59 59),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1619,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z550,Z3339,Z550,Z550⟩,⟨Z1194,Z3988,Z1194,Z1194⟩,Z1778,(R u64 Z2438 64)⟩,⟨⟨(R u7 Z694 7),Z3566,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1382,Z4058,Z1382,Z1382⟩,(R u70 Z1946 70),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3817,Z902,Z902⟩,⟨Z1520,(R Z4152 u127 127),Z1520,Z1520⟩,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),(R Z3937 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨(R u57 Z1232 57),Z4007,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1826,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1403,Z4075,Z1403,Z1403⟩,(R u71 Z1993 71),Z2667⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2853 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3863,Z939,Z939⟩,Z1541,Z2238⟩,⟨⟨Z453,(R u64 Z3265 64),Z453,Z453⟩,⟨(R u70 Z1100 70),Z3954,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2367⟩,⟨⟨Z618,Z3454,Z618,Z618⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,Z1852,(R u54 Z2553 54)⟩,⟨⟨Z777,Z3656,Z777,Z777⟩,⟨Z1420,Z4093,Z1420,Z1420⟩,Z2043,Z2689⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2910 u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z976,Z3903,Z976,Z976⟩,Z1572,(R Z2270 u107 107)⟩,⟨⟨(R u43 Z487 43),(R u64 Z3281 64),(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1144 71),Z3972,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,(R u43 Z2388 43)⟩,⟨⟨(R u6 Z653 6),Z3509,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1347 u59 59),Z4041,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1895,Z2610⟩,⟨⟨Z814,Z3716,Z814,Z814⟩,⟨Z1468,Z4110,Z1468,Z1468⟩,(R u57 Z2081 57),(R u54 Z2706 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u54 Z2766 54),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3780,Z880,Z880⟩,⟨Z1505,Z4140,Z1505,Z1505⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3098,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3925,Z1022,Z1022⟩,Z1627,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z554,Z3353,Z554,Z554⟩,⟨Z1202,Z3992,Z1202,Z1202⟩,(R Z1798 u107 107),Z2463⟩,⟨⟨(R u7 Z701 7),Z3572,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1386,(R Z4062 u127 127),Z1386,Z1386⟩,(R u7 Z1962 7),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3830,Z913,Z913⟩,⟨Z1526,Z4156,Z1526,Z1526⟩,(R u43 Z2226 43)⟩,⟨⟨Z425,(R u64 Z3174 64),Z425,Z425⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1661,Z2353⟩,⟨⟨Z586,Z3413,Z586,Z586⟩,⟨Z1269,Z4011,Z1269,Z1269⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨Z739,Z3611,Z739,Z739⟩,⟨Z1408,Z4079,Z1408,Z1408⟩,(R u71 Z2000 71),Z2677⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2859,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z3875,Z949,Z949⟩,Z1549,Z2242⟩,⟨⟨Z460,(R u64 Z3269 64),Z460,Z460⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1718,Z2372⟩,⟨⟨(R Z627 u69 69),Z3471,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4028,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1874 u5 5),(R Z2565 u58 58)⟩,⟨⟨Z786,Z3663,Z786,Z786⟩,⟨Z1425,Z4097,Z1425,Z1425⟩,Z2051,Z2693⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2925 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3907,Z987,Z987⟩,(R Z1585 u127 127),(R Z2274 u107 107)⟩,⟨⟨Z501,Z3317,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3976,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R u43 Z2395 43)⟩,⟨⟨(R u70 Z667 70),Z3517,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4045,Z1365,Z1365⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3722,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4115,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2121,Z2726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z2751 u113 113) u118 118) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3739,Z856,Z856⟩,⟨Z1484,Z4120,Z1484,Z1484⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z3912,Z996,Z996⟩,(R u64 Z1591 64),Z2300⟩,⟨⟨(R Z524 u107 107),Z3323,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1163,Z3981,Z1163,Z1163⟩,(R u43 Z1754 43),Z2406⟩,⟨⟨(R u70 Z676 70),Z3545,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4050,Z1375,Z1375⟩,(R u6 Z1923 6),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2779 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3787,Z892,Z892⟩,⟨Z1512,Z4145,Z1512,Z1512⟩,(R u43 Z2181 43)⟩,⟨⟨(R u1 Z382 1),(R u57 Z3112 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,(R Z1637 u128 128),Z2333⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,⟨Z1214,Z3999,Z1214,Z1214⟩,Z1815,Z2472⟩,⟨⟨(R u71 Z714 71),Z3579,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4068,Z1391,Z1391⟩,(R u7 Z1974 7),Z2658⟩⟩,⟨⟨⟨Z162,Z2833,Z162,Z162⟩,⟨Z926,Z3840,Z926,Z926⟩,⟨Z1532,(R Z4161 u127 127),Z1532,Z1532⟩,(R u43 Z2231 43)⟩,⟨⟨Z437,(R (R (R Z3208 u118 118) u125 125) u128 128),Z437,Z437⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3947,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1693,Z2359⟩,⟨⟨(R Z602 u5 5),Z3432,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1844,(R u57 Z2503 57)⟩,⟨⟨Z761,Z3629,Z761,Z761⟩,⟨Z1413,Z4085,Z1413,Z1413⟩,Z2011,Z2682⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2892,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z959,Z3884,Z959,Z959⟩,Z1559,Z2263⟩,⟨⟨Z472,(R u64 Z3274 64),Z472,Z472⟩,⟨(R u7 Z1126 7),Z3965,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2379⟩,⟨⟨(R u6 Z638 6),Z3488,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1330,Z4033,Z1330,Z1330⟩,Z1881,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,⟨Z1451,Z4102,Z1451,Z1451⟩,(R u57 (R u43 Z2067 43) 57),Z2698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2758 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3756,Z866,Z866⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3052,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3916,Z1001,Z1001⟩,Z1615,Z2306⟩,⟨⟨Z529,Z3331,Z529,Z529⟩,⟨Z1187,Z3985,Z1187,Z1187⟩,Z1769,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z686,Z3555,Z686,Z686⟩,⟨Z1379,Z4055,Z1379,Z1379⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3803,Z897,Z897⟩,⟨Z1517,Z4149,Z1517,Z1517⟩,(R (R u43 Z2193 43) u59 59)⟩,⟨⟨Z391,(R u57 Z3122 57),Z391,Z391⟩,⟨Z1043,Z3934,Z1043,Z1043⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R u57 Z1226 57),Z4003,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1823,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4072,Z1395,Z1395⟩,Z1979,Z2663⟩⟩,⟨⟨⟨Z188,Z2839,Z188,Z188⟩,⟨Z933,Z3859,Z933,Z933⟩,⟨Z1537,Z4165,Z1537,Z1537⟩,Z2235⟩,⟨⟨Z448,(R u64 Z3220 64),Z448,Z448⟩,⟨(R u70 Z1091 70),Z3951,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2363⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4020,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1849,(R u54 Z2547 54)⟩,⟨⟨Z771,Z3651,Z771,Z771⟩,⟨Z1417,(R Z4089 u127 127),Z1417,Z1417⟩,Z2038,Z2686⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z2907 u118 118) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3900,Z973,Z973⟩,Z1565,Z2267⟩,⟨⟨Z480,(R u64 Z3278 64),Z480,Z480⟩,⟨Z1132,Z3969,Z1132,Z1132⟩,Z1733,(R u43 Z2383 43)⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1344 u59 59),Z4037,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1889,Z2604⟩,⟨⟨(R u1 Z804 1),Z3712,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,Z4107,Z1456,Z1456⟩,(R u57 (R u43 Z2076 43) 57),(R u54 Z2702 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u54 Z2762 54),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3775,Z875,Z875⟩,⟨Z1493,Z4137,Z1493,Z1493⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 Z3086 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1008,Z3922,Z1008,Z1008⟩,Z1621,(R Z2324 u105 105)⟩,⟨⟨Z551,Z3341,Z551,Z551⟩,⟨Z1196,Z3989,Z1196,Z1196⟩,(R Z1794 u107 107),Z2450⟩,⟨⟨(R u7 Z695 7),Z3568,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4059,Z1383,Z1383⟩,(R u70 Z1949 70),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3820,Z903,Z903⟩,⟨Z1522,Z4153,Z1522,Z1522⟩,Z2223⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u64 (R u54 Z3160 54) 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),(R Z3938 u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4008,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1404,(R Z4076 u127 127),Z1404,Z1404⟩,(R u71 Z1994 71),Z2674⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2854 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3864,Z945,Z945⟩,Z1545,Z2239⟩,⟨⟨Z454,(R u64 Z3266 64),Z454,Z454⟩,⟨(R Z1105 u118 118),Z3955,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1710,Z2368⟩,⟨⟨Z619,Z3467,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1860,(R u54 Z2554 54)⟩,⟨⟨Z778,Z3658,Z778,Z778⟩,⟨Z1421,Z4094,Z1421,Z1421⟩,Z2045,Z2690⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z2911 u118 118) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z977,Z3904,Z977,Z977⟩,(R Z1582 u127 127),(R Z2271 u107 107)⟩,⟨⟨(R u43 Z490 43),(R u64 Z3282 64),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1146 71),Z3973,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,(R u43 Z2389 43)⟩,⟨⟨Z656,Z3512,Z656,Z656⟩,⟨(R Z1348 u59 59),Z4042,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1900 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3718,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4111,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2083 57),(R u54 Z2707 54)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u54 Z2770 54),Z35,Z35⟩,⟨Z882,Z3782,Z882,Z882⟩,⟨Z1508,Z4141,Z1508,Z1508⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),(R (R Z3104 u122 122) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3926,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z557,Z3359,Z557,Z557⟩,⟨Z1204,Z3993,Z1204,Z1204⟩,Z1799,Z2465⟩,⟨⟨(R u7 Z703 7),Z3574,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1387,Z4063,Z1387,Z1387⟩,(R u7 Z1965 7),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3833,Z916,Z916⟩,⟨Z1528,(R Z4157 u127 127),Z1528,Z1528⟩,(R u43 Z2227 43)⟩,⟨⟨Z427,(R u54 Z3178 54),Z427,Z427⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2355⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨Z1271,Z4012,Z1271,Z1271⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,⟨Z1409,Z4081,Z1409,Z1409⟩,(R u71 Z2002 71),Z2678⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u54 Z2862 54),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3880,Z950,Z950⟩,Z1550,Z2243⟩,⟨⟨Z463,(R u64 Z3270 64),Z463,Z463⟩,⟨(R u7 Z1118 7),Z3961,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2374⟩,⟨⟨(R Z628 u69 69),Z3472,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4029,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨Z787,Z3665,Z787,Z787⟩,⟨Z1426,Z4098,Z1426,Z1426⟩,Z2054,Z2694⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3908,Z988,Z988⟩,(R Z1586 u127 127),Z2276⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,⟨(R u71 Z1153 71),(R Z3977 u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u43 Z1748 43),Z2396⟩,⟨⟨(R u70 Z668 70),Z3519,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1366 123),Z4046,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u54 (R u6 Z1915 6) 54),(R Z2620 u59 59)⟩,⟨⟨Z845,Z3724,Z845,Z845⟩,⟨(R (R Z1480 u89 89) u125 125),Z4116,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2122,Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2752 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3741,Z858,Z858⟩,⟨Z1485,Z4121,Z1485,Z1485⟩,(R Z2140 u58 58)⟩,⟨⟨Z315,(R u123 (R u121 Z3029 121) 123),Z315,Z315⟩,⟨Z998,Z3913,Z998,Z998⟩,Z1595,Z2301⟩,⟨⟨(R Z525 u107 107),Z3325,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1164,Z3982,Z1164,Z1164⟩,Z1758,Z2410⟩,⟨⟨(R u70 Z677 70),Z3546,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,Z4051,Z1376,Z1376⟩,(R u54 (R u6 Z1924 6) 54),(R u123 Z2638 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3789,Z894,Z894⟩,⟨Z1513,(R Z4146 u127 127),Z1513,Z1513⟩,(R u43 Z2183 43)⟩,⟨⟨(R u1 Z383 1),(R u57 Z3116 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,Z3931,Z1037,Z1037⟩,(R Z1638 u128 128),Z2334⟩,⟨⟨Z567,Z3378,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4000,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1820,Z2474⟩,⟨⟨(R u71 Z717 71),Z3581,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,Z4069,Z1392,Z1392⟩,(R u7 Z1976 7),Z2659⟩⟩,⟨⟨⟨Z163,Z2835,Z163,Z163⟩,⟨Z928,Z3841,Z928,Z928⟩,⟨Z1533,Z4162,Z1533,Z1533⟩,(R u43 Z2232 43)⟩,⟨⟨Z440,(R (R (R Z3209 u118 118) u122 122) u125 125),Z440,Z440⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3948,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1695,Z2360⟩,⟨⟨Z607,Z3433,Z607,Z607⟩,⟨(R Z1292 u58 58),Z4017,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨Z763,Z3633,Z763,Z763⟩,⟨Z1414,Z4086,Z1414,Z1414⟩,Z2016,Z2683⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2895,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z965,Z3885,Z965,Z965⟩,Z1561,Z2264⟩,⟨⟨Z473,(R u64 Z3275 64),Z473,Z473⟩,⟨(R u7 Z1127 7),Z3966,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2380⟩,⟨⟨(R u6 Z641 6),Z3491,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1334,Z4034,Z1334,Z1334⟩,Z1883,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3707,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1452,Z4104,Z1452,Z1452⟩,(R u57 Z2070 57),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u54 Z2759 54),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3757,Z868,Z868⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u64 Z3069 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3917,Z1002,Z1002⟩,Z1616,Z2311⟩,⟨⟨Z548,Z3335,Z548,Z548⟩,⟨Z1191,Z3986,Z1191,Z1191⟩,Z1773,Z2435⟩,⟨⟨(R u7 Z688 7),Z3563,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1380,Z4056,Z1380,Z1380⟩,(R u70 Z1940 70),Z2647⟩⟩,⟨⟨⟨Z88,Z2812,Z88,Z88⟩,⟨Z898,Z3806,Z898,Z898⟩,⟨Z1518,Z4150,Z1518,Z1518⟩,(R (R u43 Z2194 43) u59 59)⟩,⟨⟨(R u65 Z396 65),(R u57 Z3123 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3935,Z1045,Z1045⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨(R u57 Z1229 57),Z4004,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1824,Z2483⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1400,Z4073,Z1400,Z1400⟩,(R u71 Z1988 71),Z2665⟩⟩,⟨⟨⟨Z189,Z2844,Z189,Z189⟩,⟨Z935,Z3861,Z935,Z935⟩,⟨Z1538,(R Z4166 u127 127),Z1538,Z1538⟩,Z2236⟩,⟨⟨Z450,(R u64 Z3221 64),Z450,Z450⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,Z2365⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨Z1307,Z4021,Z1307,Z1307⟩,Z1850,(R u54 Z2548 54)⟩,⟨⟨Z772,Z3652,Z772,Z772⟩,⟨Z1418,Z4090,Z1418,Z1418⟩,Z2040,Z2687⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2908 u118 118),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z974,Z3901,Z974,Z974⟩,Z1566,Z2268⟩,⟨⟨(R u43 Z481 43),(R u64 Z3279 64),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1139 71),Z3970,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2385⟩,⟨⟨(R u6 Z650 6),Z3505,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1345 u59 59),Z4039,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1890,Z2606⟩,⟨⟨(R u1 Z806 1),Z3713,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4108,Z1457,Z1457⟩,(R u57 (R u43 Z2078 43) 57),(R u54 Z2703 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z2764 54),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3776,Z876,Z876⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 Z3087 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3923,Z1013,Z1013⟩,Z1624,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z552,Z3351,Z552,Z552⟩,⟨Z1198,Z3990,Z1198,Z1198⟩,(R Z1796 u107 107),Z2457⟩,⟨⟨(R u7 Z697 7),Z3569,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4060,Z1384,Z1384⟩,(R Z1952 u118 118),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3823,Z905,Z905⟩,⟨Z1523,Z4154,Z1523,Z1523⟩,(R u43 Z2224 43)⟩,⟨⟨Z421,(R u64 (R u54 Z3172 54) 64),Z421,Z421⟩,⟨(R Z1054 u69 69),Z3940,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2346⟩,⟨⟨Z580,Z3408,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4009,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4077,Z1406,Z1406⟩,(R u71 Z1997 71),Z2675⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2857 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3866,Z947,Z947⟩,Z1546,Z2240⟩,⟨⟨Z457,(R u64 Z3267 64),Z457,Z457⟩,⟨Z1110,Z3956,Z1110,Z1110⟩,Z1715,Z2369⟩,⟨⟨Z622,Z3469,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4026,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1866,Z2557⟩,⟨⟨Z781,Z3660,Z781,Z781⟩,⟨Z1422,Z4095,Z1422,Z1422⟩,Z2048,Z2691⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2923 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z978,Z3905,Z978,Z978⟩,(R Z1583 u127 127),(R Z2272 u107 107)⟩,⟨⟨(R u43 Z493 43),(R u64 Z3283 64),(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1148 71),Z3974,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R u43 Z2393 43)⟩,⟨⟨(R u70 Z661 70),Z3514,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u123 Z1355 123),Z4043,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R Z1901 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3719,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4112 u127 127),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2117,(R u54 Z2710 54)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z2771 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3783,Z884,Z884⟩,⟨Z1509,Z4142,Z1509,Z1509⟩,(R u43 Z2175 43)⟩,⟨⟨(R u1 Z376 1),(R u57 Z3106 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2329⟩,⟨⟨Z560,Z3372,Z560,Z560⟩,⟨Z1207,Z3994,Z1207,Z1207⟩,Z1803,Z2466⟩,⟨⟨(R u7 Z704 7),Z3575,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1388,Z4064,Z1388,Z1388⟩,(R u7 Z1968 7),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3835,Z919,Z919⟩,⟨Z1529,Z4158,Z1529,Z1529⟩,(R u43 Z2228 43)⟩,⟨⟨Z431,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),Z431,Z431⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3944,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨Z1272,(R Z4013 u127 127),Z1272,Z1272⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨Z751,Z3615,Z751,Z751⟩,⟨Z1410,Z4082,Z1410,Z1410⟩,(R u71 Z2003 71),Z2679⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u54 Z2863 54),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3881,Z951,Z951⟩,Z1552,Z2260⟩,⟨⟨Z466,(R u64 Z3271 64),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2376⟩,⟨⟨(R Z630 u69 69),Z3479,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1322,Z4030,Z1322,Z1322⟩,(R Z1876 u5 5),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z789,Z3670,Z789,Z789⟩,⟨Z1428,Z4099,Z1428,Z1428⟩,Z2059,Z2695⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3909,Z989,Z989⟩,Z1587,Z2283⟩,⟨⟨Z506,Z3319,Z506,Z506⟩,⟨(R u71 Z1155 71),(R Z3978 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,Z2398⟩,⟨⟨(R u70 Z670 70),Z3521,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1367 123),(R Z4047 u127 127),(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1918 6),(R u123 Z2625 123)⟩,⟨⟨Z847,Z3733,Z847,Z847⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,Z2126,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
