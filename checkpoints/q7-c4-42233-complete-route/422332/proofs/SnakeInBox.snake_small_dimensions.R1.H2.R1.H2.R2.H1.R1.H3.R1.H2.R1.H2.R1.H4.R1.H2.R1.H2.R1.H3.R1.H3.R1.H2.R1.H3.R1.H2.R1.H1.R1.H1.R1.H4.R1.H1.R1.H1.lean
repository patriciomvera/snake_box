import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11274616849) (lf 286739) (lf 286739)) (lf 12819243183) (lf 14967005335) (lf 8121147447)) (node (node (lf 139273) (lf 119859653066816) (lf 139273) (lf 139273)) (lf 11585104751533025017882) (lf 15101321375) (lf 141304224555201)) (node (lf 4093878293) (lf 15235342531) (lf 16175145189) (lf 3359035)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 9298240007368016167084) (lf 3473789))) (node (node (node (lf 303109) (lf 15704342545) (lf 303109) (lf 303109)) (lf 132503030849705) (lf 15101272265) (lf 8523833451)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 106115557138605) (lf 9445746397716005191888) (lf 3293443)) (node (lf 4228112411) (lf 8412634141899923931268) (lf 9150666052578913616040) (lf 3211601)) (node (lf 128104984289447) (lf 7449747535) (lf 132507192090799) (lf 12080685108))) (node (node (node (lf 13490266249) (lf 15033761832) (lf 13490266249) (lf 13490266249)) (lf 12148170899) (lf 990912328639266970) (lf 140754468700348)) (node (node (lf 1252030385236402182) (lf 15302656100) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 4228309039) (lf 1925347) (lf 3244303)) (node (lf 123708011454623) (lf 128106595147973) (lf 62129722712165) (lf 3391845)) (node (lf 129204227498147) (lf 12396576851988690042896) (lf 1657386792662171696) (lf 16643981317))) (node (node (node (lf 253969) (lf 136351522422836) (lf 253969) (lf 253969)) (lf 7986470967) (lf 139103322218701) (lf 140203706269886)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 106115557105825) (lf 1062977070778040484) (lf 3195173)) (node (lf 8338730055520019054755) (lf 12175328513094859710530) (lf 139104396091627) (lf 3424627)) (node (lf 15906218155) (lf 6107586627) (lf 9445818464106941382832) (lf 1106004)))) (node (node (node (node (lf 1335429) (lf 1187894) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 118761350283414) (lf 206716307161176)) (node (node (lf 1187977) (lf 131954281152576) (lf 1187977) (lf 1187977)) (lf 1548349) (lf 17114587355) (lf 141303419248833)) (node (lf 10537361557) (lf 55530236715075) (lf 16712081641) (lf 3522875)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 9298240007367613317292) (lf 3383707))) (node (node (node (lf 1351813) (lf 16643981329) (lf 1351813) (lf 1351813)) (lf 132504104607917) (lf 52233044189211) (lf 1007723)) (node (node (lf 1220629) (lf 15704342612) (lf 1220629) (lf 1220629)) (lf 139101174472861) (lf 9445746397715736690848) (lf 3514795)) (node (lf 10805829787) (lf 1468216364241534982) (lf 59930565173323) (lf 3424597)) (node (lf 128104447385737) (lf 14966989007) (lf 140203907735759) (lf 12885991488))) (node (node (node (lf 630801) (lf 136350717116456) (lf 630801) (lf 630801)) (lf 3557072917) (lf 68725718605909) (lf 69826438225983)) (node (node (lf 10805764245) (lf 16913268860) (lf 10805764245) (lf 10805764245)) (lf 8523341855) (lf 15772442787) (lf 3490067)) (node (lf 15101075617) (lf 128106595131529) (lf 59930565189677) (lf 3359083)) (node (lf 1417261) (lf 132506252353743) (lf 132507192107217) (lf 17046741118))) (node (node (node (lf 385055) (lf 13422362678) (lf 385055) (lf 385055)) (lf 8120623157) (lf 1135030266232406172) (lf 141304359002305)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153027620231151792) (lf 15638225095) (lf 3162411)) (node (lf 55528894308389) (lf 129206375243971) (lf 130307900350669) (lf 3252619)) (node (lf 12684992677) (lf 1728659) (lf 974931) (lf 1835143)))) (node (node (node (node (lf 1597575) (lf 13422960712) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 66526426865737) (lf 17181909208)) (node (node (lf 1812111379) (lf 13422461000) (lf 1812111379) (lf 1812111379)) (lf 8389140541) (lf 17114587343) (lf 9482770506746634698944)) (node (lf 12684894365) (lf 55531042054213) (lf 16712016041) (lf 3227973)) (node (lf 11745419427) (lf 14027432133) (lf 62129856929839) (lf 3506559))) (node (node (node (lf 319495) (lf 17046683665) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 10182836931262867980292) (lf 17046683732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1135011022027194524) (lf 6778806339) (lf 3178765)) (node (lf 14966579355) (lf 13893181639) (lf 109412288176133265261609002) (lf 3391835)) (node (lf 1044931881915957384) (lf 16040714443) (lf 16040943791) (lf 1089620))) (node (node (node (lf 1679505) (lf 105565196386356) (lf 1679505) (lf 1679505)) (lf 103915996995733) (lf 68725718556701) (lf 14093884494345342271550)) (node (node (lf 87970997764232) (lf 136354743648356) (lf 87970997764232) (lf 87970997764232)) (lf 140200686117023) (lf 1603340847750594628) (lf 3227925)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 62129722662989) (lf 3285391)) (node (lf 3288703013) (lf 132506252353737) (lf 132507057856689) (lf 12080021511))) (node (node (node (lf 1695889) (lf 15301640246) (lf 1695889) (lf 1695889)) (lf 4362510377) (lf 1576312102422429726) (lf 141304358904033)) (node (lf 86871888846994) (lf 1153027620096835744) (lf 16040878279) (lf 3178801)) (node (lf 99517145063587) (lf 129207314800843) (lf 139104396091621) (lf 3449251)) (node (lf 1433647) (lf 51133264076821) (lf 811091) (lf 16107044871)))) (node (node (node (node (lf 873787397950718084) (lf 1835025) (lf 873787397950718084) (lf 873787397950718084)) (lf 91880723694654925561987088) (lf 16711885001) (lf 8523849851)) (node (node (lf 82814444134824463330082835) (lf 128656283091016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8389107741) (lf 141302345490653) (lf 3187075)) (node (lf 14832607389) (lf 125907571876035) (lf 136904835899593) (lf 3457353)) (node (lf 3288670247) (lf 15906480325) (lf 69826438324271) (lf 1187973))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 3557187619) (lf 120410684874907) (lf 1711436585126035516)) (node (node (lf 12147990677) (lf 131956025983066) (lf 12147990677) (lf 12147990677)) (lf 8523358271) (lf 1876195) (lf 3293453)) (node (lf 8191210140627843104918) (lf 1646665) (lf 1071986469458493610) (lf 3318163)) (node (lf 7181033515) (lf 8781650092566125297862) (lf 17114718383) (lf 15301910628))) (node (node (node (lf 1417373) (lf 15033860148) (lf 1417373) (lf 1417373)) (lf 103366241173652) (lf 139103322218715) (lf 140754603065566)) (node (node (lf 118757994446984) (lf 136355146301546) (lf 118757994446984) (lf 118757994446984)) (lf 139650795946142) (lf 128108474425541) (lf 3244315)) (node (lf 11476967587) (lf 1663051) (lf 68726792429645) (lf 3457393)) (node (lf 7315365933) (lf 1728595) (lf 9445818464107210014928) (lf 12886007872))) (node (node (node (lf 1433759) (lf 16912449590) (lf 1433759) (lf 1433759)) (lf 1405189058732671016) (lf 140202833862875) (lf 141304224751841)) (node (lf 1286173) (lf 13356277955) (lf 130857454813350) (lf 3359031)) (node (lf 99517413531813) (lf 1053962173398221003) (lf 139104396091565) (lf 3375485)) (node (lf 7449468971) (lf 12544200348022960848916) (lf 1859763) (lf 16912449543))))) (node (node (node (node (node (lf 548883) (lf 12080021521) (lf 548883) (lf 548883)) (lf 16040468655) (lf 14966907031) (lf 8523800631)) (node (node (lf 270353) (lf 15033958464) (lf 270353) (lf 270353)) (lf 11585104751533024952346) (lf 140202833862863) (lf 141303956250849)) (node (lf 6241361941) (lf 8338874188302428700867) (lf 16712016101) (lf 3391803)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 8855504637150434525356) (lf 3506557))) (node (node (node (lf 565253) (lf 15704662122) (lf 565253) (lf 565253)) (lf 132504104607919) (lf 16711950553) (lf 8523833435)) (node (node (lf 12013723795) (lf 14630469716) (lf 12013723795) (lf 12013723795)) (lf 106115557138589) (lf 8302034753247350751392) (lf 3350935)) (node (lf 6375596059) (lf 1026930679425286276) (lf 1925227) (lf 3342673)) (node (lf 128104447402121) (lf 7449862223) (lf 17114734831) (lf 442373))) (node (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 98968060313746) (lf 999919527894007962) (lf 139104060407996)) (node (node (lf 10671546515) (lf 15705309290) (lf 10671546515) (lf 10671546515)) (lf 4228309023) (lf 1859779) (lf 3260687)) (node (lf 12953329821) (lf 128107132035271) (lf 68727060930667) (lf 3424613)) (node (lf 129204361715875) (lf 123709085573325) (lf 1657386792661942320) (lf 16644087928))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 93696104730988573316399126) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 6107144219) (lf 139654083887216) (lf 6107144219) (lf 6107144219)) (lf 141300197728433) (lf 1044961022799544484) (lf 3227941)) (node (lf 1351717) (lf 120410416455883) (lf 132507057873101) (lf 3473779)) (node (lf 11879686309) (lf 6107586579) (lf 9445818463007429755056) (lf 14630469639)))) (node (node (node (node (lf 1597573) (lf 12885426193) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 122060287819926) (lf 141303956185305)) (node (node (lf 1319057) (lf 136352327729216) (lf 1319057) (lf 1319057)) (lf 4362575925) (lf 14967070879) (lf 9482770506747171700960)) (node (lf 12684861595) (lf 55531042021443) (lf 16175145161) (lf 3350935)) (node (lf 96218610196643) (lf 13758980293) (lf 1957999) (lf 3408255))) (node (node (node (lf 1613957) (lf 16644186232) (lf 1613957) (lf 1613957)) (lf 132504104607913) (lf 51133398278171) (lf 1007707)) (node (node (lf 46731190509587) (lf 16107044948) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 9445746396616225063072) (lf 3547567)) (node (lf 12819112095) (lf 13490512067) (lf 59930565173291) (lf 3473749)) (node (lf 792726454291169416) (lf 16040730831) (lf 140203907735727) (lf 13422362629))) (node (node (node (lf 9887797121271134814212) (lf 138549740404776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33538661720085) (lf 68725718605901) (lf 14093884496544902529118)) (node (node (lf 10134659209) (lf 17047486590) (lf 10134659209) (lf 10134659209)) (lf 69823216672815) (lf 1876069) (lf 3522835)) (node (lf 8265006124671624773776) (lf 128107132035209) (lf 68726792478797) (lf 3391851)) (node (lf 3020251173) (lf 123709085556937) (lf 141303419363537) (lf 1187975))) (node (node (node (lf 9961593105864873607174) (lf 688182) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362526761) (lf 1826911) (lf 141304358969585)) (node (lf 120407194837147) (lf 1153027620231151776) (lf 16040927431) (lf 3195179)) (node (lf 55528894341157) (lf 129207314784459) (lf 130307900350637) (lf 3375481)) (node (lf 15906218149) (lf 14698569923) (lf 974899) (lf 15301640199)))) (node (node (node (node (lf 1335443) (lf 688145) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 15101272265) (lf 16712007896)) (node (node (lf 3422724115) (lf 119860189937736) (lf 3422724115) (lf 3422724115)) (lf 4094074909) (lf 17114587295) (lf 9482770504547611443392)) (node (lf 14832378013) (lf 55531042086981) (lf 15638012073) (lf 3342661)) (node (lf 783718705347707014) (lf 14832771277) (lf 69826572574799) (lf 1089543))) (node (node (node (lf 581639) (lf 17046839422) (lf 581639) (lf 581639)) (lf 1466419) (lf 104576584816600607743361050) (lf 1711436586065690684)) (node (node (lf 10182981046450943836164) (lf 15034171482) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564735) (lf 6778806307) (lf 3195149)) (node (lf 12819095703) (lf 1646791) (lf 131407546245323) (lf 3490139)) (node (lf 1044931881915941000) (lf 14966972615) (lf 140203773485263) (lf 14630821978))) (node (node (node (lf 1286277) (lf 109963242962996) (lf 1286277) (lf 1286277)) (lf 99517816152213) (lf 12839352759550854397980) (lf 115457101795695841518534718)) (node (node (lf 972865490509791368) (lf 138553766936676) (lf 972865490509791368) (lf 972865490509791368)) (lf 105565935485086) (lf 1603340847750594596) (lf 3277077)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 62129722662957) (lf 3375473)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 141303419347153) (lf 12080701492))) (node (node (node (lf 1302663) (lf 15704342582) (lf 1302663) (lf 1302663)) (lf 8120705077) (lf 1576329145188204574) (lf 141304358904001)) (node (lf 119857371906203) (lf 5033730115) (lf 15235342503) (lf 3211569)) (node (lf 125905424130211) (lf 129207314768067) (lf 132507057823949) (lf 3473785)) (node (lf 3288719403) (lf 12544200349672429731908) (lf 811059) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 1835153) (lf 1089541) (lf 1089541)) (lf 91882494649641645356941328) (lf 1777865) (lf 8389615723)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 68723839311925) (lf 141302345490641) (lf 3195139)) (node (lf 8117414157133615939732) (lf 125907840311491) (lf 128108474212521) (lf 3162443)) (node (lf 3288670245) (lf 15906611405) (lf 16175194347) (lf 11274616837))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 450611) (lf 999920078253867210) (lf 141304224653533)) (node (node (lf 810733704834072708) (lf 136354072559706) (lf 810733704834072708) (lf 810733704834072708)) (lf 69823350956087) (lf 15772459235) (lf 3326221)) (node (lf 1297054836638056464) (lf 48933703852101) (lf 1062978719843958954) (lf 3342687)) (node (lf 7181000739) (lf 1712209) (lf 9372026984762365821102) (lf 15704563818))) (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 99517749035156) (lf 123709890977949) (lf 140754603065534)) (node (node (lf 118757994430600) (lf 138554169589866) (lf 118757994430600) (lf 118757994430600)) (lf 1581121) (lf 130307766132901) (lf 3277083)) (node (lf 15235063971) (lf 58829979623499) (lf 68726792429613) (lf 3482023)) (node (lf 11879686315) (lf 6107603027) (lf 9445818464107210014896) (lf 13422362631))) (node (node (node (lf 1695903) (lf 17046683702) (lf 1695903) (lf 1695903)) (lf 4228358187) (lf 123710025195679) (lf 141304224751809)) (node (lf 2214830107) (lf 13624713411) (lf 127558517047462) (lf 3408183)) (node (lf 125905692598437) (lf 1679437) (lf 139104127590605) (lf 3391869)) (node (lf 7449600047) (lf 12544200349672429617172) (lf 1728691) (lf 16912539772))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080783412) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 122060287918278) (lf 2039929)) (node (node (lf 401425) (lf 125357211287616) (lf 401425) (lf 401425)) (lf 11585104750432842235930) (lf 140202833862815) (lf 141303956250817)) (node (lf 6241624093) (lf 1613893) (lf 15638241481) (lf 3440955)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 9298240007368015970476) (lf 3539325))) (node (node (node (lf 1122437) (lf 16107044881) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 16711885001) (lf 1040507)) (node (node (lf 12013756563) (lf 1835092) (lf 12013756563) (lf 12013756563)) (lf 139101174472885) (lf 9445746397716005191840) (lf 3449251)) (node (lf 6375596055) (lf 1026932878448541828) (lf 61030211084387) (lf 3375445)) (node (lf 97318121808009) (lf 14027448523) (lf 16175194319) (lf 1089590))) (node (node (node (lf 237585) (lf 128654135607336) (lf 237585) (lf 237585)) (lf 1482805) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 1237139) (lf 16107962480) (lf 1237139) (lf 1237139)) (lf 8523341879) (lf 1859747) (lf 3293455)) (node (lf 15100813469) (lf 128107132035269) (lf 68726792478821) (lf 3457381)) (node (lf 95669055742114) (lf 123709085573321) (lf 1657386792527724592) (lf 16912449541))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 4362526773) (lf 1008927827197264028) (lf 141304359002353)) (node (node (lf 6107160603) (lf 138555109113976) (lf 6107160603) (lf 6107160603)) (lf 141300197728417) (lf 1062975421309026468) (lf 3309861)) (node (lf 55528894275619) (lf 129206509478091) (lf 132507057873069) (lf 3506547)) (node (lf 12685025453) (lf 1794259) (lf 1007735) (lf 14630838362)))) (node (node (node (node (lf 1204359) (lf 12886089792) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 122059885166742) (lf 140754200363224)) (node (node (lf 1450129) (lf 138551351017536) (lf 1450129) (lf 1450129)) (lf 4362575917) (lf 140202699612367) (lf 9482770506747171700928)) (node (lf 14832345243) (lf 46734412161093) (lf 16175145129) (lf 3522881)) (node (lf 11342766243) (lf 14832738507) (lf 69826572574827) (lf 3441023))) (node (node (node (lf 73735) (lf 16912449553) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 52232909905947) (lf 2072701)) (node (node (lf 46732801122323) (lf 16643981396) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971869) (lf 1859683) (lf 3383707)) (node (lf 10671579287) (lf 13490512067) (lf 61030076801067) (lf 3490133)) (node (lf 1044931881915957412) (lf 13893198023) (lf 17114718443) (lf 13422862408))) (node (node (node (lf 1286289) (lf 139649252048936) (lf 1286289) (lf 1286289)) (lf 11363464594523139899412) (lf 68725718605853) (lf 14093884496544902529086)) (node (node (lf 10805747849) (lf 128658162139236) (lf 10805747849) (lf 10805747849)) (lf 69823216672799) (lf 59930162520133) (lf 3178773)) (node (lf 1335331) (lf 8560262142083443769540) (lf 68726792478765) (lf 3457387)) (node (lf 4094009387) (lf 132505178579145) (lf 141303419347177) (lf 11274616839))) (node (node (node (lf 1302673) (lf 14630469686) (lf 1302673) (lf 1302673)) (lf 8120705079) (lf 69825364451407) (lf 141304358969569)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 16040927399) (lf 3244331)) (node (lf 88253503491431971867082756) (lf 120410416439491) (lf 139104127639757) (lf 3408249)) (node (lf 15906349229) (lf 14698569875) (lf 1007715) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 1187924) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 16711950553) (lf 140754200363224)) (node (node (lf 5570207763) (lf 15034024008) (lf 5570207763) (lf 5570207763)) (lf 8389107765) (lf 9371954918371161129118) (lf 9482761497348356702400)) (node (lf 12684861589) (lf 97926681079912863791333380) (lf 136905372803301) (lf 3227975)) (node (lf 1384489) (lf 15906513101) (lf 69826572574767) (lf 1106053))) (node (node (node (lf 1122439) (lf 98967321215016) (lf 1122439) (lf 1122439)) (lf 3691421747) (lf 122610379350227) (lf 1711436586065559612)) (node (node (lf 10537312403) (lf 125358956118106) (lf 10537312403) (lf 10537312403)) (lf 4362592311) (lf 7181459523) (lf 3244301)) (node (lf 14966579351) (lf 1630403) (lf 1071986469458690250) (lf 3277149)) (node (lf 1400875) (lf 16040714439) (lf 140203773485231) (lf 1835141))) (node (node (node (lf 1417349) (lf 12080283700) (lf 1417349) (lf 1417349)) (lf 103915996881045) (lf 12839492372788972978204) (lf 141304358887615)) (node (node (lf 118757994446996) (lf 139653278580836) (lf 118757994446996) (lf 118757994446996)) (lf 139650863194286) (lf 1603336999258325028) (lf 3227927)) (node (lf 6644129827) (lf 8560262142083443769480) (lf 68727060930637) (lf 3408241)) (node (lf 4094009381) (lf 8855378520966094717072) (lf 132507057660081) (lf 442375))) (node (node (node (lf 1433735) (lf 16107044918) (lf 1433735) (lf 1433735)) (lf 8120606761) (lf 15101321435) (lf 141304358772929)) (node (lf 119857237680274) (lf 5570650179) (lf 16040648871) (lf 3391797)) (node (lf 99517413499043) (lf 981897982156300482) (lf 132507057823917) (lf 3187075)) (node (lf 4228259887) (lf 12544200349672429731860) (lf 13651140118577370775602) (lf 16643981319)))) (node (node (node (node (lf 73733) (lf 15301640209) (lf 73733) (lf 73733)) (lf 106114751783085) (lf 2040025) (lf 8389615707)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (lf 68723570810925) (lf 141302345490593) (lf 3219847)) (node (lf 1302559) (lf 125907840344261) (lf 136905372803241) (lf 3195211)) (node (lf 92919941079177) (lf 5436465227) (lf 140203907735787) (lf 11275378728))) (node (node (node (lf 1122313) (lf 11274977320) (lf 1122313) (lf 1122313)) (lf 417827) (lf 999920078253867162) (lf 140754468831452)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 15369789635) (lf 3162383)) (node (lf 12953329823) (lf 12101460469257547055112) (lf 1071985919098699946) (lf 3514795)) (node (lf 10994736874783114616866) (lf 62127843434569) (lf 1974385) (lf 16107044869))) (node (node (node (lf 1679533) (lf 128654940913716) (lf 1679533) (lf 1679533)) (lf 846776247694688404) (lf 139103053766861) (lf 140754602934462)) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (lf 11806208975238779502624) (lf 128108474179749) (lf 3277089)) (node (lf 11476983971) (lf 58829979607107) (lf 110016382146554406048989228) (lf 3359091)) (node (lf 11611234469) (lf 5704933443) (lf 8892402629997261095088) (lf 13422878792))) (node (node (node (lf 1695919) (lf 109964048269376) (lf 1695919) (lf 1695919)) (lf 4094058539) (lf 15101321423) (lf 141304224686305)) (node (lf 4093878299) (lf 15235326147) (lf 130857454583974) (lf 3424567)) (node (lf 125906229469349) (lf 5167996997) (lf 139104127590573) (lf 3416479)) (node (lf 11879702699) (lf 14564352199) (lf 15168323762) (lf 17046683655))))) (node (node (node (node (node (lf 1204357) (lf 442385) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 122060287918230) (lf 8121147481)) (node (node (lf 663569) (lf 128655746220096) (lf 663569) (lf 663569)) (lf 11585104751532353863706) (lf 14967070927) (lf 141303956119745)) (node (lf 10805813403) (lf 46734143692867) (lf 15638241449) (lf 3506491)) (node (lf 1368103) (lf 7315628109) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 1220741) (lf 16107315312) (lf 1220741) (lf 1220741)) (lf 132503030833321) (lf 1794139) (lf 8255266907)) (node (node (lf 7748434236364146507923) (lf 15301640276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139101174472877) (lf 9445746397716005126304) (lf 3482023)) (node (lf 6375858207) (lf 1026932878649892996) (lf 61030211084331) (lf 3391829)) (node (lf 128104984289445) (lf 14027448519) (lf 16175194287) (lf 12885426181))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 33538661834773) (lf 51133398294605) (lf 2089087)) (node (node (lf 1302679) (lf 16644833400) (lf 1302679) (lf 1302679)) (lf 8523341871) (lf 15772442819) (lf 3326223)) (node (lf 123708011454621) (lf 128107668906181) (lf 59930565189709) (lf 3506533)) (node (lf 128654404575394) (lf 132505178595529) (lf 141303419363565) (lf 16912523388))) (node (node (node (lf 253959) (lf 12885426230) (lf 253959) (lf 253959)) (lf 3691421737) (lf 1135028616763637916) (lf 141304359002337)) (node (node (lf 6107127827) (lf 139654620758136) (lf 6107127827) (lf 6107127827)) (lf 869299194305052832) (lf 1062977070777794724) (lf 3309863)) (node (lf 55528357437477) (lf 120410282221763) (lf 139104127639781) (lf 3539315)) (node (lf 15906250925) (lf 1728707) (lf 974947) (lf 1835015)))) (node (node (node (node (lf 1335431) (lf 13422362641) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 1777753) (lf 17181909224)) (node (node (lf 1712273) (lf 139650862661696) (lf 1712273) (lf 1712273)) (lf 4362575901) (lf 140202699612319) (lf 9482770506747171569856)) (node (lf 10805813397) (lf 55530505183301) (lf 16712016073) (lf 3547567)) (node (lf 11745435815) (lf 15906480331) (lf 62129856929871) (lf 3473791))) (node (node (node (lf 188423) (lf 16912621692) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 104576584825608357357961290) (lf 68726792364093)) (node (node (lf 46732801187861) (lf 16912449620) (lf 46732801187861) (lf 46732801187861)) (lf 1135012671898615964) (lf 7181475939) (lf 3227913)) (node (lf 12819095707) (lf 13893181639) (lf 109412288176133265261609034) (lf 3359067)) (node (lf 1044928033423917192) (lf 14966972619) (lf 16040943823) (lf 688133))) (node (node (node (lf 1417361) (lf 12080037940) (lf 1417361) (lf 1417361)) (lf 103915996995749) (lf 68725718556749) (lf 14093884496544902398014)) (node (node (lf 14563942549) (lf 131956697071716) (lf 14563942549) (lf 14563942549)) (lf 140200686117039) (lf 59930162520101) (lf 3195157)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 68727060930661) (lf 3342701)) (node (lf 7315234859) (lf 132506252353741) (lf 132507057856721) (lf 11275395112))) (node (node (node (lf 1433745) (lf 1835062) (lf 1433745) (lf 1433745)) (lf 8120623145) (lf 69825364451359) (lf 141304358969537)) (node (lf 120407194820755) (lf 1153027620231053472) (lf 15637995687) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 129206509461699) (lf 139104127639725) (lf 3424633)) (node (lf 8707709976289488486564) (lf 51132995624981) (lf 1007699) (lf 15704580202)))) (node (node (node (node (lf 1597603) (lf 14630920282) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 1843417) (lf 140754200363224)) (node (node (lf 5570256915) (lf 125357748158536) (lf 5570256915) (lf 5570256915)) (lf 8389107757) (lf 123710025212121) (lf 3162371)) (node (lf 14832345237) (lf 112713432342723) (lf 132506789388457) (lf 3408201)) (node (lf 2751782949) (lf 14832738501) (lf 69826438324303) (lf 1089553))) (node (node (node (lf 1237127) (lf 11274731560) (lf 1237127) (lf 1237127)) (lf 434227) (lf 122610379350219) (lf 14020088513050138345532)) (node (node (lf 12147925139) (lf 128657491050586) (lf 12147925139) (lf 12147925139)) (lf 4362592287) (lf 7181459491) (lf 3260685)) (node (lf 14966841503) (lf 1695943) (lf 1071986469458690218) (lf 3277151)) (node (lf 7181017131) (lf 16040845519) (lf 17114718415) (lf 15301640197))) (node (node (node (lf 1679493) (lf 119858847760436) (lf 1679493) (lf 1679493)) (lf 103366241173668) (lf 123709890977997) (lf 141304358756543)) (node (node (lf 118757323341960) (lf 131957099724906) (lf 118757323341960) (lf 118757323341960)) (lf 139650863194270) (lf 1603340847750348836) (lf 3162395)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 68727060930605) (lf 3441009)) (node (lf 7315234853) (lf 8855446076609906966672) (lf 141303419314353) (lf 1105974))) (node (node (node (lf 1695879) (lf 16643981366) (lf 1695879) (lf 1695879)) (lf 8120705065) (lf 123710025195727) (lf 141304224751857)) (node (lf 119857371898002) (lf 6644392003) (lf 130857454813382) (lf 3424565)) (node (lf 125906229436579) (lf 1053955576194228418) (lf 139104396091597) (lf 3219847)) (node (lf 4228243499) (lf 12544182333624451366932) (lf 1859795) (lf 16644104312)))) (node (node (node (node (lf 172037) (lf 15302008932) (lf 172037) (lf 172037)) (lf 106114751783081) (lf 136904298930377) (lf 1024123)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 68723570810909) (lf 141302345474265) (lf 3227907)) (node (lf 2214846491) (lf 918844288368394372) (lf 132506789159081) (lf 3342667)) (node (lf 128104447402149) (lf 6376005711) (lf 132507192090831) (lf 12080021509))) (node (node (node (lf 9740061023700435124228) (lf 119858042454056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148170915) (lf 999920078253801626) (lf 140754468831420)) (node (node (lf 30238650327059) (lf 139652607492186) (lf 30238650327059) (lf 30238650327059)) (lf 69823350956063) (lf 15369789603) (lf 3211535)) (node (lf 15100813471) (lf 12101460473106039078920) (lf 1941613) (lf 3375461)) (node (lf 129204361732267) (lf 62127843418185) (lf 1657386792662171728) (lf 16107217008))) (node (node (node (lf 918828892453732484) (lf 131953475846196) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 1946378259) (lf 136355548954736) (lf 1946378259) (lf 1946378259)) (lf 141300197744829) (lf 1062977070778040516) (lf 3178789)) (node (lf 12013854883) (lf 12175256455500821782594) (lf 132507057873125) (lf 3391859)) (node (lf 12684992683) (lf 5704933395) (lf 9445818464107209818288) (lf 688135))) (node (node (node (lf 927837191354318982) (lf 12885590080) (lf 927837191354318982) (lf 927837191354318982)) (lf 11585104751533025017898) (lf 17114603743) (lf 141304224686273)) (node (lf 6241361947) (lf 13624729795) (lf 130857051930790) (lf 3277113)) (node (lf 125906229502117) (lf 6241755211) (lf 9298240007368016167116) (lf 3441021)) (node (lf 11879702695) (lf 14967054535) (lf 8523817079) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256c3aa45758aea261a2bfc57f00ba160251dc61b124d28e611d82c5050128de482864d146b0ae443342d780b601642c142d585ae01e416a4a0994122412519c46108c6017a518c291110d24ae495802b09c528be1ca83d28ebf1d7c2fa4a2d8622224a515c17309c125461f98951067925ce01c8972945304cc20646bd8eea1af250ac2fb06ed2806331865891d7186c2a286309047186431847438a9e0c44318872992f60fca028c7710e51013e3b88742809b208c415841d092e2854411882b07ca1014203808b0112013c02687990f9601443098a010146036c05d823f11d6006417f8442927f19bc3084823927e208c24b808f011601340288469082e12a2411c8091046209c026805104da11a4344880c927f208c413808d011620241368269101a201433f893e93bb18843264823942a208c22c881a91f70294078482390460134028841708d1208e47d882f142a0f9424b84451012180420283331022208c30484111029208e1f28405066a1db43be877b141e208c26089dd13aa20124eec7990f9627742fe48fb901223ec046808b00de01b41368269101a201415282d905cd23ee40488fb04da203247dc66911f5288e2d68658942b125c047808b009a014450a846508ce12a451189e58d022792513c665142528960c684f893cb279441547598eb61d62511c6790951288625c84de943f104450ec60913320fca50ac4171429286e25c817d0a0e138a50cc2b90c9927ee28384de91f723ec4fd88048d831b04035476f8ede182250bca0f12ba182250ac04d00a21192509c5a30cb128462c585de941f186c2a18630941b247c2984a0b8c3e18d24eac61f13a9259630f8964941316fc3c3c7870f121d4a503c9910c6928163018808940712e42fe4a0189d217f24ffc305069d125e24b881a93fb142430749f58c4a192a4f7c62113dd106620c8612892f125c24c89f50c2220aa37ec7710df927d64fa88fb100927d624c89f5101227ee046808b04da24fc40649f981520fe24fbc2b90c9d27d6028804d08d211d423349f3842e17024f8c31107e527be2c6864a93db0fb407849a5934a134a4f5c4590c8127a625784d28e1b199431f46ab8d561c324f3c97b0c6d23e647c874293cb20344f1c26d1011278618784d093bf186c2a2863293bb08fc120801893b712bc2a3831309a12766257854109a11a6e3bb869a8d7f1afc03549d78a82274a358c6b1009523ee13488088edf23ec3b749d5852a18d24e9c31109a11cae14a86328d331cac26846978d321a5a4e8c4d111f61d0a4e7c1b7037610c421780e301ce0d741ad890a8e371dd438d49cd85f60e2c19246ad8c3218d43bc86ad0f0e24124bfc3cf12fd1cb6154872c9397064427d49c987ca119a4e3c5a7032213e24e1c9c3138b11842bd863c938715f431e863f08c61cb248cc91906e9270632c865d05a224724cdc337133526fe1cd805f08c6161a4dec397063d26ee00b833509ee13ec2d3819293730e5c19249b78b4e17824dac4b909c526ce4d985790aee244402f82a90c8126ce31e863f054e244622f891093630b3c2d5865e935f108425449ad854a09624d5c33109ed26a62ff8608934f142c27c496f82260e6c4b749a5922e18224d1c18b035d26863b68608933f1e3435286088e331d6c38c499d865e102a4cdc5a509ed2666393876c932f130427b4995883a18424c9c631132325343bc498f883a184a1d0c39f07411b1e162864e8d4701ac35186c6931b0a54140497187ca25c24c5c23f098a17f24c4c3590865261e2b9805e930b0a943204983929a1cfa4c0c5110c2525fe2b985e292fb15dc4b7497b91f21ca24bcc49112ef16dc32c4975866613da4b9c20b00fd0e861d0864a8deb1df437a497188ea101a3a0c77d0e8125be2bc805e92db0ccc204496b8666102a352c6a50edd1b5e3ba86d692d3193c1d1864c92cf08ac1774965852218d24b1c475087915f62be805e92c31444307495f8b46196a4aec76d12b71df43bd4959882a1836343860c9287008c00f894292af140c3094955891610324a9c22b05e11cb6153805e8d531aa439647458cf21842395c3f70e8a1d6c39549518e2e1c9e3be8726929f19343b5894d8f121e1a4a5c54f0f6d1d5e3b787710ead2526244840c8e031ab438049478a0618324a2c33309f51c563b4871492870f6c1fb49418cea104c23f84a8927f0a94178493d882a142449dc6830c1924e6152863e926f0ccc287841909f617dc2044935872e017a499c31109a924c6336892f8846184248cc38d123124b627184e1073215d402f492b89c613841cc831e923b0ed448e49298b720ed403f4927895e150429849258b3614f2491c5ff0c99248625785450a5d247e3bc87498f121d2248ec20f00fd246e335865892330e3c31e49178e821df43b648ff91fe001248ac0a907e9244e3b984d10d4f1a9c3a2491188ba017a487c5370a7a07b41c7805e8d7f1afc359c04b0d3b1a7435946978d2e0012486c4c706e614ea485c00500961a5c3ba86b08df31e2437c49098ade15b402f490786e2123421d49058c060b14326490386661012480c311112923fe035869b0eee1afa47ec6bf00d523ee31888f98d4a1dfa47bc18d09f523d6139886691e7219c478c277106d23be476886704e6213a476c26904da2142475c027013a0424078806d00bd) (ReplayFast.packedGroup 6 0x15f224bcaab0116023c24b84aa95b729d454482a714652aae045808f09510a4e11b829315552b6622383f29207104c4814ad7959a216256ac41d12ad2b4e14b85578aae18ca568c26710f52b3e1ed83f28dbb12e427240838dba020a566cacd10811e5629b85030f29146636d86ef0976243429d836b0a32058c12680ad07de03a43648069155b05545564acd84ce21ba28cc4e109ca146418f47ad858a21aa087c0d701b2043c0a54425884a1eb2565c27111192b261628878946f189451b4ac7875a0dda560cac108752b1636880b28f2b1e542704ac391b212bc4684ac18262110236ec6b70db90ca60018328957f12e42828974957b159c3214a9b95322a6a55dc4c10ace139255cc1b50a6d2ade14b8633039e09fa402c805001a0044007875c88a7114c35087348e7b003c39e4ab5801e1d92559c2c5106d2ac647c8632955f0b1443b4aad8a5606f2555c0af04990f7e1ef80ad07e92aa642e858d10bd2a9e2858974954b0ccc27f473b896612c434d44718d461cec2384aa3918a163446143dd87ba0f7c34d4aa1866a24aa54fc15d03892a7644782b510f52a6e51a88489533099c13a887692db106c4b64a978622135a466c8cf0b1a233254ac8870b1a2222549c3dd096a1b22548c011001a00e2547c4b90a021382546c33509fd2a2e0b484d69513242431f4a878666142c542c59b09ed2a0e2c683c0928f10744a34a8187ba0f7c34b4a7f8a06221253eca3510c129ee1f1869e94f30e9c1e94a7785920b1c35f490b81ce242a40bc817002200340078738938f08dc39847498e1e1d244e3853094eb18f432082a9121129ce36387310f1528d651a826f04ea213a51ac83504d220da3f7c6250fdd06fe0df8538945f12442498010939f0ea41d9835486031fdc1808408939725744ef49c390e6151443849bb8c1217fc300887a91af082410681608fff064427f43af80fa0ebc3fdc53d03c207123fbc03b006e10223f9c2b9058a219a3f7c64f0d8e28d23f2c7e511ba151446a47ed8d8e21d44f788728fd304c407847e591ba23543f0c4af09a11f2e3e588d70a8a233a363c6030d8d1f76014802704b51f6626487d7847e17f23e9c4c309ed1f3e12c825f047e060a021c08900851f2e2a1854f1199076e0ed85368f8f016c07847bf8052009c12f47bb807600e427f479582b21e523d9c25b04b207a40c147ad8a1e184a3ccc5190c25078629a81e10a791e560ee81808f131a044e1477d898626ea00cc7bf00311dde3d887768eeb1ea43ba47718f4a1dc23b4c7c70ed11d9e3da87668ecb1f0c3b247638f921d8a3b0c7bb0ec11d7e3d6875e8ebb1e843ae47518f721d4239ec79d0e791ce63d9873880ff1e6403f470b8f321c2a01ac025006902060148a2e80870094021401d810200b400e407f8f2a01fa008c01100fd003e007807e801b003403f40198fe600623bbc7e100311dd63ec80188ee31f5c00c47698ff600623b3c7e900311d963fb80188ec71ffc00c47618fde00623afc7dd00311d763e980188ea31fb400c473d8f9e006239cc7e500311c2e3e5801880eb01d400c407380e6006201dc03b003100e601c8018806b00d400c407780ee006201bc0370031012e385804a80d71ce403540058e72001235bc7510d6d1a863a886a08d3f1da434f46e38ed21b8a36ac7690da91b463b486d08d5f1da4357471d8eee1c72375c7770dd51b863bb86e08d9f1ddc36746e98eea1ba2364c7710d911cc63be875e8e5f1df439847038efa1c0a362c7890d891c3e3c4872e81331c3c04c47098e1e1c2235dc73d0d751cce39e87328beb1d9c2fa46cb8eca17d2364c7610be91b163ae85f48d871d8c2fa40998d96026235dc6c9013101ae362806a8d6f1b0c035404b8d76012a35ac6b500951a8635b804a800b1a84002469f8d3e00124e3c629139d26ee00889ba92df022c4b749c1807627024d9c67f136526c633989b0925313144e34925898a272a482c03b1251086e26089248277021410d4083810604ea059c01f01650f0631289048433021410c416d804205b20b7c02102dd030601780c0831300c40c4432980660ca218ac023062900fe04383c0803b007401f40b1803e02c2525c6191245248630d89208833146420c4a2f83ba292a4dec08f145d26e601589bc87af00ac4dc432380560c8a021c03500850f4e04783d287ab023c1eb422f811e0f5205dc02701750236046822e845b0234116491d807624720c9c03903250c7e015831e84630234118414b8116052a192c02b06490c860158320864f00ac1934185805206120c1c029030506060148180942b0e2c50a49cd80562732538c04101b129be1b8843a94db0cdc27f4a6b82860bc2534c3b707521782533c5db0756178a532c371098216bc29a4a63898213fa3adc3e508091d363ad874c94c3010406d46f78ee21bda3a5c77d0e951dee3bd876c94bf0f3c253496f8c7e25bc3204a5d8ac6159402f4a5b866e0ee235ec6bd00d5296623f865c8d73012c39c86b894af045c2514a558c36294e2a18632930f261c2df4a5193de26445074a4f8c3218ca34dc69b00091a7610c804b0d3a1bca388c7690e2129361998996949705640c24a49808203423c3c7870b811dee3be877b0c65291e1958404948b12243304a4387ca17f2520c2890c6528fe2a78632947b17044c3c6330b03)) (q (ReplayFast.packedGroup 6 0x26fa4bec00712f91e2600387888e5b001c39649b3800e26ca488c007122124b6003892c80bf001c02f490f800e243a484c00712112b7e56f8772964b042c07847678b1613fa118c2310d021d9a590c5f708191eee00387ba963f07740e24b19800e2c62385c007007200ec03a80770b7613fa118c00716422c7c15280750e16261431f823103ce0e6c046805f0b06045c591c17d04bd2c861528641000e0a94178870b16422a2458f863f0afa0e6c2c181eb04ae097c2fd80cf0fed2c8615282f1054a044c3204b1f8e1619fc1528b1f045608a431f800712fa15c43e781170c812c7e003867f054a25bc1784127873e049a58dc4c10b5a13fa58bc0b904b108c611887650ee22c5c13687749633162c3dd4231962e1dd400385610ade01d416d82310e16242415685670172001c01c80350f9e14440d84b178e161d9c53ac00714e92c46333863c94eb1a0453a499993320fda30ac51d0c2928ee2d6865a9433199432d45c98b92129a509c49f08791f760a082ee8baf0bac17385d70d151f2618484b109a91f0e1e485d88f7f11fc3388a228f73274c2f686328f6b199432e467b8cf626523d8c43b076e14d23d4c41712e10a6e10b829b14791e9630f86328f3b0c444e985f107ed001e003879c8f2f112430e86348f2b0f6c22483f48ebb1b8c0b745978b1a2772003c0070f5209943d245578c9e25a423840278b1a28ea012c5970d79002e14e8556800f1e94003800b0f39006e22786308017009c01282690f8600262118794800f1e940058009000e006c3ae8acd0f2e1f0c3d0c41d13011e763d0801b80361f723cbc01b04d21f743d0401b80160024003801b0ee11e4e4a683c08e73199c32c46778c4a193a00dc01b0016002400386770eca1ce413487750f422c443df401b80160024003801b0ed117560c7821f0421006e30f87b500361e4c3b6895b0baa18ca3c9c0090016001c3b880090016001c39c87750cee1d9401380250c02182420787948ec31a04320402b8c3e18c2014c417080d006e0058009000e006c00c85f9005600a458b401b80361ed43448a128e73002c00480070cee1d9413687708bab0a2414a87bf0f4113363b5894d00ff189450c405592b618c43938731099a0fca029c14905dd006e0058009000e19dc3b2805500361d7413a879d0a1a0094014805280af04cc06840558012001c005801b0eba1ea433b82730ec9006e509800b0012001c00d877680a708ac0d9401b8016002400386770eca1e94300807f0f922c6431287bf054a1da41448b1b0f621e2c4b486c7124608cc3cb879300a6015c00d844508ce18d421387790e0228e413f812303f211c200dc00b0012001c33b87650f4a180403f87c9163218943df82a50ed20a2458d87b10f1625a43638923046617ec2fc87970f2600ac00d802900aa18d43bc8701147209fc06e812303f210f447e873901ce0f6c362873b0a5a1ee43b0855f09c9015658c807f0f92002c00480070cee1d9431287bf054a1da43d2828916361ec43c589230b1617ec2fc805500a6015c22487b50e7210f421d80f100f601e40a0812f06ee071417784a70baa14da3d8c00b0012001c31285fb12b61c0c31a8a39088a037421e87b108921ce258dc6250016002400387a50f7e0a242358a13054a1da4363878b12b618d43d884490f6a11d439c4a138016002400386770eca2c6c3d2407f8016002400386770eca1e945098491092601fc2d5865b059e2c6e13687a896332c843d2467796321e843df8b1b0cee2c7a590c2b3058a1f2432d865d0b5616a4249807e8cef015402986770d0a0aba58fc9fd1637001c004800b16361dd456d87b496370b6c58f879d0a222c6a58fc26b0f492c7625884b30d2d2c6e02a8025005206bc0d981ff046127062fd847f13812c664c787a504ce14443ce4b178a7e153c27287b8962b1b143bc47fb8b5e1fea589c12f05a52c460048007054a090a4f4c16b13d12c3e2b5856900bd2c3602d80590b0d2c2e15582ad00bd24d631f863d05560ab449a4b0982fa1382583c4af0b1a13444f987410ea91b0e36184d0960b206c007800d0ecd2c0e25982390d912a162608a8496030a742ad863295ff12cc11c8730938327042024afd8cea296257dc4c3098a1d82093c12711f92be628d804106a51fee2fc87fa95ef003c008803695eb166c27c4af38a161762559c46d0c952a6e1e784aa8f2b052406d451995ae2a6c54c88471566146451a8415109114663e6879b10020a543128237107a28d442485190c9e2b7432689690b16163442287950efe1de437b870104fe0a0409186b700d623f436d86ef15e2093414980ad01d20f6c364873b12ae210a3cac4c1052a1894319853f0a9e1e5442145198f36200414a82370f1a1e2c37b895b0e0627543198ad304fe0a04224844f08a214fc2a78543036a20fc35086b9108614644224af182a2072c0de4aef82a605ba54ccad7153209c41338adb10cd29de225844d14ed2bb63bc870f085d2b2e384878495372b5c54d8acb15d6212a365c6a90d952b961d2822e86430d0417c832095972a6c56b8ae515962bae20a874495d3118c3204ae7894a12ac1d4822e95cb2a6c56d8ad695c71a1c3084adb8d0e24ba53aca7508c62b6a570c9d91307260c4f746c38d4e1b0a56fc7590b7d2b7631282c715571654326457d8af6) (q (ReplayFast.packedGroup 6 0x8842ee4bc382920352012c59900492f06168865a977f210c1378870977b22145ddc26d10e12ee62248432976f0a8c150805e976b17dc29e81e113412ece3338a5894ef039c39d49ff82e2095a2bbc6410c7a15dc585427d8f1a1e2c3a586c904fa14c2036c5ff0c561db43b5895b129a2b740368a770b2611b44ff4a778592278c3158a770d7a2cf2036c76b129a2b743b6895b13c618ac327896908de1af447e806d16792ec60e1800e920b14144824a0d895e277c2a28a0c975f096c51a4b458bee240a026c04d168929ee0268a7a967f013459f4b41809a2d0253ac04d14e9001e0268006961701345854af7809a2bda2bec04d0af92c3e0268b0e9513013454449c1809a2702007c04d001d0036026800c802301340084575809a15d2519c04d146529760268a5c937f01344df497d809a25f23c4c04d0f111cb6026872c936701344d94911809a2442496c04d12592476026891c80bf013402f490f809a243a484c04d12112eb60268827001a0044007803b09f92d362578b4c975707a40c24ab5809a004455a4a2f809a28bc2498491001928be02684930922003c5178764975301340be8b0909c60e6459f4ba7882218225d2c4a509520e4c1174ba383da07ac12f47cf81721f3a5d0c04d121214da2e4c41b0809171e2e385c88e7b0134008873c8b0316042df4b9f87622e761f28443101a10ec5cdc10d16b52e662fc84fb0fa61946106819285770aec32841c58a7614d410481c4972b14d45ca8538972f13042d68534972b13245c9c20703892e4631588b8966f013459b863c8c2b1a1430a4b8f875a0bfc1ba40df809a0dac02f845b01d610f204cc6b30d3602ac06f8098928b144c4a24b8d8b7219825adc12d16b5174e25285d309452e2e28084f8971311244114b878a26273a55bc51f156d2d1e3448b46970b05242544b838dd21ac2402c2d1059e20125c0c22905e12dfe09b84a68437268410d4b7d858a08ec1314b7b818601ca5bcc5e70bca27425bbc5a312352dd603f899107452dce3bf804f09a12dc60c681ae96df10542024b6d876620aa5b5c3a313cb26444f24b698476213a5b3c38d06ed2c5658a863096cb09945b1c271106d2d8609982d296bf110c21d810d01e12d7602c846896b702840784afb809a197457d865896a701340068af696a3229422488b2969f031c2034b43892216cc32c4b358b6a196a58fc04d001e00440068768960f0d4c1aa839106492bee099891c95a701040d94ab7808206c2556c20d104f01344134a99832a2a6254fc541160d27a62a489e89523153c51e4519848a146251cc61f156d1fb631287ec922f104448b49ff8bfe192a4fbc4af1685279631289f693c7187c56943af876e0eba180c5f706011cae30f872a93af12bc4eb49ab8b4e2cd2093c087024d1ffe26287fe8d8f189436349a78c4a28e24d2c1cf155926861028a9e92e7056458f494989822bea3bac04d001e00340088774920b26ac4174833809a16dc482882b09f520be026800d0022003c3dd482b809a25ca413c00f1521207e0ab84fa903705f412b481582b2060a408c0a904bd20361f2894889a719a44c2414f8966053c2694497895e15044d2408f8b46269a026c04d1035022e503864c8113055c0c140718aa61ac2037c1b30362055c0c2406d889a112c359404d902a0224047808b00de01b403883db009a205c20b8b4e8113105c40889e3101a2d4c41989e5105e022c044806f00da01c424b8687105601345a888170892207c1fa80a901b5207e2ff8727134120464f1880d13ca20bc5a988330c32023c045806f00da01c420784970d0e20ac2ff804d0822128c5a8881108d6205c22483db13fe1c94028894d0efe192c413858b157e207a4ffc08f0116022406d80d90152100c4ff83f896b3114431a4a05889e0c341f949e3940a278c4154a0596a620cc15c8b5310662814045842313ca20bc5a98833009a023c251846b0c32193c3c5895b16b102ee04d80ba96b3022c026808f0846128c4f2882f00de01b40388475102e2d5e224896496a7105c047808b009a11fc2514b4b8b2a0b2c525476f8a9e1dba413c9e5105e1864026808b00de01b40388413164e2d4441388170a9e2d2a1d1c61f052218ca1cfc39f074616fa4f2cb530cf227925aac37308752d4e20b849696a3023c0458b4f88ea128a48bc31109ab182448b84d4969b15142694ae18bfe2b824e8c54f13a12d2e224863096930bf41924b478456176a594c50716512d1615489089687150429749f18bde10444f84b3f84b6095c08a8b3e968308fc25f825b04ae1384271811507322cfe0f6805e83eb07d45554b3d8c6218d42aa82990d611e4639987909677083c16c807b0b752ce625f84e494f70e6c08c805e87c30f8453d4b3792120ab43204b358a1a2cce0c784f893c315644f04b3189262cbe168865c965b19a4595c5b90e930b3c32d46278c4e1d22404c809001e00340088770965314342c4479d88221e72593c3d10d1212aa011c0230042135a49ac04b0e9e1572003c00712692c2e0038b0a95ef001c57b457d800e15f2587c007161d2a260038a889523001c5484075800e01d2039c00700e500de003803680ef001c03b4039800e00e23fbc0070fed00ee003803a8603001c180496f800e25ba2bac0070ae928ce0038a3294bb001c52e49bf800e) (ReplayFast.packedGroup 6 0x301460c8c258a0e11d456b4c1982c2042460d8c1905b2082c1078c24984f097c04e8440984b137426c84ff17be090405b825a980b306416c8c0509b20292611c10b17f2239a610c5bb105d307e474851910c52aa6554886487170e2c17d831e983b239c28c8860983704240b084d907ca12240524c1980f628545f7428b846e0a2c1404c1780fa0b4a052c5fd087a10ec0528a1505f601da60ac5e70c0613444384c1389ae23025d6c487175a2d4c20443d3868a0e441e948f5801a0062476c8ed10ee099444548ed91da23d2608c87f17e709b4435410982c204244e68bef17e61f1c607848708752fce4e68bf2981f0fac1f680768f8f004400687c70649303624380109817189431488dc82130584605409d813a0422605cc0500f2082c10789cd08822ffc1a389cd08822ff420480a1006e0bf427f4c098c3e18a446d4be5846e2f92603c0a10212036a602c3eb07da01d2601c7cb0c65300644c841111511f963f288e897ff0c8c19380150f8d2ff61a082f906452fde3e58bf711a52fee43d826910c92fe6085860310ed2fde46d854111c12fc6447826d10f52df646f88d11092236454f888a96ab2d545be4bc1909a09dc4474161978205842828bf097eb083c103853697e32f040b08341139a2fbc5f84bf387ca11025becb7d11d12fc6007820f0ffd058600b8323063e12fc26e805b071605845f7c137025e10fa0b0c013001e20ac0788207088217ec0b04bed80f601f416c4109821203c25f4c8d317d223824c6c23713192fa64ec88da9783005c5e08be906c6141418f4999933218225f4c07d00f62fa416c4beb868e0d042024be9891a0f9421d4bc180fa01ec4e68013002e0c9402d80f105b2123421f4b7d8c32188446d4b558c32186c46e499f933e193a26ac4af09a92c6647088e911ca236c57088d2962f2184476884e92932c642c6894895d3180c5be4a9b80b6017415849af8d122e12482c47511951e261f58b5485830b0416188fc8ec71a0457487888e73120423e8605801e1d8a300c689153517fe115850d036115e615585790c7d17a613488e68217180408545e580be2edc58b43ff82e22dc21dcc3d1135d0a6e2d68660821717fc43d86050536042c435429b8922124c404410b8bfe21ec08588750c0a17a42f283b906660cdc19a88691012104414d82d10256219c43783ff07d20f941fe8bdf10da2e94333887908921d0c5f4887087ff21bc1ff802889d717f411f824100750a6e2ff887b1782042c43a873910f20ffc1dc833310d2104419a85ff10f617a42f2886710de105c4b8840710da17dc1f4866108922f7c2c585ad09d61d0c43988710a862f9c495883702ee0a6c42747398bfe21ec5d9886e87ff18141dc8337018e20221dcc5ff10f60ee439c8405081617dc2fd83e707d200dc06389050cb213fc330818d07fd2f762fc825a975f12e40c68bdc95ef12e427b84ff0a0e064a39cc41710dd0ffe16f815704ae28d21dcc86f082e2fac1ff886f0bfe21ec3028405081617ec1f380370e72031c57b8905077213fc065804102ae2eba39ccbeb006e21a439c887117ce23ca39cc60110d610445f585ff10f621bc23f88670bd20c4439c87470d520fdc054827304ee213c41b8417080a17ec1f3825b02e21dc239cc5ff0c0221ec23f810b10ea179c4eb89d310e6153c2d6873910f12fae2ff860110f621bc23f83e917892fa64788be78972141c5e6c1731255195e120823f17bd181e0bc825e8c0b18044378601021621d45e688670bfe21ec2dc8657031e181c4348bc910e218142f38bb310f2153c1d1877f009e1ca42684bcd8c0217fc43d860517832bf443746578c0221bc30088370c0a17fc43d85b908fe197c33a827710cd18162ff860110f60b3c43388f10c0217fc43d85b91782195c10582cf179221c430288790e7221ba5e2c0c508191816300810b10ea219c30285e70c5a1a542a783a30efe013c2688bcd178a21a25e6cb4512892f2625c850709f12f1630087289217038c4854bc18c0217fc43d85b910de11fc32c4729862221aa303c3331789042e2ff860110f6168c08588670ce625e432d8bc1059e2022279c20b03250ffe26284c30ee1052e27f8bc71019042e16d85ff0c0221ec2d1827304ee213c41b850d09e613e427e85f70bf213145ef80b7018a029c12d825902f2042c0a58a27055d052e23f849307fe052c06a44f38c0209dc41b8273109e17fc43d818f031a181c2fb85f9098613cc3b880b7018a029c20681311799181e3008277106e06340c7850d04e6213c3038be710e217fc43d85a30bd22a9c27b8869175a2f7c24980c707d202dc1208a27080e029c43c8291082e03bc4358b5117920c443944be78c0217fc43d85a30972140427c84f7066a09cc13b884f106e2ea40c682410ee12f9614a872b17c72b2c1404a198b5628625f0c21f03552f7e19a803a951b2f1c546803697bb141c27d4bdb8402177a3b1c00d00221d8a5ecc337001e2eb25ebc5b10b5e2d4a5eac5a50b4e2d4a2ecc5e10bb2079c1164bd38dc61ad25e8c5a30ce6197a5e7c37303892eb619a8337001a00ea590cbad105e13a45904bcd8922209a5e5c2af00b6044408c822f09452f262f28b510c692f1e26284c3006d078e0f1808c978b144c27e49058b6e16e45a943b9920a0f141dc89cd069d037e23d80de8443)))) (q (q (ReplayFast.packedGroup 6 0x2ad65858642953b0e1c2684a53853e2d6240ac1dd102910d634483b982920ee213ec78b04fa10d2520c32b0075264e03f887e93070294304490598ba231a42ac3c110e9214e3a6878e8fe7114422786b08fdb110c0868b0e8fd302e412f47e590a609a443447b190aa09a4435469381da10f22efc295046e09fa2d4c86909bb104443544d98b52177a234c9930c9910de1958302886b256c52942e589420b942514321801a2ad217dc4571849041e20b89ae81e301745ae40a598962292003c007020e0e5c21a8321014a00541f582fb01e110d62828007020e0e5c1c5831f002a0fac17c80f1888604345ad895501e10d1e3f98a9c8647010c06842ed80763062121c5030a1e0c9a003c0070a1e001c08383970a060c9a116c2e501b5001e1168489020e0c8c48880a50d1e0bb422c843508d60e5c18280070486239c6118982848711ac48288c1118a2b84461400785fa0be400b801509ba13641a08243000e2c2c5f786928683082410284fe864708b4083846b072e1114182847508d2045c08c82ed09122d541918bf716922c643f2810b0c621de44a68aa30c950c8e26e850704be2b5a176c107072e14042858326845b029417e8107086e30fc3474107814a00541f582fb05f2041c1168323087e140c28782ed17fd0c8e244834708d6029417d82fd0f62041c00b84750a06143c182832700b60c94288805d0306302446588c917ee0c8c12b82891482300c3f6877f009e3052191cbf706820c8a347c487091600422ebc47708f600421e9c50f00850d1e2848107814a041c17d83eb08750d1620b840485db314c4aa4107814a0bec1f58015020e08b62208ac1164a190a084c26f10d5041e24480a505f60fac22080150fd2041c02d82fd0f622b042358109060a316411682ed0d1a0c9c1a383450956144c5e083d302162df21e9c983108209dc44142ed802a1fa40838b2508ea175a116c109014a0fac17d8ac105fa110400a8b250fd2041c176805905f2143423a868f045a01f42d383d318a90bb62eb868908ee0bb4111801098b3005417d83eb08822b0459284dd0632141c62e8c5898ab177c0ff84fe9307236446888df0a82236446888df13061f82625c4111129304e479826d04de20e2116c011045a0ea41db85de8f630fac56087b1187e004226cc4d90bf9303e4f7858d0f0d2fae0c8800e95a322142a2888686832b443018c1510f20d044274a418f1a1e2c027895b1826058c520825695a31fb462a878d009e1f8428c885a864721345688864814b2fac052850f06452fae28180a4864b17ec2208ac111f502960528c0f064927964f289648ecb09043b240a5864a2fac052863d0c8614042838c5f18961a4a62fc3250a0a0e2c62ec3e508ea10ea625c2a515ad17a62f4887a814b0c9428080a494cb0ae443e40a5989629945f580a50649309e5f888e6814b141426e84d90a0e308c62e88cb15ae0e2c1f280a508d61fb43c6878b0d4a256c4638c09119218244208c01184e09bc1448a5310e902961c583e5087e029404e825a98bb0c7c02d838b08ea10fc04e88fb04b6301262dc5430b8131661c58c2715ad029611f80a497832f044734c578a32217a62ac51910b90286050803692ab0f944aa4c53826a314a625ca651895314e096843e989701ec50a8c4a98a309bc3b84c4f820e23ea3d8c3710f612fbe10e81ee94cb0c9426c850514ca2fba626c1e505612fbe1c58bef18970f945604c4984fe04840744c47850a0a040fb81bc986f187c61b4c458eea09b44044beb87ca2faa5f7c38b17de30fc0074beb891210ec5f5838a98872f4c0b64c419332040c50e47ff847621da3ddc82f0ffe1eea04dc09b006d30fe29a82090a7530f61e08870987721d4134885e962f03bc03949cd8a9e1caa192c3e506490d0647c872a864b0d0419248eb82f2095a1ebc8ed162d0d062898322864b23ac2908341068e0f5c19289cd00b611045ad84089873031401b4c37852a0a1261ac4c918672ec429b4c318992070429d4c2f887630bc2204b69846e2da2617c131013923ae28583228fcb235446e88e90fca23e44754c2d90e221cc4e187e098430ae44424c1b840e08040f74b4991a223642578b4894df21c4134885a8eb712243ad47c782662d4a1d7c8730a8621d2084c1090f8e13645378bf51836005c0b083af026e00420b0c3eb02c12eb62fe87d9048201ca0b0c01506e60582537c7c718420be45d684d914dd309622d805e98431f1c2808c2d02122eb409b843509b2121c4158c21041e13fc2758c24985b12245d64c2b847e09043fb4bad8212306c00a83eb175930a641584fe983b083c32c4c1b8f8e0424607c50513712e1633a8b84981b0a54148885097fb25944424bdb841e2f6a5d6c2fb02c305842214b4991a223944e888de8f8f04241cb8b4907ae2ff43e38a6f826e3034105820f09fd1f1e084839717fa0f5c193834707d610120b0c10d025e03c2084c1090f8e13645fa816114de04dc1d7801117de0d1c09b83e5175929be08487c709b22fd40b0878917de0d1c1a08c0f14de306601b840a94df0fb4537800c981f04bc03983ed08792fbe1c58c19063d1f1e0b08109139a2fbc0df87c7181e10ec1d783b7169201745ca47c7939a1f1c0088441064a17dc60cc05d038906fe10781bf172930166118a351839042660d810902c2) (ReplayFast.packedGroup 6 0x6341da42b1913a0c44468420b914a2404460401589120ac45c685b9040e246c500865907ca00542608cad17ea14f4281860b0f320e3c2c48407087a01645ad4015856212241f280790b722e34105801500fa0ddc191c41d080d0ac64638489056216d41918a450cb2130465685cd17e90ac624482b1064616ac522820b136201f43ad86930c121db44ad8c15171721e4136888c944f232443788c3110623042a28be28d2712e45c5432389123294158c489144e0c8c2da82b1171a196410381610d2601d41f287d911dd1d6e1f2840f014a1d6c203832b06ed0c8e1f2807900fa12245c685b9041600541bb8b67101a101c04e8333081e0c8c5af4ba1911209b443a4b5f8c121db43a08c72864712e45e485fd189e0c8a478c26d10d1172619585c88dc309b4478416d8dc205b2349c3ed0d250a3614686b2802b00542618b5f09fd1a4e2608537174218ec3494b5f87d60bfc5af42b18cd22cd2088c2e905de2edc0f68111056132be44d89d3119d31ce63988a4995b01e403e829b098224721d6c3ad08852ce6425854f108d247e28284b909c50eb61d682ff16cd236e5fb895b0e9618c446d461b82ee2ce2297c61b0a5e247c6014cab90ba217c52a8862844f089c0bc81b2989b0bac62682ee990312244fe4a158972321c50a84df18de3202654c77f194f1a943044ca58b722e3432c82cf0d29236e47088db13ee234a56fc54115be1822651c13d05cd2e6e46c88d10a8a239254ec18f17910dde5cd837716ce016c5ad49fd8b6e2a72335c66b13f92d8e5b1884e9943153c4384b2f8a7e2f6a246c48d12ed123e337848f165d2cce2d88b328487321c17f8aac800f090c0034c9f8b6214f264ec03b007201d464884fd098216ea494c929001d281e30c8a070c950ece1d983b709ed090e1cc824286cf0d9c2204c9b840607fc27c48dd9162238c46e88d513ae2282104c205041213e2644cc891155326644d858d1131325e46688d489eb13d42ee491d955a20ac48e84f8992b083c2dd48538c42214a649c58d0c42150425788538a5e214c4ee4c91807200ec27d4c8f8022003c63e4c8d8986131463e4c8b8be22742106c4fb09ee08342dd4b99865a2e62644c58d11512a8e55188ca955b13ec55684f6990f0ec41d684f6876b13e41da84fa990b0e9c254451d8d06147430b4c838c32193c4c88a4e811718640454c0f8a86303a640c4e309be0e3c02f44698c3211a2271c4e303d6137a35fc7b70fd6207435f4c7f8736161263ec03b006e103263dc0c5081131e62a2885c98ef293c63ac8c30a8a23021eac35506a60e441ea4c739182231444a89d711852d9e2218b6708790bf61a982fd160d31c61cc832698df016c02c858498db139400384e08f3303c4630441f883e1e62635c61f0c4a23a2539c625047629ca3b2c17d0a36138c5a08ba906321d92634c25702fe17924dec5e1137a176a59ac2cf16692fbe4c886c68ebf0034008800f0ebd2ee61d5865882f708940bd8ad2967b108409f84a484fb150c13e49c593c62cf2417c3e718d11f3e15187ce8cfb0f6c5dc45798b5a2fbc2608a3b12f21964249882e8aef19f42bc8a330aed1d8e3408763138a1cb2417c82b09fe20bc103853d17ea0e3c5c7409987ba026213ec62904f92cf630f8b3c941318945044c69866a0d124c1c10b1305301e0968c0689ab042c26a4c4182163102590cb531641266608589988f9f01643e74a99848a2a6250fc10b143d28760858a1c93d3186c4f44be7802e2f9a506c61b14192ee630e8bb89733005c5cc4ba782162e9a5cec48917390aee30182ba892f042c24b476f82161dba48bc10b122d285e0858a16948f17ec5234b9f890a2e7a0d5c225035530de11b8c3682c305843c4498d8c3e26324ffc23f13fd270633a89c08c13042c304466d88ea19b2476c24511d91ce623f8738989f04a46274a7b83da29ea633c091188d2bee25d856709be2bec2704c65871e160a5a0c1771681318e1cb84de987f108c3094b6f82ee24aa57dc38b12e730fc4b9853a953b2a74330466d87ca10542038b6f0cda2bea30bc4230c2d1b2e36583f298c30e6c2c447d7897e1f5a61ecc3d11a9043608688fa91eb003c47a4c5f874a0e2411749ed86222282487c05b00ba0dac22b890f13d916062c086309833003460c4c5982ae00e2133c26710c12d2662e8b49173710ec5cd844298ab0b3c168832097c708ec30f829107460ad45f14c17910e09b44394a9d80f6305a1c1c38315392e7e33a8b2e9693127c4b8490f85f6037c21d47ed876a2e7a157c3730f121fb45a441df921e077c1574c53825604cc06c4bfd97fa18c431a854f05222222625c17104bd30ae11282e697cb187c5f245df8c3e177a612c4bb17ea14dc4b984e495730a4430f895b0e060e8c13f853f15712df63148b7c9833003c0088750982b23044618545181b0e8c4414bff981a1e920d4c0db0352097a5f7c4890cb1271e31289c693d71a044f54be1884202e40a28a60979f190c12c80b91211062e0c58be0948f291c6154bc18cfe1914178814312f92df611b86c493db10ec4f6843e960b004458241ab82f206aa502c9e10be228124f4c9e911f22c025aec55b052e293a5acc87d082221fa5aac07706ed2d2600b84c7179d2c963448952963305241784ae1898e0dcc0f046419616190239ec00d0e79)) (q (ReplayFast.packedGroup 6 0x3c24f8c9c803312743af8605001a003c008849f0032252401d8b53081611ac15d878d00a21fdc1f284950aba140c60c455d8022003400787f707ca205c1ec8777021e0c441f984490e8a1da224ecb53104e24da087c011081e003400783df05da00d45a98611021e127406c410f8022103c006800f07be1fdc1f282ed006a2d4c24a893f021d0f7e2078011001e003401a8b5306422c1406c814918890e16209896a85fb106c02080c7018a0bf401d4037818e03144948036860f13dc2fb8bc51919091e2018135155908e6144879683d3228c18888bd06a2187c64587428203194427d409392da2a9c0638bd480ab1a144ca400392b61c9c30e83db0f2e18c41f981d902020e1435886a100961b4c389874f060e000c058824703d208e439840038006024c02a8314860f1c9c1ed83f3070a18743978311060e15740f480b10126024439885290cf907a639383f3070a0f7c0f486968c0f21ec002886c8b97208c47c8a8a851f06e413f428d851e0a322dac867052221e22a8c9c310f113d644f831111a513c6446844910fd127e284898e891f188431188b680e3154403843cd8822329a1b6c27110990d465a888c884732c7425a855c83d32bfc11c855d096e1cc20c2cc97187903be0208489045617fc5698827027a03bc0f48c2b0836314a077c041018608ac2ff8ad3031a0f3409e848900be06141b68c59065a0c641a8848f01de0bc4099811501a1123e2e58af686db02d41b643cd80b601741e68185063a15d427a83508187106c06143ad8bf217ec1814231816e08c2061c0c30082035c53880b7027a0eb4247849f08160cac176448f875a030c4ce43ad80822e1c0618a71027a010406b80b7093e290402080c314e204f424f83ad091d127e0b8818b001d123e02080c301ae02dc180803912890eb61f38408819302e4064848c86a705c411f82a504ad0bf600b81711682268c007832f160d030e20d80410a260ffc24480c316a60cc41d6835506a6026c1d5831905fa25d2061c51300820ffc20d80c3026604f40398a61065a02e41aa8353072212365db8c2b00bd12260c7821f036111e603e8079043e06c441582e6875b0104530835506a6050c1c88377976e181c02f436d818604f4524431f8972141426f41f187560edc254415f88c22c2a0aac0c51519054e20380c71389047e395884e821b057c2fd85f9076a13e42d885331582003a06ec8b113da235200ac2b11159001600a866d002a11e408680050b660dc40aa8658800b043400a84791446001400a8675021a11e414d8b1316c20f945098970800b047c43b811f002a199c33a888b11ca043411d82b50b6a09ac42484790cc201e441581f10522187c45687f50f82148c2608cad17922fd428988d1056214fc5f1863307ca03743bf8779087a013c0288701088a135c268827f02a617c42588af107f21bbc0488004823f005423c810d023e288a0edc56503b6176a0b0c17f09c1047e086811f06e2055600a847907ca2d220a5c01111e9047e00a86710cea2e8408680150cea11e414d8161056613042d683e51206243c18f811f0296219c4358869174e1db44ad8ab907462da4479854f143621c20a5c0150cea047c23c829b02c20f944878903063e16b4136880b10fe1e9c43e823b174e1db44ad87030fe6278c374814b0a7e153c61288848297187c43f801508f20a6c0b082b30a462ffc3188445087a03740978b13050e20ac0f881bd15e22c6c0aa891701e2221208fc0150cce19d45c540fb8a0e2c22041c11f01f6020a086c01508f2052c08687ed0cb104360a5810d002a11e41f28a5909e227120a5c10d02960f9400a867508f232044e2812d0f51006e2aa801a86c7307452c43238b7219620a5c3e5002a11e421e83ad093e1012086c3e500fa005423c882f06ee1ea2078c4b909d503be09e82ee802b122400a80ef01e20a6c2d686590cde2d841f2832281e312240778b7706c6052c28184b9142a0f942fe843b0886043407783630296140c50a84b9091210ec22180f118fe03ac631805e829703bc244836d07ca0d8c2478a2701ba0eb40a5436d81de0054244836d091a19bc32a8c811641123600a848912ee2c121b6c015091219842db8b0486c703bc2448663140219742d684f101de12243318977002a2c12077c0ef118d052e063880c81df12241f28955029603bc3f6801515ee1f5c5d78a348297122407787ed0cb227f43398a45091a0f940a58371120e03c46308b94829703bc24487ed0cb227f43398955173a0db41b183e5080a106c1f2880d018a32340a58b5509ee06342904955866e03ba477c4b90a0213da246c48901de123433489fc81df122400a80ef07ca271414d84c102c20b445d688ee81df0f942448015138a323c07784b907ca0cd42758c14923709a443a48db84d221ca3adc26910f103be244875b002a0f944e284f101de246c5e88c09148a162c5af8333173a25541ac812d087a111446d879889e30f94099812f075a2032077c015148a122432e866907ca2714652837716ce203407784f117be23bc11f8a42994b005424483e5138a0cd4647c0c712a927160068c8e8fe7278c3f989c4989f05740c94901821612bc4804c1590de09a442c4b8d81d20a124d8c5a30ce6196248dc6610cba168c34a47b3898a1eca480c7310f331db4304460b898a) (q (ReplayFast.packedGroup 6 0xbc23afc223059e0bba3a7c8450a8a210a399c73314651ce62c5808a8e670a9c5c0470b82921084255470791362264532859689d716345044101820213da219c33509d50fc614383f108651a66152863b8d0219121b1c363161d03c619a80f08c73005c25f8b6e8b431e44217431b89be0c6c02f459f847e127612080728803120c20044938846255a046c2eb05e208040464465836a14e2200c48500190fc6399870687d3167c2d0800c87630b5c501437795da18c21b7c537076214ea1a9c5af14d90c962fb83e707ca14dc29e838f06e90b5e1f483e700e5091e09b800c8487124c0064191801a06445d885b1042108c6262819111ae13e20fdc4c3066a07a6202847d039710241238404835728cc2508b370c7a0e542c141a5897214140d1418383d6060a0d1c3b315590686283874e826b2154471412f89820e3c5c78738819b1e8401c8bb7072a0e3c53d82890186015c0648b0f18e214fc0668325025e241462e80a48047008c3db412f8a7e04bc09a81a30c3e06843198c2f0efe0f6402886a507ee182400a41a391ca234c27a82310c1217c448941358a7e04bc05481a111ca227c46986090eda1d0409a41a18a7e04bc30f86330efe013c352860911a2227409aca9702c6096a097c8af0c3e07a2066cbb706f60a240618245032a04bc00f80cd026a228c457861d03d104d609a86090eda1dcc3a0895b0e061d643d2882d0ff2238444f88d3117a13d44e98a9707b618ac62085f3096212cc62181cb03a209fc14285c10b8a039407381fb077a23fa09ac8e51176187c1ed81a4819b02a4061840f026a03341f888e50c721de4463894d0292128c43b846b08fe1b1c4734135881e130445680a50292128c5e1813508022f5c20180c508fa0c0c3dd412f8512030c09781a1034622b445188af014a1874319814909461de4235847f129a22c4363886a8347030c0d080cd11ca22ec00a866f0c3e18cc1ed897b07f1033606180a508220524251889f112611ac30f863307b611fc3bc80cd129a1b1c2d441a1834606840f483db117606ac45e41a1834208c40d588ac834717b42f7861f11a622bc27a8698825f0a24207812f0bde187c118412f881e04bc0d181e9915a22bc0d5c77b0c11068e20781a107b6105c45a81e9112504be47088b911562e443ca844913cd00e609780b7007227fc0394039866a00e20d0c231034a18244cc876d0e4e1e541214039825e02dc061805701922c3c63884c1034216bc0cf84ff031a00e41b783ad04ad068602b84c1035613dc27f8511031e06840d182d7001a314c09e82d105e2105c3454243945a22d2118c8e5115e13d44cc41ab825e030c02b80c9161e31c429985b1001a13040d582570bf60eb45d641ab816e13040b882530ebe01ca0d3c5af0b620032097c05701920ddc1c78b0f018631c4097824104b1067e27b819f09fd069646f88d10cde1d0c44e412f989609640d58072819b239c45f88b11142037424e40c980b6016415180b91646162202bc2a504620334064856d121215bc0a180b90bca097c625824100e6015c334863b023606941738b93025e0b6407b8373193d069610f81a7034a090c09680d080af0bc4175821f034e069402b8242819b0a94115867f12fa254c0898bc08193030c15280cd0cd203245d18b2304b2312c6328c7104821c2c0d5cbdf0759032606180b90afa31c405b835300e603343348231054a06ac5ef83e706060e3c24680c9019e102216bc18f0342328c00641ab816e01cc0d5825716762fb42fd8bdf09fe1d4441541ab84a61d7a066c0cd054a0014269839b0356045c59182d68357017c23282251631033615287690a0e0b5c4c2839b06ee017c11282f105d2033409e8bed105606aa118c5f90986131411889ac8ed31da40f5817d0b060e6c4c24769854a097c05c89850736017c11281b3019a0bc22ddc4f9076a16ea3afc3e70bf90fae1f683eb00e51d4609b8a288487130400682430ff51d3e25c8ba88e1717e411f82410e151cf6340814116fe0baa03bc58d11bd01d6286822b035901ce039807700ea003239cc53309ed0e261c485348ac7166c02e85630bba0e2429c89a10cd91c4e0a4842114e119be45684491175169e2d385a5001919b62608af48cc319d459546558ce211fc32f44958842010424a465182ae064a302c3db16290bf619582fc8bff146c0be8ba90abb2d044da82410632324228cc0050a3214dc29a8b9300ba2e3a28cc0050ad215ac5c78b930a79136e32581fb0c9d0d8e26d87e8864319bc59a8b431662006201ac47f06c50046155863e801b00d439e801906420044007800d18a10c063338b1102be18fa176c507097213ea01ac03500323114190414b934e07340de410f9212190a01acb05021e052c0078011001a00d441385fe821f0c043af80190642042c0878011001e00342de82ed0c8e26a44a48c9d0ed6141c4a687510a3211ac23a864b0c46205a28cc5bd00320c84008800f001a2c8463e85bb07b20f943bb8a75102e0c4458f849d8892287a176c011001e003439c841705d90c06007800d16a6209c2098301128912561e8851f06a9006620e8018807711ac3634019801e0044006803b16a6102c00c847f16090066008800d001e1fdc1f2803b16a6102c24a801915c61dd215dc6030a310066008800d001e1dc400c8011001a) (ReplayFast.packedGroup 6 0x1bd430f8295046e271c57f84b1099e242c6238293170504664ad83db1156275434287030c3e0a543168237048a0d44215841d05021854159811887a71e845b24271973e0fa459a85d681d7153c27140098dea091440c875710521f2c05484230012207420980ea8013108c4ad82450a3a2004138880b00120f4c306451d8a2214744ac88990a9e2ffa3e5c06500c601840248045008e0a5411b824d0846255c35f81690f131e84400475784d2201a3a2c4cf15dd1aae111868902921da41778a7b17b5119e02e805908cd19e621084388cc721ec137884c8c97187c3b744e38c121d5c2e244db89be138c2c2431f8a7e0c7a11ec4b3047a1b121bec23304b50d862a788230ef225343bf80510c96193c26d8593024223f438e866306fa0c2c1b0466393a20fe4048873a8c0726445c445f79732167a0f2c425010504664ac814905de0bac54d81e500be046408a84ab00120d2c02145b58bee0b5c27b84f9066e2faa249c493131d143e34889608927124c2da86631329124e24984150c06143c04188c28c07163444c45b58a1e020c55144938926230c44c85030a1e1dc446488c1095e0d4410589d08927143c0414415800a028e3d088cb15b6028a1efc86f11962a8c1e0436d86221f82120c5031441001e2608a430b3e09041b98335000e0eb2197c6210b1a27da16ec2a5057703b412b4217857e1af40128ab2834b02cc0008c66832f25b420d80c7034a101206bc32f05763282041c493082a263c56d89310a22028c04185f71019028e447887b04d62132041c0eb131e14440218931082a184433c8c6b15b62264041888510fa20e4433888d0a9e035c446877f0f1a18c436383c1088a08542358a9507ca25c43c48a430fb2028a06bc87f0622013c02886fd152e13440cb85f115d202f44b880d7042a27e2041c931068e144433c8c6b11320db44388869106e16d440387d510f221ac10b85e30a9e0c44548877f0ef21e142c98595009e1c0435584d105ba17cc041828086db180c135884310761e6c40087cd109620f459c85e317c60c445b58b750efe048c2c98595009e23f42388a7709a103ae20a8745187e2b6c2888493126203ac3e582bb111e0db443242bb85760f7a3e5cb6310cd1f1e22686b48f7710146428ba48f6b01ec3dd468f841e1f1a2f1c54f074512462db800c87bf216c42f854f07be2ffc2488a7d15c62b5a248c41715ad0f7e3bf86a507be103c3048861082a2b5a1efca7d106a213c1358ad715c62142197c64711ad000e224800285fb0cac1978041081e0bf406b80d9016e04fc0b889a307bd090e24882428b930f2426c45518c5a1f2c2a885c88baf100432c45518c5a15442eb826d15a1175e63a862d0f9623dc3eb85510a7e1a240a0868f0456178c1e7826905e22edc2eb4485890a1ed247bc53f0f961f5c3a78c748faf1f2c286868e8f87080400644d98ce61362347c62d0d1d1d3e34485a70f861d3a3dac2d117a11d3e2d3800d0446176a0d1c17100e9031634d8409080a031c06281a28d3717dc47b82d6806f0cd419b80368d1f1a6c347874e8eb71084593469b90961a3e5fb855104de17222ebcc7910b5172624f8b9a8a5f1a245db82eb05d2051c114805e8a2b100432f41db8cda076c4d042bf88de0afc327449d82921a244b344478b3e17f221cc33307ca11d420244138a2a24ea1c1c5ef0bda0e0c1898a1c82cf154c0b38a96880712040638384857b165415e864c87db11ac20187670c95000e39380030f290f9e3958acb0bbd0c5618a83f8858319d4385428f84761a7c34d86c105820a3a1eac41303d10c36291852e85f7180c5394209882208220fdc0170f6903d61f385c8816b0f9c0fd4073816a01ca05bc0b700e5028e0518072813f027c0394013802603d207bc01301ed0abe41f844910790856278888084130f6c223830d1439078e0548794821b051c57340ed85e2078c175400f801e15ac1f284bb01da0dcc15783350d1e0d0464f40ed8976290c3eb849c81d723a460f860310f1003e0078ad701d6003c3d088c681d7003c42c85670eb615a42b58567001e2b5c594855f01d6103c0528041157e0ccc2d783d481d714fc654872a81bf2b7410a8786803303b4039400f8abe001400c80eb021a0dc429980df001e0f943eb8a9d1809037e086856b07ca037a086c56b05f63172075c56b05f603ac03984750f1103ae2b582fb01d62c3a00cc56b05f62c3c00c80eb87da03b44b140198ad60bec25d801900e61e241b985d70a06082464f401991f215ac17d8b0f097603ac281810d0bfa10e400c85af176a0ed247cc3e511f1006600c8bb1193d23e62b582fb12c523d60a484210945044e1cd82eb05d2044c0f3805e91e72ebc57b41e38402078a062c0c5178d235e42a8c5691331e84423887511322b6c462489984d6222242ac8e30c0621d2417c1371239209e55884d6902f17e4120c23f0481203640684e918f5203626184c500e51fee19a87d28ee31dc40028c0a8fef2174310886488170034063840a8b970c442a785ca8fdb01ec0a0848117491eee0958ba48f6f0b5c5d883248f6b12fc5e647ad831a2512120c24117be04023d4c4610e591e4641f83db10791dee3d688b0814f029c0394775943210043da44fd89fa1dd427b47778cb604dc32c4775898a064a3b8c6290c5622da3b4c1490d12))))) (q (q (q (ReplayFast.packedGroup 6 0x170c3c9875281ff1864344822b0eda1dac4ad894d0c9a0acc4b3852f05d2050414483e9149e154428b897e80cf019c405826d100d019e03380691002201c13480c3100503ae3998b2680d3201c135880b00d220a456d881881d3272c304406780ce203a06bc085010e03aa034c26f100d019e2088812803f07d410c400b89760582004c49f0a1d000610a800101ae17a2000c0d711da035c005800111be007c0b1870312b6187c14a872b0c6a14fc03380e90bbe05440b4895b0e56187c14a8635070e007c0eb802100121ad406b87f5042a08dc1498c2304e201a439840e9803e00844ad872b0c3e0a5431a838703ae002400080670d421bfc29f80d70016237c16d82c5034a09e2033c0d70016237c381861f052a18b411b824501f203fc46382810d1205241598c4c80030b6c381895b0c3e0a5411b863503b6000407f82810566073a000c95b0e56187c14a8635070e007c0eb810b0042002438182370d421b6c0338acd032a0a4c39887e7023201a4000815104fe0a1416480e880d3007c4ad872b03ae187c14a8635070e002401086b90dde1ad437186a10db61c0c11b816f13be311c04b80e900d204842844067803e00844ad872b0c3e0a5431a838703ae002435086db0d62076c0858703046e0914344814904ea0a4c3988a3512ce0acc2ef898d02a2025c215845301d2019c54041db8016246a0d2c16302d305a454788d08233007c4ad872b03ae187c14a8635070e008400482710f8d040e0a48769012b0f2453385e114d229ec2e3401f8dea08dc14a824d003e002c004870312b6187c3958635070e040c08c84cb012a069435089350db61b4c0ed810b0e6214ac13f82850242024416380e883b70024005895b0c3e0a5431a872b070e1bd411b824d003e04642658103034a24d404a821501ae1c0c4738bf910ee1cc4162852b0bbd073e12281ce834b08dc381895b14720acc0ed8245034a09cc0e7c269146a21bc24e8866834b08dc381895b1472085406b8aaf11cd025637a8237052a09344ad861f0c6a040c39580090e060fbc04a81a5039e28e41428121085603a456286d8834b02541f78103070e007c35086d30165046637a8237052a09344ad861f0c6a040c00f81a502320fbc04a80b312b6187c14a86350e560e1c10a80090e0608dc36686d30dae1a8458081cf1472235414282c9085603a20d2c95b0e56154429186f5046e0a54126861f0c6a040c1c381db003e035c00487030e82179c08588d109822a1c580889d0d421ae436986ef1266069208cc23712b61cac2a885230dea0a5412680d7048a046453788d0858f1e5c059411992b6187c14a863502061cac1c3801f00121c0c11b8b0115fe1a8435c86db0da61bbc0d28c47089204620edc00b01ae246c46f400b81ae085400588e717f2256c00480d700161f0410a88ad0fe61ba436b861f14a6239c0ed82950c6a1cac38186f5046e2a6428e824d07de02b408c8731058e0a02005c1db12b61cac2a7861f00160a5452a86350e06042c1f08a990a3a03fc61b83d302a21d74376451d8042256c395854f0c3e0a5431a8387001629540048703046e1a8435c82930db61b94377873102de0f4c04b8151189104664ad861f14a60a5431a872b0e0608dc1f780ad0e6203a4090811887c3042c4ad861f052a085431a872b070e002c52a80090e061bd411b8245049a007c08186a10d721b6c36986ef034a0fbc056873102322fec163c2c7059226945c641198bbe263408c89a483b7256c30f829501ae18d439583870016295400487030dea08dc2138797089a19bc3d787df0d421ae435a810b0da61bbc54c81db04e3256c30f82950c6a1134395838700121c0c11b83e104e1142657885de87a7187c14a8237050230dc0fb8af084e30a4c398421581ae23b406b821504e20f4c4ad861f052a237c00284cf11b2150c3378636899f19d42d6841484e30a544ad8269000a091443687970f6108561e9895b0e5614fc10a82710a4615442678671048a28d411585170b92176c2d5800d05a21f72267c95b0c3e0a5431a800501ae19ba211c75f080108564ad861f052a18d4002862d042a256c30f82950c6a001406b82730cdd107e3fa87c111fd105620a865a84e30f4c06b827111b209d4422850d083312143a7427187a619c41384415859e175a1f0c42b07c2054461b43d381ae0f4a209c26910d90f4e463826910dd0a4e0eb8bd30e89035e14980d712b60a541e988bf0f2e22c21e9c29312b618b449884128527035c20a4241876620ba0edc1a50499046603480e881af256c14a81190526035c0ed88c107a612e44628a550e56230c29f824118da25cc20c838a87a71a144a388c083b7035c149895b139a2314342895b01ae273446284cb052a076c2608c7683b7256c4e683d30996035c14a872b18ee14fc2cd81db0a6d0f4e284889881af0a4c343894712b609144ac85090a22035c395429387a6256c4418293139a24f4444429392b60a544428a7f097224f4444872b14aa14fc443824109c225cc20f838a82330f4c4ad862d023208544ea411992b6108c4ad84cf0d0e0a544a3851d139a046428486168233191c4ad861f052a22ac08c87bd0fe2215422482930c6d14764ad8797114d133e343895b12b2251c28488b5139a22e2211c62d08270d444ea42938a8a15642ad80090e06) (ReplayFast.packedGroup 6 0x1433a809f08fe2e1407a84a4813f19d40a48423077100c6007826f10de052421081210842052406180310c3e003c137859f0bf617e40858875013e17dc28288710a9e04ac43d81690b1613b40ab8183032e084c17382b317da1a3c16c846901b204dc222834b0945065e43d88750bf617e408585c10ea6253452383ed12d9060e2a78289176e18cc51e83170efe066c21b804f06d22d3443941578b1621d4438854f0b62083c101887305ce12bc1448157176d05a643a80c30bee1414438854f0b3e0cb411f85fb0bf213fc0c9820509e607fc29b82e710e60a245db84af0b1a055e186831706b210da095c675173e105459581f11011027e31680c3013e0a84095409f8c5a030c04f812b8b3e17ec2fc85f70a0a162418b838f086d027e061814902c219d4210859f047e17ec2fc81e705ce2fb4279809f05f213fc2fb868f0692036204fc62d065a247c21b84ff0a6615fa018c00f04de030c43c82a510de0524340857702d1003e06180311082167c2fd80c3106e0524210883d001e0a245db82a3054a094442580d516b62704426809f107e115c1b3409f8f2e1de44a6812b0d8d003e0618837001e052433c8157013e1a040b4c63f02c30bc40f3808c82af10840a4812182422c9a04fc0c3107e10840a4883d013e2134160867508ce023204fc245067204ac42583db0892027a095c46b148d027e0b086c6801f0524061859f07760f2c1e283d1176e211c00788430f9e017c04f884d025627ac59c8a0909d6162c570884482570f2c061800f0f9e017c5db83c5029204ac17882eb043a079c006863f026e119c59e412b8842126c523409f8cea2e7c17887c305d5003e1e883c50796167c2fc87630632003c04f837909b60d0c1d6409f8292108409583cb01862edc04f412b8b3e0c642fc84e509be094c1a580da813f0d8c2fb400f8bf2141426f800f09b500c60618031081e210421c80c30062103c4208149013e055c4268b2701d6212c41f82af0c3a04ac25183bb07960f145db816918d2210a0b4c84710962ce42c0858d108a100c481838517ae1eda0b0c04510961874423879b0f1a1e2c028895b0e5e18d4318801b086210bc0ec80fd16721ad417d80e70da21c4417b80b1062904ae061883f0062103c41b883d1082052404f8157109a03ac425846b0256042c0618031081e20f442080eb1096052404f8b27108e055c426883f0f220abc235848108fa00340b082e70426080c0fe8169181e21120b4c61d106e05a429f8bef171105a629c83590b421b1a0b0c61d0566083c103864f0f16256c3978a0f0c6210bc422853f06b214e20abc67508fe129204fc031081e030c42080eb0292048404f884d000a250433a80f588ce0f2c5db808c813f030c018840f108210e40618031081e20dc41e884101d6212c30c8121108e1114085883f08ce05a404f8779141e18c44228b39108612ec12b82590bca05dc1cb838d05ae10dc05b409f8216030c41b883d0062103c42080eb10960484423883f02d21e440a481610c32253441b823b07821b142c584ad0666240c27f80f504ae09640ab809e82d318642228289176e29ec3cb838d0ef208ec16286ad129a1c042cb827f0b1611944224161909620f42358475093220fc233808d02570a245f7879682430f444d786ab021f11f4240800c81d70524061868101d60b72018c0c300620484421816102d2212c4d682570f9e02a40b1817500be18243b68727025624444d9810f108e125c422412b818604ac1ca839b10821a04385416982421e64061884302d219e44204169808a00b441e879b021620fc157861d0ede000a0b0c03104b202dc05480c30242210c018825702c620540c18161121a211424b88470a161df20b0c12b0e4e1e62095c791107e20f43ca83f51082212c22286988243030c018825704b205dc05b84bd0a0a0cb4080403180622edc06182a51096187c1448ca9063a0c7c319403181860a94425861f0512210c304876d12b618cc31a8b39088a21040a4875a805f00043b6402d82421dac37c802f005a1ff40188ae90fa904863ef81610fea04845d387da8243048401987cc8243058409087f4805b05843fa802d02421f32016c1610fea00b43e882690fa900b601680338a260ccc20d80c4805b1f7c09580050fc60f6c0b087f5005a00cc3ed841102d22542095c0050fc6111422487e70ff211fc3338bb30c7a0c8c4bc8641001a0e5409584a682d30c141888a1b0fd505864ca87e702a31a0c0f241418cb619645fa8242824309bc3ea41198a2e05f45a082a3125a12f405b8bdc81af141425c833312ea13ec1a689b502ae0eac16b81ca819b142c4db820112bd022e20b8b84810f187c31588bc810b0b8c034c1b1036606345d540678a9e2302022c045105201a43c4406585ae0ccc0cb406384562ada030c51b02fa095c2fc855c808b206408580691002019c403826904da200c4058149008a08ac344849d0ed20acc1448bb7054a0f3c416804710620124253846b026e320c59782d8809311141cd8a110115011e1e786890ebe0b44200800d094e0e6c26c4045904a01144188085010e011c40e8763105a138c2a184cf1041011e042808701ae138c416854114ea2082022c06910022094032806300c201240228047023216344108a75019a130441680fb01ae1afa08cc085010e)) (q (ReplayFast.packedGroup 6 0xd6c10142d186a2259215dcb2d0485092e3348b2d049504d609a8736808f011c4594025804a0f02150c6731362090c2d5874884a719fc152896f12a5092e32e82d112ee00320fbc6570809011e43682a11176011c136888083cb0f4433882ba824f1a2452f827481ff0e541c44047854222ec023841310ad034633a84150cc22e7c2484047808e22f453a82a5116e1d8c45a80d101fe049c45f84d3088a228c12581e51126275c18887470d5220441fd41e58542003c45d4127917a29d445b8763116a03fc2a084af054222ec0858647091e16340f289bb15be1db43b587410e9625344ec832f0a62165c4f783a107020bcc1af81f70e3a049a0f2c24b114503fe45e85771171034645e87630d0229d449c825303d626fa023c8a311660c5415088bb10da09b41378881107e092c0a480d1117212741158b25176e0f3c02380fe81a30a8445d886d062a09b4440800f11262e9c3b6874103ca22d4188854f01a2135a0f2c5bd054222ec436826d110222cc0a48315001e09bc41f862d02fa079450d850701f62a840648b0f073213dc5db805f091a089459d8675163103fe45f883f045622cc3448315054222ec085860901fe14342f040ff8b1603fa18bcca914150c5642b82a1082622ea186c22b0ed10bee0be81e50bfd06262008694829f053c0c4424b854222ec208800f112503462a782a111761d044ad872702c61ee43ce82890152092c12f885681630fdc62080b080e701cc06842418a0a12e41208abf106604cc3d6833305ae103217bc1730a0e2dc2132c59b0bb905062ce86651686050432d422d80021c5a0dfc86b000e0bdc4374141800a15842ce8777028200342638919037d085e0be857d16161fa20f2c21717b9018626284c3016e1eca02ac00d079211f40834007800e079449e80068013018450d831d176d001e212800900aa099400488c5000e0a8411683211195001e13287a1000e2b5a132c00900aa10740048265127e232a132cad518e61cfc4a6864707bd082e16284688013002442c888304ca21ba004c62d0012127c28188c5061a0a8400282fa8013002400282a1061a19ac462400984162304441862d0146127c00488c510820c3454f82a1000e230a186c88308920f6c44a861f15aa23043a1840f0c261444420826b10dd08b631686470b7a08b43488994845b2b5418a830d0efe0144027844907b6225430f88c104161d0c2a783f9081e135c05489810c22058c021822d04bd0c56224889510b22b5446085cb0f422102186c4490c3e18c42a78ad511810bee348860e85ef2bac041c4251192127c04142e3840a313a16ec6eb03050b2e22580d6858f0a9402b864285830cc41e38354825304a409680d88577142c2d180cd0bb10abe393891481bf165406f42a1916605460a8892e8527164c0c1428f85962aaa146c669165a25e45178c550cb9057e59b815f15110a1609f8b7b01a509e64d084ed0a7109d6396863a84e304dc5b642198a7e08645fb426789d210ca129c2a50ec1094605e8262847f168c3494237850e07341404219899214ea03bc49300ed085e25e84bf016d085646c88db10b901de03b88d8842315342a580d6841f28d4424826710ed081e61c84068407065c06b404582ae035a016c045083d000e01680450005080601680450aad07fe0168045042d07f60168045051d07d6022828c80e3011403841e7808a310a0edc0450fe50766022869c83af01140168470839f00b4022890a804b00b4022802480db0114016806c813300b40228098839700b40228626824f00b409341b1805a0f720d2c02d0e75066e016869e832f00b434b4183805a011447e4169805a01143604157808a00b435e4135805a011435b406b805a0114035412b808a1a82025c045009503d602286b481d7011435940d7808a1ac204fc5510c61024e2e88210811b208c09a854f1879022605b8c3901a900c620d809306661df420484c518710046152808d02c20042007c00f04de21bc007826f006219e443640318256003c137886b02ae03d43448875006210840758879013e21ec30c80c3089211b423780d710e2153c5a2890306660e14201863105ae1dfc3c08779009e1d644a6816904ae058c0ba8089169a13fc5eb887282d30114016815701ea1a2404f8031084203ac007826f070a0ccc5a2887510f221c42a7887b0292030c19c810b176e0a841bd83cb09462b741cb86a3069e1c8c065803f04b616fc044876681af055c018842101ae10840a4825704b205fc0bb80b70bca0b5c25e831706560f2c181838d094504ae007826f10d603d43448031084203ac43c809f10f6042c33c886d07b621d430c87a30255055e007826f01ea1a2443a8031084203ac43c809f10f618643d1810b08d621ac23a886d07b604ae224812110e204ac06bcbb7063a035a095c25704b205fc0bb85e505ae02dc18e84bd06560c0c1ac8369075e0dda090c045005a11241ed86190a9e0ddc3188779129a1c3c4f78361086103d6007826f0842052407a812110e903d600785bd01ea11ac137809f10f600c421080eb10f20524061810b02560a245db82a1079612ac222839b071a281c2c5858d10e6130429c89a1154904ae0b080ed011a0bac60d813710120ea423b8467095503d601884210292030c25483b907962edc15d409f8062108407581490186) (q (ReplayFast.packedGroup 6 0x83c1aa822b0ed221ba029c36b07e900f6107803d00a6143443a40718d121cb4154897d0f520f3c5f68bdb048e049a029c86f0b7a0d54038872d054e1ea4068836101020d5434082bb029208441bb820f082e09c43f684a507860034235821f06c6014c20882b307f501c610882bb05120ddc1b380710109020631586250c0d00f61aa803d029221ba01ec86f06ce0aec1078355007a087c0c781ad02c602045d5815b00f20b3c0298095187501e603c807d123902561aa820f043e01e403e828904220ddc15d868105be021c43c85d50322153c2c58007104e261c19d80e8807b0a24108837705760d9c1aa803d0d021a2404388791876153c31980718efe1a94034cba710d500f6034803d04220ddc1b3884f041e0d5403882cf04560254159800d090a04dc1b080ad01aa129c1dd83cf06c61cb41888879045a0cfa06ac2890576042c22283a114f621e439c85da815f08ac0838417079e101c25280d50e5a2722056c4dd057501c6108820f06aa01c420780c50fda2f62038c2bb18760a241b386090eda256c0388085810e28fc43c407184220c0c1aa820f031a13140688a750b7501a614483670576083c1aa8489010a01a4109822b05c230ec09e8b69068a05340c681af02c621bc3d482ff04220ddc15d884f0f4618243b687410dea1f241268363015e02b454b819700e10d1643782110607043c16b84170f750bfe207810f094904f615d808710f2153c319877f0f021a943ac86090b8a103c43783bb021e12a2094c0c7027a314c09483e5027109c63408a3309550846019820e80c7083c1aa82cf086a1254138806281fb12041fe84a281c7005c261833505ae0c0a014c3cb07ae017a012c08f0a7e109420f83e90696106416883e9040a152c2a6834f0ee2064c15d832101460cbc162802508920fc43c680e305320f043638969042216642378156804b0cbc05183e9040a0d2c20f8425069e1dc415d808f05a214fc01485010e9e009425a84b70a4a14ac25c8501058a0f040c983210a7e1e343c580510e060a1c13f80fd0c5e137c1088305032e02441fc4025823a0c842fa86c90e121e3421382c5050e09fc07e8025042108562078b4e828f2edc1e781068053023c20f842507ba0f6410a83dd07b21a24014814707ae105c2524215842a0fbc1e582ff068900a65ad802885ff0bfc56343e9884a023c20f8689069e1dc40c982bb05a214fc2158141069a10cc1f4843107b610ba219c2a1065d10c615982c50eea028a217c6c90f1a17d438485490a8e0c8429f842f050e09fc07e80e50512035c3868025014510be21382a1014510ae2128763011d109e364878d0a4e0f0220fc425011e109c20f43f187b62a4c36484b70a5614a40e783f081c71c143c680e2884b0d540478425069615dc20f40e3850209fc07280e30a4e06e406b865308da055a213c41d0ec6081220cc5010831109618f853f01f6104a039c14300e5108e25f8a2a8063142c01843e98c7e18f41f4872c83eb09fc14381f501ca060a20fc2d1053615040a0441d85a2150c14d44158a0a12e4199881f076107c61aa81f110b10b3e24e820e83e32bf440282cf0802052433a841703e21962209c6e108130aec135832281ab0bc408a80d480c312e403043fb8216267a09dc14507ae128a00fc01f027506ae2bb81aa87ef2a744794013884e004a07bc42701ed0dd6213837481e7109c07940478882011a1fac43b008d0fbe21e804687db2c5c02340198032011a1f5c45f008d0fa622e804687cb122c02343e188f6011a1efc477008d0f7623a804687af116c02343d388b2011a1e5c457008d0dc61b88046878f121c023437386e6011a1b5c36b008d0ee61f5804687270f9402341018986005c19a810080930e4c02441fd8c5207f20ffc62103fd00c6019803082071a24081410d80b604321dbc4bb0a310ebe5de81408407104410143ad826e1ed215fc623057d0e86340873281df144c07741e78042079a1cdc3310fdd0e5e1988a368583142c160411394f6044a1a9c4c106a505ee28d817a871f1304599438d8982327a1c4cba10535002e2b5800a870b13143d640fb897203ea1bccc1705a10dde3f281be86cf29bc0a043638f62064a1b0cbfb01450d7660082d086330c6457c435b887e011a10ac443008d001e003821486ab001c1eb420f800e083a146c00705190d460038c26869f001c3ff402d800e00b21a6c00715850bf600382fc802b001c00a42b1800e0ac21a5c00717350d2600387648687001c62a4331800e2fe2197c00718450cae003868c8647001c4244321800e1f0218fc00711150b4600388d88577001c43b429b800e237a10dc0070d15081600388e4837f001c44e4193800e22b20aec00710c1050600388d0825f001c290408f800e231a002c12f172e16742608537000a023c4d0820502ba01745c78a850a1a064a047c007098205043df81bf011e231c46489830eda256c00282d0825f00142b285790b9a04bc10d866c84070c4450e41bf85421efc4414151800e239446c8a0d11a1021e0a880868313001c51d8189053505460028c6a8107001c3e088d901ce038c1014007837e19ec041800702a22292125c2bb04950c76002804680c317e4030431580021e2a0dfc7a102a2220c420826b037d0bce1db83ab094502ce059824c8147028c473420386ba) (ReplayFast.packedGroup 6 0x7c14d815d06ce14fc017820f06aa052404b820506c60434056804d007631843c584a312b62e241ee410d88fa0cdc1a98405031a0b5a01dc097040a0524291829b015a0134630803a820b038419780690422007c017815d046a0a6c1b3853f041e0d540478097010e081408686c281df01a4108801f041e0d54077808f012f052420b8097013503be077801f040a0414047410d8be2134435387811399041620b8355029217c41ec85ef00d2084400f829b06ce0d8c00a83db13a20f7422284a307ea0e9405640ef803e08441aa820f00d20d9c077808e81f303e400640ef8292105c04d809701de064a07ccbb10719013629f81c9058a000414a89cd17ca0f9c3c58c830efe01344b4812316060b740de40978ade025a077c1bf0536021c1028743088a11241c983dd080a128c19b80ac809b0134043828e809b189429f8595051e1e2c3c7874b0eb21704047821303e61a044938b19009a0b42070c069003e0d54125857f0167133c047409b829215fc34080e90b060e54138401f842200bc1348859003e083c1aa81490d0203a420b809794661a04138810d072a017a00fc02f04d207c4432801f07820ddc3c686a5012d007e1bb801f012f2e9c1b1403b8076128a00fcc3b041e00bc13481f110ca165443180870f3e01a408583670a7e06541aa82db0eda1dcc3b5874112b61d644a688230c66041400f85c50a7e00bc13481f110ca218c3b6895b10460d54039c3bb088a1dac4a6885902922194363846b0166128a00fc1d303b2007c4f0830f0de612cc0b684d680d300bc04b826900e6157c2b38b0f0ad201a429f8363013602ce20b8858813700bc1348863041e07c40438355028630ec3cf886501360ddc11780b308222e9c159885907f611ac036813a813701045308a7105ee026c1968318816700bc1348863041e07c40438355028621941bb822f174e21643b6895b0c662e24144813b05ce0f8410f800c80e70d54107802f00d2025c13481f101662aa4070800d00e600bc1348355059e2162039c0ef17ce12e42ba85170b1604cc09b83070ff62f24550819d00e5038610780b30b162a72059c363005e025c134879f041e07c443280690a7e06541aa82db0166157c5878567187603e40a1808710c6006c1bb851b01c102ce059802f012e09a40f882c510c902ce107802f012e09a40f887f7000e21940858355016630ec2cb878d023f1a9408acba7022300cc1bb40e188360104088811f01b6003405d811508f102ce0f888650a7e08ac2b8886314961e2c4ad88590c660a243b44097899600bc107815d046a03841b0832f024e15c42ba855f010e0814162800701f20c8429f819500020a543958be507ce1e2c641877f024606dc0dd81b913ba25a437b8157030614b436686df0d9205bc0d880970165049e047815d024e021c0708205005e083c000878b065e0d84162864f0c9a11ac2c5803c824f01a410783550afa15ec1548127011e1a042318b19043e003439e81330e2608ba093c0e106c2159c0038355005e15f40a1807705520a6c29f82e704261e1c541411f818e044620d8a7081c30d54146835500d20d0c10780e1045615cc339811081c30d5410780690686038404741138b722a72070c1490cea0bbc089821f001a100459e84a7015b0e5411740698a7e00bc107835500d202b418e81f104d208d41468087040a038424181490cea03a41b18449023e197c15982950c6e1de4380827f036a022c1e183a50b0a12ec29e411f890616cc1d58c7f094d03a611281ed1631038601781f104d2023a060c337076a0ecc34d818704a21032056c355041e00bc056826910b21d8c431814906c214fc1b180c1000e2c3c0708377174e1db44ad850710462e2422283df06e203541fa40e18082146c1e2842114c2273c52b401b974e1db43b9876b12b61d644a68633003603a42e040c186c600bc056826906aa083c42c876310c605241b0806918761e7c197819505b6148c2c68c6f0182038402f8c7f06f60f0c47a84a306ee103c5d38a170eda1dcc3b5845112b61d644a68a5518b603a65a581d303b103861b0858d0c420cbc107835502f608940f6837705ce2e9c159894e81ab07ec1dc40c188d60f7c2248a50815b083c04784170a0e0cdc0624095855229aa034c20f0a2e01a2042c3710a6901a625c899a807b141c20b87fb1792063416b8206805f00f41aa802f0ec621ba017c2bb04220ddc0348879005e213a040c417016900f610883770576213c1aa8367007a020461d809506c221bc0a480c105660bac34080ad10f20aec4d4876d12b60a5404240c185760d544378149010230ec04a8361007a083c06086811632084c112821f14660bfc322853f09c60eec39e84a7001a11ac1ef862307f5030615d8081187602541b08367109e042c43c854f01820a5464140c18576020461d836710f2153c060878b12b6047a060c2bb010230ec1b388790a9e213c060812317c9030615d8081187602541b0810b010e19342ca8969109e08441bb836710f2153c06a87a3041e06541aa82db02ae03043aa895b010a18c4100829f0595035614e816b0e52209a060c10b0c9a16544b481690daa055c37881830a9e007c2e283bf01d60a7c319877f0f06013c35286090402030419d84d1104e17c42f981a50492038435d409590de03441aa4081807a)))) (q (q (ReplayFast.packedGroup 6 0x9640d480b50b3d0076003814103260ac414d809d003a006405186250982064c18f832f069e0b540108643156a0ab41558097082e0434009c0830b62043c006804d027e031c16b80130271020e260853701de03fc4d0859f09fe17f43db813f01f900861ed844514660fcc3658725096612c44a6870f0c9a25a415e82bf0b1600b40f080e71311007604e89090ada31c41568097098200742cf833501c614cc0cf87e8803b13042fe82d702e22cfa00cc3d3072604441ee801d13160fbc1b98019121100761e9811106d62ad2003cbf1013a007443e8021068e12ec2b3887f10fa2e9c3b5894d0c4a001c4914021910a0d1c316887f111200845d3876b129a1db4381872712461654085864f12d221fc18884110f4e219c11d808301620f6c23782031882055c214823701ad020e433823b0216193c1e982010222048c13483730502214414480e080432e9c3b687270e8210443118020803b0ae400e407f87c2003200ec10b013a0074041807f0f1a030635280c117e5020e25d8567000f162c29a853707162aec0ee815914662af41d88007049e060200ec01d17e6042c26680c080430e0c2f785ed062227c44e98917188211542a98021010500761c4809d17e62eec060876b129a0074085876b129a0afc088837306d60f4c0008b0b01c3167c5e740c1974e23c2058c3db06262b6200ec5930b2a05a438a86af008a1b3c085827704e609b400e88690e522e9c20886250eda1dcc10087270e320f6c19e8329016100ee484803a813b0de41a88331013a0e242c680e1063e01fc15c878d0f1e1bf43ac802513e60c8c1a782bb018204160be8000818312e428380c115420832070c1050b1a038443f8ba7022a1daa070c58d04da21ac2668ba6813b027407080250146064c158814100ee1f8439f8115929a0e5a070c10b01c230445d3810591e221f2070c76d0e8223743b5894d0eda1d04383858d0b2e30844eb8992813b1dc414d885511c622243de889b115603844678ba708220fec18884af0eda1dac26a87410e0625340b1810513b601fc2a485270b3202741ed81ff1882035a04ec07f08d61dc41e9839304020fbc08e8123013a0a2c141828715520a24119825c82230f741e9839307e9041665788aa820721a443a887313ae21aa07cc13508e503be26383690a6903a61b7837481c30ae447140bb8c4a0fea057c26d10dd025e2098c13063d021664a8c28810704ac39a4047808e0fd409888fa80c71124302403d86e6131c29a401f950a158c53c826480371314512400180360d54107801f0002023c286822b02920c34344849d168e040c2d3868f090202ba000c20f0066006c000808f003e0d54340820f00d21ea431e402f807a0dac0e2804707ea04c407c4007897227ea000c01b0002001c0a0801b041e141c089801f011e108c038400780360574102829b0a9e1cac3c0874d09960a54000831d010e0d540178a3d0426023c0a48675099e0bbc0038151056624844f481bb01062f92017c01b02ba081414d854f0e561de4380877f009e06fc265829500020c74190802f06aa02cc003834d169a1f844f4858f13c2059418481cf17ca09841618b7d07c607f2000c01b040a021c14d802f02ba08d4190801f041e0d841978063010a162c03b85950b26025c1b3854f058a000414a89cd17ca1e2c641805b0efd02b6260838f09f20634038409b882e013204bc4c10a0e14d41c584e702e60e3c038408586c2006c102815d062a0f040174071882e043c038407388d6105c038c2d70102081a031c01b011d01162ca8292807b13042d780848077018c29a401b808a30ec1b1803b005e09a4038886305320a5c10781f110ca021c3cf819506aa0b6c01e844f0c5e00cc1bb8ba700361dcc2ca875903b201cc2e2403d841e04440228c3b06c600bc134807110c6083c0f88865058a021c5d3841107f61dac3b7846b129a0d9c525858b007a2162022c03b005e09a4107828906aa08ac022407987520e9c1834071805e09a41aa820f003e00ec144885900d31a0458c8645044a28ca031c36b00bd016e09181830402039c21681a50d91013608781528077083c0178269003e0d541b1804d10c600ec5d383770c12216420781490e26298405d811700b609d201dc76b129a00bc134804d10c607c4432803b06aa21641e08a75155101361b1804d089211141aa802f04d221640a4820f0c5a00ec031876d12b632ac20b839307ba00cc25183f506d62b92031c20f022a0d8a026c02f04d2083c0f888650c320d8c31a811f0efd00ee107802f04d20d54115803b008b1da442c403b805e09a442c8363005e09a43cf81f110ca042c1aa8063059e05241bb82b300e210440438863195218cc31a838708a22da430483fb0eda1dac381894d134e09fc51c8a4b12d2048c0fc8044803f00bc10783550a7e01a400f822b0076013403c837704d207c4432886310b21da41448a4f06c60f343bf409589a2135c25981d503cd01e60478355041e007c034841704561da453d868901d212740a4804d0c02174c2558587026e0f242e784cf05b220ac0d68bab02b601e2037c0c5006e101a026c22b12fa19fc04a403b8082147c03781eb0365007e034820f06aa007c077840f0076026c047403b842201a400f8015003e04142f685f1011e148c077840f01c20cbc1b080690422) (q (ReplayFast.packedGroup 6 0x89459d82e8804f0454000801f0372260c3b5894d0eda1d2c4ad80691196042c07b8027072600ec017853f03c200e2017c36b00ba13043b5894d0eda256c0178535088a162c046403b864e00ec0e9401f803e2fc4024800118260104286811d082e0204056859f0342077c3c5839b072e11ac2c5806f00360b5a020c0010a1a2f840e28a5d0081012604e801f8002042c00f8663001e010c03c80a70d12052420b8048814f007c069407981c609bc0934075813e1dfc02786fd15d230b200fc001026e01a446580010a1a01d40538119045601e416b810b003e17e42cf89ab066a1fec0068a850ea210342c58ca308d60a244fa878b12b631dc08a40a7818e00dc61c85a70fa5007e03a801f022901d6000818d0345007e00081190456030c286801f00f2029c2d3800d0ff626f41c7818f016e01d412c817905be071c2ea40a785ae042c05383350ff610342c5846b07ca064445240a7800202dc05383ed00f732a40d440798002143403d85a5066e266c03c860b0b6a1fec4cb83070bf2177461c80b7014e0f1c09f80f283c30a243d241479826051c0eacb5904da16a20a3c001092a147c17e411d823a09b409340d983be1e6203fc3df00fd012606c80c700aa088c17882ef05122edc15980490c0104de0008417029212741868147026e0b645db83cf0d5618020a3c001028e0c320dbc4f30ca905960db802a818b03140be8aa081ab05241ee841703aa128c62f835a808f000428380d51036059402341cf80022c3c151803881e300041c980f1082e008207bc76d0e4e03dc4a181ce8233000407d817d02321fa42ba40b581a202d20eec195030a0f040814185835a15444668c89193228140ee4103820606120efc5510e82256c3d28a31052221f4442836d10fd04c62f188a68047252c0114057888a0c740988393075e015c1ee83f518be105c25041dd862202520eac4170292301c0d941d380020e4c260844680af30342a788c4804f053446088c51186015c01341cf919601b446241c98a260ccc1c282d707a903de3d788b100da22aa020c00107a2108417d8041044e0d5c1cc80f6838b00041e8850b0842010424a83ff05820cb40e280b7050907162d382210019033e06780868383052433a847f082e022c5dc8ba48373003c00040878f7a021c455406780ce23120dbc3a302d906ce0a4841701b106c63d1806d10e906be2288299141506b61228000835715541df815c83030b240c040718a0e00cc5f38070835300ac0cfc449114901962828065157e0ccc20d89250b6e090c20540538726014a0cec299089a282a0cbc1bb033503362d1867103ca0f4412080cd0a29064630189f483130e4c20b81e9006e020a0c0c46f0ced0046008828e80c70044031405b8022016a0bdc01103e9001e003818882e7001c10c409f8022027a0b7c0110479032600380c882db001c278416b800e13d20b2c0071429057e003834a82bb00442c0415b80222ff20acc00703bd054e0038be882a3001c564414d8022300a0a2c0071795050e00889d0827f001c586413d80222a4a09dc01112d104e60088742826b00444914133800e1f12098c007065504b600882808257001c10d4127800e21e208fc00704090476003888c8237001c4574117800e238208ac0071191044600388e88203001c44f40ff80220a1a07ec011124d03de003858681df001c46940e9802218da071c0071095007e29f801f0aa10386286853f0aa2166c5a340b987a22bca05ac50d0b4619cc11589bd0bc20ea432c40878216021c30440ad8b361434056408780061db2041c3dd0726101a018c4030a1600c42d385b480770dcc071401387ba004a008c087000f02d40008083000e1a0401d80108107020c05ac08f0076034a034c00f014900ee01d800104a6001a01dc03b00d2023a01dc03b0496001a057c1430172036a01dc03b016a232a01dc001007602d405780d390de09bc420405784f6165a01dc03b016a230201dc0b5000e0004007803b014a2d7a01dc0070002003c05a886f112a09bc42080a50c1222943b5894d07820b1c2c5844500760f6c101403d8a26293201dc007054a130402b82c7007a0fac2cf88eb0075033e4558411113502d60348001000e1a04008406980d20002058c8ab082200cc44d4069800e0a9403440a184de211a008c149002101a602b8068806b22a43bd8596800f000401a808f082e001a01ac0a1081e0274003c0070cce15dc5d9803505a6100c1d640a18142025c057c0fb0af6085a050c09d000e199c050815f08c62cda050cbbd000e0c7460883db0aee1dc4050838906f2125c480860902c608cc3b682af04b50286003847f000e0c7460883db0aee199c3b88301088a190402e83950356129c1c48379092e2404067816306f902760578882800f001c0478007110602bc003c007010715dc0004007800e020c18f4007800e00cc6094083800e00cc209402187260f74202401d8666298a009c3931205001e04e8013000e0c7c57d85070811006613582ba8027001c051831f0572000404e8019003a103c010808316160ab4155846101420b5400940a188fa16bc1b283c314b5020e00c84c10c7e190c5198461093201342fe82d7002e30c40e080e8809b17ec0fb4021803215bc4848a33055a02e40a2811b0042010c097810101a604b407b80a08043) (ReplayFast.packedGroup 6 0xb140a08027032a11a41e0844f08a21e343c5804f12b6017c5274029800600bc0474027803e019c001853f0a9e00e40a040258006019c00f81410326005422481428043000c013401f800a000c14d4005800a12e4280801f00f600842d1823f019a23bc01d8aa1020a06da010c003003e0cbc01480050a02009401d80a300f60c7c0398020805301ec002850109720622012c03100f5007e03d800502321404018804900760ec2002c067000601ec0c9801f089205040188015005200ac3bf804f000a1f84168400580f6001401240298006001403d815f004b02b404b40218006019c0c9844913c900161508067000600840c9801f089201ec0188015159e0014028877f01d20a24018830d00861a243b481490366088c17580c705b100860018067000a064c00f844907b6103c03d868900620a840a48015004202a41fc80510efe03a4144876905d60c34111804318a60152010c1490062036c09b8042800b019c001815f00f603842cd853f0d1202e402180050146130415d801f032606cc03a80c7030e0d4c6198154803f000c03d801f063e05040188393082e00540108083066e0cd406380371872026c2778029004a0d3403640298b4e0c7461a8bb105aa024a00fc07b07ba1a240a48417020e12941e78029003e08a43b4407b8006023a03cc06705220adc072812c80eb019c3448149036602f40638ae900aa1bec111895b04720bc2037c06700d2113c22880ea80db019c5b983a280d3000c19040678006047a030c46f059a19da000c0af0001017e0d6809480af186c000405381120002026c5f70001012640b80008083167c000403b8c72000201cc0fb000100d60648000804f0d24000401f976e0002007c2570001003612f8000801305dc00040038012304c004811d0002003417d817d001e007c0008003063a112418b860905121db412f872703c5007e0078009082223c45ac400f80123042006c00918260024001831d023a00cc0078389075e153c006816516b203043bf400f801200cc08e8003000a007c0a3800e803f002404e400d801218243b6895b00060c74043815b001a05b2007c00901b100365ab81308013002403c8001001a0024001831d001e00d401c83db0892104401386750292007c50f8317060a0a240b080ed0db9009e00480d2801b002403c800900060c740dc803500721124208801f001a192c5df401f8542000a004c0010006030c0048027000603440008003063a067c06180a5003e18243b6872712b6282c1448b2301521e54452401f800200240618003003e009e0e08114803f0004061800900060704001831d014a019c03d40098002030c05a80038006304c000800302160d1c5f8811d001205f417d81a10972141c07d8a1b154217ec29f838b07ee0bb42c5818f072e11a43c5844512b630340b2807f07e900260018033001207544dd40098006047400f838900660ebc2a7876d12b6056c0b28056800700040048003003e198c00780d3006a00e45d38027000205240308043082e035405781290796008a01cc83b04de21a201ac1091079009e0068079036201b4137879a804700045db805f02fe095c2fd8817009a099c23e810f0682087417381ef161e0212006c0a110e9002e000814900162d0425d8417015e0224587831a8013000400f8003001e04bc02180790cc601840048149082e205c04081b301b6022405e80c700460034067807d066e009c27e86090b161dac3c981b0801b0004006891d193608c412a82e6804f0004097881700fa0cdc1da8c8709fa19440c382e30b16069c179825702e61114144815d00ea1ab419d88688047000420b80d507260084014833702ea08c404d400981a6000e000801f018600240a480230216000c0998111024e0544077811b02d6045c080823b08222e9c05d876d0ed61d04381894d02a6004409d802f07b6060410482031882055c21480d701fe07344d340238002030c25c850701f6286c0be8aa1039e03241cc83f716761232001c0010186002420b80030972141c0624003800206b40618195003e000c46a88b111420374471854f08222e9c013864b0eda0a6422787410129000e000801f018600240ca810b007218243b6876b0e821c9c4ad894d0006008c036802f006a040c0a681af030a0f02001c0010186007c01c86090eda1d044ad876b129a1c9c004810b0f7a22ac00181af005e07740a640398002007c0618009082e065416d80b100721e343c5878f009e256c3ac803b07ba0e4c0108083005e085419a8337029a003461c828902e2062c0658c4a807700ec5c484110a9e225a01dc1ad13c6008c44888a70a9e208c3d282990896025419d85bf0b8a16540ec402f87ba00ba01cc001003e02c4061810b007200d41ae8411150621a201cc0010216007c0588add01860024291803908221eac44b88690a9e08ec16283c10d8e11ac017818100c62e2402284b3034a1de437580e70e02052c07f40398012105c086810b003e02c456e81950f5e1dec43588a70cee04d409d823b0a9e11ac2c5802f0302011403586e700721dfc3bc804f0dfa016c380814f04c603fc05e81b5064a101a01ccb5d1046067422580ea805f0004061803b0796014a013c60912ba1e92004c001003e04ac01384b90012141c07d8a1b02fa24ac0e780c907320be402f8bb707ee))) (q (ReplayFast.packedGroup 5 0xe7c0dd803f01f21c84092834f0131003e000801f0006001c033800d00d200240c981410892027c3bf804f0576003c2f5834d02860c2c4ed87790e0216442c78011063e01e45f182b502d2039c0cb817a8023000c00280d1011d003e00680670002000c0038193069a018c001834e801b0c74002400b8c8e001600080050006001c03380a300ee0aec197800b03261124105400b800a0004003806700060cbc051807700162dd418f400b800a00040018067003e001c004806900160cbc15d80a300ee0d3c54182c50f1a1e2c3c784690dfa256c3ac844513c629541448299032601bc09e844f03b603d438d800f064600340df8a0901be316c1de835f0306214c25b819b017e0664574400f8002001425c8021007200d4023400b8002019c0348007003e000c0048005069a050419782bb014601dc54182c50f1609f42348c9312b60bd41bf814d16ba0a64025871f06be0e7450440098002000c16840078002019c0028003083900060038097000602cc00380970006028c15d832f002601ec1628015000e010c008841700022c3c001800500f6004c05182bb065e0b1400a800b000e010c00884c1082e05240d98001018e069c0118019002e002402b8041001e26e41c5839105ca14e40e1810e8033017406381a700a605541b482788017001c021800b0021005600180670326112403380070022141402684c1157e10542c584e10a7e11a2009c07b01e200460018011000e0c8c03d84cf00320c7a008c00300d2019c00f80a30282153c00383230a46064c00881bf002a004c1ed8449171200945bc877f0ef217cc25884b30242037c02780510e0211b42378167152e0fe40ab806b005a024405580d70dde06ac578864901fd004e0088005000e04bc2608393009217f2008c01f000601a403380a3032605042a7800d17121de4387894d0efe001c19182bb065e0d3c16286c70782037c09d808f08d6016c2c589030cfa00741ac8bb4801b000c009808e800f001400885ad001a141c01c811307ee006c0e783b7000d0036033801f000600140a080110b5a0c7401384c103260f6c224802b0efe013c0288029037e005409c8a9707f2023c20781630152133c086847f001a056402c8144805300442d6803c802300140338003002200e40e7831f065e041428380a3004e13045ba808f0b16265c0e48aa08023000c00f806900ce00a40a080a3004e148c0c983db17121dfc3bc894d0e020aec197834f058a00441e086c702de018409d804500b61bac4d380ff052e06f2014c01f0006019c01980a3004e0aec1978193002a00bc2ca859300520c7c5b58be30246075a017c00300ce) (q (ReplayFast.packedGroup 2 0x2e001800b000212e42c582bb00220c7c13583230a0e04143fd892a801b019c00680030892064a005c00500ca0006001800d00020d34012800100ce003400f80070012002c03480030282064c224809f0efe013c5a6800f0f021d6462d81d10e9a03f40f9834d02860c2c0ae83810f0a1de41ed83390396) (ReplayFast.packedGroup 1 0xe007c0048067000a000c0068001141e1e043ac800b02ba0eec047800f063e27cc191811300e1003e002847f0115))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h64 h76 h91 h106 h107 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),(R u107 Z2209 107),(R u57 Z3003 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4093,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u29 Z1451 29),(R u107 Z2415 107),Z3306⟩,⟨(R u6 Z650 6),(R u65 Z1682 65),(R u115 Z2674 115),Z3589⟩,⟨Z892,(R u6 Z1918 6),Z2801,Z3877⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4005,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1196,(R u76 Z2267 76),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z405 65),Z4112,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1518,Z2482,Z3325⟩,⟨(R u7 Z700 7),Z1742,Z2699,Z3690⟩,⟨Z984,(R u7 Z1968 7),Z2836,Z3908⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4040 u48 48),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1252 121),(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z499 u12 12) u43 43),(R Z4140 u48 48),(R (R Z499 u12 12) u43 43),(R (R Z499 u12 12) u43 43)⟩,(R u29 Z1545 29),(R u121 (R u115 Z2525 115) 121),Z3385⟩,⟨Z775,Z1828,Z2754,Z3776⟩,⟨Z1037,(R Z2033 u48 48),(R (R Z2881 u52 52) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4060,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u28 Z1329 28),Z2369,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,Z1627,(R Z2589 u122 122),Z3489⟩,⟨Z840,(R Z1875 u5 5),Z2781,Z3837⟩,⟨(R u70 Z1093 70),(R u57 Z2081 57),Z2910,(R Z3958 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1152 71),(R (R u107 Z2220 107) u123 123),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4098,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1481,(R u107 Z2420 107),Z3310⟩,⟨(R u70 Z664 70),Z1696,(R u115 Z2678 115),Z3596⟩,⟨(R Z921 u51 51),(R u70 Z1935 70),Z2805,Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4009,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1204,Z2280,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z421,(R Z4118 u106 106),Z421,Z421⟩,Z1523,Z2486,Z3337⟩,⟨(R u71 Z714 71),(R (R Z1772 u43 43) u51 51),Z2706,Z3710⟩,⟨Z993,(R u71 Z1993 71),Z2840,Z3914⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4045,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u28 Z1283 28),Z2335,Z3231⟩,⟨⟨(R u76 Z554 76),(R Z4145 u48 48),(R u76 Z554 76),(R u76 Z554 76)⟩,(R u29 Z1550 29),(R u121 Z2532 121),Z3408⟩,⟨(R u76 Z784 76),Z1841,Z2760,Z3801⟩,⟨Z1057,Z2045,Z2888,Z3938⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4065 u91 91),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u28 Z1379 28),(R Z2381 u106 106),Z3294⟩,⟨⟨(R Z602 u5 5),Z4167,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1635 u92 92),(R u115 Z2623 115),Z3517⟩,⟨Z860,Z1884,Z2785,Z3854⟩,⟨(R u70 Z1100 70),(R u121 (R u107 Z2106 107) 121),(R u57 Z2921 57),(R Z3964 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,Z2237,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z373 1),(R Z4102 u106 106),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u29 Z1485 29),(R u107 Z2425 107),Z3314⟩,⟨(R u70 Z673 70),Z1707,(R u115 Z2682 115),Z3635⟩,⟨(R u115 Z937 115),(R u70 Z1944 70),Z2810,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z442 u12 12),(R Z4122 u106 106),(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1532 u93 93),(R u57 Z2496 57),Z3372⟩,⟨(R u71 Z727 71),(R u115 Z1778 115),Z2722,Z3735⟩,⟨(R Z1002 u92 92),(R u71 Z2000 71),(R u115 Z2845 115),(R Z3918 u106 106)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4050,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1301,Z2348,(R Z3236 u64 64)⟩,⟨⟨(R (R u76 Z574 76) u92 92),Z4150,(R (R u76 Z574 76) u92 92),(R (R u76 Z574 76) u92 92)⟩,Z1570,(R (R Z2562 u52 52) u58 58),Z3415⟩,⟨(R u1 Z798 1),Z1848,Z2765,Z3823⟩,⟨(R u6 Z1069 6),Z2054,Z2898,Z3947⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4070 u91 91),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u28 Z1386 28),(R (R Z2404 u43 43) u48 48),Z3298⟩,⟨(R (R Z627 u69 69) u93 93),(R Z1639 u92 92),(R u115 Z2632 115),Z3545⟩,⟨Z873,Z1892,Z2790,Z3861⟩,⟨Z1110,Z2130,(R u57 Z2926 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3999 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1184,(R u107 Z2257 107),(R u57 Z3106 57)⟩,⟨⟨Z391,Z4108,Z391,Z391⟩,(R u29 Z1491 29),Z2464,Z3318⟩,⟨(R u70 Z679 70),Z1722,Z2687,Z3656⟩,⟨(R u28 Z956 28),(R u70 Z1950 70),Z2821,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4035,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1225 57),Z2320,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u76 Z459 76),Z4136,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u29 Z1538 29),(R u121 (R u115 Z2516 115) 121),Z3378⟩,⟨Z735,Z1799,(R Z2750 u125 125),Z3756⟩,⟨(R u29 Z1019 29),Z2005,(R u115 Z2850 115),Z3926⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4055 u48 48),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1318 u92 92) u122 122),Z2358,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R u76 Z578 76) u92 92),Z4159,(R (R u76 Z578 76) u92 92),(R (R u76 Z578 76) u92 92)⟩,(R (R Z1586 u91 91) u93 93),Z2570,Z3445⟩,⟨(R u65 Z824 65),Z1852,Z2770,Z3829⟩,⟨(R u6 Z1077 6),Z2064,Z2906,Z3954⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4075 u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 (R Z1400 u12 12) 28),Z2411,Z3302⟩,⟨Z633,(R u65 Z1670 65),(R (R u115 Z2642 115) u123 123),Z3572⟩,⟨Z882,(R Z1902 u69 69),Z2794,Z3873⟩,⟨(R u7 Z1126 7),(R Z2142 u58 58),(R u121 Z2943 121),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3983,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R u107 Z2214 107),(R u57 Z3012 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4094 u48 48),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u29 Z1452 29),Z2416,Z3307⟩,⟨(R u6 Z651 6),Z1687,(R u115 Z2675 115),Z3591⟩,⟨Z894,(R u6 Z1923 6),Z2802,Z3878⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4006,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1198,(R u76 Z2268 76),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z408 65),(R Z4114 u106 106),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1519,Z2483,Z3328⟩,⟨(R u7 Z701 7),(R Z1743 u106 106),Z2700,Z3696⟩,⟨Z987,(R u7 Z1978 7),(R u115 Z2837 115),(R Z3909 u91 91)⟩⟩,⟨⟨⟨Z190,Z4041,Z190,Z190⟩,(R (R Z1263 u91 91) u93 93),(R Z2328 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u76 Z501 76),(R Z4142 u48 48),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u29 Z1546 29),(R u121 (R u115 Z2528 115) 121),Z3386⟩,⟨(R u76 Z777 76),Z1831,Z2755,Z3778⟩,⟨Z1043,Z2039,(R (R Z2884 u52 52) u64 64),Z3934⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4061,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1348,Z2371,Z3291⟩,⟨⟨(R u29 Z590 29),Z4164,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1628,(R Z2591 u122 122),Z3491⟩,⟨Z845,Z1880,Z2782,Z3839⟩,⟨(R u70 Z1095 70),(R u57 Z2083 57),Z2911,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1153 71),(R (R u107 Z2221 107) u123 123),Z3095⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4099,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u29 Z1482 29),(R u107 Z2421 107),Z3311⟩,⟨(R u70 Z667 70),Z1701,(R u115 Z2679 115),Z3613⟩,⟨Z925,(R u70 Z1938 70),Z2806,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4010,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1207,Z2283,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z428,(R Z4119 u106 106),Z428,Z428⟩,Z1525,Z2487,Z3339⟩,⟨(R u71 Z720 71),(R u107 Z1774 107),Z2707,Z3712⟩,⟨(R Z998 u92 92),(R u71 Z1994 71),Z2841,Z3915⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4046,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1286,Z2337,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z555 76),(R Z4146 u48 48),(R u76 Z555 76),(R u76 Z555 76)⟩,Z1552,Z2541,Z3410⟩,⟨Z789,Z1844,Z2761,Z3803⟩,⟨(R u6 Z1063 6),Z2048,Z2893,Z3942⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z4066 u91 91) u106 106),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1380 28),Z2382,Z3295⟩,⟨Z610,(R Z1636 u92 92),(R u115 Z2626 115),Z3519⟩,⟨Z863,Z1886,Z2786,Z3858⟩,⟨(R u70 Z1102 70),(R u121 Z2107 121),(R u57 Z2922 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3993 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R u107 Z2254 107),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),Z4104,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u29 Z1487 29),(R u107 Z2427 107),Z3315⟩,⟨(R u70 Z674 70),Z1710,(R u115 Z2683 115),Z3641⟩,⟨(R Z945 u91 91),(R u70 Z1946 70),Z2814,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1216,Z2301,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z443 u12 12),(R Z4132 u48 48),(R Z443 u12 12),(R Z443 u12 12)⟩,Z1534,(R u57 Z2497 57),Z3373⟩,⟨(R u71 Z729 71),(R u115 (R u107 Z1780 107) 115),Z2729,Z3739⟩,⟨(R Z1003 u92 92),(R u71 Z2002 71),Z2846,Z3922⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4051,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1303,(R Z2351 u48 48),Z3237⟩,⟨⟨(R u76 Z575 76),Z4151,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1581 u91 91) u93 93),(R (R Z2563 u52 52) u58 58),Z3417⟩,⟨(R u1 Z802 1),Z1849,Z2766,Z3826⟩,⟨(R u6 Z1071 6),Z2059,Z2899,Z3948⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4072 u91 91),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1388 28),(R (R Z2407 u43 43) u48 48),Z3299⟩,⟨(R (R Z630 u69 69) u93 93),(R u1 Z1647 1),(R u115 Z2636 115),Z3546⟩,⟨Z875,Z1895,Z2791,Z3862⟩,⟨(R u7 Z1113 7),(R Z2138 u58 58),(R u57 Z2927 57),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4000 u48 48),Z35,Z35⟩,Z1189,(R u107 (R u76 Z2258 76) 107),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z396 65),Z4109,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1494,Z2469,Z3319⟩,⟨Z682,Z1725,Z2689,Z3661⟩,⟨(R u28 Z962 28),(R u70 Z1951 70),(R u115 Z2833 115),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 (R u29 Z1229 29) 57),(R Z2323 u125 125),Z3198⟩,⟨⟨(R Z472 u106 106),Z4137,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1541,(R u121 Z2519 121),Z3380⟩,⟨(R (R Z761 u12 12) u48 48),Z1810,(R Z2751 u125 125),Z3757⟩,⟨(R u29 Z1022 29),Z2011,Z2856,Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1319 u92 92) u122 122),Z2359,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z4160,(R (R u76 Z579 76) u92 92),(R (R u76 Z579 76) u92 92)⟩,Z1587,Z2580,Z3446⟩,⟨(R u65 Z828 65),Z1860,Z2771,Z3830⟩,⟨(R u70 Z1086 70),(R u57 Z2070 57),Z2907,Z3955⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4076 u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u29 Z1430 29),Z2412,Z3303⟩,⟨(R u6 Z635 6),(R u65 Z1673 65),(R (R u115 Z2644 115) u123 123),Z3574⟩,⟨Z884,Z1905,Z2796,Z3874⟩,⟨(R u7 Z1130 7),(R Z2143 u58 58),(R u121 Z2944 121),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1148 71),(R (R u107 Z2217 107) u123 123),Z3052⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4095,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u29 Z1453 29),Z2418,Z3308⟩,⟨(R u6 Z653 6),Z1693,(R u115 Z2676 115),Z3593⟩,⟨Z896,(R u6 Z1924 6),Z2803,Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4007,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1200,(R u76 Z2269 76),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u65 Z411 65),(R (R Z4115 u48 48) u106 106),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1520,Z2484,Z3333⟩,⟨(R u7 Z704 7),(R Z1744 u106 106),Z2701,Z3707⟩,⟨Z989,(R u71 Z1988 71),(R u115 Z2838 115),(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4043,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1269,Z2329,(R Z3210 u122 122)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),(R Z4143 u48 48),(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R u29 Z1547 29),(R u121 (R u115 Z2529 115) 121),Z3388⟩,⟨(R u76 Z778 76),Z1837,Z2758,Z3780⟩,⟨(R (R Z1051 u69 69) u93 93),Z2042,(R (R Z2885 u52 52) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4062,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1376 28),(R Z2377 u106 106),Z3292⟩,⟨⟨(R u29 Z596 29),Z4165,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1629,(R Z2592 u122 122),Z3495⟩,⟨Z854,Z1881,Z2783,Z3840⟩,⟨(R u70 Z1097 70),(R u121 (R u107 Z2102 107) 121),(R u57 Z2919 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R (R u107 Z2222 107) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4100,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u29 Z1483 29),Z2422,Z3312⟩,⟨(R u70 Z668 70),Z1704,(R u115 Z2680 115),Z3619⟩,⟨(R u115 Z928 115),(R u70 Z1940 70),Z2808,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,Z2289,Z3158⟩,⟨⟨Z431,(R Z4120 u106 106),Z431,Z431⟩,Z1526,Z2488,Z3341⟩,⟨(R u71 Z723 71),(R u115 Z1775 115),Z2713,Z3713⟩,⟨(R Z999 u92 92),(R u71 Z1997 71),(R u115 Z2843 115),Z3916⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4047,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1294 u58 58),Z2339,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z564 76),Z4148,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1553,Z2547,Z3412⟩,⟨Z792,Z1846,Z2762,Z3806⟩,⟨(R u6 Z1065 6),Z2049,Z2896,Z3945⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4068 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1382 28),Z2396,Z3296⟩,⟨Z613,Z1637,(R u115 Z2627 115),Z3521⟩,⟨Z866,Z1889,Z2787,Z3859⟩,⟨(R u70 Z1103 70),(R u121 Z2109 121),(R u57 Z2923 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3994 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1170,(R u107 Z2255 107),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u1 Z377 1),(R Z4105 u48 48),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u29 Z1488 29),Z2432,Z3316⟩,⟨(R u70 Z676 70),Z1716,Z2684,Z3645⟩,⟨Z951,(R u70 Z1947 70),Z2815,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4032,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1220 57),Z2303,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z448 76),Z4133,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u29 Z1535 29),(R u57 Z2505 57),Z3375⟩,⟨(R u71 Z730 71),(R u115 (R u107 Z1786 107) 115),(R Z2747 u125 125),Z3746⟩,⟨Z1004,(R u71 Z2003 71),Z2847,(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4052 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1312,(R Z2353 u48 48),Z3246⟩,⟨⟨(R (R u76 Z576 76) u92 92),Z4152,(R (R u76 Z576 76) u92 92),(R (R u76 Z576 76) u92 92)⟩,(R (R Z1582 u91 91) u93 93),(R (R Z2565 u52 52) u58 58),Z3425⟩,⟨(R u1 Z811 1),Z1850,Z2767,Z3827⟩,⟨(R u6 Z1074 6),Z2060,Z2901,(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4073 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1390 28),(R u107 Z2409 107),Z3300⟩,⟨(R (R Z631 u69 69) u93 93),(R u1 Z1658 1),(R u115 Z2639 115),Z3564⟩,⟨Z876,(R Z1900 u69 69),Z2792,Z3866⟩,⟨(R u7 Z1118 7),(R Z2140 u58 58),(R (R u57 Z2929 57) u58 58),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4001,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1191,(R u107 (R u76 Z2259 76) 107),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z399 65),Z4110,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1499,Z2471,Z3320⟩,⟨Z686,Z1731,Z2691,Z3663⟩,⟨Z980,(R u7 Z1962 7),Z2834,Z3906⟩⟩,⟨⟨⟨Z141,(R Z4037 u106 106),Z141,Z141⟩,(R u57 (R u29 Z1234 29) 57),(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,Z1543,(R u121 Z2522 121),Z3382⟩,⟨(R u76 Z771 76),(R Z1823 u52 52),(R Z2752 u125 125),Z3763⟩,⟨(R Z1027 u5 5),Z2017,Z2859,Z3931⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4058,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1320 u122 122),Z2363,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,(R Z1611 u64 64),Z2583,Z3472⟩,⟨(R u65 Z830 65),Z1869,Z2776,Z3833⟩,⟨(R u70 Z1089 70),(R u57 Z2072 57),Z2908,Z3956⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4090,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u29 Z1433 29),(R u107 Z2413 107),Z3304⟩,⟨(R u6 Z641 6),(R u65 Z1676 65),(R (R u115 Z2645 115) u123 123),Z3575⟩,⟨Z886,(R u6 Z1912 6),Z2797,Z3875⟩,⟨(R u71 Z1139 71),(R u107 Z2198 107),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3985 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1150 71),(R (R u107 Z2219 107) u123 123),(R u28 Z3062 28)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4097,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 Z1454 29),(R u107 Z2419 107),Z3309⟩,⟨(R u70 Z661 70),Z1695,(R u115 Z2677 115),Z3595⟩,⟨Z898,(R u6 Z1925 6),Z2804,Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4008,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1202,Z2276,(R u57 Z3122 57)⟩,⟨⟨Z417,(R Z4116 u106 106),Z417,Z417⟩,Z1522,Z2485,Z3335⟩,⟨(R u7 Z706 7),(R Z1745 u106 106),Z2704,Z3708⟩,⟨Z990,(R u71 Z1991 71),(R u115 Z2839 115),Z3913⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1275,Z2334,Z3211⟩,⟨⟨(R u107 (R u76 Z507 76) 107),(R Z4144 u48 48),(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R u29 Z1549 29),(R u121 Z2531 121),Z3390⟩,⟨Z781,Z1839,Z2759,Z3782⟩,⟨(R (R Z1055 u69 69) u93 93),Z2043,Z2887,Z3936⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4064 u91 91),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u28 Z1377 28),(R Z2380 u106 106),Z3293⟩,⟨⟨(R u29 Z599 29),Z4166,(R u29 Z599 29),(R u29 Z599 29)⟩,(R Z1634 u92 92),(R Z2593 u122 122),Z3505⟩,⟨Z858,Z1883,Z2784,Z3841⟩,⟨(R u70 Z1099 70),(R u121 (R u107 Z2104 107) 121),(R u57 Z2920 57),(R Z3963 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),Z2223,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4101,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u29 Z1484 29),Z2424,Z3313⟩,⟨(R u70 Z670 70),Z1705,(R u115 Z2681 115),Z3620⟩,⟨(R u115 Z931 115),(R u70 Z1941 70),Z2809,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,Z2297,Z3178⟩,⟨⟨Z440,(R Z4121 u106 106),Z440,Z440⟩,(R Z1531 u93 93),(R u57 Z2493 57),Z3353⟩,⟨(R u71 Z726 71),(R u107 Z1777 107),Z2721,Z3733⟩,⟨(R Z1001 u92 92),(R u71 Z1999 71),(R u115 Z2844 115),(R Z3917 u106 106)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4048 u91 91),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1300,Z2346,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z566 76),Z4149,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1569,Z2548,Z3413⟩,⟨(R u1 Z795 1),Z1847,Z2764,Z3817⟩,⟨(R u6 Z1067 6),Z2051,Z2897,Z3946⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z4069 u48 48) u91 91),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u28 Z1384 28),Z2398,Z3297⟩,⟨Z619,(R Z1638 u92 92),(R u115 Z2630 115),Z3524⟩,⟨Z868,Z1890,Z2788,Z3860⟩,⟨Z1105,Z2124,(R u57 Z2924 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3998,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,(R u107 (R u76 Z2256 76) 107),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u1 Z386 1),Z4106,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u29 Z1490 29),Z2462,Z3317⟩,⟨(R u70 Z677 70),Z1720,Z2686,Z3653⟩,⟨(R u28 Z953 28),(R u70 Z1949 70),Z2820,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4033 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u29 Z1223 29) 57),Z2304,(R Z3183 u58 58)⟩,⟨⟨(R u76 Z450 76),Z4135,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u29 Z1537 29),(R u57 Z2506 57),Z3376⟩,⟨(R u71 Z732 71),(R u115 (R u107 Z1789 107) 115),(R Z2748 u125 125),Z3754⟩,⟨(R u29 Z1013 29),(R u71 Z2004 71),(R u115 Z2849 115),Z3925⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4054,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1317 u92 92) u122 122),Z2357,Z3247⟩,⟨⟨(R (R u76 Z577 76) u92 92),Z4158,(R (R u76 Z577 76) u92 92),(R (R u76 Z577 76) u92 92)⟩,(R (R Z1583 u91 91) u93 93),(R (R Z2567 u52 52) u58 58),Z3441⟩,⟨(R u65 Z821 65),Z1851,Z2768,Z3828⟩,⟨(R u6 Z1076 6),Z2061,Z2903,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4074 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u28 Z1393 28),Z2410,Z3301⟩,⟨(R (R Z632 u69 69) u93 93),(R u1 Z1659 1),(R (R u115 Z2641 115) u123 123),Z3566⟩,⟨Z880,(R Z1901 u69 69),Z2793,Z3868⟩,⟨(R u7 Z1124 7),(R Z2141 u58 58),(R u121 Z2942 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4002,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1194,Z2266,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u65 Z403 65),Z4111,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1500,Z2473,Z3321⟩,⟨(R u7 Z688 7),(R Z1741 u106 106),Z2692,Z3670⟩,⟨Z981,(R u7 Z1967 7),Z2835,Z3907⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4039,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1251 121),(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,Z1544,(R u121 Z2523 121),Z3384⟩,⟨(R u76 Z772 76),(R Z1825 u52 52),Z2753,Z3775⟩,⟨Z1034,Z2023,(R (R Z2880 u52 52) u64 64),Z3932⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4059,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1321 u92 92) u122 122),Z2365,(R Z3262 u123 123)⟩,⟨⟨(R u29 Z586 29),Z4162,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1617,(R Z2588 u122 122),Z3488⟩,⟨(R u65 Z832 65),(R Z1874 u5 5),Z2780,Z3835⟩,⟨(R u70 Z1091 70),(R u57 Z2074 57),Z2909,(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4091 u106 106),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u29 Z1450 29),(R u107 Z2414 107),Z3305⟩,⟨(R u6 Z642 6),(R u65 Z1679 65),(R (R u115 Z2646 115) u123 123),Z3585⟩,⟨Z889,(R u6 Z1914 6),Z2800,Z3876⟩,⟨(R u71 Z1142 71),(R u107 Z2201 107),(R u57 Z3000 57),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
