import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 14630469718) (lf 11879702701) (lf 11879702701)) (lf 6107537483) (lf 127558852591782)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719513) (lf 8265082710607389065360) (lf 1144045712428351662)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 122060556427418) (lf 1711436586065690684)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 11953940565911115726917) (lf 140202833862815) (lf 3293453))) (node (node (node (lf 1188989885655154697) (lf 3342673) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1387141674337476628) (lf 138553498501216) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315497029) (lf 15638257893)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9150449853405433594024) (lf 121510599237781) (lf 15906513073)) (node (node (lf 4093878293) (lf 13422362641) (lf 4093878293) (lf 4093878293)) (lf 9371810785588483047582) (lf 68725987057741) (lf 1720444884026638398)) (node (node (lf 127005338443943) (lf 109963377180726) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 123710025212113) (lf 3375385))) (node (node (node (lf 1417373) (lf 3490139) (lf 1417373) (lf 1417373)) (lf 104465954168998) (lf 6376005711) (lf 15638012073)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 1423172670715232284) (lf 12617996332616565440534) (lf 2072805)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 106115691421873) (lf 123709890928845) (lf 141304358969569)) (node (node (lf 97318121824393) (lf 15302344804) (lf 97318121824393) (lf 97318121824393)) (lf 40136939708425) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (lf 35737953542185) (lf 16040845519) (lf 15906676909)) (node (node (lf 119307817394327) (lf 16912523388) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472861) (lf 1794139) (lf 16712016089)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 9445602264933595545760) (lf 53332690001951) (lf 3219847)) (node (node (lf 12684992677) (lf 13422477384) (lf 12684992677) (lf 12684992677)) (lf 128107668906183) (lf 130307497435301) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 106114751766697) (lf 16643981398) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 1243022086335823893) (lf 3473779) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 136901614297241) (lf 1744981) (lf 16040960177)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117047) (lf 53332555817045) (lf 17249050861)) (node (node (lf 7084274890716363292816) (lf 109963242962996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747289283) (lf 1008928926708908190) (lf 3244303))) (node (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 16712016103)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559963) (lf 121510330671253) (lf 1153052362330144976)) (node (node (lf 10537361557) (lf 704529) (lf 10537361557) (lf 10537361557)) (lf 35738356260913) (lf 105180088500219139439820828) (lf 140203773386943)) (node (node (lf 1035923583082487942) (lf 123157516910646) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1468220762757857351) (lf 141302345490649) (lf 3162395))) (node (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (lf 104465886920854) (lf 6375989319) (lf 7449976907)) (node (node (lf 18143619768329) (lf 12080685108) (lf 18143619768329) (lf 18143619768329)) (lf 106115557187757) (lf 136903762026697) (lf 1876149)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 141300197744825) (lf 139103322218653) (lf 141304358772929)) (node (node (lf 128104447385737) (lf 17047175294) (lf 128104447385737) (lf 128104447385737)) (lf 44535120437257) (lf 9445746397715736690848) (lf 3309873))) (node (node (node (lf 270353) (lf 3424615) (lf 270353) (lf 270353)) (lf 66524279119913) (lf 53331750395977) (lf 1957999)) (node (node (lf 119307817394313) (lf 10201653272) (lf 119307817394313) (lf 119307817394313)) (lf 9298010295745849426076) (lf 51133398278219) (lf 136904835801273)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 13356277955) (lf 69825364451415) (lf 3482023)) (node (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 114912455598217) (lf 61029942616135) (lf 3309885)))) (node (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 7084346957107568115856) (lf 125358956118106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 66527500754985)) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 101716973658265) (lf 51132995510293) (lf 17248936145)) (node (node (lf 981886983952629915) (lf 12080021521) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911309471) (lf 51133398294605) (lf 16980484285)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 125908377215173) (lf 1843297) (lf 3178773))) (node (node (node (lf 630813) (lf 3408215) (lf 630813) (lf 630813)) (node (lf 1396149973103861782) (lf 139653412798566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 104466222637210) (lf 52232641470487) (lf 1153052362061512880)) (node (node (lf 12684894365) (lf 15033171985) (lf 12684894365) (lf 12684894365)) (lf 35738222010401) (lf 123709890977997) (lf 1153061708313116862)) (node (node (lf 1333122667527872520) (lf 138550679928886) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 127007486189767) (lf 141302345490593) (lf 3178785))) (node (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (lf 31339772813337) (lf 14027448519) (lf 1941613)) (node (node (lf 10330428896601853558792) (lf 13422862408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916399665309) (lf 123709622395033) (lf 25233924200)) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (lf 106115557171377) (lf 9298167940976408625308) (lf 17249050817)) (node (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077023240) (lf 1603340847951945796) (lf 3473717))) (node (node (node (lf 1319057) (lf 3228009) (lf 1319057) (lf 1319057)) (lf 66524816023577) (lf 14027448525) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 1523847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956087) (lf 104576584825608357357895706) (lf 8389615707)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 69825364418639) (lf 3178761)) (node (node (lf 16040452263) (lf 14227783764) (lf 16040452263) (lf 16040452263)) (lf 119311039013001) (lf 1612349146718330950) (lf 3277119)))) (node (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 169328817668149) (lf 139652607492186) (lf 169328817668149) (lf 169328817668149)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184553) (lf 12544200348022960848916) (lf 15906709713)) (node (node (lf 6241361947) (lf 1523729) (lf 6241361947) (lf 6241361947)) (lf 140200551833775) (lf 68725718605853) (lf 69826438225983)) (node (node (lf 1026915284316102788) (lf 138550545711156) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412670170696942895236) (lf 12986944728738600452128) (lf 3211543))) (node (node (node (lf 1679505) (lf 3539287) (lf 1679505) (lf 1679505)) (lf 105015777091751) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 711652314142883974) (lf 3473791) (lf 711652314142883974) (lf 711652314142883974)) (lf 35738221977629) (lf 12617996332616565440534) (lf 2072825)) (node (node (lf 14832607389) (lf 15435874321) (lf 14832607389) (lf 14832607389)) (lf 11806208975238779502624) (lf 139103053766869) (lf 17249067261)) (node (node (lf 97318121824421) (lf 14228602964) (lf 97318121824421) (lf 97318121824421)) (lf 1035941177349128326) (lf 123709890896033) (lf 3293473))) (node (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (lf 66524816023607) (lf 14966972619) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 15033475168) (lf 101715094462613) (lf 101715094462613)) (lf 106115557138605) (lf 1008925627771322520) (lf 206716307046456)) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (lf 141300197728433) (lf 69825498701915) (lf 141303956119745)) (node (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595147973) (lf 195720318328900) (lf 3408183))) (node (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (lf 101717107974313) (lf 123709085556937) (lf 17114718415)) (node (node (lf 1269787) (lf 1106006) (lf 1269787) (lf 1269787)) (lf 1432213955031851038) (lf 121510733373595) (lf 2072701)) (node (node (lf 88521357631641) (lf 125355600674856) (lf 88521357631641) (lf 88521357631641)) (lf 55531042086981) (lf 123710025195727) (lf 3178765)) (node (node (lf 167129056083984) (lf 126458065109076) (lf 167129056083984) (lf 167129056083984)) (lf 8560262138234951729288) (lf 131407143297191) (lf 3408193))))) (node (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 106114751783081) (lf 15033172054) (lf 106114751783081) (lf 106114751783081)) (lf 6107553867) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184567) (lf 5839167571) (lf 16040960233)) (node (node (lf 120409073885339) (lf 16644104312) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117051) (lf 120960977551514) (lf 1711436586065559612)) (node (node (lf 123705863938201) (lf 100067638165556) (lf 123705863938201) (lf 123705863938201)) (lf 112713432342723) (lf 140202699612367) (lf 3326221))) (node (node (node (lf 1188989886728896521) (lf 3375445) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 9150449853405433594008) (lf 14564368581) (lf 17248886993)) (node (node (lf 6241361941) (lf 13422960712) (lf 6241361941) (lf 6241361941)) (lf 9371806279240076607646) (lf 68725987057693) (lf 14093884496544365527102)) (node (node (lf 127005875314855) (lf 116560447045686) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 141302345490653) (lf 3408153))) (node (node (node (lf 1679517) (lf 3178845) (lf 1679517) (lf 1679517)) (lf 104465954168982) (lf 7449747535) (lf 136904835670185)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 1423205656265465884) (lf 123709622493385) (lf 2072789)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 106115691421857) (lf 139103322218709) (lf 141304358969537)) (node (node (lf 128104984289447) (lf 15436562534) (lf 128104984289447) (lf 128104984289447)) (lf 57729796874311) (lf 8302034753247350751392) (lf 3522857))) (node (node (node (lf 927837191354318982) (lf 3539301) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953542169) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 119307280507017) (lf 17046741118) (lf 119307280507017) (lf 119307280507017)) (lf 7084401006900703232156) (lf 52233044189267) (lf 16712016057)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595480224) (lf 69825498701903) (lf 3350935)) (node (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 119310502125705) (lf 15369543845) (lf 3211577)))) (node (node (node (node (lf 106662426886276) (lf 3162439) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879686313) (lf 16912449622) (lf 11879686313) (lf 11879686313)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 1243039678521868309) (lf 3506547) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106115288703145) (lf 51132995625029) (lf 17248936169)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117039) (lf 53332555817037) (lf 17249050813)) (node (node (lf 8264866511433774596240) (lf 116560312827956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377182403) (lf 1144037465621479582) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 15638257865)) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 14832803989) (lf 1153052362330144944)) (node (node (lf 12684861595) (lf 1187926) (lf 12684861595) (lf 12684861595)) (lf 35738356260897) (lf 105181121531399715726917660) (lf 140754603065566)) (node (node (lf 1035927981531652230) (lf 125356540198966) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1468229558850879559) (lf 123710025179297) (lf 3195163))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 1515577) (lf 7449731143) (lf 909421)) (node (node (lf 31338296188951) (lf 12214902838) (lf 31338296188951) (lf 31338296188951)) (lf 106115557187741) (lf 119311307448473) (lf 1745077)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 106115691323553) (lf 8265136760400524181660) (lf 17249050873)) (node (node (lf 101716705222793) (lf 109964048269376) (lf 101716705222793) (lf 101716705222793)) (lf 12101532530700077023300) (lf 9445746396616225063072) (lf 3375413))) (node (node (node (lf 401425) (lf 3457383) (lf 401425) (lf 401425)) (lf 66524279119897) (lf 12396576851988690042896) (lf 8523735143)) (node (node (lf 119309428072601) (lf 11275395112) (lf 119309428072601) (lf 119309428072601)) (lf 9298023808193998979228) (lf 52232909905995) (lf 1153058409375531192)) (node (node (lf 53330676293663) (lf 12483625000) (lf 53330676293663) (lf 53330676293663)) (lf 13624713411) (lf 52232909938719) (lf 3514795)) (node (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 1612349146718330950) (lf 3162431)))) (node (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 57731273269289)) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 1531274456545771588) (lf 17248936113)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 68725718605909) (lf 16980353213)) (node (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 53332690051153) (lf 3195157))) (node (node (node (lf 147339658625040) (lf 3424599) (lf 147339658625040) (lf 147339658625040)) (node (lf 170428060852246) (lf 138555109113976) (lf 170428060852246) (lf 170428060852246)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (lf 12617998490) (lf 47834326425623) (lf 1153051262549885104)) (node (node (lf 14832378013) (lf 15033573472) (lf 14832378013) (lf 14832378013)) (lf 35738221944865) (lf 139103322218715) (lf 1153061708313116862)) (node (node (lf 1333122668064743432) (lf 139650191573046) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 127007486173379) (lf 141302345474265) (lf 3211553))) (node (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (lf 66524279136309) (lf 14966989007) (lf 8389501029)) (node (node (lf 10330428900450345598984) (lf 14228168788) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139100906021045) (lf 136904298930329) (lf 206716307046456)) (node (node (lf 12819112095) (lf 109961363914776) (lf 12819112095) (lf 12819112095)) (lf 106115557171361) (lf 1826911) (lf 141304224555201)) (node (node (lf 8560081976655523119240) (lf 123158187999296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077006856) (lf 195720318353509) (lf 3506485))) (node (node (node (lf 1450129) (lf 3309929) (lf 1450129) (lf 1450129)) (lf 66524279021593) (lf 123709085573321) (lf 17114718439)) (node (node (lf 7969822186296669536392) (lf 12886007872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956063) (lf 104576584825607806998102042) (lf 1040507)) (node (node (lf 87045020344130017658339344) (lf 11274993704) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734412161093) (lf 69825364418591) (lf 3211529)) (node (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769540) (lf 196819964190790) (lf 3309887)))) (node (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 1387141674337476628) (lf 125359358771296) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184537) (lf 1531274456545656852) (lf 15906709681)) (node (node (lf 2214830101) (lf 1523857) (lf 2214830101) (lf 2214830101)) (lf 140200551833759) (lf 53332555767885) (lf 1720444884832075870)) (node (node (lf 1026919682362613892) (lf 139650057355316) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8412670172895966150788) (lf 1585320401457250336) (lf 3227927))) (node (node (node (lf 1286277) (lf 3359067) (lf 1286277) (lf 1286277)) (lf 105015777091735) (lf 1695823) (lf 128108474212521)) (node (node (lf 819738705199775878) (lf 3506559) (lf 819738705199775878) (lf 819738705199775878)) (lf 68723839311925) (lf 1540282755446358038) (lf 2040037)) (node (node (lf 8117414157133615939732) (lf 15436226662) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208975238511067168) (lf 121510733455517) (lf 141304359002337)) (node (node (lf 101716168335525) (lf 1523798) (lf 101716168335525) (lf 101716168335525)) (lf 1646665) (lf 141302345474209) (lf 3375401))) (node (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (lf 31339772715033) (lf 16040714443) (lf 1639378441399468108)) (node (node (lf 119307280507029) (lf 15301910628) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138589) (lf 1117015867454554264) (lf 17249018089)) (node (node (lf 14966579355) (lf 123155503644696) (lf 14966579355) (lf 14966579355)) (lf 141300197728417) (lf 53332690034719) (lf 17248821441)) (node (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 15906709733) (lf 3424567))) (node (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 101717107974297) (lf 14027432137) (lf 17114718383)) (node (node (lf 155033153011739) (lf 14630838362) (lf 155033153011739) (lf 155033153011739)) (lf 1432213954964668446) (lf 122610245001371) (lf 68727732019261)) (node (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (lf 1459212463857270853) (lf 140202833862875) (lf 3195149)) (node (node (lf 167130062790672) (lf 136353669906516) (lf 167130062790672) (lf 167130062790672)) (lf 8560262142083443769480) (lf 130857454854342) (lf 3440961))))) (node (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 11879702697) (lf 15301640278) (lf 11879702697) (lf 11879702697)) (lf 1486237360290627659) (lf 130857387475110)) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 101717107875993) (lf 6107603027) (lf 17248936173)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 106115691372719) (lf 122060489179290) (lf 14020088513050138345532)) (node (node (lf 123708011454621) (lf 12483723316) (lf 123708011454621) (lf 123708011454621)) (lf 117111478853827) (lf 140202699612319) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 126459138850916) (lf 12685058213) (lf 12685058213)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 9150418326558640242840) (lf 14564368533) (lf 17248886961)) (node (node (lf 6241624093) (lf 14227767313) (lf 6241624093) (lf 6241624093)) (lf 1581121) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 12214517814) (lf 127005875364007) (lf 127005875364007)) (lf 56630687899719) (lf 123710025212065) (lf 3490073))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 101167352037526) (lf 5302214727) (lf 9150634525732254580904)) (node (node (lf 13745439023113) (lf 10201636888) (lf 13745439023113) (lf 13745439023113)) (lf 1423205656064065564) (lf 136904298930389) (lf 2072757)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 106115691389105) (lf 123709890928797) (lf 17249067233)) (node (node (lf 101716168335497) (lf 16644522104) (lf 101716168335497) (lf 101716168335497)) (lf 44535120453641) (lf 9445746397716005191840) (lf 3178801))) (node (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (lf 66524816023605) (lf 1712209) (lf 16980484269)) (node (node (lf 101715094446217) (lf 1105937) (lf 101715094446217) (lf 101715094446217)) (lf 9298023808194401697964) (lf 52233044189259) (lf 16711884985)) (node (node (lf 1318945) (lf 139648178307096) (lf 1318945) (lf 1318945)) (lf 9445602264933327044768) (lf 69825498701855) (lf 3416479)) (node (node (lf 15906349229) (lf 123158724870216) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 1062977070777794724) (lf 3178813)))) (node (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 12953460909) (lf 17046683734) (lf 12953460909) (lf 12953460909)) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 106115288703129) (lf 51132995624981) (lf 16040927441)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117023) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 8265006124671624773776) (lf 12080300084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111747322053) (lf 1144037465621381278) (lf 3293455))) (node (node (node (lf 237585) (lf 3539285) (lf 237585) (lf 237585)) (node (lf 34638441930775) (lf 136354877866086) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 15638257833)) (node (node (lf 1252030385236410391) (lf 3506557) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12752224443) (lf 14295802005) (lf 1071986469257216176)) (node (node (lf 14832345243) (lf 14630469649) (lf 14832345243) (lf 14832345243)) (lf 35738356228129) (lf 105181121517887267174711324) (lf 140754603065534)) (node (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (lf 113812943986883) (lf 141302345490641) (lf 3244315))) (node (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (lf 35737953558581) (lf 7449862223) (lf 1007727)) (node (node (lf 18143619751945) (lf 1523845) (lf 18143619751945) (lf 18143619751945)) (lf 139101174472891) (lf 136903762026649) (lf 1135043460841767092)) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (lf 141300197744817) (lf 9298167940976811278492) (lf 141304224751809)) (node (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 12101424440460528091144) (lf 1876069) (lf 3391797))) (node (node (node (lf 663569) (lf 3539303) (lf 663569) (lf 663569)) (lf 35737953443865) (lf 12396644407632502292496) (lf 7449927759)) (node (node (lf 6789122479188201341064) (lf 12080701492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564735) (lf 104576584825608357357961290) (lf 8523849851)) (node (node (lf 35736342732825) (lf 105564391079976) (lf 35736342732825) (lf 35736342732825)) (lf 13624729795) (lf 69825364451407) (lf 3547567)) (node (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 128106595131529) (lf 196819964199015) (lf 3211583)))) (node (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (node (lf 33538930286613) (lf 136354072559706) (lf 33538930286613) (lf 33538930286613)) (lf 6241755211) (lf 66527500738633)) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 1531274456545771540) (lf 16040730801)) (node (node (lf 1946378261) (lf 12214255633) (lf 1946378261) (lf 1946378261)) (lf 140200551866543) (lf 51133398294557) (lf 1153060608667254972)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 7822338331541218279556) (lf 1585320401457348688) (lf 3227925))) (node (node (node (lf 1286289) (lf 3473751) (lf 1286289) (lf 1286289)) (node (lf 1396149973103861782) (lf 139654620758136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 16712016101)) (node (node (lf 100615985504407) (lf 3408255) (lf 100615985504407) (lf 100615985504407)) (lf 12752216218) (lf 52232641372183) (lf 1007699)) (node (node (lf 12684861589) (lf 15301640209) (lf 12684861589) (lf 12684861589)) (lf 11806208975238779568176) (lf 123709890977949) (lf 140203706269886)) (node (node (lf 10920940896786848227336) (lf 12886425664) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 927851487757353094) (lf 123709890961569) (lf 3244321))) (node (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (lf 35737953558569) (lf 16040730831) (lf 7315693645)) (node (node (lf 10330428900450345582600) (lf 1089622) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100906021037) (lf 136903761928345) (lf 25233924152)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 141300197728441) (lf 53332690034775) (lf 17249018081)) (node (node (lf 8560118005452542083208) (lf 125357211287616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455614661) (lf 1603340847951945796) (lf 3522869))) (node (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (lf 94300641436780481776779288) (lf 14027448521) (lf 16040911055)) (node (node (lf 7969822190145161576584) (lf 13422878792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823216672799) (lf 122610379350219) (lf 8523833435)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3227913)) (node (node (lf 1071961176731410598) (lf 123159530176596) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 7969930299079227113608) (lf 131407277777063) (lf 3350935)))) (node (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 169328549208084) (lf 126458870415456) (lf 169328549208084) (lf 169328549208084)) (lf 7315529805) (lf 13282196222757368004680)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614182553) (lf 121510599237829) (lf 17248919761)) (node (node (lf 4093911069) (lf 12885426193) (lf 4093911069) (lf 4093911069)) (lf 7084410014100092207262) (lf 68725987057749) (lf 1720444884832075838)) (node (node (lf 1026919682631049348) (lf 12483739702) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412670172896167501956) (lf 1585320401323032608) (lf 3277079))) (node (node (node (lf 1417349) (lf 3391835) (lf 1417349) (lf 1417349)) (lf 101717107859607) (lf 5436465227) (lf 16712016073)) (node (node (lf 819742003801809030) (lf 3539327) (lf 819742003801809030) (lf 819742003801809030)) (lf 68723839311901) (lf 1540278906820018198) (lf 2040021)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 11806208974138999439392) (lf 139103053766861) (lf 141304359002305)) (node (node (lf 128104447402149) (lf 14631256154) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453701) (lf 141302345441489) (lf 3408169))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 66524279136297) (lf 14966972615) (lf 16980484325)) (node (node (lf 88520954929289) (lf 15436128358) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472885) (lf 1117012018828214424) (lf 17249018073)) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (lf 7121298999747529801888) (lf 53332690001999) (lf 9482770506747171569856)) (node (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 15638241477) (lf 3473719))) (node (node (node (lf 84672462880915) (lf 3342701) (lf 84672462880915) (lf 84672462880915)) (lf 136901614297269) (lf 15101206733) (lf 140203773452495)) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405495) (lf 122060556427466) (lf 68726792364093)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 1459221259950293061) (lf 123710025195679) (lf 3244301)) (node (node (lf 97318524526761) (lf 138552693194836) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443753096) (lf 130857454854310) (lf 3522881))))) (node (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 12953460911) (lf 15435874390) (lf 12953460911) (lf 12953460911)) (lf 113813212455107) (lf 1908841)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 136901614297257) (lf 6107619411) (lf 16040960209)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 106115691372703) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 125907571876035) (lf 1144037465621479630) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685058197) (lf 136354743648356) (lf 12685058197) (lf 12685058197)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405299277976) (lf 14832804037) (lf 15638077617)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 35738356260921) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 819750800968704134) (lf 119858981978166) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630687948871) (lf 123710025179345) (lf 3522841))) (node (node (node (lf 918828892453732484) (lf 3342685) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552431766) (lf 7449731147) (lf 8255299693)) (node (node (lf 31337759301653) (lf 11275378728) (lf 31337759301653) (lf 31337759301653)) (lf 106115557187765) (lf 123709622493337) (lf 1876181)) (node (node (lf 4228112411) (lf 17046839422) (lf 4228112411) (lf 4228112411)) (lf 106115691389089) (lf 139103322218701) (lf 17249067201)) (node (node (lf 128105521160359) (lf 16912957564) (lf 128105521160359) (lf 128105521160359)) (lf 57729796874309) (lf 9445746397716005126304) (lf 3211569))) (node (node (node (lf 139273) (lf 3408231) (lf 139273) (lf 139273)) (lf 31339638497305) (lf 53331750412361) (lf 1135037413527748780)) (node (node (lf 101715631349897) (lf 1187975) (lf 101715631349897) (lf 101715631349897)) (lf 9298023808194401697948) (lf 67626341212251) (lf 141303956185273)) (node (node (lf 35736342749209) (lf 98967321215016) (lf 35736342749209) (lf 35736342749209)) (lf 9445602263833815416992) (lf 52232909938767) (lf 3449251)) (node (node (lf 1062952877965025444) (lf 125357748158536) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 128107132035269) (lf 1892455) (lf 3277117)))) (node (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 12953460905) (lf 123159932829786) (lf 12953460905) (lf 12953460905)) (lf 113263389532354) (lf 66527500755017)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 136902151184565) (lf 46734814781461) (lf 16040927409)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309487) (lf 53332555816989) (lf 16980484317)) (node (node (lf 8265006124671490523280) (lf 119858847760436) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125907840344261) (lf 1144036915530023070) (lf 3326223))) (node (node (node (lf 630801) (lf 3359063) (lf 630801) (lf 630801)) (node (lf 170428463513655) (lf 138553901154406) (lf 170428463513655) (lf 170428463513655)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 1252047977422454807) (lf 3539325) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 104466222637210) (lf 990910679573102740) (lf 1153052362329948336)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 35738356162593) (lf 123709890978005) (lf 140754602934462)) (node (node (lf 1333122668064800809) (lf 136351656640566) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 127007083520195) (lf 123710025113761) (lf 3277083))) (node (node (node (lf 148439304486928) (lf 3375457) (lf 148439304486928) (lf 148439304486928)) (lf 31339772813353) (lf 14027448523) (lf 1630370142700273738)) (node (node (lf 10330428900450345598996) (lf 12885991488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399665325) (lf 136904298930377) (lf 2039929)) (node (node (lf 10805829787) (lf 12483493912) (lf 10805829787) (lf 10805829787)) (lf 141300197744801) (lf 9298154428528259072156) (lf 17249050849)) (node (node (lf 6789194545579406164104) (lf 12885606464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532526851584983048) (lf 59930430971973) (lf 3424565))) (node (node (node (lf 1187977) (lf 3178857) (lf 1187977) (lf 1187977)) (lf 66524816023593) (lf 114912858317001) (lf 8523735119)) (node (node (lf 7969714099905612644488) (lf 12214919222) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211743) (lf 104576584825608357357961242) (lf 1024123)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 111063963566275) (lf 69825364451359) (lf 3383707)) (node (node (lf 12819226791) (lf 139651399532616) (lf 12819226791) (lf 12819226791)) (lf 128107668971721) (lf 196819561537606) (lf 3244351)))) (node (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 1387141674337476628) (lf 138553095848026) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 106115288604825) (lf 1531270608053633044) (lf 17248919785)) (node (node (lf 4093878299) (lf 12215001142) (lf 4093878299) (lf 4093878299)) (lf 140200551866527) (lf 68725718605901) (lf 2089087)) (node (node (lf 810742502202318980) (lf 136351522422836) (lf 810742502202318980) (lf 810742502202318980)) (lf 8412634141899923931268) (lf 1585320401457348640) (lf 3277077))) (node (node (node (lf 1417361) (lf 3490135) (lf 1417361) (lf 1417361)) (node (lf 170428463505430) (lf 139654889193596) (lf 170428463505430) (lf 170428463505430)) (lf 15906611405) (lf 15638241481)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 1548349) (lf 1540282755446358086) (lf 24831279186)) (node (node (lf 14832345237) (lf 15302008932) (lf 14832345237) (lf 14832345237)) (lf 11806208975238779568160) (lf 121510733455565) (lf 141304359002361)) (node (node (lf 10920940896786848227336) (lf 13423296584) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1035941177416278150) (lf 141302345474257) (lf 3277089))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (lf 35737953558553) (lf 13893198023) (lf 8389501005)) (node (node (lf 88520954929301) (lf 14630821978) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 1117015867454554312) (lf 206716307046456)) (node (node (lf 10671579287) (lf 10201251864) (lf 10671579287) (lf 10671579287)) (lf 106115557105825) (lf 53332690034767) (lf 17249018049)) (node (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119310502125765) (lf 195720049893444) (lf 3359031))) (node (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 106115288719541) (lf 15101206735) (lf 16040911023)) (node (node (lf 7969822190145161560200) (lf 14228185172) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1432179870104207390) (lf 122610379350171) (lf 1007707)) (node (node (lf 87046201075363972919820304) (lf 123156577386536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042054213) (lf 105785658228184424664121374) (lf 3326217)) (node (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 128108608413863) (lf 3375425)))) (node (node (node (node (lf 1188972293469110281) (lf 3211601) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 169328817643540) (lf 136354475212896) (lf 169328817643540) (lf 169328817643540)) (lf 6241755205) (lf 13282128667113555558440)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7084382990303170461848) (lf 14832836821) (lf 17248919729)) (node (node (lf 6241394717) (lf 12886089792) (lf 6241394717) (lf 6241394717)) (lf 9371810785588751483038) (lf 53332555767837) (lf 1720444884831944766)) (node (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 123710025212121) (lf 3293463))) (node (node (node (lf 1679493) (lf 3440987) (lf 1679493) (lf 1679493)) (lf 105015642742935) (lf 5436465223) (lf 16712016041)) (node (node (lf 819742003734659206) (lf 1106053) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570810909) (lf 1540282755446259734) (lf 2039989)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 106115691421881) (lf 139103053766813) (lf 17249067257)) (node (node (lf 101716705222823) (lf 15033909344) (lf 101716705222823) (lf 101716705222823)) (lf 57729259987013) (lf 123709622460577) (lf 3424553))) (node (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (lf 66524279136281) (lf 16040714439) (lf 15906676941)) (node (node (lf 101715631349911) (lf 16644087928) (lf 101715631349911) (lf 101715631349911)) (lf 139101174472877) (lf 1117015867454455960) (lf 17249018041)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 9445602264933595545776) (lf 69825498701911) (lf 3187075)) (node (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 15906676901) (lf 3506487))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 106115288719529) (lf 15101206729) (lf 140203773452463)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405487) (lf 999920078253801626) (lf 1711436586065690716)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 1459221260487196741) (lf 140202833862863) (lf 3260685)) (node (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 1071984270166769830) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4444886b30ede1884417893b17fb0e9425b4bfb89062fac368891311261b243b2893710b62f5e32985d2979b250c3778039006a141c24f89270aa216cc5e6893f17ae248c268892b1216120c5f68bf98da22fde4488bf58ede220c35b4bf397ba245a5f5c6d1010a2fac44d4bed92861bbc03a80730c0e2fc4364891317da19443594bf18c0e2fbe0398bb497db1bfc04288ad17d72bac24a4bd78dde01d4039806f17ae181c30d8615121e24dc35986510bbe076437f8be984962f9e4548be58ece225436a4bd78dde2f5c5e8893717c71aec49f86ff17c322943b28bdf91261b425eec30906c92f6e181891a97af01d4039865117ae1aca5ecc2bb0e052f5e03a80730dc224fc5e889370c421b242ed86391276244c357890f0cd209a45eaca690dad2f4e042821a97a31bbc32983770ba22f3e526885c979b01cc35c86e10d761b745da4bcb86ee174442f849297930214133821c85cf0dac213839a85cb0b9c02082e4978f0adc1b34b5988fa2d625e2c27f1787068c0eb4af585c22bd25e0c27f04812efe21b80470a92199a5dec43307292eee219839a977319dc3584bb78ce624ea5dac037007201d433386b2976727bc30c8a2a9763099c5d7c01d01a92eb65d689e90c3225ea5d6c60b0c1a25ba5d5c15102ba0d8a53dc53f14f52ea622d844f0d6113ae38288a30ede21d4441864f09d61ada5d3c30b0e6719ec3994ba58cf211d43584ba386121cba5d0c4d10b912e7e1d885fa956319dc5584b9d8c5617f25cdc20f06bd2e6613286d4972f2a643684b958dea2dfa5c9c6b303da1aa25c8c8b7171f2ca43684b8d9102205a5c5cae311252e263b5889a970f2b8c24d4a7d8ede29f25c2c6ff17072b6c4514b818abe2dfe178871e96fb2d2c5bdcac5096d2de644b883296ef2a0c25b4b75916620ba5b9cab910b11fc602782f70f1621fc3f84b71874a17aa59dc44116752dbe1458b1696db0a2c57e4b6b8516083c1ae4b69909a1d8e02787630f1d2d9e41687d5042d2d9641288a710a12d8e338871a96c3042c15a4b5f8cbe011a5aec89d03661f0e3b687c28f7f225c3df4b5595b62162110c22116aa1c0a5adc6630d652d6632f86b294d7198c5354b5786122bfa5aaca4b0f9d2d4e525882696a30e942f74b4f85fa090a5a6c1a30bf92d2e2af871e96932cc43de4b478cfa1caa5a2c71b16872b6c4274b4183de018a59fc76710a529fe53f88b0967b158c2cd8b3b88861c6a59cc7e505852cde45387cc966b2b6c38e4b3390262cc6453885a8f7729b43dd4b2f90ae1e92596c66b0be52cae3eb88b30fed2ca63b388948f53227c3d44b27912a225c3fd4b258e3e113438e4b238a0e1402590c8a10f552c7e16682ae963b2b7438f4b1b896e112c38d4b198ede22c438f4b17841e0d9258aca930bdd1f0624184968ed31da43e04b138d6e1f2c4598882962319cc3964b0f8e062c364498b0b914e2292584c765114a1c0a583ca6d0f952c161818a5c96071d944334b018ab21c7a57fc27704852b3656687c095fb083c1b34afb8a5e14023eac76d0fa92be614c8af7841e075a57ac2df008d2bce56e86d495e3224c577c8a70f9a0872576c27904892bae3b5882a95d3125c42fc85f110220a2573c21d15cb20ac42b87d295c7229c4124ae1951a1f4256fc28b032a074256ec89115b722cc4584ad98bd62b5e55c889095ab2a6436b4ad38a1a1c0a568c3a30bd52b3e40b8acd91022262565c39107f92b2644c86d690331dac40c4ac7874e12dc22685ea958b20cc44b88b695871e24407c88f101d159e2438567074e12da560c6730d612a5e54b87cc957f0b741b34abd84fa091255dc24f043a17bc3e58ab99166219255bc3770bad2ad637b84850d6d2ace45888b70ede1d9c3e587f70fb6086c19b80c304612a7e22f8a9e956319d40314aaf8ca6193a556c65314b6193c554c8a3154b22cc43a4a9f83e6018a540c73f0e55299e37b8a0f153e2a0453382b315032a0454f86f7141e14045408aa50de6288c154873495031bdc50786f3144623f44998a81062a2a943778a210e5a1c2c1564aa58de6288c55288fd12661bdc507867b15012a9654f86f314461bdc507893311fa2aa45528aab88b613f2554c6f314461bbc5518a20954f0b541564aa5862e0c540314aa38e721cba54fc6ef14421bdc507853d1266236429f804705aa2a7c1564aa186e20dba54fc6f7141e24cc3798a2311fa0c5c18a806315021bbc51086f314462a7639c8a9b8cf21caa54cc85b152f229c4494a9592b602144c847dd845e17b43ee8a93910221aa548c10b0a012a3e44c85d1151b1da442f4a8b815208c2544c6b5150f0ddc2494a8589761254541ca7f105d2a062c2858300c529fe3b7882294fb20bc25b4a7b8a7a011a53cc78714ef00cc3b0877a94eb224c539c7650f9a0862538c22f14df2244536c8b30fad299e3798a230216042449988fd11b2299c031858309fa10340054a6b8cca011a534c8910ede21942f64a678de6288c532c3150559298e1cf84b694c321942f54a5f8ec6208252ec2c7055d296e15d870094b31b5450f4a5786ee279252ac3ad14a710341b74a518ec2293e3c3804e949b1bfc525c767115129264418a4791662242522c28501e9290e0d18600948309944cf4a3f933e28f61378968947728e44cf8265130528e61298259130d) (ReplayFast.packedGroup 6 0x312e329870498931bbc623c6530e0131165378230988719541bc85d098832b0449d4c3f82da02040674c3d82de29e653c804e987702a425e4ac180ea01cc01c80370ce62b0461cc6670d5930a6054823294c322cc5304c0b8de619ac178871c90b705ac177833a8f8301cc038826504a62fcc48f475f810a1f020bac1750d721b14360893f122624dc3af891f04ca30a4605893b0c121b5c44888930ede1d94432885b1872251c304807500e6174c328873918621aba61cc1750d8a244c35c893f0ebe247c13286c1126e30a4605893b0c1230de36b8c3591221dbc4328c118cd617b2605c6c512261ae449f82651822181c6058ac1128e1bcc03a8073116230d4384874f0d5a24cc334871b0abe24aa61ac8b10de601d403986b10cd21c741768c32958301d403987391581304636089370d86249c36289130d7224fc13286d71122224c3b78765105e216c6084c33855a246a608c07500e601bc55b85d30bae248c328837118221acc1fb87390e9e0e7c4a389331256120c2af84b6986319a42f64c2982ea1ae449f86c512261d7c48f8265056e1c2c3888c2914ea099436c475f82ea1d7c617c2cd123530b653a86d698571de40194c2980ea01cc30386b28ebf1d7c0ba4c198aa6171a608c6070c562adc4914a47810a08723afc75f18221b0c49386c1126e1b1448986b9127e30a45238c1898231bcc6084c2980e601bc36886070c2e1824487893b178a245c12986d4983324fc0398071183230a43a88366985319a403a807304960d245ed89470cd61b5449d88930d5e1ac43b286510c56216c5288922983322c4176871d18232f6c4a3475f80e601c4112c75106c505d603289430dde05d44998225124e1b1c36589371226194c608889111261dbc3b288b1114a1bfc38085210a460adc15d8033123e246c3bc875f0f0a0ab4377806505da0c0c4a3871d0e3e19bc2b2804e982b01cc038824b04a60d7417e891698231b2c48986c7126e1af449f86d10c2a248c2658875121508960ba893312861bbc03a807300de0154029851d044a1aec364893f122630544918c27123e30644a38c110da21b54303824b04a609a448b890f03b22f142ef86810d593046377807500e62244449876f0eca22c445286ff0e06194415b891b0c6e1ab43348c10984f09945f38bd8984b1d94611c8930da930664a18175126614741128c1512461aec49f86c912261bbc60c890b04d6021411082b71236308618182ac983f22a460ec7670f9e086a60cc6ef00ea01c4037892b09062f6c60c82b70e06229445487650ece224c41386d10daa12542498607049601fc1b880ed07ee028c1cf88310979306603980710e8e0d8a526ca4d1129305649986c912261bbc039807100ca305444888930ede1d9445888a50dfe1c0c5ec86510cae0adc15f891f0066246c3bc875f0f0a30644a3874718370c0c1b14c198dde01d40398c190cd219ac356862112753066032871d0e36053460bc563009d305636489130d7624fc039806f0da2181c30d860f121e24ec36a824b04a6304e0eb81a3122d1b7612586d4844b01d40398039006e199c112893f0dc21b743594bf189062f460428494844b250c49b8653007200dc33381751266147424486ef00ea01cc038806f0d9e1b3437f88a3114a1dbc3b288b111261b443038bf10c2e1824487893b0d5a19a433989470eba1c7414582ed03b208945b54bcd8c6609cc4874a518c2a1d861bb85d082eb24ac3b081750d8e249a0bac7610d92244c0ba860717a21b7449f89430dde01d403980650e8a1d6c4a3891f04ca1b54448889318261dbc3b286510cae22c445286ad17b219a4293871b006615c42b98a510ef521d613586d48ec305d43038bd10dba24fc2d48bcd12861bbc03a8073007200dc49b86670c2a248c26887450eb61ab44858947123e19a413886d511221dbc43a88b1155e1c6c1ff856909fa24ba0bacbd10dba24fc4a186d111261d9442d81751246130c26889271216120c3b089130d922f5c49b4761924e224c3b288250f9a24fc4a1821304d60214366849518261bf410b417597a21b7449f86d1112a1d9c3fd88930eca229442d88910ede22c42d48591179a250c377806500aa014401c8037006a0eec5eb89370d8e1b2449384dd1226030460987450eb6251c48f82eb057609945ec85130a4e24bc28084fd081e002432b8033021a1dec156876105da1ecc38f83370ae605d2609c6c91226224c3b288a50dde1c0415d875b123d304638e8c0d85da0ab25e8c07317a224fc37086bb17692fb657485d097a324ac5e88bf10d92244c36389270c0e2f3403a80710b8e154c4a186ef00de120c5f68947181a248c268890b04d6021436a889111261dbc3b2882f104a12dc24b8c0f873e0dc41fb4c0d8c0e01d4039806f0c36243c35886b30cd2177c38d81d91162092c605c76f1813224436a4bed97a22fc436389270c0e2f3403a80710b8e250c039857b125e144c5f6890b09a2248c603c60f158224ea5e8c94317a2249c36386cb098e24dc489890b0ca609ac602c6d71807224c600c76517ff216c2e94bfb85da2f8e15b836297a32f3403a80710b8e154c4a186ef00e600e401b8bd10a2624bc2bd89470da222443b788b10e3619a435786b10bb6199a5e8c55312561bbc03a807309062fec48584d112462f4449b8be30ca2)) (q (ReplayFast.packedGroup 6 0x327605184be98af121c6484bdb8d6a12ea3b3c7670f9e08625dac24b0536315c118476f8ede1f5c1194865921e2f1449d45a384b209c46598917121602cc04c8c9c8b3f33ac02a80510b3e168c393858909ee0ad448d47658dde2f622cfccf719d624ac2cf850717b6247c67c89170eca1af449f4765928601d40398d030cd219cc49d86ef10ca1acc5da86510dfe22943b288931a0a248c683c60f0da1341603a806f07220ff426586d504e2242a432c6ef10c9340e48d8d0186261cb267cc5070b3e24ac6758cf717b6247c4a1807500e61af449f8cf90d621abc5f4865111261d944528cff8dde1bfa67cc9430cd219cc49d86ef19fe21963038be91122224c3b7876510ca22942f586ff074a33e267fc9430dde096403a80730d66194467dcbe70dfd2fa630386d097b72f6c67d8917128601cc038836506c6092c15b8cfd11462fa43b7893f0fae0a6c614890a99fb1bbc3814cfb928601cc038830906ca0d8c1258283056e24fc36a88930dde2c2267cc653124618dc49b4cf78b3e015402885390a86162267ac5ef19e733b44334cf1897633be4188ced8eca221435b4ceb8b3e0154028858d0a5e163a674c6690ca21aba66fc6ed00ea01cc66f45f1998217c2673c70319cb22bc3ea821899c70adc1ae4ce197061c0a66fc6b30d62194433486ff19bb2e0c38d4c9f80ea01bc3038615193d336e2cb870319b32c2c4284bff8eca19445ff4cd785da08ba66ac5ed05da334e334872c99a309bc5ea4ccf94d21b42666c32b0b2d1c3603a80730d621c343564ccb80ea01cc3a58cc98c521ac2561cac3009d2c0e35b85ed16062212663c22f198b22dc661c8970fb5330645b8869912e21a2647c21915c22ada612c8bb15d6124a5f9cbf510452a16612849491071b5c448876f11062ad23b5c2710da9167e2a9850700aa01445f989470b1a163c2cf853309ee2a143b58c8f128624fc48f86ed19661b5444888930ede1d9445888a50e3e1c0c17682b7055e246a5f9c039006a2fcc2a8857b0a9d32d612c86d497e732d40ba8bf2997f00dc4618196997b20dc42b87de997720c44538884997320943b288510b2d32de24183a506ee12dc5418492996b249c495850700e201bc2cf8a850ed6323c49f891f19661b544498765104a31c403f80ef121602143628912996701c4037824b04e203d44854c938d621acc339865d1276182449b4c8f9966249c495876b127e2a142a98507191e242c649807300de1b4436a8607049609ac1398913121e304c0ec893b032a315449b4c93890601cc038889111261dbc3b2882f104a32446388917010a244c13b836505fa246a5f9ccb3124e24ac3b5893f150a120c2a9850700aa0144499858d1926247c647890b17e61b5444888930ede1d944178825192231c448b808516ae244a5f9c07300e2092c12f8bf2991f120c03a807100de03d40778297049601fc4878c71104620943b78765105e224c25b86d7073e181c30d8c8e992701c40378c929967249c495876b127e2a142a9850700e201bc02a8051007200d42d189330b1a154439e891f192732c448580f501de092c03f8c92996309c40b886d50b2e2cfe59f88948ed724ac493806f150a01c43b580f51216120c2a98507007200d435f86b91226250c2a8854f010a15ec638894710461bb43b7882f1162324448b8243195f0bb438f4c99856e1c0a3b5ca851256249c2a9850700e201bc12586bf12261dac48580ef00fe249c64c892a96ef2ddc638476b8d7e244c241808518e2208c415876f0ed620bc3e98c91122e0a1c5e4890e995b24dc655c3710bad32a635f8912994f02a40b884bb194320bc3b7884f0b2d32665738c70979b05c42cb4a858146249c49584830aa6141c038806f179a244c542893f09763264417807f010a1dbc48588910dba03da542c9270a0e154c5e68913014624ac2418ca1121602145424ca180e201bc01a88c3194202cc144809f01ed328605189271256120c038806f00a2239c48b80bf00ee03dc12582330fbe326e3b5883709752f3664d8bcd0d7e24fa5e6c0a31256120c03a807100de014447384bb105e1dbc411889109260dc45e680bd01ee092c1488ca0979b0dc464e80090166242c5e6892306ee32963648936994709cc64a4bcd80ea01bc02a88e707fa0fd430383b9179a1b5a650c6d7121e181c30d8c9f87fa248a64ec07100de014447380b9017e09ec07b4c9b814624ac03f8c9989062a1264bcb751121325630d86d6992731c4612cc251049324605484ba991f0fec4914b89906e2e2436b4c8d904602a43b7882f0975320605480850976320410d4c8b98ee2ada644c6690d59321e15b8218990b120c2494c838aaa1652640cb750f9531fe334871a981f303c25b4c7d8d5a1ac43a5866698f72d542e94c798ba631de5fa885898eb0a1c1224c738c2a2e5a638c483092931be0b4859a98db2dc449d4c1380e601bc125825f18253106303860918812e5e5cb85d298d71824524c6b714921b4a634c40f0a09319e10b8c250f993196377870498c701cc03786070c2e076448747fd917a0cdc3b6c76d0ff9318634086b098bf0e9462ec66b0bd5316e2af871a98b3120c28e849516a61c1262bc0a91215292e525885c98ab18243684ac18c0e2b02629c07300de068c0e74c5185da30bc1b14c4f84ee0d9a626c3750ba1) (ReplayFast.packedGroup 6 0x37544ff827f0482068c4fc819f169e028c368889911222204459886b105e378c6f2c1570569378e47b892700c6378c61887349bc7154c2c184bb1bc3121c4f94dd584fe09040d189f90cd637526efc75b08fe1ac26eec92711a60d941ae8751056e0b2c16489fd0e02011c328847b0d59375613f8241034627e40cf8b4f014623dc49388d3199e181c304860f041e27dc4ef86c9131637545ed887512aa02cc0128db10016018c1d683871bb711d41fb4dd5924e234c2af8dd513ea06143ad847f1bb32d7c3594bdb912222cc4178895112e22dc5ed871a9baf0eb41c383f89bab249c46985530abe15a44fa89f30eb60d8416582c9008e11f429885c69ba7092c129898b058e0d725afc66116bd37461328253139a0bf44d14dcf8dde1c0264fc04f193e1f12405c89f101537360d182409b97183c1d286d11b93325c25f4dc79152214c2918703023a165a6e2c2f51b8715cc38f4dc1876a11446dfc45f0d5936f61888a9e9b7729d436a4db98a8e15240234db78aba166c21f84b685c7010c02282e29b6b18246d9cb150da536c618380b5048536be21884809b5b19ec0ba80629b570ef42ca4b4186ee278a55ac019168120ae4158ab510ae222a6cdc67b1b2f0c543964d8b840a19ec3584a87890a2a1a6adc3771b3d353e18d872e99bf0ddc55a85d1151a2222609cc130ba532ee48180629203240446e800a993f227c3c24c1395c20862607c3a516e7182c4734ac186d6103a473c5eb10672dcc2e848278d6e32ec25b4825904e24ec41289470e1a250c6c5893f0b3e01c40378035007219cc39a872b05da1d143a38551123e1b4444988951122229c44b88b30f9a1fec3eb891b0626245c36584ab093e096448982bb04360cdc11880c31ab5209e49d88251582251a412c93b0e1a250c6c5893f126e24ac2a685070dda2094499852f124e120c41986070c2a185c491890f0ca61bfc4548897104e225424986d506e2304c64f84d11215209638689430dda362c49f893b126e24ac01a80390a0e16442af8551104a20ce6a786d0904b250c376893f0e2e01cc038806f00a2239c30386150c2e248c487865319be1bfc3ae88a9178a225c48b88950daa092c12f890b0996365a386cd8b127e24dc495854d0b3e01d403785070a6614e449989270906366c49d88250c0e18544918d690e1a251c334855f0de61c6c45b8897104e20cc6078492904b24ec495854d0a72249c2418d8b0a6624cc49f85070da234ec449889511220de41bb88a7112e22cc4128853105e12546d6855f1b56251a6cec39f1b3936b603284b70b2a165c21f811b075629dc4064dab8b3e35a26d4cc55162b2c5444c4da7809e02b43c5887f0f3936962358da3903a368644f8785009d366e2a685391b1624ac283893f02ea366a6cfc49310be175a6cdc9371b36249a6cec0a30979366e304848318aa34ec44c83711102340c43585ee9b330c4c1244d9781ea03dc03b80be9b2b030c6384d938e6e1caa6c8c8a7114a35363778d4c98b71bb462d4d8f8dda1bfa681c07500de0e7c1d28d029b1b225c4134d418dda35026c5c175006a00e435c8d8d0eaa362a6c6c59f00ea01c401a80390b92362e35e85509b131b24489485d912e21726c3c36d081d36161b685049b072f641268d789b0318342eb4815912e20526bfc2fd055935f603a80730ca21acc3108653126d33de1768cf69af719ac38e4d799152330c11847e18ffe1f826bbcad90da535d6379871c9ae70b341564d71810a126a6b7c8c311ce002a6b6c29706b935064538d409ad7002403d8c688a9b167c03a8071006a00e40ba854d0a9634dc2a747ab809e1e1c45087ab01f535a639c8d678ce61caa6b2ca931069358e03a806f11ce01541fd83fd070a0ee26b0c6f71491357e56e871a9abb2e4438d4d598da6225444b88b71a8b19ac38d454d8d861532628c66b12752ed65da892a8b4701cc0388c508a9b05d401a80390a9a167c03a80710b9235143ad8755123e24fc13285a29a8b167c03a817500e200d401c854d0b921d546a2893e9a931d144a34d459ab2181c2cf807502ea01c401a80390a9a172449789430de2352449b806f0a0e185449183fb0e8a0e7c4a3892b0ad2121c32986ff1a8a22a26adc0a301de242a6acc59f00ea05d40388035007215342e4892f12861bc46a489370a0e1d546a8893e9aaf22a46aac89710ba174a6a9cb0d0db135463698d4f9126229c4528d4d8ca61bfa6a5c01d0365352601a80390d821b1c2a74d478eaa24fa6a2c897106612da6a1c8a70ca2350645286fe9a7f121c5fe4acb80ea01bc5654d3d81ee242a69dc6d11a732e2c24945a38b46244a69bc74f0b9134d631a86b29a6700740db4d3196ce1252684c0a904ae32441788d09106d2afe0398071051e2afa697ca6d104534b631b86b29a5712d42f747898f12013a442c8a7110a2ad2603c607180d31b6334867318d934a61d284bc9a4f183c692c3a515b21b42691c11501f534861df86d09a3f028c0764d1d8786165268dc3a51a3312dc41a88811a2f21ac2f54c9380ea01cc3038c929a2b19a43574d1385da0d72688cb430b2d343e0b88597167e1b62686c2731826243a685c73d1745342642b87df0461215642b88549a0b00240858c689a070fd44914cf986e2124c241892a99ef028c1184ceb815224aa659c3130559))) (q (q (ReplayFast.packedGroup 6 0xd94359865f085610dc4fb86ef188e22a445188971166221c45886b7090e27cc27e855308c2055438d80630cf627fa2dfce4913f20324303892711a6392c4fd8609041e27dc1b18df30b7d392e14c8b9a9c9320bc4d189f901921d5c4fd860913ee1e1c15682b7058e36ec4c54e41832607621aac20f055a0b2449388d30596011c1aa80c90c0e10c26e9c9f51ba627ea701c2991c2a380c4f84355841e3774064882f13461d5c4fd835513be18544fb87470ea21d6c4ff89fd13ea1e1c6e9c6d5112a225c45b8e408f0f094c7114355905e268c3ab89fb0192181c3a389ff055a0b341aa835b13fa374c37687868f9f225c3e747878f0e27ea30fc895112e22dc38d85630c3d391e2b489f290ef229c43b4e4198b627c26eec20f1bb938ee09383609bbb305c33480c90c0e249c4698ddd05960b2421880469bbb305c33480c90c0e249c469835f06c60a644fd8ddd13be183c30a89f913ee10c435586b116be06142408e1988a217ea6eec0c90c0e19a460b835f052e249c6ef8e18982f20bc4d1820f0eae27ec156886f856e0b1c1ad898b1ba636ea3c3cbe71bb91e1645b8e370ef71bb471f866f009e1e1c450877b182e38ea30fc6ed035a2494125828b13161b544498895114e225c45288b71c6e013c3c387851142227c3bd886f1c76194c30f4dfd9bfa224a71cc14f055d38be0ad82ae902f121c4f8480388fa171a2dfc35f06c60a5c6fc40c98b7e27ec71780c88f1f11942cd40c98b7e27ec41789a301922e6c3c7898b04a61b4c44988a70f9a321a3c7c0c9058e2e6a3bcc6690aa61cc2064c82f134616fc4fd878f13be083c3a387510eb627fc4fe89f51c82092c14b828b12aa262c3bc86ed0da2224c45388a51c7e225444b88b71c6e224445987d710a622644408817124a200c38d8563009e1e1c450877b1c7200cc20e84210b3a0f4c064823290071bb43688895112e22dc71b88531132220440b8893114e1f3445288031c8e158c221844b0b2a0f4437e80cd0435391e3768e3f124a3916027878711421dec60bc65700651de637686d1112a225c45b8e371126229c45289251c761de444f87851c8a305c38d4e45924a1bb43688893114e229471d8779113e1e1444a8897116e38dc337804e9c8320bc4d185bf13f61d1c4ff875b13ea1d444fe86ed0da2225444b88b71c6e214c44988a7114a083c4928e410e36158c027878711421dec719898b1c7e38ec71c870300660adc20e835d02ca1672720c82f134616fc4fd874713fe1d6c4fa875113fa1e3c4ef86d11126229c3e6820f1c66262c129880302ca321c1ae48038dda1b4444988a7114a38fc44888b30fae094c3348895112e22dc71b88531132220440b87cd035a249459e804f0f0e1e14450889f0ef6200c3b88e3b0ca239044fb86390d5a11942cd859d0e32148437e8e430462086c062801e9c870dfc1e94e418cb200ca71fc5231c7b0afc3814e3b8e021bfc15f8e398a4200ca71bc2f51c6b159438f4e33858e0ab2718c081057e086a717c29712aa20bc4d1828b131621d444888b30fae092c61489f09c5b048c10d47818066212c3c04e2b8ad238a624384b69c4f04dc2e14dad8a1a27ca2dfc92711a60a643ab86b913fa18fc6d689ff041e0d7c1b282b705960b24023820f0dda27c414c86bb0dd627dc2df88b5114e229462345bf886219a4376871b18b6154c2b489f513e616d42df84fd08561aca712c5bf0d6510c635584310d61388e364898a9b5b18fc3ab829911ee1cb439786eb08c2083c6d68e2182aa0d9265ec0a904a208cc65e84be9bef2c2c418478f905e268c3c7824b05320a5c4fd89551bee27c270fc55f0ae2013c3c5878510fe227c3db877100460344069808102ed38760c283629c371bb43804df7815237da70ccdf906c5385e4fc8e138cd627fa3bec03306f61df4402c88f10091e3e3c7882f1346384c364898b0d7627ec12986d71126229c3e6820f190e0d7a6f6c81f1142200a6eac0251baa37b2709c20f13e2384c3c78e03905e268c4aa835f058e262c12882b70152380a709c20f1c253756268818701ee37541b04e158c8613543754e138f1e0d7c16382c9004a234c0ce864103b138461cf84be9c1f01e4094809e9c1b00940764e0b856e0ab2704cc2912a91e3e107878e9c0f009426a80f49c0b1bc428686fe9c07086458382329c031df4019478f905e268c3c782b7058e0d6c4c5875713f6374c6164a5f815225523c7c82f134627c41dd892506ba05943ab89fb0da2225444b8853116e1d1c4ff87510eb627f44fa86ed0abe2cf46e2859b0b2e013c290878f14be11aa6ffc02507f937f645388a50e01375603b8dd49bf72f6c3684df99be20aba6fbc6d30edf1dbc4484df5873e378a6f9c47f030a37626f8c14f024e062a6f7c17f0212058a6f6c025030e134407a4deb874a379e6f385ee9bd330d43684de795ae1b426f1c46507e920be6f3827f169e20bc4fd892711ee234c3ab8de30d7618fc10786eb06be038435f81310592062c0ce84cf005207626f3c27f169e05446f1c27f105e27ec3ab8b169bab0b1c165809e905f20bc4f84d178cd627e2417cdd513fe09fc12081a313f22d3c051882f13be183c1d28dcb0da2154c44c8735110219a468b482f9baa27fc13f8241033e2d3c47b8927105e181c3a3820f06ca2e940a88062905f) (ReplayFast.packedGroup 6 0x22ca453c8cb114d228647088a0913f236444f489791be225a447c8e3111d2236468888c911723244454889918a222243fc8db10fd21c6463887090af233442b484b91ae212a45fc2fd163d018e46180628feb23043fa4015801a0052015c00d0055009e006802680530034014402180ce008200fc067003d008e033802280c722fc0314007800e018a002c00500c5002e47c800a91cb23dc00548b391e6002a453c8ef00152286482800a913f23f400548979206002a447c9070015223647a800a911723b4005488991d2002a43fc8ff001521c6475800a90af23c4005484b91f6002a3fac8e50015016602c800a80af015c005401b8036002a00cc0190015005600a800a80b7016c0054017802e002a019c7f500651dde3fa8776809f212c02747b990961ee23cfc84b0f3d1e0e43f87828eff21fc3bf480790fe201a41ec88f10e11e6e447879a8f2b223c3ca4775911e1dd240dc8a110351e4e45087928fd7227c3f5478d912e1e3241dc8a710791ffe459883a8f4f1ffc3d3484190ae210241bc857106d1ade44686b6910f222c35b478d910e1ada3c5c8890d6d013e3c6804e8f071e2c02740338f0600ca3bfc77f006513ae37784ea86ab097c1aa4ab384a22aca647c619191d2f2e3058bca9b63006c6e04aad8dde2ab261fc263187d36be14e8e149a2f006c6de4c93853a381a622c2811b61305e30685d2977b1ce46494ba78e8e2e9a3e0c24b0f8107ee03581fa83f301ac0fc417380d205ca0bbc06902ed11b6036846c88d701b42354bbb8dda296a5c7c6ed0e392abe3778aae957f1d3455f4ac180ea36ba558c01317792a7e0098bba8773006c1dc43b580360ed21dbc01b076d0e66009839880570054015448180ea120204dc00f01350276007809c813f003c04f421180e608420c4c0710311009e00a8026831f01c40c74029802a00a20c5c0710315229600d8a9e8173005c05c40bd802e02f205dc0170175069e00c81a6817f005c05f439580260e52050c00f01410636038818c835700640d541a9803206a21cdc01307350e5e0098396873b004c1ce419d802206720ccc0110331066e008819a832f00440cb489580e237c2440c00f1c1d21ee2138ac085cf004c173486b82721544417c04505d51f6e01280f486ab02a462286d48193032447b892705fe0c04031887b06aa083c558862d1c321ac23ebc5c70b82061c26e478785da35d21aac9f910f6032417e89a3060627fc47b892705fe0c0403182ed11a61e1c4fa87d713f621ac417829712aa345c1aa87db046202a44f8482f90d623dc49380c905fe0c04031820f060627fc176882f0cd6305c49388d30c0e18246bd8b5f13ed21ae06482fd1346374412f898b12aa0b1c0c38b6c905f0b2c0c283668faf083c14c86bb0c7e1bac6bd86bf09a6133c01481d903c606723c3c9f901920bf44d1830313fe0bb43c389fd0d821ae436289f713f6262c30482530da6226444a88911102225c459886b116e1f5c1188b8f0bd61c8425a89f08f0f27e406482fd13460c0c4ff82ed0dda22944fd8b8f0e3a22dc44b8895105e27dc3c386d49bbb06041b348a581920c0c4ff86ed041e21ec47b892705fe0c0403182ed0c7e2ea45c7871d116a229c4528d7b0ca21bfc283850d13e613f46eac46108a61ac26bdc6ab08aa1aca5c7c0c913f20c0c709487b971e21ec4fb4b8f81920c0c4ff875113fa1bb43ad89f50eae27ec17e89a305da1e1c4f88af3169521ee064830313fe1d444fe86ed0eb627d443d862d124e23dc1808ab10eae27ec17f806305da17ec4f883b11696277c45b8615171d321e1178cc51ae921ee06482fd13460c0c4ff82ed13f21d5c4fd887b13ee1e1c3a889fd0dda27ec5798d7a982f1b4c1aa889490f703243ab89f9060627fc176875113fa1bb4417c9fb1af61f3645b8897112a31522dfc02507f50d5644b88b71ae9032610785bf13be032441789a31baa27ec30a89f70f0e0d54145898b0daa224c45387cd190e0ab21aac3550b7e277c43d89f9019237544fd867313fe20bc4d1861513ee1e1c49388f71562305c6ee835f06ca0b340bf8e1e9bab305c2df89df10f627e41aa88f7124e0a641b28ab1029e0ad26e9cb430b3521ee064860f0c1627ec437c6bb13ed16fe10785be8f4b056c15a461f910221ea2dfc61f1c0616fc4ff886f058e262c6ee882f1ba60a5c4aa89a313f6094c3d24dd38c3e380c2df89ff10de0b1c4c5882f134627ec12982cd13fa37746e9886f0b7e27fc163898b105e268c4fd825311a6187c6ee8dd48b7f16fc33983549bb337f436a486f841e249c47b83550b7e187c1b18df90192181c437882f1bba37641258df29bf319fc6fc4dd98c3e2e6a6eacdd51bb1387e6e989fc9bf319f403181550e5d21be14c83610dd638542678df88c3f187c1ac8757105e268c43789fa8c3f16fc2f383bb1bba032441789a30eae27ec3a387510eb627fc4fe89f50dda387c125861f0da9387e4fd892711ee16fc1aa8ab1041e20bc4d18ddd06ba05ec4aa825f1ba537ce4ff828b13160a5c6ecc95513461e964fd83bb064a06b449289f101521b5444d8bdb10ae15cc3d28e1e988f157c4f848b1804a03da2dfc3551bba0324303892711a627e472485bf056e0b3416582c913fa011c45889fb0c12083c23d8dd913ed22c630388f7124e0a644f8820f08f6)) (q (ReplayFast.packedGroup 6 0x3f0e36a88969f83050c53c4fbf8ca6236a7dec2cd11993eee3768bd89f730c245884fb784d230127daca9318213ece60889009f4300340088fa09f6311fc1fe4faf8906002a7d6c617180938be0b08e2e9f5715fc54e4fa98e5a1cbc33d86790b02018a7bfcf7b1efe06327d3c5531d4d3e960518fa382ca03b27d0c20f03b13e7e75388d49f2719ec7c94f9d8bf6180433b81a69d733ae410e4f9b80060004314863f120236044384f2d9aae296a647c2bb191d034679680d09f1b18d47c688da9903120c6404f9997e62fc27cbc0f701e605440c64f9582e232e45f84f938cf2018a7c8c30311993e3e18187430e5d0cbe1978bfc9f1b000c000863f0c7a21c464788d09f172fd44514f8989063e1e6488a8317a13e1622c85029f07003c006817b016a03b27c0c159063916ae0c781890b563dfe0a9872e9efb03b47bdc1550319359602180410ccd20e625e832f9aca17ba0dac0a9074a184c00e8c3b106a20e43b487a70fc206d4069832f04693de631e83fc99eb184c67a4f7790ce17ba7bac4850a122f427b9c2bb043134be1198d2f092d3dc6241808516ce125a7b7c47f07f53db61b483b89ed711fc2e54d7985e235e45dd4f6982aa06227b3c41306f53d961bb84851ec731dc2e84f6194ce26fa7afc933000a227a7aec5010a0a04e421480469eb729dc224814d149d3d660d1828703a93d5e15d82630ecd3d5601283f89ea7185c3694f51800e005a7a7c18701ed3d362b68b629e9701b403383d312413d262b6871a9e8f07ec0db4f458ca2174a7a1c56914093d065fa8f3f8f96087279ec47d0b953cee1b483949e7312142774f3791261b4a79ac20d0d5d3cce0fd81ae9de31b0c7784f31810a21d4797ca9704352cd659a88a29e5b1e9c41c4f2b8d7a21ba794c8a30ffe13b2793cbf3092d3c960c385c497a7098c5e94f23890625c25b4c3d906d20e5a2bacb690ae93c864348b709e3f14cc2e3459f9e3e01c403a859f0b953c7e03880750b913c76019882090931e0c52788490aea121453b83730a22124a78dcb3b08920f4278cc26904c2276278bc085092d3c561bf88051c013c4e4298dc71cfe30aa6cacb791b1a36547534cd999b21bfa788c36b084e0e5a787ccd90b313c361d283ca9e171dd47004f09896e204640883ca9e0f12142494a6382de048c2cb45f18906298a1d1c671074617c45b1481196ea2042782c0f301ea04bc0c64f03890e33b2780c0a31d4d3bfe24184b69df33be427e4efd810e31c277dc01d079d3bae3378eea9df3056c2814ef782e61e0c3db4ef58b36106c2cb4ee38c3600747714ef3834a1812778c6c714513bbe3a8899e9ddb022c10e4eeb8c2e39a2774ce95149d3b9e2118a769dcb119c1d083d09dc72cec22583d0884b1094240491392260014003888a9d0f1edc0a081728f633aac6d08ec50f6210747434dad8a3a36b2729cda10236394a770cb830e3d3b7e00e80d29dbb05240a180d29db7119c1d083cc9db305342ae8a4e9daf14a43bf88449dab399c0454ed3915a21542cb4e7f8a4239fa768c0ad097d3b1653b8ec5149d3b3e10686b29d9b19ac5164ecb8f66293c0b98ec988ce166a763c55f14113b162b18eab1676148472e859a9d87050c2cb4b1b8ae22c6a760c44b096d2dee2b88b7b16c53aae2b18eaa9d7f0de453c4ebd8106035275dc55f1d4d3ae63e88a8d1d1d3ade0438e010eea3ad601081b29d67120c5064eb196ce31c2757ca8d0ba53ab6033806b036d39861188e61015d3aae59d85949d530ddc24d4ea7890612ea752c16b066d3a8e241878c9d43021c10d4e9f82aa0d8a74ec007000a006274dc01d07a53a6622c887a9d2f07840cb4e958a3e146c53b4e93891e175a570cae104393a460428ae717a13a3e30c8ab69d1b293c2108a769d1724e453c4e898c36279a743c1730b393a1623285949d07357c3694e818a1639fe23485949cfb09a436a4e7b8cba1aa273cc80b100139de2418e5e9ceb2d942494a7d94fa2242739c89b10aa1652738cac50e3522f63b688bc9cdf119c53c47ad8f2a1eb2736c66b1cd733b445a871a9cd3174c527865514ed399e3ca8e009ccb01b4034859a9cc7286c5028555142124be4978007000a212a730c79b0f11397e67688b49cbb05cc3bf87b69cb7146c72cc3790925395e4c78555131939564fa89f30aaa27c2729c7b102e53946728826f04ca259a728c96d04d2261a727ce4f04ba09a44c14e4f92ce094c4b44e4d8dea26f2725ce4b1c9a283c2b48a029c9b15642af8a009c97288c50685551431392650f850d1429387e229845d07f50f961f283eb0d59386644b88b310fe229c65a8e15961a3122707c0a9097d381e703896904e62532703c25f04ba2522701c653135537f61398d329bf328ac30b89809be718ac2fd4df182be02f26e8c45d0771304e6098dc18ca628aa6dec15b0219304e2e88a2a9657194c2e84b1f936a2dfc4ce49078ba221fa2c5c5ef1461161e2c5805f0b0d241602d80570b19240e37689c891ff057c05c48fd871a0fd247dc15f017d00ae037802a91f323e44b48257129123e61368255129923de4ac80a9134d23d637889bc91e7212c286889e91e3010c08648ef8036006430248ed99da17bc475c4b3046523a6144898291cb098410c48e196560cd246bc60d1825002e46a800a9187234c47248b3919e) (q (ReplayFast.packedGroup 6 0x2c942ba504795e21daa53ac8a1057629d443a504585d60aba821cb0d196941062aa8c908f6309347b9451b919600fc467824d000600043d888d90a362284479903f8576021428e821b0fa61f3c57588a9092a1ad45ec47a18aba3b2228dc0010006002c3d888d90006000480488cb015200fc4678171049a23040428483019e1e8c3d08ae314da2dd45f882311d4e12f428d851f1eb540f60428b6796ce2fc23d8c8cb11aa02a401f88cf049a000c00086b90d761af445088db11a60aec04290011902086c2a987cb0fa629b45758b2f04622fc406782f10a0e059447187410b8900fe0018001007e237c3d8903b8d722282815c4851ffb02147a04c8d890a2fc42b48c8c9d73021475c47b18002000c01f88df0f6223ce35e88c28f6300fc46f87b10d76236a3d8c001000600fc46f86bf111623cc47186ed11960c944608ffd10b221844318a8d15b621543ea88ab205621c4127821d010e0214462900311b2147471b87b10dfd40ae14c8d509ffb00fc46f8ffd118a0a6c81488d11d1e3544463500389a6400a814c29b09aa40563ab863d0dd53ff64658001000600fc46f86bf11160214128821d0006000481487ca9f67307c3804d518c7e3e8201fc8cd11e6238c0078003000200446a888c9058e08a4364824b0516236c43886170da62264549803f1f653e460d38604807f23cc47180010006354446486c51142004400788cd058e08a4125828b10e21b2446d86170da6224456d86ed007a00fc15682ed05fe0c041a483450e3a069c03186690c0a114433386ae9aa3233446588f311c6004c00180010022094c7c888711aa2236c80a88a10dda1b1c81586070c3618442f2888d11ba194481d86770cea018c1808ffca0772334479803b000600fc00085fb0bfa0ec40d381e9081e017417f8ddf0b1a0ad42a884fd021d40ae46588f311c6000c00082530da622645498fb30022232c47988e3000600047c888711aa2236c009901511421b1c469902b0c42179281cc2b70a0e1c0a815c2530dda1b4c4488adb14da3fd44498b0b1182000c00086510dfe141c29285130a4e30ac425902b206f19bc6d0502b9182000c01f871b0aa6368427e843b081d4056001800110e240546a8cd51205540d622b8604a057185c12986d311262cc459b821d04323eb43f4c121064a2304161c2c30fd21e04812c4210bad3fd617a823102961c7a7d7c6590baa107c37f4d518c2e3ebc37682531aa13ebe12986170da6224c59b82190dfa3eb27c8c8cb04a61b3c47988e3064a23047d786ed204a40ac7c888d90a42148c36a889111362b6c42a8e371d8a236400080030a3a230c2838013001e12bc06084de9f23409447988e31f5e232c4668f911fea236c36388cb11e6238c7d782530daa224c37688d320672354807c48319d93fd612986d511262cc481588d10c2a3fd455b88d29feb094c36a889114da000c00084c71fe93e4681588d10a0e1bb41298013001e000c00086d511262cc480788db0c2a2adc7c8500f84a61b544488a6d201e19446ec822f056e3032818c2f5014a08c2817c2971e9d40b636a8c97097940ae1298003000219047d0829711121b54448902994da08cc054800aa04b3ebc47988e31196004c006800300020044107902911b24094446864108fe074c6ef83f703e217e40d550298dda094c46086d51126224444d8b0b15b6215437f8e3f1c6e3aac328900f11b6409e32c8a78a04b1bb412980030002409446190270d8e236a813c6ed04a618546a850258daa224c5988b0b166e1bfc328900f11b6087430a90239d2633b2807c013002218e42f24faf9196094c47988e300060004450900f11121b0c4698085000600043798faf1e8140862ac86f50e3e13bc176901f81f20aba80ec89320372cdc5235019948e234a80bc2c30fcf1dfc3f350158d82236a807c297201d404e1d883f6a0233034117500f919a0b340068011041e3e8480681cf0c5a0bfc0d5500d8ea22e6a805c0010006402636188c2a00f33b4802c7d9045d400e14d8f4ea003000c00084d3099e235444488d106ee3dc27c8c4af11852c1e583821a9e9f003c0068f4e91e73e444798fff8e8e1cb27fece0b1bb1326664c82ae867f003c0068343067e03b27fdca710da53b0e2b08ec29fe702ac25d48f39f2623cc464830d0e8e1cbc0ad8a5d11993fbe16388cc85831dfc3f382c091e7000c00088cb1f263fbc479889700ba00340088ff30c0e19cc48081ab0c22231c10781d29fe723cc0018001112e094c36b88931fe633b2479c30d000600043a1872f0aa616042c2815f02aa23547fd88890d721afc35e88a11116234c4798f889ff7003c006829b01d93fbe7c9830d1fde3fe63a3872e9fef18242f64fef800600042c28fee9feb08cc46a80a911113fce00180010dde228442b8ff1860635ca7f7c84b090e23527cfc0a31f3d3cc61358f309fdb1cec3954feb8832106c6424fe99fce0cdc08f811b18e13f9e092812118e13f9624188d49fc73d6c25e4fe18342080c0fa4fdf8af61cba7eec67f00c53f6e0cf8305048d3f6653886d49f831bb4755871b0e3e1bb446087191b8e3f042cb4fd7890e3f563788cec9fa729b41174fd185e208ba7e7c2f11ae92f563048bd49f9b000c000858511aa212c7e5c6f71e053f263048c049f8f0fdc4464fc5892208727dbc6171f6d) (ReplayFast.packedGroup 6 0xfc64f9089208e236428e8bd1118a0a0412182411f3e06a42a9855f174e238a844d07f007d411e3ad8003000241f448086bb112e327c438861111aa421c36a889915261b044508fa911c61bb48238b5111a1411e00180010d76225c84386d511262c2c36088a10026004431b85e50ca2411c38050878006000435d88970d92222c13282691166327c46350858002000c36088a10d92222c32890838dde296a83ec00300021aec44b86c111421b244458013002218842f286510dde41f4467826521032f9c52d4fb98e8e3ee283ec03f20fa41fe17e88cca0fb000400186c911161aec44b8c9f10e209a4310800100061b0445086ef0022004c2f286510d76225c6ec90478002000c15b9046a0f706242e4507783de06a2839c1f1035141c6380906f96161fe2833c03f06262332465c747119541560a687f0a0a32d3c4664d1f91a62344007800d11aa137426b8483074a061c68f84bc993f00fc13f86391f41232e184872c888310fc236403f9196000c0009055112e327c36a889114da00fc117437f8b3a1104235403f807e0adc000800320a100fe001800120aa00fc1bf88c90d8a22843648e18a0cb1bbc6ec505586fe1afc464504f81523a9a7f5c16518313f3615b8c489eff1cb43978fcd1f253ba65638a789dcb120c76c88929db7141c2e04ed98dde33b264fc37f119200fc46788cb04b21afc46f47b1918217bc2f6844b149e29dc1bc8d808f43144c37887028edf121428984948a3702ac53c437f91aa1ec446c837f11c600fc46788cb05e209341178cc3116e12d63798b8086ff00fc10987b10002000c42b837f096a003c28d88c5001a1dbc07686e501dd1dbe1bf8001042600fc01e803b017e23ec0ae905520ca1cba25ac03d007606340a9814f20ce3dfa1bfc0010006215c46587b10a36231401f88cf049a084c01e803b001e003444b86d511222274536876d06fe1dbc17684b511861e8483980ee8f430dfc0008003096a230c53a803f042600f401d90550e260baa25ac001000600fc46788971196093436a889114da08cc46a84830002000c42b803f119e1ec446c88971196093436a889114da22743b6837f0ede3ec444d885516ea146c46288c1001e003405180ef096a05946db8ee90b2d1dbe46587b10a36231401f88cf049a00ec007800d0462028c82780ee86ff232c46a87b111b2000c0008897007e233c12686d5113621544488b750a362314109837f11a61dbc0d682a10f4200fc46788cb049a23543d888d90daa224c59b8ea1112229b47d8889b10aa2b8c000800310ae23045278e9514ee3fac1178233096a16523d0c483001e00342ae8db71f4a3a9a3b7c8c7007e233c465824d0006000444b86d5112229b411787b106fe135c01f88cf1196093446a88d90006000444b86d511a6120c448889b10aa2dd444c8a9310ae0bb43b784b5096e0e7c3d08901193e1cb4009800d002219a42f686070c120fdc46d86870bc9327e0018001112e1b54449848319da1ce437788a08f432364009800d0006000431983f708ca165428e85091142212c6b485850b063f7403186038342180a25ac2ed0daa226454980030002154c2aa84b510961e8446e87351fba201e08482b48f4317cc33487348edf00fc467876f11950dfe465803f119e23543d888d90006000444b824d0daa22445368fb10a36231426588d120de41c424486d5113a1db444d885511322e344498b371182327c3b98ed9149e007c23387a11dca3b6c2ca907b0c2a107c3cb880706fd327e24488c10f2641ec3d08c9f20ed41ee0b7832b0116086a83bc7930912000c00090770116086c15d90798d86228283bc2b920eb07e419e5071842600fc0d682a10002000c42b906f05da1ec428d88c5007a00ec007800d20e2028c0769073831a053c15786c305d541c600080031196225c01f88cf0edf09343b786d4a0df000c000906f112d413e0b2818d02a6053c827506f919600fc467824d1fb1413e01f88cf119609340018001209e0cda836ce5f16fd41ae28e8fbaa0d318b42fe5067855e419639b82eaa0c711242f55053849a33927eec67d1fb9413e15b9052a09b07cc19047b18002000c00587b10d72000c00088a10dde00fc46782bb209e234c241904ca0c30aec126905f8ece22da770c6ed0a2615a47708fba9f63093417780ab04613a8615c8ea08f63146c4628fb109a2234482788d30006000444b88cb007e233c12686d50002000c4498b370f62228459886c111b6417630a8ab6a0b715c41d084b6a0b31d3c45047b1807e233c3d888caa0af0bc47ec50558006000405f815702ba414e15788569f63000c00088971196146c462803f119e084c01e803b001e00347d888db0d82228417582bb196a22743b6905301de02fc0ab815d055e2332829c03f119e232c12680030002059419b905185da411e15688569f63084c01f851b118a411c15080030002225c828904f11a6232c01f88cf049a1b544498b310bae3ec41bb88d0a0a3000c0008615111a3ec6009800d0c823ec2827c51b118a000c0008489098e402c4508a750a5e212c3788487007e233c15d904d9196412e1268b130431411e007800d000203cc07b8151017d29d6009800f095d146e4658001000600fc467824d0a36225c53a88cb0d86234c042803f119e093400180010a36411c44b50498e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x22445ba84831efe00fc6f1839f097a425405188dd048609140d283b10622018a6f1c8d3007e004c007800d07ee0fe423f847509b6378c46c80ed014602d47cf8ebb00c6154c471867b061e1cd284ac339193e36d446d4f0d993e236c232847f11a20ddc7864ff791322a4c7fb50938ad212ea7e6c4770d513e963298dd89eff000c0008f8d112e327c46d8339001e004430386d911262c2c7e68339000600047c688970c0e1b6444c876911262cdc5988c9f11b63f1c4698fa5118e19047bf50018ee2007a7d2c607193e236c00180011f2e223431589011b020de47d24eb7993e236c1bc88c11d6d3e96460821d1d6f021475b4f97993e2adc46d4f9382ca38327c6c003000240ec7c988d90eaa0ce44678fc711a63e4c46c800100061afc44582bb193e236c800800100061afc44582bb1f1a1baa7c9c001000600fc007800d0b223e944719093118a3e5c6f180ed016a215c39f8f931a01424e7d288e30002000c35f888b007e3f1c46988cf067203048338243207e228439b88ff0e5d3e9600080031f4a40ea846cb31156d3e5e01d800f001a3e5a7d2c00100061afc4458fc711a6233c28e8fbb115222b46c68b7910aa002c007800d0abe2fc475d85971f4a23127e3c6bd1f8d34663358d18a1170bcc53c50878dea15a438f4fc7800600047e38896a0670c4c42b502f8672327c46d803f0db2315430b88dd1b9a231a7f7cb0b18913f1e64f88db0002000c365888b119e2e644498b0b1f531b0c4508fa3857631227acc4870aaa12ea6f1c03f007603840c6815304851dde1d28db48673000c000833911861af444b86cb11161ddc13288ce8eef000c000833911861af444b86cb111609ac4628c9f11b63d64480860918aa226454985ef0eee132c7d188d08eef327c46d800300020ce446186bd112e3d64480860918aa2264549824b0d96222c13488c7001a09ac46285ef073e226c42a877711b2004c00780f714ea059446a8507074a16746f1888c9eb3092c00180010672230c35e88970d96222c134908a8eef131c8174339867222a45bc8b290eee237c7d48fef1eb23f1c4714fefa1123fba7d4c0010006092c19c88a916521ddc46f86bf2066222a19cc24b0006000419c88df0d7e222c7d490339112099c13188c71aa222ca7d4d03311c63ea4418833911be00fc7ac907f1fdf0004001824b0d7e222c01f803b001e00344678261118e42348494f598002000c12586bf111600fc12180a311aa3aec46c9003119e09844638f59120218fc7f750339f5220c4000800304960ce446f86bf111640cc467826104c6231c4628fc7007e00ec007800d0636424c11f80ed210e03ca849c00d002218fc0ea5091890641ce1d28838a0673ea4418833911be00fc1848fc69f530004001824b0672237c35f888b007e40cc4718fa911660c243a1824320e6222413388c72122057c39750738496000c0008fa9212622ca7eecfdd20e5424e01f8f8306121d0c7c9872ca12300fc125800300023ea4459830904821d0c0cf872f0e5a11840314fa995c60004001824b0d7e222c64f88db04c2098c46388c51f521cfc3758daf0d72134c46888a111b223541bb908f8a3a3212846c23f01da03cc0a9908789a60632819c00100060ce446f86bf111640cc438826104ce22cc4628b31193e236c8148e8f11a140ce19c88df1f520004001824b0d7e222c64f88db1f42233c35c88a10ca62eea7f7c4830026003400180011d7612f446c839f074a223426783f89f8f092c01f82430146235439f8ea71f7b154c3974fa9993e236c59886070c863dfe55b88d09eb300fc00680111a3f18c47ac43398eee0ce444947778496327c46d803f001a004462a88dd1f52327c46d833f8c2e1b4219ccc9f11b6092c0078003000200448438b3106722364125803f001e000c0008011067e08a44458269118e40cc83f86b5000600048068ed911410cfe0018001067e3ef4450433f9fde0adc01f803d00761be428e82e90e060bf437688e30e8e3dfa19cc89116ea1b3c244824b193e236c00780030002004419f8901067222cc68f888904d63f3219ccc9f11b618242c8889915262e34125800f00060004008826504de09c446488c7118a1b1411488a1056e0ce432088d114a20ddc32c8fa30bd60f2c1e7844308da007c3bb88209f47000c00083a500150ce644e876d11322a4c01f8013001a000c000801103b207540fb82050bde0e7c19c8243016a235403183a508ee3f1a19cc03f001e0034176823f1f460ce219fc24b007e0034008833f119e09bc7d4c8c70c5a068c0ea433f849600fc7d48305060e018c33a833f2117231c3168fa0867f00fc125800f002209a413988c9118a422c114823f067d3ea63ad803f0d9e1224125800f000600040088243048237340d2887104d209cc7d488c9118a1b141148f831e9e228415b82c700c613447cf890308ee154c38185070fad422e01f82450c0a028c1cf88d5090612f2843c8cf04ca3f3646486c504523f344504d1f9e9e134468f508589a23d3a0a2c143028a1c7a83ec45b081d327e00180010d76225c009801120fa240484388d50daa224c44c8b0b1526327c46790850bca181c31b88d1074a000c00085ef1201411e39a868b0e5d327e00180010d76225c36388d311aa421c83e86d511222dd44498ae309061b0445086c91116) (ReplayFast.packedGroup 6 0xfc13e828911162224042817115de1e8c4188851176222343e886e90a3a157c45088e320ce1cdc7de46e9801e004c00684b70b360e7c23283f50dd20fda3e8c8d50006000401f800f051222243d8827d1116021419c86e711b21fa4467817110e22bbc3d180cf193e236c30688671a563e523d8c0030002230c35e80010006230c3f488cf001e0ce464f88db007e225c62a8893166e1b0c45087b104f63dcc44547b19aa2003a373c7e9119e003c64f88db000600043d8884b0dce230c35e889718aa224c58586cb11160a9c80584c7114229d4378850717b11b9e64f88db00060004438860d0fd2233c0078339007e234c3738a8d11321b6446f827d0512222c44480850fa1234e64f88db0c1a003c19c803f000600043de876911321b6446f827d0512222c80d88888dcf000c0008813193e236c438860d0fd2179c0078ab7111a234c46f84cf08fe1b9a469cc9f11b6000c00088711b020de4306881311122354243833911823154449889911222b8c5498b75158e234c64c8c71149e145453b48d3814e234a64cc0830366031475f88d38ad63a9a409cc9f11b6000c00088710c1a003c19c803f051209ec44b888b18aa326444947b1993e236c001800110e218343f4800f067200fc6f188d30f620a2413d889711163154449889916622bbc3b48d81156e3ada3d8c8d50906327c46d8003000221c4306800f067200fc444881304fa225c62a8893113222445988ae30ed22e345498b75158e17b433487b1014e174c0d981af0ca203140fb8ebf18e2149c78690590d5d1ec664f88db0fd2233c001800110e21834007803f102609f444b8c551132222446a8a930bda19a4241889116ea2b1c44d8b2f11262cc47538eed1e9e05b43d84f4f993e236c001800110e2183419c80cf01063afe64f88db11823afc2eb4eed8aa600fc00180010ae6238c81987349027000c000888911aa21c43f4800f0672327c46d888b054e021457788131df622342678eec9df718341d283771df53bb619c87e900060004438888b111202145778813001e0a9c46a8c9f11b6183477646e78076004c006800307fa0fd437383b91ba2017c83d4eed802600347868f788fa3327c46d860d0026003400180010d721b9445082bb042e1f445468ab7111a11fc7bc4de38a5e29d426284c71aa31b2c1534c999b023e5c75b8aee9507121467648f3857a146438147e9800600043f4800a919b327c7df47e9993e236c0018001001e00fc141889704ee222c19c827f10e23eb462a889316622cdc3048281119a238c479884b1e0636ec37887e9043923ce01f830911e616147fc48f3807e0c2400080b904923f747ff48cd993e236c0018001001e00fc141889718aa22645498c9f11b6000c000889700c7182460840118ae22d8a007cde3007e003c47183090486090400887470e5a1cbc0af8fdc8023378c0088062801f018c6f1800f002319047d0400f80060004438800f1132233447980631bc600fc001800105fa2d3c81780a311be40a45418888801f23cc0318de3064a0ce40018001002240a444b86d510ae224c0078b0b1116326484288d880231da447980631bc60c9419c8c9f11b600fc00180011112215c17e8b4f01462a0c44b8617205e224c585800f111632640d788d903ee1d6c05c817f06c9003e0078011058e08a264ccc9f11b6185c3b48a8d0dda23047d78e3f035e1e043e481fa9507000c00086bf202a222c26484cf11a6236446a851d1d762a0c5f848f38006000447988a095c30bf46b948f39bc600fc83f8d731199234659885d680c7234403188d31aa2181c001800111e6225c64f88db06723e32031cde3007e018c051905080c7378c5708eed11b200fc7c18003000223cc44b88d50d96222c19c8d510c0e1b6444d885511222dd456d8893166e2c2c59488d11932238c18482411eb2018c4254eed898e3d3a031c03f0612000c000889711a23fe401f85530b06372c03181a511b9326606084890672230400180011f36212c36188a10dda326453a84c711b2157c71f8e7f0efe1e5c7764c998002000c36188a10dda327c46d85070a5e1bfc46c86590abe3f02570c003000223cc44b88d50672354430386d911222dd44498b0b1bc600fc8018ae1014602e447f823f02ae233445f88a11ff2238c7cd86ed109614042838c989f37121c8494ae19bc6414401f48f39aa223446f18339000600045708f9b11e5400e01f80010482091418380b89f37236464f909b11b52b8600080030d7e222c468900311121af4469808515c21af44698c9f11b60ddc7cd4d5191a2378c64f88db0006000484488df0d7e222c6a888710c321af44698377213a2364801888911aa02142419099092d427664f88db1bc61af4469909b86ee000400186b91142354443886190a3a3f946cf509990522a3484c50899bc642247d088c6a113234419c8c9f11b6185436c88990ed2224c5988de32132174c64f88db11a2185401f80030002194432988a10ea2426c46e9089048609040d281af03ee35ec1b2815100c5426e64f88db0c2a36d41e081b2a133327c2eb88daa12f11947e3c1f70d593e7e23283f69bc7233400180011bc6002a7c6c6d91eff42344494de38002000c7c68897193e236c7e388d306721b544498b311bc6234430a8f969bc73f1c469800300023e3444b83390daa)) (q (ReplayFast.packedGroup 6 0x248c681893b00e601c403780511a7b1b4436a861b0496343469e890f03ae242c00481a3017e03d2833cacb1246340c49d807500e601c44188b79106e2c2c45b889b0da2185430d8937121e1bcc38d871f0cd20bb43568b4d0ca2197448b8943196a1b54380891f0496338a656cd031276188465650519fce29e2656c6071a0624ec4128d6f0da222445ba8ea7124e32b4316890e995b340c368882511262cdc598805300a2015465684af0d9601fc489903b84d20872565cd0320762b2a1faccab07e940ee315893a9597340c56588251ade24dc49d807500de00e41fd83fd073e0da41b8839b1a7a1b54449889116622cdc56d8b75096e12fc35a80a30e3e0bb481d890b1c1e245c12481a3121e185c2eb503b80e201bc029805100aa03bc03f80991d1b08744894d6f80ea01c42a9855f0b8624ca69ec07100de092c686890b01ea03dc03b8d6e9597340c49d807500e201bc3128acb07f60ff4493839f06e2120c7468831106e2b8c44d84970daa01fc1258d0d1a793a362418d03127601d4038806f096e12f42a9855f014624cc2e1850709262b8c44986d51ac7092c07a8d0d1215340e03a806f20763a34828889116ea340c82c89231ac6249c24184b7073e18dc1fd5059874a19ac5304d638bce18dc6b15051a0761b42746ce8d2077179c03a806f00aa181c307902312453a362af893300a2014c02a8569125e01c42a980750b8614bc49384830a66250c37685070ae215cc03286d11a76224c5718b0b092a363c38181211d19340e49b8c5511322a4c4498b310c12175c1b88d030bdd40ce235859aa05f194c6c7502387f63db41fe501b841e1aaa169c2d305591dc64488a6d046602a4117814911321da41d28da10ee23ad280ccc111391402e12290770485402616782d1008d400e2af871b096e112c1d54fff8596040c09d47ab886e04e4023411590761bd42768f390e3e111c0a381150f5513ce37a85590da2224c448889b1a7620ec56d885506f20ddc79c871f1d5616540a38da4823313cc276814702321eaa7f2c48514913f7642e85d69f8711fc26185c09f8318b47dfc1a10bf9313632c8c4c9f530bdc3f58c2a88cf39fc2ca859708ce047453c4fa1861a1cba7cbc73d1f2b19fc7c6c30b0e593e1648b8005000e229a7c1c7511ebb083c3594f57964a05145274f5188fe1d6c2e54f4f96161d92786cf850a013bee0438eb716ca31c2776c90b000e00144444ebf849a08ba75bc16f0a3e165a000c0011eb93a760008f509beb000474e40598002016202bc00100ad005e000801680b7000402d40198002006200dc001003523be00088ee96bf00045af4db9800236e25dfc001177d29ae0008a6a95eb000457a4a7b800229ea023c001008d378e09c812d0561352e6018c5497ff1b445ff88929a571bd42b4871a993f10ac2074c99899603ba482c001120930b6095810c96bb1b54574c48717ed2b9e17e8856825f04bc1b14a758c2e2922471c1330315237e1298c2c91bb157c2ca48db85761c1a46cc47f0c560fda46ac27f05fa3732466c309119309fc12348c58152033a373c3a50c160cba19cc01d16b90b0e5c58496807f120c01dc0850025003e2679014801b0a1c001c63f0dd5000664f88db007e000c0008339001e0034462828904f60a1444b888b10e2185c36c88930076238c3798fad0ca622848048b31193e236c01ed02315dd00ee0008003007e003c00688c504f60a0442b86e711ba00f401d831316221ce41758cb2801b003446486c50585231e39c872c85870b0c00688c90002000c007803f067209f444b8c9f11b609e47d688708587000400188cd114100360008003001a230c16188c720f1234e0ab80b8919f1a1c2e348c7993e236c15d88c711523122463c3390006000459486bd1f8523063168b4c858700040018c9f11b600fc007833911660a0c13f889710e2185c36c8893166e086419c80030002003c01f88b30506225c64f88db04fe21c430b86d911262cdc10e80810585204e70088051a960dea161c33900060004007803f11660a0c44b8c9f11b609fc43886170db2224c59888c110260b0c64f85d311b5204e19c80030002003c01f8283112e327c46d827f10e2185c36c8893166223342e9400d993e236c0078339007e000c0008085001a22cc141827f112e21c43d8c61715e21b62006c08506722b9c0428fe5001a125a009c37715d23a3a006c7b1064a003c10980c1035a0a9c3728c9f11b60ce43d886e711ba0c940078213018206b4153800300020ddc446862f002600341fe847f11b240fc81d47b18672231c80e8003000200fc0078287112e0ce436a46e7801e0ce464f88db007e000c00086e7050e0a1413c88971112222c62a8893166e1ec480c47e9874a1f462438555096d1ec664f88db0006000401f800f0dce0a1c44b8c5511262c2c13c888b0fd23ea446746e99eae22a2373c8d50006000443887e9119e327c46d8013001a1b9c46c87b10912120c46986e9112e315444988991122226c5988b8d16ea2154409888909b605c477d888d0fa212dc6fa859a8fa3000c0008c9f11b621c446a87b10dd2225c62a8899171a234c4498b311026222477d888d09121b9c26d88d9002600342a9855f11c642541cf83f507f21a8c346872a8dd323543d884830dce2364001800110e21fa4467800f0672) (q (ReplayFast.packedGroup 6 0x147455f88b5161640ba55fc5a3127e167c49986c51286147401c891f00e601c448d82c7157e0d741258d910da92afe2cf89330dda0bb45a5892a8f77168c852474d84661eec0d9409b8012026a2d1d0570072167c49980650b46250c37686530a3a363c45488a3115a363456d88551256157c5a58c710b2e3aac7618d951ca5168e01c891f0e9a01540298051157e244c2d1807300e230bc12582830536245c4858a470f9629b45da4c2f985e0d9a85dc48317e93a36670871c98a314746c74c398c5217ea01cc0391d1a19a42e68c510c5230e2850c0b920153db62af84830a3a12dc6fb8d8e9d933de47b683fa80733a3401c8c5097ff108c20e859c807300e449540c58ac63b2201cc93f018a167c01c8e8d0cd24284368889316160c9438b805300a201545ff862b09ae1b0c36589430eba244c3768d7d14b52ffe49f807500e62ffc35650a18c0e185c85d4e8d92563a3449f81750189415e35e89269f9f36343b74e8d8b3e24cc35c8fcf1d1a250a81fc263207d3f3e2cf893300a6014402a86b90d7a1afc4a1892720d6244a619c26f1ea500e648b8039121e0954619893f1f9e3d4a436c2550c1a17b443687e11fa130ce35c8c3299531c840548c7d916e2de47534c339286194c63e89430dda245c17880530e2e0144192832119521c7445a8b0b18661c02654c7170b3e01d403986690cd61ab4357893b0c521d7263ec5cd214100e62e6807500e600dc01c8ca90cd2415c49f863f18f943b60ce81d8a0af245c12c90569f9f22445368fd0972b15645ca4ca9922e32a449f825915e63f3a654c91705e235d448b82f1116e32a4875ccc31d7d3f3e7e78916a1d32de445b8b80a1cf224c5988b2a9a93047c19b4d47975e07e22cfc59f1a8e05d4495859f018a3522872c4870ad22ff2871c1231dad301e03a8073180d438638f90df829212ea86ec07300de014c02880550da21b54303860f0c2a186c125893b126e243c5e281d9122e06541298912a1b719a41768b8ea1b3120c69d50d7857a43562938702a1a714941b98492a14b429449f449986e2126201ac07100de00d407b80f500ee027a11ac259046943460d48246a19f224c866c6531801332603a80730ce63322865c6690e3930ce15b8c32909b095c04282bb160e43022bbc763109a15da864c0a70ae612ea863c27f1b993b062268ec096372dd456d8b1aa18b22dc38d50c396a61dba860c2f1151542fe30a8c049487189c52150bd8c421a022cfc1750b3d42ee5a6890ea17309647e850b78c2a42d67bf86d09a9718246a541c78492071c12148d191a21b42859c6f30e3542c662a8d919b22224a857c10b056542b65f9876ea1570afc6dd50a98ca62e5a853cadb1a894296062892aa14713b4324871aa14300dc01c86669aa7354c37f509f96a224ea84ec11b21373c742355099903e11aa468c8d11125419e2a9855520cd425638d9093916e21a4608508590d217ca665c4831a3530e603a8073006e00e46658c38a0df41bc19b506789fa24ba746c8a315b635be62d892a9a07042c2814bcf8a3a0ddc5e585d10d6a2f3a656c3a506ee12dc2e88b3110612bc62898d9e959733b43ec8a8a904b0e94413454d95e21b52259c2bb1f6503162a68d03127618842a68607195a028c681807100de014c0288055104a35bc368889311222cdc56d86f30e3e031411680a916fe242c48f80f501de0a3474640c5995a42142598d031276153430389370da2224456d88251ade2b2c4498b3112462b8c44c8b8d16ea031449386f30e3e1c6c0a48b3700a6014402a90671226424c22183cb06e218b4257890f00fe40ea849c0650f121e6c76885d704d60dc4844c21d00fe12ba842c54d0c0e1b4444990778de633b2833c54d0c0e24dc36888911596224c4918cad15c622645c68b75018a358e3658926818b028c038806f09060ddc82d8493092e01fc09180ef1216029c06283d30836019453c4d3da01e224a2a6cacb1246340c49d8cad014634f436a889115b62dd444c876911262cdc571805300a201542a68937104a18546b78d63124e1bcc38d86690bf60ed41b484af0d963a3603f8e8c9ac7028c038806f09060ddc25b8497073e01fc077890b0152031448b8601034606cc487454d9596248c681893b195a028c69e86d511222b6c5ba88931616019436089430dda15346b7871f0e3605243348d630ca237646c781250d8e249c241852520b629e26b1c07500e61ab22a6c6c112861bb4681893b195a028c69e86d511222b6c4498b0b00ea01cc28386ff0ca21534644871a8a9b340c49d8cad014634f436a88930a0e1534571807100de014c02880550abe24cc297892718e201fc07786c912162fc44894d3d80e201bc6b14cad9596248c681893b00e601c40378051195a34f483b9067124e120c565892300ca014c0288055112622445ed8ae316162b6c5ba85690abe35bc25e892f1266141c299849312860dcc3768703171e3f9c7ad5077a0ce249c6568acb1246340c49d807100de014433490770da21b5430d824b1a1a243c4858b4d20ff03dc07a8077017d41de3348483127622445ba84bd073e17ea833ccad00ea01cc83385070a9a14bc29c89331286157c376907711262f6c58586690dfe41ee32886aca0cf32b4681893b1ade419c25f839f20ee2f6c33485faa0f31b1c49b50779596) (ReplayFast.packedGroup 6 0x9445454cc98dda3b1212ac2bf1f5106d612a81b4997f1bcc7364c818c1e346a629c24d1af131061288c80956b01a477b494784e2343a4a1c61b1bf924fe3358d74927719dc7e049378dea3d32499c27f1fb524ae1b883f2924f0fe422883fc924700d400280071201247e61c845d1501243e01a8005000e22ca485c313138d234e5cf8812905b01ec4694813806a001400388ee8f4f057c124407593621ae44d7405592fa068c5164053812201f2028c035156900de4fe8a371d76282a01ac05500a2014c01b893718a6244c01a86c10d7601d44a1459f8f4e20b203acca5127d00d601b8937006a24ea032c51d1d2100d601a8813124d00d601b893700ca248c620890f0c76247c01a890b128501ce0d581d6806b00d4328859f126600dc49b8065124618ec03a807312561acc35687470cd2251c62d86ed1ced310602a805300a2314c4898c411992250c73e859f126600d43288813124e14740d68037126e224c5718cbf19f2179265fcc53197d3326620891f121701d4039890b0ea21aca636c6111821310601b893700ca18dc4914bb7849a0862032c037126e019449dc6bb127d0196495893b12861b3c2cf893300ca242c03a8073176e251c3ae86af0d6619a43038b9118b52ede4858037126e01d40398bb70da222645498c6d0d5a188484f4bb7921601d403986070c1e2edc3564c3d82d630f2032c90b00ca1d5c0328037126e01d40398d3480cb00dc49b80651b11301e2ac850d0b2901960328943127700dc36089368f832b8c6424065927e01d403980350ca201943a38c070f821abc6be86d90cd229a449d40658b3e24cc49f89470dda43744498b0b1c7e224456d806519c6332449f8947121e09a401a8651006e24dc03a80730d5a188449d8c41125533262cf8cc91265338e2cf8933128e43744488adb006a194401b893700ea01cc31c86ad199319a46b740658dda00d4328859f126601d403980650c0e1ab4334871b0ac615947224ca584ca0aec6dd4c6386260902629c0371949310636c8c15a0b2224248dc4bf158a2d2a485c037126e194432e8943006b00dc49b859f1266204c493851d0d761b2401a890b115233fa485c037126e1aec5f2893e8f5b1474383cbe71b1d01c604487ad01f501be3768b80806b092c02a805300a2244c40989270b3e24cc28e807500e201bc49f826904d60994487890b123e00d46208707115236345bc8b2921ba248c495848318e2321403f837101da36741fb470784ca247c2cf89331026249c28e870712360adc60a4c418b3e00dc49b863b09ad30be042825104352ace5598b7e91d7158c5b145938796164c5fe4865857633922a6c2530a99204e01b90788f770bc475f45a38c4217f20bac8eb192100de01b894702ea1cfc01b894702ea1eec49d881310ca18f4491863f175a250c2d1859f126630bc5e78926985f1af40ba48138d7205d22d1c1750ca6168a3f3c7e7058905d601b894702ea1ce44a1865310252fbe3cb808a902724fc4098b96977b069c2fe4813927e00dc4a385cd188105d649f8037128e05d43038bbd10c905d649f81752152250a386d0cd1e6d05d60ba893e87eb325c7ac417582ea24ec01b894700e601d433986af0ca2300c362805300a2015448987c10dad05d6368889311222cc45ba8bef1246179c36189270b9a1c340ba881300ea01bc1fa4bef8da2224c59886c3156e249a5dac60921512afe181872c922f18242e948658b9a2fba409c92b09060e7c2cf893300a6014402a892b077212dc1b69066814b0294069433986721b623ddc73f1991168e35c8942844b0c245e040398ce62e7201bc5a3127e30bc4488a6d006e181c3048865176a24ec48b890b1a1a33ac1194037985e22643b48893166e01540298051157e244c2d1893f00ca00dc485826b0072243c7d688d1043a291c2108081102500e602a805300a22afc48980371216167c4998c2f113621544488b7515b6224c585803900ca246c11289430dda38fc3dd804d0ac62c94755871b0a42112c3c087f305ee383c49547bb8b4624fc02a805300a22afc489859f126600dc485826b185e224c585822512861bb471f889b10aa2cbc4488a6d15b600e448f80650f7619640198a771042293c0b485650b361c7c2358edd079223423ddc59f12661bb471f826b00ca37646c78521056e29dc3dd89172062293a112c037121600e448f807300e20b343dd8917044a30bc4488a6d00aa014c0288abf1226168c49f826b19ad1eee039807104fe0bf41ae4037806e24ac49386f309062fdc6174037985e2264549805500a6014455f89130b4624fc2e680370f76132c495892318c6092c1298269122e243c0ce8c53213d318e6318cf7122e30bc4498b3700aa014c0288abf122600e448f807300e2246c10c82fd19c533de6318c2f112229b44498b3700aa014c0288abf1226168c49f8039123e01cc038806f11be087415b807f06ba33dc0764c638b3e24cc3dd892b0abe168c49f8c2f1122132c49184890182226c42a8a6d11262cdc02a805300a22afc4898039123e0194140891711be0874090808b0f2608bc17a8eca985f01540298051157e244c2d1893f10ea242c3688bb5957e168c49f8039123e173401b8617121e0a5c0ce8c6290cb168c49f8039123e01cc03786070c2e18244324abf9ac61b144a1859f1266)))) (q (q (ReplayFast.packedGroup 6 0x17244c386690a0e04cc88e8d4d131e228c5548adb029e1c740c482f111d12dce35f898922362dcc4c84b3396660f2a5b9c6bf0eaa1aec4c986bd13160ddc5b9910113361ae44cc898d10f243e43348913223a263c554810913092aa6282850107fe141c5578aa91a994476289856919b9446e35f86bb13261af44c5898906ee266c35c89990ca6445e28e8d8f220722a46c2c85d0bb12dce35f899b0d72266435d89930ca61af44c58b73132214746c788a910ba36144c48377179e17444ca86191276259a6c2d1170d7e1ae44cc86bb1326194c4cd86bd13162dcc4c8851d1b1e22b46c29103132936166c28df2a2071afc4cd86b913321aec4c986530d7a262c5b989910a3a363c4518adb0cd6440a88bc6bf0d72266435d89930ca6266c35e898b16e6264428e8d8f11462b6c334910398b626325b9c6bf0d72266435d89930ca61af44c591170cd207b40f98677132a440c4c48b73074a2632881c0350d7e1d5488086bb0c7a11fc26785c10d662efc0f29102a22f1afc3aa887913192dce1bb8b72a2031afc4cd86bf223619ac4ca91170c5217ec88586b913321aec4c98653102226448808d8ea237442c2a986bf0d72266435d8cdd132544660d285fca22f442c2a986bf0d72266435d89930cd2337288acced116a1c8a687c6bd0d7e262c88585530d72266437787ff1a1e3ce266ec6ef19ba3532885c6bf0d72266435e898b0a3a442a889c45b0a02056448951119a9a443e454885d17ad443628e905690231afc408510b93222046408898ca21305842fe85fb220b117402851019b0a22b282ccb4d130530e635f90591872265282cc66b1502266a43cc6bf0d72266435d89930ca62044395899b0dda1af44c5848320ae416428388110d7e1af44c586b91332144c4c784fd07fe1aec4c9872b13361bb42418878a0b31afc408872b13361ae44cc86bd131619ac4ca86290bf641642838513131e13f422b836d081e0ed423d84cf0b81416635f86b913321aec4c986530dde1af482c898aa1fb0e9433588e690f32abc3c6887890231afc87e881113361d042bf85810e5a3c2648983151309204687e85530d7e1ae44cc86bd13161aec4c98f09132a1d544088cad22024414370863d131232dc28385130b96263c0aa91078af2244a882c55321fa1afc78489950d72266435d89930eaa1af44c58811195a44043548651220e441448951078aa620443aa845d0af2263c2898cb71b1e262445484cf21e20fec42e86eb06e2072c2e8860d12cd441635f86bd13161ae44cc86510dda120c2be898f0a26415a880c20703d6080488086a90d7e1ae435d8d6505d6440e1568984a2031afc35d8993040a259c103898703d207ac371824113064296335886c995b120c35886af0c0e18f43288cad13112046241846508fe26241bb83a50c162042784d0fd0aa61af435f898b09061aec4c987550c5217f42fd839f08ba42942be8913127607a44b386b108ca11fc4c483770c323c22852c6bf0d72266437686bd1316120c35d8993131e144c85250ff8506090287ec5530d7a1afc4c584830d72266433490fd21fe266c3768e6aa1ff11842c0867f122543f62a986bd0d7e262c35c89990d76264c4ca90ff220243f44cd4d0f9a1e2612880c6bf132a1aec4c986690d722664376871b116e217443485eb073e0e944c484cf0c7a11fc1f98371165543fe2a984830c0e182c306898912ce133c3aa8daf0dd6252c14382991306261c6488b79116e43f44cd86ed16fd43f623085810cf6244a87dc0a9107143e63348675132a0e94305865311cd405601a863d08fe133c80a85c105360a640138f7907f60da454f50f786022612607c377181d43d62418bcaa1e318f487850f386062612878c4cf07e543be0f986bf20f319e483c8912a1bb1bbc82b50c18dde429632990569b0b00d435f86bd131626342418837073e12dc2a9855f0aaa266c4c7873f15021cbc3398679114a0ee40ac8d84a13f0c4c4c25079862e2612833c98b0906263282cc48320af3e2c37f50318a0a13f4096810c9d8b3b141f9502f80821542803c07b02193f6e01a872f1b121caa7e0c035000a3a72686c9f9132a343450e4fa99b5a27d42898a0e80eb1cfc03a4ec586da0ee2736c429081d32e6173850509fa04b42198550921705c465c8bd08fc3067c12040758d7239b45108a2f0d7628a435f89990d7a27f403a872d0e5e118433d85531ca6282c0af81550b0a056c2418a170a121bdc65b89ed0fc21adc44387d515d62f44638896300fe135410c824b01e11f8615b82af138d01d635f86b913321b3c35d8a291442242c03a86bd13fa1f8439581f30cf23b2c72947e185da154c0b08fa91ca6160c5058a170906142437b86b7196e1f8476289ec9f53366c4e34f4d8906401a485c6b912153bde0af8d629d8b08bc671824f1d8a25fa408c81117f93b166d789629cdb1ae43a08e6d1d8a1cac0f98ef70cf2394a77bc6b91d970c5c4e34b07960e2a2a762c6b90afe05847298315138d39b635c87410e5a1cbc2bf85810cf6394e01a8007000a22826fec3f907f610b41cd4df583d6075a6ced05317b136260ae88a49afb0dc41fc4d79804a07626b7c02503ad358e0f88d35806a37d2687c0f9056934364af903f13ad33e630688ec84ab0aec12a4bcf8c162f3a67bc2671d7133ae12b90c099c7) (ReplayFast.packedGroup 6 0x3c26176893e9adf18244ca4d3783d61ab2599c6411add031e063898c8e27097c4c140c79022265c36886d516664164038899b05da19a44ca8f1d13221c4c4cc8b8f116a2c2c45b8b791b1a1bb40f989110cea244c0b081531a6e264c3638f0913161bfc6388c850e06120c32b81211c021e54402837d077e12f406380889a6f266440889970b9a18546a686cd1312141c261847f0b851c4e0f98071133620444cb86c1132618544c486750e9e11fc489871302c2054c4c38d3704e213444a54f1d8cd201c44cd82ed0abe1c8445b8f1d13321b0c4c5848322271bcc3c64f1d80e2266c17686690abe1c8445d8855116a2c2c45b8b791b1a07cc48886ed1e3a262c36389931a9a141c2868675131e244c883c16121ef05642804f1d8906147425b86ff092a124c2ca870308420efc21f846b02423c7282ccb330cd220444cb807113361b44176891118aa183c4c986c70d82262c4cc84830dda2e3c45b88b51616416428e8f09132141666c686ff092a124c381842102423804402837c9e131b044cc86c7131607cc2838513131e2df488984fc96fb05848834b339022265c038899b0daa1b441768f090ca22df44c88b33132a31544c986c70d82262c4cc84830dda397c49f4b338496181c408899700e2266c17691090bfa17ec82c875b1666266437690f71306393c12f820f12961ac46ef818708a20ed41b3805106da0adc0ac85050e02263c4518adb210d43de30385fd060e44940285059947241647284b7d9e121944408899700e2266c368860705da157c87b8995221217f42fd839f225a2664361898b09061bcc5be512d873e01c44cd82ed1022265c3768f6d1696262c45a86c71616264c6c78e050c2a141c4c789890a020ec40ac8050a1ef1944038899b05da20444cb8c5513261b1c360898b133214743768b85127d3c26408899700e2266c36886d50c0e0bb47848465225a26442af90f7132a31544c986c70d82262c4cc851d0dda16545a18b4aa1ef20444cb85fd0bf607bc228891321ee0c1c5a68e50a1ef20444cb898321ee28e2896c60708fe2624307861b132a259c5a68983147241e63ad901a9e1300d4408899700e21b5412586d10c0e1aa4356834d130e28e472882711306082c4a58b4d132a3154307899313121b04012875d09a20ff41c785e3008e07540c1823f01e901c6408899720f21ca43938f0908a601c489686d10c0e1aa2896d0791e1226342c1898f2257121c88fc89321e71bdc67640718ca2447c87990791e12160c4c786f7131a121c40889970afe26442a9898714721b54449889111362b8c585883b16ea215470284bb1922266405586c313163adc284849500e23ce2784d07902c23c2284fc1870b9141e684f81f320f1427e3958747130e0bb44088997213e260c51c912994e232d2893c10b00b544963038811132e17ec5a683b112ce186c4c451238dde2a0a88fd09f1305447632086b298d70c3418589128e271b0c4c591210d36265437987130496447438a8533131e12143608993102231ac4cb511d8d82264c40889970c1219446024713806a448437986c1132620444cb869b132a18243898553223a1c543288a6b030a19ac1b082ed18f61c8a88ec0351b721694769c20d06cd1c4e8908ed30e2a1c4c29986f5131d3b4e01a8a6b0e1e06142e386a106cd1c4e01a91210d86262c38a85331b72263c106848506ce0d7c2dc82ed223e19a44c6856922291a6e01a869b0e2608343448db922451c4e34d86770cea244c0bf87131da62624315847f0d661c44387836302c2171a389c03502fe0d9c1b2871315ea05844014ed38d82264c40889970c2a1b0c4c5837704961b5c4498b3115c6174432891230a0e14cc769469b806a1b044c986c3131620444cb8b330c0e18ac4c4911d0ca21c44535869b030a0d9c528824b15a9447640889970d86262c599862b13121b044c98377223a447c891c71522430b344c2511f806a1c3c79a8db8a23b00d4303869908fa1a9c57a87150a0e14cc2dc898f06ce1214125849317172e2c36b4b33806a1b044c986c3131620444cb85fb073e446c328871114d61c3c0c2898d09064474232847f13120ddc30a8b3314a144762fd839f1022265c35885c7041e154c8848967096e0d8430b88370496226c36b511b806a1aac354820d08fa36e457a8714a217194423286a8a20314742af8cb709061bb445b88b5117636345bc8b0b10aa321463884b70e0623741bc8121074e426a764cec921f300d40e58026a1df0a744584ed3892612144c74d958162015a687c6e10db61702656c10700ad30e61418b7382be0584121491f833e2f02474cd950b2d21e637281d690231afc43c88e91022264435c89990d76264c329891f08c219ec4898585131e381435f88e910f2118433d89130b0a263c3948d0f1145247e35f898d10f223a439f872d02c22dcc01a86bf10f223a440889910d7a262c88585530e7e1ae44cc86bb13261174229891f132a32dc65689890c7a1aa40ef8d65008e10d41f983f709aa009c4a5820f130e05c47698d4c96e7244c554cd9b130923a643c873f150243bc39748798d7e1ae44cc86bb1326194c35e898b133644044c68879132214742af8cdd1eda19a41cf8c3890f31afc4cd898d16e618f488086b913321bbc35e898b0d76264c3aa847f099e405443c86eb0b82)) (q (ReplayFast.packedGroup 6 0x912193c55f0dda14748c58703064e1b54448889b15b621546668b4a864f157c19383311a222d2a8c5c51d0dda157c45488a3115a2ca456d88550daa2d2c1968596a3131a9434b81e69eaf0b6c16c80469dcf0aec37687fb115222dc19b8bbb17b23d5c08f8ee6a30f0a241438026a30b46144a8825912994616138825f133d3da62e58f690b81460e37b89bc9ceb14241bb8e75190542563359094a303146453c517f86861ca42e3517d8c0a17f431283b4a2f719fc39651798d4617128bbc2cb0592011a8bac62511a545ce16b82d5008d45c62008a78a2df0c4c631873504920a1447f516d85fa09028b5c97304de273a68dc5691a352b4e27088f515a545a68b389790c2228928b3c6090c2e25ea3d5ca290c2e25fa01ac0350f55000601a80009d3b00d474e4005806a0012003c035000d2d7e01a8b5e9a2f00d468b4db9806a36e25dfc035177d29ae01a8a6a95eb00d457a4a7b806a29ea013c035004d00a601a8028914b00d44524047806a011a8b2c6b912c627b44ed897f09aa000a8b1d16114521ae451351618d821aec519515f9022265c3648a26a2bb120c8adcbf70da945663088ffaa2af18ac33a9155876217fa8a9c0351a6a0014003801b0bfd454633980390bf60ec4028514f8c1217428a6c0350a7614dc023514b83c206728a4c035000e225a65dc0350b06161465d51478e5a358c124514595722e728a1caf3210d402601a9008a2831b4444d885511222b6c4498b0b0abe120c28e86ed1c7e165c5f58eab028a2ad289fc59514c6426a89ec51d1a9944ee01a804714f6102c27e48cf8d0a233a89cc035000e21c26c4c035048a18046c485fc967304b428a47c3849e18342eb885910c62ae453687c30faa17b42f7822f046606bc10c821d0896052419481211b422ce289bc009073601140ce5135806a15042a28046a26714dc2814d098d6a157c6845125a0a228dc3788a18a0a31bb437a8a16a00f00d4002800710ad3c7612c822e973b184c2f7400385321d5c001469b8cfe1cd2279c6090a121214279451582ae401a063c98d0a2a3c7422b845b173a1b044c986c3131610ec063889d0eda224456d889315c62cc4408899700e2266c17689110de624fc38f8b4b132a15cc4c885fb149e1d3c34d86070c5a261c7288c431fd229da78ecb9d0a2a031c4488adb00e2266c1768f1d131e414422e84fd0a661bcc4c88b4b131941465ce86c113261b0c4c580c711222b6c408899700e2266c176893f1aea26543348df3216e262278ec0c711222b6c038899b05da3a4a5cec515018e224456d8893161601c44cd82ed13321bb438f8553173a19446c785071e3a115c4c684fd210e263a78ec07113360bb4063889115b626645c7893f132a2e743348893166217ec30385db17ae264a5cec0711336031c4488adb05da2e744c78e93a10e26325cec07113360bb4063889115b626645c7893f132a1bb438f85530cd214544498b0b16622e744c98d4d0a0e13f422b85fb1b0f181c5eb4b9d902201c44cd82ed018e224456d8999171e24fc4ca86ed0e3e154c33485150d8e18842fd83b10766115c228898d1b6213f43549051069a1d7228ac515224a2632424c5010852361a384ce93093514568998515173a262c3848989018e224c59888111092265a28ac515131e26445ce898b0e122624063889115b622645c6807113360bb440889970ca244cc36085331326441c489805103e607ac49f89950c0a1d3c1cf86af08ca3c72899c0711336031c4488adb05da2664376871f0aa62e7428a898f132244cc0ac850120a22632899c81100e2266c17680c711222b6c4cc8b8f0cd22e743668051127e168c4ca51318a26363a78ec61506ee0f2a424c6c114a2264a28ac071133620444cb80c711222b6c17686f50e3e15bc5928b9d1316121484387091312224c5858ae31222293c78e89990d82264c30a83771a7614544244f1d890a1dbc3d090d3024229da5cec7091312031c4498b311022265c36386c3132626645bec61517ad1c26063889115b601c44cd82ed131a421c4c7912513222df4384852f226a0564028893f173a2652384cf1d131a2df48928991018e224456d807113360bb4843898f1022414489a815900a244dc36691330e1244c423f85c0a267031c4488adb00e2266c1769132a26f031c4488adb00e2266c176893f132a18942fe5135a26a1402828c98b018e224456d807113360bb4843898f11262c2c57189110a0e14cc64289990dda363c592871f0e0610842b99050a26b031c4488adb00e2266c17691318aa643de379871e9e3b26345be91251322130c78e4b7da24a2644063889115b601c44cd82ed210e263c33481f3171e244c5be899902b214cc2804f1d818e224456d807113360bb44c69087131e224c58588112262266436686ed0e3e154c89a86511e3a176c6c789950bfa141c87b8050a26b2044038899b018e224456d82ed22622664376871f0aa61b344c691251322421c4c7893f132a189423f85fd0d5201442d990f6a26326348928991018e224456d807113360bb48989133927e2654315847f0e9e1aa2898c035018e224456d807113360bb44c69087131e44944c885330e121bcc38f85530a0211fc535912f824e171a896c10305654496063889115b601c44cd82ed20b31bcc5a54f1d80e2266c063889115b6) (q (ReplayFast.packedGroup 6 0x27ac504926d8cd6332a934c9dd146a0994934526785da181c3168605005608fc077922924ce27ec51389eb12fa282401f8960a4cf394491786d6920b0b9c281810b120945169338714920f23c492a9295120e496417382ed06e2181c31e863f0c5213f42a9926d22894a5648382e724a20bb4950925906e2181c94f8553252a001c00291491f0a0e64929864104ba44e2950c90705ce494417682fd24b20dc4303929f0aa64a540038005121e45241cc864124a609bc89c529f85ce13f294ec8a1112e4a6e43f90e7a1ce1b42483c2e724a20dc43039299000e0014729839910fe194c4838a8d11321b4431e9148a4ab23c4173925105da01840f982ff062a07ac187850309fa0aa492a87150e9e1632934c6d324d2489a520ca41135e09344ec4a419472290292ad27f06e249ec92c863d0c56190492a527b8aa6181c35786db0eba16a42d8920124a6092c93d862d24762c64078807f2536273412c89a2a53749642a99217145628dc5068dc109062fb293dc24b005641fc47c8b1913b1494e92c925325061c7c45b8b290da648fa478c2e724a249fc93d929d25360c7c94f88f109fa11843a8929306821c5294dc2e724a24a6a94ec2e724a20bb41b88607251a4a7494f928111e213f431e9294a53f0b9c281529d85ce4a6e94c88f10a054a662c184fc91e3001c00288f107354a5e1d29192a52b154c2bc92290e3e22dc45a8b2916161b444fd8a27146644f450f52938ea21aba93dd27b0d724a3e1b8928ea5231bcc4e4528f8c0e270446889c4a4f70b9c281927b09f9493e03c924ea51b1bbc4e3527b80ba4a040f581f324fe0bb41b886070d5e1c9c315863d24f54a2e02e928980c21632943c9b9136a271c4df8985207e253a942ca2b13fe27bc51b8a311b822f3c5115283982628da940c399073a0024478527f87ce10b41ce527d85da0dc4303927ba4760bb41b88607245249e6468909287b30f641b48398a4ef275415d8992a4eb28ac4cd89b3130228c44ee8dc1049e0aec46b4b19a4b22c6493a8a3696334614935925311222c646095275963a49aa939cb5517ad49c60b0815910f613fa937d22724db1c7c92188b6a4d746143695269912622445988adb0bae48dc39052678552140a932ca37145648e49305093944a424c49f52598dde4962931c9731866273a930c98118662772798c9c513723cc44a7525f9c9e1b4a92ec981146a266c1348981146228d48ac89b2a48f22dc42e9246a4b7240c92cc6f3146d495e3ad86aea47748ec51a52558aa6181c92a85d710b22a3456d88990e3e26044ee8c33146949569158a2aa4a721645468adb11321c7c3698a34a4a305840ac84fea49f04a4086524d941a28c45a889eea49728dc84a8a2ea4932cc4923c5d713810b0e16186d0a48b26ec24189b8a427484c4fb514593de260451b8a2b141a28c41d28b2b228a2162921c85d10d2175c920ca05144a317c4f3523f944e2cac519523d944e28cc5048a1f0de62f5c5aa8b4aa477289c5168a33127e2d5459552399532304a915d22b246e234476652378cd6289291ac7450b8148ce72886d8a43728d451b89ff2436288a918c6d1145948be448922d95b643da915c71d116e217459485d70da2289a912d225145d48a651a922791a228aa912ca1d145a27e44ca8a0722830c9c8a0522394522504517897f13621f0c4cc5221946e282c2af8a20a42b4854502521f943a157c503521d941a288c84789fea437147469d52199412157c50f521797221c7a90ac55f1435484e28e8a1aa4231f6444986d1135e25846718a08a41f296c37f89cd0a3a274a906c42d0729482e49f8922a413092c12982451f09106e20d8ed6a40f040c09a82b2a40b4024896520383de0c82900c15700f602fa1e5c3a509060f2c40c8886a3ff010c02282e8a3fb09840d951fb8eb6427a8fcc26b0c1e1b5a79ec75b1e7947de21684330b9547d61018ac3860a0d9245fc20f0c5a075a0c5ca7b05be14fc29988bf05fa04241af83630502062a3b8c899152617b4225889114da1dc4119822f07520524561417590621f640ba4f0d9e1a21ec28151f3990a124c2428a00974311fc5d051f1804a134407b51ef8c0a17ec31381a6a3db064411442fb8fe60bea8f5c6270bf947a6454913ca3cf09a48f2c6170e19478e05982a6a3c30c6c2c08734a3bf144c5ec51dd86260c648edc31b200d239615d8bd911521f3c47251d9857633945ec51d78ffe192427648c78cf6231a8eac7c920e9474e0cf8248a3a30c6418d8006a39f185436c51558cfa45528e6c0b5048d41a63399068a3970aec19b51c99ac618028e3c27f1a21471617e82aea387068c13f862d1b12431a8e0c1eb0d5d46fe0b0846103e646f60028007111d3af60b68ebca3770c1c0288277060a3f0412251b98cea19dc7e051b78d621aa40ef8210a34b186c8d251b58ce61d1c39851b384f237328d8c131031146be0038005001546b613c8d10888319e46b142db85b6062a1e9c3cf08820f4a8d5c2790fc146a64f38c4913d9469e5858e04a34b09cc19c51a38bfa069446951a186321a6a8cfc451076936c61088db0a33b00ac07a519b833208a28ccc3130e69465e10286ac968b2d142cc51958c12094c36b51938906209a8c8c281169d3e0e3168f82a31f0c34396518d8cd632028c5cd9b0e5a19e47e04d118346) (ReplayFast.packedGroup 6 0x524527535180c206a260acc150da12b663358ad89aef09a41d28d76a69f1a9c1b240d9848203641245231a462224c4488ae315b61c6c3358a2f140e27e48478a1ca69b34d47e082469d3719ac4e14acf959e3a6a6afc5531abd493651a86d111322a4c9265321938e4c844df521b9d66486a9a4c15f2691486690c8a34a697316c4df534982ae13fa759ceb313fd4d1e2d783629193005c00c88c8a68b26fc9a1c55f13754d064cd826513b94cfe0ee82e8a67b09bc4b5533b939a276c4e9908f139d4a3e2ee928ea6731404281858310f54cde5038c9112bd4cd64fa8a0313221d7c4ad5333857626d2998c3a515b138ee0958e3aa65f0e94996c89915262e72995c2a101d94ca61d28b9ca64f26845fe89ac825f04d409753259cca24c2991ca030a3a27c2990c51d13714c7e1af8363052e225298ec87b260e160c3984f319e62261298dc2c3024634ea797cf2f0da5499e933899ca633147450e531784a609ac4a653159356264c129821aa627282c4fe89990ebe258a988cc9901e60a5c0c64e9d9d3a45160cf824104920a148a2530f894e2a7a986c07b002d4c2e39a930709f901de03b8016a613120c7b1530788b621ea982c9b505e22672981c17f1ea1478e124824123c6005a97dc4fd25f6140a980ca0b145e2ff44f652ff80ae043297ec01704854bee0ad924ea5f319dc1039256a5ef2b6c63f5279834a092274ec0051d3a34d4124501993822cac42c8ab9203147a693c91e8947328e45208982a5e34bc436852ada55a271297ac4b119d90f9e1f583e70b814ab695686d0a5e72f5c4e052efa5de26aa978c8931662270459589c6a5df380c2e85249a492224a969c893258f2c2c47889c6a587081c35752bd8b06161495e5283800a043293ec52f153d49e642e8b2aa47f289c4fb8a0524264362478cd4d138107260e4863511e2129c0e488f1086648f631e839ca44f15e423152118c6a4b1a0e4c5dd0391462695f85d4a14b27dc9618a04a1430c542c180068a7f26ac1298992839323c429f853906e24a0c969836b06d214bc29d84a9093a45341c292bb039249641768607245248fc91e88d12429072600482ed0c0e0c54189830325de001c0c680bf0d4e1a8c2298b470a0a191415481e7039206440779211259e23444ea8ca5132514fe93e928311e229ec16a853f0a6610cc1ce86410c560fb41f5927f25a60da41b583712576428417f92c9000e1b14230819b231142869778607214a0c840048311031a1b1404f823b054e4282852c2ed061e489c5138a3512fa28b44d790a513b1489e93c9226a4fb23c4219839d0c564a0c969836b06d249fc977927ca31346240f391c10d1e118c00352ef862a0c5c00385830cf2118a95dc16125754bb643f88d1112d4bae50589991362338c4b152d391e2129c96952e98dde02a46c152d391e24b4c54f52e7a0120aca972c25d22b14b8e51189ff133627744858964a5c314d402352df93fa120c50552d9a5b227fa96ec50706e24b6e3038348a5b324fc4fc52cb80be4b2a96bc9bb0152253a96ac1f30e554a0e2ee9282a5a718dc5584349938a26e49228d3a868f0d1c1a485c8a5a32e2c642509f8e92427a967c8d114514b360ae815900fa015a47cce5111f227628e0c1f323814b2e0308322a58f18f41cb52bd9ca632ec94dc007000a4a6a941d283094e23c295dc05f02b221ec282528391e20b9c93f8a9f00124aec9418505257a058453d92c7000e0c7c23092c9841a4a4a963c1610a664a22962c9f72587436451352bf90c22a3457588990da227ec6428a08a5070dc4478843305ce49fc54f839d257e141c3039283145227f45058d9f8906367a941c6070c564a3417692831b82194c84952838dfe22a4451885d15b64a0c2e892370e394b064fe8a0b21b228ca95fc0092576141495ec1610e4e1ca42c191c1000d4aee096815902194ae612c86d2a56f26ac12f895ca423289c4cb85d716624842478c5dd11e14ad6660893ea54f2a4495384fca567001422c8d02a563304451752af89064632956c8991526406680c89c2872b109c1b58394a5573cd402352a9946a27ac5048a2d127e0e946608c5ca4cf49144dd8c91129d08ee077823b01ed494649f89d6a477018418e48f185da181c47892671e1a042c36192a709fa48ec18186bd24b2154c954523b91e2499c786810b254e13f415486c30206494417683710c0e4aac956832103d601641c28389008e079c91d863f255d49be3358722a477154c303923b0c5a4aba91dd25924de48ea957c6cb03354ab630383152532001c729890f10fe1bbc32985d1151a22ac52d86cb12254aae18986bd24b2154c17692a986e248fa953c87b06d6016a952c85d10d2174492052a38cd62652950ca27146627ac5048a2d21fb194c87e4cc5936226645058a2f12c619ac6718cc50e454a7e4d98253133549c65158a37141a27bc6e08a3124d30e944735267a4ce23c291fd2290e3e22dc42e8b290da248fa933c6bd251d495633589d6a4a3017c938522d86d20ed28a2c07b0171241e3358a2e920b0f9c216848091e30b9c4788907228a1b6c47882e7120e13f48a287270aa61b1492a92510ea21a2c352874f0642241428182a9020622040c680c7245a0e0c32080470336079a916c3d905da0dc430384d724ce49a4916889124631b44918929593f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c3798e8327121c7a0fec39906d6140c08180b90bba1b142a983710c0e011c16a87150d861d441ce864124524e145168a2712fa1bcc335871b16aa360205cc39906d6140c08180b90af63be42c18007120a17742a9836903920dc430384270cf63dec0fe862b0c5a00ac30281a5240212b491f84d7055a1b3411382b701de16c451989fb1412287c624868d96a6423a2d8c6d1112622445858b751892282c4fe89b1209e258a256c62b0c5a00ac1b8860707120ab480482a1095a128c07b88f916321b444488a6d11a228144d582cf985225720fec5dd06e2181c9b985dd0cf60dc430383850712191402381fd059e07d415b9009033e0fac46f8d5c81bb07a40f340b987320dac77c85030aa607241b8860701721a8c34586a501ba1884315862d255e0adc2d89009058e0e243ae92650af2001c0fa81a524f61a3495045b186d6140c316862b0c421a94345810306e2181c2d8804507120bac3ad93728b630dac15b802b1df2154c1b8860722ee0e743ae85790b5216c400381f5034a0a8434684ad01ee2c62950c9af05e2276258ac9d516fe26aa06ec55306e2181c95782b70bba0fac58a80dd20120e0c1c492a11496492a06ec60706e20adc352868b03924bbc8bb838301b94bbe58a83eb24b2154c3ae8ad5271a15e400392c3833e07d2957c1c9055943f64fe89f113be43f44fc52a1944a279c50292af13ed494e951866b145e0aec4eb521b89062ff26aec99314962662167d37f03cd03761b88607245248c495040b987320dac77c8369039202e431680dd055a402416782c7085a31062d386770d5e07a4302468da4ca1a3451fca3f04b209744b6468da4b2494c369889115b64bbc4ed8b7f1361169e003821101c5037605c839906d6140c77c85dd0206072430382ad01ba001c33b85a7008a10b496182ea8b4f02e41cc836b1df2181c28181030bba18ac31681c9055a03740038677056e00ac2a98371008e0e748bb81dd0d5e07d448285a7034a480415084ad01e61a3458cd381135d1a3658c926481bb0dc42bc80e303ba011c1c4937281730e641b585031df2177408181c9017203741c1928e81bb49642a981c906e2181c322868d000e081415682b720120fac58a842d18821aba05cc3990bba49642a981c906e2181c05c83830c8248a406e82ac817302e41cc836b0a063be42ee81030c0e19142c6868d86e2486c07183890416011a071c45308c21aba05cc39906d6140c77c85dd24b2040c2a983710c0e15e400380b907061904023819b245208040f380dd856e45dc56a83ea81730e641b59259001207241b886070c8a081415682b722960fac58a80b9271a3574216917681730814303819f03ea19a43468e830496091c0e780b901ba038c2e5538d962a0fac92c8a3924a63a0c9c4c66b26f54e1e9c3871b13d628b45048f219e4222da1ccd019254e0e6435c9019073207249c4538b8e7e366a925d25924954e261b88e991a064e24450800b0c0e18d431e86290e7e21fc44689010e5a194c1d2866911cd4e2692c8e990aa618a46818607111e425448053858de62b529b4c66b12f548c63688899152623449204d5da4ae31063348d5c962b28ac5258a3695ab48cc4498b310bae4da2444c483197d109e33d874725850fae5198a4b144d0e6656a9019084e072430392a70aa63a64681889711162404788938520322c540e492a71d32340c213888b0a06040c02d8059002a005c77c855306e2181c2bd800b257a1ce438a86c3228e0adc16683991186027c4538c41031a0fac444521b8aa649642bc923124354e1e7288e82962b2b5480c84270392181c9538e991a06225c44589011e2218dc58a888ca70b223c3359382962b225c00586d5074a2c529c1c6f31d053c4600b80190496094c12388a695ab406421386070c4218ac3168f111a062b529c0ca09132e25f44f589610e9b093c00e80a90e992b561b88897111621fc438826915aa175a9bfc1bd03e9237e46888df13554df63ad87d6a6f7275c17889aca6f327a44e58c0b134122260778888884f1b2c2135093935627541789092963349647038b19259e4bbe368889316624bbc6ec937785e24dd632989d4884f40640e4842708664a3a60aca33146e28bc5058c1513d9109e2ee83990c7a109a525cb2b149631229b4ca2712f2275491b9368a6e748fc2eb88d1257e27ec519851d143d48fe91f8a28a53b126c0908702884f0dc480c81c9084e1b142ee8d030c0e4a72932d26514694dc6084857d09fd4dae4d789d905e24aa29b4c26f1d0548d62bd9234884f109c947d009055940669b5928f0c524062899c1a5048140669b4913306e2181c80c89c6a6df17b4503536da5f63c3443d805f249d02e69a480b8a26744cc9b5c6b9251d44ce0e4928f26d64da4899521194961742899c63d24221cfc8238f11008644cc39685850b0619ec941536b83924a3c1b8860726d24dac4e089b91b3e26ea9b5cfdf26414da631a928ea6cf4c644fc5323a646282a98cd319145d3f7e3a08fdea6cb240c3815363939226147dd89b4a6c3273486c89ce9aef27945018a1d12ee35dc4c8535f930a4d765ec89b495932e34564535ba66626129acc0b51f81164e4ff86d111222dd444c8b8d141a3acc86c83a50b254d5e51a8a31130227bc4d98a0d04ba4cb61d2932d0da54d562418cf2a6a7) (ReplayFast.packedGroup 6 0x2a6a668cd9b215e0acc66884f71536001a957c2af09ee411a6bbc0451aee15ec3a290470e56366c1768313062e19e468292a9800e334294ac9ed074a282a944c6790d5d4a0623886aea14f1bcc85352718abe46ba2c9c6c10b2549b62a99094a4cb181c5ef4b85970a1c7292ec50109fa040c2058046a4a7141c1ff84fc87df171c1f785c49a1b3434517524d94aa016a923c005229145e62418d28a1fb14c497045938b2618dc8bc45938d92164a2eec2ff0db5164e2ee855324b218dc30386c70b261b44449889115c62b6c5ba90a70e361c7c51789e913f22654503866f09063a9c869814921fa149c74550fd98e2021c7454f219e42316a5b4c10b16d22a42620cc3524bd30566d087c503f5177636386370c72181c2ee8c151882489487e9356a44b0b1c6bf4c41a49a48946f48c40a1fb0b1c87e8a2d18222a4c45c90ff981a24fa87ec6d11136215444c8a930ed2224c5858ae304260c9492c92b11bd224e44bd89e913f226b450e931918a2097438186570582048408e849b0b3a0f240d95061881a016a817c40d000d35de022902e988327ec4f58a09243249b260ac6070c7218dc2ee86c9182a35dc4ff8a351446266c4ee8c410da135de60a9259244a35dc90c866b270d35de9128e512466224456d8e970cd6316c6bb4e97a64643fa620c51d21f92da6282842925cd17765b492590c6e18e430385dd26fa11f428081031882011a722ce970559177631b86390d924964303917920c224f451689fb13d628cc4ec89972552282424182f30bba0e944548b7b21ae391452d51798c0e4932830c6072466224456d88991526224c5858b291ca241846088a2f13f2275c4ca8a0714b6195c86b848305e62c6c7455061a4a21c74951893f12723b9c5174dbd945e25fc51989db136209bc8ac4d5d83c20baa5b4c5310a6a011c92c86370c72181c5b48c418d921d6c62082ed05fe0c0417e92a924ba393c369889115b61c743348f3508ee482a668c8a71202225c972887096d318e43038b69145e25fc5198a3713b619ac6684b698c0e18e431b86c90a0e49648bc85dd115222dc38182b716d20ab22eecb290bba48cc51683a513d52da61768b688bbb21a459492330bba28d2616cadd127d2da65b4899b17b227725b4d2531ae9177662e8a2c87d7001c0848504817336f405c4349a0c201ba0e4d215162902e61a480b908660724315839c869318840e4c1c91b7a491c05c42278de62fd20e4cdbd01724b7405c81c914f60b5495741c99b7a02e42198c2d1b7a02e428383710c0e0d240e480b9086636f42ee839b044e32e45b483eb05ce14140848d5d0e8a1ccc00343eb817236f4283837125b602e42198dbd0bba089c65c8535008e49fc28381c906e2181c1f59177041a1d6c92b835f0cd2092c96092bf24ca28245038bd51409499659592c487d736f405c84330bba0e74320850703920dc43039265251e4b0493883eb24f7276415d8996a4e34d84919889316622c2c2eb8fbb1325491e2198c2c81bb03740d4524380564caa91ecb7113bd48c62dc8362a2f3282472890ff941226344e786d321fb3d3c449501988ee489a704c8a91a9936f625380b89abb19e439886a308c533de3299240988345dc1564c2d8c6a48f25b2d17705612d565b28c84844f02e41138635086618f435e839c844f02e411384f70a0e07241b88607056a0d22113c0b90a7230b45aa838b044d30b60e4839901712d5605c81c920320e6627b82b481730e6405c8b548dc31b844cc4b5586d613f25a9c5790afa001a370c9ed13fa25fc5148cf712c5169e4d4851d134502e605c86b90b4d1b6e10383628b4f0e642d3928d0dc202e431e86290c6a154c00483710c0e2d541ce80431b7a4ce4942924703f9169e05c86b9017218d431e8b55073a01141cc836b1df22d4c3708c2d0c7e163403086db0b4d30b637080b90c5218f431a839906d62d5477c8b530c7e07241b886070d7e4a1492c85530b1a01840d48c2d21fe488a616d243115222dc38d923721fa19ac89e8a1c96ab1af405c4b538b064e2c00346e181721ae40e480b90dc23f7c92c86290c7a18d42a983710c0e1af44e48b190bae216455c8bf521fa120c6088a069633279c4fb8a05252e2892370c3990afa15e400380b906d6140c08181c91fbe18a431a863d0aa60dc430386e10b5e2d4c1ce804516321afc17582ac963349643aa820716312d4e92c875506e20e24023820116331abc334927124864312370c7550c6a1af493f86e10b952b56107827f06b92a9e8bc85c2920b194c4e044ad854e090a05cc39906d613f41cc836b00120dc405c84ad0a063be461687150d86177436292810aa6181c39c87510c561904948922915aa271246fc9fb09062822385c25d134516c670489a2895b02e42ee8227938a0dc430392f083fb3a6c38d40b987320dac05c8ef9039207f42c188c7000d07f61cc8227008a0dac05c85dd0d8649fc77c8369039207f431682ad059a12b494482cd0e16169a256c74f1881089e1cc836b0a06040c05c81c9154e011a0fec39906d6140c05c85dd0d8a3be40e483710c0e07f421683830712191495782cd095a001c2c682050aa61d3c35791450cd2089c9b58a34844f28e411389ef146228347598c80895b154c2bc84ad146a164e94a8a2c895b48c44f78a310b26288a113c6d31122)) (q (ReplayFast.packedGroup 6 0x1b5c4478ae11391223e4c08a3111322a4c4a289b30ee2162a16bc53d139249949f6853d05aa0b5c53d913b1522223a9d0cc2b14ee368440f816b274149969f686990a7a288c4ee8a351462164c36293410d86181c51a86d311262cdc4ff9229a4ca266c7e29228a4cb28d430386d311262cc45158c431336226c42a889915262cdc4a292648d331d3c34c5265a11a4fbc7508c2b14ee29e4405881f275e158493253ef8cda17ac22493bea7db164c29e8a371b8228ac51a8607172d4fae2298438a7d314cc8b9871108fa02e48e08439278713ec15a4e9f82c23a7a979c715278629aa897d08d25e537a6379824f1bd11a6629987150d3229ac299912f0a014f9e8668866a7cb02e421c53e398ee305a9efc2691e6f00f479b53b9912649b69228ceca457120c4d14f5f800e3d7a7bfd17705fe0d8a6f4d2f3007b2cc401e4c419efe46525c3d1f9010a2e1c4494897851606440e7453da7721b0c6f486f3145a181c9368de9138a181c2c98c410c824ee46f4853d0de628b444b92192129225e9dc8a911bd21d3c9e18a6b0e2a0b5444b453d93f627ac513922b0a7a2712915c3770de648aa29ec53d22e63032977d31f056937a62c992ef0c0e37a2977cc410c824ee497789e90d864f7a9f0d0a7112135163798d44a7bf42dc4fc53dd93c2157c4f253db80da01a42ce53d9823e41d29ebc06d00ce24a41d283d0a7ab013c08f91d4a7a3083c145875b1eae0d7a9dcc5930c0e4f4451393b91465225e92e8896a7a7148432c8d8ea7a3164c30393d11bd337a451253d18c0e4f3c6f48a2ea79f4f3c5f44d879662361a9e7c607219d4f363b9881f003e0f4a9e5c05b081d4f263ad8b6ca78f0a5c0c38366a78b1d6c0bf8b6ca77b230c28e889ea77719a45c75205a40a011a620c593188228b4513897d277a1944379866b27761c6c45b885d182d4eee9dd93bd0cca29ec5358c410aa627149e1c1030a014ef662089c5188228b43798607277a42529e0ca7b041a062a9dfceb70b2a29dc21f881f275d4ef662093bb277a1d4416687150a6648629dec5530b2631049dd8645243214cc3a7847f0b8e1c542e0813109a214040848188a77731049dd538d8cd64e329ddc593144e28cc30393b9a71228b29dbc083019d4ed637688a921163b9a637c03314ee208463753b38ce20e9c2f54c6f949e11ac63753b186220c3c92353af949e11ac0b58598a75b26147db896aa75700840db53a980d201ac19d5139800a44e29d3c43f0bd542762cb909d0b294e962cd93a3903a11aa81cd0390b8d4e86235859ca73f1bb42b18565149e29dc9cec523057a1c0a9cdc9fd06f24b049ccc4230ba14e5e29884389a9322743b6889316160af46a48702a72b2c2c5988659229e107c6c750d5857e4352752ca770fce3a94527508ba1ae422a9c9ca4f14ee4e462938fe70e0549961d485ee988331042c9860725de289493290cd271f1b14517538d8de649cc38d5389a19a4bca9c3c75b270b061c5d052b1859a1c52734c2b9066d31062c98c410c8a181c37992ef12f626545128fb704d2194432a86d311222b6c36189f925624e1c73493850e3d39a633487511272154c7348a1d0a6611fc92b871506ae171a734c66f04d21b4c4498b3716621594734808704394e1e13486d311222b6c6ba938585da35cc4e152b1932a25ec1348a251386275c369889115b6224c59b8b3112721bcc9c2866f25621c7c1798ea11cd14ac633786d3113a1db44488adb11262cdc3798719256205142b28337143a0adc299874f0e294e16369889115b61bcc7418d750aa60bb490f85330e9e11fc2e085c7056a4e06268937f829e049c0c452b19d423a2a620c593188228bc514897f120e26641348bd498834ac419285930c0e31029b9c80906f541562978fc298834dcc620822b24b242a4335893512f2264c13486d31d0622644488a9315b6317449f844920a94dce4bd899523ce2892979c8671821497e59892f29883497c4498b3118822f5c51252b18c0e48cc44c8a9326e64ac2929c877161635349298aaea6e7181c2c9923311262c2c44c8a9318224dae4ca89d71f4628929b0c0a315fd4d5e3ad827708fa1a9c23b8f5723760d7a99cd1bb04854cae23e8046a5e309bc1388948a5df181c6f44fa79f4e1402973c0b3002d4b9656e871ca5c3262412989a0a5bb262c12989a2879f1d8c41083ce88db09a4139894a879f0f3c1e8841908d94ab64b5825d1339164e303859325594b6e8bb91c4a58b0b2415645db90ee193a2c9c5db0b254a869508a34a53345244f65061862e0c4c18a80051b79360e3778d8299a3103c681488b8c6e18e42c9860719a21b1c36490610172222c82351599bee2f62686c8f91a193a5e27d836f00b1222e2c183b70b0a0ad408584fb06de222a686c6d1112622645858a931a1a17bc94a8e9719fa0e948a4c9df0a3a2792445c00b1116228400b88971186016400c920921d71bbc8ae5061862a0c4c181831720c24acc54850619aee001c7c28923229244e4487888d25724cbc0054dbd85da0c5418b92a89aef418494c4cd18c72164c30385070d8e1b246bb90fd19a21d1c43592af05da0c4c0638dbd148245644ec89af0dde2f6487588a8a2b31b4c377889316162f644eb896d22b2267a668d0fd19a221ac1818399208d334695782ed06260c5c66852bf8b06) (ReplayFast.packedGroup 6 0x15ec36888991122226c5498b7510aa4c9484683bb0c82110c51289f713aa286c50284831d4e2b1c3be85071b364acc7e2c00710fd1df64fb8eb7214a165c2ca8141083229e2221c57b0aa639443688893166e16142c184430a0e366c9598913000e230c7e292ec88871b4444d8855264a22445ba88991526224c59884430efa27e44eb8a1d1886120c9df84b68efb1b4444d8855264a22445ba88991526224c5718b310efa310c2418c71158e42745338cec8efb27344fa89710b2e16546c0816f08321df2221ca0713e2280c4e78c4308854236303818b05ae0e0432386d111222dd444c8a930b0a160c03894011b364e9c39650618626411a323c07105ae191c320818b208e0bb418a8313062e4afc00292a899f3194c52d4a6394164e6c1bb8483263614aa323c18b05ae01c430386d111322a4c8238317257e500439543818316191c2bd818b0c8e16142c182d70d8601c41c0868b9b36394a1c0c60703160b5c361868b0c82122491988930776191c58580710dde33e449a89d51436264c5ec85210a46380440283811b364af2323c6070d1619040c586c300e2191c33c9061208d1a2e36186070da24f7c36888991526224c585936b2152503a16bc18b0c0e1ce43a2868b0aa60b5c10986cb0da2224c44c8891113622745988b0b15262dd442a876d264a298c1dd8641211a28bc51489db13fa2884505939b12fe3adc2418ea704de2b1c53b93531d4942363778bd7144a27dc4ea8a1b247e2814909848321ae165456384192741298e30386d111222dd444c8a9311262c2c59893f3147350144f342d783161a2c2a987390e8a181c16b86d111262264448889b16622cdc5498b7510aa4c9451c83bb0c8239445318a2f1452276c4fe8a211332282c9cd88d1090608745638491227d298e368889316622f5c36888932426501a51cc6d111222dd44498b0b211a4a64991940527d2439c377865306ee483c4c542d783161a2c39385850b061ce434b80b90e8a01c43038be91126226444d8b3116162cdc54988551472190472883bb0912154c5318935144a28a44ea8a1b13261bbc5ec850705ae2574265908894c739442a98bd71282276c510899912fe3edc967865506f6202401982b914c6085a51cc8991526224c58586070c8a50349ef936b281e181c51c940aa7bf226454993dea81b3a7415a468b83161ce43a280710c0e50341dd94130d962fa444988991122226c5858a9316ea21543458935144a28a44fb89d51436281490985ed0dde120c37f8ec1282f435c32b93a08d17062c44c8a93112619041dd868b23321ce43038d87282b250451789db136225fc12c87710bdd504ea068641031601c434587390c0e191e8cc9233112229b444c8a93112639443238a25145228144d588ed8dde23b2323d233112229b444c8a93112639443238cf9a19e48ca323ca2f1332282c4d8897f0bda3edc3238cf8a81b062c39c87450c0e50343658be9112622645988b0b152650449f9d2c126462f5c9f95411944a503e4f38b51140950360c587390c0e01c4345919914721b4c4488a6d11322a4c4498b0b0e8a502c49a8a2513ce28a44ea8a1b140a264c4d586ef16e23ec45ec8e3f0cda36842908c2aa8171b4c44c8a9311262cc45eb93dea813157453c52c19a9a27f44f68377258142368469407945227547a78992a11b2c2c6a689fd211a27b29efca2f277327b45a88a0aa75b353437789d517b2264a038d3b90c8201c436186070da2226454986c51382270c4dc93ad12d626149ef86470bd9501651289f724362812a01c9c3137626dc9228bfca80319a433d8923000a001c8d78b7111194ee603886c30c0e1b449dc8892a47b27e491e89f098d34a0c0038c68a77327042d5c9b7211a26e21f7c47f0af60fbc91a84d10b56049c2804071a51a01c430393b90da14ffe59889c1136e26e43298a50a7fb0c64396407180e2271a9fbc67b0636394a038c0710aa61b2c9fb407180e2062a9fdc669155d01c630386d111262c2c3658070a7f34fd436853f78c0e4fdc320923324bf497c44953f78da224149d753f591264fc658593f0a7e728bc5a889ec918b05c446253f1938e3e8e99088f080e3271c823807113823e8c4da53ef830a171a9f6c29706c94eb69d689c0a75f26dc4488b7511262c2c4e18985136a26ec9d78a5aa7d328bc90d89fca75f1ad45fe53a7862e1cac95f8553214200148d789231186486c44652f3862e4bbe003800511851ff63fe893ea4cb2614135894ea45303244dc513b93ae09944ca4a7b8812102c1dc452b8066211c295488f84a608c236bc5211b1d164e132894a8a7b0b3417f92ee83174fb4361853d031619044f78593145628d485b89fe83174fb42c9853d146a181c32289810776062c362888f1335062e9f686c30a7a27742c98a3503164fb436b8a2313fe28c453d8a351302181c13786d311262cdc9144a7b8d8a4fb236bc981145628c430386c5133609a436b88930af215f48de874f0a662cc460b865113924fa438a42d7996205c4290852305ae166a221ceb70b2a0b5e53b881f08d6110c9d3418b8b2614f45158a31146a0b5c9f68a7b0c82083c4f7818b139131063a8871506ce0604535418b8d8a266c36189ff0ea2181c16692f3031631044d94a7b8a7a28d49f682d70d8a266c2c986070c8a26041dd888f84d2))) (q (q (ReplayFast.packedGroup 6 0x2dc41e585d10cd2442a03cc07902520272a08cf8b26bd503e81f89649d53272c4a880851d514e8630693a0a81b40fc4c2540b86ee4f72a03d405280e1542a02c4372809501e09c813306cd501621786b2a7ef184c4bc53f3a4424c0231ac0710d7218d29f4c00920fa14129efc36d00354f765f98492a7af27bc7598d5aa79f3aec4b948e191c23afa9dfc1ef03554e9e0c58962a743021455d503d93fe283481e8964a737015c02d805918d14dbe6798b70a69f0ddc4f74fc5800a3f129a5c74317452a9e5538f228e9b25c44d1898b0e9a2552791c7550c7a18fc015829b030e134c07a85c920fe05749a74aa7850618f431f802b030e134c07a80f7154e02cc29a809e91cf3c8c4b94833a3764bf231ac9c3138e20cc4e4860700e218f4473863513824dbc335934aa6df4f749c6534b93762dc454988b926954d56329921186ee484489e5269a4d228ac50292b3242a332a934c37726aa194c33592a524d222a49918d8ea6ab487442f8c1291cf01c435e89c300e218d4419863d0c0e138447352a9956e26da473c59113724d545058a37128227b45148483074a241c1bb88e70bd619544338ae3255232129aac9b713724a349b78a2b140a4d54920536fa6de26e29ccc8a91c354dbe4dd83771656216455c83a518ba27229a9cbd713ed4aa69548496a5b319ac50652cf96e2219c5498b3111721c7496c837718254b06951899aa57b19ac4f752b3a46e28aa419c0710d7a01c439f872b0c6a19a4946863d0c0e20cc95989c2906719a44f08a0b13e228149b7865306ee20ca959d2450f162a4c5b889b697172e2c63852af953a491a954c1230a5548fe23e8f56a477093c4cb4b3989fa2ce4282425b8152096c119517f86160c3492351479d462822462c9bf136a26744dd88c5129d44fe8ae89cea223017c91d510d883e4e62875c45f08b60dbc02d50618e923e826b5c07b1ad6141421485009b7b49145fa4d43a7ee1cba686c89316163e8a445c15302ba03d2341c20906b90b5e21b84fc831727f45058bf1133101c60c580710c6e0b5c51689eb1a1a1b0451986830aa615ec3638a09143e27ec90d851d111620c43778d428d07062c0388d0d0d8218e483090eb0d0601c40c58d0d21d64afa686c9c505af01c431c86370056062c30382d70d8236f42c185850af61b1c26b86d111322a4c875888b0cbe2d7c0818647221a0c5415782b7201245dc09881351a1a0a8407b510d800e46bc002892316a22232875c6c121d536f603882d70316418431c910d21d61a0e445865f0d0634146de8730a21b062c03882d7257e43ae34b888a96d32da402d50e7862e2d8402b50a5829e049c941469988521412345d15d13710b5e4e1860700e218dc3688899152626dc5a889ba80e3062c038868b0d320b5c65d8d87862a231a16bc7390e5e0c5418b82d68d331a2c038818b0d3232ec6c387471b35361e038818b0d3215ec5198a27214a1b2c32986ef143e361c50450a593b228cc51386530dde181c79689968d33062c34c90469b0f27ec531c48322191a660c580710d1628cc5138315062e491c30386990ef32a446bb46998a0e4442345c07113890b5e95f924680e3062c303807105ae1a2c4fb8a0509061b4444986991db228a234cc74713820c0c6c3468b831601c43bc857b0d321a2c18190468d3315ec3a386990a662bd47f6904708fa45fa3bcc18b00e21d1c53183030ef2361e16692af0e5a1a0c38a477980e2062c531830305ae181c368889b10aa22445ba88991526224c5858b31211a1de432283bb208e154c2c18585264a2f5c51789fd12fe394c241867b096e232c4d8825d0ee11de684683030e8e181c32080c925824c6494c921b0ef22dc2531c18b00e21d1c34592bf14c61614803830b118d298e5d3904711db0c34803468ba79e271a16bc18b00e21b0c16b8a25145228143a386070da2224c44c8891152629b44e083031bd6279c32089790efa160c2c2868b0c8e26aa345c25d11d90b5e3038bdf00e2062c16b83030e8e1b0c3038d87145e1b4444c8a930efa160c2c2868a8efb30c439842d78c0e0b5c5ef44438cf6401a16bc6c3138e062c038874705ae160c2c2900703160e063a3867b1f190b5e92986690e5501c60c580710702110c362877d0af6418416b89f713aa28144d58a2907df096487542d7831601c43be857b20c20b5c1c086c50c0e298c32283bb07de141c368889311322c2c5498d4d2829298e3be859107021b14221860709c21904368889316164b0444c8b8d16623a9486689fd14c627b2752c93927ae24823bec18b00e20b5c1c086c50886181c36888931132224444d8b3116162a4c5ba88550efa160c2c286471d4a27dc5028a29213b120c76c4ea58aa62f5c992908d145e276c4fe8a21273626c42418ea71d6e2b1c28d477d8efa19041dd84430c0e0b5c368889b10aa2264549889316160e0410986c51d4a24d451289f713aa286c2f68a290a3a19b437794170dfd3a960c586070da2224c6c386d1113a1db44488b7511322a4c4498b0b15c62cc48468941145e276c4fe8a2112fe4e6c241826f0bda2b1c334873105da3fa4752508d93e2280c89e8a0a8efb181c36888991526504430384430da22264549889316162cc41c086c527e5191e189918b228d110e365838183160b5c03886070702191c2a985830b0a) (ReplayFast.packedGroup 6 0x947bc41c9a1821b3ca3b81c928921632657c1610569072635c90c110221b3ca3b948103920d24657830f056a3a746ab8a0b225b28bc4fe92211111355e8969323140e273c50289731f76194c3068d56a25b4964758912d283f287451294138ca6298a896d259225a4b3a934c60b24d14b3e4ea92152426483ea098d44a25b43bc4e989770576194c30691019aae1c02877c483283d40f648e903c9d6327e44fa89f71c26316c92988b4995f394c002892325de34d47e080071ebe46bc376824910fe1fd4880855f195d0d264ff8a231d6628dc28e92591b82415a0e4c6cf28ee1ae4a4090c110223ac492c81c906912cd64f889f9139a27dc4d18e1313be0bc430592ce8693282c4fe89db13620bc41268f4c839349641a481c92646281c4e789a517b24b641788b348393120c0e4503da20250ca0e4c6ed17ea33b445188b5241e194c0e4434993e227d44e6834913453ac635c90c110221b3ca3b89ff141a288c4ee8a371366147415d824d1d6240f403f9275225a43bc942512d831a04c489654818212140443582b2a8272e0c7dd50c190221ae4367947727161cfc03a92bf2182154c2c2800512464bbc00391af002a504c6e8887f277a32dca31863d09aa37f2860c73f27161cbc18b800525de001c8d7887f277a120c860507f89a641fa1d1c83116f214941d18b0b116e422c38f5477a8ee2712a32c74729024afc65d917f28c952063a3872f257e45faa3fc19528352e764338b9ca8ef51dc408547d814633bc75d51ab863246aaa3dc6510d5551e618c9466a8ef500c4e2545b8532190c3755403a806270aa1dc63f282d500ea2d94030af615e42be8553137649144e4900728ee1ae44dc89bb287651e41099474a8ef27244dc86b9287651dca3cd297136d51de4da89c728762e4c3288f8b17753dae2678f6aa8eb04bc31e84cf08fe000ca39c027204504be3ac8e25030e0a6c26990290c7e00ac83f80f701ea02cc7e0809f040e0c140974cf3853233cc0014bd393ba2f4c4b24b938eaa18f423f8b92a8bb0814a2e546f8eae0a641078dd50b1a05847104ac18d622b043555413921e3d7c776903f1ca5500ea2d94130d72154c4e3924513724c84a37890328e2253c8148cef280551c65f98bd0a8df160c2c29469200d51b65f88964a8d7259464889b2a8d30c2ca33c73f28cb19ec3964c9389aa00943218e1f0b1a057c0aa8c92a8c70014003888ca8c3098c4a65413a826517e35c89c6a8271be492289b526421be4a09545d8c7e1aaaa2dc1b51389516610481931af1515e0f085e4a8ab13440be85c4a8a70e3c02345bf89a211fc2df4b5b88f62d6aa28c0870a3e1252a27c17b06c9045624281148ee318343b84cc58de63312a26c60f16e14c460129310a89709847d652099f824822a24c1610f4942563799094a88f182c5b8544584c6291a637ce6518dd510e1288a4688cf3994233508b8dda422a3a6c60b0e9933ce3ad8cf2a623132c9884e75890639d2470c24d11c114f6101853ca41334d49044b7b874e2dea419c27710653c8e7918e24982b01ac60a544185fe0ab28a2c05d228940563ab90149df7147c77d528f808a4a3a9b6c4a926d92c0637a8b0099071424641511b8eb6446a8a8c62b22a141862c09060912f082444b52c98cca4b22850c161214147d613f91f4a87f182436950f188fe43c2a0ac325282950f62bd8fec9483084c520440588261012a1dc71724b546fe39491be806b079401a4d79852e35e2a1cc0870a3e31c2a1bc06900d60cf2a1ac56102d6165a774c6091cb63ba2a19c55f1a8950c639c8a9d0e562a8c33d91daa85f1cd4121867b0cf24d6289fd13f13b150b600c801704893e7e1cf8f9ea66f4cdc4d6542b938626fc4dd9245283d06d635c81b4a8530bc47a654278d6635ec2404a5f94be27c2a12cd6303ad06d635d81b4a847397c62d492b873e24aaa10c41f0a552c1e0428251160d43be26a90ee9d230944748541f8abe32faa0ec4d3282d506e0ec81d5040a06aa094c2f1049a04a2a0cc61326dd505e14e86eaa82b442c12b894aa8274a3493ecf8b17b143ee88887349d93183455d41b5836a271a630c755099e1bac7648c609c4b1d64269829b0dd536f61cf846507e506d66de87551c4a26e40da9015051e0a6414d89c1248a26144b5894f088700ec4db427d940e26544bd895f007e27a20dacdbd1c4a26e431a81b504fa0a1c14489c1248a26144b5894f007626dc267941318c106d66de8e251372092c31a89c1248a26d44ce81b509a60a5414e8ec9130a25ac64789b6836b26d44dd89c30eaa18d44a781b5136e133c23f8c610b923f7c54092bf02a6110a0dac377074a06d461d896b10620a4c571875f13093b263aa847f174217040738f7907f60da493e4c618eaa11fc2e485c10266062402f805d1d923182712cdbd0eaa18d437584cf09a600a44e189b91382253c92289b71c4a26d435f881119e600ec4b54e258eaa1bac26789b70c160ddc4dd83a509a6253c48c8e25133a2044a0980850ebe098c48189c917da363432c8b7b2769389630583a521f533ce10781d9229606741b381e31c4902762418cf30139504e3aa8fdf15024afc18c831b0795442e126825112a136f64e3928d1f4636f445143cb800a001c818907d008610a4086850082531e34773409d89061e2c54683770c16)) (q (ReplayFast.packedGroup 6 0x11dc2bc86b1041a0d2c87e85c68b172eb49fb89e684fb49642c594cf1bd25334897827ca99b281424194cc8b1728c450689ef13360e942c554cfa46e19ac13e54cd940a4dbc5125329940a279c512932912f137a66f489888e9b27c44fc89df0e9a27da6f4c9e91342279c6f4896e9e473c8c2be907e99e71d5431f8cf3283a00a2a65ca0b13fa28bc51b89ed120e332a9fbd3f714495326376871f1706386aa63c86d166a31f4a6088b6a98b275c4b689871bd2267aa5dd4bb13fd530ea5f8703115221a4a6089f91c2648f2a60c85d10d22adc92054bf93d24af44f385ed297b494c43354b38eaa527c87e820129661abaa5dd3d714554dde9bb8e02a93f527c26985c0a9733a3415d94b890db21b44e543a38aa615e42be8b53000a394c89c890f1f8a46bca3192ef124646f4376860d0fea32dc1d1921aa97327344eb89cf1396303c4ea403f9dda44e47e291af28c64bbc01f89129d1b1bb474654b78422077415654b588ee35ec2e094b3806a0ab2a58c1e3033952be87e925ca95b078c33354ab83920ab2a54c05d00c2358c15a82ad03a6040c6ae54a783920acaa52ca0b13fa26645838962a94707ac35854a1841635eaa4fc5c726fe1402a4ec90f1ca646bc97791bd1f0a3bb44268912a9174bbc8de91af28c6248ca45913883ff07fc7bf507f8536061c83f4c75850e31d40288242a937141c82b5499905a1402915d22b13492e163768b84a92f0934110547b821251a618882b4a8470c0c3974d83939a27f46c1898aa83f18346f4458b930226cc515858b049e00f44334b65926a29e2214c05f00ba042402b83eb08522d92a09c20527e7067c0eb5335916e21a459652f3a7e222d252aca2f14aa28a2967d275146d39b628e8e6c96130adc58452b58d661aa40f6821090db279c4f492bd12de21b44d0522393fa28a44f6837724454a163818e1b0ca6484a934c20503ad39b689e8e6d13a945960ce941a9fc728a44f6860b225d39b66c78fbb1c63194c4c94c7d9a8a4dec38f4c59810a03525e7c1ef05592d0e4d88bd913052c8e2828e6d0a012c6618787e090734ad462e4231849a08c235bc59b16863512209c30f062234d412241c983ca0baa0c5c8110316280c0e486b91416281c35d8a0513e21b3ca3b8653227a2f3c45489e10f9e40a441c8957288626920d7cc15035d062e35f81c90d721d5c35d86cf28ee062c181928528d24afc39792f325c6248c72985531b323f147af851d196e3e24a319029283d062e35d86b924b2062c4fc8a1d144a504c517418b83921ae435d86cf28ee062c20980c913ea27dc4b889ff0c1a4b3a209d25909062c644c889311436288c51089a90cd6194c6078ed90f161adc5fa89e50fb220c430f87d5104640a4557933512b6104c12880a919222a2c7188fe29633120c92c93f30a3a2c64591899b1b822f2c5fa89ef104640a4a364b23890619aca11418b83921aec36794771072062c06489f513ee27fc5d692ce83171b3ca3b81c910721ae435d818b1436288493489e490730bf41418243205220b415a418b89061b3ca3b81c905fa0a0c12180a304561ae492c86bb064a20e4408818b0a3a2c8c63e8dc1179627bc8148965105a02148e282b718b131f62418ebb292e20c45718e5a964731f4515418b83921b3ca3b82fd0506090c05186b90d760c945148a37006e241c418883515c62a4c2f694470c1a27b48b2897f2052062ca37882d164520e624186070c7a20e41d289ef18fb157c63e54238dda508a58cc51d132626ac51586ed0abe3e244ae902916314fce2418757133228a49109499205227b49f983770c1620c49118ccb1662083c31f866928f61742a4cc9b1292a258aa4bc51d0dda157c75d883116f22c2c42988b71b8e1c0c992859716960b040a28254a92b120c6488831166e510a53fc6ed0a3a157c38f8a7f18e1524e334901a98fb31f46a253898c1a4e227b3cf670bb152462f48c5a96ef120c5bb41c98d7e0722a47c7270569523603c82b2a91719aca44c6131995521e23d83f69b3334d47e08d991f09483e9c5873f257e4304907890ea81f503c51b54858d7228daa41ccc31fa1507e9c5873f257e4b8c77652f3a7161cfc95f891325c7161418b872e83931aec0e452cf8abe4252942d38b0e7e4afc81e92ef241f1614397512d82d6166a877c315062e3f12860c315062e243a81ec31525e5324e5178cbf146d29561bb860b0bad04a6376812883931ae440890c1039229542a9845308ba324c81e9323140e273c9078a0aa07b1ae440890c114aa0724229845d1926154c81e8a2f111227f281ed259207a507c4fc503da59e43bc81e82bb1d623512877c9f5139a384c15d8c5b1d632e0c6244c938aa628c44ff8a0d14463acc5158a370a3a32dc97189ef09aa18f464983f313020dc43068d9e94ab072435c90c110221b3ca3b8cb91d6227c45038a03139e281450592d90ca62ab45e783ff13c2141452a810b00153ac635c88112182072465c9285225a1ae492c8eb1283e3ac440892cf21de40f681e89d2a1df20449678eb1090652147dd948311523634249837721de2792a42c50709fa19ac1ff8aaca907204435c86cf28ee32e47dd88a315b624fc1768b6124994a1650689dd146e0aec4ff8a230a3a28ac51892591b824a145ec8c5908ea22a4042885d12ca305c26a89811aaf) (q (ReplayFast.packedGroup 6 0x2ab6097818f155a31860848cae955b18a435f8bab0d7210a46308b61155931863148bab0852001c2c68677053e1d5435d93f70d552eae22e84610bf52d0e2be8b53166b0014556429f83da07a42fe418f831e04bc14f86290eaa19d423b81b50d621aa40ef90fd09f92c664c98a051356338c4ae4b07941a266c4d98ce312c92a9e7128759099e0feca2d80268b6316c44f84a5393fe51b4506429f825e063c3aa86290d322ab455394af0a620a7c8bb820d14a6001c1808bab1bdd0a7e0c7812f0c521a645568b0714a60fac43d836d21e20a7a529c62900ba10a4156429f960e04bc314818f0d322a9c28386b90d7e13842fd81cb0c0219a433b81090d7649642c882af10220bb418881a7283a294c7918e8d0e3a0a7c15d9277116e36347544b07825e18a40c78699154e141c55694af0d721afc3aa859109c20adc0ee80350d5619a433b800707d604241b682b50c020bb418881a7283a37a47468f2294a728dc4d889db05e237a234cc10b0d322a42417c5f90d591546021882e831f04bc314818f0cea06d42fd85050766449a0c7c6b9031e04bc31484290602154234cc6991a09235e4cf89b10b4e2d0a2a8c6bf290110a60e58051114a17f20c7cb61025e18a40c7867511ae17ea0c7c5510eae2d840978629155a2a9c21481cb000e0ebc1038677158102ee05d818f02c5154635c8b61025e18a45568aa714a60db41f585050cee040c2fe855103d210dc21786ac955b006400d8600954f13f4280810927be072a529c6b9025e18a430085fb1ac6042435f886b0561292e1d98a5291af0ecc00d487993fe27bc4cd898112ca00ec515486da39223ba3a6c6f323250e8e4fb8a051456485477f41cb8c02358c2fd41b588b6115c2fd418b8bfa117c300412f831604bc3a0857b1fbe06d47c78315062e1ae440886bf0d7601d490792bf057636647e2892303960934a0e865311ae44e214fc9a314be360a13ed41528c1072e18b831505da244c81e90c11b32394c8d78b071dd904be367881128061afc0c581cb053e0e8c2bc857d28ea1aec35f86b919e604bc13e43a38396062c35d901503960a7c35d86bf0d72062c3a681cb0d761afc679818a853f062c3ac82fd05062d3c12083a3053e15e42be934c8dc745dc1b043a383d20ad41b2818710590a7e14182fd03161afca528aa71c49072e35d86bf0d72062c3aa86e30af215f41d1886d099e18f423f86eb204644bc0e5829f01ce0e647b541cb8c7a44bc0e5486d87461b8c2a986bb0d7e1ae4436858b24464b3c37694c690db0e8c0c586e30afa15e43aa86bb0d7e1ae431f941d00525274102886d225e480c826847d03a652b4a2e486d840a18fc35d86bf0d7252a46878d6528b90e8e0c586e30af21d541d184cf0c7a11fc375918720450e8e0c586e30af215f443685530d761ae41d1858b061e532c43c8a3113fe28344f78a2b2436433441848798d721aec2c594cb24b21afc408887913f23cac70993e7247921e62c588791496530445b871b155a0a24a674aad8486028c67c4a4ba71a27a243cca0513ce28949598cca90db2c6463a46e38d761afc40886b90316496463086e310f2162c9119275212621b459a94c506ee0aec52548798dc6062c35d8c610d7249643aa86bf10221b3c31f941d00522ab46cf82ed1e4621e4283853521fa3b6c1058fe30cd21aac0f181c903a60acc084920290f3507431f87550a0204249bf83212406171410288789b3f507431f87550d7e1ae415a810902064dfc687949d08ee527c2e490fd0dca082c0ec81e31af5343e10294a929561aaa556d16313da282c517809d13f91b8e0c586bb18c21d5435f881121d6162c55684770dc60bb46cf8d0f0a0e52ec76d90731c2e3f8a687c47700c21d5427e8d0f08b646da839c58b1db63f8c80594c111523eec92a500ba57a27a27f1c65329713b6e93b92b31d19367e35d86bf0d721b3c3708d9f09a63b6a371c18b0d763184556847721d6162c3aa949f0a0e52ec0c586bb18c22ab48758061296e1b8c86886cf0d72162c23b8755293e141c6cf925910223f8c4e682bb29851b8e3aa86e30dca52d27f1c58b014633e4a5f4d9fa2c627b450589fd06ee367a630c63d18c12ab635c88110d76062ca3d90eb299a0c3c5b082b50eaa0edc55694a526fe20b437285c90b8a092423e84f9073a0dbc00c4aad876e43ac35d858b0d7220440c5947b299a0c3c5b0875509a60a2480586eb25fa09040518d63296649fc1b783ff155a28c45068eb320e627ba556c6bb0b161ae492c88111fc652fc67c89f9139a3cac7098aac99f3162ca6088a921222adc42c8ab925b233e44eb52d98bde17b41d292d8a12328148488a249fc728bc7f189fca99b001c7298fc51f82243c8de8d35000a248c89c87f504921834130865305da355477350eb831651ec3aa86bb0c7e2c64a0e8c6118ea11dca66810b26fe171c29890fd073a082c87586b0a99b140428290fd04162ea2a52c2b5105a090a63acfc118e950763aa863f28392c661438b18a947115c1f954738216006aa10c759099e516c7129472839718f40e586b327ef3594a55512fa09a528c1904f2393fe28344ee89b313362594583c2bb160d37a65058a371282276c4d8899912c637a467182b90fb22b8c9d39421262537a64ed82f129491d360158f2304fb1d342c5827c975b) (ReplayFast.packedGroup 6 0x27ac516860b14120e94848400b8b0a160c351800b0e8e0c0c6cd872d124646bca3186691a4d002e361857b0b0a160c2a986a3076e3a647868d03072e0e2c3fa8059113e002c4468901116622846cc86ef0c1e0e946e58cb5015622445948a611e2619b46d043978d96040c35186bd00e21b0c2bd85850b060e5c11583130c8e3a746cc87250b16137c2408a65008d137e1b8838925d90e5e1b886a30d7a01c4361857b0b0a160c51d86d5112622645988b0b15264284a1284df0902011c1cb909304021ab4328936b229e2754841899289bf0dc41c4887f111a185459543b78d8e15ec35e86cb0d4601c436185830b0a0edc11586471b321c9426f848124060104532c2011c31137e2a88a64876f15ec35e86cb0d4601c436185830b0a28ec36a88991526509485083b7095e137c74b84812406010470c8f7b0402082c7e09242a407011c3338103291e1aa274bc5850b061af42a88a6521260014901890e876f1a8c2c185850d7a15ec3658a3b0daa226454990a100e21b0c1db8481240e011c74b8e1904160a82850c67b28023f1430489229d2f120451d86d511322a4ca128047265200ac1058e190cf6307a70ccac10d5a1c9ca5543b78d461af42bd86c314761b5444c8a93284a01c42c183b70b0a010c2a88e9726520a8c04882ad2142430470c80c69d2f00a460f80911d2e0acaa12ca2f141627b49efc3a50c1e17ba994d3df0902011c994916904165094a305329a7be120451d86d511322a4c44994012652518610581d903c61ab29efca3b0daa22645498893008a45942c59329a19a4ca256bc5ef15ae2e62823ca2913323edc4bf4f23820e2c8a351c6c70d45384e8c286d48d4719cc82385390a0e1af470986a30e561d1c79186cb27bd500e39a90e708514f7e4e292c71ca2308a791ce131e46517435193df2805517602f90faa7bf1cd49ef83190346454c22b85fea807384c39a8f230d4614140ac8b4d27bf3e4418e538d91522ca43689315a62a1b52823cf231c26411c3398734a08f13f40da9046a62b4b8430a853ea5fb08241ae81bb03cd411e280815908513c8e31086071c261a8c33990470c5a1cac3a386bd0d864a3436589c5018e48cc4498b0b258e365c95e89c69cdf1b444e24e138d8e1b0c33986bd0af616142c185530d464bf48a98f91269a384c283914d040239bc2348ac10e4e07d40d28f2313d6289c30c897c9e4748f436a897904ba26aa709c5850b0619cc97e9153269a1af42bd8f910d463c8c01580091c2617ec2fe92fb0a060da40d284af021a480436582a109be049c07652fd8d861af42bd85830b0a154c3518607262a141c97e8e6fa69a11a4368893d13d6282450f8a271466276447888a9115a217442a8c4d0b2e1654a1a816f1cdd11a6449889b161621544db88f1264a288450589db0b2e1654a1a816f08d239ba9a6c7471f294c562c185850d46401c2c18585269a0ed435e86c30c0e1a8c36589c50da2224c585862d0ce6181402893150e594d3635e86c30b0a1a8c004938d269a27129c6c0b91e1a3594086534d8c0e1af42bd86d111262c2c004862d0ce6161435186cb269a3e54897872d11f607bc302836d25f6140c257810d09be049c921534d8c5a1b0c98ac747138e23c47df92bd8dfa31244e04fbf936a27044b5944b13093e4633f8fbe9b2f2c2c4e38a5b13691a962c1858510251a8e33986a51b2e411c18b8cf9257a18b440986a308ae3e42351c6730d4a33e46cb9047062e204c39586970172292c351850528e6118a525ca4b000d1a966cb86210c0e1af42c185850d4a141c29c839925fb32ec7e28e5317c235321ccc31507311a962c285830ce61a9440986c31b3601643a3810b1a060acc20786cb0aa11a966cb86732142424c58886a50d2e4f0c05c836f0bee07d296cd22d0395365e6cb8cf9257a19cc39a831722a633443bc9153229a4b3e02d810b0a0a113c22b85ff034e082c35681e5215d4af667c822b23320c4c33e88071b3135b60bd8d6c9b2f160c2c2857b0ce6365c8a987470e721c9c365927f853e0ad415681030392154424086aca4eb289c3298a32a4ab28a493b9314a47b185430b896e9e5f0aec7974b43a29a14dc27b820109022d0c1585223834247aa907ce532407244c70cc2bb1c313f8e7f189b4a3930ebc1f945159672103c59180430a293c8e2c185851e45365e6cb9152a1f71cd40ac8b230a0a0db42fd50e78cfa43ea1e4c41907920dea250c673150102f6004810b21ce02f454884a100f902ee18b81090175236e15d88daa30f0c6493c512f863245ea893d1db0e5d43ae818902f2795434618c87348fc3160c2c287270fc24d32849c5830b0a001a60fc005000e005246dcc1f11b542468668f769beb444418e80511be941ce4548b0b16f205d47074fe391521f3c7b989849fbf19448e04f8f8c52360a791c3b503953b6e0d182871d5336246e64e13836a0db40e54d9f831e367c6f7c1091bd30c5c15a4d9f831e04bc314873f27164afc6c1c67322a5343e18a8b609a0b19fc02c83af0bf533e618a869a99a319f4630c3b30bf52d0e01a86ac955b06942ff486b8aa221ac668418f955a31840c74aad825e063c3148bab155a1d5c2c68bab168619dc1038bb9086216bc7bf4ce18dda338438d439d88660e7243cceb310f132be4ed82f1136131d64d2922b096d))))) (q (q (q (ReplayFast.packedGroup 6 0x42c6818315055e103c23d842b084e154206cc6cb0b0a160c361800b0d7a03641b8839111de32ec729929b1f8a181c3048d83124523be00590a101b113d64e289c71c26224c5988b0b26d627041f1c609165503662c285830aa61b0c00586bd01b232ec8498f5f1ca60f8c3638fc487c7307c00d86ef1226194c7db88710c820fe41fb84cb08ca3bb443a826b1136376442a82b7200e0aec2cd890f02ca1d1c1078c1a81b31b1c33d838b0016036427a86bd0a761b0c2c284e107c6271485785070cf62fbc4778319262923be2a983bb091223ec4774befa2d24b4c91948ff850a0094a0948fb89963dec47d84ab095b4c4415080f087c70e6406cc67b01b20e2e3a38f8c81b31af400583e300e20e2c06c84fb1389036636182e50cf6002c35e83190e5a036447f80dda29e12b206cc4cb095e4bec04b80d9240e00640cf83f30336102c34e80dd008d13ee35e80710d86154c00583bb0912138427d88ef9c26224c44d8b2f118a2154992889114da270451d889915262c2c59892ed11e24dac3048db50bda443422581231dae1dfc6378bee913f08140208d650d5a0fc48b244fb899612bc03f92fb240e0fe4012889f22d2224c91943e38c5634121c5c6bd0d86002c1c584af099623fc47783e3132e289c519927513b249ec5168c49115221743e78c1712fa453c5db89ae87c70c5415a800b071612bc26588ff062a16142c186bd07c63a7425643e380160e2c25788ef00b2002c26591850d7a0a8c27d80710cf61b0c1b7839f07ba0f8c778946122c923be33d88ef1be60db4857438b862a0ad400584fb215e016435e86c3062a01fc8a284fb07160dba8a2c997144e28cc93a927b145a1bbc62488a910ba305c4be9145251d0e2e1cf83150d8616142c1838b1d3a45a4728923487170e7c1c54ef1a2d248d254bcead12190e2e51d807f062a1b0c15682b7246a4c5c9948ef10daa2a5c1c553298c12194c5175317a62e36d477889930dde3eca98bd065145d48d6369889311322a4c2f79234a62b081496152ff804a408a976ca0b12c626644d8826b18514af615181d0a3a7290451d8996a29f0c648e94713a62e1c4c4a544a5894a23bc03e8df11de606948a748c594762312947ca411f65494e01281a6a49b31a459181072735212622b8848a487224c92989c08fb70a5c3ed40ffa49a490c02393cb01fe001a921c04308164bfa05ec00b099602f291aca25219a28ba907ce4f0daa224c58586ff208d481e1b68dd0a407107c20c8594a15f42bc02c514f87c217f2857c3af06dd42861c28058a123009c1fb4ff78122132c2574e4184161ab21dbc27b0485002e1db8e4100162e9c7fb90910cf20f2c1868ff8a1231d243954f25898e3c927fbc7492845390600583b70a5e13f457d87451c8211f423b840f0e5619ec81781590e5d1cce18a87329c831d1457d852f246a171c263937e876f0edc7208f138d7a5192720c6bd076e27141db86bd0d86002c7208507120226bc36589d914661bbc4cb927b1b3939061db86bd001614045488109072e35dc9234db384123902480c313120132261768ebe876f1b2c1db46a3841606440ec442588ca32221dbc3b70a72109494686a3001618d429b914d0a76141c74b8747041a2e8c6d994270ca22d7c9c686fe9b671d1c5d18a2f141627b44d88999074a183c1298db29d2f4a344e3935f11522ca436886d52276183c4e5826513111096005846908491dde085869927d2141422786ad03ba42ba212c3b70a724534283842506261b2c3bb4e1988762d925a1cd4d14491dde35186c70eed1096351800b12024a3c21249018456466415a867b0cf204246cc442594761b5436387350cd210923bbc77714761b544498b0b27591dde51d8a2f141627b43bb8a28884b2264549889316164eb45178a0b13da22345b843b7876e10944808747001614047fc81590e5619e41e549018d86109494686a30d961b1c48080c7138e270c44686d111262c2c6cb8a65a57a23c2480c6a3084a1b1c00587350cd2270c4468cce91673fdc62a489f966e271c1c58fbe884b002c21284698e8e508a212c6c70d861b2c00583b70a020424351846908492236304860f13cd1c96907890e88d319a433c90a11f8a52f472944258d86002c280810915221a8c8cc8a3b0daa224c6bb892328c63f14729860f21990ede0058ba70cf61a8c35e80710d86002c27e8061084a1b2c1cb928d0e6a0c640f580c714761ab436a86511b2e224a1cbc67b062a1cd2005c58300161af4351858500e20e5c92383b713890e5e35186bd00e215ec2c1800b0a6e12048a6853b0b0a11a43a3820d072e2b043599093124646bc00294630cd22d7c43f860f074a29844488c5488d31a8c35e80710af6160c00585370902453429d85070d86154c392867b04020edc56086ad0e4e00d45af81e303ea11a436886d522d2092c0cf93151c26026411447258af616142c185532126248c8d7800528c63d7c729890f0c1e0e943fa86ef0da2224444d8b2914c22154789866d286a36821dbc57b0b0619ec18a8b428017002c35e89c50d461af4038800b0af616142c183b7072e401a1dbc6c700161b0c2a986a3076d137e62a8a99229d0ede36589c71382194c9d78c550da218544f4438b8ca64952005c6c30d461af400586c714660e2c51343978cf61d1c1038ac08717) (ReplayFast.packedGroup 6 0x2ee3a38ba700160e341c883710d8645dc7898303236a1cc498e867909fa14148a68109041a3f14729929b263e459a029c00b00f60e341c280390176014c983867b0cf213f429d924c80a702ec005807b071a0e4435e86c30072127c05e85070a76014c08390d10e6a4aec1c5405380f602f424e853b0a0e02ec9b6800b071a0e141c880390d7a127c3618735257606340f38319047631a41ed83e9004a118c27d84f922aa43ac11f805283cf444428a83f0817b01ec05d86c300160e141c886bd0072127c27e850110f6115c23a80bd261627145cf81e711260f8c080805a87c74a341c680470946031c1fd8d97004e194472040bd801600e403d84fd10f611d4030805f08ae02ec1c883710d7a127c26583fb004a234c4e291691ca2492436940bb801601ec1c2839100721b0c35e80bb260e19ec33c85050d32042448087248177002c03d838d070a0e441b886bd0d8600e424f9199017a141c29d914d0952129c1f183f108d20bb418a84a5017613d44cb44a5a3324b3c8a94469a3321af400584a7070a0e443618b6100b2016c25243e3a3321b0c90080bf294e1dda05ec039254e01ea05dce13112622445988b0b14da2c6497583e326d501ee01c807b017602f43a383ed0cf211a429d85371f4231a2234c6790a023fe40ac83ca87db1d1c39540bd8d8e02f21ccc4750d5903fe7918c68817b03fc05e8507017600e436186bd07321cd433989c525a6079e0f386d4873302ec05e850701fe041c29b853b00f61af436180390016127c18d838b98d24b4c4e286d5033607040f3d13b054631544c941c183464552083c6c30d7a0fb207fc6c70016132c05e85370a76141c05d807b00721af424f86c301fe041c634831b0e6a1cbc339869125fe13ea083c47507fa0fcc01283b109f503fe00584cb017a14dc29d8507017601ec01c86bd093e1b0c07f86730cf213ec6348399004a0ff4348872f1fb6054c2558c9881ff002c05e8507017601ec01c86bd093e1b0c07f945d09f60e640838159021b2124282410780721cd207fc31d0e6902f605d86c305ca01ec01c86bd0016127c27e8501017a20b408681c10cf20f2c08381590e5e092412186850d260a9c0dd81e701fd070608680390a02002c35e849f017613f405e882d0d8e1b0c946807b0e6a0c6c0639151205e070494184750812115c02383f7004e082c35686511b2e224c4e189c50547315443a895c8383010c0208d65081e11d422b86ad07ee43e410881c10489043600580390a021af424f80bb09fa02f4363807b0d863e0439a8669138a271c9218e12817b132c257810d249e056439787350d2219cc76240bb80721b1c234807b00721af4005849f0d860a8c27b853b120202f41c58679017612921c5c6bd0016127c01c84f7120202f4151807b0d86129c25640bd801602f41c544ada29a14ec283849f094a11d444f820b0d5a072415682ed095a031a44fc02707ee0eb400d44f780f600e435e86c309fa14045488109205e13dc83e845b0aa232cc25244f78d7a00e403d850102122a4436191991aee1292256c4ad09eb28cc50489d912c24ba44d744ad9c26224c4488b0b14da4eb497642a380721af4005849f09960e2c1518109062e129c282872f10921a441f9438b8d32042c0868504854700e400586bd093e01ec265838b120214ec28386c30545129e18b87348547132c0c684a508ea0ff41f98025073e0ec415182a100fe02fc07842a3854628ec36a889316162cdc92a91691a9a2664517897f157626c2252c0070e490e2e27e850115220424817810d081e006c60f847b11f9043623a94a280f71af436180390016127c030805d0cf62e9c03d85070a7645341c5928d21a204340048d6b1646493c1f883ed16be17940c988f9138e3f8c9af43f1831a132c256410d8d8e1af4005849f0cf601ec02e8039071640c429d810d109217ec8688507174e1b0c27d839907db27149698e128733132c7aa438b80720e5a151c997146649d44ec8a4111b501ee01c8ba70cf6017403086bd0016127c36184fd0a021b1c39a81eb06320c548a8924f095e132c4e382a300f6227c6fa810d07e2002464f86ac80f727144828fbe80731b2c03d84a7007103760d080d9804a074a03dc5830b0a0364002867b0716160c2c280d9000a002c01c838d1e1a040402382010d8623bc03d8e9925f61af41c883710cf6127c7bd83ed01ba13d433d8df312760f541cc449f8c5601c21f6c38d008e08041c88c9926220fb41f483998d5a19447df89c480731b1c01c419b9ca21b5201cc6cb0b06161406c80050cf60e2c2c1858501b20014252914d0402002427b86bd0cf6002c24f84ab00fa066c6f88319007201c46e883f92586009a01cc1a50071066e06c84a509ee12ac03e80a3093e160c2c2800500120e64361914d0a0e1af433d8553001602cc0cd80711ba20fe401284fb97de27120cdc2e5251a08046f9893b073e066c96381e71062194425f920f141107d60d281f4894b160c2c280d9000a19ec1c5858301b21614002800b1fee19ec00486bd09f60c6406e882d00ee140c257840f094a11ec0388dd107ee4c5401340dd8632037227dc58301b2161400288ef0d7a27142c180d90b0a0014477800b1fee19ec70984fb113618ac6f9829f12762cbc462807f1f7e12bc32883dd0d5923be00486c30016)) (q (ReplayFast.packedGroup 6 0xfda27dc923000a006c00a8cb51126224444d8ae316ea2154847921b0b2a0dc4a31846500e20fda253c0390b06161427a892319763d7c25384fa8a2b244c576913889f7002c2c1858525de46bc84980050fea154c7c286c51226094c36a889116ea3a9c00592ef1f0a1b1448982530daa2244055848311262b8ca288b7511322a4c3608ee91f8913d601c86730d4912b6377848304b232c46138cb5150a224c44d8b2915c621546e3908f0b2a022420c8e66894f08ac24ecd99200d0f6e28e88931122226c5948ae316ea21546e38c711dfe3a9c2ca8597087e129a1c0cb29196908ee0a08da680730e0401c40ff86be0d948bb8f5703ca04c41744039801619ec01c812f28ce18a48844039847626ec07f800b047651dc01c807107b612744dc84ad0daa1b4412584f518aa184427d819593aa25b4102819503b20744012819f1c2513ee36a876b04b225ac4a788ff133913de9468cec89eb275c3b5825904de257c4d688ff12f512b69468d3c894f05040618ab4893b002c1ed80ff047651dc33d849d094a066c36a824b14761f849fe44a591262c2c94689c7137e14749af43db81fe002c11d94770cf61ce436293fd14761b54005855301fe08eca3b89b900720eec44988911136215499289c3137e26d43608b751dfe0e9c5988eb7094a270211dc039077603fc00585531b0e08ec49e8a1f1412276451689fb1466147424186ef07b6265c3648a27227a22a44568d8d16f2215472d8eff0b2a50d41d38da487b714741c5cbd9228e22a211dc00b1b0e03fc11d8a07139e4c8c50586ef184e26343648bb5140908ee0058d87062a00e41dd80ff00e219ec2c285530716343c36483db0daa1b441259169040a08ec70980bf004a1a8c0ec9205055a010c1118f7c87b70c5425188931122226c5988b0b16ea215477f8ea7264a129c25483a716162b8c37783db13aa286c90990d7211e50d49018b6489534c645a144a78146276c5178a2114523adc1d386091886129c4d8824304f631bc4b144a7874e146a251c9f913fa2ed44fb43db8c1243321c5c5850b060e2c0cd86d5049628ec3f086468717002c2a98d87093a00e41dd88931122226c5718b7510aa3bfc753932509460e2c28e908f0b2a165c901843f08d605046d1438b81fe361c0058553093a224c4488b751dfe226c42a932509460e7c5988039077626644ed8a2f1df60e9c2528a290b060c541c58059070e0f6a252c609188600cc53b8821149e11ac89644a389063b64510449d939a262c65289fc88cf1b441f8c9c30c1e26da0f3ca1d0c1e279201cc1e70d8a03fc2a983f10072287c50489d9145a27ac519851d24361bbc4188b791616214c381943508cd00e600581e70d8a03fc2a98039140e280c4e789e12646282c30786ef0da2224c44d8b0b10aa1c0c2cb816b08cd00e61f881e700161b1407f855309061b2401c86d108d322344f484638c2a289201cc89311222c2c5ba8039260244f451c43f1801603fc4fd89f113f2277c1c8c60f1bd5079e07f800b0aa6079ca3b89b907224a3474b83f125324a5c98c439181fe01c433d85830e722b040f588c683cf03fc2a9800b03ce361c1c88a1f141228b44f58a3324f6486c28e8df719f90e460058d870b060fc41c5839087e326344e783f104ca308a1c8c67b0722066c36a823b14750e460058d870aa603fc0f3889311222dd41c8803887e326344e793231e9e282a1c8cb0b062a154c24193010dde147470587028477067c8b741e793f627c44e689f913be262c30783a515ad03fe00585850b06154c0f3862103960e7c11d86c91a0a0e2c07f423b83ce1b242c1858503ce18840e5867b001610a4463839f0aa649fc07f41e78016154c11d86c503ce127c6828d0f138226e44e2867b0722271c7d188a916521b441f1c61712d50e4605e839f235626ec77f8831106e2c2c44d8fa30daa276c12c89b083cf08ec362800b03ce0e441f18a2712f2279c514861b1a1a1b421f1c9b907c627ac4be861907e10f8e91e93f8872308ec0058553062a231c1c881a5230e318c125827b105a0abc15b83e907c6289c4ea8a1b1452257428e8cb087e3287c4f58a3324ea48421f4c9fb13ee27f43778fa487230c5446381e70016154c1c883e3144e28144ea8a1b12f226ac4f38a290906186c95c851d1a76224444d8b7510aa36ac77f43e3862a231c0f3800b07c628249318b0d21190f8e005858303ce0c5446383910b0a0fa496c83e3143e27ac51983770d1a44f21f1d23d07c50fa600581e7062a231c1c88d9b0c0e1a5c05c83e3143e27ac519927506ee14748c443e38906154c368889311222c2c5ba8ea71dfe028c1cf83e3021601f4157807f056e0b0c1bb91a887c701641edd3c306dd0e464fd89f713fa48f4854423b8b06154c005823b093e34141c5867b01fe0e7c6f940ff938a49144da89bb130a03fc25b438b8012002c18a810b118e21ac159423b801608ec00589b9138a270485b89b684770c5446386cc83cf18b47c84107801626e207fcc97173102f63198602807328744fa89e52436280a005c00b007215ec3a29054817707dc19e407b81a6242201cc6cb0071014e8b486d2807300e435e800b093e1b0c03d8391070a0e340298ba70e8e02ec05e84fd0a0a14ec8a6820d174a4a0c07f8056817b1d1c983887b08ea2e94354820d0ccd) (q (ReplayFast.packedGroup 6 0x46522c2c5851a9d12f633d93fc820f120c8ca8893113222445718a9316ea50e43468ee88073002c0838039097a359c097469786da0ed225ec73f020d129641b84bc8797198435643558c4217ea083c10728ca0d52083c3550072041c1cbc7471745041e34b89bb094a00e434b863507960d541cb81070906271c44f8ee50daa1b444e1860f133a23143bc92ac918b097c129824b1c9e4b844a5820f03562cca44fd28d13862fdc435c7470daa1b441259169041e182444689ab174a097c7e2895d061a513a3bcc20f03562b7a34bc355060600e47fc44a98cd229a2252c35500720e2a251c9a504a626321f6c25322b90e2e33983ec86ab002c1aa89fb0796287c50489d914661bbc28e838b132e1b24342435586aa26ec25483550946002c1e58483094a4a3434b86c90ef1217e18d91d110b70014a1647798daa504428e89d304ca264234bd28d1f163e8a28dc31b076d12b650e8c551435129625184a906aa0f2c0058893094a2c2c3648fa289530f2c1aa89c68947041c1aac35504560e5c01c91990cf237bc6cc435580160f2c1aa89bb1372271c4da899d095a26fa1aac35500160f2c0388397094624a44f88a032646282c4d289cf196a096437788931136227458588550eda33f486b86ff056e194432b8c2b095246bc21d86791b4205ac42d90970b3912a60848317055d128e1aa800b0796128c254851b1362267c2d386ef184e1b244c1451b87960d5425184a90a36276c34b86c914751a5e377913e8a37096428d885f095b096436a889b10aa14749ed848311222dd4346889316161bbc86b86ff0cae5024256451b8a3600e434b82ed04b244a234cc89114da3c7234bc6790e6912a625487790d2e26c44d4869913551de64e989db13aa1a6689e8b0d18a91a5e1f782590daa22445ba84a90906250451087250d1a293c6d0881d145218244a086968a370e5c6f78e528947002c01c89fd139a128c28d877900161bbc6138e228a37002c1cb8def25dd128e00584a2893f09648ae435580160f2c1cb803906aa439c3398735063a127c9fa862121f5127e368860721f50d5600583cb06aa27c45019323141626944e78cb50dde224c6138b0b131a44f43648a0486ab00e4339873505da002c1e5886b093e0d543648a3b0daa224c4488a6d0a361bbc58582ed045e235a28dc89f13b50d561cb867300721cd418b860722a623141cb867300721cd418b860722a60bb428d89d3133e27541aa913d0c2e18544a888a912da272c0128d8d076211d41fb8371211d146e37783970ce600e439a83170c0e454c668800b0a36169c6138b691305146e377839700721cd418b860722a610ec24182ed04b232d46a4889311222c2c5ba851b0a3a44f434686988a3700e428d8a1a918b181c01c86730e6a0bb400589b114521eac1aa861512c627b401283b108ea32e41fb449f879621ac368889315c622445368b0b007219cc39a82ed093e274c4ed891d133e14743778cfd18e21bfc090865705822904117449f80161b444488a6d11262c2c43580390ce61cd4176849f113e1bbc36480c71d7e235a44fc9b11d7e1b244cc449f8da2224c44d8855161600e43398735062e0e5c44f849f0a3a1bbc86b913d286a1bfc87786571c31127e51488d11ca626c4176837106ee27b424f9157076211d41aa83f724a6258a44fcb3114422f5c50d486b807219cc39a82ed001627344d1903d196a224c4488b0b14da21ac0058ebf1c4521ae00589fd13ee146e3bc8d4c87970e5c01c851b0e7a1934395872f061a2a741e5464d8e7a508a28dc51b00722a7401c83970c9a476c551464d86262a8a28dc51b072e00e4005864d28ee1ce497192ae8c9b0e5c01c864d13761ce49718a9d235d193628d864d133a21ac4df89c3113e120c36a8893113222445718b3715262dd434686c51232261436089b51d423ba44e0464d8c9a227e3628a3a8c9b00e41cb851b113e21ac32686090d822a8c54e90ee8c9b1b5444c8a930bda19348ae489f8e724b8c54e892290d700e400589b900162a8c54e903c8e4b0e9c39247798a0e1de242fca6722b921263978b47060623b23f0ce5b10be310a3bbc1a323d50ede05a83b68e4b157477f46a584b2267234dc9eb06ee289a349c9f514ae286a1cbc00b072e04bc33f80391501188e4fc89cd134627dc30492b8894f18549aa43978d2626ec01c800b094e188c1cb94768d0b28cc377927514c5188e005862300721a4c4dc869b138d06562e686d10daa384c3078611049628ec0ca8cb50d0a2684012947e832b1b54125819513951a6e5d3867b21a226741f789b4895312a44eb904313591a6637f865716c91a5e74a86d111262cc45148c431282226c42a84831a760ddc235859d02de30aa254c4a9145d1a4e01c83968d1b15847f944a78016188c02e806100721a6c67c867f06160c640f784a722fa4fd44e286d10c0e500a342c2591479188e01c86038cf61ce43954583a8723ba2253c009094e181228dc0391ad1129e1b690308073002c2c185850072129c27dcd9f200d13d631181ca894f16142c18039212600147af91af0016154c65d84f5094e394c9de849d1246002c97780050036005469a84fb121e01c428d8fc51dca1b4436a861104a644e4489820f15bd14ee36a82530d92244a28dc4830c12315465b8d3b1136518c1b888551d0a) (ReplayFast.packedGroup 6 0xb5c3564b1996322cac5a1c60913852cae50d8a05144a28ac909859710a6213c5bc8adb29220e8a58cc6d11126226444d8b311526215458c86851436484c2cb4b19a6ce165c50e46858bda174c334907a88df28bc5148a332442182492542038c820a5c012820315ed0fe61c183f9000d080e00b8297035601fc706817b0d062e7c01280190706080c02883f9875a3342101c019013213542688017052e06ac03f8e0d02f6080c0dc83e102ca1a0c5cf80250d92132c57f807303e24a2c0c8847b0d5a0db4328843709fa1a1492c8e4b193e3ea437f88a9115a2ca442a859709590f8604c84d1002e2d5c039806103e207bc2c4873486b706ac03f82030372005c14b8e0d0d062e7c1a1835b15fe2cac0394203802e0a5c706822906ae35e20d5c0990996134426a801703560e7c1f083dd0d92083c1018b570e8e362c03942038406282450383f91409080e10189fb1466287c90c851d16ed080e10189f713f20fe63048da88407120c10183f9095a120c1fc846f10622b8c24a93670a3a1824514446f87463bfc62a855f14610fe6449889115c62dd424a83a30c124d9a101c6d1112622645718a93092a17bc9b341ab8406023c34181aa84071a0c1fc820300c2005c14b8025173e3834320820f08de01cc1fb8aff069e2d0a341c017052e02540c08e0c87f3005c012829702f603b402e8641041e35e40398223060e35b2039c297004a01ca101c297004a06ac0478005173e080c32081d71ac611ec65d41ab8c82064614b80250d46011c14b8025041e11ec59983f70706006204cc297004a06ac341819107f2064434180170fb605ec012829701e6026431986c91a7a001c6fe43f98c82408c1fc842d0d46011a0c8c641002e1f6c012829701e6023c0d5868302f6006c1d780071266408ca0d8191112f11ec0234683802e009414b80f3011e190414b8025041e11d40eb83fb075a00622c4c589001616321f2c191041219046bc41ab852e02540c088b081b7225c02340178c82005a05fcc971d4d02c603b8c99092901de24284831401005e06d8297002e05ec45880b1016a00940ae941b04462daa00bc0b101b60a5c012807717de02fc7e083ad002e02cc0d58af6817f036c5f780b1052e009410181d7033e2c6203bc0b101b60a5c012808f012a035c03b83e507f20eb47e080bf04064fca1f2c07707063d5c023820918d102c606d8297004a18cc69e80b11f820ec45f783fb011e11545a680be816318cc14b802501b602c40ae817b00ae22c41d7809507f60fe42168f570d06011a06dc02516d218cc06d805f1a1a3d5c1f28d0e81b7009414b8b690c6634f406d84cb1f820ec46a78f571ace34141144d678c6634f47e083b10d922f1405f80090736376a6a7cb690c6600941f28d029a7b068410181d69a1f02c402b83af290d343606d8b690c660a5c01280e10452306c7e080b102ba015c1ae83af1a0b06e43004d038762334623783f687cb036c5b48297070610d400b8adf041e46e41f24cbb87ee329621a86ac993f28bc5148a3313fa282c5108a1718aa1424569c55515a52da60708297004a083c3208c691eae327c00b8383004a190423d8b6907ed327e14b80250166190423d8b6907ee10d410786ad03ae07c40d54c999f52142450b4c699836075c1ae823f0355306e030805d0406075c028835c97df0a5c01288b107f60fe40c0842d173f3d5c8f6804696d30a5c012820f03ae2c6462280b3033e3f041d68016963306ac030805d16312d0e21a86b2965707c42184b198772002405f468593f628243428a1e95bf02c40bd8e0c95af37340d18d8895a7224c448889b15c62dd442a8c850fa216541b88f9e9577115423085c8953b084c4084a91890a2862149c29314cf063c4e442938526266c4ff828713660a744b280850532277450c86b9146e449415d8513292d295e15d82f10ece3b9a51ec2bb064a084c56993631477002c4de490184c60bc46758cc31dcd23ee243904091f31d3c7e148ef9fce086a476c39f0be5236e759868d141923160a1822e90d7480c78a47cd8f9a3512326c6f307d90e061c088b68c0727fc9a78a2a8af71a6c4fd419584b21bcc01ccaf316fd002e0ca80390af6002c250812e84af095c4b0458583be07941b1453b88e637fa28acfc11a6a14520cac8c5257e06521f7ced9200906561f78195248e231497189c487df231495f83ef0072065429d89b520c2401a1f7c6030a7623140ca83ef0b0a401a1f7c9bb001626e41f7899c8a77231495f88db032a231432680390af61ccc97189231b32243c03888ed112614ec43548ed918a0654971860300164bbc84e91ae91b7065430188c525c64afc377800b235e4bbc24f8d9891af195c700473386261cba326c0390af6359a31ac96d04e62542301c8c50c06271c0ca88c50c064b8c95f8e528c0718d40ca80390c063eac80346038c0618d401c857b0e5e0bb40ca864d0d821ccc49190c11b323f1434c8c548e6700e42bd8533155650f231ac0390af61cbc29991068c0700e42bd8d68832b00e42bd88c50c061ccc0ca89c48c070c643974195801600e42bd88c50c061ccc33f86351372270c5d3867b0e6207ac358847f13763b940ca888d0da1180e3998603138d19fe33f872a8c0700e42bd86028e67231401c857b0e6523163a28038913f05ec9f647799a7a)))) (q (q (ReplayFast.packedGroup 6 0x215c4508eed059a4f1a59ac20f10b646f4005892f090e3f0469a88cd1f0a1d2401f9247000e001400d801503ae074c145829712263bb40548ca728c62cd449186730bfd329e23f83f70d661784a584b359a52325c8fc485b807e491c0038005002a34d442d9463166a248c30783a5041e329c0eb824b051609fc14b86d312263e147768899112202a45498a6d16ea223c2f58719097d329e42d9463007e491c59a8923000e00140388639125e21fc8728837184b226c62a4b35800e001400d8d350c5a180242dc007000a006c00a8d35041e1d6c23f864103a60fec1fb86b30986178c42d4af9841e19046ef485b886a0e6a425c03f0a2a491a3e1c4870ad2463224ec49d23791d2e7cd85691ce102761848246807f1af442d8f85235e001c002801b002a0274a318af7007e243c7af88c30906212c26a8eed0f8646f4005892f0a121d2a425c007000a006c00a809d28c618f435d8dfc8f8702a468490e91d75027635e809c8e97155465344f599de30ea04ec007000a230c35d887f06ee02743038629025e24bc2428af1000e001435d887f013a18a4491863f2272230c1bb885b1f0a1fd43e186bf12250276003800511861aec43f8377007e243c42d8f85013a1d2c3aa873f1ca63d7c8de93bd09f613d442544fb890a30945ca409d800e001435d887f09f624bc57c8923166a46f48d788c3013a1bc403a4b3589f624bc37a8007000a1aec43f88c315f2248c04e91ae95f3001c59a44f5831e215a01fd1af09ea1afc489800b125e216c7c28007000a006c00a803f28c62bdc35e90291ebe230c7768abd8a1215547c4403f89ea1afc489800b125e34d40038005002a2af41dd86bd0d72394c35d86f1007e21fa27acd35000e001400a8abd09ea204241ad0e51f6a20d255ec63f15f113d68de8007000a006c80386bd031e24bc37a8abd235e15a401f8fc509ea522a01fd463000e0014461848510b6084c00a85cd06ee00fc83f8f5f0a124f7255ed007237a1af40c7892f000e0014461885b1f0a006c00a8af720523d7c7768509191a46ba42dcfc1000e001442d8283169e215a42dc6bd235e001c0028e9710b60a1c7428eed121e3f0469a8abd1226006c759862910d93ace8de8007000a230c491812f125e15a47598483010a001c002801b002a2ddc1d2946315ee242c7af4eb3825e24bc00380051186006c00a85091ebe522c57bc4cf15ed3a5e00380050e7e191c42b4e85800e0014144942c90b7001c42d4af78c7a3dba438c097030603ba419cb311b01145636a88330a2a243a419c6d10c0e092c0038005002a34d441989230c222bdc43848338496001c00280151a6a3a5c00380051cfa09744898833114d145600380050daa32d413782650a2a229a733cadd28651c261bb87091a75307e3768591000a001c3fa8c1f1a6a230c9de8e6716fe38dc4878e850daa3154125825d12463a5e45f88709d0b1bb4449889b16522c2c42a8dc718a23aac8134e67916a3906585913c817f02fc36a4e238272153a216c42d0866171a70cc9ff0a3a28da706cc691e0e285a08ac6f5022a1c6a6ffc26b043537de811805f1c3e06262e085c9026606226fac4030cda193a6f8c759099e516a587cb0f0da537be496800b1289376e3788dda9bc3157c2aa8ddb9366002c4d34db59aaa4e626d4ccb9001632926d2ca370ab2285a6d1c485138e367c50b4d97a2ae3f026c3cadb1729334666888b49b0727044e48653299135f61b48f9c9aef2dfc4d24d6b9406120c4fa4d678abe2d2c5628efe9a9f15a477f4d3d9d66002c5dc4d0f8ca2386a5e7c2b3055a056482643b5876a467c0308bce9a1b069c2ff4bed938226dc4dc896b138e49143298bec97732ee403b89f099a32c2c6684d05a60a2722668c9c11892271a65dce03136132e66e08a36994b28443298a16993f23dc5004c998ede125c634c9ed06ee28a25f7c47d25692fb61bb861917d92f4e4d382f113a12f3e33a91b6977301dc6f04b6b93b6144c4e64b69853e2ee227ac3550cea13d22cfc59f01a92cae14f81a69633067c1124adfa6663eca155c2ed055529ee08b82c0914b4c1438e469194560eec3018691146a18547ee46919b1a27fc1dd86030d22288c452848514ce2862452c4930a3a5212348c3bb13fe28ac109885d0d22277467988a48d231a4415d94848d230eec4ff8a2b064a2174348941d114b26045d98ab68d231f3c5e946839f52285c510850913f911be12986151fc90f961cf8d7c87c318c476d43dd890e415a1adc36d036a103a16bc15f0b11080e6d38ea683572d345218307114906461d78111870e0fda00cc025052e34f400b820f117e35e469a817b003201040f181e103264bf41b3888b02ba132c076809f226e04442fc83dd28c104461fb86911be500660128017041e0a5c45f8d79022205ec5e28d3d008e06740c88019075e0e1c1fb81ab113e0d9c0ae813501d906ae34891ee83230a5c0468ade8223010c022847b033a0e3c5af882f07ed005e14b8025002e1a0c08886331a7a0f94023820f117e06ac69a817b01da023c0c883af003106ae23d8d030cea3292088c6c50133026426a86830996134400b8297004a06ac03f86c9173e38340b2817b040619041078b3306b60f8403e846f05ae04445a78bcf00e50b5e23d8009021651dc58c855319720fdc1dc8a7b08be) (ReplayFast.packedGroup 6 0x9ac1298e511c9e092c3ad8949030e2b0c20b8d21098e44d4106836706ca00d4183800708ee038c2e44d219292061c20b8ed312fe141c56189711d8a001c23b8d21014625cc8208045008208342a7836706ca002c15b803505da26048188f34a0833b4c4bf90fd12ea41041b082b702721e8417488a916f23e6c75389810aa619e48cc504185da0c2468c89809da73b4c6dc4d219292061c690904106c134864bf8949030e2b0c762800708ee105c28382b7006a348417683090682260492b90318cd23a32690c1391292061c69083649d8b252420b8187060e02d4762836106ca04e4690c1dd2099105e0c38ac312ce40c420b8007060e02d41b0836503ba3484268802b01da04d4826d19105d134860c38f512339105e4bf8187121a11dc81385cb0b8e25bc26385530af215fc4b988e712e225d44c091250a26348441f88a9116e13bc27687031b1e421c20b814704a934866c68b791652124c6908d4ea063061c818904185fa25aa769c2df1da540f638a834101c540c61b082cd12d53b160c383071d8a151c23e8b730b8d2b0e1038ac29ff32e8c8308ff8a04f061c80bc4d10b9540163a987149ff315fc0034e57931a395c2af8ff78016266a7f9c1610b113f8e0ed82109fbb520c45b43d587aa48327ebc57f1fad33ae67589a29fb711842c44fd78b02001a7eac45d02be001a05bc0b700ad129625288869d53068c3168ea89bcb18b40d186010bfa379476a4fc5850a47326f2c9c91a2e37941244fbf9b421f1483a4fb584c22bba7d0c15302a20922794cf290dfd3e7e47b89d118a6269a7cac48714153e46395872d1b363e360b080069c1b09fc5a74a7b890a414442988511b1a2c2c41d8e0d150e434c3d084ef126a29ea7c3c2ed1b993e1615982ad02b20c827c0c0fb1e713df68798830921712144854f7b9322280c7c3895a9edf0c5c18a80069ebf0abc962812d008d03460688ea69103220415a4f55a18644c27a7c89316164e548c087029e471d6c9f7409d861a0c2c04e4343868646c278ec3af070a0fca049c09300ad3c5637f8a369e2715644fa4f0d86020ab277dc301000d152e023854b04124f1a778c96504be26ca776d2b70da9016e316820f03a101668dd91b280af015c02d8059000d3ba6301921c9db745dc18083628fb7061c26887da9d73093c75c4dc18d76370276ac6770cea001a2e2c5c70b8a11fc26e4ec58ea62bd41b04eb3876237ca74bc9b5138230cc4b54e859466338451a4e7186c20d9471d933e9bfb1d247ca40d981b24af26ccc89115b6224c41d90a29a531344012885a9a37121482b4d19a10e2b147cd4d09843a08640908ed4994f277400589d083830c6418d81c1000d307e30a86d0962f144c176814706c213bc15b8841115a1e82491c297162d21fe2428d1a90db15a468c4813936634ac4d2428f851e14563ac86ea85a32424486893d1b5e248201fc31b000d006e24384ee800f00148de809d124619cc4094005807e491c43f8e530a2a224c59882d122722b9c7e2809d1246001c002801b0c4221b2573c61717ad230e29288a78cae363a450c21d0432048480b487f8de621fc3608fc490ff0b4489c803f248e001400386c5122639f444982690c2e1b0c01e88c290af00741e747f596c619c4831477189863dba04ec03f248e0b4489c86110da22264549809d237a0b4489c803f18da491a04ec2d1227200fc9238611001624bc04e86d3112622843b8409d85a244e401f92471f82001c69a800504de02744874771801624bc3b88fd51ca51dc65988007000a229c43f803f248e0b4489c86110fea1b0c36288c3122609a43698899156e2a4c42b8d990ee217ba453c007000a1b1c461800b125e12141689139007e491c308911f0da1212e368849da246224a04ec24b04ba027445342d1909646f4005892f05a2394c01f92470a2a224c7eb91ae85a30b44362891285a300fc9238015121e127412c86d5112229b41688ebe893b212c24e42d1a35e0bb442591bd00162b9c168900695cf212c8de800b125e1bdc42591bd002a243c01f924704ca002c5ae892e85a3001448982b5021e0b4415648c984ca3b9a425cc1f1f82001c69a80051192212c4488adb15ce482a60fc84b11222b6c00a890f05e2482c00a890f05e22b9e425889115b6001c002801b1a6a18b42ff86691ae9232645382ed049100561118f5f002a46f49388007000a2b9c364887f04463d7c01f9247002a46f43628e5311923e143658c1e95cf00fc9238007000a244c57382531192229a573cae704463d7c00a91bd007e491c36a889115b61bcc938871a95cf00548de8007000a006c69a86690cd6248c31685fe9193001c0028ae7119130ee3798e36966b3aac466cab50b2d00561118f5f007e491c0038005002a3f0469a800b119a24bc7c28b350c0e083c0eb82971dda145444891af16ea23ea59ac03f248e1b44005892f11261bdc67688a1890e46ba111c223235d216e23f864107f5088e42d91bd001624bc2438fc11a6a23347c28749007e491c0038005002a083c59a86410c5a18e4a31892310fe0e9445089130516073c1118eed04be30ec64b943e84470a2c0c393c7044603b2450cb350c5a248c0038005007e491c3209463074a181c107885b237a002c49784871f8234d44668f850e92094c3698893112233b45ba86f11876)) (q (ReplayFast.packedGroup 6 0x26fc35c89c50d8a261436089c1241a272400589bd090a142490786d5150a224c0428ae3129e2a1c4db8641004a2b4c4dd520f930a499413289b5044b232c6228441044948364e389bf0d72271436289850d8227049078265136a470c4e18c5511222b6c906520f938e1ae44e289bf0daa224456d920f241b26ec8e1920ca41f271c35c89c50d8626e44df86d511262cdc3628985136a26ec9078285288a253a907c9c70d72271436189b90daa22445ba8ebb01462b6c688920da866270a905c6b50079481e1de84928e6f1cdc396459f8b3e12526ccc6f31b3102c624480b09f471bcc942491b8df23e8a47cc55f1235042e02b82b4820b150c47c4057820a015a046c08d00ad02460488056811f023c02b409f8216015a004c009013d043e004810ea34b25fc8d289eca40b2fdc3b54a45804a29128fcca17144215545054c9b93a240fc4ac47df9772285c4d892eb12c6282c3ef80a90ad2326a8f6c513191932be6578a369d473a8c4c151db80fe028c07951d19442276c0b88962a39b4cdc99384bb17fa02a44a951c98ad2269417889cea37b386451151b98a3a2f42080c10100ad29f62418a7d0da946be2418b1aa357149459493b49a73120c69c86d4a3530e1c8e4519d830e13442e1448b8d6a1bfc24585d0a32b10dc1b0835f0266077c023518989da1e3441f51879dea40ca894c48717f102ce05a80b32251046e08d821c8f6b0474092859682371ed4091811b0b2d1ed604587910f2a36843da81731679379e3078de6973b0e9424390f3173920962438824a3030a6c3a1830904821cbc3968c4508c2358a8bec4851f161e826cec2bb1b3945c663183130e821cbc39685810afe358a8b7c55f0a3a423c4118ae31b1a2b6c42888a90e3e39fc3818ec304a91d9e1268766919b157c4118ae31b1a2b6c58d88511b8e3714466516586060d828aac4d50c5e1baa3b3cee705761d9a8a7c16108512b965728bf0a29b1af40975145943a44fe3358a22a27b05bc2cd51399daa17fa0ced4b1033a0114a1351378ca648527d5cfab129a260c131899ea25b075c0ea820b03393a8e4c382f1133537864d483499bc2269214ec6bd031d09f623a83fa831f04bc318829d169a09f4a0e800b1d46063c35c910700160d2468289bf27e222d45a589ba853b3a8c13e812f0016063c35c91070cd2507476a829d06924bcc452429d853a429605a8d109d4709f435c812f0c62389414e800b031e1d5c107940728de13f4280893b175242940038159124509f609786310d72002c35f827d05321d5c107893b1a3e37c4a3794070a0213f444a8ba906ca05640034d1f800633cc26c427d8d7e04bc318800b031e1ae48838ea3005209f456fc2871a3e2f0c0ed819c84fb261468289c9138e09f44e6892513e2255448089a284fb26d413e9137010a44b47018adea26f24244a9895d1dce194c1bb8d84a25b21344dd4ea38d721afc533812f0c62002c0c791071d46133c3aa847f0dd60f8489686691daa22942be89c7116a1704585850726c544b62fe81bf0d613a8e4e38fa31152253c4dc8ea31406273c81f898c94cf002c53348e386ce0d7c0a988e2a253292c02b5107a20e002c35c9258a2231bcc4ee510b8de6266a883c6b921a519fe3978b470cfe43ee18b8006a1a71bbc86950ef8de61bdc50c4a5784c2295a875cfa92187430c5ec50e9a81e2772221c9b90886253a873c96313fa27b44cc897f007628a2869c6f7142d03f607e82b49f57505488589869e173c2c01148c7880645c201fcfab007e231a197c3a5065d434695985ec9e2f25241bb8f168b6b16d476950c18a8e2bd2857c2ed2229428e0708246a1431ccc14483130486057c8c550978ad226ea789cf1313e5424e508848513ed13ee28484faa11b18646ad4bf397e63dd2221c9c1088625aa83ecb13042d41ee02f805d0d01418e7d588c7097a00fa82ac977169625ca62fc96f18be25ca03ec07d00ad231e4638fd71545413639681610e55410600385890cf62a02818c30d06c52a4654889fe9e873d0c5084ff98e862afa77cc919009d2d860c3875b06cd163625e8ff88a6f0b1c4b54417840e0c2c1b2423b92d608ec4ba841712ee3944727824b05fa25cc2aa84871ae625fc286839310623d64051824287271bc4585883b0e0613bc1c4c2b7203d08ee7288e4f12d60bf45b08e4f1ca225ac17e82ad0a6e105c4bb800b130239444b3896b04d625cc2af8253056e0b2c8bb82cd12fe08ec1c483931c3622a445188ad16522b6c42a86d118b6166c303866908ca0d642158b5f09fa3be44bc91690b1248f422e8df286b31ab41ac86a887270e4c20580568727194400584fd1df21634229843907263c4632989788713259c1358253082e25dc00589811c9e39444b582fd12e60adc166897f04761bb48bb8411059214dc132890d1d8a22d45858e1b1c7e19443bf87b702e604f4788840b24ba0e249f5858c9d8b1bb42af8c5b1696051417b87f30f3e1ee402781730896371c5bc8ed084771bb44b9855f121a25c4473851d0e0622a4451823b115914de20b8977001626047278e5112ce25ac13589730abe094c48685071d8a25fc3769031056e45dc38185371152228c456897111ce08ee5bc8b1b10aa3a9c11d8596a06339444b58d7f1c9d3d7e21b80351ebd3b163a893c09a433f6c396441792ce) (q (ReplayFast.packedGroup 6 0x13741a344f9847e40d459c444f933a0c141839007079212243348023048a471c227875b203217dc5d6444fa00e19a4817844f08ae0d546f9937d0a6613e45f6807f00f9088e30383c9138a062c4ce8aff0486261412582810da640744a740018e2e496c00085710cde1c6a000c00103160c9448c87f080031c5c92d83c9138a120c0c5899d029215cc05f8ea7106e226c36880010d92270462a86171bfd0006125813d05da271c011899d130a4994134818712d62c5c1b083651ce247d411189bd03ba15e40004a818daa224c58585251a7210846c7418b879227144ce8919136a12f44e48c391b22062c36086c90d8e271c4c289b90daa309c44891af2355062e6c8899d079227144da84bd139230e448c818b0d8a1b2c4e389b90daa224c4488b0b15b646bc4068a73a1ae230c615908b206e1c720c5cd911502270c4ce83c9138a26d425e8c39004629cc0d1862d127618040c59007073e3e844e289c913823a5c76289b90d863e944e34ec5938227142448a7d216e1b342a98569136e26f423f8f1e9d2f4d6c4e386c30d1529ce4c28e97112629cc9ad89c70d8649b26c8c4bd25212a064ce83c9138a26d425e89c91872008c2c88a811b2206b430892331a3e1bcc44c8a930c224ecc4488adb101a370a68fca81130a1b043638d1f1371370e4498b310c22261448c89c1182e175c6d08a4f0842210c6e18fb5010e29da6e1c893166e2c2c48c89b90d86271c15d8fbb1e9e085c09185289b230f244e289b5097a27244ce8c391502261448c8d9113721b0c36389c724b6270415d8609161e1b4c4498899112222745498adb0eda4ecc40693d511e936461e489c5136a12f44ce8d819872120c36a8893252233b268fc6d50906272448c89c724b6309c5bd91aa9503272448c86c50d921b2c4e3925b138226e492286d516f62a0261cc9c91232092c132826f130a25ac36286c90d96271c92d89c1137249142f189c316f63154540c89311222c2c56d8a3da1ae203447a45e3a366068c2f148f5a72a29e2406c2f31b8512f6011899d097a3f5c397880d0e550f26011899d07921d04a3c8fd70e5e2a04406c31b0cf2401a1e4c6bd248a0f244ce86bd13721ae44e38513137a04bc1f0850700461d5431485df0512134c37545df8c521d5440886bd0d76009c2218af7099e11fc7b583b10b822da40aa90068793272435e924513721ae44e388110d761afc011899d0792253c5f88d8d11523eec4da8283001e347c22143c98d72271c48186bd248a26e435d89c11022008c4ce828909a60f244da8bd9115221743aa86eb0c0e18f495443c99c4a181c4e090291ab626da011c9bf241a1be401189c50d761af440889c113724c841e488b7116a36345858a3d136a26ec5f8908f129e0ddc81489b68793483401189c50d7a20444ce83c90016177c3a1934b06121cb461c8fda8bbf26f44dc848511ea1be4990927d13690f2690686f90046271435e9321137e26744dd89c912061af44dc848316960bb41e4894f051251f412143c98abe1af44dc8811207e2fc44da882305062dd47808242804748344df89190bbe26e436586c7130a27046c8850d0a42148c4de800b1392240c762826b10ea224c448889b16622b6c5ba8b2f10aa29dc7008773101a20144dd855f16963ebc0268169014e3b742cd84bf078a0f240118d8107553ebe3f68a4f05ee05c459e4ec5937e177c4dc920d1b2214344de800b13924d0c48185230a421b2c4c289191d8a099436a889116522b6c5ba88c914ee1c6c1798799149e112c76889ba9d8b26744df85df137248346c8850d137a002c4e493431206148c29086c713821b2c4c28919136a3ebc449889111362b6c42a8a77103e26ec5988ec50b362cf45be846a9f5f315473e8dff9386470c4b54d918bbe26e436389c10d96261490689bf133a24646c8894f1bfe27244818c27136a48444e191c312d609a473e8617161e224c448889b057e2cc45858adb10aa3ebc53b87b3246a4d0c2cb5235828a05ca908cc2718aa224c448889b16164e5456d88551c7e3324858c565028a165a6ffc6cb130a002c47a8c27136a31141408309119611041204d918bbe26e436389c10d9626149068d9110e9177e90689bf133a147490885df1bfe270c91a86c92162270291ac0c1130a4994904d01d10e937fe2ef84890d9e1be490489850d9a21d404286271126492459b935b1bfd48260d182792366178e3168d888bbf490c4a7851d09121b3c37c82130d9a177c4498b0b147a26d42f18dbf8c4e49222f1c94f09121be436782130d9a177c4488b750a3a224c5858a3d136a48d44e48adb13763a6c62d45df8daa1b441328607136a311492489c30c1e083c4db8d7911fe00942ef85e3241211d46df83f6a49306ac8635243929e0a144c286c91382490c44986d118aa181c923cad71385490e4c286c91c82270224dc1210935484690689bf133a25ac908827304d209bc4a78985136a1b244e086170da2224c4488ae316162dd49215211a4224832921c9850d92270428e8919064a48d44e4936518a219641608fe71375484624492450daa484444952358502002c18489bd048626ec0518f58a423448c4de800b120633b2906c99d138e1b0c36086b90d8a26e44e089c5130a48344b582690c2e1b4c449920b19da483e8c1800b252148364e386c31372) (ReplayFast.packedGroup 6 0x1724283913502c24d941068be2889f271c3ad83c9089e4e142be912313791a2e3ad920f079227143618b170d15046e5b789c90316088c19289bb137e157c5e889c1151e224456d8b7502361b0c4dc8eff073e37cc9078c7e8237062c11189bf13760f244e28b6f13920c945e889c1151e226c42a889118722b6c4498b370abe24644e3928d07b626e462d86cb0cd226142fd8253073e32f408d4a8f84560f244e2833f0daa25ac129825f130a2a3c4a74bd18abe0f244e286c70d921b044dc8985138e4a3412983db0da92dbe0c582230e8e4d34339918f11a50db61e489c513821b1c36486c11372261494683ec844726ec111924506da271c90783c9138a088c4dc86c507da26121b6c9b50792271437c928d04b2456a111c9b50d861b2c36389c7130a27049ad90531891062e4ce818b1372088c3658985079227144da82650d86271c9ad86c71382483c7d2422393721b0c4e386c713821b2c4c283c9138a2a2c8f3896a8317008c4ce89bb0912062c4e386c106da088c62285bc86db1b144c2920f079227141b689b48fa70c14899436d890609948ad418b9376008c1b6818b0fa61d144e447d3936a26741e489c50e2e36021b6c99d00461be44dd836d241e2a2c4b585a911222b6c3e989c908fe1d6c2de800102fe1c7c2a985c8968f052438f47d38e922d1a2dec47f0eb62da476a88d28b530f244e28e7d16de26121b6c023133a0f244e284d10986253c92287d3151625ac13986d5165222dc01184c3137226ec2689245133a1f4c545896b17a2271c1e489c5129e09cc11186c9130a02145428513137a002c4e486d511262b8c3af83710a0e009c9078d9d05da00042d485bd0a020fdc416927906d936765c7871f0cd2154c88c85fb22ea14041d78cac844726ec4dc899d151625ac5e889c7079227144a78273064a483c48c89c10d9a185c10986d3112622445718b0b15b62dd41118c7101063ee44e4870315020b02111c99d1376141c28989bd04462bfc051882d1f4d088e00589c9133a09dc01182ed2376362411f8b8f0af2088a5e8c94f0792271436286c1130a49944e080850f612a2e0d190c704fe36223e9c02309a2253c90783c9138a48144da45df810a43aa28ac2830a290f2676283c9205e26d435c928d138e177c6ce43c987923a5c31486bd1372177c35f8757130a1bac14d8283129e2674a2187d315d62fc44dd43c98d7a26e42ef8fcf099e13544df894f137649147da89b50d7e1d5c4c28bd1104629b41e4949504a22a2c2a9855f05da1cbc4e44fcf8d7a26dc9228fcf0d724a3435e89b90bbe502a7e7c6bb13813ed64df86b9138e1af44dc86bf2819177e2ef86bd137134be1cf8f9c8bbf12242ef85910d724c822efc6bf1d2e18a44df89bb0bbe3ed4269903f130a253c04289b70906267412880a90d7627041bb8d2e9f6b177c241898509121ae44e38513137a002c7da90351f9d3ed671287590dd61aec14c84428bbf12242838e97248a3ed44da8e251be2177a7dac6b9138e26ec7da903f84560f2281ac22b205f0f244dd4fb58a2626f400589c9064a261448c8fb51339407689188b48983028c2604fcf9392267448c89b51f6b34143b34fafa66a3512780c50d19413a5e35d8e969943155465087e89d2f1af474b4ec58d7e261274bce971f5e008a74bcfaf133a3c0409789bd13863b147da89c913723a5c4e04ec59d8a04bc78089bd1f9e26e274bc9b71d2e26ea7e7c94f0d72271c35f851326c6261445480851f9d3ed6141800e9f5f04bc4de8f011392393476289b9129e1afc24289851e3f2fd43e594429d8b3c044e489c3025e26e476289b5137a12144dd89190d7220441e48129138d3c064dc812f137a121478086b9102201d494685131e3e253c3c6902911524d7278fc9bb0d724a347cc88109e03270409789bd13721ae44e38513136e12144e1865317953b164de8485138227247269029136e322e3058c8a9d2f15a465b851328bd04fe09f89c69ce3121479344f9a41e1cec36286c30d7226144dc89c509f226ec1f6818a8ef326143bc899c9bff061c140836489f31cec35c84f9138937b63208d8a968f44bc7eb8b47224d36464308aeb190923be04388ee98732dd456d868d0d6a38da5f6c1a3049128ee51d89c8889b11346d0413f890a142424a86f10e06048424986ff0842246461587a909de03ec09f8597224621425d6c37d1bda11aa5b7c6c90d7e270419f89c485b7083c3a3830916ae2ce45b7815105b52a3e00b8a8e96730c2413f835e802b083c23f864115f21acc32e866514d62efc791818508c23a7c1b181f300292c5e4ce8253255a097c4c2820f129e0b749e34a8f936e267436886d50c2a094c4e086c91309181630a8a8f183d13e63629063133a261400589bd0d861b044dc89c109f2253c8c18187090a094c53a8f4108de25ac03f89b7052e47c227cc6c31372418c4ce86c5130a094c042800b137a12148c18f40889f271c4e2894f04be4b5c48c80bf0ae615c452789c5129e097c24183471502246453b43478a4e020c5424223933a0d1c863896b07922714241866900462bfc1219279130a0a044a7836d0bf61d6c111436d89f2401c0bf8163195a0ebc1b6844e89f30ec422b844f936e13f430d850717d50d1e24486690792008c4ce8305060e401c27c844f050208e430283b108a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x347a5c8c305060e001a419cb6f106631fc65e8a9d24ea1eac65c8a9d24ea325c505805f1daa1184517938514422e44a194c97941611d465c8a9d192d347e9108dfa992f194455f86a900e228bc652856921292dbe1258c7f197a19441848b57188a09045b793511ac6394c3988417084e16bc16b4833997a20cc64b8b6f146d325e63f8cbd04962a744198a0b188a3b546c0913315fe001c05192e70766347c4f692751452120c6e18a21183e325c75d4dc38de632f41258bdd080e40646528d9d99de3e6a6c0c2fd138d20ce54e92750f5625fc4198d1f8d9627f2419ca2f145231a49dc883310cd32f665e897f13b609bc1308c3c997b3c4432989d504de09848af4c7f997a2f8c63f8f10997b25fc4b18c7f84ce09cc61ec81124e92f8e329895c97bb1d6c7ab836106be06145e8c20d008d2e067eb873096df28f44e34b178e8e19cc354845307152afe31584750d5128f63a38673157d1d8645488a316522b6c36a871f142a156450f4709a61a055c08746cd8e922f722d4c17f206115368fd84f7884e3f5a1b6c20b2239088e2ca8597083a30f210dcd890481000600089b707922714111821b0d8242dc4e0421ba51a0f244e28709130a086c4ce82530daa224c67682230912491210dc9bb0e12261494683c9138a088c4e3821b0b52224c585870315c631c410a915c84370db42d488930446086c24684f686db1c241e48223138e144c4de89851376002c4e48525251a0db44e28919133a094c36a889115b629b48d78ff514f1086e1e48709130a271410d854d1339086e10d89c70446144c4de848907921c243668985251a27142d4889316162cdc52d89b50ec240ec4b547618b522264549800b139200044db83c9138a1d8492489c30c1e30423b0c62700e1086e4e387090dfa1d842d48893166e1944111848926420f243668985043626141e489c504d20994932896b136a18e43ad820f030e31146bd91f5200d16a61e489c5000226dc36885a90daa181c307896b0496491a3b0c985079227144ce825318cd1c264e387090792271400089b70d92270430a86d111262cc45858c49044600044db86c913820f244e286150dfa1d82384c3c9138a00044db82230d92270430a86d111262cc4571870886db0f244e28001136e088c1b689850d921b144e089c7251a18541bb85270da2224c5718b0b25390db61e489c5000226dc111836d0c0e1854307861b1382270c4b586c1138e4a342938a3d11260f244e286d5184e094c4da8a8b133928f658590d486db088c1e489c506da270436089c7251a245e3688b0d21a90db61118489000226dc1bb808706da224c5719245092d211e1298ff48ef319c4568468b84a60afc7168b0e8a53158c25ec66f1d05088e4dc86c3138e0f244e28001136e1b1c4e08615219e0f244e28001136e1b1c60f89c080030004111862b1385088e000860707922714368920f04450db61e48e6e844700041e485e700e226f4449811b9e0626ea011c56f05e61c7a000c9bb0236270c1e489c51232483c11189c906da261436486c50d9627044e389b9248a18243688b7b112622445858adb147a0db44c286cb13720f244e289bb0236270c36489c10c121b444488adb0d8a271c11189c911262cc4011847f136a1a2c48b875b0ca200049dd86a886db483c08d89c3079227141b689c70d821b0c4e09245095718245fc436d8426008c08d89c30792271437c847f06da27043668609097a22443698265136a1d6c25544bd8792084c37c836d0d9a122408d89c3138a2704304920f0046164411189c91376246456d8011097a26d49ad8265101a2c3c3698f4f1df21d8c6e18893113a1f2442393950eda4f6429444bd80460f2410986f906da1b3408d89c3138a2704304847f0eb61c34255c4c304260f244e2824b24ca09a40c3902712d612ac458436d8236270c907802304461be410989c913760f244e286c713720db44da875b097a22a44518b290ef21b542a9938524c912f608d89c31376008c111836d136a0f244e286c71372084c4e4920f21aa12f444886d50da249942688b16897b008c08d89c3241e088c4dd836d136a1d6c36389c913721be425e877995b60f244e2871f07da000225ec11b138626ec90780230446272436389b906da26d43ad9245079227145bd82131232154c2b98da1270a49945408c2a86db0f244e282651a3d088e01189bb04460db425e42239376002c4de84870046483c08d89c3079227143048223097b1d1425e4223879227141118a488047483c4dd811b13860eec1e489c50046088c36a88930ef227240058f0313791de61e489c5137e1b544488adb004608ac5c08bd113822dbc36286c30ef226e25b7c3c9138a26fc30486d3113621544488adb1126008c48c89c7251a4e5471b88eb149e1d8c410846b14ee148c587811d0b392c5e1e489c50c2225ac3ad847f041e1acc3288b5f1b1e06142838f50951f061c3ad8922922f046c4e183c9138a270430482230da61d6c23f889311322cc4549868b0ca230c4354468b8792245c4e2458585761e82111c3c9138a09642c289b48317127436a411b8316088c2c283c9138a046c36a458584560f244e2825304be4ab44c28017129d113e10685850d65046e4498b0b02362dbc4e4818b044608ac4dd875b0b7a11fc0bf868b138e113c4dc84c31ea2) (ReplayFast.packedGroup 6 0xcc2231c88d08c5313e10786510d5a495c30384710a1a1564368889111362ca456d88551b8e165c0a282c2972b1d1c9444aff8d5635ec3404a9d8ca62892435c6290e7e44bc33984a116221aa418d84531f1d20ce4198283060e3114121882d056a0f22419c83317c60a6c1f74833801e2dbc37c8cbb0d7e20cc9098e911c6120ce3db9092801f19444198629001e0342419c6ef0df20a545f186bd16de04bc65290930d7e38c43ebc0852159167e3038f5d22d11336042859e87df1be465d829501821af435f8b6f1c620fbc26984d508e2484c68f8a390c9613345b78483242611c431486ef0df21edc65291231062214477f8595073e481c2fd88cd0ce632e2266c4830dde49f21f7c6bf1c621be431486eb0e7e1d5c40a8cb8852b1b3c37c84cd07de32ec14a8003283a50ec4ea84710d7a1cfc5b7812f1972329480e8b9487df1b3c37c86bd16de04bc65285130fae20cc4ea83ef0576457a419c7d725661be465c86bd025e32945b784cd144a000c814858b147221fc68f43ef8df232e49598f4319c10a5637c92750dde0fbc14d829513aa38c440a8cb900161af46528b6f21262fd445191de902b275437c8cbb126a4ddc3b344cd8dde134c26684d524262dbc097883314711f5e39f90a107910fbe37c92750d7a04bc8498a25006e32ec3eb8cb90e7e0fbc26984d51cc6347c51c858b065d0fbe37586071db20fbc4338cd48faf289437c92750d7a04bc84986ef246e1f5c814858b16051f5e51286f9197600dc9bb8cc7127d1ede6cf83c88c97157c731800b197105a632b86ef126a1be46e38033185620840b4846b087e2cec3e88da882d324d437c85950b3614340b48ca5001632e481b8c5a89031be432880d1001e49d423f8a3908fa11943ad8657126a406c35580371e2200ac106861b008e1b4c089889911ae2e34402848116de390c2a2801d17c6131c438815f1e49120668f847f14721be401b8f110c363b9436940d18eb63b547e683cc801f1d6c3288e250d7a2f8c0688a39202a003c23f86b307920d4471740d196de1afc71880851a3e1be41dd8cf3006e3c4400e83c9147a367c65c8ca51e86144c0688c8d014632ec1418b4e880f0c348da43cd9daa001c10386aa878710bc2404331a47e1aca11bced50d5905ce1dd888d144a186c4bc8657126a11c437686f9226e032c00f85230e3e1c6c61582ed206e37146e68cba803f11c4065851d16de0e6400f814384ca1b2c718401f88e222dc5948c1f0196148c89b88bb10aa4c9446b87750a3a21ac1dd86f90da222345128607102a330c2118399006e06b4125865113aa083c19880c1003e05cc09e8ed50d5a11942cd83cd028605041cf85ff034608dc65d41738efe1edc0b980c505850cc60148bc31dd9032e1cc913708e21bb420388b7116a22ec5bc8b29161621543688703264a39fc2ca859707860cc43da84bf0efe032c74344078dda44dc325871a873344dc23886ed0daa224444d8b2915b621549928dc71cfe101c755839888e3194c50d4407a26e1b54211889b10aa4c94376889115b61c6c291866f07331bb436a889115b61c7c44d885516ea22643b486f90586051440682f50292166c65d84bf1b960f141e1865313aa28944e08a7711aa1f1c7a38f108587194c5b240b38eb611dc91385791e6a102405940d78eb64e5c79a80b3808e43f479140378ca2092c63f8cbd006e3c4464b8a9d24ea097465d8dfb188a3b541618aff2266347c051800725ce0ecc2fd860701ae1d1c3688cb911222dd47cd8ca5017202ca06bc0371e222a7493a825d197631fc64b82c31a3e32f46fd8c45049644cc0038ed515fe4b9c1d985fb0146035c15b8f57058e11c4203920f07323ee465c43998c0e1944368889311222c2c5ba87031f36141c9f28ca48587194465e8c971bf631fc01b8f11153a49d412e8cbb188a3b548dd83990fae2afc51c861b061232e492c82ed0496347c368889115b6421c38f8ca50aa60b0c0c391368faf3d5c1a0928085871b2c62782c3041a11dc87e87d6873332f401b8f11153a49d412e8cbb061232e464b8dfb23760bb463f8c451daa092c328875b069e0d3436582c30c560e62161cb6f1a3e120c788802b1472135c30d80f700fe29fc34982c29bf700dc54e927522d2347c6fd800b21a644a465240d786c20d7c06b820d233537ee01b8d1f153a49d48b48c97042632f41928c7f24b232e4368889311322b8c5498e6f16de37ec37e8fe721b2194c2108935058137ee58587031f46141c6fd4e6f8d96325a729c48317f137ee0c386532482370e2688f509b0315cc8704d1f8ca6281254eca9d192d20ce5dc93dd110e0ddc41b8832992f00dc7888cbd18fe1944718824f04d232ec93a8757192e18a46228ed50d5244642fd8451000d325e01b8c7f197a3c44718826924ea093c65d86bd205228e42c5812f194a2ee43298a05144a0e94436918119712dbe32989f69473194c4f348339cc628e201bccbd18fe28a44bf8037133209a493a9107205227b435e861913fa2adc54692df0f1500de4bf80371976097435f9274806f32f41258a9d24ea1eac41987470eb6496465c8a21006e0bb4368889115b62d2c505403794421eac368889116ea090c05186cb006d20ce1258c7f197a2a7493a87ab16de32e44198a0b17224ce405180b51ca644cc5618907030e)) (q (ReplayFast.packedGroup 6 0x117436a872b11221d145ba87d108e105069ba84870df23c4401b8c9502d2224c448889d0ad62c2c5ba876d097623c40a086fd066d0fae328886b07d6154c37c800b194a434c68f803b00ae49d44658b1126ea1d14238850d1962309c5f18e3104f646cc1218f11006e028c1fa8c9487d700ec39a416991262c2c9ba88f11a9205a2198c62d034617fa173c66f058505a621182c28077347c01d81690df219cc65c866908e2316c45a86bd0df22dbc3db9123194900ee0b486bf1c621be43398cb91daa19a402b86bd16de120c0e5937505760f841dd802b007602d4269828902fa03d20e5c6bd0ca620ca0b4c6f90ce632e476a866900ae49d4329833080772dbc78883bb0df22f8c01d84431b3e32947a1851319c1039633a86f9118200da02bca3900ae02f633a8eb280af28e41738d1f017a18ac37c8057075e17ec0e586690ce632e407286bf02d211c489b8c5b079222d445d831116162154121828905062f8c9ba8e6d02e22dbc2cd84c908ca3c720b4caf70ee2009a072c6f9075e18ac2fd8673197219a40e58d1f017a00dc93a80e517c60914238847f09a205a41f98f1d06e221ec5b78d390a0e144c9b88ca4848b2bcc62d41698df202f401b82450da9039637c83af0c5617ec3398cb924ea347c37786770cd202f401b80c104721b540138ca511222b6c62d871b08e2154c46c887b07d6091202bca390c56015c0728ed5155a001a072c0e517c61be40b48e3108260f2493a824510e9104e188810a84731b5456e8d2a82d318ac37c80bd006e1afc93a81690daa224456d8239021609164498b0b14c908e61768311063608e49078cb9219617fa0b4c6f90d7e49d41738d1f017a00dc12182ed02c20c6c0ac8cb922862c8c65240e58c560b9c072808f04f6090c966824481cb0b9c0b4862b0df202f401b8f111c62104c121824905020a240d29275000e12e423f84d102fa0fec07285f911263d4c4e045f98df24b1c28385c302b601f225cd375241e1be42388b991126309c585850d123632940488cad00f9104e9078d1f0c561be41768b910f264d6c2388245063632e46688b4a848b3b5402885fe82d305a4209824282d318ac0b48249034a042c003416984720c4489c405794720b9c05e862b0ca20e7c0b484b908fe091413d82810f2609240d285f9000e1ab410881dd120a015c15847938df21dc493a84d108fe02f431586510f320c443c947999daa34dc0034793a41e4dd471882bb0df200dc788817d02c2170c2838b0f0c2e2702122c6f9073e12e43b8927509a211fc17380bd006e3c443158243048a2e44028914f02fa0c4437785c301e2141c04789c126b6185c58747718eaa0a248aa44b985ce347c37c80bd006e3c4431584b90512090c2148311079112e623880c104561be493a86d5112622445948b3715b62dd43e88ca5001632e43779137169629f46e384bf05da052405682430f3209ec3c98e31011640ea0b4c39f1472347c37c80bd006e3c445f184b908e21dc493a86d51122226c5948adb16ea21543e88ca5001632e4377913714fa371c0b493250cb2185c019937311a11dc668f84710d7e38c435e8770992f121c2869159096d1dc61e491070df22dbc6cf84830a3a46e465288231b1a2dd44548d4f17b232e451e9374897302f401386510df211fc25c877124ea2e4c26787550d7a001c7bc815523ee0e6a3b8c55308fe0e7c1738d1f0df202f401b862b0ca21dc435487450daa32e4377889115b62dd438f84b705da121c1248ca5034a15f400344b988fe02f40138be3073e0b9c68f86f9006e18ac32884b924ea1dc435486ad0eb61d140fb86d526ea32e444e876d192e2dbc2618cbd05da35441214cbda2860cec65281650a5e170a64bc483205a29f41a380a70ae22a04161477185ce1be405e80370cd219cc2fc8cb90dde0924176875da5ca1b5225cc47f099e1d5435e8c9685cf347c37c80bd006e1944173839f07620ebc3ae937525ce009c416877124ea1afc71884b91726133c23f87550d7a3f5464bcf7917b72a7c2e044b9a20e028c68f86f908e20b5c5918ca50aaa121c286915909711dc605186f90daa40b4448848716ea329425f800b0aa632e489b86f90906121c5b78ca5261a2bea3aec2e7075e0ec41cf80a31a3e1be405e80370c5619445c8875d24ea1dc4068847f0eb605fc0af86a90b8e1acc8da8669041a32e437790fd0e9632923b8c0a31a3e1be416b91b5197244dc6e486d48ebb1d5c05b83cc85cf1be405e80370c561d7405a80270bf619a433986ef0df232e40518d1f0c562f6c57b877111b249d45b782e706e234e43a58507269232925edc6f919721bbc89b8bdb0e961b546528c7fa4ea30fe35e87b68ebb3b546f943df869a1ab205ecd1f118219cc37786f9197219a432883df027a02f413f9375050e49d413c8e31050a2f8c12586d5184e224444d842315b62cbc38e871b05da15c45f682c3014630fa1efc0bd04fe0a1c0d191570c56001c76a82050d5a1aac23f875d0b12468205ec1a322ae18ac6e68d1102ba001c76a81eb282602f41ef86ac86631be41dd83310daa00dc0d18c7f016a3f148d683071c6209949ba4c7f8df200dc1258be3005209c445f937486631bb44488adb0e3a1c6c1768f43100e27020b9c61b12f21be465d86510daa32d4125853f26ea05cc10793c50eb6) (ReplayFast.packedGroup 6 0x11c437c80b30ce632e43778669003e017c02b803b197602e436a8173006e097c51c801917c502e609e86570df2224c44880e516162b6c652871b171e24142b182ed01720b0c71f8e3082e71be405986731972007c02b803b183e1b440b98d1e82d31be4059867319721bbc00f8057007632ec328875b02fe05a40e5820f0d6611f436a824b04a60d9c7ab8e3083971be402b801f016619cc65c86ef02d200dc36a416982fe1d6c334813d0cae194437c889311222b8c5858adb0e3624142a9811d0b8e1acc283820d0e0644d487e8b6f194a1dbc2b68121058504760bf875b0d2a11f476d40b380ae194405984710eb61aa432984808197160420340b3803e015c32886f9016632e40058747080e329480d86a90aa6143401b84651ce61b52059c6f90196329438b8591003e00ec4828301017202ca065c591003e017c02b86f9007632ec28680e50daa00dc12f8be3003228e40658d1e81cb156428686ed1122226c5948adb10aa371c75581ca803f015c01d86570ca21be476a80d108e2007c8698ca50a1a039465c811d000e10ec68f80cb147211d48ab8c4f034d047676a865100ae034423886f901ca32e400f8ca50ab21434192803b1976081c3568465180e214c59486d5049600dc12f825303422f8c7188b330d9628e453d8b6e81cb1d1c58b83cc803f2414005865100ae034476a86f9007632ec07282ff000e10ec68f801f147211d41ef8abe81cb002c328805701a200ec71980b39c62347c37c8cbb04a632e42389137048a1b54449889111362c2c61c88551cca1dea00fc6f919721bbc23880cb003e148c0e5405782d21be401d8cbb0c0e18b401b86d3023a002c65c80b311262cdc32b8057027a039416185711a3d0396377868b1c62241405cc10914b9015e37c803b1976181c316803700ae1b4c4488adb023a002c3778cb90ca202e40598893166e195c0038a4b08760394161868b1c622414163809f055d05a637c803b1976181c31680370da6224456d811d00161bbc65c80b311262cdc32b8e830e3e0bd448286530cde2d943458e331c61047637c8339023a015c0b48007027a1be465290d30c0e18b401b86d3112620ec32b8e8305ce045e28c8b0f022e1924278411d80ae05a4003813d0df2329486980b30c0e18b478880370c5628e4369889b165e224c59b803b1976195c2a991b5197215642b684710eb605fc161868b0a3238c458782b7023a04841b0828d097105a637c8ca5016605a423883990aa615648da8cb8873305a423886f90c0e18b401b86d30876434c4488adb165200ec65d8dc703960ce665c8a3d1209072e32b8e37058505a633a843b0df2329486980b30c0e18b401b80570da6224456d8893107600ec65d86570eb62e0465c81690e3e0bd41618519161e045c27784871a3d05a637c8ca50ad2347a06bc48506ee144c69d40b38c0e18b437c80370da6224456d82ed120a28f465c86ef0e3e194c7a186070c5a1be401b80570da6241451e86ef19720c04003889115b63b54176871f0ca6154c32880b9242a11dc059845701ad039637c803b1976371468f405780ae0bfc48240578df2039402b8cb881cb1be431680370c0e002c8698ca51a3e02062438a4880af347c37c862d006e181c369889115b61bb4103862b14723c4401d8cbb0cae19441cc8dc525f211f402b82c30ae21bb425e405787321d6c369889b165e224c59b86ed02261a2c0238e3105b22f741b1828d02ca2f8c0548ede8077194437c80570076347c0728cb90dde05a44608f11006e072c93a8c9507320204448813d0ae62b6c5ba871f1b02052424384bf194a0e7c0598ef3000d072e0b482830fa6072a040c6f900ae00ec0b488c1006e3c441928d1f01ca32e4377822b0cae186c64a83991132224444d876915b62dd459783391c622a5c04083f505860fac2a987f10e3d0fd61d08571164a3b4417b879b0fdd020664a889b165e224456d8899171a186c32b801d01020b0c1d08b3b07a1020630d82bf01022c3c08f8bb08673015c01d88c11e221be40728cb9006e32544488d1f0c361bbc32b844305860fd419c8be287eb05a413b865100ae00ec4608f110df2039465c8037192a22445ba8adb11262b8c68f83990eb6186c3778c45030e03445619357000e0fd42a985790e3e329417693611f350fd60c3875b23f6171c263850716de3f9c58743eb8eb6186c15f8917161e2dbc283811f02463c945d88be2839705a401d86510c521d5c35485fb08a2072c00341699a3e1be40728cb90dde015c9ba81411e2200dc0b4927507d638c464a889108862b6c406861b0cae0fd416182bd161d0fd664a889115b620344498b0b0846110c16190d707e912e65d78be2888746bc1fac6cb16dd0fae64a889115b6203444c876911262c2c1cc85910c362f64756842307d60fd48d790e31e5d0fd664a889316162f6421190ab05850fae21184870a322c6c16143199a922c941614169879205a4314803b02824464003865106310ed62898b7686330c443149119296e0ad435581570dbe090a0b4c629007617ec35f8e310c5205049ba8d1f0df2039465c86ef00ae0eec1cf83b308ba115c1da875508e244dc64b83c9194a027c282414180762302072cd1f0076015c32886f90016434c65283eb05da0c2418d83190626001c21d886b24ea050419880e5073e))) (q (q (ReplayFast.packedGroup 6 0x1ed446e859714ee059440f835d08d610ec5c843478df2007c08b916907be182418c8cb908e24acc12291371a8a22dc5948099116a2c2c10786070dde194438185070a1a32941a386ad20f63f6c1c48aab0d010e2647f949912650d1e1ef8609022e11c418c86f9197244dc6a2801f22d24acc12288b71652026445d885508ca11d423d859b02ca2e441c48ad481333bb404c853e8633045c23883df003e194437c800b0e8e434c652850d1a3e155457486d10daa45a42cf824b041e119423a8595013a2144584835e822f19441a3839908fe13dc328801f0eb60e6423f859f0df20f3401b86d311222b6c18c8027068e154c3678cb90dde1c6c33492570d523cd41038071194a045c5b791350986172c9818185000e011c22e88fc873328e41f7820f068e154c51c83df111a1be4368889116ea110c3778adb19721c7c176871b0cd21d6c32892570b5e0e641b144438aa60f7c37c800b194a34fc68f43478eb60f7c3288347088628e444686d111322a4c22a81cb013a1cc43348b711a3d11561ef8443111a1be418c8be314721b4444c876903ee083c78880371a65110e37c834700163294869875b003e194423f859f079a00dc36988931616110c106840715062dba221cba70eb6072c003817f207216a21e6c75b041e0fd21a3c75b07be007c32886f9079a00dc8b486d311322a4c1f78a3908fe0d1c6188f34868f0f341f78a3908fe007c8b486f9006e1b4c44c8a930dde32e41ef889115b61fd418c8be30eb61b3c328840716de0d1c21e84551d06045c22144558d9e19440a6856f0e3a110e652866900e21aa221ec65705850d1e2038b6f068e120c68f4407a26a3f0a1f7c01f22d21be401b86d311321da4788831917c61b3c1dd864507de07dc4a143ef8da6226454983df0eb6194461886aa879b1d6c1ef8651041e0f341fa888d07dd0fd623f911c87df0bb437c8cb907be30b436843cd841e0c645f1875b079a092c135835f1c620b1c48243cd8dde1be465c859107be007c32b83cd08fa11fc9e88a391c62118c36c8893113222445858a9315b61fd43298d450cd624fc62e893516e205347ad857507d7146471e43df803e2a721e6c20f0df232e43ad86cf003e194492b86b30cd201c465282391a3d0e6623e8389a2ee241218cc75b003e1be40c3838916de131c18c938506723c948fd8a39008a0834283852f08ee118c86983cd07be248c9e38b91056e3d5c65d8399161d0f7e00f8a3908c61b3c32886f9006e191458786ab15fe0adc0f98362879b1be41c48b6f0eb60c64792852f21a64e1400f8a3908c6131c8fd84770a0e0ce41068187174e001c18685a912460adc01b8b0e8633061c3ad86cf003e19441e68fd7040e0c2c4918318879b194400f875b030e0f342a9838916de131c36786f919721bbc1ef80371d0619a41f585cb1e6a44d21f5c4c70eb611f423f84770c8a00ac355820d040e011c003815f10e10f7e37786f91972194400f875b030e0f342a9820f1246038c9e382ed1722058438f8cbb000e22dc8e08b2908fa1b4c7ab839984a638c21c4c1870eb6007c328839907120f3630391690b3e248c80d845503e61ca434043898732154c0c3875b0ca21be41e690d3194a0e2423f84d10a9a32e408b88a311221e8436982b704962bf401b4117890a144c32b86f915b61ffc38d871f1e7213b43348147088e2be41618037022d0f362a9875b0d9e007c32886f9001601c42be857919721bbc00382070da21aac97b889087331d6c9c2838900161be465c8a39003e118c3688899152633da1c4ca390df2007c23190d3194a12145fc4339a26a3c9218cc4270cf611fc32286aa839711dc5ca41738ca60a52007c653001d05a65898c2e80771af493a401f80761be400f8c7e80771be400f9275194a00ec3398cb90cd2441c35e8b6f1a3e01dc086cced116a34aa01dc6f9003e49d435e803a80df027c086403b8df2007c93a81690eaa11c43ab9375007632ec0378cb916de1afc3db8e6d194a361c45141698df200ec65d806f1972007c93a86290ca21aac35481f708ca0f240b9847103961afc71886bd16de1edc65283190dd60a6c0b443198df2007c93a803b0dca13541f78d1f1cea28e20e5c6f9039632e2173c6bf1c61072e5f184710df2007c93a81cb194a07e635e8d9e83971be401d8cbb180e214c5bc88fb1a3d05ce37c801f24ea0f2431486510d5607dc88386bd0d7e2dbc6cf8e31194a12140b987d717c505ce37c801f24ea1afc718803b197601bc65c86291c4a05a69ba937705762382037c6f9003e49d431486510e7e1aa41e4873f0cfe114c7c8401f8df201bc238801f197219cc48280e58e8a02ce6cd8fd70e55007e00f93750df200ec65d82590dda4ddc0598d49196902ce00f937500761be465d8381016502e60fc833a8167007c01d937726ea1bb459286570586203468f406f803e4dd437c803b1976096432b8cb511222b6c0378cb90dde4ddc71b831880df007c9ba86f90016434c01d8cbb196a224c5858ca50a1a1c0c15e865700de155c2ad82c280df241437c800b21a6007c9ba8ca50a1a00ec65d8cb511262c2c38182bd056e226c42a883b0b2a165c0b5865705660b0c07c843d09e1015e9ba8cb511222b6c449883b16161be40378cb90016434c652850d0aaa121c478870309de0c5c1c4401f82d2) (ReplayFast.packedGroup 6 0x21421c4c63d08fe133c35986eb21f237da1a3c6f900ae49d400f8489025e32942899107001e4dd41a3808521850d1e37c80571879029e243856b014e12ea04cc1f70d5d015e37c801f00ae110c0a18cb900163294869834680af10f402b800f26ea1be40a18cb9001632941ef84710a1a434c6138e3107122f8c148809914720094320848111fe0c4c42f88f108ea22a41fd8b79073e1f4468f4481801e4dd437c81431972002c65290d3090110f602b800f26ea1be40a18cb9001632941ef84710a1a434c6138e3107122f8c04c8a39087a120665d8347196910f614880250c8223fc1db800704860fbe23a92e7075a0fea02bc00f26ea1be40a18cb9001632941ef84710a1a434c6138e3107122f8c148809914720094320865100ae132c1f78b6f1a3e16242a98fdb15a611d43548cb50e4e32ec1219123014620c475343898df2050c65c800b194a143400793751962156c1c443ef801e4dd437c81431972002c65283df08e214348698c271c62026451c8641004a0a442658b6f1a3e2b4c65a8cbb120a0c4ca174057801e4dd437c81431972002c652850d21a6309c718813d07122f8c68f80570a3632ea1c4c6f9028632e40058ca50a1a0e2400793750cae32c42ab82c287bf026451c86410df2050c65c800b21a6003c9ba865108fe1d146c5836d1fae101c5b783df09a2347c5f1827122b90f7e37c81431972026451c86410e8a11fc6c58fd70ca21aa433c800706da101c5b7800b194a1214869800f26ea17240be920517c50e2637c81431972002c65290d3001e4dd415e85190e0622a459486d507be0e24304809914721be400f800f26ea050c65c800b21a60af465285190e0622a459484430c8222b442a827117c60fbc238816f1cc6165a1c4c6f9001e4dd40a18cb90016434c15e8ca50a322f843814143801e4dd436783df003e1be43768143112622644488b0b15262b6c1c4860700e21fd4652802311e610f21c4c09914721204238847f028622743b6889115b6226454986ed001e4dd41ef801f0ca21be41c4803722d212e43fa843d05e605145c7833b0cd23f1a25cc01f071245a437c8037013228e4240847108fe050c44e876d11322a4c4498b0b0dda003c9ba83df0ca20af486b870316de141c28c811f0986329419e81f70d5a19a474185eb0aa60e7c27e930707e50e262408471001e4dd41c4827107de2f8a240c3df001e4dd4376814311222b6c4498b0b0cae23ac22a939d058511561798e3487130f7c0a1889115b62264549865708aa182449a893f1a8a0e247ad8b2c8713026451c800f26ea195c1ef84550c1224d4376814311222b6c4498b0b1a8a4e7c238847f0aa61be415e90d70e062dbc28385190986170c6528afb07124dfa22ac1ad07be003c9ba86ed0286224456d889d0eda226454986570fea1204179845505862f8c01682bd02da3efa240c00f26ea1bb40a1889115b622743b686572752352453b82c30f8e051405c445588aa06b42408e310286224456d800f26ea226454986ed07be1fd404c8a390cae4ddc1798399058611c415e8523161d12060a1889115b6003c9ba889915261bb41ef87f5113a1db44498b0b1652195c15d8bd9286e232417993d5058511560a1889115b6003c9ba83df0df20a146058cba888700dc02943ef813228e400793750df2092c12c826519760e647184143801e4dd40a18b6f0ed62f8c04c8a39003e1be436886d5196a181c8b4824b04ca32ec718839908e20c9c68f4399804a11fc26885bf07fa0da404792e701e5050e007937502861b521c4c099147211fc007802507fa0e141c686cb24ee0e64142809107110e6600788151c610e2604c8a390b7e009423f8717001e4dd41ef801f116205940c187fd008e4ddca3088ff08be1a0204cc3bb003e1be404c927508c60f7c6f58d1e8133026468f42e7a0de1c0a14ac04308fa10cc7b440998df20264652801f229902661ef83a5220e121c04c8cf51e21026614a8471090e1be404c8cbb07be0e94883941d09ea2f8a14ac6f907be0e94883800f26ea0a5464b82e6852b157c2aa8da8813320441ef83a5003e1be404c82870712182c14a8be307de11c414e8ca51e5602142898b77079215a41cc43ef87be0e2430583a50df216441f7864b1f5e32e21c4c65307110fbe1e483df074a441c00793750df2002c39f8313194a3ef464b438981320a1c1ef83a5003e1be414a8be307121af4238812f1772329443683c9073345c465c4389801e4dd41ef801f0df205c47808ca5001632e49598f208133007c1dd858b0df200dc1ef83a50bde219c59b800f1ee64dd2007c6f9013249d435e86f9013249d400786f9013249d41c48cb90eae16441e48ff90606508c33c87a520810e261ef86f9013249d400f812f194a2dbc08b91070cd6121473541178df2026493a8117001f003c23841178df2045c65c855f1a3d045e2a986f9013249d43ab94230791026637c809907be223408b8cb90dde1b440058ca5068f2ba468f4117822e1b4218cc09101e5026604c8d1e822f30d41ef409986321bbc37c8cb90776045c23883df0cae44dc04c86d11132224444d8b2915262b6c42a8dc72766399416181452136166a04cc1170df20c6465c913708e20eec1ef801f0cae45a4304820f126a4acc6a28245116e22ec1258b2910aa02641a382b70dfa)) (q (ReplayFast.packedGroup 6 0x1a43df891d0d76204435e8b65124a04bc49684850a26201c49090291212099c26648078092012c016802f00de3a2c3068d5a8f7f204415d8261286e1fe458587fb0f7e0c9437c8049009600b4017806f1d1606b43778bd9100e24843098eac900f039c35e812f0d050b0e161859a8e0b1b4444c876900d6019c0d842c3967e1b52037cacd12220b0c49e82690e0a25043778af1126a1b1c4928e7d11262264448876915b62dd448c8ead0c3624840378df30cd23b543398945171e1c6c1768b49100e24b25a4c569125101be48c839f075e24a477f855300de24b424190f295e309a430b8ae716923ab2382cacd12220b0c49e8269009600bc01680490d822d9430b870485870b0c3d1c6b912810b0e56689110f4624c488382c3178d1e8e1618be1220e2bc43d1891c97c3441c578891d04ce24245f089310c5238925f0d107178f2f1c5e7c6bd12492f1e28e8cd927b51e8e314806700d2389435e8909124a021406a87a315c61dbc5d9c9191763367c4964af18576098483894368587012c024802f005a1aec1614acd959a1afc49e4acd805e0124025802d0d922d9430b86c51282433c19f4ac9a86e2472548ce150da11c1638286d294cf38ec38447d784d23d4a382cacd1d591a46033806d15920f4226cc71d0e36053426c8a4f125a34ac49444d98ae215b4500437f86fe165a149c28d16c103a60428a8480cb03a403284cf0d7a0a4a032c6bb00ca136435e860313fe03a435c8a37283a1afc6f28965133633cc4d9825113ba283415d8f70852703a403287550525136635e812f152228645158a3113de182c30189ff0d722bc451b419d9c961fba074c0e91446019435c80030d7a27fc0ce87d70d7a03a403286b9237a21b400189dd146e2f6445688551152363407480650d7a299c50c89ff0d7228dc5118a0d243a320c1b884651aae1aec77440e98d7a03a20ced0e9102103a607486b910da28dc26a89651a7a27fc51186bf133646e44118d3d17e903a635d84d900ca1a4414c86b90eae083c51b886d237a3ba46c688a91b82067438280e9178d067614c8757041e18fc35f819d03b11a463eb89dd0d2222a435c8a3710da46f45ec4acf959e328a5c9c371095d2dbe2618f5091bf131c46f4b2b81da03c4268802a9647061c5b08b1788ee35ec3588dd5006a233a589c20f16131d6c6ff4afda4462e0257dc4171fad2bde4fb851314212ba63558b2b0bf92b7e396872b06163f5a556c0cb01a12aae31c901a852718fc14986ea953b2eac8a74a9b9ba6316a54bc62d20352a0e2af892894f722645c68f4a94cb081c3ad818716c20d9401a91c094970114020854e833308a436481989473090412482b5120b0a1441640a1805236ca004c0a100124b9c1214903936609744c048fd912623ce69e8cec8df739f44498b3704d2185c5cb920b19da1bec10c48f1875639e41bd48e1a2664d64121485f8e36217c38e486da24a367c92d486b970644c242fd1c917a520ce23c838f07f9205672389f08ffb45cc15647ef990a0dc42ca8dbd1dfd18be7bd89f480cb260435f899b0c5e01944ee82610d7228dc15d86bd237a1e1467347d3875e3e72032c7d32052260435f899b0c5e288c4b282670d721af451b89ff1a7a01923e9c62f13021af43e947858f0a240a3e9c6b90d7628dc5158bb30c063ba44148a8d1b821752348c9ef0d761a42317c6bd13021d543e987ef10221aec51586290dd6092c31786bf13fe1ae451b89ef10f2389464789dc8fdf27fc35c8a370c5e28c40978a190a261fbc35d8a2a8fdf27bc4c0861327ae27fa3ebc6bf13351f4e31784d30d7e1aec43c47c182fe3b6a317c63d0b7a28c426780e7051e389428a87c1133516f631784cf01ce11fc81486bb154e009c2de83af07fa4c3c98147c192ca009c4d989810d7a2bdc35d89ff073e4e8451547b58ad233823ccc2ad179e3e140f785fc852b0ab4188830f000d039e31e875508fe1ed40738045086a4ad2073c7b50d7a0a54267863d0eaa1bac23f87991ed61704073817d0306387c57b800706d22e4c5af839a8f331ed435e84cf0c7a1d543758295051211fc35c84b90d764c3c6be8369025e2bdc8928e2301ce17243cc8061157646da3dac6bd052a133c31e87550dd611fc35c90f11ef2039c2e585c908ba1aec3da87d316d2001c2be87c08fa718f43aa847f099e1bac14a8f7901ce172c3da86bb0d7a1ae409787c18a9e01046b292b48f33154c5dc858f00ba38bc8db89c90cd21e623dac045086e4ad23cccd0522291e4e030805d0b1d0a5623f87550c7a133c0138af707fa0da414a86bb0d7a0e6a3c2cd9f22491dc6030805d0b1233e23a0c1c123651cde77f87c110611cd66c9914f0e6d1ca639691090e551c9e4068ac521911b965a7882d23891b7e1cf8e2a8d17121c63c467f812e12ba325cb912266001a2ffc633178517e63088d608bdf008c6d090371e91167e2aa855f194d15be00589dc8aaf0e944e5451ba246262a21ecfd7087913de33d8fd689eb0ab41e444f182fe001a25cc3c909721d0418a83171fae2a6c00344c992b202144f944bd8076144c87a44b987921d049c58fd70e5d1206454878487bb14341ee44438d7e2b7a21ed0fb0e5d0d1e45a943282e7279c4e58f2d131100ee37c801f00ae49d401d817317c500ee1a38b6f0df2015c01d43df99da) (q (ReplayFast.packedGroup 6 0x16436980d5113a1db4035891d12321a446b989408d2301640178049009600b4033870d16c9189e3ad83630d6205fc34840d580b21b4c48c889d0eda189c48e80d505da016470594368c4f25140178049009600b40338b6500b21d1c51e83031d16334c5ea406780ce189a3edc89311222c2c56d8e1b17f62e3a3dfc669119e154c579871a80cf016436a86b700de243431c805900ce01a444d8b2f0f7e2474107875b16b22464364917712224f1c62c89088f7f22743b6806b0f47246407289448f3f11dc6ea85c08e0b1854867469188ee001a2ffc5411e7901ae031891500b201ac03482f1067516a64a28063122a016417893a9117a35d221ec64108fe362c7eb8af9079a083c33c800702fe16a401a85c681cb1d140728d9b0cf210f20dec20f037900561e680150587198c57a40d580c6245402c80d4837b0a5c59941b997ca1fea06ad2b9164e4ea203dc5131909018e02c806b00d2035448e86d511362274597876d06760bb4031806f121a019c034824104920a1403d40638092012c016802f00de24340d18e8b01aa24740dc891100b21b5444e876d0f7e250444c8a930d6e1d3c83186c1128a018c5b241358482241412440d592520354498868500b201a403682c281ab06f40dc891100b2019c0348135121217fc369889b165e035404286278d8e24922ffc049009600b4017806f121a06f409a86271b7e3a2c31d827f0bfe083c3ad8b59079a216c07f4627925201bc486827f124200a43488939034622fa09ac929037a01bc486813512421a4449c862703562c4a348c0590c1e0e943484135830e09fc268863b0fb600944589459016a20cc0238135026e306c00384731c3e467203dc0a300f517fe0de806f121a183c490865d079906f60178049009600b45b2805900de24340de86d3287e185449c892107a3068c8639157172106f61e88945037a24c442d889b165e01bc486827f0e0a25043ad85fe8e0b06e4488805900de243403380691626242406a80850d8624922ffc05900de2434376820f06be0adc0a18dd887a306f4498806f121a1d2458c8fd7284624620dec0590daa06f44a0889b10aa01a40368bc30b3506f602c806900da1c1436a85ff128906e6037890d04f206e43d18931037a01a4036889b10aa166c36589251252320c1e841b983721ade49881bd113621544948e650d0b15541e8c55f1bdd06f602c86d4837329ec35b890900b2019c03481b90146034c597889b0da906e6484806f121a09e402c8067009601240178069005a46b4745943f0c12224c44c889b16622a4c59780d500fe0f441148aed037206f423f868487a30164a1f889d0eda01bc4868279056e0f4456446b792120164037890d00ce012c024802f00d200b449086b7235a028c0698b2f0d92226c8e78b648d6f248402c804b009200bc0168e8b0c1e3a945c68899287e29ea02cc059123a096448a806f121a1adc4a2879f12722a0e0d190688f3f24a435b8def00b224741328911159a24c4034806d0aaa2f1c2cd46b780b22474132891104b224545668931009601240178069005a01b4494855f0b36213c56d879f0d6e3a2a3cfc06f121a46cc17690f68d6f2b34498806900da1adc49445ff91362154541859a80b32b344988059122209ac4848253122a1e7c4a08751178601bc486820f0496012c024802f00d200b4036859b10a62ca4368860717c2248401288ff0bfe3a2c62a89350cba1acc57f847b15ea2ce25f0cc1f0d8224d25e1c5531a162a0c4a2479f80b224441298915159a24c4382894515062b3449880591222094c48a8705128a01a4036859b0dda094c48a826b064a01bc486804b009200bc0168853109e2de45948adb12321c7c38d88d505ee3a2c49487f30f3e1b442f48ed08e0b01bc486820f00d201b438b874717462ce46f78553056e14343788f0f0e050166037890d041e092c382890904be24545f08939034601643168bc322ae00a25f0c6c51282012c024802f005a1b245da8b64978f214c5948c5514f51c16037890d002e24840258049005e00b436486cb16ca1c144924acd849601bc4868acd122a094c12f82591222242448e8187041e1d6c547829305da0adc7ab82dd058e11f44a08417128a2bc42e3855302c253247ef832295e3141c21b8d151d19105e23e875b082e0c347eb80070b8e10dc5ca4acd84962b34484826b04e2244448e83d187a201bc486804b009200bc016875b0b1a1b144a2894115e2045c3688b491d16182453d4b498cea016208bc6ed0eb6083c449889116162b6c38e871b05da2f741af82b71c36045c59fc63916b12bc63ad806f121a16344a286c512821bb410783d115f224840148af10da2224c4488b0b15b61c741768bdd06be11f415b8d0f0d5d2bc60378af112190f46037890d0cd2083c57c892100520f44578c6070c1e2f1449c43d180de24343348af912422bc44a2806700960124017802d00da1b4444c8b8d07a20e7c198866b1d152bc63a4830916322e02566c24b0f462444132891d00de2434547885b85fa24623d1c6cb10b61e8c53dc6c91269216e037890d0c8201bc1cc890c900f0e7c42d47a3924a2484382c6150da20ddc53d46b78abe1ada266ced31ea101be266893d0092012c016802f00de3a2c3088704899b13343d147bf857650da266c049009600b4017806f00ce) (ReplayFast.packedGroup 6 0x235a4a0c02d1b4d160e0168582825300b4094452b805a14aa49ec02d276915d60168574927300b48454935805a4e7a1e7c02d079d24c60168ee6925b00b481b42c1805a0b023f3c02d0fcd13ce01684f2823300b408c4255805a0952494c02d1eb524960168e94924300b476b491d805a332248cc02d1cc124560168eea922300b45274789805a1e22486c02d1b411d8e01687628f0700b43c1404f805a013a3bfc02d0efd1e060168780806700b40194909805a3802482c02d14ed233e0168c2a8ef700b43bd459f93a6167c4e748bf9982511a45ec6b91361217ea0e902901cd216e1d28b768ff7184c5b847df88c2163a3edd23d1d1225e200fc01f19f51f4e5eb8a2913fa31a42eb46918d5e470410844cd89a242421edc64107e508a64e289bb14fa26e20ccc48514e904fe362822907b61b2c00580170d221b544498ae3161620ec08789bd137e26ec2aa813e821f1d1c005828d058e2c1418184cd1c760d7c0bd820d021e023c0cc47a3858e3082266c2c722c90f6e365802d07b6133411480c1064a0eec3d186c50daa224444d8adb10aa49643e993231b8a45744fa89fd0abe091429185210cde40dc55a93a48fa7496436a889b10aa224459483250fa600b436a889114da2b6c4498b0b15c63fd43ef8a030fb628823efc02d0daa224456d8a6d1fea226c42a8eab0f121e6c8ae80af04651f4e56d89f113ea27f461c855f0dda1ada3d1c0c107761b140168a0d13fe288c19291bd146e1b5469c86ef1126224444d8ae316162dd442a8f152722236c2108a771cba207c1bf46b79b8e2cd209fc9bd137204fc4df43db8eb60f6a342c02d0d6d0f6e000828d0f460f6c3428479030e13442e48553204e10dc2a085070fa6449411482c706c20c040038461157e1aa430387df00fe1fec5c589ff1ab227e23fdca0d1ab2281a342c4d11eae1b2c3e98187051a11fc7a886850a9e02543ef47f797722fd23e9c7d3270d1f7e078920105651f6e8d78a8127251f4e14685790afa001c3d1c4d1030e11fc5328f508d6f3f9c16044cd8d8a26c435b84cd04521b2c36988930e5348ac67646b78dda376a266c01712d2185c35b43db89a213321acc6ed07b508a6114825d06b21b2c3d189a70e52224c362825d1352002c4d98b0b134626c462886c91c051e8e365822904ba268c394889322461b144d847298452097419f86b78d9226aa1acc75b0452097426884cd13621a444d986ed051a061c9c285530d96268c23f8f5106b20d9c1b0820d05da43f438f901d134d0d6628386ed056e00d467087030cd222a41ac8b2917d11a461468749030e2bec9c2468589a2061c3ad8f5123f629941b08fd72596190e0b0858e899b061c1468753099908a600b86c912f21b144bf82290a6f459c02bc057172d08a600b86cb0a6e1b2414686430d8a25fc114819903b61a14005898112f242a400b89710c0e3e741cf829312e625dc2af851d1eda173c39b4685802e25c44ba9123052620c444989770da2181c8b48f9d073e1f444b946438d92005c29b86cb12e201fc04786c512fe190c4ba876f15c6224c36886070fa645a2321c0170d8a190c268829308fe47ec1038b528c8725fc005898112e225dc28e86431152015c6c7464392e2363447384948a6f005c29b45a9830e370a2ccce9f0b91131662283e59daa468a1efc7490b190ed6318941685a318ac5b44101820201f2147ce571321093602e805f052a3e120dcc6412035035635c8a1480df2b0422886b080db32bc3ef406b8ad20ed2034cde118e9016642f8d9f1149012e2928e58809300b4785402f94f200b6016892d00b224f4035914c805b093406a89411252016449e806900da00b449886850a1a16644298d8d0d7a24947ba8810805b03544a08049009600b4017806b1d1624a402c893d097225142b4806f098a133c49289210a2632dc35d893480df03544a0806f0a2606e4492406f80b224f4037828f179d01be02c893d00de18fc486428f80b224f4037890d051e245414387550dd50a3e126892900b224f425c89450152323468c891105e20a3c48e424d80b224f4037890d12120934a0e8930849b24a402c893d00d624240dc812f125a09344a28569124a03544a085130092012c016802f1d1601bc486806900da320c6508853124236345bc864309aa009484783e51dfd09360dc892501aa250402c893d00d604bc496851300de0124025802d005e3a2c4948069097224c4650873f05a106e602c86bd127901ae02c893d00d61afc488406b80de243402c893d00d60f8448a406b80b224f435e8059127a24945d98929090606e448e80d5128201ac376806f121a016449e863100da144c64689091c4a24c41ef8c82837301ac49480d51282016449e806905e209348e587f715b6246484386bd1761035602c86b9127901ae4a28059127a01bc486863100cf1cfc031c6730e51016635b802f0092012c016806716ca035430489390c2a248402c806f121a018c4a0806b123a083c3ad843d15f20f344a286691daa19440bf87db0da901ae3d18059037201aa031c02f0092012c016806716ca035430a892108fe01bc48686091272181c031874f002a24742d486a90cc61a4448c87290f311a468b989188b5300bc024804b005a019c5b280d50c1224e433486730b51035602c86d3112229b4031891519ae))))) (q (q (q (ReplayFast.packedGroup 6 0x258c35e86bf133227f435d83e1053a26c43418f888a2b37c42de4003876a18f435e89fd0d7628a45178c1d10be11fc26789631022021462580030a2a2a9c4bf89b1073e3b22625cc1d076a1d5435f84cf0c7a1bac42f86bd00ea04bc51b80e7050e01b260ec6bd025e01d45108da513fa03542428c92980f12143c6411590622de457188b7022a1252221c8b7088622ea53dc023122129564a08f9a876b295435e89fd00ea30fc06a84850d761afc8738a0b13da1af44fe83b505121aec5148a5512fe18640158075187e03542428c69146e356c3e9868310b221842698b7515d63e6c8ed849694ab0ed41f08a5489f727f43418a86876b01d435e92df0d7628a44f683b512fe18644368c06876b0ed435d86bd13fa31a427d818f142d13ee4b189b1141602a435e8075146e3e6c4188ae30d7e4c4a1dac3b509a61af435d89fd18d21af496f80750d7a21b44fe86bb053a1a0c9ee43b580ea28dc4d886bb0d7a27f46348a7b14aa30744bf83b5053a0354001875513b613ec5104c1d80ea1aec35e89ed10da28a430c8b93180f28a463b87d297271af46d189fc94ab1af44fe8075025e035424286bb13da21b45fa885914a929ee53d89b112c627b435e89fd0d7628a475c897f031e1aec35e89fd12c6021403a8c6910da39c406a4b41920e17b259dc92d119d2ae659d890d27450cbe2438d9c80eb01d439f832f00c529ee35f89988e570f24323c4b90c8e1caa533c2d704850cbe31e832f00ce01d2197c4b913da282c005819d090e47e43038629065d29161b893dc83f307e461f873f1c95249e486881c91cb04ac38441f9879207e42a98e4b07921cae397872b062e19e4603406f841e18b403785fa913f0c3444f48cd8a0e01fc5c947b184d21ec244acf8b14b5218e5988ae6909b1e043e4427d8f361e220abc3b104f9053e0a7815701e90e168678f52863302d452241d7804a0a14493838525ce0c620eac1d503b6075a3fbce1f05ae16240aa80f48fab0a1445843998c820e623e0c62b0ce60b448db47af833a28544ba86170f4b1e143fb88908f0b06743688a148d9f0edc4d3419d833a1aec50886b9142e1afc4c786cf13a2441c6528f2c8d9f1aec50886b9142e03540ce8bd710b22ae41e48a3d1ff230c4509419d8d76067406a897514221cfc303860d00c6284a318d25708ee11f43e0800685330a0c5a782fd14ce471206ac7a5189e1aec6528a1701aa283c0328a1105322f5c54688ab0c622eec4e846318d7628446278a1701aa283c14c8bd710c61f5442c8ab900ca18c431fcc11142518c60ce89750d7a18a44f98e251792256214cc19d12ea1aec50886190c1a278c2de8a1281ab0a6436780d51402164472584891772285c3c2868300ca18c44d386bb142206744ba86bf131e25147c489d112b223348148b41211d18c60328a010b2212245dc88110d72285c3418785079218c4141947d169d18c60ce897511ca2742221cd8d16f21eba0cec6cf01aa18fc50986310d7a067434184b900ca285c4f986bb0d7e50744c78959112a133c5008029088633cc4d3884d13a1225631f8a130d7e263c35e819d0d06507425c8065142e0f8400189a718b2274231fca010d7a067434184b900ca285c3aa863f0d7e263ca0e85e7112a278c2678df107121bac32882871f3d225635e89f30906067434184b900ca285c35d8a11283a256435f898f0f0a14941dd837719e61d7c5bd89d11b1a098c49e419d833a0a6635e89f2833b1aec508829912b206746d789e306ee313c50b91f31b1a38220cecc4f142e2254507829912b218fc3ab873f13a2019435f898f1f7622a44568d8d16f2215453d89e309aa067253dcc4f142e1d5c4e8873f00ca1afc4c78fbb1152363435d8a1106ee47ca0cec19d1401225614c941d12b10a66408821301821aec35c8a17183a312c15b83c918ea22a453d829918fe1d0c1818361112a0aba63fca170d7612243c282a098971ae450b9107189622a463acd8d18e9312e35d8c4b1421307604280c113a2098c15d8c1d11523eec03284b91936283a63acbf11401317682d890c98b325644808a008f4b1afc4c7464786261cb423087a50c8d313e36780d489b3241426c4c3d80c201742c440ef82fa36540774c2f95ea4012615cac3000d200648688009843203c3c44c0b82c24412603c589000e4b54397423d847a01f25fdc39f06a92f960a487f0865f0cbc5174be381ca271a5f0c55b005d04ee04b813a979f0b4c4de4bc7824a24825e1cc551dd92ece09282c0976343445124b8b97ce0a825bbc999195e276c51b871f15ba2e625b2c65511412d4e8b48d52854300ec37f41c581e203bc0e282a0966b28cc6248a2696671d1c1848730964f195c4674b19943e282490c85550016285257dca331c9208844cb4aed9c9e25f491d89ae8fdf0c349ad8eca8f5f21543f740fb81f61dfc3d74acd890e33c235bc8530d6d2b2689189f895832634243898e94f737c46794a79a2ee0d7a016c02d1cb9106e016841a94ef00b48244223805a088a2f7c02d0bdd12060168480918f00b4463444d805a11323f8c02d0fe123d601688f48ecf00b43b34a73805a45ba52bc02d14e5293e0168d08822b00b408a48c9805a2322101c02d040525160168a56914300b44504857805a215a480c02d120115de0168576820f00b408348d7805a) (ReplayFast.packedGroup 6 0x145c482469f93e61494482469791262c2c6e7468d84d6291a06dc47708fa1d6c9e88f5716da054c0c2805101b5191e6ea8006846b29bc11a463d830e09ec16382fd0eb60d82317c03b14b50036006806c8bfb1af44fc458b8e8a081c3448b808a230c0c4e1434186160c340038341006a2e52213c47f0986109c7eb84070b9208340bf81cb000d13d60eb88ff000d138e200851109d9134e14b8ddc899f226c42a889115b642c2250c27708fa11dc5c88bdc88b34b246dc439d841e4f1a1c4c35d0d3e0d8214dcd4512f50a264328fba83df148445341c980b21af44e641b5958a38aa006c6bd001905ce6958972801b1aec006412f853a268a006c1730972019402c89f9025e27cc4e682bb0dda27dc0da941d12aa00344d1812905e2138c559400d8eaa12e4032800d099e277c4f88bb9102a1b9a0dac059097204bc4f981730a2e146403289f9139a0aec376897104c2233c82f8189804624dc48641738972019402c89f9025e27cc4e68fbb11522de40b98651036a06244ef41b58eaa217c1c44189897206240324173897201947dd805902e621ba0c7c9df031343944f841739152217402c89f9182e25c4a0e86e912a904560da869681ab21ac84340598d7e016203ac04517dd01660c486f90912045435d807509a6063c0158755053605cc31486eb0512016457485fd177a07bc6b281c909e9016608a84b900ea1d5426981730c521bac144848903121aec0c7802b05361be443680650cd2016401d88b5161644c406a4173891204540c486bb00ea063c015829b0df212e44368065025e0674289858b00760a840b988a910d24a941bb924086df05f405a80f485371d542698e25030e0a6c07a836f073a222c0af83650d4e47ea1cec29b030e1d54615907e86df134c0c3829b01ea1d5402f847720fe47ec2e5845908ba0e741b792e6831f0454a0e807590221aec24481150972019403a818f033a18bc250895c8c5f122435d8075031e067408a84b900ca18f43178f548c7b122435d8075031e06740c481150972019439583770c5e440c898462f8d7600ea03ac8110d76062437c8489022a12e4436863d0ece067424285130c5e21746c687cf00ea2f2474789528c7b204435d848912ba021431e8d8d0ede035231ec6bb09121be408a84b910da22a43b38af70541177e1bb86190ba11286042803b1ea911c624284458a2611c20c4c6bb0792045424486f903110a0e3ac82828313367c267885f08fe1d5435f8445094217042e4818914964dfc099815320891286267885f0eaa18f437584a10d7e367c25c858f1c5e05542a88e231ed5128623f805f0312375487c8e1e888b18f423f8515202a2a9c22e942085070a0c17e829904860b2c38482b4876b43cc43341f9809600ba08ac6bf0d761a342ef800b033a1bc424281150a3a0ed40fc8a05139e2fd48148823150e27820fcc3b50d1a1aec32384a103f2177c005819d0de2121408a851d102211144008f7d0fd1200637884850a3a502c5124445888a27a481489d6888b002c0ce8485088a40a44ea87b7133d1116005819d090a279c3db89a0876b177c005819d0de2121408a851d1002204408a81f90bbe002c0ce86f1090a14745ec82bb076a325c45488a3115a336c6c687ff10aa05ac84784ed09de320c6d59203088a11ac40e87a91a45200693e898c8d1b177c005819d0de207e4242868d0c8e20044c1898d19de413a400c5df0016067434681150a3a1bc424294708d1b255c32381f90bbe002c0ce86f1022a1474005819d090a25344a58ced0f1a2fd4418883f10461a342769451118d1ede4138ced17ea4f741d3883110460de43469451005d1cfe0b7802e894312842ef873f162112862ef8629153a12821bec80106f91d0e3978b731a41191e2ef83c9088f1cfc323414795b61ffc38f871b09da13bc0a384470fe11cae4c4808512a5177e35d85de8c5f22a415045df822a1d9c0ce84850df21224436851d08e1135656d87ff204111c67c582a0822b11c431e8f61091207e46b58115025e3ea42ef8a230e7e1afc408862f09aa40a437589d305120aec82589a88c5f1cfc2448d6b0c5e1cac4d445df822a12240978fa91022177c2448d6b14063d847cc895a8bbf045450e88110e2e12240978fa903f211c481489d3057644fc670411588e218f408a8067144504563a189d30ece06742448d6b03f2280c7b086bf1322177c08a474389121d9c7d4819d1ad607e4501847120521afc54a862f0ede26a44118fb916ea01946a787431f351d9e24487b68e87028c1cf902912b632444d482831be6090c1838ed488e31aec50d847109121a4c6b589e51ec21d0c0c789770c323d8a3a1c4891ad63d847d493dc8b7b3fe43a182830e6645b45a784611ded0ed624490eb03390a761788766822b0aec244819d1f523b848918ce105e60bc44188ec114a903563db819c80eb3c5c4b7406d8d72000e03a8a370d7a0ed400186bf053a035442f85bd07c230fc03640d59726035403a922081ab0ed4485896309aa0a7403a8a371442276c35e863d10da27f450589c71b3e03543418115088634ac6c08b7f04073b04101490b853a01d451089db0d7a1afc4cc89fd0f6e03543418da512150a7603a86bd0d7e26641da886d13fa40a44b1808525be0a744bf82671e810a761da800300ea14549108a0b2052)) (q (ReplayFast.packedGroup 6 0x16345b986ef047e067450a867301962e9c08b82071fae2e041a585c7034e141c2d1801e822f034c50c80cb174e19cc3ad8b7317261ac43108116974f1d6c23b847d000e3d5c5d3830b040e4d1a5b1c0d314322d8c56f8a1296c71d6c0698a19087a278c5b9819d142a183c5a4c6c9022f067450a823f0da6224c5988b9a81a71d6c5b986ef047e067450a80d3134e12845a486d3112622445858adb16c6083c08b86b117b218b43d78f0914252d8e5b18b7297372f5c5084b49833a28545cd819d142a083c5c98b491747284c364873481a72dcc11f819d142a2bcc0694b95942218245094685833a285430b863f8d8e2842069c75b16e61bbc06986690e3a0bb44de82c70f5e1a140ce8a1516e608fc3698893161618fa3d7c20f05160d7a342c19d1736285231fc0d30cd226f4163819d142a2dcc377871d05da1d6c11f86d311322a4c08b89750c7e1a140bf8959051a0d8208bc28b022d1a160ce8a1516e608fc369889915262e343b4889315c61bbc06986690e36154c5ca875b04260c943d789e308fe18fc0bf85c70b92141c2618703140227cc54086848c7f3b5431f47af803a3c6c1928c151791034e115875b16e61bbc11f819d142a084c1928ba30da6224c44d8b0b165e1ebc5ec829312b226f45f4846508fe278c01480db12ea00745678bef0ca218c42ee8165193e034a5f7c6d311262c2c6a98e1b083e2eca5f4c19d142a2dcc11f8ba30da61bbc4498b0b11322a4c3ad83250d62495c3288d531c362fa450886210c7d2fa65988213024a175420f82c097b30adc7ab870108fa194492b47af96e61bbc10786cb0f5e2aca5e4c19d128628525d1c19d142a2e4c1078b9b92ea185c5594b9596e61bbc6e28a009727181c3ad819d142a1ac42188ddf1eae278c149861b0052036c4ba4adf8e9237f48308adf0cfa001a5b9c6c5142d2db60ce8a15047e1b5459486f9141e1a0c3ac4b63833a285411f897515f71b248f28a10847f2a8c11f86cb13e5045e3348116847f26f45518ab3154608fc57d824b033a28545b1895904e2097c4e889a7058e0bf43ad8b9a96c72a8c11f8afb033a28545b189a704b227440c382c727912d8e0608aa3047e2bec0d684890b22092c0ce8a1514022ee41cc89e306ee185436890d9263622642928b8d120a4f3257dc19d142a25d4139826f04ba25644e8863d134d08fe57d8a11047e067450a89750c2e015a57dc6c9154508fe551823f15671b24508423f9546092c0ce8a151566181c30a860913c6284c57d89a7236608fc8d64afb833a285412c825f13a2005c4ac4ab3833a28545078ab313e61b44720889295ef20841bf4ae994221c163828c1e95671b2c551c24b033a28544c7826504d2094c135897512b22a8c55986ef134e2744574831989960c6427ac4cb0c8213d218cc17b06312ba64d389d115d2283c0ce8a1513c6269c4e8860f0da2224456d89bd14022bdc50c8e4b169623ac5f28dca95ef0bf43a38b4f188a462a551c19d142a094c4d3826912ea09944e88ab315462ba650988d513792ace0ce8a1504d6256412989a704d225d413289d116260bf44de4aa7841e2d82551cbb91402067450a8253134e09a44ba826513a21be4507868321a61e3445488b70e0650cc15b8a19041e1d1c59c4a6f833a28544ba86cf04d22a8a36ec19d142a1b540ce8a1504ca2a8a367c19d0daa28520aac19d142a29bc35986a903da154c230800702c205547eb8673141e284c368861112ea083c4e88b99196232d44c786cf12b1055653786b30d5207b4230800702aa05842a986691432338415b86dd13a20aec551c6c9131d1b760ce8a150dba0d82537c19d17d22852177c2ef122129568868bc6921745744f948c78626242c189819d142a164449b873315461d1c50b90d313a20aec6138265118e3762485c8cb1216274249bd4491fb5242e0ce8a151732224c585872d0e72285c8698c2714b6231e6d686c7007522f6509819d142a286437c912511222b6c536884711262c2c86a889915262b8c119869f16c611262248b2c8d3f122448689110f06233c34f879d1502363c2108d71015d1fbe44c8a9318d91cd63048a1087af28c40058a1287ab28440058a2a862f1b5444886ed16362a04017422993361b1c4ff8965010a019451a89b30e2608a46148a0c845329b479f407d8ce601f20e2c9fd13f6309c4e6407d8d92488c8ba830d02a6057431285fb075e0ec48f586c704521aec012807d071e0f541eb81c5111602340df83cb008d01f68f586250bf6488c8ba815d02a60c3436383b1062e483c11486c10d76474c0128159075e0e7c03e807f0e6a06ec07a84d10fde265c4c6898b051e29f23f7c31700161fbc6338afa8e6b0c5c2f280c70ca21fbc7d989c684530c5c18685fb073e2a740058fab117a1cd47f689bb045226fc2aa89bc917b0c3418b928709723b2c9ad8f308fe73b548ba47b99daa168a11fc23f1b11037601280dd000e024407742f785ee1fc43f980c50f7248d2453cb29099e1ada437c65116be363c702899d012e06042838fff134d0bee02782fa90db45ec7eb48658ce601ba42fc6bd1346016445e48018dea47623b3c9ad0d922f0a3acc6ed10a622a46e385950dfe1c0c20e82c08eab34845d146eb9642348a374cd690ce62c44198845d23b91b9e44289fa8c6b4bc431a469f8d3e) (q (ReplayFast.packedGroup 6 0x2b6c36086c3142227cc53e839f03d6136485a89e289b312a450c8553000a37cc6a28a12899312a450c80cb13a20bc40ce8a1504b229c436744a981ca26f224fc9a7093e2802213c6cb131d0d3635585ad0d590c5614a88e5056905560aa834d062a26f21a6c15500c2190a190c6f316fd05560b082ed000a154c06589d1033a28547eb892f14320c8422e8155142207ac1a6897504de48bc7a9434d943200142a98785066222448538a1283d7067450a86170c1225d41988a1282ab032c4e886c120a22c7436e400588c205540f98161000a46fa0aac4a902aa25d40f580cb13a2067450a826f0cd2154c9c18975033a285430b834c83d7032c4e8819d142a09bc334855320a21c6c74188b70c2e2ca436e8a1082ab05544d385530cd2032c4e8819d142a2f4c1c0872082ab1c5c0aa907b0fbd05560d187a71da9045e14088e08197045c0ce8a150eb6032c32886870586285c0f58507084e171c791815516be2e5c5084427822e154c21384a989ee2862213c11701960b0c50b81eb0a0e1bbc11f8669033a28543df81551d050b0e34386890eb6198c5358af50a9206141b185c703e60584230800683d71bbc11f80cb0ca2067467d8a1482ab032c08b819d142a06140bf8b5f1daa2e52065c75b0196263c0ce8a150586278c1e6897504d212a428384270d0a27cc5dc8155270a13245424155833a28540f58a17022e0b0c4f183cd12ea109c3088a130ce6286430b8a110952141c377847f0eb619a42a9871b15ba0552213c4a90a0e07ac50b82c313c60f3423f875b0196263c26c889316162cdc34685b5084e44d450c820d1b1e1acc31b803a8d1b07ac50b86ef033a2854065898f0586278c1e6897504d211fc08b8669270e13442a685531d0628622dac9f3033a28544ba8269148e256226cc19d142a032c4c782c313c60f344ba82690da512a60ce8a150196263c16189e3079a25d413484a90da60b0c4f1847f0eb6409c08b84d9084e2dbc7e1817f0fbd13664ac819d142a27cc4498b3701961a344c744a98586278c23f875b204e25640f58a170dde0f344ba81170cd2032c4c7819d142a184450986731daa28640bf85c71abe21d20f5c75b03d6067450a80cb131e0b0c4f183cd12ea09a423f875b1b72083435986070c5612a450942c3833a285426c8a110c2a16d450b86fb058625d4353854313e62adc54c8c948d4f13642da8a170eb607aa161c4d90b6a285c50886a714261d6c0f580cb131e067450a85070a860b0c4f9895906ee2e1a37dc75b0196263c0ce8a1504a609a413589a712ea2564589818705862e4481e869e8d4f045c065898f033a285476a86a704a609a413589a712ea25641838b128d4f045c33990ef09b216d450b8a110eb6032c4c786a703d707ac38a46a7833a285430a85431e6e27ca350c03d11251a7e3ad8803185d16d60ce8ae9142913663ad8117033a285426c86070c36183c4ba8a13041e3b54359811d1379136626c85af8d82285a2d1c20f167d13663ad81170cd2067450a80cb131e08fc37785a3142619cc31080d1143205fc74186d30aa6224c4488b0b15b626f408e85c70a0e354c67e8657057e13622d1c23f033a2854254c6d30952045a2c6c47f0c6e1aa22a5ca8111220d1656d8b75235e24146c08910822f045c1a282ad13790d161a2847d22ee26f21a2c2b70a9619441a28a1116be0b2c4de4345868a285c11f875b033a28542c68975041e1ac43038c048b1b0d1450b86ef033a285430b91008a970adc1a28a170dde08fc3ad819d142a032c4c785910d52181c3698b0f113226f45499177082228042a58a1118ce42ac46884911241152e30386370c42278c5a88a12868b0d141a6c6c114210d1608b82ff0eb607ac1a683450b5e1a841b1434d83d61d6c08b819d142a116438a865114d606141b083630496083c7d6897485ff1d6c17f8af50a8e11f433185c706ae1aba17fc75b05fe0d1453586a11c390d1623e875b223630bc353923085ff1d6c22c87151e4629aa16fc23f0d9d07ae16689bc822f067450a80cb131e045c551825304d209ac50b89a712ea25640f58b9085871d4c2a185491b72151c16f854a83d71d4c107847724ae0b0c1ce411785fe1d6c08b81eb224a2864367819d142a285c17680cb131e16444488adb14da26f438f8b2505fa154c4d38ff5111e29dc47b81870b8e0d342e484c7149507ae08b8a1903d60bb40ce8a150ea60bfc92b86b108b219743318a6b0c0e43bc5088af51e46154c1a286d312ea22443168adb24de284a17fc477137a08ce17f8efa83d708cc0f58477000e0c044de434d833a285438f85530b8e44d436a89f3112622445718b0b14da43544478ff50d3d0d160ce8a150196263c30b834d142e116438a865118063d4a119c23303d63f5c50c8553041e25d417680cb131e067450a834514220d3450b86c3177243bc53a434d8dde2c743eb434594321b04892871f15ba29ba119c20f12ea08341a58345069a067450a80cb131e17242e385b50a0e44d450b89f3022e286473e88931616363c4de86510df60bf43548a11134e188445e40d3912229b411989a681971d6c5b986ef047e067450a80d3143216344d38b6312ea032c50986110da6224c44c889116162a4c53681170efa3f5c33d820717b20a4c119cc9f0465045e18189bc81972d8c3ad80d31432) (ReplayFast.packedGroup 6 0x16400689cd0b7a019440a8bb9009a1bc41158683028e228c38182b70eae0a62006c00d0d72000c02c8f2b10221aec223800300ca01646cf897105760c9414380e713be186401d8db4850f1a0c1308288836b06d4843400d8d720a1c7548d9f00060164064800d088e01947898683139a204415d8e1719c1003635f898b07c20032162c05900d906762e9924081970f244e240b180ca28d2026c0b121de001602689d1033a28540028a0f0656263c4de80b1058a285c50086c313e60cec50880cb11222dd453688991526224c57186b5118e269c7d88583142632240f5438b8b2a44f488688ce86770b142d7432b858a2dca16fc90521310b1637780b081a7165425b843f044502c605880d3131d08fe1328c270daa148c290889115b6241422a8586824311ac2ca913d0a59032e0ce8a15009a2e644e840b1833a285402689d1016225641388c09009a27440028a0f016225640b8819d142a09c40658adb08aa048450b86d51126226c5948b0b10aa2cf4486823f1b8e3bd4467412195b604841768bce82430014507804d13a2032c22a80b112b21c7c38e8b25058a048450b42c5809a27440028a0f02e2067450a827101961b543b0889b10aa08fe49a8bff0dad048602689d1000a283c0b8819d142a09c410986f90daa226c44e8b2f10aa1db419d8337089a1f143f2881d058a00c409081250b3a351c23540b1816222a459482df16e502c63658213000a1b2450886c5142e1a0c05887028197034c4c78ab3065627cc50c819d142a01344e8823f0c12284c065849e866705ac39f423f86561e92058c00513e63ea4060823f033a28540028a0f009a274436a889316161bfc15e865912121e5457186f9011202c20dbce8f06fe008419981b68657034c2134329a4060dea0aac32b1d7d034e0698a17009a27440ce8a1504ca067450a8a010d86242a069c04d13a206741948a1480ef1be40ce8a15000a01344e88683184d013603b8a13095201341c58a18809b0014507819d02aa285c50a823f00ee284c36a88931616034c4c786ef1c7e07bc01988210f021f2448289bd113621544488b7515b622643b4832503f6161c02685651c6e051438f89a70b36052446a846b12ea186c0db83c5097e28022c3c5490ac624422a4c89311222c2c56d877b0e3512a600280771426161c51e89bc8357083c3168dd482ab055403b8a13000a161c39e81ab05da2c420d5c19d142a034c4c7800500ee284c0aa85870196269c1298fd882ab01dc509819d142a034c4c784c914322804254815504d225d40d18549116e2ca43688607218e06ac5c88a1122ae307c4f1454980ee284c46a8e4d000a283c5a582ed218d05560aa819d142a01dc5098a01099243bc8ae44a9833a2854069898f134e094c36a889114da335c25444f7805a166a264c73d1f2e212203bc19d142a034c4c789bd00ee0bb418182fd1432269c1298c2d0da901de03b8a17095335cc4de407780ee27cc0ce8a15047e1b544498b310d8e28443048bd680ef1be4869819d142a08fc03b86d481a71b1427b84a9000a084c1928a1701a6032c50c8e4b0a91034e27b84c9033a285450b823f01a61b522a4c6cb16d913de5a48b7289b3148432b8d528993067450a813f13c6185455944a9833a2e8c50a43cf925a1c6a11ec15b1bd1032e4de8a3d033a285406589d1047a263c50b8329857608fc6dd423d937a0c4c8d98975033a28540658a17047e2bea065c0cb03d71ce458840cb862626f2002c1eb0dde08fc065819d142a00144e886d5112622445858adb140212a450c880d09ed07ae26489a7142e1d3c8318a19047a1bcc0f5423d8196067450a84d913a107ae00286cf00ef224c03b8cec82ab1b0c4f9414394aa1c02002c9bd000a039450c400593e6001431f4141874a04164869001079d00160ce8a15000a278c2e68615020a1bb40a0410593e61b0c50b400593e6001406589d1033a28543638105142e08fc3778ca517ce296c2134141847e067450a85910da6224c5988b0b033a28545088143054231245e3841f0ba9024e23f87450f8100e612c8038800b067450a81eb047e1b5406589d10aa600142548a1903d61bbc0a08329142618ac23f819d0f2628040aa889311222c2c56d8b7f101a269c27b89f309863c746f9845d1faa001c124824317da056c11e809101260a9a27bc23f033a2854500807721ae0c5a194c1eb019627442548a190aa64f8411f819d142a1b4c36e8734828307ac11f819d142a28044f186d511322a4c27b80cb13a212a450c81eb033a285411f89e30daa224c5858549131e2eec2a986ef11222b6c5bf89a7000a16b419489750eee05022d6c4a91432154c06589d1033a28540f586ef047e280436a889115b62dfc2a4898f11262c2c5dd871b101a2dd4002866f0f121e6c768839f06aa050a2a4c4a91432154c06589d1033a28540f586ef047e28044f186d511222b6c5bf89a711322a4c4498b3102aa00142a491b312ea186c194895904f6238422e835517350ca60ce8a150c3612a450c8553019627440f586ef047e280436a889115b61c6c406871f11322e343b48893161600142c8801d1dc60f3c1cf8355036e28441948c488a93278c0ce8a1509ef4f7c50941eb819627440ce8a15142e07ac26cc2650d8a263a0f5c4c9134e285c0ce8a15140200142a986cf1122)))) (q (q (ReplayFast.packedGroup 6 0x2d4445814f02c501c60128641038e0fec02f839f193a3c1201fc64111fe00941b7847f0b7e1d3c3468006800b1964728864111fe009489d824b00e2001401f836f08fe16fc3a789130d1b117c22e86a91cf6518426fcbbf0b8100fe4c3824b0cb23944038913b000a00fc9a089911cae263426f8e6705cd137e3638889131500fe32088ff004a1ce401f87f708af1ccca184005930e3944012864109a2132c4c8898d1316115c4cd800b000a1b042848ad305cd115e4c684cb1316120c268828f197d01c603889870d1244ec32c84df0d1a4d02038c0710cb2115c26f92c088af26344c38271129644ec7288659009a2b0422b899b09bf006c4c241798c8223fc3a2817888af34ac2b488b719022de44c4802509a2201c7154071930e1a24138894b22763944125800b26824b044c6868d00e2349c4c4407180e200942df847f09a2408c1fe857908ae117c1b8946121fa13fc2e18127008e0e3c01d84df13251a364c6899128660c9c45b898b16521b1c17346899332111c13289da8d0f0b144d885a70dfd1a165e186d50ece097c4af400380063b32341c0030dcd071600181c48cb3000c8e9464580062bb2321c003163118fe0018b348c53000c46f45c58006171206cc00301b117f60018e848af7000c2bd45d580061a6a1f4c00307d116f600192748b6b000c9d845b18006451a038c00300e116be001917e8b5b000c9504583800649ea28ac00326f9142e0018a4089eb000c8f140558006015226ec0031e31136e0018ec689af000c26b42a780060a9a25cc00312f912a60018a1e893f000c4ec44798006136a152c0030549113600189ae888f000c5194441800627aa21fc0031411109e00184dc87df000c52c43e1800627ea1e4c003132d0f1600189608783000c516433b8006289a195c0030c8905ae241851d0e06336c45488a302e205ac5bc8adb163612ec5bf894085f72664286899085cf1b5462a826513250a6615e816f19b5045608a85fa851338144df4257996a26ac62a89ac847b18541bb8d3a838f190497f41bf8c82009426890228377000c8c289af04ae27620d4c003141220944f541478006271400dc14703760c4c0058005058a0924121824b0352068c0d282b501f2006c0728673119646642a99449000e2eac75986d50c0e224c44c8891161620ec3b48b75037e1b2c0738a291332282c510897f13b627b48fe87d107822342073c03b01cd06fe00582c50d06007c144401b80060c4c0d481bb24ea28cc15a80f9058a000c005800501ca19cc50f8e49233238142a988a314121ffc00d41a9838e0c4c12481bf0351071e189824903e20cac8cc41bf862606ec12182791c1a09249fb81bf038e039414c9449126e08f42c4429980063834072831304860a1413c82490346092c0dd822b0016001416291990cf2001c09e82990076039c4548b290daa49ec173429994520a6451742e78006002c0028717058a28cc93a8a2d13b2287c72489610e0205c445582e70c3e37d417d431588f20fda0ddc1bb196508f622986ac83770c4c15a8147047a06ec072831304920c540f88c3d23310c560d4867306aa18848cc845d2892454a0ddc12b16be039407c82b70626090c12482c5038e06ec2f283710d8e002c00287171f5234f438188a9114636343ff84931caa13ba11ec313056a0c548cc823d0657039461e42898016001416289fd0d063ce211ec313028e0c548cc823d000e117422982ad02560d545af8288828f0c4c0a34315847a0c4c18a8147856a002c0a3431586261104124423d8626002c02f8315047a51248cc423d8ce608f2127c5e50d92391211ec05f047a350c1898243049201740d48747050a093a162d0d30016496214cc0030cd228cc121824b17a90a2612182490352071c0df86ac850f28848e89186849f000c519896313b609c4505800b000a121c5f18a2123a247e436a8cb11122226c287850b16ea21546db87d10b360e7c1278a2f17fa0b7a127c6730661072633d800682f300943208285001611fc2688fd706de17242e083fd026610cc27a854e81eb000c30389d90c2225b447f802505da1344265890f136a0c4c4ee847513a6167c4e789cd0c0e03d41cf85e907ee1c841b888b71b1a1b0499d40f593ba44446b3406d80da01de18889b480db0a141214009804a1b1c47f86c900da01dc78280f501e605e40044077816a243c6eb92e680db23fc012888b121e0fbc78240598daa02c2007c8e30e29000e00183c8801b002c00240038d72000c02c800d0d7a27c2006c6b9000601640e4800d0d7a25c2006c6b900060164007800d0bf9019645b848118b50036408800d10be093c35c800300b2019488386bd1b3e2ee403b8ced173a1f644ef90290b610196032806c8393019403686bd058a0322036c1c900d9019635c82870b9a000c01d86bd1b3e2ee4006885f0512019409488108513000c6cf8bb9220e12e43419056850f01b402c8f2a80cf315c501400f8d7a0b14036800f0c52019a007c00d10be003c4e6806505e2367c35f86bb131600ec15d88152991003e6cf804d220e003442f89f1001e14548148e5514be2b32007c9df1b3e2ee40648971220e1aec4fb861918f2003c0364283939a14244e941478e1204ac65940e79c0a1c044c882bb13a5003635e8d9f0d72000c02c800d139a0a0c6cf86b90006) (ReplayFast.packedGroup 6 0xd2e8ae898c863f1b442898a4c8617191c1e486d506161ba43a3834b0792092c3898645041e00943208ba51af243b463581e106bd0c2e37486370c8e0d2c1e4830b0daa1c4c322831f041e19ec039431f8c6e1d1c1a5824b0c8a083c5558ba50862197463580fe86171ba431b87470c8e0c2c1e48673017a31ac36a831f0e611ba63a3864706960c2c1e489891a0e1b544ca88650c890e5e895800c86970c2c1e486470da21b54303831f072d0c2e3a4830b15523f5a185c30b0e921ccc4c2430b8e920f2418583410dd20d2c4b3843d131218543078993132a19cc57e434b87920c2c1a086e90e92186c3088989132a11fc1688fd723690d063898a8f0c890c2e1e483410e261ba4303830b1fae31ac1868749079219e423b86b10d520d2c107820d0b8e259c5df861b0c2226243f9899486830c2c7eb8c6b0e920f240c38737131211dc2e38341073a19144b3861b0dd11cde23984d1213d1ba632386d30791191e4498557801a3f2c4c6431f8792001461e824b0e8e0c7c3898645041e227c323431f8612299c18487470cf21cb210dc679166503d6109845680a301443dc40dd8c56086a03bcd290762009423f8f1d041603740f186ad012203bc76a4009939e001432c8e5100ee275c4c3826b12a2155c125831f139619040128d2909a211fc1fe902308be0eb46e8800928c20dc40bc89dd0dd203d40eb89cd16d61cda07ac4d1004a0ff40eb8761139a011c77f838f01e91ba64a8847f09a2009432083fd0ad21d8402386e9071e18244ea4761830614d42e146e992a2155c56c86d0863f00144c3826b00ee275c72889510aae379a154c533000e11dc2e3818314d61c54280824305520c7a2abc39f1a52155c4e742998a460a621acc55f06b118ce2428c988b1f1ce437444e38dee138a2a7d2230c651386270858e8a0713842a7404d8a06013227ec4fd00991406280804c813f027c026440d881a0132081c10300990426084804c8a7314e4026440b881601322bec57d009915e62bc804c8a6b14d402645338a660132298c531009914be297804c8813102402647578df20b1471f4755885e2bc23a5c5cd0fa51bbe3768a7280cb1bbc032423f8dde08fa3a0c6f514f517be37985ee89031bb4240473f8de23ca20fed20f03f913ee27084fa83131bd40c444d98dde13620e2c2c503891cf6184875483af132c0eb47358eb62c8a262c62b098912f62e684bc8e43469422346238c460f82384d2ed088d1bee8238446883310645d644e3890a138a373c273175d133630d8ace849b3c341264399899a0fca011c6f5004509ee13d83988c671ddc8f742db87be0b6a00cc63300311b7637a874a8a77134429d46d7a4c610fa367c6d1088d1afe93080b083830c1448f407d838201f208bcb91022d055e31581568d7b18cc3a0443d8e8e10f235dc27726711ae633a8abe8d4f00d48ca46258c4a46a200ac7530029070631981c08d371bdc6fa468d8c765162338c28b173d064631281908b7f131c438456f8a122a1a29fc64111fd07fe02281fe88c70eec23145058e72418a0f3c1e70951128e251843e89ff44ec1e04457a4ca032a1a1d2e1088109f629f833a848f4b741f0423ba55a032a0ead29f016106369a080b082631eac22341279bf202c2088c1530685040611d84b880170094268836f001501de12586591ca2261c1358951214a1964728806d9daa2302005c1a3004a16fa002c6591ca20014132800b13ae068c135895111823b5403b8fc48017001413289cf000a09944e9806d1396183c368889116ea226454987e916e2002c02686710add002e080800504ca274c03689cb0c1e1b444488b7515b609ac32c822b1b961fa45fe804d0d6a002c9a08b471281040600282650b3d01c627f804c80db39443208e510cb20014132826b12a2092c080819f00e201b207ac837184a2752036c06d000a394432c847504ca09ac4a889cf004a092c02f8f0509962734241859f01ea224c4488ae316ea3bfc4da839f07ee0dc424b807f01da06340938131056503d60128f0518aa1b444ea80f5048501b60808e510cb2067c69a8e510cb20014132826b00da2542080c00504ca394432c826b12a2092c47f8111048e040403b80068203092c32c8e51000a099413589510222091c01281d50b3e273c02f84751e0a132c13e80f50da22734241889311222b8c5ba84b7073e0fdc1b88387071e321424b8047050601fc080804c84fb0014132826b12a2092c72880252259044647f80718bce028c05a8fc108ea01c441b889b022231544ea4111804a4b9c1d6811080e3167c4e78ea700e2132c4e640059ca21964125898704e2252c4c6845704fa14144c48025000a16fe3198d112826365a282c98d08ae26444c38e510cb2092c147827d0a0a26542df8891183e264c76a87768b7f394432c824b15b62dd42df84bb014634422dfce510cb2092c35a8ac100164d047c3871e8a0b341c6e5889101462b6c5ba824717fa0bb435a8ac116963fda22bce510cb2068c89d845707230e444c444578cb239440d1898704e200144a5427d8cb20994138894b016a092c12382650cb20c444c241638a0a01320a7c60f1a0e0e944488b7514c23b44338827c807f1ce422b40098c8223fc012803f13a600244e787f70b3e275462a889111362dd442a807108ca11d42cd800702ca)) (q (ReplayFast.packedGroup 6 0xa9407185c68b471d6c2d142a5840e07c435740e388fa2d6435780e3217905a643286c902d105d6298853517a20a920b4c83d034e032c0ba88650d82111c3ad800d0162222c226865110fa05a4298853522ee011c10682a50c0e188431c83c1102a1f72152c75b1af61acc119923082d311341e48175001a02c441e81a701962194360844711161bcc40183e10ca222f417682a5117e0f142ea816891971d6c2be817f0b8922fe3ad800d01621bcc0c388c71196001c2be88bf0b8e11f48bb48cb8b5211040c3875b040e3dfc23e8f3d16b24be4314860707824dbc21f48c788ee15e42e342a582ea0034058844d117a0bd417683c9107a069c06588650d82111c3ad8651056e0afc593890d08760a940c385dd000e22fe08482ae854b1d6c45f800710e205fc1528360917f0034103835f054a24ec3f448bd8ca2069c065883d10ca05d4360844710fa113400680b11116321a43ec3c90eb6113432282510c72083c1e28d7b04662a3a432c83d02ea032c0d386510b7a14cc3c9483d82ea003422681a70ca2127c2d6883d0792196443285bd0a661d3c38a82b7176e3f4c3e54865889a20f40ba800d016245841e4829d853a127a41ec6c50fbf1b242de41758fbe127c0658175088e200c1f084850dee11340d380e50d8a02c41e48ced0fb21eea3fec2011f091f7e0658175088e200c1f084850dee11340d38651059a1d4c3628715079236e47f8820d01622fd43e587df030e1ff23efc5dd06c618c41768669222a18062b4843e885b1d4c16687151b72083488d86b31af604742dc83b58bba001a0bac80307c212140d386510076217c0588865097221f43ad83b502ea06140bf80d1078243cc4338c11165a184c1cf844108fe1acc1cc820d28a505d640183e1090a1bdc67681a7117a21f440180cb07c2121401d885f0162219459383b50ca2222c0ba80d1027a1ef4418842d088210fc2428c5c885b21f40d3880301960f84242803b10be02c443284b9117a0ed4328888b02ea179c46b883d0eea1d6c32983bb08fe1f7c30e86b303ee4eac1f08513089a457c646843e82eb113424280b109720ed43ad83c1085a43cc8bb88670bba3044596861308821f7c2c6868108c24e1c1e2843f0ad205d21dac3b50c0110b623e83c10eb612e424286f70d661aa4103907b000e118422f842d073211043098b02917b00ec432880307c2194c24286f70d92457c32282bf010e41f2445c1a70eb600ec32886690006188406886ab0d5204f4106847d125a011c0898b2690fb219425c885f0162194c226849f128a457a432c865087d21c631c875b041e05fc5ac8eda90cb00ec42f80b110060f8437b844d034e15a443288710d920f22438c5690a2612140948c8d222a127c1e2886d85da2a3a432c80307c2144c24286f70c92462242fc0cb01ca069a424cbf10791210612883c4904b08cc065481585da0d8c1af81870549074e3ad839d0c72083c555802915fe07c40e94811a2ee032a403c6211559200e36387f78d8616f2287c59d0b36143c5f047bf859a032a113c6430351069e11380b1001a1bdc0d3833b09521b04223850d087e190c2438bf5110e228c4208cfd09de032c15b80f90565018e03182270162003437b81a709520f842848485078210fc32185b127ba214c4138c83074a0e9c20c4063844e02c400686f7034e0cec25486c922c6457c28686210ce6018c3a385830a16339a32dc2ed05a6032a113c1a722be069c3df8226883b382c67e422787c21bcc254843f0c86120c20e82271046213ca28865b190a1fdc73b85951d862ae41de88268cb7147432d47fda8860f123fbc4a9087e39dc5a547f391462b6c62d843e8fd318e457f86ab03e60ab23f2c3e1087e190c44447df8d9219123e9c6c106751f4620887fc8f7f069c3dcc6c706751ede00e837e8f5724e449f4421958a2ff220ec41d084610845aa88dc8f4b1ce401f89371a01196e019887d0cb51cb623585948c03181c31086008cef0ffc27e460198220f020d3c72d034e1756241843e86271d44107853d15fd069e18981a7016212a41e08cbf0ac615942af86f319da219c3c4880f165a304430583a8834f032c2e6872d062602c437985bd0caa12a4328843f0c86120c413878d17ea0e7c42988b71046069c24f880d1d6e2cec38d41a78b9a1d4436287930792141c6428bf10baa0f143158df30d72131430086770032069a3cdc49f07921bcc38e8b250f3619a419988cf0a1639a23cdc6f308aa24b438e47938ea24ac21e1c751059a1e147c187150cea0f0a3c2c751152d1df613383c48ecf028c75d843e8e930f0400188bf28651cde04f82b48e63121c21f472d8b9a114c2de450b8792142c26e88c109710c4e2e685bd0626114e36183e0862717342de83130e6210fa189c643087e12a40068509090a1bdc39c86510e5a1b141e4845307821edc226831301951cc639884a9001a142424386f70e6e173c9ee47378ce60f044338c3088a712a400685090e7235a40f58673187a058400386b908a61104354908d0c5a12e21cbc03b072e1b14505439780760e5c3628a28872f00ec1cb8609271d0e5e1cb86d08e633f2c006472f8e8a2e02336c73b0cd91c861d983548dd31c844b1467b8616264407289848cdb21b43974557890e447c36a430b86160f242c880050aae308a323c66d15a1) (q (ReplayFast.packedGroup 6 0x3f436485e505ca154400d80b1032e017c18882b5087e07d408441978c423b541aa911911a63cea07ec1230b7a05a40f080fd1daa2304364819681fb05a405381230b7a078436480fc83eb144c0fa40fd80be0b9417585b501f90a963108ed511820d5488c88d3245a0ecc6d841a5800e3b54779412388a617540208651034e1d3c38a812305aa032a091c6510082069c3a787150246057e23e8151a2e6032a091c6510082069c3a7816902461abc3598ed50bea3e842e381610f4d048e32881a7014e1d3c020871501c605a40918205000e05440b0815f17d905462e3815102a62fb2091c651034e029c3a780410e2a038c0b4850509724ad410886210c5601748e081a50676110432a81130df21644270908d0026048c29541138b8e17048d880eb2145038e03084770cea1abc35481dd0c5a0842020c1a701c614cc2a183e1008202c42838601090a0a92071c1a701c611dc05381690ca216f408981db80c2017c33a862122ea0d543bb86ad076608440ed85e50d8e2ac2089c041014e16f405880e3034e0f0400183390b6616ec16e8351022614ba1a8c0a701c601041e080b1088e195c379843b093e0f841828c07014e127c071843b008202c4223865707820f841828d8d0a0e000c2de81a70b221b2422380b1093e0f242c185fd1d1a0bcc2ba890d1dfa2c9a16ec3c1008202c400184470cae029c2de81a701c611dc21d8507093e05a42c886c70c6e0f8406583051b1a0b7436483c90b0617f474682ed05e622041a885750faa2fc41e243518876018432894b70aea24343568483164e117c043849907e50b761f082dd01610ce62238657016211dc21d8507093e194436383e101960c145bc8869087e0ce422086370b1a35ec22f83510f6a1b242c143518c6e0bfc1b681dd07320acc1c3809e86731fec5b890e50972181ca5082fe860b22a445b87aa85bb12148894113888210fc2438d2b0ad21082020c1a701c611dc03080a702d2194400687450a0a19e42de8b810d5218e434886c70081038e0d3811301c507d637b83e1014e127c0b48305088d038e0d380e30aa6141c0b482dd001a14cc17f81f501610b761f0843f0906154c42f82a50161038e0d380e301621d141a8816880830114020850281c7038c16e86c1088e0b142e6843f07c2141c053849f02d2069c182853105fe0ce47dd915e867305a4053849f058a111c18281f50ae215cc4548d8d0196243414a8b2720123bf41e441f58e2e032c2da82b50212001c1008295056e17f433481f500050c162418569019616d418282bd164e17bc1c988b4860b15a43da8cfd23ae228a16ec0e307c210fc241850702d2069c2de85050a6602c42b482a58dee1e3441f84ef09da03e4324911505da0a9210dc2950195038e08981a6814f069c05383e101c6044e2a186c70b79038e05383e1060a069c3ad8f251005029e18281a70eb605a407180a70226171c23b8b9106c20a044014113834e029c0c38802814f038c0d3875b02d2029c2998db90dee12141068113030e0f141f3835f049609dc7fe83c88227069c0538db9041a05a4071875b07ce0d8a053c50701c6069c3ad81690ca20b142de80a705ba188440380d1172202c40bf836306c20834140827705fe0f141e4843f0ad22fc441180cb0ffe407c79c40a78b7a0b140718305034e05a432880a708820f04283843f0436044c303863909720ce4334868f0ff6219c571835707cf0bf406543578eb62c241af83c504ee212219cc75b16663cd4058883505ff14c429a804684371d6c23e84770b722e4456a83630972083434a8613008e2ccc29a88350161044e1e0843f09061d6c35986a9041e19a4a0c84b8814f0f042de8305034e1d6c0b4865108fe18dc2c686b3040e10fc05383510d01029e9c383c50cd219441e6847f088e0b14283821b08be02c41cc845906e2044c29a8c85164e15a441187a916ea1ffc0538f8082730fec22f902282230f34014941315fd038e2448305034e1d6c32880e308ee04e42c085150b8e16f49c3811106ae2bd45ad82ff07ce116c21c41398ca2069c18280e302d2086c058843f02720b741e0800308b20ce486085bc88b311dc3ad8d7b0d52083c106845f0972011c29884330ad20e64a4484408673181c31b844110fe14c440842dd834e11dc3ad86510cea116435486210b79038e16e83e101c6032a164c17f1da9038e18281a70eb645dc16485410672038a16ec169060a069c3ad82dd06a31ccc06542dd86a20f2416e87de8b031d6c2e3851506ae34b21a8c0b1087e0adc1828169034e032c8bb82cd0b7a111c2d1888b09720d441e280e3010a099c2838b6686a311f43ad8117030e2e841e085c70882184c43f8530860b069c0b48651060a16f43df875b0e2a36e42d285a108b208342308b9106c50c163608169028e111c1a886070c6e18841e085810162222c22081a702d20c141038b0900ba01842a9843f09c2332c1f0852f1005160622081a71fae02c421f8581000e20d42bc4581906a15f21a8c1690ca2069c3ad87dd17220d442c08007040e2c2435985a11007038c06547dd88ee1184354458187821d6c2c0857d20f602c421f8aab0b1a12e422083538c2620d21a8c0d1153a056c152c2b50195038e0d381690ca20bf43c985bd055a1e4c00d82fd22ee0ad4416847d0eb6090c124835106a6) (ReplayFast.packedGroup 6 0x141c15b824702760d7419191a7020507a65a582ed130a45dc1ae41cd858a092c1e4844704a20f140c081c9039a0bb4408835c839b1644321843f0e3e532445a82b7042a2c2c53f80cb1b1e0f840818507027507261ee843e832f092c33d874704a603fc18180ca80d31964322824b089a1c4c0f4820f0c7201a44d98747113e04f432e865f043603fa09ec747041e406c6bd81c880d319140f48983046e26c40f88591032e19a412089ad039a0aa409e86c706aa1dec1cf88a916f201a2120c66b032d07360e6864503d218e432c820f032e19a41524197839a065c1a1844d03e208dc4d8864503d218e432c820f049609a412082ed171e22dc5948d07133a26b411983011daa0a9635684510a9d09a60e68197068611340f88591046e26c432281e90c721964107871302ca05ec1348b8f116e22ec59488551a0e26b476a86ad1bc21e3a134c44d0e2619640bd8165032e0d0c0f8823713620b144c1826b064a191415282a904d226b2154c93b000d0a960e681f10b2208dc4d8864503d218e432c820f054a26b433a86ad094637842328a9a854b065c1a1844d03e208dc4d882c5130609ac32c832504d3341c449889111362c2c56d88550eae1c6c0a682f6848316444d8820f06ba378415b859119c21b1c2d341cd89461964226871303d208dc0f8824111462b6c5af8181058a1914107824b1696073468942418ca216444d8886f0d0d073632c81cd03d107c6226864503d219641078713049626a45b085a303e108de36081e883eb15e427e41e983d2191432c824b041e07d44d9874706be086e181899c8423224456d85590a1a229a0fac27d089a065c1a18713049607a432c8645041e307c44981f5188226c4598819706862df422641f584fa11340cb83430e26092c0f486590c8a083c5b089a9183e226c42a889115b6224c5858ae30a0e08440b285970b3a1564232821b201a07d210dc659089a1c4c0c085070c8a083c0cb834305da0d3c10d8a6b0a724a4c123866915121c7210dc2c513621c746748d8e842309f422681970686092c0f486590c8a083c60f889316160d9c3a881f5858a0a844d841e983d209f20f8d177133907b63ad8af505c20b3453590c108fa4b2c8e08f8d0d3d07a632c81e913620adc0cb8343089a185454841e9859a26720f0c50709f9065e22687130c8a009432c824b041e19040de81d9032e07845af85e1030207a41c484d3277e1a74809801883d311343898645032e092c32c81e1039b07345af41e18d1a070c32081bd041e1ab423a847b0032011c9df818106ba0736165899c832f1964322844d0e26070c1258641004a083c0ec827d21da452ca588196838706f4320820f03e201cc33a8018832f065c012864128c211d400c89ad089a26c401d8d4a834f1904107806108ea08dc0394197837a083c1928eef201a0d9c0dc93bf02f63b520b4c7130c8a19641a093871a52302c0de415f820601320a8c4870dea34ac6c090031d823082095c21304d2040207ec2c5161603d437f899881d710fc135895681c308cc15740458a6613f2008c0e101d6217c058843f090601140088553008332fc1e04011808a069c05380e10d82127c02087450d8e0f841628447016210fc32b83c100220e9c2d8830480230f0416284470cae10fc0588b2d152621a445c8011060901060228651034e05a4053804101c21b042238657019603f421f86c1088e0f0400d80b1000604ac22081510ad234ac45b8b79243603aa0a8c6c70a02040c27e8441074a0e540a886070c26179425c8193008e102c0894151981a20e2095c0b100061b1c23f86370b1a0f842e385c10d6641ec26881ed26fe001c22d80710d92160c09140fd887e1b041e080cb003602c400180fd074a110423f858d0b8e170483d84d1236103f606582b7087e111c162849f01fa181c36383e1024613f4280812b0226102c1b59457008d048e28987b48227027c28040fd8bd62a4c43488b900220c14075c6c707c1038602283c10082029c0b481a70ca216f419d85050e9e1c54058800301fa018436183e101c215e423087dd024610fc303887f0881038623b806100be1414058874f0b8e17048d880e101d61344154843f0882182c43f40fd8b7a1b140228651034e029c2de874f00821c5407e81690a0a1a04089812388fe1abc35481dd0c820842089c04502d2069c2de850501fa1a04003865100821d3c38a80a70246044c0a8847d05c61aa418881cd03860902089c651034e01142de80410e9e1c540b4850501fa1a040af86ae81fb01140b481a70b7a141405880030ca201043a7871506760f0405387f701be048c0cf865101be11043a780fd07c2017438a80cb22e616d423e81130aa6332c21f41238e9e0cac03a815081bf1d3c23f91c102460fd435781f101bd048e3a7847f238208140f480df88fe1d3c362824904820a9c06f901681fb183430584b9088208141fa40458ca2069c0b480a7024616f43108045032e03f402f821a832f3b544609119000e11dc7f186ac808b048c2de8621014e05a432885e50d8e07840cb80450549078609185bd0ca218842f28169034e017c43d81f523c2078405841f5824619cc05886510b7a18842f2805f10f60786065805f024616f436383e101fa111c0208e2f09fa07d421f40fd824616f43108447014e05a432886c707c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x421486241c98de6029c254843f041e0f24192862d0f0a1ab4223846514c60f843dc843f0de612a4032864308822de442e81c906ea082425f83bf0ba5082611680ab1696532445d82bf10aa13da0f6c0c50cb2092c3228197154e061c0d4800d151e07b40e5c8110eb614c48ff88c7046506a63228659041e03140168197049606a422387510372072c0c38aa7151e2bd420b81ec8397031437b81cb044e0f020e5c0c50cb2191401681a9088e0f0c06541a9818a032c32c8645032e00b403486f10396075421f8487041e0304192824b0f1a06a41e0862d04122a3c39a8232841322dc21f85690de212a42868e370d6d06a606283c900d210fc24386f10f1a19643228197005a072c0ea81a9079a019425441a9887e15a40d441cb841e1d1c44f813d0c8218b41e08227039616bc54741e3860235b20b4c1ed151d031e55d8630818b01a4129898502d2031415b8645032e196410780c7046635b476a81819fc2001a063c64502d218b432c820f00d2094c104828f131a264433d899b0302266406282b7005a0c9412586750d5a1194063835d02ca166c42988511b1a2ca458581ef05821b447f3825103c5031e0348253018d091e3168d7a8483154c27e4209849619643228197018a0adc55341a78032017c0d341818cb2191406282b700d2094c125820882d301a41298995018a0adc01681970c8a1964125820f02d2181c3078609068609f401281c30d1a01cc60d86ad0302225a0b4c06904a619ec4ca92c1199d031603482530cf6266c0b492a3018a09f403482530c8a19640168169048219a43c28a911331031636380c4848305a433480c50d8e078e303806904a600b40cb86450cb209f430a8609041e1ab41a1899508ea00620b4c0c503c60904363827d0c2a05a41a1424183c6031403482530cf6266c12082c5048e1c6c45b8b290d8e09a2026c5011d320132134c06904a6065c322865904fa185462a8343132a009426581570031091e0348253051d090636180c483c703140f186590da2224456d806904a619ec4cd86c3058a1c74176834083c70314034825303c61b0c4cc41e380d2094c368889115b619ec4cd8991113621544498b0b032e030432c83250dda1c043818e370846078a0dcc1c3037107c63a985330e290316123864500d2094c33d899b005a065c32c824b041e03145b0899104120b140f889988413031c80640c580d2094c32c80c522422662062c24700d2094c06289910c8a19ec4cd8659041e00b437681f18a3a1c0c45488a3115a2ca456d88550da2181c14781378e3610942ca40c5848e01a412986450cf6266c01681970cb20d043ad818705da07b41628999018a1e843818507118e09a2062c8a911462ca456d86d1171e181ca49402d805a191403482530cb2065c0e68999026e09f4125820f03b21c141a1402d8cb219140cb81cd026e09f43288447005a031425481f1001a440c70241f18cb219140cb81cd018a0754254802d088e04dc1e482c504fa19440608069064a176442c8861151a217456d8855115612049e987570e3a0bd448e41c9895210fc6c28064818b00b432c8645032e073422382c5049604dc107875b030e2a3c5b081f1006a031412381c90c520824174823327ba086e28988c68413065c32c8645026e07346b241c9841e2d8401a875b03e2061c0e68f3d0ccd03160c384c70bfe199a016c24b0c8a065c09b8659041e07641b8857b005a1d6c0c38b61098e07c42ff80350cfe011a016c645032e19640e68447058a1944254802d03920032016c1d5049619643228197026e01a41e4820f03b212a4220827d06ea073422382c5087e190c016885310a2213c5bc8b0b15b630e43ab8b4b120a08b448883a1097d00b6321843f03aa092c32c8645032e04dc03483c9041e0764254844104fa07342238651005a05942cd83c71aaa0192016c659032e04dc13e8645039a0b141e4824b041e07642208447095201a40ea86430412086c21f83750ca20304192838905da532447c82bf0156233c01680c51219086e21f865104960efc1de859b02ca0e241768c7b16950826321843f03aa092c32c8645032e04dc034820f03b212a4220827d06ea0734223865101820c9415b8e1b299222a445188ad045a0bd45bc8adb10aa12fc6d581e38a4624720e6c20f14d61d440e641d9804a190487681e303b1065e034871310820f2209bc21b00d20824129867b13361c4c0cb86510cb2092c951865d16be26643638247054a09040c0867b133601440ae815902c203c403f81371eaa1402152c6590c8a01a40cb82090e26094c33d821b13364a8c363801904d219641a084d684d308cc4c2421b8436094636382468437086c104806904a6092c32c871305da09064c2823796be0604165838884371914034820904a619ec88587130cb2092c33d899b0ca2083c32e8999171e2e1445a851d1616264438082b716c108261e481970cb21914034825116be092c1e288250302083c1ae82cb019507c610481e5278d07a6012863b08e613444588e1f1c4d073617084d2832f194403486450cb2092c10786390cba2d7c32f8197039a07a41e484a904a21cd41e241e98c8a1964107806904961c4c1298735132107360ea82c50c8a19641078069039a1c4c12989990cb206040ea806100be092c4c681e9116a2c2c6c7870118a2) (ReplayFast.packedGroup 6 0x27c430482650ad24e0a195c32b00010cd6304883885cf1b5417384fe865714cc3628099008a1d3c361836d066a1c548b980df06560e844ea89d70012273c4e5866b0c124cc4a1f43a1856e0fd41d0432b865601d206fc5330e9e0db438a917308fa0cd4212857901be001a1fac47d07ea108413284ff131a4b041ad8d251311108623e86d51122227456d876d08410fd632083f5084a1aa410285790d011086379842105da11442a98d4522ba281a228c50109fa102474e4439931a26549608b711311108638f8feb066d0e864fb89f91316385c1d04099808a026400041199182102c1888ed481331b14071811901320bb40d286f50816108421c915d140910e637a84390c2e1a847a944398dea45744b94421834a1bd41a5440b834628e204cc099034b092c1918e511a2202d403640998dea450c502898d013225cc21086170d41026604c88c08233038c36286c313ee262c132811903490f6615c821882330bb437a89f1090e15a416a89710c2e3d4c7db938311261924337883b02310b5646081a30cd2092405186dc834b450c4f840e38d8a1d3c3618533066a3b54460836d0e2a0b548b980e308fa01d40d286910bee0f6427a840b08710db6535871106d9011602280b1089a1b0c1f0849f0d8a00b421f86f3285110be334858d20150d6e6b78992808b1b0402286c306b627744ff8a2b1a7a28344d982590daa224c44c889116622b8c59b8a9314da2dd44e4842f0d8a28c44cd8609158e3ec462188ef005d10be315847f0e9e1b144cd80bd16d20fb400386f706690d6e36186c506b600b436a842f0a66224456d804508fe1d3c21285530de631f2217c6f511222b6c63e856913e212145fb44258b82171c9c0850088431b5c50243a7a6fe14021adc3a7241e011431586c5005a11fc3a786d51122108456d8533114a2c7c33485531be61aa427e866306b510864488adb212e2c7a1d3c04508fe1d3c3158b69017a001c19a86f50d861b140da802d074e19a436a889115b61c741788812874f1d3c35487110f310cd6299823d821215f428040998cd21d72022c5910d861b1401686d5036a011444c8891152629b45ba809913fe27bc3018a0d136628c44cd921b08c6191c9688fb107da139c2bb40998d861b1401686d511222b6c44c8a93008a06d43798c7d047a1c7404c8e9a847b4dec178871926f222345b889a4808b1b1401686c30b221be436a8893166201144ff89ef1456180c69e8a0d1366266c11e861518864c6c1f686f70a55011600086c30d8a06d401686d511262cc402287db01320bc44d089ab156e268a04cc6c30d8a00b40da86f30daa22743b6889115b61c7438f86690aa6026417b908713c227c4502846f134902663a785330a02040c5358715056e45cc19a847d013106d64e69111139e267c1f68986808b1b0c362802d0daa224c59886f3008a0bc44d089ab20ba268a022c62d005a1b544488a6d15b61c7438f86690aa617ec08a839f008a06d41d382f6882f09644d9441384b2268430a89aa87f717bc46743f3a67a26d21d4d1190bf6234c1d78412874f1eec4d243a184ca2f521c9c5530be10e262be8006870f483c40643758ae602ac05f436d82060aca1b5c893138250fc4e140b39ede19f4059435d801a046e36a8893241e046a1abc3330a1d06a633d800d049606a4130805518c50d467158f9b073e028c056833104860304153434f9aee273a1a1ca1b0c2a2792062c5971dea031219cc6f706710d064e98b7f13510ce630a808086470024138859284cb099400442f79d463a4a17ac6f701010bbe48282ee85d727bc30a8a2a85cb34ac38d855914050b8e3048a2a83fb27249a281fc85c315542ac8a0c85bb18544f741f5881a07d2152cb01210e280a13ecaf3160109a64a982711395094e4a78271136909464ee826f1301091e35289b4844f190c2cf82591bc1082624f89d5183e272a0f6c003288e0f020f1c187098e17fa0eaccb914b628da0a6c14d21bd073e3c4880f0bda17cc30983a88393032c0e485330a860f8424285470de645cc36281cf005a113467687d9202107463038c78839f36e4332874f0d82151c8b983c10a86141c0e781d10972015410582470b6a04d609a82ae83a301cc21f41cf8d720a520e4c1c91b7219943a7847f06da12e4299854307c21214379801117ea21643608c1706750726299854307c2004422087d3032f182c66f4159878205643608441067619ac00886c307c205ee607843e82b30f0423f817b02b229ac0c28f2316de154c1f08889087d05ee23f874f0de6004429985431b720f841068665090a1acc360860718f20cea0acc79301950316296877f108901ce008844106760f842bd8d910bbd01c60e781d10c8200a2034c5131a3500b606281ed0c8612a40d4800d03aa191432c820f005a065c1258069004a069c32081c300e606e4356875108ca11ec16280030e3622ec065885522ee166c0b28c1a80d301a433480c503da190c0d4800d03aa191432c820f005a065c05386f303920f043168ed50e3622d458588770c9e0ffc0388751088e1c0406582b703c501c60bd820f0d66509c491842f02c2056403841c9835200340ea86f3018a01a4334844103da190c104843e80d3031422081ed0c8606a400681d5087e00b40cb80c100d2191432c86f303920f040018209874a)) (q (ReplayFast.packedGroup 6 0x11432140d381621bcc2d68ced17ea1fe445a88231cb61e6a057c65b21ed00e601c89dd145602bc35f8cb518aa26cc6f28a30815f1b0c01c8045144628ac4ee80af01a628c44ff88931662226c42a8eb70c12310c4488b75141a486c39282df01bd034e2f380390d8a266c02280050d8627fc4ee8a23113621540578eb711222dd4536889315c628ac69e8a0d1cb629f4467880b01a6049c30a8de513660eac6dd81551b6d034e4ff8a2b112634f444d8855166e28344488b75043a23445cb849101a502be01c80af008a288c4ee86c313fe28ac85b8893166228c43048c43141a226c42a889116ea1584392876312220ccc410892506fd03163f3878123a902be01c8a2b008a288c36189ff13ba02bc90780c51bca049c128898101c604344cd40e391262b8c35a8e5b1136215444c8769166e2cc475087b10066242404288d11b7620843ba80e2821b27fc51582d3216e0c4418789ef1daa18ac46940e3892206da062c03913661b0c0228a23015e1ad44488b75141a236c2ae803913ba26cc36189ff008a288c515889315c6396c44d8855216e031428f816f124e0dfa062c2ef0d3102be36188fd0073011436180af018a1bd40868039139a274c4ea848509e60cfc4eb86d512da00140718e5f1601038e36a82ed2366267c1168acd139d00e608680c50dea02bc02286c30072286c4fb85090daa1b442428171116e22d445d8d8d1076215424984ed0b2a100c1e384188073043436180af018a1bd401c848501c61b5472f81718a12121437a871b0e3e008c337832d0e82165c590885310a2363441d84951a463ce2071c10d008a1b0c05780c50dea00e424284ad1cbe011410440399866038c4b8876b183e00e44aa89df13460a140bd410d818a1bd405780450d86224c448889b15c620ec56d8855021a27344e989d50506138c2b78595099e2ae2086c0c50dea0114057889115b61c6c449883b15c61b0c0118171143627dc28484850cde043424a4171818a02bc37a804511222b6c38d8893107635142f7866f103a05c427182a704622872153c89b10aa224c57185090ade1cb2118c6f5008a224456d820996fe0cdc4d4417191222b6c01186f50e3619bc3c1879d1a8a2dfc38f82ed0cd22dd436189f913720b4c4d1835113e1031605780c502e227543e689d682e303140b886c505cd05c636180af018a038c448889315b61bcc6a2900f140d04866a28a1c81c727dc3e689f8818b03144ea80e302e2082419f86d5024225b20b8c0c522221b0c4e68893201e273a071c0c5008a02bc0b891110d8627344488adb21760d3a062c04502e202bc11880c501c61bcc09a889115b643dc38d845513820bb4334866f05a624444488b75045628141538ebb0182250209acb15070226aa071c04502e202bc11880c5026a02bc4498ae3008a226c42a8eb711222b6c59886c30de643dc38d845505da19a4496838b000a1bcc8ae80e30c2e23044b942a791222dd4121837712ad090e75d8eff01460e7c1218331054d0e2e16992451cb6233a1bbc89b10aa24945e64135808a1b0c09a81718daa1b1400241359126224456d86f316fe1ca2062c231015e1b0c4fb86f30072268c0628c1f18661b544ef89710243092c0bd40c58d8627c402289f70de600e44d186f91126224444d8b31166e2b6c5ba88550e3620345a589b90cde24b43c182ed103a210c3ce82d30242001406241218df2185430b812112e210440d19173026903164c5892d0cde19a44d185e707160314768839f066225c448a88d100620ef447840c582e2251c0628341824a38b2118c045015e08c419bc04514361b0c6b5833718660fbc3688977049605ec1a14337808a3d845fb42319ec226a41a08259116e2ca41f74119809e0ccc3e480b881c7310c46740af8232157c0228a05015e487c33588b2815f1bcc2af86c313e22814022859f0aca158c3628005051e1b544498891166e2b6c75080af0e3a4d14176890d0fa2233a057c59f000a1b5444e876d113621544488a6d15b6224c59b8ae316620a3c379855f0aca158c3348719125a1e0c488879d01c6185ca229055015e08c44608de082f7068c06e40e3903a310c49288cf01c60ccc235833706ee126a08cc04514061b0c7b089f50d8a00148ae410d9e721bac3a040e3866624942ce40df8666166a04cc5ad1ae901d64498f610079011604c80cb013202c400886c3008a01d400180df07c21214379810d087d037e1e086f922c61b0c1f080df02f6110203ac0990d821be48b180b10de6072400886c307c201143a780e302320e8438a917300ea181c21243a18e221b0407186c507921be48b186f30392004436183e10e9e10fc08c84b909ba0e844188e2b073e109430385fb0cea0a52212c48518f10e865988b370bbe174c2208607043a11fc05e808516d2001c1e28e2f28a902663608098831b052c08240998132272404c8a2b074228c430486c313fe1b140c6943f11262cc44428a2b0d8627fc02280df156e27ba1d0c0991392011404c86c313fe37944c082511456038c0ccc6f7033102663608098865734ac4dd40998656026436186c5074227544eb8009084910863048420884b182421089cc87431b0c04c832b0d8a10941d04451940a18245034425890a1bd45fb82e68843121437a8a4887eb28149598d2a874327dc4fc898b1c2e) (q (ReplayFast.packedGroup 6 0x16c006803f005a003c01c83250df201d40838a2b1336049c69e89ff0da61f844498b371141041e007803f005a00e419286f90daa224c59b8107007e07040d489928383003c0e0861712d2259c3268972838300b436a88910de63cdc85d898c80eb00b450d8977132227d47a9861700e9016e01f802d001e00e40bd805b1fe2483c0d58f97099207ac339830d0b1211746868607149106ae8b48a4880b700fc016800f00b6065e01f802d0daa224c59b800f00720c9437c80b3020f262c4fb897116ca3eda059c6f50165016e5158981033227fa01fc6c50d820a9c4c282ef001e04ac01c83250df227044b58f5311263edc00acb3716c9003e3608039001e00fc00a805b0d8a00b4083843f141a3fc43618adf241e34f4189410780b600e401f8015001e00b4083848702d23fc43618adf241e0c4c19d80a708820f840cb83c082d300b40588a2b067227ba083c03f001e00340f889c880b700e401f8015001e0e842828a31016228ac4f7860900b6283424383a114620e948798f7680b71b0c0e0403f801e00e43a8803f0d8a016c21f8a0d140628144d2898d001a3fc4361920f13e20b9c2378957039a278202dc03f00b6121c01c8751005a041c0b48ff1241e0b7418984c903d606ac7f9431388d2292216ec03f00b600e40b48ff1241e19ec3618107005a121c10787510c822d6c5d28af505ba0d441898f9709923a7c003431399da224c1894351943627dc4d58abd12b90c4e369943f06d627e216ec0390ea207360e681b882d3041c01f802d001e016c24380390ea228ac51182e10dee221c6768837112651ac36981cd03720b72083c00f007202c4081cff10195016e01f800f0072083c3a8800d0d8a0f540588a2313661b0c4cd89ff139214f40818107062628c201fc00f0072083c13f803f141a003c01c820f04fe00fc0588a2b074228c4304805b14460b843628381241e121c1d08a31016200e41078751133633b456688271126028c1d286d3126627bc135864112ca073457f403f80721d4401f83091c421cf202dc3811476003e01c871700b60e2c007801502d21b1401680010d86032421381f106da05ec1a88a050842281a1b6c039041e1d44316893b085a040c387879e86a315a40168469171247320f8c039059a0db40f8416980721d440b440e18c2a2682007c6c501c200e41078751000214f40078a0702060c4e33a80bd00dd040e01c82cd06a208cc71c8006801f1bcc02d838b0d8a038401c86c300020324081862d090600b4104838b0d8a2644016805b007233b47a08893152a1b4c0e68297001e0d0a104c55f14fa1b541cf889125ee17ea081c9ad0c9a2652070c0e10dea016c1c5802d0daa224c361820881c3179c02d838b0e2e00e436286c3005a1b5444988991526000406480e10c0e190492084390de600f2070c039059a083c3a8831314d61c3c0af810317520382007c039041e1d443208b5b03722bd400741c180721d44107827f06ae005429981c1000e11dc2bc85148743470c01c438b80020e0601c827f059a0bf4806405b8e2e00e43a8843f06761bcc36183e10906016c1c080150d8a15ec1e4888715d61d7c1e28169830e05a41ce438187160f0401c80cb0d8a0e040e681a707850e2e21f83e10072029c38b85e70cd6303c0ac84410c82032c18986c5039a0e0202dc6c307c200e419d820f0ea206b413f838b0782015402d86c500da0c1c8a5835e871700e413f843f09061bcc053820f0ea2179c3358c0f02b21104321864116b62bd4857900c87030f240168376865f1bd4197437f86760f842bd930886ef1bcc21f83c507c202142418f4086d718244d68f1f12bd05660ac803886af05fc183836486671214237833286a300e4166833784660d8a199c72b1e810c3e5fb91ce85df0a9c06542e7890a2fca16fc4c307f900c675585950b2e2ae40188ab4808b3d8402242d392aa09ac4c542a795c200e2141c4850a121352033c9a900ce256a121c9c1137229444db4231a68a499a116c46d020108260bd8cec836f1a84a1f41a993ee26ac3268a0482f7121440b40398d8200e20aac55b118a165a059c48522b5018e449800d0e2e055201cc0b302f612a419d86c307c2127c01c86c50cf600340d4806304122144116802d036d08b6059817b00721e9406541b78dee0f04284848517961e2c0db93dd0c3e0de434d82df06ad08260bd8039001a1b0c34141a9807205ec24f86c50bce08240d480ca841300e400680b302f612a436183e10a120cec39c81eb0ce635a4826855304121f64428859508ca08b42c7843f09721f04039422d807205ec0f582ed045e1132104c00d09522b8c2b79151088106de04382b91a6105ee01c800d0dee02cc36180390e2e34f4362800522b502ce01c816f01661b1401c867b04ca1c5c3618d3d01ca483c676836a816700e405984f882e30e7c1cc40b38e7602cc336416f81ca032a0aac6f711e5046630489d6821b158c2b2811881c71bd417240df8c2225c2069c9871322395c5bf8982815f274c4e7943313ad02b63348bfa808b35ac67640398d8200e405880ad0782011436187e4815b00e436183e10baa037c01c80b10de60cec36183e1008a12a424f843f015e034c8369077106222d46c08ebb0e3643dc334866f05da1e0c121879d018202b2057c0b10de6397c05740df8072) (ReplayFast.packedGroup 6 0x34242831283e300fc7b289e883d7254c4ab84bd12bd07060078469001a121451781d110ce4ee2094c03f003e00342428445001e002c5178609007e007c09481c0838f00fc0e0cfe5001904a6007867b0d1210f4095401f8016007c09484690da222645498bb0827300fc5fc4129801604a400f81c122d2181c23f8a25038e13440b880250daa04e44498af903972c2c03541c78546224c01f900f14090706502803f1ca5007e005801f020506f644981b7966200ec2e94103807e11a4368889319da120c85b89e081770744449401f8252007c0b884d108fe002c08181cb0c0e45a430480251a52071c1fe81391c3e0eb41cd8af9153e1b5421a89d70b86227435682bb02ca1db405d417184ca04ac9c38d29037a302c5474103801e007c094810304961a240958aa70b5200d41e64103807e003c0058a2f0c1206dc094401f8252002c00f40eb8fea23d200fc03f003e259469e8170803f070400f860912be281c1358102803f00fc48b86d11126224456d8b75039609ac075895f09062dec00f41cb807e3cda0e0c00f007e258c96f817184d63ff2094c9931336002c1ad8995001e00fc4cc898d20ce1b445bd889311222b8c5858adb16ea4e4400fcd8111e9002e00f816f00150066283821a802700fc241919312564f72005c00f007e007c00883e1087e120c05883c90676111c009800b0af633b445a8019097205c4226812927ba127c289875b030e2a3c0e5839c82e3068c03688c11f8a19a43c34019807e1104008833b0c320dfa005c00f087e120c058844709a205c40058025089a055c0948019093d05c6007803f08fe18ac21f84830162111c0e0844d02521e2c24f8a8d270e17642a9837102e2209a0e0c43f0196070424f800f007e120c44a844683831d6c2d48281022e0bf435386b8803f007c07289b90026007c07281a901ca270401f867b001a144c6138485039a07040e88893239e2b7c4e541d1807e33b20e6c7450ce618ac268847f05a21ac43548fd703be137a00fc01f131607040bb41b5807e152c36a401f803e06d40e0c1cd04c906d601f81c10076007c0da8a2b140a120c54086d51bb2224415f8344836b070401d801f002607440f581f1007e00ec6ec82b7057606d414b8aa683e300fc0d1805b00da37647e2831126b507ae3ed870c83a300fc01d801303a234a41d880191bb20aec00581b483a300fc01d86d51bb2224c15d8b3116160a8428385a915ce25b20e0c00f003e004c50592df001e070434481cd805a016c09541c1801e00fc51481c1039a0c3c4f641cd807e003c1f689b100170a1400541c1801e00fc5148a7512fd007e4cd801303822634833801e8383264c36886d5067e185412589671312002c016401f801e00fc4cc889311222cc45858adb16ea46bc00f82a11b02262428385a914ae261a009c01301ca032c00980e5038226e20e4c61513bd070601f800d0ce6039433d81a90a26309c0e08a83005a07244ae894d12a22be419941c9807e40aa0e0c1a9129e144c2428beb07c627020d4c00f138d066601f8f2682ef003c4fe803b13ee3edc4b883e9057626e406489cc803f003c4c9899900762942009c013005a007c1e48377016105661658336803f004c007802d003e05644fb89ff12aa27f44f889a30ca63eb44b889b9120203240da4159805a00fc904895707da253200fc03f005a0d2c4c54013801e004c00f849f088e0f241f083c5002200fc04282630965007e0078323003e05640bb89cd13fa0aec1f441599bca05620bbc3230daa224c585817700762eec4a889cf0207120c0814177801e00fc19180758daa224c96f8cec80d7003c01f89d50c5e28a200fc00f007e0c8c36a889115b6224c5858999130e266c4c5894b131a419c39391af14ad004e00f83c90162004c02dc75b041e09fc1ab806c8027003c1f0843f09060f14042833b088e1d6c01384b900261104315847f00b61ac4354820d040e199c21a83150196340c1cf82fd000e01ac01e405b8eb63b54183817f00b615f42e2844f05fd016e13380398a2600e201ec1090569007e01f800f064a164403a8029032e1b84116805b10f21f6c00f86d111262cc49a9803f0fb600ec368889311362cbc4488b75045a376415f8525007a24144bc895d140a279c3d98085090643240bb86e6832f083c3168bc480eb003c1e8822d00ea27dc4b891e513f905660078107946e28ac8f2898080eb0f44116800f007e0f4403a81071452376415b8d7f1381041e01f8fad11ce456a081c03f1ff901d6007847f0c561d6c328803b0d724be43598a2912fe001c10681990afa05fc17f85c480b7264c0078999045a47944b3403f858a003e36086c50d86003a01ccae5148d003e02d833b001e00fc0f880ca801f00441f084850dee003c03a80b0801f003c25c803f00722b7c9f183c080eb1bdc2428011001e00e401f875302b2072406582cd0f260b0c53581850bba0a9c0e88bbc80b700fc02d81f10001016e01f800f0072065c02d812b020e01d44c0810312e1041e007819700b604ac01f803913ee28ac081c6f7090a2b7c0d54075832e016c007812b007e00e40cc89ff1fe213e202dc67b133500fe36286c30d8200fc02d8103007100fe02d80b100b600fc22683e107920cec00784b9283e0f043798011087e190c241882703a234ba02dc6c10d86)))) (q (q (ReplayFast.packedGroup 6 0x3664211800f113a1db44488adb13b606b41fd82b9023e41d42f787c4823b003c01f86510c5a0c94107811d14421564161861513da04a44b188751126224444d8b3715b621544508423026d0b0e0078651023a28842ac83250da6224c448889b166e2dd442a821b13da3a04450421b801e28848e189b10252258c47d8a0a823b003c107862d0eb641e43598ed5023a271a00ac0870016005451581730436003c51489d51776228c56d8a05090e15a4161851708021cfa161c00f13aa28a41fd85191001086e0078a290436181c3ed82c30442286a161c00f1452076428391351b1e08344518ddf15b619a46958a048437003c01f8a290da6354c44885170a32233c50281f996ea2b6c24381f9029a421a0b9c00f007628a200ac015024e003c51b83851301005601f80870016005410d870d0c0e185c3ed82c302e642044b642c392ee08865f38e0482e7076428391351b1e08344518ddf15b619a40b9421b801e1bec00ac03b001e0054043813113b61b4c4498b31204a1b4c4488adb11262cdc1ec83fa802b021c10d8014843f0c945b2421b801e00ec098401580761b4c4498325002907c63ad862b03b211fc767913481a718ac23f82de810f087c10d89831336264c0058221010e3a8c0f8861513120b0c579803f01a50b0e316852f08fe130c78e82c30da901de261847f0c5a009403b8d2907fa0e3402387610b7e24ec7ea42c3807e261c4488adb16fe26142a9811283e33fec4c14087801e264c4cc81f10c2a021c383800f007e262419289990016141c13a89910a42148c1608dd8854f0bb470e42218436260c4cd8221130e3f7417b899a8443003c10f899b132626640058087044218544c48707001e141c17d827596de0b2457c4221801e00fc19289990da6354c44985170a322c2c1608700843f259c0438fad1325086e0078993133207c430b861512ce26240d191570daa224c5858c49130a0adc14a41f995b624b469541f18da6224c5988993010e174a0ecc62b098616a498180271daa055c6ef8207000d072e23f862b0d5106c601f8bf4834f0adc6bf41478396224a081c893287d03ae01f80ea81e7281424181b48017003c01f80f3088e0f840058583034e45f4006400b801e040c01680f3028e003c01f8103005a002c07980b10496111c1f084a90a3a0a8406588a9169e2de43b341a7801e03cc0058447032f160c1f0849f02d7003c01f80b10952111c321816b087d040e07983e10016040a0bbc00f028d040e08183c882530f440ec81a68207003c01f84470952147419d8011054222a442e87cf0bb200fc28e821d091e415a079c00b01e6262c4dc817703e20012079c00f001604a40798005005a040c51489930256065c5128469109606c41ea4103801603cc002802d025207e40958103032f065c01481a300da0c1c7e241f9801e26644c884a7131101be339874700dd04f6007803f2176282a094c00b02ee0014094898b245204aa094c177005a002c0028129132604ac1358641041e0f444ae8a2503b206c45158747113e04f20d8c00f007e281450d8a29242a450473b871b0bd2464a094c00f001605dc002802d036204ac1358641041e0f44094874716720adc8a58d7912be258c3048a90825300fc0058177000a00b40d8812b07a207e40948a310c1234f45fc4129807e05dc00581b1000a00b4095826b07a204a428e821b0c12315448b88931122133c56d88eb11e9086e01f851d041e19044af8a07243e07642418ced10a222d409b4129943a35ac09441f9801e00fc1158325146e28bc3048c551122488496f8a0b15b62dd48d792171b021fc20d8c00f0cf626644c8899b0a3a06c41ad86d11126021c6a041b18cf6266c0078991133214740028325005a0a3c4c6875906b22de419f8ebb12ce028c8e3417781e605dc4c540f3807e002c07986d511262c2c03a8ced054212345774075801e00fc03a4199801e271c46a89b081e7003c33d89991322266c01d87ac810f003c7188998804307641e6401f8eb60bf41e68af9041e09fc5e086a706ae1e7c6b1400b803e0cec00583e1004211041e085d5007e322a010c01f0676002c1f083c90042003c01f8011088e0034289848508fe0f040798085010e0f14303860d09a212e40128a4507f903ce007803f001a12148568446810f00fc212800c8043002c00f83c107c20cec05881f90baa00b412583e107920084007803f17ea1f2c45184470c1a12e404381990b9e2eec10f849f056e1d6c10783e706bd021e01f807f010a0f1426880251a5203cc1cf843f01461292010c00f007e111c1f08bf51046012c3e588a310b233b43de802d04560eec1e48021092a141c0438583043d021e2d483c504ce12e47a283cc8043003c2238087010a24142eb87730f8e1f8c24880211f7609d40fd81b083f3007c00581f906750766107829703b107e61f083c9001e00fc223821b01620f0421f85b109062dec45b8ced17ea20c44118d8103f1086e01f82bf0a4e021c11041eb857e149c0438d30803f002c00f81eb13ed07c6064812a83d7003c4fe8bb513f1070601f8573242e05246e54171931605c41694129807e12aa00fc00f007e007c006812908e228a2094c00b003e04a401f800d0cf607042898c27090a11a45f5803b03d607c45e589cb030e086c125802d0256083c366421b807e) (ReplayFast.packedGroup 6 0x224456d88991526224c9ca889d0eda013c0a282f31a92213405c404f807e18243fa80eb009e0af43e493d9161d026e304870c80a7014c0438c23002a26544eb82bb1fdd02463ad839d03c645da010c00f0016130c23f8af9079a00841ed84af08be359404d83b880a7021c01d8fc900a6083c0438015001612245188a070daa224c048803f007616445858877219a0a8470d860708d22f1c6ef841527f5024624381d1112622d43698d2b0c0e11a43348dde810f003c00a8a2f0c12003c5178c37146d019e2a98fc280a7019c00a9169219e014a033c01522d2014c44c8a93001e28bc5a08a3680cb130c315847f03b207c489a81e503be1ac476a817f0b310056007803f002a00340328a2900ce286c03bc50d1715019e03280150cf6308c5858adf00d50196032806700ee0052033c01500ca1c3430a806701ca00ec5f3803f136e1c0421e935a80cf019400a806700ef2f9c01f800d0076039c7028a3d137d019e00a80670fb62b7c04940678e1a019601f800f002a00345ae8a0a802b003c0328a371456005438289ee802b003c01f8065002a288c5158a37010e0eec03381ad1bca1b5401d88931122226c6ec8b0b14da2cbc15d82bf1a9a277429081290092233c4b28b070fd63b7417c4067801e01940834015801e01945158a37023e003c01f800b002a14bc0328a3700ce09d403b803b26b63762033c00f001600542978065145628dc043898103b203344ee4065810e019403389d5028e2e62033c065002a021c033800b091200ec85f803f0daa224c585889b10aa2cc401d82a11bb22eec08e89ce80ef002c297823d1daa18b403b84c308fe02442bc80070342081435680c329620362048c52f074e170a033c00f00ce019404381a90122034c4f68c1f11222b6c007803f1442282c9108b4b16ee0bb420540d3807e003c51089db0776282c9108b9916ee224444d8adb10aa11545a5871b05da19bc4968dcd103a0a141434091801e021c00a806500ce06a4005852f047a3b5406989ed0c2a1b4c449889115b629b404840d380ee1b544488a6d0186003c65792ea818714bc036c23d00d90246007803f13b6282c46080c280cf003c01f8065012228a493b81731bb1013623f8f1d0a5e013403340cd8076512a048c00b002a1224048803b217e0532048c00f0df6003c0438065002a024409892211442276c4bf803f0da6224456d871b08aa226c42a8893166e2cc429489150682088a048c591010e002c24480910076034c06687da81a700fc3698d5311262cc45858142819b14bc315847f09863c7403380cd009b027c02640cd807e4d6c38088a916521f5c4b54091810e002c2978090818726c46578b7f25ea223a048c00f02621b4c4498b310016024400781310da6224c5988b370016175c1b880c3098e4222061c00f0dd1024600781311956019e31584c308fe3c7406984af0122009a032c08700ce030c00780cd1436470c4d58a29140a1b545948064819b003c01f8a2900761d6c8e189ab041e281436a8dd911220adc53693c7059d030e0338015010e05a401f91c301861b54449889116162b6c01d8701057e03349e989050366075485f89a0836700fc36a8893161600ec38082bf2386241444d8b2f11222b6c0d683bb025201240d981d59c6e161a0d9c03f1bc2253438f8edd04a9033601f86d511262c2c01d87011b1e2cc40058489019905a6033800f010e470c36a889311222cdc536821f02d204a44f68615180105a60078708818700fc061800b0b22122436a889316622c2c01d8d8f0e0203365e3841f0bb1030e007800b0a5e470c13a89ed0c2a1b4c4488a6d001e26c4384886d045d019e007800b002a021c2448067145225e40b4803b019a186c007803f143628a45029215048a1b546ec88931122226c15f8b0b166e2b6c5ba88551b1e14843bf87972076022c6378b3d0896030c25f40cd801e00fc514803b14360c942448d530a42148c01f877f0f2e1e043e486d3113621544488adb11321da44498b37143648540fd903b011606cc0668b3d128631ba0b4c00f007e25e451484890b2214bc3ad81d913ce1f6c64a889313822c2c01d8d530e020adc15f8bc70836107c266895d030e3c9446385dd0711019e00a800b09121b544498b3100ce00ec5be814d807e1b544498b0b0e02363c44d88551662301430b8973023b1764092841f178e24242af88050651019e00786d511262cdc043821f0df5005600a855714090056007803f002a021c0338a370076053408e89dd03aa22a43c68487141905360078a370442288a08ec11d1419047e4f786150e190476007803f146e00ec6f2800b02d2121ca4d827480cf1b5408e8087112622440338b0b007e0fac5ba8adb0076296c37f89cf0a2e121c6959087029a2cea033c11d010e005408f90cf0c2a00fc10791c30c5a22445ba8adb05ca0a9438c821b00ce04a44f2421b807e226c42a889115b6224c5858e050a1a194409b411f91262c2c4488a6d15b6433c30a803f07d6002c8e1803b0dfe141c28b8275134224144678847122215b41e7411d802a047436a800f1122282c0078b7515b6121c2b48d2b210e19a41768caf03460cc4124839f0981047636a800f002a224456d8b75023a18544f6821b001e2be43348d2b141504764498b310ba60054043811d001e282c24385690daa)) (q (ReplayFast.packedGroup 6 0x1104261804d0022420c454885d0f9e176410b88cd100106060b480b1093e11342d68931002207c462994c9096210fa061c01502d20f24069849f0196022c0618011087e420c2b488a315b642cc334821c81a7022c00a833b00161d6c06991c3089a032c0488181078a10fc054832e81a71d6c25c80650c321102010c01501620f240b48205089a0a7400a81690162019c1e080cb01160cec30584410c1a12e43ad8af90cd2008406988b51a5610fa102c08b00160054033833b0782182c220860d0972181c1e481690196007c24f858306f5007e261801e8187030c0054067802a05a419d83c900ce086424f413ba26a061c0f19177008e16fc900813a835f0bf40c381e305021b8a0c0c0150116002c297820f0c5a032c11e8ed50d6211dc1198180833f45dc6bf4021801614bc5b78fc3004206142bc838d008e08cc962407180160244297820f05fa09fc1af819f229601c20cfc23d033e001c15a81f5013d019e00a80b1087e005419d8011040a022c3ad800b091200542c8833b02d2433445a88670fb21ef400883250a5e019c065823d1daa0f6c25c8bd71b6a216454682b7154a22ac6a68bc7082a01ac3378d7f089a07940d743db81161d6c00a83c900160244107862d23860f14218844d19c645dc1768fe10c4d019e1e081ed1a8a019c2204205890e3abc102408b802a022c1d4c00d095205a4286801121ba1cc4006408b802a022c0b483818b06127c1e4837b80223394841421d8c0e2d3210cc0110701022e2008015087e190c05884a907920cec0b4800b0912032c0088219116e22d442e87cf16f22c2c1ed93d30eae0adc019877f10121e5c2ec8d7f089a0874045837b077e383a10cc015001605a40588643087e0f242008403091242cc334866f081622a43e783a9089a07944868791043a086415f907301150ea6065860707520cea205c0b10c8642cc3348169095210fc06583c90c0e0cec3bd81e5089a0ea68e184b90c320ea42204403887e190c05884a9067605a424483c10c160044001943319ba22dc45a85210a46217443b8aaf006620247b34401802a190c058833b02d2032c1ffd10f067605a493983db056e303487b43fb98761dec8598563121900fe01f8528835700fc0d54209807e08221bfc03f06fd00c601f8030826b00fc09a4069807e01a21a7c03f2175084601f834e826f00fc09b40fd807e0842007c00f01f905e6007817887d700fc1f5431f807e0c7a1fac00f0a050fbe007868887db00fc90b4299807e0a6200dc00f00350fa601f854887cf00fc55c43e3807e133a1eec00f09f5071600781c487b7003c31f43d9807e2d4a150c03f05410f56007929487a300fc9c843cf801e1d2a1e3c03f122d0f0e01f8846877b00fc5654037801e00da1dcc03f11d50eb601f8d80875700fc39343a7807e11521d0c03f07b90e6e00791bc871700fc4064385807e46ba1c0c03f1e590dde01f8a7486db003c8e8436b801e32ba1abc03f14ad0d4601f87f4869700fc5874345801e2daa1a0c00f0c650ce600792de866f003c70c4333801e32e207fc00f01fd0cc601f83ec865300fc6134315807e4f72189c00f274d0c3e01f936e861b00fc2d842fb807e2c5217bc00f1ab90bbe01f90d485d3003c91042e7801e241a172c00f0d9d0b7e007930085bb003c99142cf801e4c82166c00f26310b160078cc4858700fc5a24131801e04c215cc03f1e990a9601f915c851f00fc86b4287807e2c6a0a2c03f028909d601f8a4884ab00fc7b14223801e3592110c03f16f5087e01f8b24843700fc7554205807e1e2a0fdc03f110d07c601f878c83cb00fc6e241d9807e209a0eac03f09dd06ce01f872282e7003c4d84169801e111a0a6c00f13b5051e00789988287003c4b14129801e27f208fc00f145d04760078a20820f003c51b4103801e27b2075c00f1415036600782e8810f003c3334081801e28a2035c03f0c9d014e007897e802b003c01f8053132628a401d801513aa49dc6728a5a802b003c01f8053145201ac01d8015001a289450284870f1a22a403b808122d210f44464081807e00340408a0480ef003c5148e05143501ae007803f002a014c51289931452002c5158077010e4acc01d806b1156228c30f8adb0c9e0fd46a283ff0a5e0902043c00f00a628a45158015010e4acc1fa88b501a700fc01d8b0b10ee0a8432784e919d9026e01f86d31d06354c44984e50bb5021e03b875b00a628ac00a8a25001614bc043888d1f86154c9f086d4810f00fc297875b14561b4c44c8a93256649040338e8280ef003c0298a1b145228ac00a8a05246e0912029c00f007e00540298087001a026c51780771439026e0078087001a18243698893219a0362043c0870136034a073c03f0c121fd49ca8991051e26346e380eb006605140e088212065034e0438053002a002c2448995146200fc50e921f0daa224c448889b16522cc45858b3715b621546e393d31212201452782190e1a1854637837b1d561bf42ec405380a6005433d80e701a6040c01d80d30c123002073c053002a19ec069943f001e003406ccf950175034e007803f145e00ec069908113ad034e069889301b210f423486d881b3003c01f8a2f007600348b4868b140d034e007803f145e00345988ae712f610f450384690101014e043809b00a5033601f86090da6) (q (ReplayFast.packedGroup 6 0x1b5411e88930a0e14bc5718b0b062633f415b824c80a3058c3108ed500a2045429a82ff16be076c0af8006822b014476a819f022906860d09268833f18842bc821a80a33b540ff862108fe067c17f83cb0402082ca5b80bd00a1067e23f81dd004e06440cf41dd855215e40fa811282c707fc31086c703ba15f40848219047a058c29a839516be179417b824c843305f4084857d00be11fc26886250b8614c4207816283bb188476a821903b6001c08a853505fe2d7c0afc2010d5616dc35641159daa1884003821b03ba04540af41dd8c422d7c14f834c83b707fc31084770af2086c29a82ff16be0f2c0ed81dd0ff9086e08a84fc843311fc2688625033f02f40cf41ff83fe00f6180803c83ff1d6c3108ed503fe061410c41ff8eb6188476a81ff04332d7c35486ab08fa2f420ffc75b0a6a0b2c46383b4836b1d6c2d191770739067e028873682b327244c281a91846008458589b905de49140da89ba809b0084026816907920f840ac849f0022420c0b5c30d11510566010804d07c20f04058816b006200540018159097210fc241819f0882184c187419f87c212e421f816908fe18dc0ba83c5004e42743ec886704b611340cf88ed07ed067e1c7819e83032c2c43b8cff00d6141c33b404d8042013401081ff1316051c4c690670daa224c4488ae316162b6c5ba83d1030108264ca8159047d07fe010803103fe082408f89d713f2281c54086d5112622445948b0b070a24e4464420980ea082410c86d5112622644488b2916162a4c56d90830eca108c6a284490609086615289ce841316444e686d50576224c5858b3721061d942118e2d124106fe23f81be83ff00840ff811f13f2281c24186d5112622445858adb16ea0bbc0c041ff802a00c40b5815903fe081610486d4832f31b40cb8c5e83ff00840b58015006205640ff833900a6184413a41ff802a00c40b5815902ea0084192806718462cdc36a821d20761b544488adb00ce0a6c9b489730ae615c45c783310fe105d63ad9387030e16a42bc857d05fe07fc00341598b4618e40ac91770a6a2d7c0ba416b9392032c0b58021006208140d48985136a49144e189bb13722a0436a8221165224f2102c1a9002a26143ad89bb13721b541988891133a2b6c74d8205171e168c10783cd04fe0bb407f4209986a071630881978c1e25ba0b5c1490da9056610785a30eb645dc3f48b5f030a231c0ac414991322a4c4e189b713763a6ca2641218eb6231c5c8836480670e8421f4031806605a40108031032d022e0b583e0806300cc0b484a900420f8428e80b107920c94053843f0c8631442418f6d1152228c4568d8d16f22b6c42a908f17e20eb46d58030808b144c19440338292022c01081210066008400a86210412008436a808b0432071428e8044838b0ca40e28359139d04860908106841304a410480ea8433262c4c38327131907be1e1892d121a15b485941cf964e233c28b8cfe8117022c0a4ca23023a2644010814883030eb418b4165821251a20a4c6d5112627d458582ef140635ac0da40b3816604a2045c08b004201d2069c1ef1125022e01980d300421b5444980c30daa0c9404582191315022e36a8015029205941f1808b06920fa20b2c08b0b4d052636a889116ea2b6c4498b0b05fa107416e82450abe4164334877b06aa052470840d380420c944e482170da9030e69e81d08067008401980c302d202c425483e10a3a05941f084a902d212e41e080a70006314445488a310d22b6c1dc94331a8a15940e740c38042030c06981071446048619b899b06522772069c0c300660602061c03300420c940618a3113fe041c511899b13021b5430883c711321da426c89050f8e3cca061c033018628744bb86110da6226454980d2818700cc36a88991526030c08f8c6d00a5030e010803302421b5444c8a930436030c4ca823f98da259a061c3250186224c585851d034e33f210ec89915260214636894884371b54102c899152625ac63689c2824327e4033c06712e100ce010803302d202c425483e10a3a04840b2c5830006190c670412187c212a40b480a700061fcc6284033804200cc026c1070daa224c69e8ed880670084019804d143a26444fa811d13a61b54194889911222ca4292852715262b6c464829d0241013601080330daa224c026816503df0ce40e841658daa226c42a889115b6224c585851d07c6086c0b28357130d05964498b0b0a3a224456d889b10aa086c1f1906b043a4942026c98b0252011611f89cc8067008436a8893008a008436a889115b608140648325006601341ac80c3131900ce010820501921b54449889b10aa224456d889915262c2c19282fd009a14741ac8cfd131a281c15b82bf182207bc56a80330c1e059457b429d92522cb2061c893161614744488adb1136215410d83e3018624fc10ec08b0fe1081610289be84330d644c64217937206a41ac89ba840b00844c282cf03521b541f1889307d22c2c2b1890d0eae07bc467408b912622445858adb0eae022a0c0c6d51132224454980d315b602bc0268181047e26520c0d433047e2632069ca1d18da25da061c757135a022e0f783fb119d019e30887ef0da5013608f82e91a8900863638015802a022c0b7802100ce181c00a80b101160f2419d81690016034c24f85830196060406184b90c32) (ReplayFast.packedGroup 6 0x340bd804d038a3582026c1870e8e11fc26885a9270e153401a857f1fae027436d404580420054009800d087a03940224015805e004c3a3867b001a0054010817b009a03ac0948173023a14242aa8f890286024408f8a3d03510246075855502e617e40ec82b900a60f541768639041e0a5c0dc81c3086203fa026c013001a0244009800d0cf6008401783250e2e029c0cf817b009a17e44bb404d809a062c06f40a7802600340ee811a812328f408d404d8da6226c42a889114da224c585850d09b20fac8958905134a1fb40aa82f9045d01164dc83f1110500c64af85f9129100be009801b0196004c00d835c802701340108045002600bc08380b1133627744ff89b320861612017c013008a0084026802f02d20f2424f83e1087e16b4770402f80260114010804d005e03ac1b59142805f062c048898a8027011400a80130452004c026802102f627fc0588a0d02b200540178621006206d44c080a70aa64e1c05689ee814f260408380b10a26074441888931c5232541cf89ef08fe0e641b8831480270114010804d002602340b483c9078a0f8421f91ed089902360bd80bb0da9004e0ac8045009a00840bd802f0bce00c400a85cd036a004c0b483c907c210fc22680a7097215a404681eb03a220c47cd80ab0a2607c418a883f06e603ec0ea408d887e15a406081d10f7a05a428981f1107e22a42718c65057e1e0448488730eea187475a4013802a188404680eb0252014c0098103015b186c44140138ad211fc26885a90a0e004a046c6d50316224c448898b13462c2c56d8a6d07d607bc0e74045804200bc0268015011a056405680e9008a05ec3108b4d0346290c68b8249073e028c16a902d016103a60bd843f01d626344ab89f10a2603a2056c159011a00bc01080150c4201340858045815a041c0588045133502b600a80ad02d20f2424f858307c210fc2c28123115219a45bc86df06a902b600a819b1126224456d8b75025a03ac69580ad1c5504b628d8adb1616059484183eb0bde2c9a085cb4d14860a1468b8dcc811b008400a802f0c420134018875b00b601d404683070216109c0ac812d1bc60fd47af8433049d04b60bf875b1e7a17140ad92da82170054018802f00421d6c03a808d060e016c013847f0322042c0ac408d8c423b548d1911906aa109c00383b308ba467c2e085c90d5204cc5af407580b61d6c0c38281158601d402f811680eb188476a800706aa11dc1d986a925ce2d7c0468b2a805f01340178169079202c403a849f0b060f040b480110006420c45588a30c3e2b6c0358d4509ca13aa03ac02f078202c41e4816902b201340188015087e15a401083e10a26019c220885b010a0f140da807480cf0f841e4812d00ce0f12096c63708fe1d6c2d49387025a0c040ad907b0d5200d4158412da70e16a431b843f016215a43ad84e100061f745af8035025a1a0c45a82ab0365045643590b280eb0d4c25c4067810a05a4415876e805f01340338075027600bc4cd8995131204544c6413b82be041a017c13b1462277450689ef0576121c3078d070696224428b851916ea159c5fe856b005d04ee0b182bb0276281c36a832920ca224428c81f9164d04ee0b1813b0da9058e4eb89cf022a272a03ac067009a00542e683bb0d8e05ec03a899b028e26544c3898b131a144c54091431a720bcc0b140758d8e01d4083804593ba01144ff40758d8e01d43638165031201144fc41898d8e059402286c713e219ac11c41838c6e11fc26881bf1a520094142845f10665184023818303d105960c589cc8277224c4488b0b15b60fac8418189164d04be0f888b6818f07c44544091825e2732033c159009a00c400a80671462266c506809110e2260430880c7265a27ba063c487020e11fc31b86c713fe144c9688beb0da60dc44b2889107324e1c5ba8392812328342438107146204ec4f7860f0da6224c44c889115c62e345ba856717fa15ac04889ff0a26294c0da932f130102465188a0d13de0e942c88091018e259442b89808277283424381070d8e27fc289813b14a606c4411413b820e1b1c4ff85130c6e11fc5069387036a138422e8981073218441b892d080cf05640268031002a04ec0a38995131a0454033898882770564026803103b605940af801510e204ea0b2c04d03b6057c0ac81650daa224c564815f03ba08120b2c04d03b6057c0ac8031002a031c09dc6d5112622644488b0b15260fac0cb8a0703f2073a063c75b0b46083c8bb813b0a8a06147bf80c68277168c5af80470326074a063c20f0c721d6c003816508ee375479140918eb6131c0d78091030e078c015917702761774330820d018e001a0eec18b0191076e0188159009a076c00a80eb0ad21b1c0948485023e07742fc805283bb1d6c2d183cd036a083c8bb8b5f030a0d9c1b1827f05da0b120edc031002a056402686c700ce067e0c589f880cf1b1c1dd875b00ce144c0cf86d5112622644488b0b15262b6c8988651085e34ac6368972833f1d6c2d183cd041e2be48bb865116be19a41538b8480cf0324033415982b2032a0b2cb5f0c722bfa0b1c22106f9057e08f80eb020604563078b8921c901464e189bb0f8626da026c031002a013408a8169079202c40af81ff02c6014421f849f078a24040b2844c82bf032c08ac015009a00c40ac816300a2))))) (q (q (q (ReplayFast.packedGroup 6 0x242f3800500160f2424f850b09ba098c76a84b900aa0f147e283110195002e0098005005a06940044005800a0024009802d00b60404005846d0efa0f22005c013005a0024002805b0eb6092c03a818700162b0c03284c703c600ac07b836f012e3b54003804708ee083479a85cb006a2d82002c0090bce004c016800f000a0fbc24f85830a160f2413082630ce63b5425c8055078a00440588fc505da190ca64400f802600b40078177001e004c004802d238604041e48267078a00540658117232219d439092e6802b003c0588013001200b48e181010792099c1e284a902d20cec26d80cb022e464433a92e7076617ec30383fe801f0024009802d238604ac4c8830b0026002401691c3025626440a3810104e608b419289851336045c8c8867525ce0ecc262835513121f6c4c98c1f112603f4598840d00762a842e84009802600b4004867b0036003c13280ca801f003c004801307be00b2007c013005a002400d800f000a032a007c009002600b4125874706121d0a004c013005a092c01880090792003c1e2826704c612e424f820f0eb600542d1863902221d6c5af80ff030a2e4458b8366802b00c400483c90026003c1e28263093e1d6c13384b9087e0f04058802d06760054220860b106a01c422b401580160f2400983c504c6127c13384b9005a190400f8456801f002405883c902d2003c24f80150d8e0f84008816b1775005600483c90026003c26e84b9087e0f040588169006200b4005833b010a110430593e703d9003e004843f0026092c0168031001e00e400a802b00320f8424183c10202110430980b100060c3a00cc75b030e2b0c26381e306de03dc003809708ee2aec5af92aa802b00240658031001e1b1c004806702e9003e018875b0012004c016800b035e032a004c031002600b41258045133626544c68009045a0c8c107875b002a168c31c92c1009a003c49f82ed06ca0d7c07f818501b20f34050400f8026092c0168323045a083c3ad85a3009a051c45b88b510d251344c486c7079a05c43288b5f01fe003c0c2801917210056009803100120c8c3ad8045131a266c4ca800b13260d6c62a889911222a4c56d8d450aa615a42978fc308710026022899b131a26540188591002600b411580c100fa0024728826f011a060c4c483a50c1e0054683408d802601f4004826f1ca20304022899b131a26540188591005a08ac005835b010a262436883a5002b070400a88990ae22e340824085837e19040eb407d808a266c0a389950062004c01c81010c2201f4363898b0da2212c44c8a930412261203ec0310eb601144c6899b001601f42a985690a5e3c9203ec0451326265400980310072040430880c11336051c4c6802d045600544c485a90a0e4b0466e40458062004c135812b04ca00e44af80130256099401c875b041e00b412580450b4603d4026c2fd14f10116009826b0256099401c895d0c122f7c13590cd028500e63ad820f002600b4547839d030e2e4458b84770c72002c2638abb0b9600d492b4031802600b401883c900720f14131849f078205a40228b0b019600440d38dce808b10fc2548347016100e601c8031078202c436387e4807300c421f84a9078202c419d80390e92110201cc33b087e12a405881690072160c758943280730cec00584a90162004c01683190202183401b8c01068d00c60188995131a0e440098031132a01144cd8039132608b431c86c7131a264472b8147000a0c94833847905a60d6428e86d10eb2110c5bc8c5b0bd212da022c98d1322395c4cd8013005a08ac0608045009a2622022c99b0072264c4c88013000a0c9436383bb131a395c0a380130496419c4c5822106b2147436887590c2236345bc8967211e31c425d84b7083201fc05185e91f260b0a01cc14718aa224c44c889111362ca45498adb10aa039a018c01304d600c401c895712b62594022895e809b183c00a40458abe004c65f86c709060b4a01cc0310026001401686c7009a00e451889ef1a7a183c09c4039825608ac02282fd019201f401c82e901d6047c0818339231901f650181e7143a27948a28d24807300e450389e9243e450437783bf0e9900e603e8893116a00e4368407d8a3a01f2026c01300621b1c026810713fe0e6c69e81f1036222a44118cfd042a1252026c0310d8e0134174811f067232fa026c013025600b429f8005006200943638639041e092ca1582fd019208dc042912310a222d4026914501c5021615682b522ee04241fc809e80fb2c2c20e404d85c2143409b40458292119a01cc60f28662782018c013025609ac002802d001600c418c814312be25741518609037900c623486d1112600c45158333180100c623486d111322a4c449826b045600c40db924080630ba4075811f020600560e0814e8027004c0b48015070100863398745012611fc03e82d11701004e009800d00420232017c50d13e90056009801502de0ea200ac02f0026005401880eb02e600e456f811e8073003424390f30fb200e4081843d009a014c12d81428073183c17a4031802a004c56f8015002619ec0068021008a02440188a0713f200e44af403182f602742fc803103f625c40428aeb0a2631c204ec5f912e5024600680910a2227e44bd809d015a27a204ec1870e8e11fc26885a90a9a00d42c583628123) (ReplayFast.packedGroup 6 0x1fc07e851d1de20a844548b7904610216029825d02e501fe0b9825f028501f6515833300f327bc301860480c302140404031800a1b2401080310496006475480610c6a00e407b825100fa1f6c03c407d800a092c315847f09a202f41f288e102fa02d40b082ed01e2170c0478507075e17ec33480371709018600286c9000a0084018824b00323aa407b916b04a21b2c07a826f13a627544e68359067d00c600286c900720064010824b00c2470c01881070202049c262805100f620a454680a0806300e400c8021049601848e1807f004e019c02f87db0da2224c585807d0062029a02fc005008e017c18386bb17ba02dc1c183af11b101fe01c80190042092c03091c3098a014401587db00fa020409480eb0206045c4188f9b014601fc4148a8d0125045e09484c50206008404091c31662024e01b8a5080c3006401091c300c2041c08084c501261b444498ae3007201147744061800a1b240d480390032470c192802100c2037402e8479004e045c3ed82170da1045e00291c30122055c45486bb16f22ca4051833f279e25c2030c019238613143ed80610da1019e02982730285006600c8067022d046e0a6825902e5045e1238020822b105c4ee40678032019c1f9802081ff09bc4b84067803203fc0028039035a019c00c80c104f6011423489c30da222445ba889915262e342c88115141a27bc69e89ff074a45e45fe8ac703190456368889311222b6c44c8b8d136a16ac4fb8a0513ce0e142c88387028104464ae827113a9042e4af827113ad03fe129802081ef0534137805281eb25b44bb832712e1019e00280f50d92019a07ac6d111222b6c0fe40e788d201e69ff8bde803300640d4404d8da222445ba884b031e27e200cc04d0032272400286cb008a45a4010803701e90136002801901ce1d6c010824b00f2381c481813f030e00ac026809516c20d9415b8f5705da1d5423e8c1907d9025600286cb040e083402182ff012a48fc28a40798042006412580e700a2011429b805d92f209cc4ae4051800a12843ad81871586010c2e3853105fe3d5c1068292808715e41c44019800a039c01086c9003201e40218ef102164adc3048051079a017432880f480bb083c3ad847f15f219042618105280a1e7c2e0805d0d01010e002804300f3001400c86c9041e039c3ad8021049603dc778803b01fe11fc32080790216315495b410b92be097c4d64105800a3d5c9e893c9259607cc27840ff800a1b2407b803b00420064778846901f71b44449889916622a4c0ce40f7800a006436480e70042092c09f86cb151e2a9c17682b71eae14c423e85150aa6360a00cc0e70032272400286c9041e00ec250875b0042092c01c80f50c0e11a46ef80790cd203ec62a89f701ee281207dc9f9140e03de2b4811480871b2401d80170d9611a40bd80f5146228ac4f780fb13fd006607389c9000a008412586c9007612843ad8039003211a436888931616363c6e78507056e145408587ae80331d6c57c83cd0cd2010c28380190d4d010e0028af90cd20f34082875b008610ac07f87af172215e407b40ff856e386c4518adb048242ca03cc89311222c2c56d8dcf056e03fa021c00500864f4403c810b8af22e42082c005041e061c55381210a623d5a080c98104e6259207fc6b121b60d7a07ec9a304be255207dc513179503de0218079081213f203cc0050ce201e428040f58da2224c5859131137103be11d802081db00844a7825f133903a601d90dc81cf26fc4e480050d920c9401c89c3042e31544e040df9352097c4ad40dd92ee09cc4ad4021804206a203fc0050d96061c09480ed00fe0d0206cc4850ab214246cc86d48127260430d89ee80430014364802080df2b7c037402d8bde073a010c021012600b206bc9cb0c2a275205dc6152472473a04ac0050eb60a341498187040e08344638361000e05742be80ed0a2a025499540a7800a09dc25085150afa15e432540a18c06304a04bd2130c2a4522049c9b70c2a270203ec9b71372035c4e0407b93fe180c03d8a0c805f144c01740618142224a010c00500fa18ac04b847f014e02ec33987450126008416881cb0d621af40e68fd70e5e077c203831d02a62efc2e2405d80c201742704087800a11fc26886c90522009435183fd086a021a068c00508fe18ac26880251a52055c1d780d1011e03ba068ced5232e001a05dc0a70072272436a889311222c2c56d89b5137226ec1c380ad870a0d5a055c005034609e406e40a7808a01f404b803b20ca0adc05280a6808f18ac76a80d11bbe088c103820d008e001c21a8d02814f25ac8f289c0814b001457c82c9279102864b588631381027602d86d4812f001401c86d511262c2c364891a8123001426284790c560a8401d850700162a2c01381570d7620b416b850080fb01f40d4408d800a0a443a2847f0c82134469480251bda0ff41b486a31fae101c5ed408587ba040a03ec04500ce00b203ac31f137101c642589b880cf2d0c4e0406582f606c202dc8931616002a02ac01f0581010e002875b04ee010c0c2853517ba231c5c8404d838a27a430d897a808b1b2400240398d96001201ac2e3146100c628382a0805b497c369401f8426001200cc2ed170900562a9818080270514052400f8aae03aa005ce0519fe144c4fa4009875a1fc2002c013005a)) (q (ReplayFast.packedGroup 6 0x16401b8061001200e40328087068603b406c87ac80cb00dc02c803900e9016601b800900c202540498039109601e44ff4037800a018400486cb006e01944ff8115093a0162032c0090776019403d80bb0c12038c2ac803b234e20c445a81510421038e4e98a031352448c2b488b5064102ee4ea8a1b0ab204d2032c84b00c900de002806100121b2c1dd81ad018208ac04a80371096448c2288831116a00d40bd80e30ad20eb4101406180c202ec04040f1800a041c004827b006234a41b5811f073e0cd2073c21f123102ee00280090d9604a403e811b0daa04f4448407d800a1b2c04a811f01a63152030c00500121b2c03e806101ce180c5158115017627ba073c00500761b2c00480e701ae021c36a90651126224415e8b0b15b62dd415080ed0a4a233c077861505f628142b9848318b903be56d89a113c207941c2890c81db07244fb40e7800a00ec36580090da2224c4488b3116162b6c5ba80dd817e2f5c4ea89e7140a0e2c241905b06ad02fe2e989f680c3001400c806105220094320803109a211fc69486a307fa0da417f8dd1022501f600280610d9609ec04986d111262cc404a807d0141025600282910bc501f601d80fa80c300240308095007201f403a8087012e02be07686d480eb1b44449889116622c2c5368075054242e42d3409580c200e40468093800a0a443038ad708d10236368889316160a84866921280f311a4368889311222b6c44c8a93161627344fb89df13ea27e49e98779074e23d449a829880c3001400486cb00c201e41cd811501da016203cc00500c21904148802500121b2c00c807900f600ec04681a11f0a0adc7d190651146089c56d834f0421023603882a111522ca4042c2570232275203dc00500121b2c4e689f51346311c0ca4079800a018400486cb00ca1b444498891161629b401d82a118a2169c85c89d280cb001400486cb139a27d44d192b911222b6c25a89f080c3001400486cb077606b4055803700c21144038806505c60f5a032c065054101c690986090599019645488a316522b6c2568327015d018600486d11126030c368889311222b6c44c8a9316162ca405782a10a4a0b3416e93b3060900de4e689ff13ee27d403389f113f21b442af80cd1126224444d83ed272a2b6c42a832d05e60f9c2cd4009800a1b24004402ba44a0012010c7a30009002600280190d960c940108061021e00ac08380530262021412e863d067203ac17482e507da224456d8b75050e0022015c0050032018408780210d960b1c01b802b0fb601c431e82930126212c04a4037800a007c00c806100421b2c192813f098a18f48b486d111262cc45858037054201940474061800a1b2c00b80790102040c30a8061183d01e60028019058e005c365828d154e01740388343012e032401d8cff1152228c4568b7910aa01e403d921513ce34741d1407b8c2a0d3c4f040718da202344494021800a1b2c0108071010204c403d8103239e0186030889280f7001400c86cb0252043c0838325027e08ac262863d067203ac174811f044202fc5f283ec80e3001400c8021021e1b2c14682c700e200ac3ed86d3112622445718adb011a061c3ad829306c20bb404a807b109602de84389f0811b2c2c598832500eb007c05082a11f46484c8a48125189a0b02038c005003200843658325027e131431e9169003e1b4c4498b31161600ec150906500cb484c8868bb28043001400c86cb051a0b1c00b8aa700ba008436a80810206224c30a806196620f3a02ec005041e0b1c58283030e8e4c7a010c01901921b544498b0b0042025c15040218daa224c5858b31014200ec15087ad24261a4c2e84019800a1b2400c806100ba00840a682710285006601d802100ba0184088801918e609a200cc0050042018402e8019037618d435e8d4b0215018600286c90042017403080f70032003401b803900ca1f6c03a4065804201740308039016e006401b8a3f01ee0034125831f0c0e45a41f280bd06362382030c02100c20174032808702360064006803900e10196002802100ba018408d8019001a023401d86cb05120194451406f91522ca4034862280c30014365806100322a0c0734061803205e40378019001a00e454184690da2224c57193ff00c101be0d4800500320034365817b005e1af41cb90dc80cf27e430489f680bb011400c806f004203bc70383df004201bc077805d0032381c03380dd000a00342868b5701460a844548b7916523d6419f897281df01140d48005007201bc00c800d004203bc09f80930fb6212a077c01900723ee400c800d00de45a403840ed9126034658582a080df03440768005002e00e400c806f0d92039e07381a880b7016c36840d18032034416d800481a3089400c40b781fe2732049c70b12e1023e34b86d0810f104c06b40318c5a021c0684019804200c41238019006203ba00cc00500620064010824b0c5a083c047875b016a3bc403f80930052036c35886b31daa0414365843702fe109c79e4093800a011401d80a5079a2be401c82b71eae10dc3348ed51b9e024c46540b5800a1d6c107862d002e1b2c5478aa71eae11f421894051daa058428a407980f228aa047c08f007201140d4803b016a0a8404b90a9242502d6454885d0485024e5c1832a811f00140228031027e00e4010803101be) (q (ReplayFast.packedGroup 6 0xeb4029860906ae2752029c03f000a007c36a889115b600d400a803900ce224c585845109062dd41d6805713ad001600a846922d20064002843d00b9001600a9169041e006402d803f0072019c23486070076114401580050eb6377c05b866905da08cc230845b006a03540f08b84806b00d400a4005802a00fc01c8067001201c41508b0d000900fe00a80810c12047a00fc01500120444304810a802b01140048015007204a400c801f003601fc0e3401f802a020401c81290012050c030814d0ed6224c5988c43007e007c467403f80d600540838061029a00240a18271125a24349c1857101d5007e004801f004e0054029803f00aa00e4094814300c205343b5889d0eda226c597889315c609c40408ebd02da020c00e80cf0206028c315847f01d60ce40318fe9263607dc176836b06e22e5c46c8651105e0922035c0150012050c030814d0ed6224456d8107071603aa00fc055002a041c030814d007204a400481430ed6224456d808111262cc4621889d0eda226c5978271035a008410f90f7003e24343e288cf02da02e200fc16702964edc00f403f802a041c030814d007204a400481430ed6224456d808111262cc4621889d0eda226c42a8b2f04e204741b68055074e00fc0358053121a244440e88cf124a1edc75e406b8012050c0a68271020e06b4010810d21ed018e0b68fe70679018600a8009007200ac03f80d30da5015600a8107023e0b9c00a8a6905c900964488b7511f603aa010c2ed010a0daa00ac021001a0054004801901ca28f401d801b004a49aa01bc03d008d00ae004801900b601f4372402591262c2c8668076804300ec01c808f0da2224c58582a1024a2cc44488adb017e149402a802101422f5c03040218076002401c86d111262cc458582a1011e009405f8525024a008401580550c6a00dc4c08a2b1a7a0dda01bc03b0da2224c5858b3111222b6c00a803700c301845024037811e0024013801914da0adc2e8803706e2019446c83b105290166202806a805700e436888931662008403a8009002a00e4368889316160a8401d808f166206b405f8525024a00841dd80ab037600ac02480d90076023c368889316160a840928b310a4a233c44d8b2f112229b456d800900ca0bc410f803712ba004e009890c80570084004926b112229b44498b0b166206ec01d89dd00b22752010c0390076023c368889316160a840928b31064a031405f4015802a003401080090032006c703803902f606aa00ac015007600ac5cb809a802b00ec0108009005618d4369889311222cc456d85d3007628945159237002a3512015c01900420024192802b1c0e1b4c44c8a9317621b4c4498b31007600841ec808f221a013e0928054804300e402780210012006400d81bb00c61b4a010c0210031013e01d80cd007206b43688893113222445948b0b15262b6c15080bb0a4a03645cb804e81b32e5c51540bb801225544e689ff13ee02ec4fc40cd8072006419280c900761b44047889316160a8429380c58a4a015204dc009145648dc088809a817709c40664009808a002200fc01f018900163428004816f1ebc00240ad81b6001204ac01f0eb1024e7198004802f005c002408d8ce20012044c6a30009021e9e48004810b46cc002407d84ee001203dca5d000901be00f808880b70b1c002402f85b20012011c28b0009003e13c800480170a3400240098046006407280190046006c00680090016046c007400b80120064011801b001a1c5c01d806f0ce61dc401c802f1a7a002c02d807b013a228c30382270ffe075407c8de911a501ee04e808700b501be01180090032006c0068039007601bc005405795b6281c05689f88047011402b80390012020401180f700a6034c7a940578046015c3ed800900721b444498b3100eb0284368889311222dd456d8b0b166200ec06e40578046002401c8057147e1b544498075024e27fc5158b0b166200ec24581d080eb00e40048a3f0daa224c4488adb16162cc401d906500ea013403d807995b628fc30b896d12d201e44b9407580762b6c0048a3f017e01d403dc9d51356281403cc375015901d65368009147e016401b806595b62694030c38507160d5a02cc037133d015e00c803900460024018916900b2015c5154059a2d21b444498b0b054245a436888931662224456d889915262ca401d80bf0a4a14dc027c9d5144a0d44182404d92e2185c4fb4031800a18ac0184037803e33fc092910d1fa20b02018c3e506220eda012c0390119008e00480c100c200940a68081020e00c408186150da2224456d8a6d16ea008c01b811b06d605cc8a180e6806f00143658129090a0254075856905bd00c6018802501e20202018c025023a041c0408061001201f408d836b04f9009600280610d9600940188a2b13de27fc30a884a8063001436580090062024c0768087031500c601886d111222b6c42580050d9600244e689a305e202da018c0050d9602540264025800a00dc3658061004a1904268847f07fa0dc4018804f13fe144c86c8a0c80630014320847f09a200941fe8371006209ec365800900ce144c7838ae311260212027c0050d9600c413d81ad00121b444498899112222745498adb0eda448c4e689f7134627e40118259009d00de0028061006e016451589ef0c2a212c36589fe80b3) (ReplayFast.packedGroup 5 0x4c84a4001800a0f0405880090072127c001843f07c2120c00083c50756088400dc911000a001c1f084830442004440d8015054222a44558d8d0c3e01646424015800e14942938904800300141e080010072004421f833b07c202c40018c0f0882190400a81bf1a5214ec2bc8369153e044a00ac0050fc9004e2b985711221002600280130012000400d80b1000a001c1e080150675006e002805b0eb602c41ce80b700060f1417682fd089a00e41f0843f0ad232a200cc005000e02c40018cdc8027001400383c1067602c400480390002004c00ad3890971004e00280030022016c1f0875b06760f041078087073a02dca2081850466010c21f8c0f088219045d4948d09fa14c40464009800a001c05884a9000200e41f0851d0012034445a400980b6001487f83c0800f05a4002c0070032001400d817301ca04740048013001a050c0a68271004a1b52002c045000e004c00280150262020430a8103015605cc010814d0012050c075876b015208d2009c0450026001c00c8005147a041c0048143002a04c40cc803904be02ca009c019000a28f401f4007808a001c00280090032004c0068a3d01ca007a009c007002a1f6c0048127007600e4026802b0c6a1eb483286d5015e004c44988910a0e04942898b0b005a01e4079402d800a00543038019047a0f92015c007002a00e40268009000a00ec09387db004e00640158e070f5a02bc28980370027004c00a401f8c6a0054057850d0027286c30b8976800f011400280090032001c0068a3d01ca00ec00d81bb00720272003c005002a00e40038013005a02ac06b80ed003e144c01a402d801206ec70980af1126224428983450a322c2c56d802d13fd004e0038039002a004c06b80ed003e09c40578507012e149429388cf00920bac00f876b11222b6c4498b0b002a019407782f10c2a2e3c02a8a04809300640368004802700ec0038009000a00e40d683bb015606ec70980af20ca224c448889b024a2c2c5368b2f00a6149402788cf0092030c0048adb00ca0bc45c7821f0026255c02ac38b1259013e00481bb015e149401d804f20c9014e0048955139a27fc67589f0800f001401c801901922354003803f0a2602bc00f801500124adc12f80e0807f005430380050032016c159824d013e024c76a8c610851001e00c800511aa00e4064805b001202940038513054202bc4518ef10506037a003c019000a02f449d8233000e042403d403584e202ba00fc0150012257430a8952800b011400a803f0072019c002801f006a003428980ae806b001400f8015007e00e403380350daa224c4488b0b15b62dd42288483070a)))) (q (q (ReplayFast.packedGroup 4 0x233c00bc005093e02c402a80988027001400080310195003e0038005095200e4006800b093e0f8428e82a111462b6c4568855000e00141f084a90a3a02c421f86430116333482c400b800a001c19d8039001e10fc0058013088200a400c8017097100663ad8039000218b4011820f015a022435882ff11963b52009c0050016003c0008013004e011c01e80ca8027003c000800b0072029457c83cd005e3b545df88ca8017001c002843f001e0cec01c8001001602d425c80130882005e30c803b06fd004e005847f270e16a45328042801f001c002800f007215ec254800d01620cec1f0803b222d003e002800700720f84254851d001a003c22683250162004c1e2843f0c86413c5bc80948027001400380010c5600e41f084a90a3a003419280b1002e10fc3218483012a2de469784b6801f001401c800100fa003c028843f238612e4013805f00e6141c053400f800e001401c800f0af61104254833b07c200048e184b90c3247a2007c007000a00e41f084a90a3a000404884c5115222b41e28855087e190c47440098002003c7544001800a00040b78007000a0004008800d006612a2001c01100d100060228005087e02c40008569090e0102000c005087e0f0419d80b100720f8400180010972183400480190ae615c400d4009802a) (ReplayFast.packedGroup 3 0x120c0638016803300140038039001a02c4005849f002610fc1e283e109060eac00484b904da0cec00c801b003e22a44578d8d0eda3fa402588ce803f001c14788c3119d006e496812f1ae9006600280110676440c00bc005000e00e400680b10016127c1f080cb0022373c4618939056e10ec14a4013800a00340058039018210fc009857b0032001400383e100361494293800507c2120c48488cf0f2a005c45b8d8d00de125a00cc005087e00e41f08013088215ec241833b0022002425c861904a9004e0028039087e002c00980190037001400383e1090603a200cc005000e00e41f0843f090600342928527025e)) (q (ReplayFast.packedGroup 2 0x7430c85df0a4a218440c83d3002a207a000c00500260f14005849f001212e4136800d016200e41f0843f09060eac19d801906f2005c00088a9114622bc6c68adb0eda3fa459d8d74800300140038001001e0024065847f0c5600641b88399076216d41d780111b9e0adc04f82ae802f001401c83e1087e) (q (ReplayFast.packedGroup 1 0x1421f8013078a0004226800b037600342d6803907c2120c1de4001800a001c21f803900260f14007859106760f8400484b900220004220857b00e6) (ReplayFast.packedGroup 0 0x45000e001401c83e10006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h59 h64 h107 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1193 120),(R Z4123 u107 107),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u53 Z1860 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,Z1407,Z2059,(R Z2858 u117 117)⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,Z1563,(R (R Z2325 u105 105) u125 125),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,(R Z1719 u2 2),Z2418,Z3378⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3696,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1295 u18 18) u58 58),Z4145,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,(R u6 Z1924 6),(R u120 Z2674 120)⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,Z1423,Z2156,(R u120 Z2901 120)⟩,⟨⟨(R u6 Z650 6),Z3991,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1585,Z2343,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z931,Z4065,Z931,Z931⟩,Z1751,Z2463,Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3739,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),(R u120 Z2692 120)⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,(R (R Z1502 u22 22) u29 29),(R Z2196 u59 59),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1615,Z2366,Z3296⟩,⟨⟨Z983,(R Z4083 u29 29),Z983,Z983⟩,Z1803,Z2482,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3782,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1386,(R u71 Z2004 71),(R u120 Z2792 120)⟩,⟨⟨Z560,Z3936,Z560,Z560⟩,Z1523,Z2276,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1636,Z2389,Z3320⟩,⟨⟨(R u70 Z1100 70),(R Z4103 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1833,Z2586,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,(R Z4129 u107 107),Z1200,Z1200⟩,Z1880,Z2649⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3839,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1411,Z2117,(R u120 Z2889 120)⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,Z1567,Z2330,(R u122 Z3195 122)⟩,⟨⟨Z786,Z4051,Z786,Z786⟩,Z1724,(R Z2430 u107 107),Z3385⟩⟩,⟨⟨⟨Z189,Z3712,Z189,Z189⟩,⟨(R Z1316 u89 89),Z4151,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1940 70),(R u120 Z2678 120)⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,Z1457,Z2161,(R u120 Z2906 120)⟩,⟨⟨(R u70 Z664 70),(R Z3995 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1589,Z2351,Z3257⟩,⟨⟨(R Z947 u81 81),Z4069,(R Z947 u81 81),(R Z947 u81 81)⟩,(R (R Z1768 u3 3) u33 33),Z2467,Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3754,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),(R u53 Z2703 53)⟩,⟨⟨Z532,Z3908,Z532,Z532⟩,Z1509,Z2263,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1620,Z2371,Z3300⟩,⟨⟨Z993,(R Z4089 u29 29),Z993,Z993⟩,Z1812,Z2486,Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3787,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1390,Z2022,Z2806⟩,⟨⟨Z571,Z3944,Z571,Z571⟩,Z1532,Z2281,Z3098⟩,⟨⟨Z746,Z4033,Z746,Z746⟩,(R u65 Z1670 65),Z2394,Z3335⟩,⟨⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1838,Z2600,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1210,Z4133,Z1210,Z1210⟩,Z1905,Z2656⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,Z1415,Z2135,(R u120 Z2893 120)⟩,⟨⟨(R Z630 u69 69),Z3983,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1572,Z2334,(R u122 Z3202 122)⟩,⟨⟨Z882,Z4055,Z882,Z882⟩,Z1733,Z2435,Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3718,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4157,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R (R Z1478 u85 85) u125 125),Z2183,(R u120 Z2910 120)⟩,⟨⟨(R u70 Z673 70),Z3999,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1599,Z2357,(R Z3261 u125 125)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4075,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1778,Z2471,Z3469⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3759,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1378,(R u71 Z1991 71),Z2753⟩,⟨⟨(R Z551 u44 44),Z3916,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1513,Z2267,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4019,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1624,Z2381,(R u120 Z3305 120)⟩,⟨⟨Z999,Z4093,Z999,Z999⟩,(R Z1824 u44 44),(R (R Z2562 u49 49) u58 58),Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3795,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1394,(R u120 Z2040 120),Z2823⟩,⟨⟨Z576,(R Z3952 u29 29),Z576,Z576⟩,Z1541,Z2300,(R u57 Z3111 57)⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1693,Z2399,Z3351⟩,⟨⟨(R u71 Z1155 71),(R Z4113 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1843,(R (R Z2619 u19 19) u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4139,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,Z1419,(R Z2142 u58 58),(R u120 Z2897 120)⟩,⟨⟨(R u6 Z642 6),(R Z3987 u29 29),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1578,Z2339,Z3231⟩,⟨⟨(R Z894 u81 81),Z4061,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1743,(R Z2459 u64 64),Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3724,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1353,Z1952,(R u120 Z2686 120)⟩,⟨⟨(R Z522 u107 107),Z3884,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1493,(R Z2192 u44 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u70 Z679 70),Z4003,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1611 u64 64),Z2361,(R u120 Z3292 120)⟩,⟨⟨Z978,(R Z4079 u29 29),Z978,Z978⟩,(R Z1798 u107 107),Z2476,Z3473⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3775,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1382,(R u71 Z1999 71),Z2770⟩,⟨⟨Z556,Z3924,Z556,Z556⟩,Z1518,(R Z2271 u107 107),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4023,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1628,Z2385,Z3309⟩,⟨⟨Z1003,Z4099,Z1003,Z1003⟩,Z1828,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3574⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3805,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1403,Z2048,(R u120 Z2840 120)⟩,⟨⟨Z580,(R Z3960 u107 107),Z580,Z580⟩,(R (R Z1558 u23 23) u29 29),Z2311,Z3158⟩,⟨⟨Z766,Z4041,Z766,Z766⟩,Z1710,Z2410,Z3372⟩,⟨⟨(R (R (R Z1186 u22 22) u23 23) u56 56),Z4117,(R (R (R Z1186 u22 22) u23 23) u56 56),(R (R (R Z1186 u22 22) u23 23) u56 56)⟩,Z1849,Z2639,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,(R Z4124 u107 107),Z1194,Z1194⟩,(R u53 Z1866 53),(R Z2645 u123 123)⟩,⟨⟨Z434,Z3833,Z434,Z434⟩,Z1408,(R u57 Z2067 57),(R u120 Z2886 120)⟩,⟨⟨Z616,Z3974,Z616,Z616⟩,Z1564,(R (R Z2327 u105 105) u125 125),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,Z1720,Z2422,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3707,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1312,Z4146,Z1312,Z1312⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,Z1424,(R u122 Z2157 122),(R u120 Z2902 120)⟩,⟨⟨(R u6 Z651 6),Z3992,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1586,Z2345,(R Z3237 u59 59)⟩,⟨⟨Z933,Z4066,Z933,Z933⟩,Z1752,Z2464,Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3742,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1968 7),Z2693⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,(R (R Z1505 u22 22) u29 29),Z2260,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1616,Z2367,Z3297⟩,⟨⟨Z984,(R Z4084 u29 29),Z984,Z984⟩,Z1805,Z2483,Z3515⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3783,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1387,Z2005,(R u120 Z2793 120)⟩,⟨⟨Z562,Z3938,Z562,Z562⟩,Z1528,Z2277,(R u122 Z3093 122)⟩,⟨⟨Z735,Z4030,Z735,Z735⟩,Z1637,Z2390,Z3328⟩,⟨⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1834,(R u122 Z2587 122),Z3582⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3642,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u120 Z1202 120),(R Z4130 u107 107),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1883,Z2650⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3840,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1412,Z2122,(R u120 Z2890 120)⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1569,Z2331,(R u122 Z3197 122)⟩,⟨⟨Z787,Z4052,Z787,Z787⟩,Z1727,(R Z2431 u107 107),Z3386⟩⟩,⟨⟨⟨Z190,Z3713,Z190,Z190⟩,⟨Z1322,Z4152,Z1322,Z1322⟩,(R u70 Z1941 70),(R u120 Z2679 120)⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R (R Z1475 u85 85) u89 89),(R u122 Z2162 122),(R u120 Z2907 120)⟩,⟨⟨(R u70 Z667 70),(R Z3996 u107 107),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1590,Z2353,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z950 u81 81),Z4070,(R Z950 u81 81),(R Z950 u81 81)⟩,(R (R Z1769 u3 3) u33 33),Z2468,Z3443⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3756,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1375,(R u7 Z1977 7),(R u53 (R u21 Z2704 21) 53)⟩,⟨⟨Z533,Z3910,Z533,Z533⟩,Z1510,Z2264,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1621,Z2377,(R u120 Z3301 120)⟩,⟨⟨Z994,Z4090,Z994,Z994⟩,(R Z1820 u44 44),Z2487,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3789,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1391,(R Z2034 u56 56),(R u53 Z2817 53)⟩,⟨⟨Z572,Z3946,Z572,Z572⟩,Z1533,Z2287,(R Z3103 u123 123)⟩,⟨⟨Z749,(R Z4034 u29 29),Z749,Z749⟩,(R u65 Z1673 65),Z2395,Z3337⟩,⟨⟨(R u71 Z1144 71),Z4110,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,(R (R Z2615 u49 49) u59 59),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,(R u6 Z1912 6),Z2657⟩,⟨⟨Z457,Z3859,Z457,Z457⟩,Z1416,(R (R Z2138 u44 44) u58 58),(R u120 Z2894 120)⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1573,Z2335,(R u122 Z3203 122)⟩,⟨⟨Z884,Z4056,Z884,Z884⟩,Z1736,Z2437,Z3413⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3719,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z4165,(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R (R Z1346 u19 19) u25 25) u59 59)⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2185,(R u120 Z2911 120)⟩,⟨⟨(R u70 Z674 70),Z4000,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1601,Z2358,(R Z3262 u123 123)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4076,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1784,Z2473,Z3470⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3760,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1379,(R u71 Z1993 71),(R u53 Z2758 53)⟩,⟨⟨(R Z552 u44 44),Z3918,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1514,Z2268,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4020,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1625,Z2382,Z3306⟩,⟨⟨Z1000,Z4094,Z1000,Z1000⟩,(R Z1825 u44 44),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3799,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1395,Z2042,(R u120 Z2837 120)⟩,⟨⟨Z577,Z3954,Z577,Z577⟩,Z1544,Z2302,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z760,(R Z4038 u107 107),Z760,Z760⟩,Z1704,Z2401,Z3352⟩,⟨⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1846,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4140,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,Z1420,(R (R Z2143 u44 44) u58 58),(R u120 Z2898 120)⟩,⟨⟨(R u6 Z644 6),(R Z3988 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1579,Z2340,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z895 u81 81),Z4062,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1744,(R (R Z2460 u44 44) u64 64),Z3425⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3733,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1354,Z1958,Z2689⟩,⟨⟨(R Z524 u107 107),Z3885,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1494,(R (R Z2193 u44 44) u59 59),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z682,Z4004,Z682,Z682⟩,(R Z1612 u64 64),Z2362,Z3293⟩,⟨⟨Z979,(R (R Z4080 u29 29) u107 107),Z979,Z979⟩,Z1799,Z2477,Z3508⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3776,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1383,(R u71 Z2000 71),(R (R Z2779 u22 22) u56 56)⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,Z1519,(R Z2272 u107 107),(R u122 Z3089 122)⟩,⟨⟨(R u71 Z727 71),Z4024,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1629,Z2386,(R u120 Z3310 120)⟩,⟨⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,(R u122 Z2578 122),Z3575⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3806,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1404,(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3962,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,(R (R Z1560 u23 23) u29 29),Z2317,Z3167⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,(R (R Z1715 u2 2) u33 33),Z2411,Z3373⟩,⟨⟨(R (R (R Z1187 u22 22) u23 23) u56 56),Z4120,(R (R (R Z1187 u22 22) u23 23) u56 56),(R (R (R Z1187 u22 22) u23 23) u56 56)⟩,Z1850,(R (R Z2641 u113 113) u123 123),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1196 120),(R Z4125 u107 107),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1874 u5 5) u33 33),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z437,Z3835,Z437,Z437⟩,Z1409,(R u57 Z2070 57),(R u120 Z2887 120)⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,Z1565,(R (R Z2328 u105 105) u125 125),(R Z3183 u58 58)⟩,⟨⟨Z781,(R Z4049 u29 29),Z781,Z781⟩,Z1721,Z2424,Z3382⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,⟨(R u122 Z1313 122),Z4147,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨Z480,Z3874,Z480,Z480⟩,Z1425,(R u122 Z2159 122),(R u120 Z2903 120)⟩,⟨⟨(R u6 Z653 6),Z3993,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1587,Z2346,Z3245⟩,⟨⟨Z942,(R Z4067 u107 107),Z942,Z942⟩,Z1754,Z2465,Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1971 7),Z2697⟩,⟨⟨Z529,Z3904,Z529,Z529⟩,(R (R Z1506 u22 22) u29 29),Z2261,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1618,Z2368,(R u120 Z3298 120)⟩,⟨⟨Z985,(R Z4087 u29 29),Z985,Z985⟩,Z1806,Z2484,Z3545⟩⟩,⟨⟨⟨Z315,Z3784,Z315,Z315⟩,Z1388,Z2011,(R u120 Z2794 120)⟩,⟨⟨Z567,Z3941,Z567,Z567⟩,Z1529,Z2278,(R u122 Z3094 122)⟩,⟨⟨Z739,Z4031,Z739,Z739⟩,Z1638,Z2392,Z3331⟩,⟨⟨(R u70 Z1103 70),Z4105,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,(R Z2590 u113 113),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u120 Z1204 120),(R Z4131 u107 107),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1889,Z2651⟩,⟨⟨Z448,Z3841,Z448,Z448⟩,Z1413,Z2124,(R u120 Z2891 120)⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1570,Z2332,Z3198⟩,⟨⟨Z789,(R Z4053 u107 107),Z789,Z789⟩,Z1730,(R Z2433 u107 107),Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3715,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1328,Z4155,Z1328,Z1328⟩,(R u70 Z1944 70),(R u120 Z2680 120)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3878,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),(R u122 Z2163 122),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z668 70),Z3997,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1593,Z2354,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z951,Z4071,Z951,Z951⟩,Z1773,Z2469,Z3445⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3757,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1376,(R u7 Z1978 7),(R u53 (R u21 Z2715 21) 53)⟩,⟨⟨Z538,(R Z3912 u29 29),Z538,Z538⟩,Z1511,Z2265,(R u122 Z2998 122)⟩,⟨⟨(R u7 Z706 7),Z4017,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1622,Z2379,Z3303⟩,⟨⟨Z995,Z4091,Z995,Z995⟩,(R Z1821 u44 44),Z2541,Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3792,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1392,(R Z2035 u56 56),(R u53 Z2818 53)⟩,⟨⟨Z574,Z3948,Z574,Z574⟩,Z1534,Z2297,(R u57 Z3106 57)⟩,⟨⟨Z751,Z4035,Z751,Z751⟩,(R u65 Z1679 65),Z2396,Z3339⟩,⟨⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1841,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1281,Z4137,Z1281,Z1281⟩,(R u6 Z1914 6),Z2661⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,Z1417,(R (R Z2140 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨(R u6 Z638 6),Z3985,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1575,Z2336,(R Z3208 u125 125)⟩,⟨⟨Z886,Z4057,Z886,Z886⟩,Z1741,(R (R Z2456 u44 44) u64 64),Z3415⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3721,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1347 u19 19) u59 59),Z4166,(R (R Z1347 u19 19) u59 59),(R (R Z1347 u19 19) u59 59)⟩,(R u70 Z1950 70),(R u120 Z2684 120)⟩,⟨⟨Z506,Z3882,Z506,Z506⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2188,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z676 70),Z4001,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1609 u64 64),Z2359,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z976 u19 19),(R Z4077 u29 29),(R Z976 u19 19),(R Z976 u19 19)⟩,(R Z1794 u107 107),Z2474,Z3471⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3762,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1380,(R u71 Z1994 71),(R u53 Z2759 53)⟩,⟨⟨(R Z553 u44 44),(R Z3920 u107 107),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1516,Z2269,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4021,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1626,Z2383,(R u120 Z3307 120)⟩,⟨⟨Z1001,Z4095,Z1001,Z1001⟩,Z1826,(R (R Z2564 u18 18) u49 49),Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3801,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1400,(R u120 Z2043 120),(R u120 Z2838 120)⟩,⟨⟨Z578,Z3956,Z578,Z578⟩,Z1553,Z2304,(R u57 Z3117 57)⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,Z1705,Z2404,Z3353⟩,⟨⟨(R Z1158 u85 85),Z4115,(R Z1158 u85 85),(R Z1158 u85 85)⟩,Z1847,Z2627,Z3613⟩⟩⟩,⟨⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z4141,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R u6 Z1921 6),(R Z2668 u56 56)⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,Z1421,Z2154,(R u120 Z2899 120)⟩,⟨⟨(R u6 Z647 6),Z3989,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1581,Z2341,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z896 u81 81),(R Z4063 u29 29),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1745,(R (R Z2461 u44 44) u64 64),Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3735,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1356,(R u7 Z1962 7),(R u120 Z2690 120)⟩,⟨⟨(R Z525 u107 107),Z3886,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1497,(R (R Z2194 u44 44) u59 59),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R Z1613 u64 64),Z2363,Z3294⟩,⟨⟨Z981,(R Z4081 u29 29),Z981,Z981⟩,Z1800,Z2478,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3778,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1384,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨Z558,Z3928,Z558,Z558⟩,Z1520,(R Z2273 u107 107),(R u122 Z3090 122)⟩,⟨⟨(R u71 Z729 71),Z4025,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1634,Z2387,Z3313⟩,⟨⟨(R u70 Z1097 70),Z4101,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,(R u122 Z2581 122),Z3577⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3817,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1405,(R u120 Z2051 120),Z2849⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,Z1561,(R (R Z2323 u105 105) u125 125),Z3178⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,(R (R Z1716 u2 2) u33 33),Z2412,Z3375⟩,⟨⟨Z1190,Z4121,Z1190,Z1190⟩,Z1851,(R (R Z2642 u113 113) u123 123),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1198 120),(R Z4126 u107 107),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1879,Z2647⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,Z1410,(R u57 Z2076 57),(R u120 Z2888 120)⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1566,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,Z1722,(R Z2429 u107 107),Z3384⟩⟩,⟨⟨⟨Z188,Z3710,Z188,Z188⟩,⟨(R u122 Z1314 122),Z4150,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,Z1427,(R u122 Z2160 122),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1588,Z2348,Z3247⟩,⟨⟨(R Z945 u81 81),Z4068,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1763,Z2466,Z3439⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3749,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1373 u123 123),(R u7 Z1974 7),(R u53 Z2702 53)⟩,⟨⟨Z530,Z3906,Z530,Z530⟩,Z1508,Z2262,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u7 Z700 7),Z4014,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1619,Z2369,(R u120 Z3299 120)⟩,⟨⟨Z986,(R Z4088 u29 29),Z986,Z986⟩,Z1811,Z2485,Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3786,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1389,Z2016,(R Z2804 u117 117)⟩,⟨⟨Z570,Z3942,Z570,Z570⟩,Z1530,Z2279,Z3096⟩,⟨⟨Z745,Z4032,Z745,Z745⟩,Z1639,Z2393,Z3333⟩,⟨⟨(R Z1105 u85 85),Z4106,(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1837,Z2594,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u120 Z1207 120),Z4132,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R Z1901 u69 69) u117 117),Z2655⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1414,Z2126,(R u120 Z2892 120)⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1571,Z2333,(R u122 Z3201 122)⟩,⟨⟨Z791,Z4054,Z791,Z791⟩,Z1731,(R Z2434 u107 107),Z3390⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3716,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z4156,(R (R (R Z1344 u19 19) u25 25) u59 59),(R (R (R Z1344 u19 19) u25 25) u59 59)⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z3879,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R (R Z1477 u89 89) u125 125),(R Z2165 u105 105),(R u120 Z2909 120)⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1595,Z2356,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4074,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1775,Z2470,Z3446⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3758,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1377,(R u71 Z1988 71),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨(R Z550 u44 44),Z3914,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1512,Z2266,Z3052⟩,⟨⟨(R u71 Z714 71),(R Z4018 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1623,Z2380,(R u120 Z3304 120)⟩,⟨⟨Z998,(R Z4092 u107 107),Z998,Z998⟩,(R Z1823 u44 44),Z2553,Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3793,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1393,Z2038,(R u53 Z2820 53)⟩,⟨⟨Z575,Z3950,Z575,Z575⟩,Z1540,Z2299,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,(R (R Z1687 u105 105) u113 113),Z2398,Z3341⟩,⟨⟨(R u71 Z1153 71),Z4112,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1842,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1290 u18 18) u25 25),Z4138,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,Z1418,(R (R Z2141 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u6 Z641 6),Z3986,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1576,Z2337,Z3211⟩,⟨⟨(R Z892 u81 81),Z4060,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1742,(R (R Z2458 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3722,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R (R Z1348 u19 19) u25 25) u59 59),Z4167,(R (R (R Z1348 u19 19) u25 25) u59 59),(R (R (R Z1348 u19 19) u25 25) u59 59)⟩,(R u70 Z1951 70),(R u120 Z2685 120)⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1481,(R (R Z2191 u44 44) u59 59),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z677 70),Z4002,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1610 u64 64),Z2360,Z3291⟩,⟨⟨(R Z977 u18 18),(R Z4078 u29 29),(R Z977 u18 18),(R Z977 u18 18)⟩,(R Z1797 u107 107),Z2475,Z3472⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3763,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1381,(R u71 Z1997 71),(R u53 Z2761 53)⟩,⟨⟨Z554,Z3922,Z554,Z554⟩,Z1517,(R Z2270 u107 107),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z723 71),(R Z4022 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1627,Z2384,(R u120 Z3308 120)⟩,⟨⟨Z1002,Z4096,Z1002,Z1002⟩,Z1827,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3572⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3803,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1402,(R u120 Z2045 120),(R u120 Z2839 120)⟩,⟨⟨Z579,Z3958,Z579,Z579⟩,(R (R Z1555 u23 23) u29 29),Z2306,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z763,Z4040,Z763,Z763⟩,Z1707,Z2406,Z3359⟩,⟨⟨Z1163,Z4116,Z1163,Z1163⟩,Z1848,Z2630,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3690,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z4144,(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R (R Z1294 u18 18) u25 25) u58 58)⟩,(R u6 Z1923 6),(R Z2670 u56 56)⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,Z1422,(R u122 Z2155 122),(R u120 Z2900 120)⟩,⟨⟨(R u6 Z648 6),Z3990,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1584,Z2342,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z929,Z4064,Z929,Z929⟩,Z1746,Z2462,Z3428⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3737,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1365,(R u7 Z1965 7),(R u120 Z2691 120)⟩,⟨⟨(R Z526 u107 107),Z3898,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1500,(R (R Z2195 u44 44) u59 59),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1614,Z2365,(R u120 Z3295 120)⟩,⟨⟨Z982,(R Z4082 u29 29),Z982,Z982⟩,Z1802,Z2479,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3780,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1385,(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨Z559,Z3934,Z559,Z559⟩,Z1522,(R Z2274 u107 107),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1635,Z2388,Z3318⟩,⟨⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1832,(R u122 Z2585 122),Z3578⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,Z1406,(R u120 Z2054 120),Z2850⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,Z1562,(R Z2324 u105 105),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,(R (R Z1718 u2 2) u33 33),Z2416,Z3376⟩,⟨⟨Z1191,Z4122,Z1191,Z1191⟩,Z1852,(R Z2643 u113 113),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
