import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 17046683655) (lf 127005875314855) (lf 127005875314855)) (lf 111063963566275) (lf 1153045214564843680)) (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 12214403126) (lf 12685025453) (lf 12685025453)) (lf 6241755211) (lf 136905372803303)) (node (node (lf 828750302433935496) (lf 3490145) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638441930791) (lf 128657893703776) (lf 34638441930791) (lf 34638441930791)) (lf 5704818709) (lf 13503516619794991923246)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107357) (lf 121510733455565) (lf 2072701))) (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 14630469649) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026932878448541828) (lf 59930162520101)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 16108044394) (lf 66524279136309) (lf 66524279136309)) (lf 122060220711062) (lf 9372026984762366017710)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 53332690034767) (lf 70927023726655))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 17046683665) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 1892455)) (node (node (lf 12147925139) (lf 3162443) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 16643981384) (lf 132503030849705) (lf 132503030849705)) (lf 13893198023) (lf 68726792478765)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 51133398278219) (lf 141303419314353)) (node (node (lf 88255274378863047984037892) (lf 17046741118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819341489) (lf 123710025195679) (lf 1729453183866994784))) (node (node (node (lf 918828892453732484) (lf 3408169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 5839167571) (lf 139104396091565)) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 53332555816989) (lf 17181909224)) (node (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 1153025970829459632) (lf 6510338141) (lf 17249018081)))) (node (node (node (node (lf 286739) (lf 3293449) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 12080021521) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 139273) (lf 3408183) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 101165808402568) (lf 3342691) (lf 101165808402568) (lf 101165808402568)) (node (lf 11437233557518980268054) (lf 139653010145376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14765695124) (lf 132507192090831)) (node (node (lf 1319071) (lf 12080021509) (lf 1319071) (lf 1319071)) (lf 16980091061) (lf 139103322218709) (lf 1711438235534458972))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 15301640209) (lf 128104984289447) (lf 128104984289447)) (lf 1630279) (lf 13134550210374361710628)) (node (node (lf 82814444134824463330082835) (lf 3309887) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 16107651130) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 3441003) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 16644964472) (lf 12416639157) (lf 12416639157)) (lf 8120885333) (lf 132507192107217)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 69825498701903) (lf 1720445434923302974))) (node (node (node (lf 756683911430455428) (lf 3457315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 1035945575395639430) (lf 13208364209916567371814)) (node (node (lf 117110136283283) (lf 3457357) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 119860995244116) (lf 16174686381) (lf 16174686381)) (lf 16040845519) (lf 13429788191944845393964)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 1515689) (lf 50033349713947) (lf 8892402629997261095088)) (node (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 12819308705) (lf 140202833862863) (lf 141304358969569))) (node (node (node (lf 253959) (lf 3195179) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 116560312827956) (lf 7315234859) (lf 7315234859)) (lf 129206509478091) (lf 57731273498665)) (node (node (lf 14429708439) (lf 3342681) (lf 14429708439) (lf 14429708439)) (node (lf 11363464596172608782372) (lf 138552827412566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6107619411) (lf 9298240007368016167084)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 68725718605901) (lf 140754200363192)) (node (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 1153024871049330848) (lf 6510321745) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 1187977) (lf 3211577) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 16107618358) (lf 3288719399) (lf 3288719399)) (lf 14832738507) (lf 1080992019110461608)) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (lf 1761367) (lf 132507192058031)) (node (node (lf 15100813469) (lf 12482723845) (lf 15100813469) (lf 15100813469)) (lf 9298010295745849426076) (lf 139103053717709) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 15704342545) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 84672462880915) (lf 3457347) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 14227767368) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639145) (lf 139654620758136) (lf 12416639145) (lf 12416639145)) (lf 6510256201) (lf 132507191877809)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 69825364451359) (lf 17114587327))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 7047028805) (lf 131407277777095)) (node (node (lf 117110136348821) (lf 3162451) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 12765561280206010400794) (lf 811091)) (node (node (lf 125905692598437) (lf 12214919222) (lf 125905692598437) (lf 125905692598437)) (lf 17248542881) (lf 122610245099679) (lf 17249067233))) (node (node (node (lf 647199) (lf 3522861) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 125356405981236) (lf 4094009381) (lf 4094009381)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 118209782145171) (lf 3490139) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 126458467762266) (lf 101716973625493) (lf 101716973625493)) (lf 6107586579) (lf 1957999)) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 68725987057693) (lf 2072763)) (node (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 123710025113761) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 14227767313) (lf 57728185999397) (lf 57728185999397)) (lf 125907840311491) (lf 1876069)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 12482838586) (lf 4228243499) (lf 4228243499)) (lf 15906513101) (lf 1925227)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 16108011622) (lf 855785096552431766) (lf 855785096552431766)) (lf 122609976533143) (lf 131407411994799)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 9298154428528259072156) (lf 16980484285))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217785703672605851654) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 15301640264) (lf 26941189365801) (lf 26941189365801)) (lf 14027448523) (lf 68726792478821)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 1549291054145634376) (lf 141303419347153)) (node (node (lf 29140078370853) (lf 16644087928) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 105785658228184424395685918) (lf 70927023841401))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663051) (lf 130857454854342)) (node (node (lf 47832446984211) (lf 3375445) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 132506252353741) (lf 139104396091621)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 34638576050203) (lf 1810525) (lf 2039929)) (node (node (lf 8412490009117514285188) (lf 14227767303) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248526513) (lf 9371954918371161129118) (lf 17249050865))) (node (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 136351522422836) (lf 11879686315) (lf 11879686315)) (lf 1053962173263995074) (lf 13282196222757233557544)) (node (node (lf 10134659209) (lf 3342685) (lf 10134659209) (lf 10134659209)) (node (lf 101167217803412) (lf 138553095848026) (lf 101167217803412) (lf 101167217803412)) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 14966579355) (lf 3178881) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 123709890978005) (lf 1925339)) (node (node (lf 100616656707747) (lf 16643981319) (lf 100616656707747) (lf 100616656707747)) (lf 97322144410151951708749891) (lf 1153045214564942032) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 1153045214430625952)) (node (node (lf 1695903) (lf 3506485) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 87970997764232) (lf 3514795) (lf 87970997764232) (lf 87970997764232)) (node (lf 31339772698647) (lf 16107962464) (lf 31339772698647) (lf 31339772698647)) (lf 12544200348022960848916) (lf 13503584176538449985582)) (node (node (lf 1297054836638056464) (lf 139269) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 16980091067) (lf 139103053766869) (lf 70926889492573))) (node (node (node (lf 873787397950718084) (lf 3391763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 14630920282) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1026937276495052932) (lf 59930162274341)) (node (node (lf 5570224147) (lf 3309885) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 59930565173291)) (node (node (lf 120407194837147) (lf 3211625) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 6644097059) (lf 15033171973) (lf 6644097059) (lf 6644097059)) (lf 11732412989545260630046) (lf 69825498701915) (lf 69826438225983))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 17046839422) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 61029942616103)) (node (node (lf 14295408787) (lf 3195211) (lf 14295408787) (lf 14295408787)) (node (lf 16174686383) (lf 16912449608) (lf 16174686383) (lf 16174686383)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 51133398278171) (lf 132506789224625)) (node (node (lf 88255274414894044026257412) (lf 139271) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819341473) (lf 123710025162959) (lf 1729453183866962016))) (node (node (node (lf 253969) (lf 3457321) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 100067638165556) (lf 3288703019) (lf 3288703019)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 12282159251) (lf 3408215) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 128657222615126) (lf 33538661834789) (lf 33538661834789)) (lf 6107603027) (lf 139104127590605)) (node (node (lf 4228112411) (lf 3441021) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 51133398294605) (lf 140754200363192)) (node (node (lf 30239321546787) (lf 14630838362) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970829459616) (lf 6510338129) (lf 17248952545)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 12080783412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 270353) (lf 3424567) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 100344827939109294114947140) (lf 136904835899561)) (node (node (lf 101165808386184) (lf 3375461) (lf 101165808386184) (lf 101165808386184)) (node (lf 11437260579666835849238) (lf 126459138850916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14295793812) (lf 132507192090799)) (node (node (lf 15100813471) (lf 12080685108) (lf 15100813471) (lf 15100813471)) (lf 16980091053) (lf 123709890928797) (lf 1711438235534458940))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 15302008932) (lf 128105521160359) (lf 128105521160359)) (lf 43435608825923) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 58830516477995)) (node (node (lf 102815008776339) (lf 3457387) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107974313) (lf 16913399932) (lf 101717107974313) (lf 101717107974313)) (lf 6510272585) (lf 132507192107185)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 69825498701855) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3522851) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 11274879016) (lf 129204361732267) (lf 129204361732267)) (lf 4899528773) (lf 13208337187768711561254)) (node (node (lf 12147990677) (lf 3490125) (lf 12147990677) (lf 12147990677)) (node (lf 16174686377) (lf 123159530176596) (lf 16174686377) (lf 16174686377)) (lf 8781650092566125297862) (lf 13429788191944442740780)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 12765570287955625001034) (lf 9445818464107209818288)) (node (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 17248542905) (lf 140202833862815) (lf 17249067257))) (node (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 117659824472116) (lf 3288703013) (lf 3288703013)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 14429905047) (lf 3359067) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782356) (lf 139652339056726) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5839151171) (lf 8855504637150434525356)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 68725718605853) (lf 2089213)) (node (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 106390194929471084095471648) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 12483436602) (lf 31338833174565) (lf 31338833174565)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 1319057) (lf 3277113) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 15906480331) (lf 1117020816129425576)) (node (node (lf 50031738724379) (lf 3506533) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954168998) (lf 138553766936676) (lf 104465954168998) (lf 104465954168998)) (lf 6376054807) (lf 140203907735759)) (node (node (lf 15100813469) (lf 589829) (lf 15100813469) (lf 15100813469)) (lf 1564735) (lf 139103053717661) (lf 17249050861))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 15704662122) (lf 128104447385737) (lf 128104447385737)) (lf 56630687883331) (lf 128108474179749)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 14362001480) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515703) (lf 139654889193596) (lf 1515703) (lf 1515703)) (lf 8120967253) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 1966085) (lf 29139809902627) (lf 29139809902627)) (lf 17114325175) (lf 69825364418639) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 123156577386536) (lf 129204361715875) (lf 129204361715875)) (lf 4899512329) (lf 131407277777063)) (node (node (lf 7822230220957683957892) (lf 3227987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 16107864148) (lf 3557187619) (lf 3557187619)) (lf 12396576851988690042896) (lf 132507057873069)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 12765570287405265141786) (lf 811059)) (node (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 12685090993) (lf 140202699579599) (lf 141304224751857))) (node (node (node (lf 9961593105864873607174) (lf 3178801) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 126455917625396) (lf 7315234853) (lf 7315234853)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 118209782210711) (lf 3539291) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 102157552558725185994768402) (lf 69826438324327)) (node (node (lf 14966595743) (lf 3473791) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 68725718556749) (lf 2089195)) (node (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570617411) (lf 141302345490593) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377182403) (lf 59930430972003)) (node (node (lf 1812111379) (lf 3473723) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 14832738501) (lf 61030211084387)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465886920854) (lf 136354877866086) (lf 104465886920854) (lf 104465886920854)) (lf 14899929286) (lf 140203773452495)) (node (node (lf 2885984291) (lf 14362001413) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 9298167940976408625308) (lf 16980353213))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 98531217821732469624815622) (lf 127558718357668)) (node (node (lf 10182981046450943836164) (lf 3227975) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1369121227842879504) (lf 15435874376) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027448519) (lf 59930565189709)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 1794139) (lf 141303419347121)) (node (node (lf 55528357437477) (lf 16912449541) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 123710025195735) (lf 70927023841377))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 16107503656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 47832447049751) (lf 3391829) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 119861129461846) (lf 3691405331) (lf 3691405331)) (lf 1008921229322190992) (lf 132507057823949)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 32439015923739) (lf 53332555817045) (lf 70926621024313)) (node (node (lf 8412526037914533249156) (lf 14228185172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248526497) (lf 9371954918370892693662) (lf 17249050849))) (node (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 132506789404901)) (node (node (lf 10805764233) (lf 3277151) (lf 10805764233) (lf 10805764233)) (node (lf 103366241058964) (lf 139652607492186) (lf 103366241058964) (lf 103366241058964)) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 12819095703) (lf 3211649) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 123709890977997) (lf 1925307)) (node (node (lf 127004935774371) (lf 16644104312) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 1013431976714698912) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 11274616849) (lf 127005338427555) (lf 127005338427555)) (lf 42336097181763) (lf 6913040483)) (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 101165808402580) (lf 3260771) (lf 101165808402580) (lf 101165808402580)) (node (lf 11437260579666835947558) (lf 136354475212896) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 10805829789) (lf 11274616837) (lf 10805829789) (lf 10805829789)) (lf 12685058221) (lf 121510733455517) (lf 70926889492541))) (node (node (node (lf 73733) (lf 3490067) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 15033171985) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 3422773267) (lf 3162431) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 5436465227) (lf 59930564976683)) (node (node (lf 102814874558611) (lf 3359083) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 6510272597) (lf 9372022478413690945710)) (node (node (lf 6644129827) (lf 15033475168) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 53332690034719) (lf 1720445434923434078))) (node (node (node (lf 1122313) (lf 3391779) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 963883583311200390) (lf 61029808365607)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686313) (lf 17046683720) (lf 11879686313) (lf 11879686313)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 52232909905995) (lf 9445818464107210014928)) (node (node (lf 99517145063587) (lf 1187847) (lf 99517145063587) (lf 99517145063587)) (lf 17248542909) (lf 140202833862871) (lf 1729453183732744288))) (node (node (node (lf 385041) (lf 3522857) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 102266661453876) (lf 3020251173) (lf 3020251173)) (lf 113813212455107) (lf 66527500755045)) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286629) (lf 16107880534) (lf 33538930286629) (lf 33538930286629)) (lf 5704933443) (lf 139104127590573)) (node (node (lf 6375596059) (lf 3473789) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 68725718605909) (lf 17181909176)) (node (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970829394080) (lf 8657838175) (lf 9482770506747171700960)))) (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 12214255633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 401425) (lf 3473719) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 128658162139236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120960574849172) (lf 140203907735783)) (node (node (lf 15100813471) (lf 12214255621) (lf 15100813471) (lf 15100813471)) (lf 16980091037) (lf 139103322218701) (lf 1711438235534327868))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 15435874321) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 13134568226422339960868)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3506539) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 17047617662) (lf 12416639157) (lf 12416639157)) (lf 8120967255) (lf 132507192074449)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 69825364451415) (lf 17114718431))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 116559507521576) (lf 129204227498147) (lf 129204227498147)) (lf 40136939708425) (lf 13208364209916567142438)) (node (node (lf 14295474325) (lf 3490127) (lf 14295474325) (lf 14295474325)) (node (lf 8855234388183685070992) (lf 125358553464916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1712209) (lf 132507057873125)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 2039993) (lf 12765570287955625000986) (lf 9445818464106941382832)) (node (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 12819243169) (lf 122610245099727) (lf 141304358904033))) (node (node (node (lf 647175) (lf 3260715) (lf 647175) (lf 647175)) (node (lf 4094042157) (lf 119858847760436) (lf 4094042157) (lf 4094042157)) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 100615985488019) (lf 3391835) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 68725987057749) (lf 2072811)) (node (node (lf 56628003266595) (lf 15435874311) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 123710025212113) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 589841) (lf 57727112241189) (lf 57727112241189)) (lf 97926681115941660810297348) (lf 7181459491)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 138550679928886) (lf 7449485359) (lf 7449485359)) (lf 14027432133) (lf 1117024664621465768)) (node (node (lf 32437673615379) (lf 3539301) (lf 32437673615379) (lf 32437673615379)) (node (lf 104465954168982) (lf 139653278580836) (lf 104465954168982) (lf 104465954168982)) (lf 52232641470487) (lf 140203907735727)) (node (node (lf 1843361) (lf 1089608) (lf 1843361) (lf 1843361)) (lf 34638576148527) (lf 8265136760400524181660) (lf 17249050845))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 128104984289417) (lf 1966097) (lf 128104984289417) (lf 128104984289417)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 29139004465171) (lf 3227973) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 14630469704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 8120868937) (lf 132507057856721)) (node (node (lf 55528088969251) (lf 1966213) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 69825364418591) (lf 1153061708313116862))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 7047028745) (lf 128108608413863)) (node (node (lf 1237015) (lf 3277139) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 132505178595533) (lf 130307900350669)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 14967087323) (lf 679987)) (node (node (lf 125906229502117) (lf 589831) (lf 125906229502117) (lf 125906229502117)) (lf 12685090977) (lf 140202699579551) (lf 17249050873))) (node (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 128654940913716) (lf 7315365933) (lf 7315365933)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 7896026205551422750854) (lf 3178845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524836) (lf 16107913306) (lf 103366442524836) (lf 103366442524836)) (lf 1744981) (lf 61030076833871)) (node (node (lf 10671579287) (lf 3506559) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 68725718556701) (lf 2089179)) (node (node (lf 88859811084653856798556166) (lf 1966087) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570650179) (lf 123709890896033) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 14362001425) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 57731139264549)) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 14899929238) (lf 140203773452463)) (node (node (lf 6644080675) (lf 14362386518) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 1826911) (lf 1153060608667254972))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 16912449553) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151171) (lf 129757741613220)) (node (node (lf 10182981059645553156100) (lf 3408201) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11879702701) (lf 15704342600) (lf 11879702701) (lf 11879702701)) (lf 14966989007) (lf 59930565189677)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 52233044189259) (lf 132507057660081)) (node (node (lf 55528894308389) (lf 16912523388) (lf 55528894308389) (lf 55528894308389)) (lf 9371806279240076607646) (lf 123710025195727) (lf 70927023808609))) (node (node (node (lf 1679517) (lf 3326247) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 136350717116456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 10256632915856606773254) (lf 3424597) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840803) (lf 123159664394326) (lf 3959840803) (lf 3959840803)) (lf 1080978823360118928) (lf 132507057823917)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 53332555817037) (lf 1693423836756508728)) (node (node (lf 8412526040113556504708) (lf 14362001415) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248493729) (lf 9371950412022486253726) (lf 141303956250849))) (node (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 139650057355316) (lf 12684992683) (lf 12684992683)) (lf 5436448843) (lf 136904835916005)) (node (node (lf 10805747849) (lf 3318163) (lf 10805747849) (lf 10805747849)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 14966579351) (lf 3244417) (lf 14966579351) (lf 14966579351)) (lf 12685107381) (lf 139103322218715) (lf 1794235)) (node (node (lf 100617059377319) (lf 16912449543) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 1153045214564941984) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3227913) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 11275477032) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3359031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 101165137297544) (lf 3309923) (lf 101165137297544) (lf 101165137297544)) (node (lf 11437260579666835947542) (lf 138553498501216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14765695172) (lf 140203907735787)) (node (node (lf 123705863954589) (lf 11275378728) (lf 123705863954589) (lf 123705863954589)) (lf 12685058205) (lf 123709890928845) (lf 68726792364093))) (node (node (node (lf 172037) (lf 3522835) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 15033573472) (lf 97318121824421) (lf 97318121824421)) (lf 1026937276964839556) (lf 13134568226422340206628)) (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 61030076801099)) (node (node (lf 120407060603027) (lf 3391851) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058262908968) (lf 139653681234026) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 5839167561) (lf 141303419363565)) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325111) (lf 69825498701911) (lf 1720445434923434046))) (node (node (node (lf 9740205138888510980100) (lf 3424547) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 100066832859176) (lf 96218878664867) (lf 96218878664867)) (lf 1035941177349128326) (lf 13208364209916567371846)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 13429720636300764741676)) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 52232909905947) (lf 9445818464107210014896)) (node (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 12819308721) (lf 123710025162911) (lf 141304358969585))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 12080185396) (lf 4094009387) (lf 4094009387)) (lf 120410416455883) (lf 57731273498697)) (node (node (lf 12282224791) (lf 3490135) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 51133398294557) (lf 16712007864)) (node (node (lf 30239724216359) (lf 15033491552) (lf 30239724216359) (lf 30239724216359)) (lf 1153025970560958624) (lf 70925010329681) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 12215001142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 6913024067)) (node (node (lf 663569) (lf 3522871) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 13758980293) (lf 1117024664621465828)) (node (node (lf 32437673631771) (lf 3424613) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107859607) (lf 16107995236) (lf 101717107859607) (lf 101717107859607)) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 1319069) (lf 12214902838) (lf 1319069) (lf 1319069)) (lf 139100905971885) (lf 139103322218653) (lf 14020102025498287898684))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3424579) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (lf 8120885321) (lf 141303419363537)) (node (node (lf 93469629776035) (lf 15704342533) (lf 93469629776035) (lf 93469629776035)) (lf 12819292335) (lf 69825364451407) (lf 17114718399))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 117659019165736) (lf 129205167038635) (lf 129205167038635)) (lf 4899528713) (lf 13208364209366475784230)) (node (node (lf 14295670933) (lf 3178833) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 53331750412365) (lf 139104396091627)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 12765570287955624935450) (lf 9445818463007429755056)) (node (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 17248542897) (lf 140202699612375) (lf 17249067249))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 123157382692916) (lf 7315267629) (lf 7315267629)) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 118208171532435) (lf 3440987) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 10805829783) (lf 3408255) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 68725987057741) (lf 2072795)) (node (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 141302345490653) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1187912) (lf 57728185999399) (lf 57728185999399)) (lf 117111747289283) (lf 106993846205060452603936802)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (lf 14832771277) (lf 1117024664621449384)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167352037526) (lf 128658296356966) (lf 101167352037526) (lf 101167352037526)) (lf 12617996332616565440534) (lf 131407411994831)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 9298167940976811278492) (lf 16980484317))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 1966225) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 129757943210180)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 15033172040) (lf 1450033) (lf 1450033)) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 12416639145) (lf 8120967241) (lf 132507057856689)) (node (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 105784551419033653416149022) (lf 2105473))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754491495030974873608) (lf 131407143297191)) (node (node (lf 30238650327059) (lf 3342675) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 132506252353743) (lf 130307900350637)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 999920078253801626) (lf 203416228479026)) (node (node (lf 6641602578041397330052) (lf 1105992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685025441) (lf 8265145767599913156766) (lf 141304224686305))) (node (node (node (lf 1433745) (lf 3244337) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 16107601972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1053962173398221003) (lf 66527500509225)) (node (node (lf 10805764245) (lf 3277149) (lf 10805764245) (lf 10805764245)) (node (lf 103366442524820) (lf 136354072559706) (lf 103366442524820) (lf 103366442524820)) (lf 5704933397) (lf 61030076833839)) (node (node (lf 12819095707) (lf 3539327) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 2089147)) (node (node (lf 88859811120685952352403462) (lf 1966215) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644392003) (lf 141302345474209) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 14362484822) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 954875284410613892) (lf 59930162520133)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 87421711769747) (lf 3506535) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (lf 14430027926) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 53332690034775) (lf 2089087))) (node (node (node (lf 1237127) (lf 3440925) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 16912621692) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 10537312403) (lf 3457353) (lf 10537312403) (lf 10537312403)) (node (lf 11879702697) (lf 1966152) (lf 11879702697) (lf 11879702697)) (lf 16040730831) (lf 68726792478797)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 1515701) (lf 52233044189211) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (lf 12819341497) (lf 140202833862875) (lf 70926889590881))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 138549740404776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979607107) (lf 127558852591782)) (node (node (lf 10256777031044682629126) (lf 3490133) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840787) (lf 125358687682646) (lf 3959840787) (lf 3959840787)) (lf 1080987069898653840) (lf 139104396091597)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 68725987057755) (lf 141303956185273)) (node (node (lf 8412526040113757855876) (lf 14362402902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 855787295642878112) (lf 1843297) (lf 17249018097))) (node (node (node (lf 1695879) (lf 3424565) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 12416458901) (lf 3342687) (lf 12416458901) (lf 12416458901)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (lf 6241820693) (lf 69826438291503)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 12685107373) (lf 123709890977949) (lf 1144052859522465978)) (node (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 9445746397716005126304) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d924b5ccb7197a25ac3b28a3a92d732dc64c8a0f0b9e32c451f8a4318f216742ac8cc312d532f665b85cf196228fc521859d0ab20c741a68a3b12d728dc04b8095197a198c3ae894b129a200c3fc896b12be1e943c486f10d6e1d2a65ec097012a32f2633c60518cd32de2e7807900ea32da661c09301220c741908a0b1983033c0854cbf984a1e3265ec74f0e9a1adc3788cbb8f1232e661287a4996f17bc2aa85d8996b025c04a87610cc61a043a58687145e1adc6538a2a996703ac19d8108996331e403c80750b0616242ec4caf8c1a191a5cdc0d5173532b60598ca89957032417d45cf80aa01642e285cf0ed6165a654c4030a15329e0de8b88992314dc50b4c79943631e45138531142d323635b862498f707ac3244c79991a286c2f785bb1446138c64a8a3b0eca1d8463d8be7141632446538c79140d329e5178a2b0c0a198c0de8a171716242c401893d0eae0b3c652c33b141d328e1678bc783d61d5c3248bc7127d32861828c9f92e2222e4a8888a993b25c448dc951123531ee63d876099371d5c49e880310f6242c17685010c5132660498091192f03ac1998108992b286c29a8a16992702cc2814c918d0e28da647c525144d323650d8a1f0a4e285a645c7250e95202e02984611182202a5b9cb730c4d32261038660990f081c32f4c858fae28da641c6f30c8d32063e98a3698ff169c3d24c7d8fbe28da63dc681146d31e63468a36969b2d344874c77865e0bd263ac4310c9531ce379864898e30ca41f44c6f881a1892636c4eb0fd131ae3eb879c98d31ae43c54c6783d6192a632c4e509ce2d725b2c6070d76104431247eb92b61faa3f6c7ed08162d925b1cb6300e5318e167830698c31acc357848308c1317e405805298bb16743d54c5b8ce2103c3124b5f8fc628da3f4c7e916bd31660398701103e23f449c4c57847a09042a6854b0226046422f845b16b923064ac88c0884b0ff42478424861f06a418782f898ab18143038b1b0e0a2c8a629c78d12ba200c4b58b52980b13646024bb7871a2eda628c499092a18da627c711040a196a626c3310625312e0c9858f0bf930ae2218c2a9893048c2ab4c478936107a622c49b0849310e388874c9883024c04b8601144d30f661e8b0e987f0b3c1688a7f0eee2a5a61ecabf0cea296a61dc76b0ede2cc461cc5a315ed24960b7817b07c915163c8895d1006249449e86ad0a8a1d5a61bc349186b06540844c3387120bda618c5c30bf12ef64a9875c910b06545de4801910a20043ae4c2f85960f82616c201062d22fe49d88be98571c3c32c4bf587322fd2614c31d0ec9309e3c48c25975a2572472c95111c923864b688e098470d1c3b34c21971a242a5d2c9ab174a269a60fc0730746207449b88a6895310c432344a7894e12a260ec33d17792006400895698370df417a482191fe1fde03987f7104130661b7835e982f13a42cf854c982b0fec2234c138dfa1e92608c2cf05d9303e36d806090cb20044324c0d8f52302e5d6890a981330043c64ba5805600a45d24c078dbe1b840a88060980b1b6c3a74be38dbe2f8a601c3b3178530065a6887e97ff18143234bfd88622fee302864a97f30e9c18a4bf78402196a5fac5a70f512fce486886097e3131c3a64bef855e021a5f6c6870ec12fae340876097d316bc37c87aa895312a43d24be786821d9243ec96110f92f962dd851c921b25844864be38dc201825f0c6f30c9d253e3fd894e906f256441b4bd98b3a2f625efc7a9096a1e9a5eec073023a206441cc95b10712f6e232840097b3200c4b587a897af0b2c1f34bd5883a0182431c32f06291ff63fe886297a71d5c43d896d12791b96372806097a31e345e7c94d179b25844af4bcb8fc21d825e4c5c70a392f1e3fc8918978b1ef42d187a897870ca418a4bc18b8a14725d1cba310c52efe2e88522977b0b2c1f44bbb8de2196a5dcc80111092ede1c5806091bf25344b0887d05d91ffe3ff88de976b1f543b248db92c2236a5d9c3450ecd2ec64888880975f252c5d6c96d12d52eae5c6894a9753157c3c64ba7885e191a5d2c6050c512e8e49d895290b3252442c4ba186ba22564018894973f00a401382ec973b0cd43b24b9b8852147a45dc94911752e66306875696e32dc443e4b9789c6265a5cac68117271f743b0486d926e21b25c8c2d106de0ba25c7c7b90eb92e364b689169717103c3144b898c0a189a3e4c7c90ec92e1e1c28060970b138c3ab428f851e090a5c1c63b0c72127436e8060970318ec31c849d083d2dde2638b7696ff1c74263808696fb1ee43d34b7b8c0e1ae43564b7992da24925bbc2b3010d2dd630386b296e724345b8c96112992dbe182864916db223448ec93b12392dae0f781f116a32d440074b69836218f2488c7fd12212d9e0f5830496cb1fac0074b6390322d8602987ed10192d7e3f3800e96bb003c02987e712b2202a5adc30516b3252c443c96d110d233e467881696af2304467c959119d2d564018431122e191a5a9c3990f4d2d4603987eb12b620625a7c81900e52d363fd8962969703ac28f4b498402197a5a3c0c90a152d160e282f89687033c2854b41967e2b7429b8ab2967f14b459ec52f156d2cee540852f15092ce65948b0f0cca2c6259bcadf0a5a2bf259acb35166e2b1c2968aca966f14cc2948adc966b2b5457385251609) (q (ReplayFast.packedGroup 6 0x122e49d848a87f324ec1fc41a79276069a3abc9470ead232e4a28756919325043ab48b1927a1d5a457c9430ead185e484861690e3241430b484b920e185a279c8d509e5212646884f2908f235c279484591a613ca25bc8cd096d122e464848a9087232c24543f991620fe241fc8af07f109de4388276834f21240d34827908a069a412c847034d208e42581a6903f210c0d34147907e051a054c8230151207641380a8902b20940544073903e01ca408c81d00e5014e40a8052901f203c02947f59022014a007c7f5001d1fce3f9800e8fe31fc400747ef8fde003a41ac60510692dae01c8b6a994f010c66e47e780521f9a625c60519a92f863068be096ff0ccc66944d38cd2329a21dc7db18950aee0218b7e81bf00dc06f4183811a0aea045c08b030502ee01380ba838700a40e141c1805207020fac03903e907ce01c81f283ef00e40fb4437807610da21cc03b0875105601d8438882700ac209404780561052012c025008d02f601380bc811f023c2694c47867a33da622c097199530560218c1489bf00cc62344dd80663112222c043088911260218448888f010c22344238066108a024c03d0091136e04b84de859b025c26d428f812e1372069c02f01a5025604a82cc84c7098c1474b7780862dda105c041041503d601f80f4883f00cc20f41df8062077a107c041041d0836020820c884300cc21044278066109a0eec03103b9076601881d883b700c40ed41d78062075a519c48f1465333e6688cce884b00cc2124d2d8d161d9a3f3c6050c1e184400781c10fce25644264cf18fbe33c2695c4430cc12e660ca8602927f258449f8b989a53063c1f44d27899212f43a64d258e8e12fc3a74d239a2a2b2a495c93b12553486165881890ff254443f492792c2249a687c14907c520661a483e0901b344c37c80731032256c4068d0f0d821afc0294d1f89b217fa68ec6d10da6018268dc19507cd205e40b80729a3314bc5634d1795aa345629b8ab0995f10c46574d138ae234461bb878c9a1f1e2c3c4837706ea15bc0294d0d85420a7c1824d0b874234262d587a89a0f050c175481380a623f44094d058abe2b22681c74709321d32680c19307c91fae3f5800e916b252445a4cff81660baa459c95b116533ce0d88cf299fb157c3c44cfb83de18443244cf98de61e92467c4d3119e01ca67bc1d3183533d62ce851a99e7078411b4cf18d1a1d8a677c3690f1533b62e1851a99d711c42004c0f89d22b22374c6dd181d1b9e373805f0dd133a6313862d0c12104a673c2010625339616b839906bd338e103831a99c305ec0bf851c99bf0e842da87a899bb111425d84c70e91336e5b882e899b3164c2c8806099af16342c7806099ab19943ae8bab0c95334e1d880e7062933463ba877d155d333e57d8777153d2e065c08ccd806618ea665c49909b5332649f875696df07ac3068b6e998f071c31c4cc583d601643234bef80822fba652c02f0066142a647c2d1059e29fa5c2c40f170a18944888942991706f451b8ca6988327ec0434a438c0a181c58b481792b2205a51bcbb105d128ce1fe8474906b191c610862481bb01cc06e881d126e20d2509c2d105d101665b6830480ab01dc02a8583143601642be8c8e80ab01dc02c80550af2284c5134a1f8d721e22509c52b142d015602b805491bb254446e490f92a2243a02cc0590ede01da02cc07700ae28fc02c87b718821eec5214059943e283c51f8c8b147601dc2ac80591426282a517c7cb0ec9284e3bc877d1466284c521836f18a61bcc51b8a2f0f8f1f7c5f5405980b2322c3e38a3a98f31f7c5f3405980ae322c51d8055812e024c02a805918f2166a50fcca5143d290e3ba8a42994b015c64ac0eb0a39322e64a80770af225aa642c60d0de631ea447c8ad111d32063e686008f2f0d241ef407780ae025c049805500b201dc2ca8599190a180203bc077147632942c4896a80f32ebc3d24077994a01dc3b58a4280ef3204652879f0eda1e5c51b8097012a01dc03c8beb191532066408ca4998732743d24cbd81aa040a65bc1fb0cb532d65e7875c994b015402c859700ae025c0498b5f0c0132461e282f498f318043ee8a3697fb2ebc3ae4a2b815e1472401c097012a200a4b5cc91144d257e30386269037206c03949178cf618da480c6f10e95200e36c874a8ff7240c48047f98166142a02bc057146d1f1e0498091068e33022e7c6b70c7101d61b7878c80af25ac2e78a1f00ae17bc3e38a270a5a28ea02bcc7900ea25ac2e78a1f0ab2015a3c7c7f912be1e2202bca3f012e02540498cb7141e015c19f83e707d21ecc1b4874d0e96198c35b878f12ba200c48b8ca514761a04343868d145e28ac5038a1703d62ff202bca3f012e0254049805700aa282c65e87b3075a1d2c50983910d6e0dbc1f4879112c632943fd8a3b121e0d2c65a8a06997b0254049805700aa0f943bb8390996f025404983b319630ccc1f34c798b9e287c63c8a3b194b14bc50b4c798f6e32943b240758b9e31e403c80750b0616242eb4ca592d6173c03c8075194a1dd42eb4ca58f6e31e43b085cf143e15e45118ca509d2198c3db8a370d1a1a043438a07145e285c51581eb0862181432589190ff224fc3ab82cf17ce282a4b5c5cf18f201e403a85db0af217722e7c5cf148632c451f896b0f6e1ee451d8c99869a) (ReplayFast.packedGroup 6 0x1e603c875c9aff35fc6ca4d9d8cee2ada6caca271b322c0a401cc99166e200c6c8cd83165d363e3ae86771585360e29b8ac29007200c6a6ca79142f14dc5334803942e353440189711236253c6c18a5d19a62a4c6a786f30c1a2b043378d9c9b07319c3368d94900719043d28d830de21b6440187450e8e0b240188d8e9a9b285c6a68971129e246c3318d9114ba334c6a78a930de618346cec6471b3710a45a54d918cc636526a6c7a50de6353429b8d66942f36446ce8d9b0a6e285c6cc8abe9b3b2c6c29b8aba9b3728ec5948d9980621b6461586371b2610743a78bb7059233643ce4d978c7618dc14381d69b2731441664d8f99b231446c74d918cc636444b8894f1b2619ec5948d958eba0c946334d939636295c192875c9b23353429b8abb0cf62afa6c7cbb70f393636283879d083a2eda6c5c3331b1303ac18a4d8786d606e41744d8589e213bc08b8b509183230462f4d838f4a35943798b189b032a0c56986d90e8e196c31c82c9040e075a6bfc67b160535f644c88ef18ae0d726bdcd7b1596149c55b4d7b8a4a14ac5584bed88622afa59bcb37167e2fb46a4cb071a922ba26bcca9519a726b41cc831f03d6334a6bbc68716552fb65f68d7396122bac2958ac49a8f1a1c5964bed97da29bc6a38a6a99a7327c6664bed99a60b445f68aed15ba13a43b68b011ada2bfc33e876097db334c6b98bec9aeb0e645b34d738a562ad416884e91ace35b43b0867d15752fb65f68ae49ae3047405d882d107535be1cc83069adb183437988d51ad725bc3d24d69898e11124ebc33513ad359e3b68abc9acb1db45904d638eda2c5a6b0cb31161214b45754b3f967e357e5a08ae6967f357459f8b049abb14b46a94d5b819a143a6aac41b080135363d286f11a9e1bcc5948b1b0db219ec31b87450cb21074645c4bb05992cde6458b3719322c42645cc9919162c1c597852d15d1322e6698d4d15ce2bac527899b143a277453583250ce6322c0de82d1129a252c486887d175a1db417487a90f4a2b8c1b6836b073a0e6c30386f91aa3189c5a786bb16c135364b68cd305a235346a88d5515f6267c4f08a2114a22bdc0de83250ce6322c4a6894b0eda243443e8bad15e6189c1748d598f521e9437c86bb0d7a0db46abc39d07362d8a6aacd550a5a29726aac2d109d222c44a58c8b1aa714ac5604c8b864a322a6a8cd4d0c0e14b46a7c76d164535361688a5315da2c14274832519161db44a68b010c0e23526a5c9ad0f4a2a1c3798af5066a2bc434087629a9314ac5614d478a56299a6a2c7a50de629dc3408a729a8704645ae4d418eda296269fc82d101d34f63408b2a9a771db45934a2387321db454740879446006c00b8019010d34e644783049a6f0b4446a4cdd99ba046a20ac611082903761cd80dc9a6b20cc40d4d33935a34c646a896e9a5f181446a4cf79082022a66ec839169d335666a8323064a298a66aca450642291a669ccd319aa2bb42d68adc99ab168c2d38ada99a72c24575859f15f530ee61d8b04999b0b5c1824ccb8a160fec28f4cc9960a157c57b4c8b8eba2cdc3398a530a5a293a63fc0d1070e0bda639ca8f0d722a2a633ca530a6e292a501ca81135a2a624ffcb090abe2bea4fdcb150ce629824fbc6e900c2107431e49f3855a0ac40d749ef840a19824f5ca93155626b459849e7808600fc28f49e38c1a31ca4efcb010abe2bca4e8c9d113b72c9c35c8b1493af26b454849d1964e270458a49cd9486272635c86249383181c31249b596421ae45874031806233324d6c3990f51267658a8a61163e319c54b4091812201224c3cafd0abe2bba4a2c945130e1e224cac50b02b2141a4c5c0f10629261e3c5836f14de157c536496d94de29ac2968a7892c30174098495b8086010433049478356251a4acc1bd1721254619d8a8a92930be417b828503b125164a28788928f09ec0eb49459542157c54f494383762e224a0c669191524f63dd8c7e804726d4011493b933a24f249bc999127524264c78936920f26f44844905934a241a481c9b9120923f64e0890291e326c447e48ed932a23c2475c98b11d9239e4d688ea91af26a447348ab930e235a043c9a1115500f6016803c809300b40244025811200d4012401b8036021a00cc019010d005e00b8086804727dc011493d93be008a49dc9db004524de4e88022921327fc011490793ce008a482c9fb0045240e501802291fb27cc01148f193ae008a476c9cd004523ae4f7802291cf27ac01148d79392008a455c9e3004501f603e802280f701ec01140438086008a020c041004500f601e802280ff01fc011403f807e008a029c8ab00a5003e455800e90bb22ac42e407391fa01ca3f9c8fd0fe5231647e88c4901323f44044871926e21c2408c93710211fd649b87f48fe324dc3f84845929221123f7c9490fdd21464a4885090672524419482d929220b2403c949100d230e4ad88c290d3256c434484f92b6213a415c95b105521264ac8848914b2564452486792b2219a42ac95910a923264a888c8907f254441f482592a2209246ac9611991209e4b088268153258405448d392c223b244bc961112d22c64b688b0903f25b440f48ad92da23aa13bc8ad04ed208e4568822903b22b440e489f915a227a25bc903096d210e4818842902b240c40a48d1920623c2466c90311cd))) (q (ReplayFast.packedGroup 6 0xa7c10e4de1860e343469acd3501bd377e64a8a929bbb37641224ddb8db227d23b1c6870ec537662728dd78c2623226c8c2d106da02e417542b980aa0ae43b78d9082e705cc1f24dd58036005c0204dd385d604dc1af4dd1992a2ba26e7c6af09061aca6e6c83910d209141b1809b023937263668dc6937b1bc44de86f31b922cac58e80c70cf6196c31d8207083601026e5c6d70c79372651f89bd0de62cac58e86e91b8f19ec31c4dc58c0e1aec3574d518c0e1bec6a84801837a19cc4008a129b8706f43164d7792e234f643f8a2385d625460598508857301543b78ad714be2ccc15c859d0b4e2ba43b0851d01aa25446bb8b1292a3198c3b28a2305a206f419a8a9507320c1c4448cad0c0a34f215cc9510571288e18f8d4a92a3297c56b87590ec225443318a231a7b34f458e427785362f7202ac05504ee29bc534853114cd09de02a82771932361e6c38b049b0316c42d78dab0c2a1fac6c08b4e9b0f35945654d8187361bec3d34d658a6a2ada6b1c7050cb1351e57e87610d0e2c0a13bc05504ee2b6464c853316612cde58a847d9a8e1d8213bc055166e358c13b847d0b4614cc5644d4f864a31961688d8688fb14cc23e484985da13f63a884fd0c5111f66b1832515ae11f44a58bad135a1e94632884915993196378876d15a22b4c3798acf0cf63602424c9d91432265c33988491ac911f63ae8677156109de13b8ad715f22cbc2d1847d135a352a23ec5a30ab6138c4dd89fd05a225c44b789751192234c3fd854b0a9a044c08c811708fa0ae65898d770ec109de13b82b90b46326457b49eb836606e463244a597620bb215cc7a907260d4464c8d8b13d509de4b788d312e20b4464c8ad5136e27e451c8af709c6156c2d188c90a9a152c0898119022e353c1fb896f11a625dc62b861508b6117435087eb0fd2317c5a7836b03720ae413b447d87ee181c30587eb001e2104463808b0bd611f425284629b83139427387e89b7f1d843438af49b7319d45c54d658eda2b426b1ca4d193235362998a5c900703ac0824055966e200c02a8b0714a62bf453781bd05a2353458283250ce61d744a6876d1602181c6564d4d8eca1d846a6876d16013536331831d05a2294c0de8b090c0e32b4444896f066a2a244d68399060e35062ce8ca981aa147202acca900aa29ec5368d410eda29d26a0ca451a8235326accdab11aa351627887ee9a83168c3b287611a8a0c744b8888b13af0cd45318399199a07ac5398beb14ed0156654880300aa35044eb8d651ac606f419282d10ce61d744a6887d05d2252c5d687a906aa356457c8db790fa0bb405988d30a1232b42ac87510a9935660de83250ce621f417680b311a6142465685590ea215346ac4d798d92014c49949d793ae35965898cd38eda2c324ebcd6319a6198c33a8d6713ad358e2d18af91ab31db45794cd39446334c5978b1d17d62caa669cd4f1ac62fac6b24a2399a6288c5978d4b973a2a52511cd4f0c0a06f41688765063a32b44b787a9066a288a6a0c0551a82297a02acca910062cdc02a8a5514a2352c331876114ba19c45254d4b8b46319c52e87651a96295c5f58a5a9a970c7430382d10de61e944b8888b1236191c214851f01aa35bc19d8a46904f090441340559952200c59b805515f22c4c2d1895192a2198c33989d78ec22cba4a8c9bb147a27f45958849165e2fac3b28b1d066a35e2424c1bd0c0e0c943ae894d1296243443e8bad0c4e3564509405585a2212402a859d0b462bbc57b8607037a1d8428d87650cc610a418e8cad1232320c5788beb15e9015642480550cc61d8458886751581015642489511b6e25bc3d286f30df21ea41cd839d135a06f43038055110221ec48888ad0c4e18a435d86bd0d3a00ac2018db90a0e1d942ac89d71a96153c5f581131b7728b44f68b6280ab36ec3d286f1135a0b4417680b31b721424652850b0eca164c2c8805519b210841fd8ccb0a3605f42ec84bd13ae2f8c6dec2c90e9536de42489511b6e36ee18e831f0eca36e654980eb192a147c2628b7f0bb136de0de860705a232b26d9cb9d150d2546588876512a22c2c5f58b0e92a3334c4a8484985a213d428883251b66168c577899f1442181c0de86730eba2534486887d11aa189c31482e905da027c35d86bd07de0db44248c5e9b6736cc3398db58cee2ae26d9c32505a213d4288875d129a252c486887d175a1ea43d2839d07361be46d98aef13c2288455a8607037a2044458862905da027c20384f29b670c943ae894d10fa234c4868db30a6e2ae26d9c32505a2181c0de862705d21adc34e836906aa1e742ac854e9953200c6544d998eba32b44a64ca994fa2ccc6548d3b99322cc2656c90d10fa18a465682ec99530b4458a8a61037a27ec192875d129a243443e82ed1a7602cc3038ca90c51200e59b8c99100636cc5848b0714a62bb4537876d0b5e16c45808b05064a289c51289a313ca2adc33b875d129a254c6d38aff160619ec6cc4db3900632646cf85a31b632bdc6d7c5371569367e64c8d9e9b5b25346d389529b57184c6d4c4ef11a9369e48e82d10c1a235427884ef1b4a192437b881b0fde09040d981a69b4b07a40f28b50900732644018da3966236866bf8b089b3f2cc46bfc5371589200e64c8b3710062c1c5298b0514de1db41928b011afe2bfc3368d958de6) (q (ReplayFast.packedGroup 6 0x2e7458245778aee1fd447b400b801623d64b1894f1b39002e565836f100228944d182d100ea1e2c2ac8d3d1132002c0a182eb10e32ee44ab8d9c80171224168836f0aee23d447c88f7106e014c63282690d8221ec5dc836312ae04745c780090016029c33688711161041e59b853b00aa041c6208cf7063a34fc503c31d140e33542968a4f192a36242e885cd075e006c00b8019115534fe3b28a5c99ef261450282d106de2f4c67b87a912e225bc43f8bcd112e284c175807506be0d74132819b013615bc40788130fea2144437883d03820474634806f048933de5e989c7140a0b441b785ab0b5234fc4b1895d10fe22545d682eb06be0d743d3809b04ed310667b831d063e0c943b28a93094f129c51d8c951b1217442e683af1881357e00c89029aa71d940d1c1a3152533de67b853b05a20dbc5e98d5305a20dbc03a85591a7e35dc3d44d5d8b560dbc3c588b900ea15bc5e982d1119e1fd40028037139e20f4183811d1112225c1af4bd385a20dbc5e9461b8a760b441b7861b1aa7258c4ae887f112a2eb4175835f0f52026c2d58d708c370b441b780750f1615bc45c861b1a7e1ea44b8896f10fe225c5cf82eb06be1fd404d882f017534fe2f0807499ef326468b4bd39a26258c4ae887f112a374a4bacbcd1be5233e2d485ab05a20dbc03a878b0ade22e45b08813169e24c446787a712e225bc43f88971bfa0d7a467c2d106de1bec14d835d0d8e226443f895891730b44705485d9a7e02ea083c399020e291c42e88b7973a297242ec399148e0e4c425c333108314b42f1cd89149d041e59b8055020e0c743b28055166e041c192831d0bc520263bc8b22900f155464a45e98de62c6a2f1c3991526133e1c98d89094f354c573443983720bba0d1c59d0b4e325457341079932011a045c6a30489011e30d836f05a2068c4b1887f05d602cc50981b112b2259c3fd895d175a0e6c1cc839d0a76022c29b804700a204d42b8813d13aa14dc08385eb094e233a083c94f171e198c2ce8107192a2d02083ca0f131e2a2c5c18a9081172a4c0488ac10a560ccc57380eb020d011e29b89d506de258c43f8a130366256416882eb18ca2e7c4b387fb12ba2eb444a896507360e74023856f0bc237f45b08c5f0f4a0d8c5a788670df20912023c39b073a011c5b08841169e022c2d484a70bd5011e1cd839d05a20dbc02387a50872133c37c85eb1b9a33da21cc811169e20bc6e680bb013e026c46486a906c5011e29b839b073a0b441b785a90bc620443fb8b4f105e22dc6e680bb0d7e002c04f809b008e23241b186ab0915068e1cd839d05a20dbc03a8d130f1615642b7861b034621fc4a78b9f14263194175895903662d8440987f5016622e441785e10bd2191405d800b013e23240028439169d19162848ad488732e3c29685370cda10e4425880d0d421e9425b89748c3728e430bc5371429068e6ae81a288ab284c632826f83662d720d1cd5f07320e4c13781a31b16273a137cd8b1319086e20d8506834725c444c80750ade0dbc3c58d1307360e7429d82d108aa17843d2880d03460d8c134881310de24c412286c7034a2f4c4ac41a38f4a0e6c1cc839d05a20dbc6fe888110f61ff4458861b03721b1413781a3023a002400586451826212c30b880910ba07dc10d464580e6206c42588070c8a086a0d1c83b107a201c42c88111826086c0d181f68c372d8440987f510ae21d45a78931107a304c08e81830d8e00240de861b03ee08726fec2d118ca0bac3fa809b107a047222ac971113201d42b7836f0f16344c1cd839d05a217843d2880d08aa0d8c13488130fea21bc12284f380120034279445587360e641ce80a7023a20ec41e880710b2211440887f5001a304c0dc8c6504de07dc44087fd0437087410d845500492cde02a8dfd1612298459b8d3b864a34ea59bc56d00ea258c43f853312b22cdc5984dfd80aa37f47018e0c9a8f25646a345cf85a20dbc37f829b16062bfc1ae86811132227c43f8969142625643c581b10b9e2bf2706cc991c0d3806168836f1c122f7c4b8896f10fe2f3444b8d9118ca01d41af85731c0220dc62f4e0985a20dbc4088817107a382403a878b0ae615d462f8e0b98ca09a45d0887a9c130b444b1895d10fe2254700835e9c0f294c168836f160a0c94702894d12962f3444b8bad0f160d743d3869f0ef22c02702cb0514a636766ce8b8e9c070b441b7856d00ea257444a8bad06be0d743d387a90536326441c4ddf8d5209126a6c0b905dd20e62d485ab0b3a35342b6807512c621fc27a853b06de2cd429989f914722d3c41c8e01063e377a700c2d11b220bac05b811c9bfb32646fe4dff923a22ba6fec2b91aca2c126f3c32505a20dbc4a6894b179a21f444b80750f16353c5098d9105d612240d980b709f6317c40787ef116220dc4338613023a09141b142b987320e4c2998a930666379a02ac05505721dbc53d4dfb8c0e29d26fac8c3169d1fb66fa88b10c520b743f64df58c1618243f542b980aa0ae43b78b069be337840b4830685730ae46f88df49bf3139427387ea9bef06b412b40dd873a03726fac53319322cba6f9c88912de0c1c6a087a89be31dbc02a4def89c22baa6f6c8b11216189a6f5cde9040e148c2e68dd49bd3081c2218dd49bcf13d46c48b349bcb022404682249bc70ccc1f04295852a) (ReplayFast.packedGroup 6 0xff4247842091f323e45acc0550016368459887df16590126024810a940f184c3f74a0381661432023c09901bd002e02a800b0fbe011c581408b834a022a438c2d10ab214fc284835f016635da023c00b008e01543ef8a5a808f002c02a804710e125d664a89ce91eb107c31e48eb980201d2438c7df043120e664a8a1c8c373004175421995a614c455f40dd8ada2b4a023c00b008e015406e87df0432169c2d1859d05a226cc51a8ae512da325418f89751ab908662d3859d073225b2109cc951521037600580550fbe011c1b7861b12e225bc43f891b179a01d4689878b0ab215bc16889b3146a0d3428480b301ba0bac17788130432084c0de8931161e1b1c4f187670cfa2c6230dc34d0fbe1ea41c989ad1522133c6c48ae4899f14ac55f44a78cfa1d9a21cc33b0ecd0376168836b0871011e02a800b0fbe1f54595400b8016297406e8047063e2a4c18e8b05094e2bdc2678e028b9f1b3431b44a78016297406e8047063e2c14549831d094d011e5828a5d06de0b442e7804715aa30e42b6807512ba22545d6835f06ba1e9c41c87a88b9f2c1452e836f0f020b4430d8af71992380c03a839912c62a4c43f82eb0166382a005c0dd11d627944d18a2514a60c942e7853b00162b2c7028e07073a0e6c6f345cf90e223d2005c4f5064a14ec2e7839d001520e614d883891d723ac1928cd5063a03745038a511406380a503c325140d280e1c9884091d7319c2998d1701ba23ac4b78bcd00ea157c50148eb98ce14cc4758d1685732f3c03a40479b3e0ae402348eb81ba23ac2d18a039b5e186e27a804717a613d4023861a91d70d443d483931405037602a80dd11d62c1a06ec05516b203726a9c67b0db218e26a3c5611a8d3546591860716212d665ac8d829a8f044c2a644818a9a12042a949d78df2275a4dec0b305da06c40de89bd16252d6602a853716b1341610486608407080c1894b598fb22afa4ffc66d03d61d745ac8ccc91cb0b4447249d7837a19cc6a8496d95223254572427785a20bac1af835d016e059413b48eb8fb22c0a472c36d1a0d041e0d982ec81bb2cbc3ec8b2880ab015406e8a7d148a041c47289d714de29b42d18d0491cb291453c88eb12e2253c4678b8f12da0c7466a88e5192a03ac28f83af0762131420a48eb94de29b42d188ea820f037453e8a4513fe041c4ebc9711116275a69fc3710f1609a41ae4d3b873a0e6c5a749d78eca0c744eb410781ba015453e89ff14de041c2f08d05935a2e745314a0b8d8a250a23ec2d71add041e5378b9d14c60e644d68b5317ea16740838a6b179a30a423e49ff81ba23e24a2c3991be523ae4d687a914c60e4c47548f994f223de50b8a6e91d70ccc472cd8912d9233e33b8a66820f1e343c4837106e6041a425c48d059911f664a8a6305ae37ca20aca0b002e006c00c88ea820f29bc2d485ab1412272c4c48415169e2d8435f8106882b1bec083c77914e9037602a810701ba298469d8a6113fe01d44b1887f1612256458a8d7f08fa2cc206ec10700aa212c18e80dd14a6294470183930732291c69f8a53063a210206ec84b020e015418f832501ba10547018db315ed03764258325063e037420ac8f715110376425831d0eca212c18e831f064a01540838d5307360e741c982d115ee33244db89f914722a4c03a896312ba23944568bad0f4a362457384e90a5623242a5854d095e0fdc08c8b4f103603743f588bb082a145a45bc56d1a09212e0838055119e294c5288e0307260e6452388b71096294a467c10705a201541b788cf15da23e44a2887b177222545d6896906be1ea429f8074928b23e46a388f595da0b441b78b051b0e23d403a8cf710f622544a24dbf929a252c44b8945975a0d7c29f87a891f30e645448b9d10e32c144388b0511ea0dbc50981b303620b441758c65160a200457e8aed144a268c4f28351128a01d435b84890ad6204c43789311b7e23e422a8dab0d8d36fe4a68b8f0cc618e247cc89711f1233e08380551ba62f4c701899f13c228846d78af71b7e21ec5dc8bad12d2233c3d44dbf9c0625645778e031b7d374e64c83990726374c168836f0f020d44704855f0b4601d44b1895d10fe2eb417580b314062a4c705c3330a12142c24d8597012205540854a038a5a14dc5598d8b1405382657b8399150e0e4c2968d8b15b5374e168836f1ba6380c4cf89e114422b242b6807512ba22545d6835d0f4e1ea45ef829b0b563822701c55f0b4601d46fecc250f5130e62b6807512ba2eb42998c390f51374e64c8d9e9b9b118c46380531386003a6cfcd1707360e74168836f0ada01d4299896312ba2bdc4db89f9147221fc4568bad0b46138c50982eb0f4a152c46481b3016e12bc1fb8b5082c30584050811c99ef0dbc16882eb016601d4620c5590a11041e0838d9f16112f7630286690c512cde1688a2291f3026c04f836311aa0a640454107966e14ec02a810714a623e462085cf944a268c4f282d106de33dc5828d9d12c6257443f8895175a0bac1af87a70f522f7c09b809b0b9e05945ee4d9d85a20dbc03a878b091222e42bb813b02860d7c6bbc2eb10fe226267bcacb144a268c168836f001633dc4ae8895175a0d7c0b287a899ef0b441b780750f16156424488b91a7a15dc44c813b06bd23e647c8c41864a326458248f987322a241ce800b11ef)))) (q (q (ReplayFast.packedGroup 6 0x2b34339875d129a249c4cb89d914321e8c3b7876d15922b442d78dc51aad27163eb89991436265c4ec8a19064a0e741c9876d0ede2b44564879d0b5e335c16483e50bea1d3c331867b0eba36b456747998b3a0c944e2879916e2363c1cc8a950b3a0c94168894d10fa0bac0598daf15f216b46e84b718fae16246c0805713af17e426c8bb68f3316741cc83930f3127161cc839306d216743ccc8e90fae16246c0829100ae17f4603879c820f0c944b682d100aa041c51e8a190fae16243b78a21138a200451487990db21e724e2c32505a20da41aa879d0db228a40de86731b6e25464a6875c820f0c941cc839312da0154083880112a22b5c50d899915062b343eb86d90eda26f41c58bb719ae136430185f907aa0f5c1898c050e96194c15884c90e4926f63eb879d19ae0b241f285f50e961d3c378866300f125461928399072625b4168805506a225443cc8a950fc6065419983e705020e442c580cd0c0617f46c48daf020a135c07385dc8f331f5c2c48d8100ae1e6469e850912e202cc0ab87a505d61bc45dc89570eba198c3a3874505021364030495187320e4c4748589137923a654a87e31b19041e192839907260b441b488e912a2041c4a7875d0cee38544e285891585271656189bd8fae360402b879d17c62606066850892a30c944dd8997173e1f5c2c48bb90f3a255c36c875d0ce6269a474c981138a27f44ec87d70b121e745f185090a7305441f2873d0c05041e4b887a511de0d541b5836d06d20c941cd8399073a0e4c2ef8e15020e1d7433b86731be2359c6ab87f7090223a42748538820f0e4c1cc83691c2a25c43d288ef06aa0dac1b6832505a2253443e89bd12a234ec6ab882b090213c427780bb020e1faa4a8c3250df212bc2a9854f09d215644a880911c0a1f5c3ce86d919a526f64a6887d121a0e4c1cc83691c2a25c43d2836b06da0c941ce82d116e2369c70389d71ab2375c4de8a949c2b2b5c5418ddd8fae36326d3c36b073a0db44a6890d12e21e941b48b711b4e275c2978ddc9b4f369c709c52f1585381e1cc8da70122381654a8e019b0e2ba26b3c6f91ace2b0a6f8cb711bbb2b0c6ebc7d70f3a1dbc36c8aee9b3b07dc0c1821c9ab314245b8c5890af22be24b6c21314b522e65b882ea902b066c132824488ab06740e04213902a015422a821290e314fc54348038a7e2a0a22acd5912da28d44d989f510e2200c1b782d108aa258c4ae887f112a2eb45c882eb18ca0d741af87a717be06cc05b81650536206c03987ef10de377222ac36f05a201d43c585730aea22e44098b6112621154363895910f622545d6835d06be1e9c5ef816505362d3a22ac2d1042a21fc6ec82eb016e115210ac89912e20852438c80315a628d44d989f506de0b442ef887112c6257443f8895175a2e441758c6506ba0d7c3d38bdf036602cc04d81650536206c03987ef1b5e21bc57a82450a8e375a438cad3146a26cc1b7807510e236726f3c19f043935661b782d10bbe27d44d98a3512da1ea44b8896f179a225c03a878b1a7e0d741af8d5910070c7c4014d59827612244098931101e21fc1b782d112b22e4417586c70366026c35187ef1ab237642bb496d8732200e548853f8fc22e72109c81500aa084c702421586ba1a7c3d3421396520c9451a89b313ea0dbc16885df1006084c43d8bb9112a2eb44b4835d06be1e9c03a829b02ca14fc7008d9c84272ca4401832506de28d44fa859d05a20bac059896d15a614a45728213064a0dbc16882e9042a0dbc294832505a20bac05b87a717be379c03a8963111637c26f3c32505a20dbc27f82ea92db0c946f34803864a381c1cc8a91064a0dbc16882eb016625b45698195100638462948ae492db0c94168836f05d602cc1cc859d1b5e2bd42d6896c9c1f06544014e05902a381402a4e0d92ba22b42a54e0b913e25a2704c119022602ea702cb29064a38145728e07064a0dbc1688b9105d602cc0ca880315220e644d6821592e2222c4a78ccd042a2e3a401c3331005379e284855900ea2afc4b186771bcd381e5dc8957171e19dc55f4e058a5e2afa6f3c94f171d374e0ca85fc9b670fec2104daf8af21422410c8210b6d369e3b6876f15e5205640a805511f31f8464c481594b623e440a80549adf244445749b1806a00e44f486e5837a0882049c59d01261db404bcabd0a6a2b42049c5890dca024c04b85fe8dcb1db44d88d6f08761b8e37186e49b3f37940de8a289b1b065419983e29adf16246c6405780ae35ba6c0c02f006626642c4850e80af024c04b80570c0520565948b2b157e0c9433b875d129a21f46cf8815161e0c9416881bd05da02cc1488b598a6a2b4a40acb5915ca0c9455f86770eba25344a58bad12aa254c51a89b313ea1db43b78b2115ea16bc2d88da716321dbc57a876d1642167451a89b313ea0b4428e851b01aa110c6d78ad309c620546c088d49b5f162428385f9083a0a3a6cfcb29064a2afc33b875d12962eb404889ad152235dc5728d87832a325a6bbcabf0a5e2ca240ac4e305a202dc08c88149adf024c04b8600852316242844025804a089611282210522060a5acc5ad16b13536168836d1a9925460de895105d92d663b78af491f301543ed8b2a80ab015447c87df16b229da6aec57106e61e3268bc3710f1530e60f58ccc97a718440f28648979f) (q (ReplayFast.packedGroup 6 0x16b43d24e61891e11ca72fc14d0261397612f828a84af09ec12b415182a20f9272dc76b0ee20ef266dc321059e336c3ae4e598e0a197272bc1e9052a192272ac1bb036a2d72652c331074e339a016c1b705a60bb200ac3310631004e0798314802300540098011194a00b4481853511d900b60168ca491d723ac5c84e538e5217fa728c68317ed393e2d887a89c9b03cc18d45b38b66304a3a0c3e307be1d043f24e4b8de61e9a724c4070c1218a2723c4d70e8939162d687a89c870ccc720c0eb17f138fe0758be49c7b0abc1064e3b8562083271cc333032a0f7a71bc18d0bf506860d0819905d138d62b2878c9c671a0c32d4e318962191a717c83101bd34e60f58d389c5b15642fe426f837209ba715c6850ecd26963d48bdf104100b600a8011002623b4298802d134938a630d878a9c4f082c3304e258df2205a711c4af0aa538861d0830702d21ea270fc6c31b863876242878891430dec3fa88a0985f1f646174ca58026004400a8ca484ef1f5464c402d869a00b2017c2770aed00b6017802d16e1386e18e8b709c330be41df82fa87db0fb42304e17867e0be270ac88f0611381e1a687c886f31fd445083789a130e746844e0583fe0afc15a4df183fa0ebc18c4ddd873e34343d34b738ce606f45b9875c994b329449b4dd7902223ec29485b69ba3196432f871104153716304860b0fd1200e0de88029b6f0d3c3b24a37946e370a6d6c7e117cd369e208840b16b9257e458895c8daf06fc4af46d58dae1b540304d9d868e363e06782f69b1b017402d86ee9b0310cc21a8b509adb223c3ab4297852e067c1214d6783a618e26acc90f10fe352e3138d3d8ea60ba2513cd6f0c4924165138019002e241267bc3750d8a1e2a669c60b05a62352618c32f0625301e01d8b61170d2f563e58c98970f12c40b58b4e966f0c1c14e830894371424285815b17a9266663f8b868c6318c431984a08a7319cc3ae40778032006c01f404992da01541a880770f0226643f1836f07320e4c02b80491002286a024c53912da01541a880770f0226643f1805707320e4c0248a8a8a7325b402a835100ee1e044cc87e300ae0e641c9853914370124549453992da01541a880770f0226643f18399072614e4048853514362a0229cc32512da01541a880770f0226643f1836f07320e4c1688091166e14e44b1887f129e0bac4de80b300662a025b8c19502152cde5418a1b866606541f3810b050228fa29cc36f0f161adc19283510f020e6450d8bb912ae26f45408539066606546e3810b050a28fe0ab8390943701d41b78559064a2cda4e2c5af182526862e18c14933326641cc839312da01544d087e3138926861cc839312da015429a87e313412006192880094071c1432d49b983622e424ccc96d00aa1f8c03b8399072626644d089b9138a26f44a689d7979a21f467b49c59b1a2a4a4dec677171d26e618e819507c526a6168836f144526866c68a8093333634541498f89ae17e24c6c4d7186123a63bc8a330aad1fb628f84c5182914e65608abb0cda2e3a1eac4c7182901de4b68055006201dc3ee83991a9501de3f6853900ee36041ea48718806141a1eac7dd00ae2edc26c860307aa1d9229cc3990fda14e2401c2ed17622f723f6c7dd17d60e641688b9d139e26345068a8d0ede1db44388a8f09c618343798d6d116223242d7887b11de24a469d8c2918ca36445b0856308b6373c1ac85508a731f7402b8d8110060a442c4879d17c61d840a887350c05120620e891680ef16242c6857d00ee26645db41078806280a049c5ad15bd00c61cc839312da01540838031137228ec59787d701262edc2c6853881273774549403187320e4c1a88093006228fc54a87e30093065419983e705020e440ab804880630c941b48801073200c43eb805713520e2c240819519ae13f626c860280631e6c0184481976e00b4017898f00670654199810a80630b4419287d700ae00cc3ae866300622edc26c8c0508770f5c30140338fae1b6402b8369129a252c43e8bad05d206c431e8033176e13642fc86030b3a0f5c48087a481270c941cc83930126200447487d708763634545443b85a20c941c987d70db21e7402b84f51342198c3ae894d10fa0ba40d8863d0066137c4de83fb0a6a14a42ce851b1565024e1cc839311d20e641cd836b01260c941688619037a19cc3ae894d12a6252c486887d0ffa2e7c17689b1016e13f43f688d510ae21d430586051b39024e3eb8057073210ec2ce809315161dbc57785ad192a2b7a049c3250726024c4a6875d0cc62682049c7d70db21e742ac835507260b4443e88d30902138c2a888d50b5e0b445cf87d706d60db41cd839d0726268433d809308b618346dd49a18fae1b643ce803119ae0b241f285f50e9d12062be87d71342335c0ca82c907c910ee192843b0eba14d43318ab907261b6401889bc88771f5c1aa836b06da0e4c168894d129621f44698bad173e1e9421d85590afa1e6457786d909011e66271854c890326844de443b8f3a1dbc3b686d915de2c344f48a2909c61be42408d56820f0e4c4b68055020e26e451d8b2f15aa1f5c2c4850908762edc29cc4d9173110ee3eb879d0a722f8a083c96d00aa0c94083859d0f322b5c50d89990fae10ec5f18b7110022b344e2879b13ad2dc656b832506d20db41b58353138a) (ReplayFast.packedGroup 6 0x5c0214f898036005c00c893a9f0f0cac6164f85802e00640114f838a46110c7694f81841237a42914f7f88ca132c24a84009efb1f3c3da87150e2601da7bdc0611ef310742834f77851e17ea7bacbcd19f93dce25d84449ee33c742844f6f84120ee4189471d8e361c7476e4f6d8122042273dc1d51cf618f27b5c349032a04127b4c2a30129389637d8e249ecf0ccc5fc4f658d0639ba7b1c7bd00153d8606582f69ebf14d455c4f5d8aca15427adc387070a01827acc509159907e60fc80409eaf062c1dd80e703013d563798cc313c535a632d8d690cbd3d4e3f087649ea3135c5cc4f4f929e1d72129c25300313d3610381f90d293d2e2fd873f0bf93d261c0837f00c13d1e22d8b629e8b0e9c1894c598f4e2f7c62c4f43818614227a0cf4114aa19b45854f418cca19cc52b4e77962619cc52f405780ae39da73dc0571cf539f602b8e7c8023015c008407780ae01da371c0570dc51b5602b86d49437015c50d4de980ae37a26f5c0571bd527de02b89f68033015c00c401780ae005a00dc0570035336602b8cd88dd3015c3744cd780ae335a68ec0571a392f8e02b8be2976f015c5db42bb80ae0aea5c1c05717052dde02b8b7680c3015c0304f3f84ea0de2272c4e509ce2daa5adc66d03d62d6c3ae4f3d8cca06fc5c4827505d13cee30286650c493ce602b85850b02018279bc1531b1d3cd6407810f10353a563038e949e670a140ee4f31866e36226afc0570036357a797c4c509923222796c05703a6359c31d849d1cf53cae54481eb15fd3ca62fe8601092e0a3a793c289050e0bf2792c0cb067e0bda729c7271ca53c8e3dd896a9daf015c18b865f1dae196a790cb290f7e2c0a78fc2b104153c7602b85870b160182678ccf114ed3c6e0f5866f0c9533c61a58cf087ff13041ff84729e3303c418d4f17838e27ca76fc1751dbd1ce62fe87390bf539d622184d71ce93c5633d865a9e271bcc53a4f1194f23c3e535852f14cd3bb60bf8eec9e1b1f8c7414f0b832a1802784c86718bd10561db83b508293c1e16483e89e0b015c3a387450592136466b8bb70f3903be077807a909712e44254f0392de2d4a780c39905ae0c32070c0e100f53bfe0c685fc9dfb01545324efb80ae17c40c98d1d0e95046e0fe8c4c814b029408d4ee5881e3b9277cc2090cb53bde1cc8ef591aa3bce4b787aa997332e450f45b58b6a1ea40b385169de310c4777c6f310693bb62de84149dd72eb445687a90f4a152c15084af18b13ba610483350625272630389c89dcf103c2188ee58cce20d2771ca6505ae298a4afc95f0f113b8655181bd14913b7e05781309dbb015c00b8076916f22dc565856515d9086610c8b029db703a428e4ed983fa0c4a483c0570032006c00b89069daf05ec5bb4ed585623752701c0f30a39375602b8dd480630b84018404985c20122109c211042525b63cf896c939b1eec701400b85c2002a390c69913991b5e35e86d68e3f1c7c042872080631e7c0184a0f86ee283a024c2110091084e3cf82129cab00a472a4d81807636024b6c2e112d927ae01489ea80171e7c0054da5807236925b9c32516e536ee4d58dba89031b6c24049438cd2250a641c60d1905282e3348a0a9ce71c447394b8780762e1a6f8c3311be1022e134808a9bef0aa46fb4b5f89822d7a12bc1ab04ad239e02b8019002e006c4734ed380ae005c00d801912b52fbe02b8bee9bab00646ea4ed186520ecc1894ecf87323332766c0eb065a0c5a765c7bb0f1138a61b78e289d931a2c63e4ec78b52304a762c0cf1d870d0c17c4ec18ab2141a75fc36f0f153af619e82f498fb0d3c3b3426d84e209b410e405798fa015a75dc1e11775385670a89209d731f2c3b04eb7863e06f46e18bb114253ad60758c029d67033c2864eb192c61e2a5dec91117793abe0fc83129d5b00740694d4b921a21f46a54eab859e0c220ccc60b0332189a754c02108893a9e1d98c4c997f1bfc5be829d1d4931f663e8c98947732fc3d3496b8ada1e2202bca3b00ae25aa752c6050c913a8e35c860718d2189c1b481b105e93a862af8a1e9d3f06a40ec4b5f87fe111a02bcb5f00ad3a762ba878c9d3702cc65e4e998662339a74bc1cd05f52d2633f8b4884570c6c11583149d2b1ae43134e93923a25cc49e4e91863e2502747c2d71bfd3a362748d311c893a2e0858109015603d2744c0cf0a113a1e314875305d93a1619482f69d070b2c3a34e8194fe2abc6428aa69cff0c5c71e83149cf70be417a81571cf539f617c82f50c7218ec0ab849d1cf70a240304bb38d0a2eca73cc2b3077a020c3914e77893e056c0304d4589de35120a4c5570efa05b40a481309ceb1c3c2e184ca99bb154c2a5816302763372739c6831ce307fc32d4c6f8d8631ba507c36f06ea0e8c4528c5e9213283c00c801700362422737c7d91cdb0b2c3a74e6b805600a43164e6980a624cc3634e678c4234f24cccae118722a72008c011133101de00880768dc7004437146d580221b5250dc011143537a60088de89bab00446ea4deb802237aa4fbc01113ed01f6008807c80f7004403d403f802200fa03fc01100fd0106008804093cf00444f340438022010a4adc01112b533660088cd88dd300443744cd78022335a68ec0111a392f8e0088be2976f00445db4b8380222e0a030c01100c1399624e84209cc7))) (q (ReplayFast.packedGroup 6 0x1d2a835cf5f159941a61fd842282631df40985061921e18920e4c1c90515417e4b8894f2029414e5618f998a5e2ba2098cf9911d200641558bef026218cc0d7504d96522cac824c7b9165940e682887a9175e414a474c17f02ee23a2098c779026133460ca8e8a85e30ebc067906082630bc47cc8a330eea0a9415980812092008400e84030842017402f84950262155c81c905f19a21edc3a5869104621d92668d05f0726198c66881b10b3a290c331850920d21a348265069819e077a668c1b10ede334458a8b2716663a5435c891112ca31a475f83691b3a29f282fc1b10b3a1dbc52182a505660e4c331868f0d261d2c0e287b7201a0ebc83087a912e2243c3148aa315162c4c82f8a70a0cf2b1482ec52f15d50bc67cc8a330eea0acc0409049004200741c984030cc6108402e805f092a40e409881b10aae1dbc2ce89ef088a16ec28c850920ba1a0434281df05e21d943db8b2d20b6303660690658c5a2c3a82ec76f03620abc1c9866320ba1a5c7f381c504620c5c83087a912e225bc4878bcd1656418e4da862d0f162a8c1b78a70a0c31dbc6688b31152e2ccc53e905f86de336a82ec2a505661a0c3a581df078a403a82cca43165a41643d48971121e189482dc9b516553fee7fd8b2aa0b329545858b0d1516392c82bcc9d1909415658c8e4b1641414e02a9015155541465308b3114fa0c945308b1f16622d6c54b50499f324122826c7a912e2243c826504f8fc61d2a7e8cfd115b140368068b30a09b18a4587504b921624445d689530f521d7459850498042108c20f8633091e40e681c904782fe05dc2ab503980322fbc15581aea0370eec1dc80188297052c0984f9981061df40428775077a406c81c8633083a40b43b78f990b9a16f459f90418d0e40ee34590449f331de40418085077a096c00e903b20823e64345853f208b2cac7fd904380aa2aa27ccc6951e9a3e64198831701f21422820c687167e135c3f185ff02920f34261874aa07f01545564f998d2a3d3419881af1f3208da81dc083010a40ea81ec4c10a3540ee64a83bca0434024598902116653cbe5d68e4a84b70214041801d0ef2081c0d78f2f04b6016c09885570982130c644503981061df40428775077a008400e83930806198c210805d091e125409885570ef21dbc2e685bd09923cbc6b08eef202240de3ef8764a02f2bac58f8c75158935863318d612012405a81ac2d1183140ce4da8ebf1492370c551503196422aa45878b2b14b62a4435c836f1d6d406e010901b08ce107a817c5f907a217ea814c51b1c232b4c7088b28a0471834324501f95a613845724f2b9e56294a80dd01f0c661df4042808300421dd41de9023203623d402f90290b3a16f43bc825b035e07843b786870cc62cac7fd8ffca05b3d6c815c32905e940a60419027804200742ab90258262017420f50238c6602140108779040e107c0d7805f04b5406e3be8021083e020c00e901aa0431efc584501f8042108a80ec6250f123fa67f48acca03701740988ff90aad40665868adf16162ae42188c82a02f2d04806501599aa1d72809cb2316222724597501187960f1c3a55009a022402459750118f721ef4583500f867e363a806cb2316222c6c5978e4b18161c822f4c5e91645402e58686f316153f4e7e98ad8a0131eec582500796461c84588500583d63d52801c6631ddf2cac4da8b2d16322c845878ae517da3bba800cb2d15ca169c5814fff8c9a2af42188ae29ffb2cb458c8f5516412fb65f68b189487290c586860d16153fee59687bb16053fe62e68fec9fef2b9c2d38b049feb181c5b94ff3858a0a2a7f8cb2d16422c3c3038fef8f52302c3124fed8b7a2cd27f5c56d16053fa62b68afc9fcf3c845954fe5892a107a7f1cb6b06093f860ba80af01e93f7e14785fb08ea05227eecb1d0aca2bc27edc05d00be0e427ecc10b1a5a02427ebc7e31e153f563328ea517561d727e9c53316113f462998529161216ec5754fcf872a0e5c5a74fcd83a60cf417e4fcb83d21bdc3244f918fc6065419f8f9107d2307416182c91f9617f430084d9012201840ac810a9f97171c2e188fc9f230cfc0ca87e31eb60e1426c84fd0c02015c2e385c311fa0b0c1f38f910e9523f600c88fc89fb1f8c27e4fc9857e3f1e1d783e69f8b1c243858edc9ec301847ad8f609f8712541474fc189363d6a7dfc6891e593ef616f88b09f771964330867f04153ee633f81c717013ede0e782fc9f6b146c28e84431f6703a476e4fb196862a0a7d3c67f0cb5350e0898d428e3b0abc10546578f6a1c7418d86571f011eb62ea85d30f621eb4769820906363e9c28c89ee8047005c0114faf86de3afc705835e863303ac19983188bdf17bc2834fad9f363e9c1dc87af1f1619827d5c0e7063138ce3868e329f531104021471d81e61c727d3cf9b06363c6438e8fa5007d3e6e1dd8e4c9f233e6c7c84f9388860ec41d78f929f4b11043304fa384020cc47cfc6831f3d3e865db879c9f3f3b5c74c4f9d854a1d2a7c8c17f09920acc47ec017003623f2643c207190e19842648f9b19c605f476e8f9113e6073434b4f9b899205fc15980189f330b1412d4f9787622fbc19483af1dba0c5a7cac4431f2700647c54f918e1e1c4476e4f8f90a2203a32bc5d501e6195c2914f8d8e1a1f3c3da4ce78656339a7c5c4410886) (q (ReplayFast.packedGroup 6 0x52c70c851b17db2cb45908aa915ca2a4458c8a5b14ee2fb4168860d0de60c7c6625039981a2cb27d7c2d11f5d28ae3ba842501fa04c41c98a2b0b3a414481c904d0cc629dc59687a912e2253c594905f8eba0c8454850398b3a198c344867b207216ec82f90a9a0b24286844906d95aa2b042938ae6a0bf40cc6ce905f0f5140e6810903900aa323c5325051826203f43ba8425205e0ef404282af0566428483686330d2a0cf417a8f5b0832414403e506d8eea40bc21283bd01fa18cc83690a5867e0bd2850c6330cc20fec2228fa920a3030470c4a2ba05e0ef40428a33055e0acc31983930cc6155c0a58e191456414482690a5211b305428d50519466305428d8b3f0fc617e424a841f003e05242fe4e81954a3a045245033955e2a5c16b9050945742843308a2b1f51404e81085bd11fa006c00b9033120d10961d78775205e03f43198131084a1a1c84f908d2152404c82050a9866a0bd41e28b9ca11b0cd4319855702960be47f6c53f208110961d78775205e04c41c98663211a4044212904d1fda412459a85bd0036005c7c48529126d3fb67f690a78e463b4a212c0fd0eea4234098902f20220ebc344867b041a1092851c52f11d9109681783af167e16f400d8fe5084942361d78775205e03f431983930cc6426484690a121464134852d0491a333fe468c8ab0a1472cfc3f185f9092a135c00d841ea14319ec33f909da09a41645949063212b14bc2948ab0a11b40bc09883af212a423484e509f891e0ff420f508d8a3a423428d509d9dba426e60a8522a13340b4194848f05f2052c2ab5095a05e3e2c28d509195562cc44b68a7893332a144cc8a4ea1173d6c17d5087955629e4168835ea0c72a744b68a6aa0932cc45918ac115ce2c6c7258431208f3274641502f810628cc8234d9d95aa2aac5918ae7163629e416884e11a6318346988e4a981b29dc4b68aa885e3015455740fd8efa03f20ecc6f30f5503f63b781d911d204c41c9877505e242441de8e79010a0abc84380fd0b76420c60687e10cc21d941a58690981b167482d84030cc62cac8248ff081fb23a484880fd077a02142ed85091ff6167415282af20b60e4c2018663181a1a4460a834b0a3e1d9407c83c51b3a08dc67881b1165a1ea44b8896f121e2f343168aa31d7e2c4a606cffb0b3a416c33186851d122cb48178c0c81fb16744749091080603f27a1cf4300f903f659587e51ff60ef415282af0726198c34b8b2d0f5225c44b7890f179a422c744906320f606c41b4823707d203f4284509191d20ebc84890132129425e3428eeea12b424447490110b3a100c59f8335173a0f148018ffb20b60e4c3318685165a1ea44b8890f20ca06c417a902f80aa3b867708a64a0230ebc84a48d791d241fc51984b9205d0bc617887e31932235a789cf1314e5235e474877511ae0ef404282b3055e421c17882a50b761f8c3a590850be21674201866320223fbc8448ef196222c8c5978ac115ce2c6c35c8ef0a1131ee48295011854a0e4c201900d1ea60c741f4906d16760c847884ff5952e0c8453e4fef95d62b142978b3091af0bc43ba88e902620e4c2018663075e14fc7fa859d0b7a23f400d8017120e235c6af88f10f72181c35c8fee9feb076417888e9179e42242ab4835962a2ccc5758ac513b62c7c21888349ac30ca44a442f18eea076447481311ac20ef404282b3054a421c83e90110e961edc3ef859d11d20ef404285db055e0acc1c984030cc63fd4806850914860a9415780850726100c3318c150d26147c07c823703620bc43d48971121e18a4849cab90a6e2bf27fac6830a1219841fd804301923fd26b0c77503b223a4098839308060ebc8489093212a41d46b050958b9a006c00b89e6a1271a0459f85cd1f163b7428f509191d214240a58bcf0aad423e28e851b1dba4236078843d0085422e18e8f52a113052c6d748e9810623a2843c1d9010a0204519907fa0fe155a842c66121070fec22250078f72401a7fac055154e2a8c5568aab1492299435c8ff4a1032c943798b1ca0ff052c2845031a06229da83ec495059907663be81d8a02716f4809507983b60a2a713c6851c4d008e2de8022a09714c456e50338f72240a809c01b00453fe6294853515653d4e82590730f5225c44a7875d20253bf65968b290f7a2c0a0ecc76f03b205dc4b044259dba1c94808831683b33d4c3ba84250aae05fc1de81311ff20cd42ce83930806198c21184270036017c2de90751ff62cb4595901d0f521a144b8896f03b2243c5e6903320f60da417a8efca0eb1f7c5ce4ff982fe3fe400d8422a0d31f643a5414b815a052a60ccc191fa7227c3ab4f53855e0acc040907120d20e4c3ba876f0cc23f4c83c83af1ea61edc7fd906f8eca0f24301505995b22b142938aea9ea7100c33190750b3a41641a58f53203b290c83787a912e225bc4878bcd165626d480e507b936a1e2a83ccfd305660a9483887df0e9541be56c8ac50a622c227e9d069055e0acc3308fd30d1d41268248b289fa71dbc83482af056619843ba82a5010241c41c984030cc61d2c3db900d209e41d42ce8fd30f5225c4487907720de025a83bcad70a662c1a837c72120dd3f4e3ba8fd2a0eb10944b08556a0e7274459949618846109c00f8960a0e31254213506f959a14cc57e506d854a0acc7ad83c5092a) (ReplayFast.packedGroup 6 0xbd2885c5bb0a35442621084951fe31a3c5e7904d20b6100c33190cb0b3a17042de85bb1656429c84181ff0cc21bc474c8fef0f4a25c448789c91fe1441e2978ac483f308ac62680ab03f102b62118775080610840568da30d1e441c59f4c0b98162722883c59d0fca413433185d10b9a429c88290e91ea60c747448fdb057e0f82882c0eb045502b6210805d0eea1a3c5e784230aae3b7c05651039d7e29ba056c5570a1241fc28e80ad01060204841807b0e4607ec330510189c2289a87fc7410d2d43f6072803e8e831de43a04c39987225c287dd02100a943e61b78362a1ef147c05589e6a1eb0e645ad50f381c600fa878c14b05f53b8e6478ee2a1df07ac54950e5867e04223a0c76f0e8143261cc8a82a0273f445984f4f863a3d3a5aacedd06291d063ba90c90e8216ec26e859d0046100c33184210846125487290130d06290c7f78f110f6e0b2c3a586f121da1ee48038ac116362b9c5aa890aa1db2b0c58e8ae921ae12a4806cc9d0f553c468068f5316760c847448f10a02716ec2de85c10b3a198c3498fef21ce43ac00c9012a1d71c44161904ea1cf439c874caab16222c8c5978a930d7226b460589c0a1cf3d4c7448cd49ea73d4c3ae90d7129a24344e450e58b7616f42e08dd50d26438e115811b1db94386104831a9bab438403bc01700ee375418d50e18e22082484247418eea432401185552042167420186630842108c6d190e10d062cfc2e6844721c64034872875d063a1424744851f01ee3f6c3a050e5929a252c4868bad21a627243d450e39e622cfa870c4230aaa3a2486e50df87322a4a86ed02121b7015455590d9953214dc55050d7955a0e6454a49c9a19e0e644e450d59eb6403a869caad163a2c9454a90d18de62d4a4e4c9c91545433e8678a8a9393272455350cf951e31cc4e050c9a19213745e784210846125486550cd95462a9c77086070c51432e2ab85fb02da41fa864cb3f179e108402e849b218f155c76f851ca01b2aac5498399201943160de8a7aa1870b0c3a544dd8af21372011c77d0045430658c8abf15ca32bc59050bf96321bcc59044cb8b7a132a851c51b2146147a85ec687084142ee15582a5051542e654090b78a6e2a2285aca8b064229c2858c5371611428e2e68edca0c705ec76e40238ef2008a819caab00ea29e2212c32316b5008e011855508493fe62bf80609c332b0c5f6c537160d27fe837859a884b1094319802309360e4c3318e1907f6106c3ba89ff206619f4345908f0a363fe43db8b9d17d940ce3b787750c66126c2ac83930cc6423c819851b209a412485190b3216201d453b50338cfe146c84e4ff9965a42cc831896d14d2149c5334e5d9ff22b4a4ffce1900461dbc3ba842508360fec319849b0ab20e4c33186890cf61a1c72e908f0a3642a4824903319aa428c8598c3913fe01d44b890a594c63c4c5a9508f9eb6429272ec393211e15fc03085590042146c72e87b705920ebc1d8825f00360a2c26b83c30c0139761c99049214642c43c6836905920ebc72e50b395362a642938a9ca1632b5c561852715d1428e4ae8bad20b2025c7fc8e4b159d423e2cd908f20df05640ad82fa9c331094319802320de15e428285830eea428c8588e19208142c62bc90b121663bb422390729ddb020c77650b3992a2cfa858c5830af23fec28286330cfe386482150a38eea008c83785830a0a10942bc863307261a2433d86871c32423e8108055154e2ab45528aab14922abc5328a990de60c943d38baf137941ce28d8b3e9f9b3d6c7e6506f89be008a1e5cf5b05e90f261e483cb0c0141a653b807515513c2e3e88f0aa0a30cb417c44258ef210924ffcaad152a2c7459789ff14bd30e6445894f0eba2aac52e8b1b18722a4a212c0230aaa1092817cf5b05ed3e767ad82fc91570acc7ce4425a05e1094011849b1b6622ac3ba851b0b063ce428284030cc6108401090511dde097c34290691cf2389a834cb9d1ac20f3c1e29078a0a3097c34682c90fbe1d945f383bf20f140be011849b1b6622ac28d90118af22cfa212c023093636cc45587750a36160c79c85790ab20e4c2018663010a0acc157907d0cc22cfc21287df1b793fb624d84209ddb02141de493b859241a2455c0230936109a212cffb1656416c521878912c625744878bad20e6189480587a682632b5c5748529165d008e3bc877d004503f6851893a80471dbc81780fd0c6604c43ba84250836107401186870cfa22ac1de808500fa28cc147844720fe3bb42ed87e120dd3bb628480ab0a3d22ae8578fec804703f4212841b0eea40bc09888ab00463bb246bcb311fea1d72011c41b205e0ebc46b901100462cfa46bc3af205e423c46b4f43a09a410a455c0fd084a106c3ba902f026222ac776cf43077932ae844906691fb3d6c65548ab8eea03f433d8689084a107420d902f0c6604c41c98663075e41442ce9013215e23f43d48971129e40441c990490eba2cfc2de8eed002e0c9445548fd955e23f42de8054a15f0ca400882f4a0a3109464a88d791ae2cfa515ce4b154a0b441b782151d7d10963ba80fd0c66198c2128a2b0d0e19f4345839320a242bc82285bb17d942be1a082f5078a2f9a856cffb165a1ea44b8896f12362f3458180dd21572c9454a8b1d190a297a06ec0dd0f19414681783bd010a305451983930aae))))) (q (q (q (ReplayFast.packedGroup 6 0x42b44b8891b190e3a02328c0910ca1321e1cc8a9081fb0d046c480fc97572b4c40ccabf0a4e2b92328c34117ce0f6c745816d021103f66d680ad9af62acc8258ac681572b4c7f58b2a812b1dbc3ba80ad015619ec04a84df0af23f9c282867f093618cc8459042815702543ba80ab204215e426f40ab8eea025424d80ad0c6602ac34484df0a0a15e407e8aab211643ea07ec5792116015486c40ab96521dd404a849b0ab202b4319802309be1a542828f390af21f9459f82c51f9a20641b48b2b0d2a0b14331878d12c62574445894f175a1d7418e83e70156235c86c80fd0b3a43fa07ec51d01aa03ec11b81e11e022a42055c31913163d3204ac76f0eea02b43318779012a02ac33d8689190e03f4328825d2042368c5d58fd0995742ac64e90d29757194412e90211d1201545d590148ca33fbc3288aab16462b0452e8b1b15262b9c21886f30c1a0e6416b8cc5063e3a2453c465199563fbc7449015129a254c4a5894f179a24745d68e812156194458b8a8d14e60e6451546519e86392c1cc8b3a81fb321c05680ab0d1219ec3bc87750cc6427c20f805d01fa256c81086511a2a3f465558b2314ba2c6c54986f31e9f321464e8b529a2b194484f841f00ba256c8108c390b3a431a61ccd15154a2a3452b8fed07320c8c61c4d159e863d5479585331a293d0e5538a5921ea2a3a328c41f00ba2cc47e8865081fb2cfc3318779015a02ac33d86890eea321c09680fd15562c8c52e8b1b15aa2a4c57382d7190a18342708dfe81fb198c3ba8779015a02ac33d8689190e04b484486630eea1de405680ab0cf61a24643812d083e125404a80230fc617e42ce85bd01fa0b0c76fd04f0de201e46f5c31d1a3504b65578b27163e298454b8def05ae07ac306812d115d321e3ba80ad015619ec34480950ef2008c6438deb04ba408486d87750ef202b4055867b0d12321c01180951d1237ae3318deb0b3a16ec8108e3700aa0bc45558d95954e29245528a65064a365271bc3291b1137ae20f805d213e409c2ab8edf0a460c6c22380850419321e0558023167e1f8c19981950c061d0c1f34be58b3a17f2453c6f30c1a320c4f187a500760a74258816b102223ec45385b7074612a4525804914cd0f760248a7881fb006406ec01701f902ae04a87790eea02b40118663209a02ac1ee80dd083a09743f28e891e8619fc5948b2d17ca1d7418e8509019a018416283e701ee147c28e8c49898a111a5f2d0bf12962eb4484d10f0f4d09762dd907f207a28ca06ec3dd209a18cc331909f083e017412e867f12b61f945968b29217e03747ed8a7706920f8415f90c70b3a173403c83211211037619e865105ea16741b490ff12de2f3406e907692b716ec8634655954a3afc539425d883e0174826866304ba2cb4328859d21fe25c44a78b290eba319c1918a908ca3427c863425d8d2a107c02f805d213e41342dd855702963b7c8128523003a19543288f8b04ba0ad481c88fd85f20f4c17d43dda09a18cc3318e11083a0f7433f8b2d217e437c5488b3f11fa256c2ce807913e70c8453b495ba0fe28cc25c81950bf523f67ad8ebc87bb2cfc319866316522cb420e904d08923d6c1ee859d21fe25c47a782f48893413460643dd883a23f47ad907f08923f7c25c85fb07ba0bd238fce5d21bd11262fc828f097241fa12dd08f1819080e0ca90e483f32d4c54840ab812a1de43ba80ad004602ac0fc91050d2907e6319802303f203c401f825b1466429c4f9895b0a3241fc81341f9a1c237ac18d40ab8eea02543bc80ad004602ac33f820303f21422101c4490e3e427c20f84950456080c2658b3e84070cc488b8edd04060052055c775209a02543bc80ad0c66008c055841d215e40e20bacaa712da29d2057c0af007d02ae34a8175213a0ca45e1909905f2176c2628c87015505d620f849500ba427c34a904d0cc605d476f85570b3a16f484190a7041219843788313063a0ca488c909082eb43840ba90a70b7a0c541ee85fa82eb438485385bd0bf102563bc80ad010628cc0b680950cf6111c5df817497572eac7404175967e17043f18efe825b247480b40958ef2020c519816d0eea02b40118095083a0a3c096867f088e2efc71b8b3e82db05f40b6412d8ef2020c5198023015a1dd404a841d0c661a5489285d10aae3124096817500c201ec2918be50caa1f94895827d035d449659f8083083a44927fbcff7166102560418a33012a19fc223841f092a38dc89450df9556437c8245129966a1744291816d82ea155a04ac0831466107c24a8e3722521f94040805f012a155c0b683e507ce0cfc7ed4def9bde2b62895c557189204b40b6806100f60f9413c81aea253174459a51278be20f92892c28f1c6d448e1b78b5314c54486030911f819a3dc287ac2d7064643d200ac03f008200527a6cf4d0081447619582f4a2370a041c8511980f22cb245cc3211171445e00b80e31be138de2e08e36a22b058c08e511386c60d7c14c8244a2231c1c3da4d0f829a343a114c22907bd05460ab815081bb037458149ef85ae2a4a4adced313de256a056c76f015922e645c875c815702ac01f510f95220e6455440ad8ef202b2884caa316a62a2a87fca91135a2aa27f6caa5135a2a323a0ca9114ee0c841754077823601da056c741004643fc7f684230eea4424056510d839e) (q (ReplayFast.packedGroup 6 0x1de43b781750aae1df43ba8f9d0452052417887750806198c4b08083010205b43918bbf066a1a14115900112d90cd6348904510c6389a178c3fb07fa007c319903b07ba05b45df80ac829305243f085fc84533e741fe877500421df41fd84030cc6106c28d90970d2241fc041808102da1c8c7138335062905d63ba877d045216747e6877900ee008c17883cb0ca223d4201866302ea1a1419c896d9ff62cb4595901d181641da0bac6630d223fec5968b2b20b63ba40ba834119de43fa47ac6330832256c81d465185e216ec328840311ea1a1480148f58cc61a447748dad206119462dd865107970bc404080850b3a0fec201866308360f2c7fd85db0a12147c47a868512da0d2c15f8f4c91eb3fec33186911aca0824596866118621bc447a87a49acb3a240bad05b02ea2cb21e5c2f1010a105c14787e10796180a178cd6505e202b42e685d100350bc66b283fb0806106c1788663212e3a248224d658b7a170400d433986723b625a6cb4d1601348e2988b0291eb416c4b8890f161e23d44e08a7492db0da484448f59382370c52c422980ee1a54114483585860f9234ac7b719310bc62e890a284531df411480770d021a343ef86950eea1d941a082f08d2b1674331879f0eca2e741a0877900aa2a9c5528a49200a29fa114c22900ed0f2e6bd850884531f7464c40779f9a008c03b83cb04520fec839422987fa155c3be801f029208a447a80831f8617ea114c3fd0efa155c00f814907f6106411486950cfe1dbc319877507ba1f962248b2c8453155c0a482290d2b020c7bb42299cbe052c28d869504523f847b54229866208a462643cb9f9a0ff403b876f0eea007c0a483cb0f6e17f481043cb9f9a01dc1e583fd0efa0fec41a85570fca23d60a5850912c120d61fe87750efa155c1fd801f0c661a2486d83dd0fcb05b45df8b3e87bb397c87843cb9f9a007c1fe807702923d2a12dc6b9154d01de3b7877d1f9a01dc2ce90910eea1de481085bb04b617042de801b05861edc01184030cc60f2c34190eb1baa1c4424a90710be23fbc84290c307ce07841b48f5b063a0f743dc8aab16462c4452e8a9314f21ae475b43dd9dc62c9486b8a951626409453d860711ea0c121e5c6630d26046c7f78a431de21ee45928b1d0de643b212dc41b215101de3be8fcd00461dd43bc83dd00ee096c3f2859d16560fec331868f0d2e368c59f85cd0ba2006c0ff86610de20a9c59487a500f225bc18e8bcd07c20da483d425b8b7638442de80770d2e1dd43bc8417051e3fc203bc7790eea16743318633083201dc12d8b2d16522cfc85f907700f225c418e894f1b12417c1e58a7680ef106420d86330eea16f42dd85c100ee096e33f825b165901de3ba87790cc61a5459680770e3d0f7641a8fcd0efa1dd43bc83dd0046198c20187790eea368c2ce83fb12da348c3418b3f0b9a174400d87110cc208248748f531aca319c6cac3231505348e33187790eea368c2ce8693167e40f42e8801b023643a461ccd651a4525b63ba841712da1a0c86a90dc92db198c20187790eea368c2ce83fb00421a4c1658b3f0b9a174400d811b21d23d4c18e85090a3e3a2407c80f721820da4799896d046e0c840f08a8f1eaa2a3241acfcd0b7a170400d87750b761df43bc83dd0b3a008c2018663058630e483890eb209e1a4c37890e3106a3b7c8744c398b7a170400d85bb0ef21dd42ce83fb0806198c61c8683218a3fba61cc6630d26046c7888fee87bb167401186630c66106c20c867b0d120f748098c3915562c8c58d8a5d00aa3d5481690ee987330e481680551b290f760ca87e3207a170400d82c30b76167486183e71eb60c7482c83dd00f2025c37984dc87bb2aac6ce83dd14b943162ce85bd00361c4468290e6a1871f8c2de83e50586006a860c6630d260b2c1f283df0fc60c741988da31ea643a285eca69037a2932857cab90a5e2b7a6b2c5331ac942b629a8a8092db29c453d896d14e9429e0de8a5ca13f12f4264874aa13314a456c5089a11242fc3d2896f179a41ec5955091a09a16fc7f34edf8fc63b7a844cb15164e25b45995077a17e1e92832c7150f9e430a825cb23165e25b4588504395c614bc55e503d8b9a16f459f502796462c3453a8a59151e06f466d5025a18a297a80bc7e30bf13fae49386ae9fbf254c48e90c09f9b1df404a4f8586fa403a5a6c56d15a125b63908b4d18d1137655d852f15c1108e2978ae4812b1dbc07e8775012a108c26e8f850d021a144b6904499df25c44b7890f179a41940d88cef05e93e1604a8f851f3b1f7c64c4f85812a108c07e87750046100c5e7842100ba126c4b68fdb0d220d2c33185090ef23bbc86385d10b9a3e1422382bf0a3e3d3607b83de92db108424d8e8889bb025407e84030cc6137434086850ef236b429f903082eb43fc0ba8971121e43344e0896d14e13456104831289bb02542118daf01fa137468a90bd0fba12543018d7b81fe1d9268ac09501fa1a443f08db691eb32b44444423884603f63b780950c661dd407e841d11ea141468a8579208134561a08f9c91eb02543ba88f511f241024adc341079523d674480fd812a1a2c34386330eea008c47a84df213e01743bc80fd208a256c328c687175503f602e909f09be1a2c33e86870c66198c1a082f501fa0da46d68ffb165a1944863859d21fe) (ReplayFast.packedGroup 6 0x2d6e26c806096b32a6429a8a9a82930c4c0f0859d0ef2278c3268b590852146c571402f8ede1df43bc86630a7600bc51e8b1d164a2ab453d8a5f207e2d6c19285df029132ae55286f3154d16de2db8caaa02303242865005925625ca801c7e711a93fe606582fc83f32aa40fc875d1fe32a441918a5a96d321f45e68ebf17221adc5b44fef95523f640fcd0bf12962eb40fc4fd98eba3f4429b85351f9a141c2bc8a6f06422a227e8ca6706422a027e6ca6906422a0a5adc39905ae0c8c7d88b5a9f87293429a8a4a9f6340843dc8ac30a5e14d45748ad71f2316ec7bbc5790b353d0e525852f149d3cbe1b782d106b93c4654c852f153934d67c88fee9293297c5568b1d12922a5486b8921064607ac4478ccc941f2b9c2938a0f15a930d65558a5d16462c6c54982d7190a07ac1cc8921111e0c14186831d01aa30d21cacb1f164e29845988a0114823fbc54b851105ae0c8c0f58b5b0eba0e5c1ca894d12a6252c49f891d110e408c18486f5014634d2629c83301bd2ff61b8837306a6373c6ab4a2b918634ea47fcfd10b6f16dc5c788ff0646292c6338535149a283e2bc8e8891ff2a0429a8fb08b6f14ec4a689531296253c5e6891d175a3a0451585b7162e2a3416b839911fe08543c548ff962e252c5d68a8d16a627b451682d714560c8c4438e211c4a253444b8bcd073234fc4d58373141e317c78885730ab23a2456745b79e863214379860d1906392c4e78a0d150232bc3d28fcb085e0e743fb88ff0a6e16da5cfc62f004528ae52b8a5921a2291a507ca2d13da26ac58b8a8d0d7e0b5c7108b531c4a317a453c5bb0b350ae662982b90f1f2cbc561852f1c7e2ba215cc5070f1d052615c875c805f05240178a6514ce43ec2978e3f14d50ae64a9894b123a2eb4453402f829200bc5c783251496319c2978e3f149d00be0a482ff0a7625344a9894b129e2f3443e8897123a2eb450790fb00ea3afc2ef8489057200bc50288a714b100be1b782d10092353c1928e4b16fa1ea45ef8b9f11ca28c44f8802e941f254c48e8a99154a292455383250de6320c03c8caf0852167428d8a9c829340544a689531296253c5e6891d175a3a040a48a7514e6298c6428a448293052415cca571eee2c5a0a4cf430de628ac5a98049148d00c615c8031204215e47b081490f1f1ee458d8b23158229e45558ad50de60b443c78919012a32bc214910b15cd1e3e49f84e11c7e2b9a018c55900622cc45578b3314c229f403a8325196900c63c78b1d165e2ab45928a5f14f600c41928bfd1c951e3e2ac878f16362c8c8198a5d14f22aac4ae80491e5d1e3e15c82ff0ab214ec7e1894d141e1e3a7e1cb8f1f860c945258c670a6a15e45264fc394ca299c87d85350af229a2507c94d12a6252c4a78bcd123a2eb43c68a0f14ae2c5c5398aa51eef01245154a0f941e28245328a7521f6177c4534a0f86de26445088a49154e0c9437988a70c1a1afc7e58e4b00f216ac50742b98ab20ae4810857918a63d865988f53958a34e629a8ad898a73b8c02c8cd512921ee44908b1d14be2a5486b8d3880b33b8c58d8b2314ba29e45498aab063e32140f5839900b10ae66298aaf166629f415c88d698a732ac7a9901516362c8c53c8a9315561bcc1b78c529ea725344a9894b179a24745d6878d1d02448c1b78f129e9b249c3564f11929a254c5e6891d0f1242aa777cab10ada2ada774cac308622ba276fc7130e953b6638987b49d6f13543a54c27984e1e9a72fcf390a0d0f6e2fc83db0bf5389e19f8f609abf005c6af4e1b9e72384461c40dd8032006c06e4e118af63fe241ac3a9106937564ad8b409af72aec29b8afe96ab205c439818292b715e4283490388d6240a40fc1b305a6079440f49498f7242aa453c8a71c95166e0ca8f4a8aab36f403043dd8d822d8a1e5c4d71b790f2626b83c882932b5c4ff8b2e812b2c6c6418b2280ef01dc24d8023012a19f4340868507ba108428285830af200843ba877d208a0d044a440958eea01dc04a85830936109c03b80950b062d5204ac023029201dc24d877d012a0fec2aa851b0795155624d86330cf619fc20d8d7b211e42721e5d011084d03f685e8acc8047155403b849b084e1dbc3ba802300ee126c2aa83cb0efa03f400f86331baa166c4ad80d3032a0d347ec4dd58afe41bc81d40238aaa01dc0118b558afa2cd43be80fd029235ea011c77d01fa0fec2aa8149004640a2098cb7f16a9008e3ba87790aaa1df407e8633029201dc01186630d1235ec85481309b3b2b5c4ffc535158504c62ac8d7b0122008400f849b13fe15fc0308d9d06d23d6c09880d312c6253c8368e1b0eb9367616487e307ca0a2c2fa825f055a36f26bdc3fb0a3527fe24d89ff21b535965278ae115c62a140f5902282631e340984cef8e5a1802605c5f507c92efe52681eb15052d66811864d08622af2431c19507c915563ba80770b06052424d84030cc615544318db30a361de477745559f3a15524b6c60509512586306864a8aab01dc0a4849b0aaa218c6d9851a91eb2af429b8b0090c7106c7e64651808600fc2904555a02201da1eec67d084d0f2e34384268673296c58c8a9103d63ff219ac3e50ebe0f7a178cb59157d08a655d8535159d05d66338323217105b653c8b2f15560dbc82541498aaa01de0118fcd003e00841fe83fb00ee))) (q (ReplayFast.packedGroup 6 0xbc3db869304bb0b2c507416f8af214747a5816f0af20974283496b8dc20e2c3ce49058036241247fcf4907520f92460c76f1f62008a424c90d10fa212446a46558a6a2862011c76f0045109e1c98399084e2a4a00ac3311d5e262c00a446195420b445374427976e0cc461743958c52121c3644023805e198c29d80230ef20e54588896b165d0e563bc8023005e198c29d8395084e2c2c8058ab9161a1e944b8891b190610a429b910b15f9109e01780230ef2290c21390811b3a386432a87a4884f14ec331802f00461de41ca8427157614d429b8acf1f222bfa213c53b0cc6008c3bc88c1005e0e543be8a4311fe25c44b7890f1236253c5e6841108c2109c390844b1905109e47a85bb084d11863ae831d1872025c751846091ff1e943d486f319560e6447a8e3f151d0e5682983952016330c80c439589ba23042978ae3133628741ca48c19326285455e83958de61e941ca90468cab25c448786548e7f362459f46558822256a237c1b72225118668c85bb1869112639988c082db13642374023805e1124331853b004627e451c8b1b16222b0459786050ef22c8c35c86f30caa29e43be8aab02da3afc206840712c625944ae891b12562eb404a86ad0f4e12c451584608cab2c6c3798b2f0efa2aac19e81f9123225bc4f187a716a607841c985b786262a4a15cc56f0d861e2208acea5053a1e9a011c59d005e04540118ab90a6e3ddc57e4023822a16740118ac30a6e3ddc5834023822a1de40178449057216dc79c85070046127437745b7805e290c2ce805f0b6e008c6d98411179e1adc39a891112ca1e242ac877d219641ca2dbc6630b3a2d0c283857917fa2cfa213cf7711e90ae6521894d121a10445e686630a761df42db84270d7219544a6890d0d7239ac5e68c6912962eb449386f30572392c35783531421109e4a68bcd154e1ccc16584268b6f25345e6890d0cc616dc19e8ea28b6f25345e68aa70b6e1cce3628d168b6f198c399442792962eb44a9891d129a2f343318a3113e226bc58b8aa714ea1c7c65f8427129a2f3403a855905a20dbc38f89af1462225c43e84f50bbe16dc2bb873f11ca04ec18e835f0726346a399c94b175a254c48e894d179a28c44f889af162e2a9c38f8cbf12b632342d485ab1aba2d8a2dbc59d202d109e64685a90b5623fa08ac02f20d61de4017859d0892198c2db87330e6a367461c85f91c2215ec213877d022916de01787790b3a112433180770b6e404c61c4c8d95fe2c044d18a25057116de3be8d9d022b30e4521859d0a76177c64e8c35129a254c2db890d179a247464686271cd63afc3c582e5154e2a6c4e98a11022a2a9264ec2c700be1f8c7ad8a0e991b1ae404b45b792962eb45398a7514d228242db8e4a986b34645fecc951fb12da65338b658a6a29a2507c349032a0fa24bbc0c11d8525ae58d8b230de628e44db83950f4a327404a44358dfa10d4323494986520c4a0e4c24d0391240e3bd8aa491ff344c5b148c19aba355a454c70b05860ea477d83e4914f14a450e4293852a2df4149829d043911be368807708dd20762948a4e900f1224312446f8da211bc3c7c57b09411c7e5e6890d0d86387479d46ed807600e432545b78c0a252c5d68953123a32fc3d1816b1d4a191c01c84b11bad12ae1bb8e9c889300bc34944118cc6100c646802287b710443618624874712b41f643958f4a25bc4938bcd12e2243c65c8e950e4231a45bd848504e2051425588c107d90ae64a68953129624345e6891d175a3a543908a1f18d2320c65f8e4b04e212140a28c0683f324345e68ea282931dc45084115990612c44f1875d129a252c486887d175a1b5c5b28e4b02d60a746038073169e364405c88a9005a0e8c6fc82cf11a901662148cf4806306f474a402f805e2cb4017876f00b2408469a876f00b24084017868916621df43bc8b9f0cc600c44538dd520b10166017868914c21de43b78b33166214ec6678b9f0cc60e5402c8a7d065239ec72f802f1ec10166192875d16d22532017c76f0efa1de45cf8663005e408482686890122016408a8c351c360ca473d8e11029231fc80886e900c227dc25081cd1205052671f90a0822b1a2433187b90f1e252202cd02100620ae2017c02f16521df40178aab0ede1de45cf86630d1201640fc83291cf6045479c8eb2822b198c5cf87790ede00bc3be8aab0d1201640fc8a5d06522b0458d8b230de618345978a3913f226dc56a83db160a15b40a4897112de25dc48d8bcd17a63f2c04a90230f1a25ac6ae842d085e07841b483710d7e203c18b82f716c2317c3f780d501662d3c6e082df022a20720a4c6f30c1a1e943d385a90726052448c8bcd124e2ff43c643db805e1dbc5cf86630ef21df4555868900b207e45608e3f141d07e652e8a7921f6012471f904880b32cbc47f8058805f1dbc3be8779173e198c01781f908920cf40e98e7b0c7a0bd4376805709320f6c28385b687b7141c61c83db0b761c7a224c02f0efa1de45cf86631fde16dc6ea88070a0d07e65cf876f0efa00bc3bc84490cc607e41948e7b1cbe1df401787790cc607e42dbcad31cba14cc71f8b02805f1de43be8663173e1a242db802e9c371f8c19484d90e86135c7ad8f9707c116de3b785b7065239ec70d85071872404c2dd8d189cf7017c73d50138fc6386c2fe85f90326) (q (ReplayFast.packedGroup 6 0xe643ee82c30cc61a345df85f302da3d6c1f44937868224dc29f8acd1562199c56c8ac7200e1f743468bbf012217cc7454151802216f42e0815114ed34ce16b8d32a033246478d50138d6e1d1a7f1c7e305861b34385874690333f8c05685c10b7a404c40c82e102a31f845e58195069a1a340488e8b021604240718edd01a60b0c1d78150a02724dc8098ad2a02b1a1c5e5501385861f845e58195069a1a341f38091075e3a2a808c74d188b31143a34937802e006c49b48ed802e006c00c88ec926f006449b4fe3802241b2406c6fb10191c7e3dc871e9ec7177c7b14f25870e3c924b6c66712d93d762718f5c81b70c1c06d80d91fc511263dd8448901b1eec4064ce99cd633a2024c79f00912d560468b54997f110428d4bfd8cca32fa109c2e1042517ce2f98bfc9f7300847dc4fcb8c1a3f2a782c7e31e0938a61688e28903f184440f493b8dc224ea7f7c2d121f13d5e2e58f569f930cc47e44fd98b8a32526f4c2091bd125ae3ec896a9ad71f3c6b5411b875e046a1d1c47f074539861948c3287db11fc1f643fd87fa398202bc28900ad3f4e37b81f120453b962d38cf89d73026c8894e8f89261baa484cb2d12122c6273ec74f1a4a0b3273dc2eb065f05bc43d401180220cbc1a0834b1cf61d843db87df207139ee0088eb89bff2afc3378a5a98db13b46364d65839a39f2679c27f0e9d33c60e68b808fbb1f743b44cc59fa633924e4ca6108fa291a197c0110ecd0256334809481f3127c24b874e80231dbc4e48b190eea0044678802301f21a2c4e48663065e3b8c28d8779085240e43db8765063a2aa45968a5b15222c8485f83990c1a3312678c011004603e434580911392411419787e1032a0d3479480831d150cbe4e48011004603e434590450a7e008a07cc77500460cbc6b2851b0852147400889c90cc61a443bc86e71486416c03b895b0a0e142c7fd85591e7202cc64a834f01f23b8c67882c516562aa43c4836f12c621fc48d82ef19e6192a6b2c77513922cac19780111392198c55487790dce416c03b895b1ff62c8453b8ebf12c6246c5728b2d157e42fc6574c21957e2e7e2958b02865f1dd44e48d650a361de4214905b161e2cb45698abf217e3b92008c7750cc60cbc01180110d1627246ff8b9f12b63fec3bc8c208023008c73d83451bfe27243bc86e700ee141c2c080111e7139ee3ba8dff13920cbc33187790dce01dc4ad8ffb1841397e8848b1498432cb4484d0bf12110cbe6ff8023065e30845cf8e7b1cbd30860118dff13921dd43bc86e700ee256c3318b2b1ff6308458749099642296c5489057121137fe4e480231b5a0862610cc21165935964e48baa98430cbc6108b209393008c3ef89c89863146c5744c2183f224644b789e31c9607841c98c3093933264011412d825a2acc5748ae3158e2b7c7ec840f1aca3084390412d94862efc0968dff1d1e435c2548919123a24344e4900709c2103c7f788aea00f432454d4bbf8a22290c0968dff177e3a3e5258abd15622a6454084e11d1e32125dfc4a91242247444789730f56149c5df4fef95160b5c5514bbf95362a0c5df82d7061a14544574dff9f623ef465586f309c210c452c8dff151d3f6657586f315c53f067898a7c9f7b2af43798ac49f67402c58a4fb195a21bcc56c4ec394862a9458b8ec316393e4613f828507c93dde57487bf15b93d8654a87bf15113bee55687bf15413bc657f87bf16390046008910c9d872c2c5678ae115762a3435c840f05ae4402759c4d91eb53a8e18f8a789bff0b5c6ff8f1a9c2b0b5c70a4e9d83a20a2a748c89906bd38761da83b71abd386e0ea863c829b05340304807890a201a6e5c1d11b95375e0b8817b021137567d9851c9b3b0cf48174907876a0edc4834d6b8e2a34d61da87b49333266452783231509346e16b836f1d21345e2978ab899eb0c944ac4cc38d7a250a5a6cb4d164932760c985fe991b054428442fd86920f9a119c34305fa08cc0854c638ca2039428e40238eea008a61acd371ad52de6065818f0215202e7938f388d1f2d0c7448fc1201d09563bc907a835f0c84631402f84aa06ba011c023005e1a3a011c02316622b1440590b09457027c05d480b80462b144058b310b764172460c7d90f3a0fa40c78be29017008c5988da11eee008c7b045759b823ef43f442378ef22c9a0b9c5351589008e3b7802282970e4c77a40fb82fe05ca04ac2cf0c0a06f418f8c8510922462011c02f11822c4458d860500461edc3319021165e28ac0a5859d0b7616f42e08ae71abe0a341618693158210c43bc8b231de2025435c86f3080e246448e890d124e25cc74a86af0f5606c4132819b072615d4555839915260cc40fe8df107ce03ec11b457593f226dc1a8837d048629e443787f309da0b54457416f85a222c20a5ca2b06d223045978023204200bc5888b1b0c0a28e44db86630a762b043bc8b230d721bcc5bc818d186a2aac2ba8ad50af205bc5738ef1195e100c48c850d124e052c4054c3586fe3d2470884d9202d2de64608b1b0ef22c8c0178b11165e008c3db902114562b041b48a39136e198c29d8c35155615d456a85791e95202e35684590aad15d637986b90c0a103c7729007085e10b4485891116f2259435686af0f2208f42ba8573101530d61bf8f491c22347a5fec2c30e163bea515c0232042) (ReplayFast.packedGroup 6 0x196c2638722a2bf05c47768fbc9cf30fa41f182271cf2196a8aec683059608e28accf9719cd45566d1910d893a127c2834da3867a31fc7ad910c91af127428746cf8d9e368a246c70500be1b443a4848d11ad1b3e3f186ce91af1dec8aa86b48d9f0b2c8a986830e0a456459887470d6e1b343678d1d162a2ccc562867122b6258c4a785350eba235c56c831d18fd456e3c5836904b945663b6904d0e0a1a0c32d876d209a40843db825d0e0a1a0c7418d1d00ae0b2c0c9874d09ae07fc00b8bd702fe17f28abcf4907560f928aacdf71405454e10086831405446e56a856515ed0fde388870f002d069644c88ef12c60d7c1ae854b0f2206941fb848304d2350a687c3e307ce343c88d51518f9a2f042e280f70bf93c666158f190a35453e3e685c50f6935065d688871a8226b228acbad110e26b428a847c9a83350423e514d8352082a8a5c4e312bd2db66428b6d11cd2dde0db8009005a0ba40a0885c80833e9c020820116922ddc0bd8316a29317542e980169f1300dc01c8eab139d0a863d282a10f512f5e1a48bd69d4321a43f58e598232444a6afca971cc62a12668cb230ee62cc203fc3bb002d01f6732850e80f701fc03e807b002d279e339803091db1b041ba878a91430bb4174814104ea2282473c32303d63b3a0c8c3a7063500f637887a680371efc75040198d06396200bc01b0032005c021803d0676239a01ec0170032006c02189e71f1200f466888ec81bb03340c881028087357c00c801b002e010c76e851f01b9451e275861311a9451624a849b0bfd3c7e56c856d16653c66220851d01cb03a40729049007d311662182a70e22311278bc51902fa2062405d005103205f428f47d58faa202a761cf1f0cbd01065a48441040219fc2638fa71e3201046718f171d853cde22e86f50d592f465e8875c9d6328843ba8a409d2741ec4ad44a99d2612a2405cf3710162d0c744849b0b2d35666ac8eb0a28708fc1ae4add95ba2ba42af8ada9ba30fec6e8512b8ef62c026f7cdef0eea303e607912b158d31ce6398a9493b7276c599514195de2be435c8af2981f44ac6074c43854e310a611c681184544fe2e285f883fb07f4753513d8f121e3424181391e7d443688680608fdb1fb428e513b8b221082659cf9d16590f4665983d11b1144e654b8b1f03d63aaa89bc1d500c144d60109133835235a2898c42d085e2d4245bc8b715f22c1c2ad8ad6a25f371430986c697ef185446a44c3898611d22edcbf716920ec45bb45d78bae1dd42ed512d8ba6146a6cec0cf0a163a2424d8d9ca257138c2708ada9d7b0e2475e4fb79eb63edc030512982f60ef2892c90d1d2a06dc36b8bcd0c0e287c634880705c60ddc46a880f1a8a15da891c4bf0992180288cc09d02822d7288bc15b0a113cde06883471e6e042a88ac0e51f521982888c34f1c560042887caab1c5229e217ec393032a0bf2885c42903c2193a884c537157d0fb61f682430d6143868708ad485070a0c14483e4a20b04748894d678cfe359a881c6bf0d82203a478c01b002e006447850f983120bf27bbcf7715cd43d636e8748a1e319ec32c4e3383f638ca328c0170ca143be3e79110835b06b410550ed83d6088a874ca85064229aa4f9c9f31521439e08e836284f709ec12c4fa784023e9a872c0e71785438e5948b0f0ce22afa870cac1081e2c4286fcb8303a2018286ec3e107ce3d247ad828921b7054c1c850d395fe19ac55b50d1a1122aec866c6711615432e8418d96a123424458c50c985921d1a862cafd0f7e2c4a07fc3e501fe0f82861cf410eb943065048d9f140942f65f78db30cc142e65898bdd14bd42ce5898bff163942c60e88238a153073431e5031a0622caa851c52d14a5428659286071625427688a8362a12f1d541af50918cd62afa847c1cb0c714226332866b15713cb61a18f2ca10b0f8c88d83e6a0ff2c4c53d8b7314bd41ee3178076a0f3440c55042bd86fe0af41ef479783121e5a83bcb2316221ae459750738ce219cc525507183fe3e9a82fc25f20f14176061850a90173a24067834710160d1c5a180770ecd23b6476852b120939c638c8e70a0b3111440c504b955233345485049989e0062802c4c509921962153c2a70546196a7e2c2a9055a196a7dec81917de2ddc32d4ed58d5a40143d340418082010c32f4651803600643284bab8886146a40cc65f1daa1962261c4c309821962263c65b098e197a10cc4bb0c0105b67a483e2825b3ef455d4011843204b42dd877d002105467e28d1d0d6904b610c875917561df440c815102da04b485950479a021ba2822c1930c0530963d48c250f1540f614381dca0770af447f4cd1869a334210ccf9d043140c6554836f14ed3ec67d88acea05f26bc4f88a3116c540a64d389e914522d8a49bc0eb067624dc6c4501d8d7229d2761c0f31db93a2e3748636994313dc1754bbf83a218e249bcbef062d239e01f8041062d1f7665087a68c37186c3c6476385b61fba2dfc05b03aa2e0a1a0c63d00ee18e20b6c3410fc21d8a096cbab0ede00442e085bd0a7e0d043f0812d11ce05b476186630fb904b600885c10b7a14fc2df8937002216f43b785bf06821f842e08bbf15be3e24559866702da04b434687dc82db0b0c38585f307d23d6c0b68d02977f00442df90590a4e0d043f080110b7e16f42e08a8111da)))) (q (q (ReplayFast.packedGroup 6 0xcd211ac0cf0a1608d413b80cf068e3b146c78345039e01ec20b911700c109de00e801f20ba25dc74481d30936108211ac0910bee2f9a119c27704662d0c53b4233867628bc596827704662b945ce823501d61edc19d876705fe2fe41e88aa90d16002a119c2e106761d9c3318b9d0f6e0554288834b165a1f8480082330d161da4606434b86760d2c55f427782aa09dc57286e7173917be067905086971f245cf43358f6e08ca13bc0eb0fd908d62f78c9484672c3c0aa834d17aa2cb413b8b2b12121a441a5805b019a063c284810b0ab2161478e815b046a2bd45818233066a168c53b83930f5227344b78aa9179a287c3b24909869a1d9a1a5c1550d220d341a580cf1f6e458c744434b87a22cac5ea8b2d02aa23e4581834b12121de457a490991f22c0c53b8bd5165a462c3e5434b96560d2c82d90bf15ea14fe2af8cba87a32a4429f8b03173a0554348834d099e2b9407583d1045a0c5a372c1eb063e19a437247cb8ef62aa23b4c3a7062607843bd8ffc8e03045c5b141559932055457286e78fc2308233ec06f00e21c02254c2cf037a37b20aac1550f961da459586e70d0a296c33e8b0f0cc605542548a9117ce1dcc53b8b21063e06f4018891517722e443eac77715511da63b581548dcf1d843e5815582aa2f9c5d980910dce17de1a38e890faa17dc66046e7957e2b4c0aa8dad1a45055634a84a9152229dc7158a5b063e0d342538c3d01222ed45968c0d0dce0e4c48488f90efa129c58781bd09522a4418f8b2b059e1da417680b30a12142c085849b02aa165a3b4c88112221da249bcc0905d124265958a9114b60c7c048834d059e2afc569877d15ea15942988b030fc206545b883e301660da430d46e7869a129c5878bb5165612a45488a77059e2cb46f9890d0dce40c47158a5b187a1da601887658ef62c82373cbcd19ee21f451a89f513660ba43c5878d05d606dc2448e670ab2050c0598c5f11aa14246e08ad28cbf110475e44a9867632545a5865f131612a232fcb4b088632540bf89368a333e4c1d8865f11820c447c044a99f521464671438580221d9c3b787751d260e143be9040870b00443b3907b0a0e3ce43ba87650d0e34b43db8663070a075463b8c1b12110d2e3488e2b22221dbc373834b18fa198c03b87750ede256c581905b231e12a457285070ab21e244b1895d12362eb45968b211632016667c8059190512a65218b2d217e2afc2548b1886971dd43db8ffb12b60d2c03b8768a31f1dbc5954b4587ee19721a2c345168946362208658a3170e644e65189810606342e38f28a0370acc00b4c89a036110c644433995ea168c19c51878b4633e27a3c45d1e8d461616888caa30716345db482783ca209a3e9c7d31931460654284e9150d45f657584e915f5401e8038ad8a2f3290c46a50a38ed62c527bec08301021c92058c0b100f537ee6fd8a70918b0edc1f240ed955e0b4453e403f81da00fa0ecc39903b1024e0498aee85630ac41518746874712b4121886f118a01cc2d883a29edb06543f183e89083127c1438d1d0dd21bba2f1c2c3076a0f9a13cc27922f209e466a831d1082292402a83b32146178a420c27914a6335418e83a710810f663a483d90e893d9e52c86b914a9207620d863c84f3335418e8f7d103a1f8c52d40e387be3da402d827906ce1df45bf8f6701c604ca7b4cf690625207652d81951f8e3db440e8f1d05920fa41f380570762005c26b909f0c0120760ca8f6d1e0e20745264f079e0e335a40ec1951f8e45f400b84d71eda15645228a5f103a0f8c1c983b3074e2984524807512ba2eb43d4859d1fad207652f81951f8e45f400b84d71eda15641b48057103a0e4c1d983c114c2413c8bfc6f1147545f61d8881d9b1220727b6c1951f8e3d4400b80e7032a3db27bec19519aa0c743db8f7d14c21ee452f8a5b1f8e2dfc00b84d71e0e335c3014f0787163c1a8bdc58d09f93f1e1618fc69efb06543db83b307ce296c1618b7f062a005c07185c91ef945e652987bf0f7a297c8bbc76b14c13fe60ca87d9067e0e241f48f2505922f8c66b917098d716246354ec39d8619621a1c3431ff145d61b291690aa145ce468892ca2e30e248b7c7db0f3945b6089835e99e3008467846cb92661b2a062c0c500f545ae2e485cb002d45a6468889c97e311147b98bf0a2cf13140be80169f3f08047cf4fab866e3eaa385c7090e16005a706ce0d0f1110263f5840916c135b616b8d6d199934ae38b8d2aa2cb05fc00b51638936142a88bc0cd222d458622190050a3538ae1a78e2a99771eec2d18cbaa2bf053c03040c7818e01ea88ec6ff07361e9a7c3c55f1c1a33f264ec7e319393dee3bc83ff0d6936a63078da88e330edc1da8016840b005c10282530e320ad25a3c4410a36170c75e442188422d1c03d4ebd8a3e3c5c28d4e8f9e3a3dea73cc6390c6e075420e806099cf03442c5850898671264375480b9016146a460d00510311e4e58a8afd0b462bba391ce6b134d131e3db8b991fcd10061d58016845f05ec08241c5845e1db40e2422f87120cf416587d917c630740aa88c0838b1e4c19e83890ed607141008f8719ce398488e80f71dae08bc1f441c5a2aa131c33f833d071230cc17a80c1050e0714117807b0dd63a3c507849d08023ea405644c79d7a0e2419e87711cf2457c1f082bf044e) (q (ReplayFast.packedGroup 6 0x135c23384c10f1d11d633189b50d063d9c3c083c519da096c06b894b175a01c43bb89db07560fdc00b87b907261ea40f38887087231cc3208a3102d21e8a0f3c781087231cc4da86b719be16c46858d23228230a4221846682d31ee46ee82cf19623e1404b40718726198c4da86831ece1e041e28ced04b6035c4a58887175a253444b843918e619045f382d708ea27c45188071199a079c0b489db0f7231620b4cb0d0d8a0e4c76f87810eea0edc8a08017094640bc1b9916c81af1e043ae89bd1ba2276c297916b1f6a348a038cb0d0d8a26bc5f383930f0231cc76f89b502be005c1de8775228201c43ae8d2d1ba101c608b807105ae25344a5889711a6221c1af8365199a0c1c3c38373033e035c0b4854f0a9a0fd46e644758f0231cc5f382d707263b7c35c847513b61dd41db9141002e128c6ff894d1296132c44b88d3110e045c183835f06ca05a43c386a50a9d37fe4da87810eba4314696d16b1977135c7eb44cb8d7228a44d389e90d820b5c4a6894b112e36ac4438ccd03ce078c2658d4306e60d7a23ac2d707261e7c3dc8b8f077a252c4a7815f175a221c10a8bdf1bba0dcc265425b8f0226d434183c50cc610e463986411dbe0a3412d839307520ed44ed87b9171e252c4a78bad110e2f7c5f382d71c422fb40258373042a1e8a12dc78108ea096c4ed4475936a1c446768c91229e37fa12dc9b5058602143c08683078a198c21c8c730d6e1ee45c7894b175a221c6968d2304b6342c1d08c0918521ea465887e321d616742d884d9197e45047ad847507ca1df42fa8193218d096e676825b19212f9e55386b915451e8e4f88c5884b71e044da8683078a198c5c7894d10fa1ee4146843918e63b7c35b90eb09b2096c5f68be719620cfc64c425b936a1adc87584d90f021a0c1e28663171e252c5d687b90f3e10e46398bdf19760e643d185af22821df412d8e5e997726d43f18b8f12962eb43dc82c3135a01e437c8aa7032a23fa21cccbb0872348a76fc6c30d7e2c3265dcb7f19762d2c6f483189daf0c443304d658b86171c00b4439936a10e43c08d6488931ae436189f1146226bc2248aa69d9342248664eaf8a6e33b25edc7cf1dbd105e6d1811b06622f0c75780f301a6005c21e841717b53a4e3a38d250e4939b63318e6d1e81399e3018e4785923c726dbcdb71a461e045e58d649c7b1f8c1fb8e47185936de4da86b70fc636dc2218c2d1b5a3b6a718c3b71f1936de35b89b50a3636b63f185c30b8e30b61fb801705861d1a5fbc2d917ed0cde19b8c2c992314dc6144c79892e0b32072c44108860392616c0eb185930a66db8afc97db132c58686c5205d132e36086b92051119e3f184d7099616f46de846717d91e3e3f1878f1b7a2fb60308e1119390f165f68f67185231e483b832318e60f1471b8e0a878b416c6488bed1ece31e483b832318e630a45bf83f7063a1adc7cb83c519da36b46c78e2b8a6a341a705cced1bff14bc6914dad9eb60f0475b43c598f230a482d831d0fc60f146c78b3517da3d9c63c9077064631cc6488cbb81d63e4c28f4c9198522fb47b38c7920ee0c8c639831d20b61adc6d68e371d9a38f40d48c911d9a38dc71e81a9197637fc1e082f49bff1a4c6924dad97da36b46914dd1a18a1efc6dbc6b9160136b65f68c791acb41dc696c52f19d9348e57186b915bd31e66148c7920b530a65f6905b1ece32c419290770fbe30a2683cad10d722b32676cabd0d722ae25f6c31d20b6297c5f68a7b064a40dc83b4bed94be416c5f68c73064631e483b4ce3875e0ec400b4cbb9f2e38da5f6cac30122416c83a90771976361c5f64cbba0b641d45618f9920ed32c680e8a7099331f8c7ad83e307c2064c164806098fb45ac3da4c778e1a19ec6e387cf1e2a0ac48a64c218bda420c28348c5831a231260dcfd720ca45aa609cc130dfa38c2606ced7062522e6532834d155629fc77188b898130c841678e2097f31bf45d34be7859e0c841bb8d0717a12f5634182cb1d061d243f1884a976b06543f18bd697671b144074b9f9e3a143a21cc68108712e760d481d696db1564438434d869a40dc55447ed836e1fb46694b63832a32c2517c3b306620f824e6c0fb20360f924c5cc050db22edc6e3879d03a2335a1a1cb83070e0d0a4bbc71f17fa2d8a484c67f0bb63a6247cc2d5016e0bb23f6c7510eaa21223f0c16502d6421a3e9cebf0f93382c797476985ae1fbc3f5881b1f9e450a148c2910b12033410d86e31d1e423c061465f8106197c077403f807e1d8608f80b08ebf142410d80c2851f0a3c25d8cec8007000c89746e7804e4462348c75900911a2e0108dd0884f1f4c213412b8cda2db2064c60d1e6d01ee064807a824b049403d411f823e01ea078c12b00f5034e078807a817f02fc03d40c3818601ea060c0c100f5007e00f80d28267007c099401d803a04ca07ac01d01e917de1dd8bee89f31d743368a5a88431dcc82643d18ef62a6a1c2c77b153d0d2e2b28ad2868f3f7456743459e3e2c22093c12700f50cee6b280c505ed0ce63a8878909f2189219ad1551acd05560aa8ad3157e23e469142778ee62c8211ac43109d2183449f9018846717f430185c9051d055664c8277066a08d40aa8b191bfe08cc3db89090ebe2f5447c8b2d181a2c0c3bd838506710cd60aa8691066a1d8213bcdb71d92) (ReplayFast.packedGroup 6 0x256418e848a894f13d4008806700ca018c027804b009a0dbc16882eb05de0c742539029037a2814342c68517951d662b28a210ada289443e836f05a21d6427084fb143a0bac71f832114191d663ac82d106de1594510856d144a21f441d80b705d60c845068e3f114d20ee16888d5179a3ac43dc8ebf00ca018c025889710da20ec435811d01163fba436c2d111aa28144e18983009a21f41b7885108aa284c1908a0d12121fbc3088cd310d92426304860f10db28a44848a2c88ab188422a4759979a159475887b91d7e1d6403280630096225c43e836f05a20c9402482eb1e5e40d405b84fb023a235441e886d0115121624384850f21207e120881e9c1715ac5e84e0385861f8c0ca8f6d07ce015c4554cb5996a1e226ffc677158937d66598a61064a2cc26e8ca9706462982011c67b0045373634180229b6f0db48894d2385ba22c2688c2010471341e68a813099db338c71c44af8d7e12ba666c28502ae01823b0caf30aca2b42077c0ef0ec132c60e580609923033c50d4c41816631043c84c73818614225b8c18d22ad122e0488b70880b10142454c2989c624fa603c0c302052fb66718d15002d2fae5728be781d6132c64a8df10b86005a140c3b3066606545b183e305023da250dc2f903aa286c17b4a318176002475c49b583c234aa406d01502a91f262b5880e8433171428d82191e511ece15990628f47063400b47938f221504356478f9df231f2353c7c900e91a563dd896312e2342c40645d58abe13a47c386a712bd172e2ac8e888997171c701429f8c960a7c32344c1a2a2142223ac32d1b1d0f163c083c520ee3e744da43c5878a11d2257c6c119f2392c6038c82889315ac68844398ab22f421e2c9b50fc610e40368781032a12bc683844908ce374c7eb8ced00be0b242ac84d71d9213041e28bd7141e338c1b48f5b18e6132c5e843c580da33b47648759087226d435b8781078a1a4c5e887471d260da415983e489831e042578d07136a1f8c2248dd300da33b47648fd709ae156423382c9032a10e46b58017076e23145eb8369078a2f42224c195136a1f8c3ac806d0d6e13048b582c3076a2f5c22444c18d6e26d403687e3032a13042ce84af1a0e1d6421c878113b6172c1e280790de217543018dbd1e3917563f184d909ae1a4c048874705920b0c030801702fa03722e5c78113b61adc4da806d0fc60654260859d08720b2c5eb909f141e0e4c671817f0f5231cc00b89711156253c26c8b8f1eb6132e1908cb08983198c7a08e6d17ae3a0c25f82b30f661c92257c53519d910e64da87810f6e1a5483b87b91ba2276c21c82c9058645ac6768e2b08cf3c746e944398f6e1e0434a90771ba21adc4da806d0f72276c21c844903ce005c8b58ced0a5e3b6c69144498e2a1a4c3a344398f021a5483b87b913b637444da84391ad6171470544398d6e26d43c0869520ee37443dc89db0596079c3db825b802e08561db90f883cf135c5ed41698cd20b3c0de82e9110221ec48e888718f61e845b3406d8f0201b483b89b50fbe26d43c0806d17d641da036c06d08e9035e2e38eda80db01b46db40938c0201de0c687e30e6213648ab40718b9638c2036c781087231cc32089b50d6e198c3418f67078a33b412d80d7129a252c5e68bad110e01b43ba807713b61ee40b480930b3a08545188b0d00e20fdc00b84a303ce119c3d18c290efa1122038c21514621e0421c8c730cc626d43418f67078a33b412d80d712962eb4443806d0eea276c0b487b90c82057c3d1839900e108563c0843918e6198c4da86831ece0f14676825b01ae252c5d6888700da1dd44ed81690f72253c76f86b9095e057c10a8bed0df21df472f42158f021dd44ed87b90efa2f9c1cc82d706e60852257c0930b3a1e0421c8c730cc626d43418f67078a33b412d80d712962eb4443806d0eea276c0b487b90d6e01dc4a68bcd1dbe0fdc00b84a303ce119c5f68c291aba01c2049c781087231cc33189b50d063d9c1e28ced04b6035c4a58bad00da1dd44ed87b9135a01c63be8be680db01c44da878104b61d64049801700da276c38687cf1f1a31f42ea8b3e80db130412d8093002e057c3c091410cc626d43418f67078a33b406b894b175a2534469887d0eb210e463986411dbe1ee41508079135a2f9c2578bed00ce01b437c89af161a1b1429a880f1a0e3e146589027059e2ddc3c38d451dd512be025856b17a204e42a7854d07ea12bc34e846313e237d2260c25b0126005c0af8781228201c433189b50d063d9c1e28ced01ae252c4438bad087231cc76f859d1f1a276c3dc85a30b5e30a43f1818d02d22fb42b58bd106d20f943a1860082d31ee46ee839f05ae2df45f386fb02d1024e04984759d5e30a2049c9b50e1e128c3c0914100e2198c3418f67078a33b412d80d712962eb44a688d3087231cc76f87e318fa276c3dc809305421ea41d08bed0ad62f4409c854f0a9a11642748e751a45024e4da84d70f0245042ce85ad1a4632fc73a8479092217e2038c663136a1a0c7b38781078a33b412d80d712962eb435b839300e21ddc1d589db07ee005c3dc87a90b3a11d435c84c10f26024c3f184d7197e39d43a58479079a12442ff44c18cc626d43418f670f020f14676825b01ae01c43bb89db0f720eac00b894b175a0fdc1c987a90b3a1adc03b8c9108cf))) (q (ReplayFast.packedGroup 6 0x225c43e8bcd06de0b440ce877316460f1457989f1135e2c343558cf50f222e4452c85690ad606fc40789a922f21a0c3adc0711c790676043892f10fa0dbc0ce81b114261dcc355c7cd032a0b845918325064209e454783b317ad067604387cd033a0edc1da801722d615060f384d7079a18020cec0870f9a06746b590ef0f6a1c4c47883dd8c721f340c68cee833b021c2e2892f0ee6410c591408787ba021c3b98b00810f1aac43e836f05a224bc1ee8b05120a294c19282eb01662e440d98c65010e3c843c0854115fa1d6c4d189e50eea06743db801111a6225c5e68dab130e1e4435f89c31a8623541af8fef09c613a41c986a515963ddc2a7859d1b8e1ed428587132119261e4d189e50022225c16885690ad6203c6e389a9127e2bfa355c3dd120a294c43e892f160a0c945c881b318ca150457e89a313ca1dd4043819d0f023c8400888d3112e2f341b782d10d6e1b34374879113be04d42b48dab101e350c4d4835f1fde24fc46a83931de21aac7c6859d0aa5241649783dd160a150457e89a313ca1dd4043819d0f023c843db8011112e21f45e6836f05a21a24165898707260edc1d983b51e5e40d47b08905022e046419084a31a4a2e4435b86cd03361e444ef8dab0ed1261e3c0892f010e3c84165854107ba2bf43db89870db60d2486e498785961a247418d250e2a43e4482475b8f6e0dbc3c082e106a206c45098325064209e47b082cb03a20ecc51790db17ad0f7649780870f7e0f744c345b78d123a0a1eec3dd0eb60c745e6836f125e1dd4043819d0abe1e443df87811e421edc17083510d7e1b045168e1d0b6e0f9c1f08153050a0e422dbc31d05c20b2c1648a5d03ae0c7c0d485b6945b15044978b110eea021c0ce8f210f6e0b4425187130e020e4c3da85d3098a2b9c8788adc8e0324bc4db89f90022225c7979035047e044c38043dd8eb62f341b7892f0eea021c0ce855f0f221adc2a087bf162226dc4fc8f210f6e004444b82d10ee62c8c35f8a2d09462e541c98f2f206a08fc089811707b92e5638987b50ba6371c59ecae715bb2f2c58d4a2d8c7a18e4344907d14ba419418f801716fe2a4a3adc92f010e1efc3ad89878ee62c8a3adcbcd06de24bc3ba8087033a157c3c8887d172209cc0d886b70a821efc58889b713f23c843db801111a6225c35f875b09c613bc2788ad5130e29740d98d430fd63fbc352854f047e16942d08b4e930f1a2416589830c7d04c619983b31ad61ed438981308eb721f45c881b106de0b445e6892f0eea021c0ce855f0f221adc2a087bf16223c846e3893f1635067657b87bf15d9021e2a08775125e21f45e6836f0f020b4475f878d0d6e156445b898719921d6c0ce8af514461dd41708325064209e4543868905960ecc7418d2521f21c54043419d8eea24bc5e6836f0f1a33243c088b71752067418e832115120ecc6c48b3d15b906761b78bcd1752268c4f2878d0ad613d475f84890022225c43e82d117220bac1398813101e21bc41689a911aa067451889c3912e36ac3518cfe9353150c6a2819b1fdd1d6e1b78bcd0eb62ea43e78b028eb71dd43e78af48a831dd430c8bcd125e150457b8aed0f7e28b22a0c619179a0dbc2a0855f138515064978b950eea21f45e6890d06de2c144d487910a8206fc509875b0dae1dcc4ef4541979a0dbc4d487910ad215ac4d189e50eea004449382d1101e1dcc4ef860711aa15046a282410d6126a630c89a899ff350c1b14b958c322e525e5c4e9127d2e565e68a2d93523afa22ac2731f1e11524e1c79113531dcc1e24983883a39f2497cf9d02a92426037811c80eb15b43dd8074914f1ae436186c50022225c43e836f05a234dc66986090c42350c8898d4d1e111a1618e8cfe8023004451c84a79f3a28d2008c87d06de0b4400880b305d61a143db87b90f7e290451284a714691a1643e836f05a20044059804f00960194033804d00c61a1481482ef036e270c4c18897179a3afc3c68c69078a188446a87791442150c6a2886d90d6444a008c36f179a1a140088a190a1215643c88075078a1ee43b98a4090771a0c74146858022286443e8bcd06de0b443428a211d621ee475f878d0d6e1564284880d81660bbc0d883408d0b2f341b78759144a1a1451a47598f7e2ea2342c68509d228740088a1910fa2f341b782d10eb2203405985090a16156478e807505921ee45208bc10b8a079c6b5851b1dba38c460a480d85d60c941908a0517ce28323acc6b70dba1ba475f8f1d03261ee439c85c514811a160088a1910fa2f341b782d10d0a3afc3c887b70f721efc2ac8a41144a28d42538a228d0b1adc34285590abe28943ac8a348d8f1b1c50a47598eb20c941908a05141a1a2416587e316c6349467147598022286443e89a88d8f14bc50e46858d6e0b4446a86191386019c0328063009e260c025804d112e21f45e6836f00ea1edc3dc87bf1482289451a84a7172206c40ce8dc71b7636a449f86c7125e219c72c87e8894f0c941908a05141a0b2c1d98b628023004451c848b8a6a2852008c011144a14c450a401180222884271806700ca018c027804b009a0b4451a84a71b7623543029015145100465e6848b00ea13d429d80111d621eec51284a7972a28d2245c4f510fa15b42b28a2514421d6451c8011094e02cc245880d1451122e43e8685140a) (q (ReplayFast.packedGroup 6 0x2354351835d06c6058c04d86510239183e5e68ebf125e225c16888d500921a8c79744ff90fa0b441b782ef179a1e3427f860e8c230b84192827906421e8a307c87d05a20dbc1778897179a3afc13483630136043469f8163072609dc3c681430d6e17240598a130f020b843078325064209e405d8829106e047429d8ba90c221e8e5da8a888c23184445b876185961c063f18b628c231a2431c8637038e106c87980b08c1f21f4168836f05de225c5e68ebf04d20d8c04d8d3f0f1a050c5098087125e2cc41cc80bb105622440248326897f21f4168836f05de2f343c681431d7e004444b84fb013e12fc1348d3f06c6058c2a18d70897f027c27d81430912009c42e427790fa0b441b782ef179a1e340a1802704ee13ec04f80bb179a0dbc3c68ebf0912021c008889705a220a441788370fea33dc1348d3f162a0d8c1ce8543023909de16888d5179a3afc1e2869910fa0dbc177878d028612242e480271426021c4978011112e0b8413b8b1113d22c547348325216a09a469f827922a60d8c585809b0c22183c3f887f3107a20bc43784bf0ca338d405d4277979a0dbc3c681431d7e12240138011112e0b4467b8cd30fea204c41e882f10de28c4889856504ed17261b7887d142624bc594832115220b441778bcd010e1e04826878d0ab202cc28480ab1c1e2b944978d768a83177c2bb4277979a12ac1b7878d1d7e225c16884fb016e235408e816304ed12fe1cd839d0116439a13bcf2f206a2424045415b979a0dbc3c6856b1d7e1224008889705a226a40ad4233902a3cba0adc45511a9021e07e892f165203f413b80870fa203f43c082e106a208cc18e83250642296c54883b3032a2d8c68783e31f920b147ab839122d6005c63e815b097e17fa119c36f179a21f41688b9105d615041198790898f41c463e423381fa1dd457a856515a615644d989f5068e02cc04387d1125e1e040ca84c704661254287454181fa0dbc4d989f50eea2bd416880870fa2004435f818711aa13a424ccae5032a08621a3c011179a0dbc75f878d0ad60d1c8814479940e23521a3c4890022225c1b782d1030e26a446a41878c2a1b044e140fd830e2f341b780fd0d6e1e442ac80870f9a1e0416882e106a20d1c8b583b50586126418e847889330f847ed90dc88f321f45114347979a0dbc07e86b70f22156404387cd1ad61264141cd6b068d061e0c38bcd06de03f435b87910ab2021c3cf8def0b8a35ac14183478e261e8c7294283979a0dbc07e86b70f22021c3cf81871bde17142ac87cd229e263c38c419d832a17fa0c3cbcd06de03f435b87910ab2021c3ba878105a2061c46a82830b8a453c0ce87730ca235ac1db83471da639d465f849308f10a0e16880fd11aa021c5e6836f0d6e1e440c385590f9a1dd43c082e1050619441a380710ee61d8430385411e2a19ec87886e90e0217248b590491ce60b0c1048d970d162fc2380c7cd0f6a327426b8fbc8ca3183430287610d9a1506566856515dd0a0e16880fd11aa021c5e6836f0d6e1e440c385590f9a15041418d6b09331ed41db865085071f348b582830c0617cc0c986e914850a0e8b583b509321cf42f887cd05063234030454185a203f42a08087179a0dbc35b87910ab221f4380916b076a45ac16187cd1ce60b845b18cd514451c0604380fd179a0dbc35b879100e215643e68d6b0ca3263c00b454185a224bc0438bcd06de1adc3c881870ab21f343ba8011112e27e44db8af7223615a42b5819d0ca215040408c7d07261dcc79790351646090411e81191b562d72328cb1b0bee2c8c46a86cd0c0a2c422a0c775125e2bdc04387cd112e150404284a318fa1dcc1c98b231e5e08f43804541810e1f3449780171ce629742a08c431f7a196461087b48a831e7c497890d0cc619ec588803119a106763e685c5229e2f0489f851b0a0e05ec26b87351f7a30520c3c5590f9a1c1c38687130e2a1ca48b580170bfe061c374917881fb021c3ba892f05a2067407e870d0a821e3c2fb454181fa1c4c38a8017076e03f43288541010e1e3e38a8685a2d61c4c6ea465181fa1c4c38a80170e1a067434c80870f9a21f41b782d105c245e40c683dd0362284c18e832507ce0b2c13c43dd8e2a45ac38983dd002d150607e819d010e1c4c38a8017031a1f348b587750f3e21f45e6836f05a219448c0832113721502328c0870e2a45ac3e681308a8337bc34c832105d602cc30085090e5a156431c83c50f2103f60ce80870eea1e7c497887d06de0b442a080fd0766453c2fb84dd127e1a146f745f7967a2bda1ddc9f9136e2d4207ec541033a021c3e683bb01fa1d1432d878f09ae17da07ece510d32021c3e6877510fa2f341b782e10cf60f1448287910ab215941d987b518fa172468a8d0521060c745c8850701f90eee2e2914f07720eec6448f8306223eb22a0c08711e2453c2e287cd1ad60edc2a0865091e3067449782d111e224fc4c384dd1635261e0ce892f05a223c446a86070d32021c3e6877510fa2f341b782e11076261c33d83c516222bbc85a879105d615642b280b31eb1261e3a287470cb6196426b82a71d52082a482c92f10fa2bdc5288cf515dd23c63cf8def010e21f41b782d10d0b1f34355916b20ca17b42f885090d0a178a355c7cd0f6a1c640f384d705920f3478e85fe833b021c3ba892f0022) (ReplayFast.packedGroup 6 0x1f45888023055e3dac1889128804724bc52e8349003206c459482cb13f200445e6890d06de0b4411c915d1582198c0118b1b15ee1f9c08b847918de1f243c8407d816606545eb834905961a2403e87a317de08e20a1c21106de2f344698011125e00640d88029000a002c3c08087204206f40dc887d05a2050c18e82eb0166225c1998a9319ca04dc1cc8f2f01222b0411d809b16522c440d981950206056c59186cd046613d43bc8af722361e44734848308f6138c2a585270b3a2b9c074870b1ef6146a119c6cd13f202ec1a0882915ee20ac3f4415b816606cc0dc89f9179a056c3c8855903ba19120adcb2913f21afc351885d13d623520a1c92f010e00143c0800b2042065443e836f05a2050c549831f05d602cc10880910215050e49780870032001459487810016408410881bd162206cc0dc87b713f200a400888d3112e2f341b782d105c20d4403a8ae702b6008c33d8af701222c6c2fb84e90b5a050c6d48ea1094634ec27f90350f22152c2418d4282b724bc0028b2900161edc3c08087204208440ca807505c20d44048814309ae1e8c733906c828706547e38ce3002e1c041f180e7059228fc08040758122361a005c92f000a27e400c80290022225c5e6836f1d7e1e341398489001601d4797819b028608440de8e690d4600640148bcd1d7e0dbc3c6848904e6004462f8087125e1e0416882e1068e235487d8dc10a81050e5e68ebf06de1e34244801904e600a4008880f125e27e4168845502b6084c46a4075803200a45e68ebf06de1e3424482730022001400587f5112620bc497887d05a20e640248455064e0bac46a84fb1455002e4978b29112e21f41b7878105a20b841a881350ae204ec4728b0506be0c743f1819507264212002c89710fa2f341b782d105c21ee43c68075000a15c409d88e50c1e0d7c18e827907260b2c30887011b122d02002cbcd0f723afc1b7878d0912006413980290022225c16887f5101e204c41e885110de050c005821108aa235400285c9042600240cd835d06c60e7408e421380322f3475f827306de1e3424480110052204c437880f10a21fd441e889705a207046349113014e04740378163046500160028069000e27940e0875918d244120a1c01900522f343dc8ebf06de1e34244827300221fd441e8c5f00ea225c16882e10bbe1f8c0ca860f08aa194446a827917ae0e4c79790350336029c2a18577023a01a46e04075979a1ee475f836f0f1a122400c8029002221f416882e113ea084c2e48af500ea2c0c0a184f50956194422a82e711aa1d0471f901e82872c0c57a89f50f0224bc1a8808705c21f945e68ebf06de1e34244801904e61adc0148011112e21f41688ad30aee050c09d87411fde2fac0cd8255161e20346d7425584e600a444b8bcd18d2188488988d510de13b427587f280eb1ee410989f50b922bd45e68ebf06de1e34244801904e600a400882d100ea344c407845511aa133c30c8254899f214413981c1001200342678844914f0cc468848918d9a0d0242ecad5037a2c444fc8029036209bc4158daf15ed20ae6d48dab1636372459147c980521fd44078455107a1fbc46a84ef023919461688011003200a45e6836f0f1a3afc244845511aa09cc2ef887d05d613ec2bb85c913ae2762307c019179a1ee475f827306de1e3424480290022225c43e82d119ea1a44192903505d62394734860f09f619422e4c019179a3afc139836f0f1a1224014801102b61f22011c0231b9a429c58844ff925e27e400c80290022225c1b782d10ad615a423c835f1fde09946ab44798ad215ac49789f9003200441688543023211e452e86890d062c4458d81bf200511e64fc8029037a09bc588867b1b522c6a13bc74b0596297200cc087125e0b441b7887d14260bbc05985c904ee13fc3c090210032297418f8a93012200ca00cc781010e24bc13b9021032a0064168836f10fa284c17780b30b9213fc4fc87b7063a004444b8bcd05961a245eb87a307263cbc81a8137013601f400b8bef05663f8c858874716461adc11e82410f2207747b88ad483bb009c2b984fb08f2203a03ec19500fa2f5a00cc087125e0b441b7887d14260bbc05985c904ee13fc598878120421edc18e8011112e2434170835110562a4c672831f026e026c52e82cb032a0f9c776801900fb05ec7b54019832a0b2c1f38f6d0166005c5f782b300fa00647b5407d95822c44059802703ba13d405d882d00fa198c3138c6f176501f611c8747207a015c010807c83bb2b045888ad521c22e2c31586632025006658886070c0a2c8c58d80190d0630b48ae80e5051203d40ee482b85a224bc043836f10fa284c17780b30b9209dc27f8b1113f21e0481087b7004e0c745e6890d032a383c7e3810501ce005c26b885d1732198c2ac8e950f222c8c35b870b1b7a384478e882a90bb24bc043887d05a20dbc17780b30f0209dc8108a130b9213fc5888e0f13f21edc013831d179a135c3d182c9173215647088f1d0f2220ae57b8ad5181e229a3d1c195097e3db2328c5430aed13fe3c090210f6e0c7417083250f7209e47fa82cb1c1e1d840ca8f6d19c612fc6e686890d0645f458a8d2f163d12fe26b8d250e9a349c02b8e5284ef21f4168836f05de009c0088897179a3afc3c68489028609dc30c84bf09fe1fd4734883d105e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc50a4237946a08dc3e38a38846f08dc51a8a150a6a2864240827304de2902139ca350f6e1ef43dc8a25147a162436c8fa084df19ec2978537143a2894126c5c51e3108de51a8a150cee06e40d8811d0cf606e418e83250646282450681d5039a2dfc71383f718a21b6c32c83d90c6e0bdc1fd80c083730134033804f00ca012c0318011205e06e4504822f147208dc51e8255049a28a212ac325037a19cc4f38bf31bc9093651a8dc7045e28e451a8a150a6a14dc50c800b144908de0dc8a09045e28e451a8325009a019c02780650096018c0088d53205206f43398de5046721843b8804d00ce013c032804b00c640bc303890d0c52100c43e8a1105a2212417687f9143108be3e38a34837308bc0dc8a38845f054470b41438a6a050a116c071042717146b58f950a35076e3b58a408023084400881b91472076c51c8a15012214d450c833f032a33020edc1871449047608e875c8373308c51a4011946a06e40088dc91451022e19287b90a710046504876d147a022c0f081db10c200443bd8a1083b706f40468089043e19d450a408b8116280a0dcc08b0422251c0dc81db03be06a402f8287146a1c147bd865c83371b340cd85ce837308444a3808b0372173c51a41b9811618d451a819b8e0a1de435a848f07fe358a08ecba31bc9022e045811d033628941928a09030f14cc3478a18823b022c108818714720c8c1928a0d14123c945bf8a3503723474048811d0065022e045819b9472061e3408a348117022c3318211011a02240cd89530ffa4304111818703bb078450681b9942a14bc7668a1c83370134027806300ca019c025808b205214e43b9876d14821ee451e41878116198c10890c11bca06c40c3866305f60da43bd877314221de43b68a4105ae288451e83990f722e3c6df8bd0830f198c045821121820546067848b1431050e0678a18823b194c10382090182005c23886b50ef637dc12b805f2059022e33d8a34810f2ccc84090b280fb000c1928950804706342fa870b209d006619f8f6c80171ba436e911e80070dbc3c082d105c22f3443e8897002224bc0438019036200a40028b3114022cb40058a611bea43ec67a81b305d62c540598003026a23946c88137016a1ba43c88ad906be3fbc6ff8195053236bc56280911b8e2bec0818033163e035454b8da9227207ac1cb87ef111a44c4435891d0116192a001c87d06de0b440438005001637d417580b3125e2cc45308cf5162a00640d98d4f05c21e0487d8b2d140200a40d88011179a000c011880f1a8a235403e87910ab215942848ad880fb061c73440238a7637d417580b30ad21e4435b86bf164e3d4c56280910c7a106c0ca81030a5e2bac28490fd01d23dc42c5824d0e160b240a8904f09720ff2001c87d06de0b440438005001637d417580b3125e2cc45308cf5162a0b843c090fb165a00640d88bcd15f6000c01187910ae601f2011c6bf11222c9a001c087000a21f44978b310016298457d836f05a237d417580b30032353c170878121f628040088bcd00461e44001807d9b5e2b62001c029102624c462f81b31b8202dc46a800304dd008e00c802910fa021c49780051662002c5308d4f00222bec170878121f6177c1b782d11bea0bac0d98a010aee02dc0ee8236801701f40118211010e24bc0028b31003200a40088897179a0dbc3c082d1161240843ac8ebf0f1a09cc24487f508aa20f446a800b042600240cd909c80fb021c0028b2d0596008c4978b310032004444b82d105c21f8c08e831d1fea1d8467183930f463cbc81a8dcd0336099457d811900f904ee2c58b82823b021c0028b2d023a2c54344836f003206c443e82d105d602cc3f182cb02750476043800506de00640d8892f165a21f416882eb023a026c05987e30596008c00881bf036e01f409dc19506922ed43d18239045e2fba08ec36f05a2021c0028b2d112e0d7c088c393176901f61088a01005224343318dcd0d121a0c57d8b15158a2c7c3f38da918de2d72011c087000a2cb4497889710fa0dbc3c082d100461edc81082cb00fa0bac09b82fd06bd01f60438005165a24bc01182cb0f0240843db8b31112e0b8418e8ff50ec20e4c67190350f46044c6e68afa8047021c0028b2d125e2cc444b887d179a0dbc16882e10f1a357409d88e516120d7c7fa83930ec1002e5e6836f0f1a006444b8f2f206a066c2a18212800b006401481b1010e24bc0088897179a236c1b7878105a20b841a880051652002c3db9021032a050c52e82cb06922f5c7b683931fb63cbc81a819b04ca01f40118b1103821a2442688530f4608e45f7817f0222204c242811d014e046457b815b15aa15cc281415b8af2374a08ec19517ae0b2c1a4868904721e8c5f7815f106e27e43f4882b023904464fc81350222044c37487e915ee18fc1f5841f0af223a2011c897125e2ca40ca8a5d17ae0e4c81a8bcd06de1e0430c815b004604ec089879115ee1de483b415b912e0e4c81a892f05a2029c08c88d515ee181c40440238032225c4978b29032a29745eb83931e5e09940cd9035010e27e40088bcd06de0b441a8802302b6057c0bf81b91c5a1e420dcc6c30f91056e0ca8a5d17ae0abc1a482cb17de0ef43d18311045a042203ec019112e24bc594819514ba2f5c1c98f2f04ca066c81a808703620d4405981370136) (q (ReplayFast.packedGroup 6 0x2752117c7d1045e0a0210cc23313f208644ee8039007609cc50089f50ee627c4306826f05460954446891d046e192a12ac9cf007200dc18482d704a90a8e19983b31b1109be10c89dd04de271c1918325139e3ad44e5426f84322774137877313e218343ba89e10c820a8c4e7832113961ddc3b582fd13a627544fe89e9078a422416b8b850dda276448c8b43121a100c39042a381d60a8c09843278ba63b62151cdf1229109ce4fa82a304e62792151c2a3139e0c9c11b826f007200dc1a7888d12a63c044e98347063a0c8419189cb138e0df44424347806e00e478089d3171e0d1a1a7c26f007200d401d87fd123a2f845fd864d13e227a437886cd0e961d1415b8689138e0c8c11143278546273c1378039006a00ec26684d913aa19ac1a087fd117e2474193845717c22fec29a840313e227a44ec86cd16863c7431e89cb1b9606c41908221138d0d064e78039006e22344a98f0113a60d043dc83478ee227f21a0c75d06420c8c0ca8f49139630744e343278cd600d401d88bf08ae14d4201850713b10c661618b62854708644ee89d50a6e279464a84cb0b8608644ee826f002e338c18c82a316c50c4e1918974862314dc4f242fd867a3efa137c9f50fc6279413782e793f209ce29b89d484df1f7c4fa42558eee274a11bc66b13a9086611b821913f108de11b8255172627d212ac9e50a56275211bc641007200ec331823713d218145fd8919121a275429389d904aa2784208895b0a56279212ac21913f2275401d80390cc608dc4f48bfb123e233401b84e90a56145c4f285ad1c0e32ca11bc21913f21a1c4fa42339f3a27d210cc52f13a906e616c8762823b404425d874c81fb18ec1fd8b80808745247da4011802228140218a39069e010c51c8011140a1d9c3468a3481131ca430140678db22edc6354043942a195451a8a15037228f42978a1d0086022451287b914821ddc5088067141a00445028bc101aa13042c38da3141203f4444811d035d06e60218089144a1edc0dc41dd89b23d920dcc011140a0b2c0ca8a0f02b62eda0a8d0b108cd010e0a88a150a6a28641378a1d0c2e28940ca80430b8a2f040a18f0b1ad603a40c3c4d7002d010e0088a05069206540338a0d0086290451a82cb1eda056c5db8f491eb628f45088a091dc6000c6f9415b8b0e13f20a8c617144a047451a41438fa2086208ec39300222ed4502408d81aa06ba044c7bf0f7a06e2033c067144a022451a80110ec22812044c067144a338c51a84d71fae170c3634067802228142968a1d01d63cc428f8c9500cb131467140438086185c51240638ab2127c4808a3a809f13643f185e3076e45ac00b85ff093e2f6a026c6891809012e0678ec5039e3dc2021c31d002228141378a1d142a14d450c8be7141a0c8450481431d12339c2c38fb68023129c51c86c7094e28e40088323141a0c945048151030e383c512401180c6019402680670096013c0088dbb011a02242538a390cda010c51a811d147a2e3c4a987fd044607ac50681e10f720ccc0ad8a1d1d9a3904504807d1421056e02184a7147228d408e8a3d0f72018c032804d00ce012c02780111b7619b45c7894b175a07743d4859d0b5a169c510815b144907760318065009a019c025804f002236ec0468089094e28e43368043146a047451e8b8f12a61ff411181eb141a07841c983190d8d076e3f18b9882b71f8c0ad9094823b010c0268067009e01940258063023a28243b6902f094e28e40088dbb0ee228440958a0d0de61dbc510866d065205240d88de510be2eb45c689e303c20c4c1c987ab0b3a16b441c4149871240aa08ec06300ca0134033804b009e00446dd84a7147219b410882e103b6254c3fe8de5218204740d88a0d0086129c51c821103ba28947b1814883bb129c51c86c70db2004431e8c9513422d2a0edc4a71472010c0318065009a019c025804f002236ec33682110eba1ef4512876d0ee240bc508812b141a02446c386c68087010c0dcc1db1479010e2538a390466282451a8a4100c6019402680670096013c0088dbb0cda010c1998a0d023a218407e81b88087129c51c81dd0f7e28940ca87b7146a290410885e322d63f5c50a809109ae14bc084804301d22872119c33f094e28e410881dd0f7e28940ca8a150122050c085422f865208bc09841dd894e28e451a8a4100c6019402680670096013c0088dbb0cda07743ae831d064a0c8c5048a0d0f9e061c0988a25045f45ac0ca8fc683bb29040318065009a019c025804f002236ec2538a390cda023404489530ffa0774504822f064628346018ed101d6078450e821f0a5206c42f78a18845f077450489530ffa29040318065009a019c025804f002236ec2538a390cda0234044822303c207ac7688a0c83bb29040318065009a019c025804f002236ec2538a390cda01f40dcc777142104760318065009a019c025804f002236ec0468089063e43b2008ca3503ba28f4026804f00c60194033804b046e40a41178a390ce606e40d88011023a282419282331b3d04760ee8a3d046e08bc51c81b9036204747fc8a250ed61ef4520411d809a013c031806500ce012c8148673023a0c8c50681511cc10776026804f00c60194033804b046e40a41178a390ce606e40d88011205e023404482551d2a282448a88651bca087c19181dc84df) (ReplayFast.packedGroup 6 0xc2a346ccd514ba3a8c549461791de258c4b8854d0a9626b430b43bb87fe0a1a0dcc34f050d001e00381b8802300441dd44af802212ba343c00700222692340c00700221a5232ac00700221da2328c011000e3d1a326c0070022307a322c011000e25da1d1c00700220e8a204c011000e102231fc01116ed18ee00380112261069600380110349188e00380110dcd188600380111b4d185e008913c8c1f004400391248bef004445040db8022036a2f1c00718d9176e0088d788aeb001c2ba437980220de22e9c00716a9173e008800710411726008800718b1169e00880071f9d15de00380111a8515060038dc48a67001c0088e248a5300440038f3489ff004479f44e58022139227dc00700223baa267c00700223372260c0071a8912e600380111ca912d60088b86894f00446c0449f800e37e224ec007002234ea248c011000e355a247c0110aed122e00380111bc1003e003800e890b001c3f84479800e1faa238c011000e35f222ac00700223612208c0070fdd0ffe00387e887fb001c0088b4e874b001c008881a869f00440038816868f001c00887f68683001c008881080e7001c0088072862700443fa43118022204a029c01100a50c2e008880e85cf00445b042878022317a140c0111b4909be003801118ad09ae0088b6a846f1ba473c4233a0e636d452a406d80da32d4839906a84471ad42488f7a843327bc55541dd9fda2c7a0e9cb3115562c6c5888a930c0a34ca060c7cf0bc501ae0c480e9020901a687e810480770044003889705ae2d4c4d6839908fa377471084b51bc201cc05180a110de2354672836504ce377a01cc0c105ed00de1ae83650272058201ac7d10b8a17f2003c23313f207744fe823713aa00ec4fa81d3139645544e38007062608cc4fc803b046e074c4e59155138e27d40ee831d0646273c06785ef08ea31fc42088d71eb5001e11989f913aa00ec11b81d3139645544e3867713ea07744fe894d121a001c18e8323139e17bc63f81b10dd234744f48e9513e1001e008894b110e254c3fe894d179a243411989f913aa00ec11b81d3139645544e386770d6e07744fe806b007200d40038069006e25fc1108223036209ac0c1887310ea229442781c30432273c18583090ea60b5c63783a516c21ee43c481450f15086611b81d30bde272a0e9c1dd13fa08644f682e7138e0a1c14089f5046e08644f6823313f2275414381d30ce227a424082e7138e0b2c0ee89fd069209bc7c488890006274c7a48f6d06210a1e4fa82e7138e08644f6823313f20c847d189ce83a70b9c4e389f513aa08cc4fc81dd13fa0a1c5c787bf03a50b9e4fa89d5046627e40ee89fd064a0b9c189c9bd0a6e074e2978a0113ca074c4ee42e7846627e419289d50cee27d401d81dd13fa08dc10c89ed007200d44a689531296000c3fe888713a6088c4d88f89056e120437483a706663d240c783de850f08cc4fc81dd13fa08644f6875d050325344a58003110e274c6528f88807727d44ea823313f207744fe834f13ca00ec3dc8a0103a60a0201dc9d5046627e414089d5069e279406b89d5069e2794143803b002d0a1e10c89ed038f170c5d5403b843227b44ea81c7069e279471e8683138e0fdc0e98a01046e1f8c11989f913d219c401a803b21d6133426c82870bda141c2018db308ae341445f8340850f08dc11989f913d219c40ee89fd007200d401d851b062636cc29c8507129a254c2ac8bcd0ffa22fc3c482210c46115a0e9c219045a27b20e3c9d5046627e4188821913da19ec0e982370c6e106c6e3848113aa38f40388a01050e01840e380c71ee1071e0d881c7039a271c17389ca823f031c08f815c85cf07744fe823313f200e401a8677064a08845d189bc850f1f8c164828501f6374a0e9c21913da08dc6e381d30f6e0b9c1a382851e39074e11b821913da19ec31b850503a615646e381b1090207744fe828713a623ac12a89ca850f08dc10c89ed090227547a483470fc60a1a0e9c237046627e418e8a1b13960c940e989c6869f08cc29b89f8868f156410c89ed046e371c0d8867b090207744fe823313f20b9c71e8f1d00e2063416485bf14020fa48ab89cb0f720c7447589d285cf2754143c233062227e20eec237043227b40ee828705ce27d43ec84810cf62edc1a1ce7d0f3a0b2466c42e79bb60772143c1dd046e1f6c2c482871bb61e72143c1dd046e08644f68bb7090227d20eec9f5046e0b9c4f285890fb60d1c143879d176e0d0c4e3821903ba27b21a3c9e9046627e433889d4850f1adc17389e5046e16243b889d3068e272c1688343138e1db44f889e9043227b41a789cf06620ffc24e83fd050e3e7c37543ff8a0e08da1fec343138e08dc4f482e713ca16243b689f1068e272c3ed877113a60b4435b834f139e0cc410c89ed0402457424e8bb70dd60b14507434f846627e411b8039006e0c841848889121a21c44e0434393d208cc4fc8673046e1dc44e9876d13e2181c1a389cb064a0b440de8343195a21821a3c23705ce27942c487db032a180c3b69171019e3fe419f8f2718650d0e4f4823313f219cc4d842e784660b9a140c52f13b90106198804084e70b2c341898a846f2764119823713f1074e10c89ed0d0608cc4fc826f139e0c844e581d3068509be34182011ca2176c7d583f684ab16fc71342378a6a))) (q (ReplayFast.packedGroup 6 0x2bd43f18bb70b1a136436f843b0e950a963f182a5176e163426c86df0bfe0f5c3a542a58fc60a941db8be30e7a34021dbc4d90fc63c1440d874318150a963f189050f3a32745f1419d935e26841c989af14da177c4208af7076e2bec1e78af90f72067457a84d719c60f3455a8a87153e323c001888912de30246ee852f0d0d06762f28af510822bdc1db8afb079e2be43dc82a50726413c3a686b70cc632d45c7855912962eb43d4859d033910068228be2879f2bd4428843c879b0ea420043b7876e0ed48b580170f5e3f5c57a42a5854a0f341e783b7002e1ebe26b8af4879f0f3457d8af5054a26bc536884115ee0b2c26b87430e7a294400b8ab51e0a0eac33b8af9153e1ee403e43cd879a0a946b287ae879b0f341e786009397181c3e3499f8fc6135c26c80171eb635ac1da82c3224d1f1e4208af713621d744a6890d15de31bc5e6899f15e60f143b18c690f8e3a524d7c9af15e9271e577866515e1270e0928258937b35947eb49b98d860b9a3e3cc5b0f8d10f621e8ac893632bd44d085e7135f10f456489a9832a056c86a49a58c0a304c32249a194da179c4208af706422a1c19289a114a10b9631382e50f1526865f387ae931f359464a496785963db23d7c8410f5e2bda47ec351199d223663e8b409087066416c83048f6319dc55a47af8f5e2b6a2f3c5e715d91ebe2978ab48bcf21046d845e58fc62bd221ec84115ee14d455a440995de1dd458a425986ce3f1412c43c78e0a1d220b8c2cb07c23074741817107ed0f063358cae85ef18145fd829f107109de203862480731dd457b8b05136e0e4c70e83ad0766128c55582190ed61dcc5978b23199209dc01c836905ee2c4483b879112ba259c44a88ad06be0d740898117023208f411f8241069e0ff43288455050e10242a585e710850bde13b876b1fce1dcc591803907820efc1b48775165e332458287af075a0ecc10c8aab1c3a0e4c57b87b705ee26dc21e8ad485ef32448969117072212ec3748dbc84ef1dcc591876b1fce1ebc1d983b7076a38743db860d1aa22c6c446867b1e2a43c461584bb023a2fc43a28091229a082c1e683c70dd203f407a80cd020100e63b98b230ed63f9c59787af075a2aac1d987b7160a00e458d8ac1023a297413b8b110cea14c456a900f14ba29e4346884884ef1dac7f387b70f5e387408e8775165e33243b98b23075a0ecc10c8a931556128c1da839315ee223433d8f1521e231dc3748c2b229a1adc59a8bf108e2034447e40398ed62cbc1c98e1d09460eb455583b3152608647f382f70f5e1edc582803914f2000c48c8ac10a562b9c896842909763c6c13b443d89c6179201cc76b0ee6263c83b87b10f5e387419f900f05ea2cd40ea81cd1c4e00e421e8f7e931f0ecc54987750ed62cbc664877316462c1457b83ad1556086470e84a3072611c4807898b95aa14c456042f78eea1dac5978cc90ee62c8c57b86b708e2262c19f900f05ee2b5405980cb11961ba43ff90e10a05262e3ba8af7199211c4271900f15a9261e2a486b088e326dc53c836f0f22258c4ae88c9112a13bc278835f1e5e045c120865487831dd457b8ae709d20ecc2cf83c1075a08645558e1d0f6e1c4c2388bb70dbe3ada238c36915ee0e4c4db8b2f1992232423845e59192138c2f28470930330a456a497f972e130201ac1950069038e0ca832d06fa0e9c1f187e301c525de3e682c30e5631f24bac195076a0edc00b84d722d632024adc3b5076e005c1e0805717b52546164915692770b3c59b46e3932a1b8a2b1c45b0ac6152a498c3491a51242619484d909ae338c64c49059276335a428c1950b12056c4b588509203252c4438bad129a3b3c0f1803a8e770f7c39d83e291e31f8c34482cb208e3a0a474c56f0d7e3b2a04cc099060d23967228ae481cf062c07381089107005c26b85c31fad187e176887b110622c43ff861f0a05103e207867513811216242882e91bf110c76b852291af008422348cd8b462eb445687a905423b1c2a681630c9922fe4a38366916f1dec1e248a58ef61d8a450c3730921224e2a08628862f131418b817f17dd0aa63bd8aac835b0aa40d6489183520832446c021087e3eea434c86907f902e605b80b9077522161a786e6823b0b2c341811d0cb121c621e8cea90bf108c55f485d8b262f8a429c325037a237c29c485193020182427c77b153921264ac8bb10061211682784d709b22dc400b48419f3a2bd215cc7bb057120e61d2885903e520ae8118ffe81c3062c0708102904344cc31c419b8cf6066a329cdf70d6a194c71d481b976e45ba40bcbb71fe5204e82b81d886871b643ec84810cf62edc0338342902308fc11e8650901f09041ff420f810602042238021041d20360698e7e901309041b147f9810a020482c47f7848215da0e2c389038a1e742c88da28feb11046aa47f3956619bc570427f80b643d413f8b828fe320b418547ef819e0cb450d43b9a26e40b203fc3b900fd1fae5d78b528fd3034470d80608fcf19b452547e598560fdc77c80168fbf03340ae47c994ce3afc54c415582aa2ca23e3c2710ed305142474767964629d41908a8e8ec70f143c4476196622c547ea8b1e8e831f3c1d987b48ddb086445846eb8f123574373c6c10d7e0a1a2cfcb0515ce3fdc2cf877515ed1b1e6a386508d2b154c2a784c10ac2) (q (ReplayFast.packedGroup 6 0x2d641a64a319fea129a04bc09713bd28b626e89cc945343641a64a259cee27624fdc9fb094d288e63389e494430fec7f2427984f2279250ec3f71ca1155e2ab808894372eb45e2492f85861d2245fd0fd117d00164d6800512dd17a649785e8807324bc01c4471925e11c24c0c92f13011d9e49787668d1b24bc3464761925e1d822cfc92f0b3d1bb649786ec843324bc10c4011925e00420e9c92f03a528664978d508fc324bc3f04421925e1082367c92f0d9d285649790e2942324bc8874a0d925e4382504c92f20ed1cfe497873e940f24bc70e4a05925e4132500c92f204127f6497908693f324bc87d49f5925e3bf24f8c92f206527be497900893db24bc7f34049925e01220d1c92f034527ae4978c3a93d324bc62a49e5925e29724f0c92f160926de49789b693bf24bc59149dd925e2a4a4ecc92f165d275e4978ac093ab24bc57349d3925e2b524e7c92f14f127364978b1a939724bc5884697925e1a5a349c92f0d25271e4978b389363243428384031e7510962128a7e931724bc4c58b04814b152c2a88165014926be53d855f14dd26864978b3e8e0707bc67d8c4b09661c0a4bbc4e912bd24f643383ff102a392247ec92f16762a4a47dc92f20d923c652190c3129a249c3578a59161a2dcc53a48bf817e02c2434c7cd0bfd210638a801690231c3472847f3925e26dc5558b230232044c0cf47c794ee212459047758aee157234ac7750111157634a855d0a9d1ec635788110d590d8608b83608f5f25c4340893c84f706ac13d478f90d2090a3becf750e511cae3f98a4e8e531df404440479062011a383c2d1022e232474840bb81760bba1a6c34d1555129e6598b30833f117c22d83ba833b0b1c145409d894e0b540ce400d83e6067c0068c608133027404c400997be0b5c01d8009091500de12280368cfb003c42345e785aa10422f2c5ab0cfa1e922f0c1bd052508061008d2b19c63a622c7c34111f50a7614e864c8b1b390c5a0443b88f2169a1e7c53316a50efe2f08788811302242f342839bba17220edc2571b8d02260448af4833b13b446a40938666341a02ec05f00ba3a3a044c19d0fc6024c39482a515f20a0c2ac85f9033a16740448afb0e2a45aa044c19d01260a9457c82830ab226c43f186f110822bdc3dc808903b601e2152c7290e561f8c36f8be3176e163c0c983e50bfe0acc0bf84c9002d0a0e0ce80930e561f8c4208af7054a1ee457d87150e2645ac00b828300ae2312152c9b1033a024c394872b0d6e1f8c4208af7196a076c30191230c02015c4e641db812606744208af70326063437483f7138d024e55a884115ee024c1528af903b6024c1df843b10821a4c1528af90fc61e7440d84d90e9e0f5c27e43bf976a024c1528af90fc60f3c3ce838310360b2c0ce82b30b1a17941db83bf009e05fc1de45e581260a9457c87e307860f3c3ce458d81260a9457c87e3033a338c26483cf0f3a0f0c1db443b833a0fdc0c68093054a2be41e7840189fa206a1e7c84115ee076e2c481da876f1f8c68f881a854b210457b8aef0ce2067437885df13620a9457d87b9171e01e44a9894b123a2eb41db8af10e0a272c57943b796fa05ac3dc86710c0a25b45fe8c130b9d0a960ce870d0e0e2bc41528af281271f8c0ce86f110822bdc4d78a6d0126198c33b866b14a22bc4165870d04e60fdc3a78afb15f2063403b8a9f000625bc5be839317ad024e4208af701262be442881da809b0b2c02641db8a6a2b22049c1db15e61f8c0ce86f110822bdc4d78a6d13620a94578870d0cf638f457d818d0f72024a1c2c2cf1bb90a964d8819d10822bdc1528b8f0a5e2bec3c78ada854b18344d8819d0de2210457b89af14da177c4a689531296000c48e8bad153e32bc8118647085e23f43dc80790f4e05ac14e85ce83b71f8c0ce86f110822bdc4d78a6d0eda1c1c382870b15f22bec578818d13621ee433580938eba01e44a6859d0006024c54f419d935e29b44208af7033a2bd41528af903b60f3c4788a51076e2bcc366843b15e219b41c243b7833a2bd40ed83cf11e229441528af910822bdc1db843b15e219b42c68401156916361db843b15e2067457a81db079e23c452882a515f21f8c4d78a6d10822bdc4a689531296000c48e8bad153e10f457d87b518fa41942f88834887b19b47e5860d0f72304c6428e4b19f205ac326443b833a2bd40ed83cf11e229441528af90fc626bc536884115ee19ec71e87450e8e01c426c82c915f62ad403087b90cee01f454f8121117e371a1dbc19d15ea076c1e788f114a2210457b87b110822bdc1528af9033a2bd43f181db079e1ba40c983e512ee2bec3dc873d0d6e26c41db8cb4879f2bd41528af9033a26bc53685df10822bdc57783cf156a10044a6800308762bcc30387c70f72333a21dc9af14da0a9457c819d15ea2bbc1e78385956a10044a6800307090f3e4208af70ce22ad20edc2a515f22bd40ce89af14da076c26c8ab51e922a7c001894d079e10064d8884115ee2e3c2978afb229e2b6a1e7caf5156a06744208af70cee10020edc3cf00ae076a200cbb514a1076e0ed8af4879f0da457a82a515f226c43f1819d10822bdc3a2874b0cc60f5c1618c7d15f61ee45e883b78ab2180a152c19d15ea0a943f183cf08020edc2f8873d07c910061e78af50fc62414200879c879f) (ReplayFast.packedGroup 6 0x52c083823105df403c4e742318c32055450487d90d6e277c1fd814b020e1e742ac89d30ee20d343b789eb094e1af435d89b704620db414382ef0df21a7c1b08533092223cc08b889f06c90bbe3ec879d19b20b242c882ef0d0639f2177c9b70ee20d341b6830b05c21f643ce8cd9059215643b789eb13be129c303835505de226c44b892b12de1acc22e84910f550d563b7824106a6130477a42ef869a277c177845d16ea24b449588d112e6153c1aa87aa85df26dc1858287069a277c30c849106ca046408b834f051a417c0cb84c1033e2dd48b9854a84631f6435b879d19b20b242c885590ee20d343b789eb094e1af435d860713c226dc115823113ca06f417782e9110221ec4958895115a10ac22e86a5042d0bbe18e83e107260c52118c4a7136e109c18a422b8df21a7c1b09169042d041e4e98771069a1dbc4f587d9094e1af435d89e1136e0da43cd8389139e0b4411586f10df21a7c10b889d11a2041c08e89e4842f0d8c1ae81130921041e0de869d0d3e1bec37c82d10d7a1aec30383610ac20b9c143849107fa0d6c08b88990aba21fc0838825042e0682115c2d113a6129c35e86bb0c0e26dc18a839b07320e744ee89d71f4627940de8675020e08ac44c88ef07a5041e487887f0c52041c177422b85a2044c1ac83130ca220bc359892910fe3824177414b8c3228240aa89d30ee20d343b789eb13be0fec25386bd0d76181c4f089b70d6e27342f4822b02960da41c489cf05a208c44ee831507260e6c1ce8549230a232446889291a8e194435983590aa5152635e86bb0c0e26dc27784f113ae199c26a891917f23a940f08281189a279226ac8d3124e0f642a4854308550f66469889707a70d8c35282410ab90c563d58ef512de13bc44b835f0fee0d72118c1d9073225bc77a82df112e36ac2788287101e0d720a5c4a70bd21f644ef879d19b216440a580831efa0b346de414b8fb21e7466c82c9139a1dc41a6876f13d6181c11880851a4a198c18a900f192a0ccc4e789d507c20b44274814a862b1dc41a689eb13ba396c40983e106922792118c7d90f3a33642c886190462005a16ec2191ded0ab664a89dc84630b243ec8e7d059a1a4c3a588ab185e0ab4118881684571864504815513a61dbc3ec83fb0d6e08ac3ce8cd90592427c07d85988457186450481550ede0fec25385e9139a1dc41a689eb0fb2277c4f089b70d6e0da45db89d70cce0f642cc808102fa3df40bf83151d0608ac4ee81d9073225c44b782df05b90c564e684a713be279434988131d2627741e9831487b3427c26a84c905961a4c1ec47758ee20d32222c4c1061510ae359854b048213bc3ba43618df21bec34e854f022e044c0dc435b8d3e0d8429942df91a6225c6a38113212d0b7649388d3112e1af4303842b0eaa0b7c16e819f0d660d6c2a9442b8d761af418582e70c0e0d741af86a5047e090408b857709820ff4203842b107d0fee30c876b14110cb6469832d08be152a196c8d311aa1e6416e857680ff0c64196807f1c6d0cb63b5877306320ecc1fd832d088a1c6e3f78d1884bf1c6c12f90f0888b1c6c042905b16821f3463e432d86320ecc8728017065a34521fdc6b71412055438690f10cf618dc1fd844504bf13147c6407f80fe1c6c3d688de83a3183437a8ba6833b1a24163908f0e8e097c0e8819c84bf0ab412f44c791a62fdc49f82db033e029218cc31914de285c4e74415876635ac3a080170de203cc726910b0a450c6653b841516fe1f4420a83b3111a0c6400b44158fa2273c20a8a7715aa2b4c4678a4514ce19c43358a7114e61c3426348cf939e105453b8ad5119e2b4a56acbb50d1910561da916b082a1f444e7819514ce29dc26b85ff12b609743468a450cee2b4e53b8ad515a6291256acad514d617145da8cbb08292b56533852f139d2b4e4e78a6314ee3c3c3b98a750eee171428e8a650a360354214896114e63e34221841492c307ac70a8960857f1a343e883b5057e37aa446c3b30f9e273c0428713064e2232565c7130e812b264ea89dd069a28642748d6c82af0d241f4815702091dfe0758b4b062e32523bcc2d11cf50c7e1038c0c855f3b341578e36834b1d4c0d24169863e05a2000c2d3000102963aa80a482e31a0c0b845dd940240fa29dc53b0bb9165e29d85968bb314ec3bf45998a7617622cac53b0b3111de29d8594803b14ec00e41338a7604ca239c53b08ed049e29d84728113049c04445818b0202222c2c5850111048e0918088825304a4044412f825e02222c1c583011111ae23580888ba3174404445c18b8202222dec5bd011116ee2dd80888aff15fc044457d8afa02222bdc57b011115e62bc80888b9b1734044476f8ede022231fc7790111008601084411d85018e24b80628003000431f438586420e120b8c33d02e1208601088209143021462247a386e2228226dc7e30f450a3e14784da958341fc4ec49999332275232bc7ad0cad26764fd899c956b1a2486f456389c6158a40bc05f102d02e601380b895571f6c783462180561882049cce3012504c63e78130918b1f444624a9f867a3eda15ec3a905792a4e02f903a951f1c3478a46cf8ee61b3a543d0d313c129e687489d494db43144e54a5d9ec22772528cefb0699290677889cc947f3f444eb4a3da16a272a51ccfcd13a523d647a89de946b)))) (q (q (ReplayFast.packedGroup 6 0x3d241a6800312de222410c836913ba26dc106859d0b5a27546548150845716dc4f241518fc62774780847d03c20c74346868905960542106c3990d7e1b0418a89ad0f0608aa083c03f141221440aa403f807e055203fce831a4a1c5412d403f9316041c4e5803f094e1f3c35b86a7007e129c10689df00fe0f4c4f283d9054626821ecc76b13b21e144e689e113ba12ec3b589d90d2a26dc3bb834d13ae19bc1ec86f508ba0744268842f096e247a1ecc66f03d6157c35f86c10c1a0f6448c86490d161a7c479889f06c60d7408982e70b4d0f6635f86c10c1a24fc1ec84d50226045c37b8884897700e43e7860d0d2a27844db859d0b4a16843da87770de20d344eb866f178e31ec27784f10a8e246444b88090ca9083601f84a70d2a278408389cb0ed627642af89df0f9e0f4c03f89cd0c1a26dc35b852b0b3a167c2d285a10eee0d3435389d713ca19bc07989dd03d608347e58649069e1bc434f86eb0dce1ed44ae837307262e82106c9e113b2157c48c8bcd097503ce6b58acb002e3e6c079820d11ae148a295c03f094e1a544f0810713961dac4ec855f0f9e277c03f89cd136e1adc29584e913aa1ddc1a689d70aa6258c4ae891b115a1a9c4f2868b05462772353c6890596260c31b468b8c1a19bc0f58fcb0c92074434e854f0ca3044c08b88848aa7272c3bb869513c21dac4ec855f097712ec4f8452b807e129c3b589d913be0f4c03f89cd0c1a14ac2a988c911dd154e4eb803f094e1ddc1a6869513c2157c4ef86c100fe273430683d3020e272c4db854b0a9a09bc6a3869d0fe6045c0cb8651051a154c4e789f10d4e25741c98d8b0dd9154e4e682fd13ca08343378ed1178e2772295c9e113aa14ac4eb44bb9686106c5a18e890936165c837814f039a22fa1c5cb4b1892325212fc9d70a62274a113c6950ab6138c2ce91490f32152c6a3828d022e194203fc107139600fc25386b700fe055433d8dc7151e1c3487882270976364a113c27f0e92089c5ce407f820e272c01f84a70d6e0b8403f81551ace19ec6e38a8f0e1a073438e820b04be0a9c6c98748865b19ec345863684f70d248ae4255939619fc4ec832d1eca18dc3878a211d7a02b2063c689198d02c633789d6807f262c3cf83d3020e272c4ef86b7071627644f781550d821afc058834d007e27342f480c70cc61a244f289f91e9e1fbc4ee40c78f3e27344f789d913c218dc4eb841d018e27944fc866f1cf231fc18e81ab065227720d5c39916dd031e4e689b705fa2ad44e7813500060b9c4b78e4b1d8e127201fc34d13de27644f084810cf616440d58da305962ad466389cf018e000c4b7803f13aa329c5fa8b4913b900fe33d8cc7185639cc6c980170e9200fc3788b5313b906ae33d8481069a1e7c12a89f881630e2c4ec8155020e272c1e989e10d6e154c240867b1b8e3d242c880b118560f346c985d103561acc13d87e48357371c33d908f03564124030812106cd1ace76186b304f70204078827b06cd1ace1fb892f1f15174633d8583156a331c4e140b18cf616442408f4913be26dc4ea85d113ba1acc623858305962ad466389cf194e049406387af04b202c44458393075603545a281e106191ace240867b0b22174433d86371b8e1acc84191351d851ace042870f229a196a2e8cf491b8e19ec1d387f9104209ec1b380f1024a0fdc82c806121e212ec13f45538716055408383d313be17a42a9872883db18344f18cfb086a07b4006429985321e3a2a9c9cd0c1a27bc4ec89e1230e25c44b7891b127e36a427484f113aa154c4f289d70cde31ec2c9ce4313b9154e4e6918712de2f344e589b70d6e0bf434489cf1a261b9c1ff81970aa6164487e863701861074284915f0161164620d86368aa7017c02d8ab487171dc41c5834d020e272c35b879f0b2214242838e89019a10742a980548b231edc3ce8f79176d0e2e1a681071396277c1e9838b139a0d0c0aa45838cfe2efa1c5ccd90716160c3ca859312e225bc48d85908b271bcc4f085a30f3e461c3d581d913ea0e4c4ee82c91bc516463ca86f30c1a160c66c85930b221adc46a84e913aa055455a82c913ae279473e866f06c2191c6cd89dc8aa72ad40aa45498ee2276223bc2d1084d10ae3bb8218884f1ddc1a643fb80a61b2a1e9c98b020e272c1e9834d04320b441998c91139d0f4e7c289cf059e277419983a70e7d0d86331867b06c10e6e1948c7f1ef20ee2083c6191412041c3ba4361990a27321adcc950159025604a89dc82e314cc3d3414b8fb20e0c1968f650f3a1c3c63c414982e22782083c619141227ac35b89df0d761af430c8a0902aa0fec083814902950d662e885cd002d0d563038ef48297052c253432d8fb220ea0a5c6bd0c0e27840a5869d065a2324477876f0ab6152a196c4e30edd052e4f089b702961dba118c24104610bbe3038241036e08c60f7882282e314c44eb414b89c6156c4648ef511de0e6c1ce86c70a9505261a8861909ea277c2538607136e1d5410c82d1139e052c2f487d907123a1419481490f3a27ac3b7855902b211dc196805f12de1eac1c98949185e3a7a0a5c61906a2086416889cf09ea27843ec83891d0a05243ce81710ede056423b805f1d3e3b3429289d4820f0fec30c81551412277c4e98771069a052c083823105a20bba118c61902aa274c50489df07f6) (q (ReplayFast.packedGroup 6 0xfe4344809108320ebc1fd441993ae00fc3f180470d6e35944ea852713a6106400b84d7099236f478e8b9888330ccc07343f9808e1adc01f87e307f2338c5bf801707f70b0c38043f989ae13243a2404d8fc6013202ec67b1c79011e023805d0e51019e344806687b3170477f436189ae16f42ff42b78fc61a3434482cb1a4a0f345da40b78b7617f202ec0470a9200fc1ec89df136e1b040aa89dd00ba011c1a889d309c60f142b280b7094e0adc4f286e7106e0d8435b83f91c7a275c29380d713a90fe64ef89dd06a2138c2b284a713ca26dc4e681eb098e246405889e286c326dc33d8361139a131c48c43d9816e129c1e98155007e1f8c15b89e500ba274c4ef878109c6011c4ee86b7026a0f644e6860d07f2018426c819507f6198c5e389d7059e149c4e789d506fa20d44de43fb89b21f8c3a7874505863df400b84c91fad0fe609a805f059216540ca87e311fe455c7498845002e1cb484f85fe87b304d40aa803f0fc60f1402386b70cf638f40c683d912a201821ecc03f02aa0f1435b82b70cf638f40c680810fc6371c48b914d083245146d68d6887a7055401f87e3078a277c4db86b70de217a433d8e3d0e8e1d140af82c909b214cc03081350dcd0bee34487e3059606346029156856f05541e28689008e00fc3f182cb180a3d240a840b78eee011e02e89d313ba00fc4ef89b70d6e0d3410c8155008e28244ec80b70d2a096c27189cd0c1a232c46882b705f60b2c19dc1e7140e2ed217dc9d30d2a138c4f282f581622f1a15bc6f50dee1a743288f5c816f277c02389d90d7e1b0410c834d00ba274c4ee89b7094e0e6405b8565056e25c4083878506e62d4c4d68bdf0dce1bec2d8834e816f011c504815500ba00fc35b80b70cf638f42e08edb11f502de05b834d13ba129c1cc89df008e276435f86c11412055410c805d13a600fc2ef89cd0bd21834698893f1dea22c445787570f0a1e0c48c88d9113e33941ae81650d4a090411f88fb0a22173c258864f190607ac4f282fd13ae273c228850307f202e2118c9d50357149c4eb40b7894e011c4ec8a09007e055410c834d00ba274c4ee89df0d6e13844ea85bb016e0bec4e685e9035613842738751073226dc35b863d0c6e06c4331868913ca07ac1b08f4f102624644908785112e223c1188ce5061a127c0b28e2e8357129c2dd82fb0bd2273410c834d13ba277c19d86630d1218cc4f281ab063a1a3417a83cf9eb613647eb433b8b7618e40ca87e3228a01841648f910e8e0acc74942fb8fc619ec48b8e3d031a451455a8021083d02de01f805d13a613844ea85bb02aa1f8c05b42698246155a05bc1930afe17f2033c36113c9011e01f8219069a01744e989dd13be011c4e58a190ede02dc2718066816f0e6405b4067919225c43ab889f0d7a1aec3c085df136e019c1b2835d0272045c14382e712f61f143b583cf094d019e3c085df00ce02de3b584a680cf1a7c03340478f0200fc0aa8219069a01744e989dd0bbe277c4db86b70c321dac3b784a709c60e641ec819504d20bec23d8489090e206c555831d067e273c02386a300cf232477a89710b6216bc19d40478732138c4db80b706ca046408b806712e225bc46e888b1bb2234c5fb8503060e11e42b18513008d019e4db8b5307a61f14494806712f102de44c889b112e2374495896f0a0602dc1e942698d6e098413a826919ae0d741db88970b3a3bca1ecc76b094e1bc42f4867b1e090f4e4db8b531b9e1f14309861507fe25e219dc69f047e2d4c1a789790f890bee27183fb0ace044c15b889911de0d943528550856f138c6ec88c90c2a1a8c350857722e9019e6ec80671191041e44c8971020d0a166dc89d6839f274c0e782fb141a324a083c35f06ba045c089869f047e0a1c3d585af069d03ee2dd851c80cf18541ff405d82aa041c01f805d0d6e041c033803f01f618f41428ccd173d03ee48b89cd0fc627744d4825d0c7a273c4f2868d01c30b3c0d881950a0e142c78e80b31f220bb41c9887b110e2d9a033c107083a00fc3f186b700ce0384253822b03ce231407d80170c661c543a3422b8fc60b241618f1d00c245ac0c985fc81f71f8c0f388c5140e005c1ee83e50f6a17c483240e1883a03844e687e313ae27744ef85e901f605444f2866f190a248448e888f12e618e411582b70a0a422c4e7868d059e2d9c1c98862856f1f8c0ca83e50bfa0e4c62e422b8fc60b243a18f1d208a27da0a8c7e304b903ee3cf841d0fc618cc07d82cb0b6e2ad474982b31a0103ee31981b10f3e273420e841b0fc627744ef89e50cde07ac642892110ca03ec3a38e930566218a07dc2b705920874030831d06761a32070c41d083619ec6e38e3d01f6162c78e8505156a423c04880e081f738f40c680810fc617f430180fb1b5a1cc41658f73229a1972033c9df007e041c20e806713b21afc36089dd136e1adc1b48f491eb60d3410c89cf000625bc11581510ea2183430986150d361a8c35089cd0aee096c1b184a7113a2d4c46887830aa108ae20e806713b23d6c4e78f49069a000c4b787e313be1a542bc84a70a1233346e389cd041b07642ce8dd282a310747a482190fc6275c4ee86b702a2129c12d89cd041a17148b589d50e2a08d4115425b8cf61d6a106c7e31836119c26b8285140e0f743da4151883a019c4ec8f5b139e) (ReplayFast.packedGroup 6 0x43741f087771fb5058605d831d0d1a05341658a0d080605840b287b7140200e488690dc82cb053420180bb063a1a341658a0d02c227644f086b7057e05943b986d11a3a28c40c780cd0a4a143c2ac85850f12168c6fe41658806053405d89d7141a2684228844b02c236340b28695221a165c2834165829a05844ec80bb14321d9c4e78a3d0d6e1a3418e8a31025224644b78c83139a1a0c4058c2b1ce6110407280170a3a01ac2ce80c30f4a07ec5dd416190ba141a0a6c9f302a904a64868bcd05c902ee05d8161029a1a3415f80bb06420c6453e8129063a29dc7898a3f02ca070629a8a3882cb1ba4066818f020a445c4ca873b0c6a05ec5f7915c829b28fc0a68a39057e02ec19081650dd214dc2028a6e82cb27cc05d41618d9a27ca0a6c14d01760afc190831914fa0c741c9839914ca27cc374818f07021cea0a6c68d057e02ec190831d13e60c6453e86b705961b6453d87b916fa309c4b7856d179a29bc3c583691ed902ee0948619057e1a3418e89cf059e0a24518815505961b6437486db0d9a27640c785250ece02ec3db89ef04ba015c0a686b702aa1b644ec828914620c7434686190252273c15f82cf0dd21b6c36682cb031e14943b380bb13de1edc12e836902ca1e445eb83cd069a000c4b78889026a1a244db82110f56076437885e90df21bec0e0800b1472058479788991192376430a865b17ae07845f7830d02be05ec0bf80110a3a03644ea41618df608f412086a9198a15942b98287106e21540b081f5061907061448a3102aa1b6418e868d0c3204a44e782bf059e1ba436d86cd13b20b2c0c785250ece02ec4f787b704ba015c344800b0bfa055c51c8f17038105960aa86d913b2273c094868d057e1ba40c7831d0c320b3c1448a310db61b3416585250ece02ec3db8bd7079a0d34001896f13de097402b8369136e258c4ae889513fa3cbc120823f02ca1eac37c86a91192115400585fd147216ec0e0c4e113a9059634687b704ba015c0a6c59d0e7102ee09a89b70d6e08440a683cd069a000c1b78ebf1f5e1f4c4b78c2512c6059411e8241047e1e9c5ef887f069e0ff43548829109a23240e0849f014e02ea0a6c18f05961adc1ef83e7176a0da41c087270f1630941a6895d0b3a167c3e98bad029a08ec3d380171c0a17a2144c2890db20552144c129140e1a3418e815505961b6c3e790dc829b06243cb80e9051205340c043b5858a0a245074129825227cc1da440580b6447a1dac12902a90eb633f9160871b0e3449841298d6e0afc346831d05961a2436c86e90db61b3409a8767075a04a41da84db13c10ed634682cb057e0c7419084db14dd04a651887670d1a1a2416582bf0a46177c4f7831d139e2764167818f076a149420285cd185627342f48e4b0c1a309c4b78ed50ab2000c22c855702520d32292c39307320f7c7a4834c880b177c2cf89d50f5230944b7836906de2f34292834d0f12274c09485590fbd0ed62d1853f0bd2175461589d4875b128c35b831d0d2a0c643e78713064243743a689b713b20e4c1d689d7099a135c1a689e10072157c67e87d31f5e2594120823d047e1fcc08c811707fa004420282e6857f1a3418e8a3f057e2a4416586890aea2a5c3e782150be21b6436d90dd076a005c2fa84db151117c63e782cb1d063494420457593ba148c4ee8575152a1ee434682bf15221a241658a63063a2a2430881950fc63db402683931e9217c431c8a7e8aeb1e7c3468a91059628fc4ee8a63063a17d45448611032a0e0c7b64553a23e3a3a25fc37f07023a3a15fc9dd13e60afc51f89dd0d1a0c741658f6d216d0afe51f89dd147a298c3468369097e2a441658683151a18143098a890c2206543f18393057e28c41c18a950f72154c2ac80630f1a28ec7a4895d0dfe3b8c53f8bad112a22c43d4852f06be05942a386868aa71f8c0ca8a630aa616747a5455393ba1ee41c987a90aea25bc1d4855287071f8c5db838d07062f8c8c184d91dda22ac8b283b6857f065415f916b0e32135c4ad88688a6314c451c45238a6e28fa25fc9dd13e628fc4ee868d097e148c5db84d9216d12fe34682cb13ba298c18e8a950c262a2430881950fc612fc1c98719079a28c453f87b90be218e6001896f17ca1ea2309ca3f0beb14dc4ee4085810202147de45f186d227742ac8aab00ae2a543a387b922fd15d647e8d650bf9154e0018a7e8a5706241fb45238fb20b2c73783258dbe2f8c5db893084f30b8419282788a271ddc55644e7807e0552009cd150025135610d838a85831a24160874689a310c44eb44c98cce275a263ca21122d12ee00b83f71a09122633d8cf31b8d06ae0d589d28833348c2ba43d38e520d321d7c67b0fc9011e3e687b4807f011c01f848913a60ebc78e82c90e0212244e9803f075e162450489d7008e162c2c383b9139e277c4ec86bf1e3a0b2413085790fc626dc35b839307660e9c67184a7069a106469283d300060dbc16889cd0cc61a2448c81070c1a0c544f2864717a63f2c46485b109e218ea1d7c3af007e1f8c6e9442f8fc61d3c69285f5085d12de29389d4896315ec2bf806089130ebc0238467992a08c2009c013002d106601f84d70fc61adc38789050e8a19ec50443af807e011c35b83af08322822217cce307c910660ca833307f72aac20043f98a4e274a1d7c03f008e))) (q (ReplayFast.packedGroup 6 0x17a20a5c0f5029a0c743468967032a013c34a8bb5070627644e7810d1e920d34001896f07261f8c51886f117ca1eaa086c7e30af63f6c1b083cc809f1a340a682cb01ea0c7408689d9029606544b38bb5176e013c1c1414b803e2682097c77b13bd043607a801f021a0d34346814d063a27544eb89a10a4e06544b389d302b63d22086c0f5003e275434680bb057e273c0a6810d146216b4274800311c624644b78399231626b43d589e10f6e1bc441d8f0d0b6e275c4e68663147a10c4302864b0606145a086c2cb0676268200fc68d029a0b2c15f80f5139e0b3c4db80bb13ae007c34a87730f9e08543bb8767007e17c41a6876b0cc61a2434189d9147a28644e6800306de24640e8810d0f2211c44b1895d12d20e5c464889505de13c42778654821b1a542ac855f006a278200fc68d029a0b2c15f80f501760c74518810d0eda276409789cd0296259c5da8369003e28f40bb904f09b2135c7a4863f00df275c3338605139e0d34001891917f222241c98511059e26dc10782391132227444f890f119223444b48c6f09c6274c11f806f0dfe0b9211fc4ef0a2208fc12a815f0b62005c15586b508b22f3c760854e84ab09ac1d28c531e0108fe08b81130a860ff43c886c505cd08e64e7834d000624645fc8889136e27f4797811704760b9435a86ff024e0e941f5883304d6037c780420f89e2046460c4177976a259c165870b0e121ecc2e383ab00d614847eb8fdb199a083c3968238803f2ed43f18195025e0b2c34485b700d23f8c26d870b0f663594035852102ae007c223414b81ea0434518814b057d01a63448068829727843b689d90602273a097c2cb0d060594094cd63091a322c1e3410d9462053407a80bb0d1a0c7401f812902ca2784086814b13b205dc11f86f107ee1c4429f80e907560d64097423f863a1a3405d814d0252059407a89e10d06275c1658749047e0b3424b84950a0e14c211fc4430cb105de0b28683059606241fb874902ee12f42cc872882ef1a0c78c410d863a1a3405d814d0252059407a803f14620afc1a6810d107614ac0bb410d8732278434182cb139e1edc3ec89d906420dbc7d7918b184a1bc4086859d0e922f5432c8557092e322a0bbc2bf146203d41a68399063a1a3405d814d025205944f086830ece0b2c4e782cf10761d3c73e8bd707d21bc41fb884b092a3f6c24b817f02ee141c3c08557147209542d184e306a9059634182cb176a3c3426d83f70f662f22094ca310ece03d40a6803f0a220afc4e782cf139a17a43068129069a05943c0832100060dbc3db89ef0f7625bc0ca81d90b3a17f42ac87910a8a25944ae892b112a1ab435787e1095a08fc2e74165829a03d405d868d13b20b7c0ca816507870e0c5da42df829a03d44ec87d9069a1a3416580bb063a0b7c1f483e103120e4216fc0f513c205344ec8767139a28c42f4803f057e26dc1b4876f073218342d181d912de225c49382df19ca045c3d843918fb20f0c77683bd0f3a31e4455412981ea1524518868d029a0b2c05d878102521edc4f78195176a0f341d482b7a2462112094ca3101ea17a44e6814d007e1d9c4eb89cf01760afc09489cb03820adc4f041c18a7e1ca2094c60d0cce04a448c896f0382408a190c0031e050c063bd834d231618fa172ccfb0c92191c0f8863a858335945a38c62849f0b141bf824f1d3904be097818080d3164466380c300d107ee3418d2482cb1f6c507879d058a335a07ac9f30d1a03d41b4831d05963db40b241c186021e9a07ac1650d1a02ec0e086f101ea3c344f940f5857e0c8451f853714de14bc07a8a7903821a3415f8321063229f44f986831e260b2c0fd86f101760c740ca904f1eda056c88b806104fa1ad45e78b5f0a0e17b428d41ff9aca37520fdc68d057e0c840fd868914ed07ee4f980bb0d1a070437882cb0e8e1f8c0b241c193e603d40e0868d057e0c8418c8a7d14f61ee405d831d0596059456a87e3032a3db451f839302b63d242978a3b16fa29e42ac896f222e141c2fe8bcd072235943c5827d05660b041e28bcf0d69059615f832102c9070615f832113e621440b2c52314dd05862c48507083a206a07aca390a6a28fa05dc2bf0d1a053405d8a3f064203d453787e3076a0c340e040f58a4602ee346814d047a0c7405d82cb147a1adc15f89cf059e275c4ec816101ea27840ff86950ee6157c3b38a19080a274c0b28cfd05ca258c48781fa880b03d40a441ff81ea27844eb85310d1a053411e80f5140228c44f089d9139e0c7416586b7057e07fc3688d1d031e14941c68c2506de0efe3bd834c871b168c31f41ff8d1a053411e80f5140228c44f0816113b20c7405d82cb13ae273c4db8a3d0d6e0afc3b38a19134207ec4858911121e2eb44b28681077e1e920fdc9c10c56198c33381b1139a08e440581fb03fe11047c58325818601aa07ac1610d1a053415f89cf059e0c7405d8a3d0fc60ed41868a39010b0b2c7b680570fc60ed45da819513ae08f435b84fd0e72180c03086ef1e9205fc26b873502ae1dcc1de8bef04723ccc07a80850b76273427186050cce289a186c19502b644820b0c31d0d1a02ec0a682cb080628340b087e3032a3db41da815b00ae356c03042e592ee2752144c68318563ef211ec2cb17c61f641c6416585961edc0b28325140105963db876b0072) (q (ReplayFast.packedGroup 6 0x9be07b8fc320d61dc4137809705fe3b8c05881950ce6007c07b860716d206f41c88997153602445588281062e21844448ecf08fa078c06a897f020621dc0598c1111022444014862908a6089218bc1bd0c0e243443e80290c52284c176840d06da1fc4515428191aa22c4444887b08fa3a6c176426f81ee3f0c8358771012e03dc0d3827916d1069e05881950fb62da40d38a8306663f1c55585fd1aca34620d3c3910a6a0b4454c40b1834e160c05841b5836a08720d3c76d0ed61dbc61c84a702aa30e41ad877104320d344f085a3039e069c058838901ee1f6436c879d0397245c19684de834f1db43b58c391432277c4e584a71872274c4f080f713ca0d6c4ee89b70ede1dc42ad84e30b4608641a681cb119222bc37d86f911de158c6a3826f0a96153422f8119022e004425c81e3034d02c63b5876d05020c5c253832f13c20d6c4ee89df02aa03dc4f287710ede0d0c1a685a3139a02c440942818eda0c5c4e784a713c20d6c00f89df1432139c4e589dd01ee27944db876f0ee20d340e283990b4606f416786270952242c48a8bad110e22b45dc8be90f563b3c63282e90df6078c1b68280865f0c5c4c541cf839e277a18bc35b01ee0a44197876d0ee230e43b5834307860f5418b8d7e87ab29f453a8a63148a29940958a728787294c5448b0115422c240958afe865f0d6c07b8c390ed61dc4197853705de0f0c58a8f6315450f0e3b88ee30eda1dac00f80f7158a1ef47b18aa714923b8430386731b310cbe5a0851106b630e43b88ee30ede1db43b5801f01ee2bf45298a8914de2c245808aa1037a19cc1cc8607025632b457f888912de11f45f480d50a3e147422084430b3a166420287ab02be02cc2458c1109e20cba1ddc7bd0b521be403c439189c606f4339860719350d6e1aa89a0839f27342f4860d039d0bbe1778a7c850313bc278847908aa067c140855c862f3d8c51442ef94ca1ef402a427386b62d2c0758333062e362a0e2c67513ad03de2d280f705de1dac13940f7838a03dc3b59067094d07160e280f71a32169442881c501ee2d020e2c79f0b4a1f640e283910be206541e1825c872307144e985a513960e447d189cc872303dc4ea85a50eda277c01f86f31dce275a0e2c5a50eda286407b89d50fb21dc43b7834d09d216b41dd89dd07320e444e68683038a007c0e58ebb15910e463208390877716947d183918b4a1db40a682ef81ee2682152c9cb13a6283488042738fb21a243b686d90b6e09cc15240f78b4a17341fd80f70be908f6332894d121a1b5c4ab85a105de1aec1dd40f7859608f41a480f70efe03dc670876f0ee21dac3ec8eed0b320e4428d83e9182a1e6c28340f78fb20f841f38bb70f36141c284849501ee1d2c1ea851e8beb0fec2f8cc3913160fee2d28195047a0d241fd42a585961f641528e931cde0acc26c8bb71816206a0a6c14d13bd179e0c683b107cd17362d282cb0fb21a0c7398c2b002e3c640bf90f88b730f341f245a5852205522d0c605059e25344a98957121a21f444b88d3124e23546d5891d05de3cf406484f11fa611e422a85a7050215741af836d033d163e19f8b788b13106c0444583867e0e246c7457d99c6004a157c2af11223b322bac15f0c990a46148838e8ae713b423c435586660192148c2f110be16243ed8290860306547e4898e8523141c1808b9882c305841aa82908acf2ad44f240df88f220c41fe80df12750a062d08280811f2d5c04741bb8e0a3c52015ce210d0d00a630386bd0376189a013c02b004e00a474389888a9321f465088d48a8716f439245318a6a299a295d0ad150514962dd8c94853b05ac14e45238b76146a272caa913662a4482582d71c42139446a44bd8b82005a244ca4b17ce2a0209ec2d106da04f4175446785a6179a22cc2d1098215dc4358db706151016285913b0a110fae2c785b8871f4424581438395fa19c455b42779d9209da1aac62f0dc50cee4728b2c86072ef43164301892a0a3a172c4c107490b7e2f4896d13990b760ca815a857f1dac59342818b4a0ff211fc9b7074a004414088bb17a6193c3378436839f274c271869909ce26dc45788c91dea24ac477839d0d5e1ec42b3826e8397277416e834c812b162404a89cd0396073c34180910356361c4ea41cf839616244e981cf0bda119a0e7ccd70dc21f5c164874e839702544e68cd70dc216243eb81cf1aa619ec2c18917039612245108ec2839f1dc410c8095139a15f42c489d309c6335c2ac869909ce272c50c88b11216236411f89cf071e073c4f282ab881e275a11fc9d309c6086434c8a19116221ec4648929139627741a684e7136e0b8411c801f1b2208fc37883f704ab057c3d8423f8dc23c1211cc6630d0612a44f2414d939a02564eb87d70c1a05345db825d13ca21444e981950de619bc11c879d0c061b6439e84d713963fe46768095139d08e642889d3032a15f455584e306660cfc4ee8ca3139d05360ca917a80cb32546c480651695052e3bd877713be278c253410d8af612c47ad82c90da6008c1f4404f8aca452a00fc01f009e268207ac00507a502ee31f89de809f013c00f80f513aa275c05d85790a4e28e205dc0f5029a0c743468967032a013c34a8bb5070627644e7810d1e920d3400189190176275c3f18a31003e27540a5883b0b6e273451e896d0c7e) (ReplayFast.packedGroup 6 0xf1436286c300060c4442d8879050607de0de82930306087400081f685071dec52441f5812a07d44fc8aad1c8635220fac09503bf2b0c048852f1c01053604a887d121a13d42ed830b0c0e2b0c72484670bee0c5c458402980520bbc53e814d042229c41c8809514c629c44c48a7b0c821d744a68bcd03be1e243c58145050629bc2b781f50e660f52141c09514f61d744a68bcd0f161e24486828314e1053653b80290d0608441778a6314fa29c416583c3072202544c48a7b0c821d7465a894d135e15a42b5890d179a1f8c3c581f504c209c43998e9514ca29d4382848d0e9a018426b8193029907d63ae894b110e2eb44a6890d05ce0de442b82d707323b3c6ee884303e90f0e04a802905961a0c1778a6314fa29c44c48a7b0d6e0f1436183c70e0a13347868a6f135e168c1c8875d17a2252c4aa8bad0ff626b42f5813f09fd00a604a8029148a077c1e189f907ab1ca453243c3812a29ec5388539129a2f343c58673196a2434141c989010a13d42ef83890c7e37ea0efc09514f602f631f83c4805f0e6471082828053025453b8a71148a14e44a987fd129a2f34486867305de298c53e898914f6021405e8cb50f1615642b4856b14ce14bc53583c304c209c4399802904da077c3168a6514ea078401784030e0a3e94061850e878724041bc40bd812a29c452285390ce60bbc5318a7d14f602141e286c50d8602f45e88095131229ec533852f07860dcc1e8c77b14c90f0e48084fe817b02545228a63131229ec27a87870ad60c2c533882d0a5e02f4480877b11710e463388a6685df29dc5388fa3148a19cc04a875d129a2f3453d814914de0bbc1c883b799fa1ca21c8c095116e29ea1c4c1450c4e201c138848e86b70b0c00b414994ce02442978d8714d50216042814902a90d0e0018aa882930214178411d812a2caa042c11d13a602140a443378116279208ec0851871022e38687cf0239021604589d3010a0c7400f89d70a4e2754180c7e3032a3f1c4c740858116272c0428a0d012a274c4eb852713aa27343338605139e27643f1832f060227945da825d07260da42a48889066e02cc175888110f62444458872109c602ea19bcf6b1c1e035418389dc865f0b44167859306990cb61758c010f210c0630281bd17ba200c48584f711610afe3bd84e6822b0dd40df8d58812f1bfc08a408b812a02140458a69159a2b5c567809715b21dcc1e28d191fb217143bb8a83146a346c5268f0b176a0a4626b871884df0ecc5da4097959e29a468c809702cb007c5f38278812f02543328ad7132e177c3dc80968173334c5fe87b9179a33dc38f800311a616b42248e45050e191426783ff07e216d2045c09501722c4c04586950ee60f140428a4304de0c642b284e31192258c3c8836f02c909be18c82d102cb1ddc55140b9810a022c3b98a430d2a138c18c90d1034e0f1468c8fd90eee007c7718a35144e0dbc28087788117022c7af40b78ef62a8a045c1a701161ee40b9408b810a14c48688d19034e022c05b875d003e09e43f18300816f34644a689531296000c48e8bad110e14d451a8ac5179a12ac67b90d1121a2e943028c130c8a30247218a80811714d455d40858116274c4e789cb0522283415f801f13ba0b3c05b8349010a059205bc9cb057e277416789d713ca06f405b875109ee12946dc40b7939627940de82cf13ae0cb450c809513ae0b3c4f281bd065a19d404889d90fc6065405c85590aca02da05cc0950c12182c4ec82cf04de06f405c8dc31216244c48a88870ffe2ee42818d3d12b202cc1b4834d020620d406a80e91d5626d400b40b98d8602e430f432d9ade36e215fc33700e90a4604588fa850b0dbc4ac839910fe0692137c1bd0d8a0dd451b408d82de21ec4ac408b812a022c18c87770e1a09bc5588ad71536000c2978889158e3f642e2914f150614741c9808c84df022c18c870d0eee069c29a8d19146a3f642e2914f00062a0428e8393111202320d3c09513fd022e04a85df0116265c5348acd15b22b5c0d387b9156219c404bcb8f129a183c00183d115a1022e04a80970a62069c29a8d1903ae2b0c55c8ac51326292c3dc8673037a022c4a6890d179a21f43f68cf70956387c47c82870c42224a0ebc7050d0639c465b82c083970e142f08a46812f025429885351a322b0c55c8097158a0f1430387b916e6292c341833710162a0407282cf009e03ea0d3c01f016209e20b0c0b113c905361c085b881631f8c16583310bce287204ac5a5012a0e2405881a70db245c466b80f78592006204ac0b1034e05842d280b1034e1db43b580f70396277c253814d012a354c33d896b052244d40eb41cb8ee228d414280f7057e3f0c07b81a70db2072c3b6876b012e09bc29a8ac5150204ac55d42bf816206540d386d908010a4605881a70db2206c26c87db0f3a19ec875874f1aca0f5c1db428581ee02c40488d871a31069e142815501623fe40d342858162069c7fc829084df2b64541812b159d069e0d3826f02aa2144058426f8162069c4288290834f16943b681a68047008c1f241a7834e272c50c876f13a6273c27180f713ca1dd40de816f12160a120d3c76f01ee09bc15f81a722ed0afe13790a2834f09bc19681a7057e0b3c07b827907220cba0d3c0f7065a09e40d382be865f1dac56c41a78ee2069a196c31914f9))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c3418f0d03f61c44561852f03fe2ba2014c095166629ec0138a0514021edc0429025144a00a4313890b122a221c5dc8ac3012214bc57481c71b0e065416e81ff152a0b0c47f8c11155a02cc65e847c8053025452f89bb09ea1aec35e8ac3012214bc574819505ba071c6c381ff152a0b0c47f82cf155a435c140831711123b3c23e81e301aa03ec08184c101660c2c176836d10fe041a013c0272126009c0148319161e025458987771546000c4a6875d0cc62ae4297824d15bd010e04a8404804f0f5c0138077142a00a45a08e73008501de200802780ee00a40428027142a02140148077004e19c41eb83190d2a1c343b987770f9a0f144088ee30f92258c54c887f0cc638a45c880b30c3a142428588c91e3a13a416387471cca463455940278bbe009c18c43d784660f5c200c07700521d744a68bcd0d2a1dcc1e28cfd0eee41e21ebc2330bbe01dc0148319010a009e27a875d129a243443e8003004e183c3b98777154d01de04a802906322cac1eb8e330d0601dc2004405929605bc2894401812a022c59543fb8002130203bc0950ee6428434a8777155a0fec274816f129601da1fdc0950e1a2ba48a781c71782197c7de43d7812a00a418c8a5f07aa144c1b6880087ab1ddc04a89bb0ee62c948508ac10d761af4189882f0632297c29c894b010a13d455682d102de0e465158852870b359428d42458982235201dc1e101463aaa014c095048a2c54599803b00522b14338875d129a000c3948aae860702546c14245848a00ec014838507221a0c1818f191ce60d62181c30316810e1604a80290076091470c830386060e141c8c391129a000c1e1c72915510e4650a875c86070e1404282430af21f8c1818bb51ba625741c98bd8870b02545958683029a0d962dd8f18848b00ec0148245012a2954589823300fa0bbe3948aa2848b0914042803b00520d941c280bd046613d43ae8cb5129a24345e68e6b19ee1e2c17783771446123c18581bd0a6e22d46744385812a27e401d8029144a40941c28ac10c7e42821c2c0950eba253443e8aad137618fc592837b8d760dec2fb4383812a0dee167836b9c862a521b2c24516810bbe15c8e1f14a50916042803b005215e417787e3048a0c962dd8dd285df00ec3949038848b02142ef84f504661d744a6890d179a21f4013814d19ee02f43c4878b0ed2387c7a1414d812a414a01dc14d00762c3c84986831a2e2b7c5da8f1902fe0a2201dc14d00762cb46d0809500521b3c59389bf1666021427a85df158a19c43ae860f129900ee122875d0ce2198c01d814d005202141778b41142a0b2c55b81290a7e0d2478c880b0de213142208cb7064a1662177c75d0ce2198c50a809505961f8c1218365038e075c177895d0f161f241b483cd07ca06341fb8e3d002e340c70282490ddd0bbe7d18a81059e0bbc5e681111be50bbe4438bad19ee0bba1b2c30312ba2eb455981111c890c0e3f1915a848b00ec014814d048a0e3c122894d179a1a0c1658303070604a467e430385961a0c122894d179a21f4486808509ea009c0948cfd20f2183c89541298d6e04a41e24245929a2f3467b894b110e2eb412286630ce22854177c4491f460b2c3f182430f121e2c2b4836913261f2454082e7050e0e1460483fd094616bc1e687a507ca1bc429981931e1a347455e42458bbe25345e6800310fa243404284f5004e183c122829b8eca2aa2122c2cb0fc6090c3c58369141d090e34186b7078a1c14786403b812a00ec03bc29b0eb900ee04a829b012a2cac0a68fa3152a00a412280851c3202544a58887175a0e14604894d124e24341678b2b137601dc1778f1d04c21b4c8508b250c4e23540db84e9098200ec43583a50486117435842ef812a2cac3418ac30a5e2ba45a38e650a0d0916122814c853719c45614245812a2cac35b8fa3152a386403bc09505961a0c3f18f0d0e9e2b0c37883f70ce201dc3ae87eb15590536014814d048a08cc04a8a55161e2c4c3ae807d196a2534551855f179a2bf43c58369157214bc56f81c705071f8c0ca883503fd0916119809516260f1452a807d016d0536014814d13f602545998a610a7225344868031164e01f40fbc77b155d072e2968b08829b00a4042814d039608cc32084f50eba32d44a6855f121a000c735860f013629243bd8a5883eb1f8c4548d64813732d42b5875d129a24347358569179a33dc188887910b60a1c173894b110e2eb44a987fd11a621f40de8b7303ee0a4c3a88541181230441fe809b0b5e388c03c41cb812a05340148a2514be4094560875d06061d4c85086070c1618244a688531a96091404a8a250eba252c5d6894d112e297c0fa81ca848b02542068ac283eb02541b582a8839702540a089bb06220a1c43788a307fe0dec04d869106ca1e9c14d8244829b00a4320808509ea08cc3ae81f5129a254c4a5890d10fa1ff45d68887004e05341e2800303960a0c13ac6c50eba25345e684490d860c4443c81830616216c17386b91296221c5d689530ffa21f40de81f7043a336c60481e30f0e0ff426085af09f5053604a875d129a243443e8027204a025454a875d129a21f46088cdb028209d44a58bad110e30241c28a5f0c82053435d8b250b921dec86b41f585fe00a4320808509ea1d744a68953129624345e6887d0ffa2eb401381f50892) (q (ReplayFast.packedGroup 6 0xb745da8a9506d23d241c982cf155a1eac1af854711a9014604a8b25004e2ccc8408029140a1edc58e86050cca29ec4dd8025010a021c752842900a2148c052809d013225c44b7890f01361b5c2d88ac3089618945f3825d05ba2ed435d8a9506d23d241c982cf062a2ab204ec28d070902663328ea503c2027405280a711120262052c0950cca029204cc0950cca3a9430289bb074a2b0c2168be704ba0b745da8a9506d23d241c98cfb04d62ab426080990ef1029e04a8ea503c2027404d80a583a22b0a04ec0950b621eac1c983a1189a2a5204dc095121a1b5c43e860513760e941fe8ac3085a119c46a84c1005a06640d086bb02820b9a028c095004e3ba458e4029812a009c53d8025012a084458e86650c0a1d744a58bad1666254c48e80970052053404a8ac30c7e025434c8b1d0c0a19943ae894b175a254c48e8c13012e221c4a6887d121a01445c486291c92121c053809513760d1c1d2893308ce026a028c0950d32234c4868b1d0c0a19944dd81b7014e0d041d2809d107a1304028840d100e235469b80a509061892053c09518122f9c54a409d812a06fc0db890d163a18144dd8347074a24cc26086c911aa09dc233409b9e7a1b22014c095163a2ccc3ae894b175a254c48e894d13764204592808700f21e9c214859d02d612d44618c3118260e9442c89271cc607b404e4025804e00a40538107004a1ee458f8a610136218448c910715d602445628d87152e267422786e481371ee400181f6804b041c0538029004e026c861894d121a2c7c53081bd165a134c35b8bdd1e822f3470f8003155e33dc5d28953123a1ff43948449004a0b9c5758875044a1a4c5628149089a132c4ce4025921a06f45ee8605179a387c67b84e908922354173830b08ce201443a84070049026e0138029014e041c861894d0136000c3e5409b804e0214861894d179a33dc7a0890d174a252c5d68953123a177c27a87e3013602e43028c130e3e057c34981490d6e347465a8b890f1604d424781b705c60914185415f979a33dc0af818d0b8e19142fe84490af105263f1870b0e8a1d1c26b835a8173430c4a680031205026e7a090c3129a24345d2894b11c22eb44a9891d0ffa000c04d8605182605245248a4f01721ca20a4d0c3129a3d044a987fd12962eb44868ba50136181448e8c130006213c4a6890d037a2f742018f41174a252c4708bad12a6247405c85790a0d02e630284e911aa0b5405c409b800613d452b8aa5037a0a4c39482750135041e05383d1005229f40138f4114e62e3c4a58a45110e239c0a48a6281f7432403040a78052009c7a085df010a13d452180a701f61ee45938a6113ce06f44858915171a221c4328bb919ea2abc8838aeb1c862c7c72b8a9722720b3c0f58b6718f6059c174821d04da1bd42e940fb878a290c7a090c316e625344c2860f14b1029e1e280271e8229f45398a75148a3c4c3dc8b8f1faa01e4478894d129607a40f2890d179a249c5d68f3b12861e2c5bd87a706a60e8a014c095004e29ec58e9025166600a405380950551029e04a869914be029c44488e703be2a52053c0951376243443e84d317ba353c509848706da176a014c095166640940138a7b1e8200a4556814d014e246472190aa814f0254014814d155a2c9452f8b1d1376243443e837b09a501de04a8e12805302545928b33163a297c4dd8f4102562a5403b80291232366c043402985a21814486887d1a6e134c5ee8cc314260bb41f786bb06da027c0144077812a2c9458e89bb15d201dc48c8ee9010d01de1688605121a21f48a38d3709a6330c50984ed0d760db4014c30b104e1042013c095004e00a45898a6d0f722c545878ab90a5e08b456f4029812a009c01480770ee6280203bc0950052009c3b98a0500ee1b3c3dc81d720a501de04a8029004e1dcc50280850466024403b87b914fa298456281070ee61ee44df86990f6e14bc5758195192e071c54b81ff051a029c3a8860b01f607ee2bc832481f71dcc0de895911022444724887f12c621ec456889506de26fc2ef80fb1b862db43c840fb8f061b143618577206a15342a88397095a0faa053c1bd12b222044888e4910f62254001886106de0b44313862911621b142298221044a078c439886707fe029c8894077812a009c0148773010a29ec81280950f6e28145998091029a071c07d8aad05ba01da07dc095038e1c14168819505ba325c0ff8a9501020b0c07d888910fa284c176836901660f9485e850a81f7071c0ff80810e0a3b3c23e81e101aa3e9407d810301ba049c0618d1d04a61ad2014c095004e00a40fd89ed0116025401381fb00521ddc5288319062e1efc580828914a50c5e04a81fb1c31084e04a8d4883f700a401387b703f6061c55f852f0931061e341870d00e20b2c3a68e73030d07ee0fd80290632084c52d8c3d0f8e1f52109c7770d2a01c41408213058f293c54e8ae3051325645d889e6850313a42978a4b157a2a64303808c849b078413d41fb812a00a459580950e1a2b0c2978ae9038e241c8a74029812a009c3db80851402281401487b914fa07ec3418ac50a5e2bac0ca8bd71e32171c14441fb964e29844fd8031122a2ee45628cf5020f14bc5578aeb05ba071c03bcf49050500a604a90a1164a00a404a8027140a28043db808500ee0ed41864077812a) (ReplayFast.packedGroup 6 0x2c9c0f086f71fa902e668681f10ec102d630281bd1cad02a604a86050cca1d744a688d5121a2f340af8d13011e014c463831110de0c2c45a800312a6247449384f503ee276c59389d10c4e33f41f78413036e07441f6409b859e390c54b408f8d8615bc65a40878cca1d744a68605121a2f340af8027174a252c5d68953123a234c000808509ea1c7c6098bfd010e344c4d2830b00a60c4c2d58d0b105a216445d88c70f5233e40b18b410a22023c04d80a909e607cc62583f30a6e10da054c4ef0abe118c2a7409b8eaa0e42047c085000219943ae8027129a24345d28605179a057c001894b175a254c48e80871a2626942d58d0b1682235404d87a907261ca4047409b8abe2332047cd8b1dc5021e332875d129a000c27a860f22562a8203bc5710b4613bc2a785eb08c614dc0474037812a000453780290cca009c500875d129a24345d28bcd004a00dc6ae8571114a299201bc09514de29f4332860514021d744a6890d179a057c4a58bad12a624744d285ab1a1201e4532877b1f8100a604a8025000228040138b1f005225348688b8e8053021427a8027000229cc5e68cf713562bfc15c8d13005221f418583fb00061ca45524029804e00045398aff21a226ac5c7894d12962f3400182b91a2633dc55282e7126a1ca45d685a30036157c2f284fa804b02540008a01004e021453d8b1d166600945a08029006e1ca404a86650eba25344a9891d12962eb404b860518262c1c8c380771a160daa01bc095163a19943ae894d121a21f401487551e7a254c48e894b175a025c3028c13110e225c5838aad1a120d04039883d10de021c54a90d71d9e11f47258bc503de00da043c095163a19943ae894b175a18144a9891d1826025c5838d090682253401485110422249c27a82ff001a1a6403b84f31b360bda03bc4ef010d003604a8b1d18260e9442c8347118e2c948409187001a278a014c095163a19943ae894d0c0a34dc46a8aad059e2a541988f4503c23f543bd9080804b02540138b1d0cca0004500875d0c0a253443e890d14f626ec8128ac113f2177485c84870bee0e0c5a040018002009c0128319005219943e88077013602a42e28bc10a361ddc06a84290686222448c8bfb17fe07843788ea70f6a2a441c981ae8153000442f409b80ee00940008027063200a433287730eee2aa43e38a5a80ef0474000c025010a009c18c800100ee02660ca8349176a0304696871880ef1dcc1e287cd0052199403b89190132171428d842917fe1bc402386ab0e32443426b822b0d261d3204cc77301321ddc16340998eee1a543b9828080ef243400184d30eee2922000c095004a1f34000807715d206545da85c505221802000c095004a1dcc5928085004e0c64014866514be4094000891900ee2ba42e28bc10eee146c06a8aad085225848598a950de21d02000c09514be1dcc59289bb0052181433286950f3e177c27a890d10fa134c36b86bb1586392404c90c30a5e1f040008ae912f225ec4be8bc10eee0ffc1738467098203545568119016a02a204cc095164a26ec34a894b00861d5417485f706da207c2224029963225d45da80950ee62c5c58e8a5713ce24545dc8cf50eee2a92012c027010a00a40128a77012a13d42ef8a05138e1d744a6890d174a183c001829a804b026431f811114fa26fc04d86050cca026434c802505961f8c0148085017222248838aeb158a2f9c12e819505ba2ed404e8a971dc60da41c98aaf035e0c1406a81ef1ed6055c059806105d60984440887b122222544588c6f02cf13bc22c41118136199404c80250052009c0428b8f129a24345d2863f0cca18143dc8b8f129a24345e6815f12962eb44a9891d1826059c22486450b6204443d4416782820274532415f8d8a1e2c1388626828319945c7894b175a254c48e894d0f72041c1b98e0a820f2f343dc87330cca1814609871f0c8a1244727409b8052009c58f87b901362534014802714e600940428003013a2a92053cd1d0b16064c1c081f50e7102663f18085014e07ec04280a7004e00a404c87b9163e29f44df83c51486009416587e3017222245f3825d032a0b745da809d152e0da41c98aaf01da06bc18280d503de3dac0ab80b300c21de41968261098215a42b5830a8173000c557809d8fc60272053c029013202963dc9066813b097416e8f48813300a41e280850132199465a875d0ab226c44a640998052009c04284f5135629cc58b809b0132253204dc02700a102662ef90d10c1d0146868875c805302540128a7b166600a43db8a0500a2053404c8919124221f44478be704ba2ed454a836907260b3c0d782eb01aa02cc7b54099812a009c3db814d0c7e2c74302866501361bfc14f8ea5085207c404c8a9481370254042814d1586009c58e86650c0a2fe43db8a7b013a025430289bb11122f9c12e82dd176a2a541b48f4907260b3c0d78aad060a03540f78f6b01660bac43d8895013622c204ec095010a05345618027163a19943028bf90f6e29ec4dd887d112e2f9c12e82dd152a0da47a482cf05d22ab446a81b70137115467240998a3635942f98fc8810f025443e890d0c0a19944dd8347074a24cc23388d51e7a13040db83951711014604a8029140a1edc0138a7b004a02140288919123a25cc03b8ae903f6025444b8b3321022c743028be704ba))) (q (ReplayFast.packedGroup 6 0x6644ef860f12de246402c89cc805b00042538155005a003c00089cf0c7e272c1df8699033226dc1b780791ab227340de81d713c901e630282d100060dbc75f891912de35644b1895d1826025c0df81b7121e232444a8079100e059a016c00f0002273c4e58199136e055431f802d03ae04a64f283bf037a000c475804910c225bc2b587a90f4e2f7c01285b1052a0ff2016c0010332272c31f86c30d8a1a644e789cd0c0a00b43bd8037939e06644db834d13e20b44475896312ba06dc464889502cd00b64e589cd03321b0c36289b70ad600941df8605000624644b78c13012e124472783fc801f00044e78085001e00b40f489cb006e04a40fa40378ee628644f081990d2a157c4e5877308ee139c0cc8777069a0dbc3c88963121e189420180368023273c312840300220662016c001005a055203cc2d112be130422a886c805b00044f08199001e1a542af89cb010a1dcc50c876312c601e40168129838a0cda03cc9cd099200b6487877309ce18942018199139e11dc008c777069a0dbc01b400f800205540088001001e167c0fe89e10332093403c834d057e00b43be896e805b0004042819913c2129c0fe800f0b3e27544e78011049a01e41a6877b1432277c4e589b709ea1ea415087a50df204a44b1895d10fe22b40b189dd059e337c4648177074a13ac2768829082206dc01682e906ee28aa0b1c34d13aa066417f864d02c61ca42af8c16825307f42cf819913c201e4094834c849b272c0fac4c91399004600081550002003c4ea859f03fa129c4f089cf139606644db8085002201e41a6877b13be28640fa896312ba243c5d68e9500620a843d281b713ca1be47d189dd059e337c45883fd09d615ca0fac19902530afc1db407983fa129c4e78199000a07d4021cfa313b900460cc84f5139a004415f877b0bd20702008c9cf03320d3402186b90de601e2007c00102aa00044e5800f002201ce0e289e4802300044e5800f099227344f084a703fa01cc094834d0ef628644ef89cf03323e8c4ee82cf13ae1ca42af8cfd0a7e257c7ba89630df61be427884ef111225bc4878e21002206dc228862a82ef14cc1a7839f0f4d04a600089cf1396066400188891d7e258c43f8b9112b206c44f28fa3013f27741268ece80e7272c0cc81c50252279201dc00311120c843218ece802b0664001896f0f5200141c9801513b9003e28881fd0002129c4f089cb010a01cc4e6817709ce277c50c800f0002273c4e58199136e021404f896312ba243c4458bad00623a544e089e5036206dc7d189dd059e388445883ef0076168c29f84f105421be4008403b8a2213d433e803b04f5027e00083b70331003e0fe8001094e27844e789cb033226dc04284f5069a2844168836f1d7e35644b181b7121e23240fa89c1013e0fbc7d1800f108e462c4ee41778ef6000404289cb00e6273425389cf03320d34001888903ea1a0c7d18a0313ba0784767412985961a0c0944095812a05da140c0950bb109de04a859684eb02542ca4271812a0d12136c095084109ae04a90dc848b0254504423d812a2972116c095169902ae04a80aa844b02542ee4221812a420210ec095140907f604a8a0083ef025485541f5812a27e20f9c09521ad07c604a8fda83db02544f741e9812a27b20efc095137506be04a8b248343025454a4199812a27620b5c09514f5051e04a8ad6827b025458e4137812a2c1a09ac0951665044604a8ac2816f025457440b5812a2c4a054c09514bd026e04a8aac80e7025450084a713c2273c4ec864100e6139c4ef85e90a7e01e41e9408799f23d544b782971fd501e630282d100060dbc1908941123225bc6ac8c1313c6025c68481b7107101ce04a84a71402278427a86990ef6010e04a8605139e27644db834d05a2000c1b7891912de304c04b8d09074a01cc1fe882d10de010c3c58a111ab2258c4ae8815119222547f781371455010e1b782d10d8a0094689857112ba186c49b8895026e11ba012c6c5137100060008b0f000242bc04a8025000229c458987771546000c44490930b8a2f046b580d50d0a011c3a08393035e2a2a012c095004a00045898b15004e2c2c0218fb314862c341e290890f722e3c03c8cb5129a14f47a64043804e00045859089012a00045898b1514e22e3c4a68003016d00960008027161629c4844809516262c540128b8e805315e43f18324804b253400182ee800302540138001004a1a540148a41163a2bfc2af8773078a434465a4029812a00a45958095000200a44f6802516061a54332875d129a2f342af877720d100a604a80011c3202540148001004a0c643bb8a510ee6199404287bf078a2c04230836f006e100c4e0891512222ee44b28c4105d500de283850b0ab202cc1964029812a021427a8001004a1a5418c86650ee61d744a68027121a2e940148b0710fa253c3bb8aad006e04d42b0836d027a044c0a380b30a16142424d8596806f025404284f50002009434a83190cca1dcc3ae894d004e24345d280290c0a010c2748ae90eee2ab43e784ef09e21d545928b0712a624741ea823d152a0ecc0fe832722921052014cbcd078a33f43078b00804b02540008a01004e02140128029006e021c5848d730cca1d744a68003155e24345d2894b110e254c48e87fd013602a405a8a6101722a5c1d3877b189a) (q (ReplayFast.packedGroup 6 0x91450c89df139e11dc00786950f3e272c4db81990bbe00944f2826f0022275c4ee87c30cce25e44be842706de000c444891903a23f4c1a783970e0e0c140f784c0804b11dc0cc894106de109a008c001000a1dcc12289cb139e06644eb86670022258c75f84268023000400287731396273c1228a1908ee02144878010800b00940028001094e003c00089cb010a01cc0b380011f46277400787e30061009600280010499008e39785fa800b0004253800f139e272c04280050f6e087401b8023004a2754274802d069a010c4ee81670122065416e80451e92016c1648a9307ca455c1e683f709ae21143a686b71a3a286411c40459e3a065416e8f4900c203747f087de8087000425380050f6e087401b8023005a0d34007808500670e9c0ca82dd066605b2016c001004a275427485ad001e273c4e58199136e02140018889005a277423e80d501b20b7401889e5011a0244142854101ba15a42b5806104c20a1a018c001139e003c0228084805b00040cc89cf001e272c04280b113ca02340488a1913d2065416e8033066603340738fc71a3a01841e58016804b003c00089cf139606640e38025069a04a44f281bd005a2774167877b13be00c448a8bb903d20ba2016c3cd09960fdc00b82c31a0a082415a8441032209440694025801e071c2888001139e272c0cc89b700060dbc444802513ca06f44ac89d7110221ec48888951d2a39244ef802d13ba11f47678ce50142078c08b84791c5d00b62658ce30976005c2208de905860c6c10280d2804b00040cc89cf0006222400786831f46277423e8ecf01aa078428e827b1aca36b4627903c8047000425389cf139606644e6802313be00944f2803112162e346418c85085227745a5805913a9009600084a70046001410e800f010a00940168166804b000425380230bd2277c4e68005043a00dc007808502ce00040cc89cf00062464641896f11120b4428889cb0c0a003c4db89d703a210b45f389dd073233ec0ec820f0b62037a011c0011396273430284a7000a087401b8199001e273c042802513ca008c4ea84e9011a0efa011c7b700860d340538693029206342e383ab004617f2021c9e513962734302819905a20dbc0b4894113ba1adc26586930291009600089cd094e001410e800f010a010c04e80370002275427485ad0d32272c30289cf033226dc1a682d100060dbc8c288b111922464468890b12ba21ec44c8435172206fc0db80250ab21e442a6854b0d86044c08c857707e2085c143829f127a275a012c7b7001e3d4401240438ef60004042800f000a087416589cd094e00dc3db89cf139606641a6836f0086277416e8349141e2ed403c80951dda015c037407980020d340cc89cf000622244ee847d01aa0dbc042800f059627344e5819505ba0d246e98bb502ae02542e18d1d00dd010e5f3800e806f1edc00089cf1396066431f89df006e01e44f281bd008600c203cc001001e02144e78fa313ba0f4c022c2cf05960664001839911120c1418381e101aa09ec16e8a0f199a3daa021c91517722e441e940378c7e0004007807907a600b600089d5139e272c0cc800312320162012c0010332273c1a6836f05a2003c4e58085004a25044f2802d0da60c32012c001139618140cc89cf069a000c48c89d5086a218416889b7010a13d435b86c3005a27940de89591cae220443d8911112a22c45ee84eb09da009401b88b308f2104c0f28c74806f06644e7834d06de12741fe810f13f900964ac887b112a06f436186c5000621840128491050e21d479785e30306379a016c001139618140cc89cf000624644ea8435117a222416887b7001e26dc16589d7086225b437887a1209e133401689dd08fa036c06a8407186e011422b402d8596338c5b140058002129c01689d5006e055404284f50002273c4db800f0bbe272c0cc89df0c1e25bc27381151432010c2d684e91c8a398c15085e90df200141a6816113ca06f40188d591bda242c1bb82d305aa22b40cf84ce8087003c04284f50002273c4db85df139606644ef860f1232139c50c805900860f4a0b0c00f025302740424043939e0664168836f1d7e35644b1895d037a23244f285150085016616f89d6806f000401684a702aa00044ea800f139e00dc31f85ad00b20efc002c9cf03320dbc0028c2513ba01240b04059939606644db8243025100de34c800113aa273c4e58199139a181401b8059069a1ca42d684e902c615a43c48e0d12c611fc8304163800227544e589cf0d32273401b8059069a1ca42748199022a18144db816313ca06f426984a91ab2242c1bb8bad171a2384458830b1c8a16cc04b84670c9a10cc2da416380022754042800f1396273c34c89cd006e059c02cc199022a18144db82d100060dbc75f891912de35644b1895d086a025c0db890f1192225431284eb09da275c206841110d614a488940378002272c4e6869913aa066436286c30c7e1dec01b40238fc63c74164837f004500de27485ad0c0a273c0cc89b7069a00dc1688c350ad63a3437e8490805b0004253802d02aa021400089cf001e272c0cc84e700b2071c0b1834d038a27940de8d5903d30da414141c5810a003c000816302cf02741a641638002273c4e5819906de3afc6ac895d037a350402189e480f31f8c0fd808480b313d44e789b70bbe) (ReplayFast.packedGroup 6 0x3c745e8809585920da43f18195141e3db41f28a4906660e4c7718424811b1ee45c78cb517a2254c4a58373123a2eb488e84ae80ab00a4007805500f31f8c5cc84d70a76374a033c229000625345c7866b0cda00ec24440558052003c00287e300aa29f40b58a7314ca299c3dc866b0eba252c5d68b650a12141c10d898d182a1074093806909aa429202ac00f0fc600a40028067163e04d44df8aaf01da2b14001836f0cd6222448c853515b2086c4c6838b05ba14242238127002e2a5c02a875f016601a41468a61032e2c9c5b3860d0ef207441cb82e480cf00a4007800500ce026c0888079010f14d40a340798fc61424283821b131a305420e812700d206bc10d813d071601540d0812b0151019e00787e3005200143dc8067146a000c4a6896f032a2e3c2fe86630b3a00dc3d2812d0a6a3ec2033c7e3000a141c10d898d083a005c093806680d31b3438586b504a643da033c7e3001606542a980550ebe180c84782470e5a198c35a8079171d00a603389d70052001433d800f06ca01a41fc89d4809b1f8c0268f4904b9019e033800f0052001468c8069890215e400585091b8e1d7c0668cb080cf003c01480050cf60d9201ec67b03361b347f181da80531ca4014803d15b205cc253403d8052003c01e89d313ae12dc0cc89cf069a000c48c888905a22734002806913be021c2dd87e3032a32542fe89dd09622d9c7678067059227940f083492161021e2dd8399055901a62dd834d000a1b343f18199139e000c44482d1139a32544ee839916ce27943448e8306920252024c00312de22241688399064238846868686807b00a468c802916d200a402c8005001e18fc3f185bb00521ee4034809100f21d743318a35192a0654168800306de17f4444896f0ab215fc258861b059202cc08180d513920124374803d0e8d01e64a689531296000c48e8bad154a292421e8aa680d3003c00280690dd215fc0c9873880d30b2c0028689001e1f8c7418e9305662ed202cc1a7028d00fe336866b149500a600780290e5201641a68199139e129c4e689d713aa000c218891912de00fc4f2866f190602ea01fc7e30af200fc31f89dd041a277a02cc00f005205340078029014a003c01480690e523c3c039894d00062abc31f805880e71d743958a2d0a5e1f9a034c00f0af2001402ac68900aa086c747800b211e31ca02cc94d12a6000c48e8aa515322a7465583c1154d01563f1911704b900fe1658579066206543f1836119c60f9a01bc6cd0291003e01b898b006e01cc002800f0902278425385a3033207f402c805500d20d344ef803f1e9214fc7ba86f10df21bec4b787a913420e4c240867b1856463478a82cd04fe018403c81ad06ce0494090904880f30bfc2ba83ae80b327842d189cf03323e8c4ee918b059e0d3402c89d50ef6277c01f85d50a7d01ce01b8073094e003c0fe8079033227844e9856d0c7e00fc791896311161ca416589cf0332001433d834d11d606c4453809e80e700dc253800f03fa01cc03cc05507a501ce4e781991f4618fc4ee803f00e6167c07a4073800a120455a8585033219ec6158e7306b2005c091855714661ca428680b3142101662408f49156a0b2c33d8c2b0ef639cc23983cd002e1fd402c81850ba21c9c8ab405989022ad402d867b231a1dec65b89c2806f30e40fe803700aa001402c800e80d3066c4a38dc880b30244240867b168228a46158f4910160f3407287290a3a16640bc818906ce040c4a380cd170500de61c8005001e19ec2408ab51682202c1a4818f019a0394082400f801e00dc4c54053828e000c54d4037801e30e200ac4911c95003e00781fd000a273c00a8055094e0d343bd803f0bd20d344f081c10331005610889cd13c2129c4db819903fa186400a835100a627542cf877b13be00fc2f48ee50c1a25c44b7891b179a249c68988e911da00dc35782e710ce248c14b808717c210c433c4053802a0d444e689e1136e066427a85111c8627743bd82cf13be00fc2f4860d0a7e01644b8896f111623245e689271a2623a447680370d5e1ab4029886707ea0a5c42380a30611016629f860d059e3b1c6858e4b02ee0e7c1a0803712c6259443f88c9125613cc357829904ca0dd417440379a2623a401b401593c226841a68199000625bc4e6801513be17a467c83210345005634486cd0b220e3400a40118c7e2a9a007cda103fa004402a8069044a04dc09e80a900b219b44a9894b123a2eb4763877b035e3214007406994521dec0348aff150e2c04529875d12a6252c48e8bad087901a6514877b00b2252c5d68953123a23d429b8a23087a2aea02cc75d0a6e288c3368aba802323dc0088031860604da008cb41000a004402c8031083a3d240fe8349156a03340c780730a1201a458f8ac50ab21adc3358cb480e70d24066818f0a1201a439d85590b0a1adc1c98789196a257450d8a86806300c4002406f8b0a16040304059a1b207f4001894d0eba2a1c29b8ac51576010e01d8a80806f23b41434011800a163400840318d1200b64ca8e8a802307f40168025002100b6168836f16821354075838b0ab2332c059861a804b2a943358a98802307f43ae894d000628a2007ce4b19f20a744f14005800200143b989df001e1f344e589cf033200444e68777030e0d344f280731091004600080050ee6)))) (q (q (ReplayFast.packedGroup 6 0x1f3c016867b185622848a48e31002d00b6002800f00521e7c18c8c3f0f9e1ddc3b98a290006222448c894d005a23d45118d7b0c1a00fc3ae87bf047a2adc7958f1b17360c22016c2cb0d4e1ba488b89308053003c014802d015a019e0988333032a03048b5402d8052003c13987cf0766195c13785c501e500a600787730eee0c6434a82a300ce00a40cc89cd13aa11dc4ef84e7069a13a4306836f116225743c8855f005a2782033c005001e0ecc386867b151e3e347d390f1200a081c8654029801e00a4016c3b30f9e0b741158b628053003c011c2a31681003e00780231a3223ea012c7e3032a0ccc7e380250106024a012c67b07ee005c32d90f109ae081c21f874521e61ba405f8104801f00140078029004a008c01640558dd203ea026cd5f1cc62d4c54e402d808a00f41404023800a0094007802d00460132029d14d1701008e2e380810cf6062c07482c10a423ee407e80910352040c78a8ead02b2008c2fe404d800a19ec61583f7002e2064824918d1ce60a9c002867b009a1b6c20f8d96809b001433d84c70e91010e01687e30cf630ac00b88192092310c7398a211b2d00b63f1867b185600b41fb80170cb6002c158402d8fc619ec0c685c70bfa147478e813b02f63e42012c043005a27540d5802d004a003c0028045813a0114033402d801e010c4e689cf004a00a4002802d065e01344c0812e809b24644eb8e43009a27744f281eb0cde052a016c005001e0094029802c8087010c83380250052003c02a8043000a003c0128ac5005a34e2021c025001e010c0348d19000a0bec022c091031a1f8c01982dd12a20112034c0431a32010c012800f000a019e3f18033013a065416e80911e92011441a86dd05920adc00b4043804a00a4007804300ab0eac02985c7031a1f8c0748fd70bfa060426c814f04e9014e2e3818d0fc6056c2fe8e4722ad010e012800f000a010c088802d010d010e012800f000a1ee43f1819511060b0c41a88ff06d2301427e8663087100b625f802d1e3a0b243f181951eda20d41f280171aca0f22016c4bf0fc626342848017079a0b0c07f4025804a0d340cc89cf0006238c44482d1139a129c0168029001e00143f1818d13ae010c4ea85ad09d210c4293851713a603540ad80690596055c55a4043831a1f8c0cc800311120b444e684a70b8e010c7eb80e900f217f426c82cb02ae09d2021c5c7031a1f8c4e684a70996056c2fe89dd0b1635d42b3403b800625340218b8e804b00b4041800f000a1f8c0128b1f14fa2b1429a8ad90a5e0b7457585c701d2132c2a9800b0a422a5c02d8447182a2ad440e80e114c10096016800f004a29945b4816b14e606343f1800514ce19ac2978b8f14d6252c2e384cb110e056c2fe8a630b16239c55a8a44804b00b40078029000a009401d80590f72019c68c403b831a1f8c27a803b027a044429780b70b8e056c2fe858b1e3a0b2455a805306d2249428e4053822214bc05b8091014202a201dc0830f72000c4a68b8f0cc6014c0398a2d176a19ac01d8ce31501014e0c687e30b8e17f42ac88eb036204ea012ca3501361ee4552818d0fc600947888b8f0b8e25342fe8bcd0ab23c7404a878c805b014c1a68005001e00a44e789d70332000c444836f05a22734253802d13a6159429389d500f21a2402a407993ca02446ba8d8713b900b6002800f0052273c4eb81990006238c44482d1139a129c01689d50b5a13a4218851700f203542c581950dd201a434480c71ed61644061406993ca024408483331aea2772016c00f0fc6001401489cf13ae0664001896f12320dbc16889cd094e14440348559005a198c34489e5011a277c27385e90c1a3f2c0e88c830a8a1e4421687ab12c60e7446484f1047d02362c586e91e3a1f8c3858dbd09ae17b400b824b013d01a60cc836f05a22734284850704362634059841d088e049c1758069110221ec43f89df09ce17a449589630c1a1e4c0b74055806e277c27385e9039e18342a24053811a044429780b7010e0014007802900aa023409a816b00a63c74164858b0dd21edc09e802d0d12024405480a506d206546c383e503420ef485d863301c1029634480a909ea026c09a80a185a2077c6c381a111ce222443e88971b52284c1758ce5036604642428e08805b3c74164858b0dd200b2029c13d022219ac3ae852f016e2534050853500a5028609e81110cd61d744a5888712a6247404d858b1e3a1ba40508369014a1a2404880a911ce361c0d040a585921f8c01b842f033a07da050c58b0dd204f4088866b0eba252c5d6894d112e21f41688a13036204ec34480a90d221e9c3d4835d0de208842ce823b013f088c28d408d80aa15640078005013e262453e8a7314ca299c3dc866b196a1d7404686b7129629d444387e30e1614d429785b714d229ac5228f1d11ce36f453185ed1929027e02a8559001e001404f8b1f155e03b4562800306de19ac4448bd10a6a1edc2978ad9032a2bac78e800b059200b4344809114c2325c89c8a9701aa2d9c08183930a0a3e4431e402d9e3a00b484785910e9e349487e85ed2135027e02a8559001e00143dc809f1e220dbc4758d1917a206c42c586631705027e02a800f0f721564002809f05a20dbc475861b17a206c40598663027608a470780438cd6010a04fc7b90ab22a9454c8a350cd6) (q (ReplayFast.packedGroup 6 0x26a410e40278002012c005401b93520002008c01d02822a2c72f83990011003631f83c51486433c312900b16a5002e002851103fa003400f801b21863d044a68953129625544a7890d179a234c48e8bad0ff62e94013800b154a29fc5578a4915422a8c4e2871f190a282c68587590abe168c322813f02720042013cf4103fa430c4a6890d174a252c4438953123a2f340138029163e2a5c584840914c2267430282d7011e35745058c7b16ce0b9c25985a680533d040fe90c3129a24345d2894b110e2eb44a9891d00522c2c52a88e7151500a65e681fd0e6600a457f8a8d03ba023c6ae8d0905ae37742d481b880532f34399800f14a6239c544402780023d040fe90c3129a24345d2894b175a254c48e8aa514fe2abc5248aa11546282c6858ec70c8a15c45e88369201d007e0fe813d013604d405a8137034207cc332875d129a252c5d688870f4e3424004401b801a007c01290d1001707f43ae894b175a002c58a8afd15160e645e2400b83fa1d744a6890d174a252c4438bad12a624745e6800b06e20dcc0138b1f152e2c2430282d7011e006c05c88d506160c4426089390e05009e0fe814115fe168c0ee40258002033c74485850b022a7a00fc00503fa2a944c88a7f155e2a8455186050cca1d74047894d12a6252c4aa894f121a2f34469891d175a1fec0af8c131a1619142b88bd10ec6287c09f81390c7e168c008c0770c2d00360fe8011027a04d405a81370c0a19943ae8953129624745d68097002a04d404d875d12962eb46848953123a253449382ff04220034000875d12962eb409a863f178a0e4c20b40118022005600082af0bdd004600090d103fa1d744a6894b175a254c48e80111452002c1b48474802307f40088001121a2e945e6832b03fa368c23d863f078a290c00f878b16162c54586837306e2304c00a401f80022f3448681fd03f22c5c5938b0102be003a008c00106562a8c0fc8010801707f43ae8bd1129a254c4a5855f0ad624745d68aff13462c240838afc800b0b840004003a1221d72000c00502aa001442f80030016000400287d10b8a071c28d9189002e0aec69a4003800a000c08e401d873a393a001c003000a217a001c003063a007c000800b038e15f2001c005043a00945488b2d00520004013800b000640e41788195038e154c25f8091079a07fc02d824901020d9c00e8133015e301a001c00b000a2a4453b8001004e0d241d682f1032a154c00181ff057a2aa2014c00514ee144400585df00920f0a012c001004e0104002821d1c8640e2001c2cf00062512000c005023a001442f80050002002c10e80350b8a3c2c24b828e8003001453b8001004a00a43bb8b2c8053001458c8a77000209e427c894b175a254c48e802506a2296c21e8764800300140058a770002059442f4001801600140ca885f0002050c5964001800a002c00080290692065453b8b19005a154c848803b00be016c1628b8f15523d241ef894b07262eb482a86d5049d00b600282f080532afc5f38422804b2c645548a5b0cda01f2005c00516064424002c005003e002c01480b10fc60c740128195010a3f1c16e80910216039c06683f7002e018426b82c91b7a180c02b8f6c801700b4005800500ce007a016c02d000a007c00587730eee0c6434a804304f2066423b89cd13c2277c273834d0abe18341b782a30f22275401989628087001400f831d0f9e0ecc3bb82cb145e0f9c0f88153156900ce27488c8805b001400f800b0ee61ddc18c8695063a1f3c1d98033033227344f084e7069a272c2af836f0f22258c48784d3005a2792019c00b000a007c1d987cf0eee0c6418e8279005b0b2c51781f104d60b2c3e782a30262085484f85d68017002c02189d5000a0c7400f8029006600b404881ab0fc606547e382dd01ce042c00b80cd09ae448c3748554806700a40ca802d0fc6002c02189d5094e273c0cc8005003e0c7404289cb00660d34001891913ae024434982df01ce042c0a480cd1a39010e021800b1e1d010e014800504f200b63f182cb000a007c5da825d032a338c26b91230c06015c827402980162682007cbcd1aba34244d2400b800a007c18e8064800b003c18c80050f9e00a4016804313aa27744d0800b08ee01164e6877313be1a544eb823513ca1a2402340438086003c3e78005008a002e547818704b61b745ce870d21e219ec00580fc808b00b40228d18808f0b2c5da834909b61c62022c053008600140168029001e0c640228ee3145a002c60d82dd0456079c0ca80450ee6410c3e786950c1a00fc38c83e506d2445c0308f9104fa0f740238c7d0bda0ad4284875f03c202cc0cb82eb110221ec48e88871162192c41584e909e213bc259899b150a2a7421d899880a7010c002800f05961a243e7800b00fd010e5a0802d8052003c18c87730d2a1e7c0028777187e00b403c819913be139c1a689d306de15940418053001e0014038804280f3003c034807880a71f3c33d8a8f01160084450805280f330e4016c029001e1e7c18c8c3f0f9e1ddc3b98695000a01e401689e10332277c273834d0abe0dbc041867b1856228450391491f19020e0cc879112ba22544b2892b069a27744db89cd0c1a0324376847109e213bc2d384790482261c1b1402d80f200b40184079801e01a62e28d6b01ae220a016c005001e) (ReplayFast.packedGroup 6 0x8b43038c5b0712201c1dd8d09050e1e8c0b84025802a30e400082cb00061a0c19e896700023d6c61c87e3032a136407c8602802b00540098280802b000400a802712c6253c3ae80250465009e00080130b961d8a005c3c50e461d8c3c58145154e2a8c30388070015004e009802f004e3972017c773004e2854136875d1296221c5d68699005e0004013805f0d2e000c194831f019e358202fc013004e39743b9800300ca009c02f4065800245548ac811b1b461c5c23486b504ae17ba009c7730006009c032869700be0004194831f0a322f0c00980d30e2e4632032c003004e08043b9805f942a09b43ae894b110e2eb434c802f80061904596805f1551009e0178d190002009c017c0030ee618fc34c800d00ca1adc0388073046600443ae8cb5129615945d68887005d01ce0008d1d0e0a1a0c7398c2b196e463400b80c501dd01c600080650da23d6c68e800d00060ca461c87e30326326463883b10e6e1f92032c00d0ee6004431f80030ee60034032823300e21a643ae894b175a221c0178a35009205ca017c0030c822b6454d802f150501c6000800d06520c0461c40658d060b2c0eb8c2b078e1234166405f805e2a4202dcf25000100be16b802e80ab02ac3b140538b7e0002028c4b10b8209a2026c0010e1a0ca460187411ede05f48b388c08007000c00682f080973a2400040478002033c19f81950216012c04840439da2300c00080cf061e358201dc04b0001000e0068003006f00cc0348d188067003461c402986e61e42005c0051546057c1bc4003800604740018059000226a4000800300160bf40548029026a026c09e81fd026e168c01981a111ce327c4d64033800600a40058043042500a6001811d0006026c0058059000204f417e80a9026a00740d0812b0c7e06ba001c00300763d4a013c9a916810026101800080071ee40148009004e00cc01b80030f72252c5488bad07320cea01bc00900161c6c00040338012009c31f9091217e3f7c5c7402780121ee40198b411a32000400582fd00e6252c5d68047009a1bc40288193070e03442c58e970a1a106c013811f006e0a02028c0010fc61ba4028841d1eb60154030802705920724140405180021ba4854863d03aa3c74030850d09b201ec250846d0501011e00087e30652242463f86e9077210742c390a90a1a128403d84650c7a338c17983e307c206341ad4033801600240198d19007f00043f185790c7e011c374803f2152073420e89f71eb60b24145824700a2135c1ec801680a31f8c6de85430bf100fe023803f0dd20144013c001083a106c319802680a300042bc863d0a1a1fa403d84d908d618c2023c0010af2064c1c380d102ba143474b8588807f08dc000403380122d0200ec001065200ca004c00921220004004800b05fa00fc55d867714ad002628880290f722e3c4a58bad008e0074028805300122a42029c029171e252c5d6804700a2014c02bcbe700e9014e3dc80530726362c1cc90ff0b462a22029cbc516050146023803b005230e401a80498f722e3c4a58bad003a1444004852a808f2e3c4a587b90052144402385df005600ec292852a8013252c4438bad129a0e640048b52808f00ec61c404380020bf41948c7f07721ba402f841d215220342c8828108da21c43298ce3129100ee00f800a806731fc1dc8581073500a60068a34804f01ec845401f80020cfc648400d8d1e0002005c00d00160532006c00d0f72002c57590990002003410e8015935207f2007c9a91a31003600590af00161374005800d15d64264005800d15d6072c00d8b2c801b0034332875d129a24345d281410e3e252c5d68605179a057c4a9891d001e009a006cf110017002c02c800d001600463dc8f52801b0034014800b0a2204f404d8135016a007c0a381a10c0a19942ef82d70eba25344a588d509c600aa006c0290a2200342ef801516162c5455189a7151601444a6894b175a221c008802b87320b5c5d68887005626b200ac00d0bbe00a40058015163e2b644df8aaf152e1814332803305ae1d741e2894d165a23542718040802b002c00a8228805737745ef803a802b00342ef8029001614443028665171e25344a9894b121a24745d68887174a2ff46098043028200ac00a8c8709c900562ef8665171e25344868ba50e3e050400a8041078900ae541900705ae00aa021c00b1469010600085bb0fc6065419f810d0bf900ee71085ce805300a40068035023900a60068029006a2c3a014c00d00760004006832900520c0410e403b963200d60008329060100a60008329001a00a41808b2c80671814332875d129a24341ed8cb50aca0052016c6b7078a1c2c3a540298cca1d744a6890d174a00342ef871f005200041948301155100a60a08027817a0056332875d129a24343028bcd02be252c65a878b1e760dcc3b4840b050e0ce420c400d9872002e000800b001a26a408e400d8002002c01480271e821d744a68953129624343fe891d110e2e9400a800d163e2a5c5578b1514c2267416b860503d6282c5b380b9061231ec46a839709660fcc05185d3074a06d4208400d802a009c7a0875d129a24345d2894b110e2eb40058511001a00b40088a5712022a32016c00113522aa2006c94b175a25344868f410af2141c201800d12a624747a0863f1d01005601380148053))) (q (ReplayFast.packedGroup 6 0x27842af87cf139a1dcc4ef860d09ce1ddc151834d043200344e984e3009e1bb4464803912ba23bc494832700221e441b882271ad61ed400b86f104a90016001800511f6006c4d08005800201a40288055000600043bb834d0d2a00344e985650ee6139c4e689df0c1a0a8c27186ed12ba1e441b88219119223bc02789dd13961f3c4f080050072089c4f287b50cd21bc45e3400580060144000869513c2157c3bb82a304321f3c4e6877313be183427386ed12be257401c879106d23482000c00300aa0144253801d006a139c2f4853f13c227344ef860d0046002c4f2801f13a61594271802506a218644eb866f000227740f58bc7190a0b6416d89191242236c5e6892710ca1e4435786ad04ce116c22f8623000e0ffc281886b109a114c1318005043d00d63bd8025800600944ea801f0355009600180230016279400e801f069a129c4e68037006a277410c809103d6005600180510fc6274c2b284e3032a0054012859d0bfa3f5c26c8274806f000c4c5402580a201541cc87e30026065400480d501d23c04441888911160b0c46a83e906d2069200ec7290006010c4ea8023094e273400589e50c7e277c2f4860d003a274c270802503da00dc4ee821905e90096001804313aa00744e984e1139a18fc4ef84a70bd2139c1a6804113c200dc4ee8219073234c200ec003094e18fc2f48023001627941a689cd003a277410c839903d600943ee803f03d9009618e802480871ca400189cd0046002c4f284a7008607b44eb866f01220d3429289dd03d618fc4ef8c851242223c78080d50011010e3948003003e008c00589e5094e27341a6863f13be139c2f4804113c214944eb89dd0cde3d3a020c00300aa014430689d30ada3c8c613896512ba24ac5d686af1d8e09041ab849d093e257a00fc01f0047000c4e584a7139a010402187e30046016c4f28669009627542d6877b13be17a400189e50062004c0ca800107c627741c9900d1909012e001804b13a627344e580430046016c4f28669094e275c3bd89df09ce103c485801306022e3464289dc80b700c40a840238006012c4e982310006008c4f280410096274c271834d008627344e58605094e015c4ee821903d623544448f0101aa024400440238006012c4e980430462008c02b80288097006c021c051000601044e584a713c207f42af85a300ba1dec00181fd0082278425385a30086274c27181d306aa02b2021c0410086012c02d849b04ed01760018051094e277c2f48cb880831ca4001805d13a601644e689cb0c0a129c01d89dd0432017c4f2866903d601044ea84e111aa2464268864a8083000c4e689cb0cd2274c02089df09ce321448c890d0555017e011803b0052016201dc059006f00ec01b405d8036016600189e1001a000c12f4055800626da028c00303310136374805c8003038c000401980320002024ccf10001011e7ad800080872d0c000403b86520002019c3870001001600281c280630df40004023867a0002009c33f0001002e17e80008007000400580031f0a0bc2005c00b012200040018f8506fa30e468c81950fc6002441a80e91105002e00080031f0a0cfc1be89671871000e0018013006200ec0008013001608bc0114031800200c4001831d192100c60008003002600c40058033045e00ee01d8535009100ce61c8031808e004c005803102ea000a018c0430001004e018801305e100c6009800b013230e2005c0310016000c0198ff08093292c1918a808077365452640338066015c005885e806300c400582f0806300ec005838e804f00043f182cb0d062ed44b38f5b09b2340c07c83f702fe405a007c70b1a3a1d2a005c00f0222002c018800f800200cc013800e805f000416182c9005e12c40248eb3202d00de00089090fc606547e3802f0bfe15ec2588f5b01ed00be2de84bc804f000401987e300060c7401780271ba206543dc8091021203a444182c307d20f9c1b48f5b0726018c27e402f8066000c18e8027005300040ca8bb512ce00a40bf83bd1eb6136470184fc805300041e78966804f015c01940258002033c17c81d500de1422009cd9d0001002e00085351352051a001c003023a000c02c801b0062000e00182f1003e002a001c0010006002c33d802919e20094009802f0502000433d8053096233c4013402f805230e2012c001005619ec3e78a8f009a0092013c0271a3200ac33d85bb004200bc01b855701121ba201bc67b0c6e014c3f1805d0b820634028914500c100ae000867b1e5900a60008003001619ec02983350902024400a8060804b082c04088a1133e310a00ac58f0001004e33d8053033637dc0dd400b801a0bc40068037001500462b580288017004c1e28011043a285465a80150696004410e8013002a28543ae894d179a252c02a890d001634642ef821d165a1444015805715210056000801100260f1410e8a150b9632d2008c015002200540128d18809300043f1833f0032065416182c906c20f8c00b817b0b82040480b80cb16b5009e00083291212405c2e085bd17d90096009802504661d744a68bcd121a002c0018015004d00be3f180210986136424985ff031a38f2013c06d046602440138c390aca361c0248ad8804f156401383650b76166a013c3c50eba25345e6878b06e20dcc486872312962eb41388fe91dde) (q (ReplayFast.packedGroup 3 0xf8c4b382c30122375c441400f832a004c085806b0122220c5da83a900510026001800d13a6275c25b80510006002c122800100b2090c38286b70ef608641a680910ee6129c4ee8007001a002400a80e903c2220c6958661222a43ac12984d91ef5002e001800d13ae274c1aa84b6800f0144001800513aa01643f1803b139600340008013004e27944eb80910cea00bc00c80310066011c10c84d90af6405c2e0802d001e2864152400580b216ec3f18013032a3f5c2fe84d90962011c1648f6c8003000c000800700ce10ac0018005000e000403389dd001601144ea400b800201a4003c9a10006014402a80010d2a) (ReplayFast.packedGroup 2 0x400181548003000c00480590002001c015867b00a60034615805700d20084024800500160a0401883cd04b20494078804c8017016400380010ef600f2003c003000e00264ea800d0355001e00180510012002c00689d3000e1594271801300b21f8c0348195141a003c059850311ba258c3c883691eda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h44 h56 h58 h59 h76 h96 h100 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z3977,Z933,Z933⟩,(R (R Z1687 u105 105) u113 113),(R Z2486 u108 108)⟩,⟨⟨(R u71 Z311 71),Z3568,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),(R Z4065 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1914 6),Z2678⟩,⟨⟨(R u76 Z574 76),Z3762,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1327,Z4142,Z1327,Z1327⟩,(R u44 Z2132 44),(R Z2829 u56 56)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R u96 Z1510 96),Z2360,Z3158⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z3997,Z975,Z975⟩,(R Z1742 u100 100),Z2548⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1952,Z2706⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨Z1379,(R Z4158 u56 56),Z1379,Z1379⟩,(R (R Z2221 u108 108) u123 123),Z2854⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,Z2384,Z3220⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z4013,Z1022,Z1022⟩,Z1786,Z2594⟩,⟨⟨(R u76 Z450 76),Z3661,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1196,(R Z4110 u100 100),Z1196,Z1196⟩,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1414 96),Z2281,Z2903⟩,⟨⟨Z868,Z3938,Z868,Z868⟩,(R u96 Z1615 96),Z2412,(R (R Z3288 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3509,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z501 76),Z3716,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u57 Z2067 57),Z2794⟩,⟨⟨(R u7 Z697 7),Z3875,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),Z2333,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z898,Z3961,Z898,Z898⟩,(R u96 Z1635 96),(R u44 Z2436 44),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z3983,Z942,Z942⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3574,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3774,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R Z1346 u59 59),Z4146,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2835⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3907,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,(R u96 Z1520 96),Z2367,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,Z4001,Z984,Z984⟩,Z1746,(R Z2565 u58 58)⟩,⟨⟨Z391,Z3611,Z391,Z391⟩,⟨(R u71 Z1148 71),(R Z4086 u56 56),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨Z616,Z3805,Z616,Z616⟩,⟨(R u96 Z1402 96),(R Z4162 u56 56),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u44 Z2226 44),Z2888⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1562 96),Z2390,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3483,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R Z1796 u100 100),(R Z2616 u59 59)⟩,⟨⟨Z457,Z3675,Z457,Z457⟩,⟨(R u96 Z1204 96),Z4114,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u71 Z2004 71),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u76 Z1418 76) 96),Z2294,Z2908⟩,⟨⟨Z876,Z3946,Z876,Z876⟩,(R u96 Z1619 96),Z2416,Z3296⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3519,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),Z4052,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1881,Z2651⟩,⟨⟨(R u76 Z507 76),Z3732,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1291 u58 58),Z4130,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2076 57),Z2801⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2337,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z905,Z3965,Z905,Z905⟩,(R u96 Z1639 96),(R u44 Z2446 44),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3987,Z951,Z951⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3582,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4073 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1940 70),(R Z2696 u100 100)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,⟨Z1365,Z4150,Z1365,Z1365⟩,Z2170,Z2839⟩,⟨⟨(R u76 Z778 76),Z3911,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1532,Z2372,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4005,Z992,Z992⟩,Z1754,Z2580⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3627,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),(R Z4102 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u96 Z1406 96),Z4166,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u44 Z2234 44),Z2895⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,(R u96 Z1566 96),Z2398,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,(R u44 Z1813 44),Z2626⟩,⟨⟨Z466,Z3697,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2016,Z2782⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R Z2301 u61 61),(R u57 Z2926 57)⟩,⟨⟨Z884,Z3950,Z884,Z884⟩,(R u96 Z1623 96),Z2421,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3534,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4056,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1890,Z2661⟩,⟨⟨Z516,Z3739,Z516,Z516⟩,⟨Z1309,Z4134,Z1309,Z1309⟩,(R u57 Z2083 57),Z2806⟩,⟨⟨(R u71 Z720 71),Z3883,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2345,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z916,Z3969,Z916,Z916⟩,(R u1 Z1653 1),Z2470,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z3993,Z966,Z966⟩,Z1725,Z2541⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),(R Z4078 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,⟨(R Z1373 u123 123),(R Z4154 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2214,Z2845⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2380,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z4009,Z999,Z999⟩,Z1769,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨Z1164,(R Z4106 u100 100),Z1164,Z1164⟩,(R u71 Z1988 71),Z2758⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,(R u44 (R Z2245 u12 12) 44),Z2899⟩,⟨⟨Z856,Z3934,Z856,Z856⟩,Z1578,Z2407,Z3265⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2051,Z2790⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1442,Z2329,Z3052⟩,⟨⟨Z894,Z3957,Z894,Z894⟩,(R u96 Z1628 96),Z2432,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4060,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1903 u69 69),(R Z2673 u56 56)⟩,⟨⟨(R u76 Z555 76),Z3749,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4138,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2122,Z2820⟩,⟨⟨(R u71 Z727 71),Z3887,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),Z2356,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z926,Z3973,Z926,Z926⟩,Z1661,(R Z2482 u108 108),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3978,Z935,Z935⟩,Z1693,(R Z2487 u108 108)⟩,⟨⟨(R u71 Z312 71),Z3569,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3763,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1330,(R Z4143 u56 56),Z1330,Z1330⟩,(R Z2142 u58 58),(R Z2830 u56 56)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3899,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R u96 Z1511 96),Z2361,Z3172⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3403,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z3998,Z976,Z976⟩,(R Z1743 u100 100),Z2560⟩,⟨⟨(R u1 Z383 1),Z3603,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4083,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2707⟩,⟨⟨Z610,Z3794,Z610,Z610⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨(R u1 Z808 1),Z3923,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1555 u32 32),Z2385,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z4014,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,Z2601⟩,⟨⟨(R u76 Z451 76),Z3663,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u96 Z1198 96),(R Z4111 u100 100),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1415 76),Z2283,Z2904⟩,⟨⟨Z870,Z3939,Z870,Z870⟩,(R u96 Z1616 96),Z2413,(R (R Z3289 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3512,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4048,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨(R u76 Z503 76),Z3718,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1274,Z4127,Z1274,Z1274⟩,(R u57 Z2070 57),Z2796⟩,⟨⟨(R u7 Z700 7),Z3876,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),Z2334,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z900,Z3962,Z900,Z900⟩,(R u96 Z1636 96),(R u44 Z2440 44),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z3984,Z945,Z945⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3575,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,Z1926,Z2688⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3775,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z1347 u59 59),Z4147,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2836⟩,⟨⟨(R u76 Z772 76),Z3908,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u96 Z1522 96),Z2368,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4002,Z986,Z986⟩,Z1747,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),Z2719⟩,⟨⟨Z618,Z3806,Z618,Z618⟩,⟨Z1403,(R Z4163 u56 56),Z1403,Z1403⟩,(R u44 Z2228 44),Z2889⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1563 96),Z2392,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3486,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,(R Z4036 u100 100),Z1034,Z1034⟩,(R u44 Z1801 44),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z459 76),Z3677,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u96 Z1207 96),Z4115,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z2005,(R Z2779 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1419 96),(R Z2297 u61 61),Z2909⟩,⟨⟨Z878,Z3947,Z878,Z878⟩,(R u96 Z1620 96),Z2418,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z4053,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1883,Z2655⟩,⟨⟨(R u76 Z510 76),Z3733,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1292 u58 58),Z4131,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2078 57),Z2802⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2339,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z907,Z3966,Z907,Z907⟩,Z1640,Z2459,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z3988,Z953,Z953⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3585,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1941 70),(R Z2697 u100 100)⟩,⟨⟨Z590,Z3782,Z590,Z590⟩,⟨(R (R Z1370 u89 89) u123 123),Z4151,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u44 Z2177 44),Z2840⟩,⟨⟨(R u96 Z781 96),(R Z3915 u100 100),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1534,Z2374,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,Z4006,Z993,Z993⟩,Z1760,Z2583⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4103 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u96 (R u76 Z1407 76) 96),Z4167,(R u96 (R u76 Z1407 76) 96),(R u96 (R u76 Z1407 76) 96)⟩,(R u44 Z2235 44),Z2896⟩,⟨⟨Z847,(R Z3931 u56 56),Z847,Z847⟩,(R u96 Z1567 96),Z2399,Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4040,Z1043,Z1043⟩,(R u44 Z1814 44),Z2627⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,⟨(R u57 Z1225 57),(R Z4119 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z2034 u56 56),Z2783⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R Z2302 u61 61),(R u57 Z2927 57)⟩,⟨⟨Z886,Z3951,Z886,Z886⟩,(R u96 Z1624 96),Z2425,Z3301⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3545,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4057,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨Z519,Z3741,Z519,Z519⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,Z2086,Z2817⟩,⟨⟨(R u71 Z721 71),Z3884,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2346,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z919,Z3970,Z919,Z919⟩,(R u1 Z1655 1),Z2471,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z3994,Z972,Z972⟩,Z1727,Z2542⟩,⟨⟨(R u1 Z373 1),Z3594,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1949 70),Z2701⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4155,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2849⟩,⟨⟨(R u1 Z798 1),Z3919,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2381,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1770,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z443 u12 12),Z3645,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4107 u100 100),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u71 Z1991 71),Z2759⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1411 76),Z2276,Z2900⟩,⟨⟨Z858,Z3935,Z858,Z858⟩,Z1579,Z2409,Z3267⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),(R Z4044 u56 56),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z493,Z3708,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4123,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z2059 u100 100),Z2791⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1445,Z2330,Z3070⟩,⟨⟨Z895,Z3958,Z895,Z895⟩,(R u96 Z1629 96),Z2433,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3563,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4061,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,Z2674⟩,⟨⟨(R u76 Z558 76),Z3754,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4139,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2124,Z2821⟩,⟨⟨(R u71 Z729 71),Z3888,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1505 u32 32),Z2357,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z928,Z3974,Z928,Z928⟩,(R u65 Z1670 65),(R Z2483 u108 108),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z3981,Z937,Z937⟩,Z1694,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4067,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3771,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R Z1344 u59 59),Z4144,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2161,Z2833⟩,⟨⟨(R u96 Z768 96),Z3905,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1518 96),Z2362,Z3173⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3408,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z3999,Z977,Z977⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3606,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1962 7),Z2710⟩,⟨⟨Z612,Z3801,Z612,Z612⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,(R u44 Z2224 44),Z2858⟩,⟨⟨(R u1 Z811 1),Z3924,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1558 u32 32),Z2386,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨Z141,Z3479,Z141,Z141⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1794 u100 100),Z2607⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,⟨(R u96 Z1200 96),(R Z4112 u100 100),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2287,Z2906⟩,⟨⟨Z873,Z3940,Z873,Z873⟩,(R u96 Z1617 96),Z2414,(R (R Z3290 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3515,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4049,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1879,Z2649⟩,⟨⟨(R u76 Z504 76),Z3719,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1280,(R Z4128 u56 56),Z1280,Z1280⟩,(R u57 Z2072 57),Z2797⟩,⟨⟨(R u7 Z701 7),Z3877,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),Z2335,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z902,Z3963,Z902,Z902⟩,(R u96 Z1637 96),(R u44 Z2441 44),Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,Z3985,Z947,Z947⟩,Z1705,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3577,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,⟨(R Z1348 u59 59),Z4148,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R (R Z2168 u105 105) u122 122),Z2837⟩,⟨⟨(R u96 Z775 96),Z3909,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1523 96),Z2369,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4003,Z987,Z987⟩,Z1749,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨Z619,Z3808,Z619,Z619⟩,⟨(R u76 Z1404 76),(R Z4164 u56 56),(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u44 Z2229 44),Z2891⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1564 96),Z2394,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4037,Z1037,Z1037⟩,Z1803,(R Z2619 u59 59)⟩,⟨⟨(R u76 Z460 76),Z3686,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1212,Z4116,Z1212,Z1212⟩,Z2011,Z2780⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u76 Z1420 76) 96),(R Z2299 u61 61),Z2910⟩,⟨⟨Z880,Z3948,Z880,Z880⟩,(R u96 Z1621 96),Z2419,Z3298⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3522,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1071 6),Z4054,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1884,Z2656⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2080 57),Z2803⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2341,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z911,Z3967,Z911,Z911⟩,(R u1 Z1647 1),Z2463,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z955,(R Z3991 u100 100),Z955,Z955⟩,Z1717,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4075,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1944 70),(R Z2698 u100 100)⟩,⟨⟨Z592,Z3783,Z592,Z592⟩,⟨(R (R Z1371 u89 89) u123 123),Z4152,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2183,Z2841⟩,⟨⟨(R u96 (R u76 Z784 76) 96),(R Z3916 u100 100),(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,Z1545,Z2377,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z996,(R Z4007 u56 56),Z996,Z996⟩,Z1763,Z2586⟩,⟨⟨Z427,Z3635,Z427,Z427⟩,⟨Z1158,(R Z4104 u100 100),Z1158,Z1158⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨Z633,Z3820,Z633,Z633⟩,(R u96 Z1408 96),(R u44 Z2237 44),Z2897⟩,⟨⟨Z849,(R Z3932 u56 56),Z849,Z849⟩,(R u96 Z1569 96),Z2401,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,(R u44 Z1819 44),Z2630⟩,⟨⟨Z474,Z3703,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2040,Z2785⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u125 Z2305 125),(R u57 Z2928 57)⟩,⟨⟨Z889,(R Z3955 u100 100),Z889,Z889⟩,(R u96 Z1625 96),Z2427,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3546,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4058,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨Z526,Z3742,Z526,Z526⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4136 u56 56),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2117,Z2818⟩,⟨⟨(R u71 Z723 71),Z3885,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2348,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z921,(R Z3971 u56 56),Z921,Z921⟩,(R u1 Z1658 1),Z2476,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z3995,Z973,Z973⟩,Z1736,Z2545⟩,⟨⟨(R u1 Z376 1),Z3595,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2850⟩,⟨⟨(R u1 Z802 1),Z3920,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2382,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z4011,Z1013,Z1013⟩,Z1783,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z447 u12 12),Z3653,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u96 Z1191 96),(R Z4108 u100 100),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u71 Z1993 71),Z2760⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1412 96),Z2278,Z2901⟩,⟨⟨Z860,Z3936,Z860,Z860⟩,Z1586,Z2410,Z3270⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3506,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z4045,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1866,(R Z2643 u113 113)⟩,⟨⟨(R Z495 u12 12),Z3710,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1234 57),Z4124,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z2060 u100 100),Z2792⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,(R Z1450 u61 61),Z2331,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z896,Z3959,Z896,Z896⟩,(R u96 Z1632 96),Z2434,Z3307⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3564,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4062,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1909 6),Z2675⟩,⟨⟨(R u76 Z564 76),Z3756,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1321 u122 122),Z4140,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2126,Z2823⟩,⟨⟨(R u71 Z730 71),Z3889,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1508 96),Z2358,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z929,Z3975,Z929,Z929⟩,(R u65 Z1673 65),(R Z2484 u108 108),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z3982,Z939,Z939⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3572,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3773,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R Z1345 u59 59),Z4145,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2834⟩,⟨⟨Z769,Z3906,Z769,Z769⟩,(R u96 Z1519 96),Z2366,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3410,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z4000,Z978,Z978⟩,(R Z1745 u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4085,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2712⟩,⟨⟨Z613,Z3803,Z613,Z613⟩,⟨(R (R Z1400 u12 12) u32 32),Z4161,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u44 Z2225 44),Z2887⟩,⟨⟨Z814,Z3925,Z814,Z814⟩,(R u96 Z1561 96),Z2388,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3481,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1031,Z4033,Z1031,Z1031⟩,(R Z1795 u100 100),(R Z2615 u59 59)⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,(R u71 Z2003 71),(R Z2776 u56 56)⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,(R u76 Z1417 76),Z2289,Z2907⟩,⟨⟨Z875,Z3945,Z875,Z875⟩,(R u96 Z1618 96),Z2415,Z3295⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),(R Z4051 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1880,Z2650⟩,⟨⟨(R u76 Z506 76),Z3722,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1283,Z4129,Z1283,Z1283⟩,(R u57 Z2074 57),Z2800⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),Z2336,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z903,Z3964,Z903,Z903⟩,(R u96 Z1638 96),Z2443,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z3986,Z950,Z950⟩,Z1707,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3579,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1938 70),(R Z2694 u100 100)⟩,⟨⟨Z583,Z3778,Z583,Z583⟩,⟨Z1356,(R Z4149 u56 56),Z1356,Z1356⟩,(R (R Z2169 u108 108) u122 122),Z2838⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3910,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,Z1525,Z2371,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4004,Z990,Z990⟩,Z1752,Z2579⟩,⟨⟨(R u65 Z405 65),Z3625,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,⟨Z1405,Z4165,Z1405,Z1405⟩,(R u44 Z2231 44),Z2893⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3929,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1565 96),Z2396,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4038,Z1039,Z1039⟩,(R u44 Z1808 44),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z463 76),Z3689,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1220 57),Z4117,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2013,Z2781⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u76 Z1421 76),(R Z2300 u61 61),Z2911⟩,⟨⟨Z882,Z3949,Z882,Z882⟩,(R u96 Z1622 96),Z2420,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4055,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1886,Z2657⟩,⟨⟨Z513,Z3737,Z513,Z513⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u71 Z717 71),Z3882,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2343,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z913,Z3968,Z913,Z913⟩,(R u1 Z1649 1),Z2464,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z3992 u100 100),Z960,Z960⟩,Z1724,Z2511⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4076,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1946 70),(R Z2699 u100 100)⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,⟨(R (R Z1372 u89 89) u123 123),Z4153,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z2196 u59 59),Z2844⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,Z1546,Z2379,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,(R Z4008 u56 56),Z998,Z998⟩,Z1768,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨Z1163,(R Z4105 u100 100),Z1163,Z1163⟩,Z1979,Z2753⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u76 Z1409 76),(R u44 Z2240 44),Z2898⟩,⟨⟨Z854,Z3933,Z854,Z854⟩,(R u96 Z1570 96),Z2404,Z3264⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1822,Z2639⟩,⟨⟨Z486,Z3706,Z486,Z486⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2045,Z2786⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,(R Z2324 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z892,(R Z3956 u100 100),Z892,Z892⟩,(R u96 Z1627 96),Z2430,Z3304⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3547,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,(R Z4059 u56 56),Z1079,Z1079⟩,(R Z1902 u69 69),Z2667⟩,⟨⟨(R u76 Z554 76),Z3746,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4137,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u44 Z2121 44),Z2819⟩,⟨⟨(R u71 Z726 71),Z3886,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2351,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z924,(R Z3972 u56 56),Z924,Z924⟩,(R u1 Z1659 1),Z2477,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z3996,Z974,Z974⟩,(R Z1741 u100 100),Z2547⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨Z607,Z3791,Z607,Z607⟩,⟨Z1377,Z4157,Z1377,Z1377⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2853⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,Z2383,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3454,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z4012,Z1019,Z1019⟩,Z1784,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z448 76),Z3656,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u96 Z1194 96),(R (R Z4109 u56 56) u100 100),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u71 Z1994 71),Z2761⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 (R u76 Z1413 76) 96),Z2280,Z2902⟩,⟨⟨Z863,Z3937,Z863,Z863⟩,(R u96 Z1614 96),Z2411,Z3276⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z4046,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1869,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z496 u12 12),Z3713,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1235 57),Z4125,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z2063 u100 100),Z2793⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,(R Z1451 u61 61),Z2332,Z3096⟩,⟨⟨Z897,Z3960,Z897,Z897⟩,(R u96 Z1634 96),Z2435,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3566,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨(R u76 Z565 76),Z3757,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1322,Z4141,Z1322,Z1322⟩,(R u44 Z2130 44),Z2824⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1509 96),Z2359,(R u125 Z3155 125)⟩,⟨⟨Z931,Z3976,Z931,Z931⟩,(R u65 Z1679 65),Z2485,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
