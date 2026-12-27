import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7986798679) (lf 155653) (lf 155653)) (node (lf 15637733541) (lf 126455917625396) (lf 15637733541) (lf 15637733541)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 1695919) (lf 4686022498755334094910) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 3246771085906328846344) (lf 3309935) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 105015777091763) (lf 15906480331) (lf 1908965)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 4353854988144777674774) (lf 16040911023))) (node (node (node (lf 303109) (lf 70926621024345) (lf 303109) (lf 303109)) (node (lf 1044936280432230536) (lf 139650191573046) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 4722659249834531618848) (lf 12913148743045081579550)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 1581233) (lf 138555109113976) (lf 1581233) (lf 1581233)) (lf 1646665) (lf 4280131069392286416932)) (node (node (lf 7969714099905612644488) (lf 12080021509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 13893198023) (lf 131407411962059)) (node (node (lf 10805813401) (lf 12214255633) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 1777753) (lf 16040730801))) (node (node (node (lf 9739988966106397196292) (lf 8523849851) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 125357211287616) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 810731505810817156) (lf 3293455) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282388643) (lf 128107132035269) (lf 4353927054535982596166)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 12416639129) (lf 1728595) (lf 13429788191944442740780)) (node (node (lf 55528894341157) (lf 15435874321) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 119311441666201) (lf 974931))) (node (node (node (lf 1417373) (lf 4722929499901061333052) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 14630469716) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 122060287901856)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (lf 4279914870218672078868) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 12684894365) (lf 12080021511) (lf 12684894365) (lf 12684894365)) (lf 4501284810151336230954) (lf 48933972369429) (lf 139104127590573)) (node (node (lf 10846928735012479320070) (lf 117657945423896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216705567) (lf 121510733373595) (lf 8121131093)))) (node (node (node (node (lf 1335429) (lf 16712130791) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 139650057355316) (lf 12416508041) (lf 12416508041)) (lf 9371810785588751548590) (lf 139103053766813)) (node (node (lf 401425) (lf 140204243271902) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 15772442787)) (node (node (lf 3246879176145877762056) (lf 3219847) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015642841239) (lf 14832738501) (lf 16712016073)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 122610110881943) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 4722911483303528431672) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389089) (lf 14967070879)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 3837319124235667931144) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 12482723845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 12885426193) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 66526426882121) (lf 130857723298000))) (node (node (node (lf 237585) (lf 8523833451) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 14967087265)) (node (node (lf 30238247673875) (lf 3227927) (lf 30238247673875) (lf 30238247673875)) (lf 6863008549520194945170) (lf 128107668971721) (lf 128108608643271)) (node (node (lf 837756402579759250) (lf 15704342533) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 5704933395) (lf 15906726061)) (node (node (lf 15369281699) (lf 16643981329) (lf 15369281699) (lf 15369281699)) (lf 9298010295745849426076) (lf 16711884953) (lf 811059))) (node (node (node (lf 253969) (lf 16980476124) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 16643981396) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 118208171532435) (lf 3211577) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 129206509461699) (lf 15638257893)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 105016045559987) (lf 51132995510293) (lf 61030076833871)) (node (node (lf 15503515811) (lf 128653061865496) (lf 15503515811) (lf 15503515811)) (lf 106115691405487) (lf 999920078253801626) (lf 8389566517)))) (node (node (node (node (lf 1597575) (lf 17114783959) (lf 1597575) (lf 1597575)) (node (lf 15637815461) (lf 12214501430) (lf 15637815461) (lf 15637815461)) (lf 9371806279240076607646) (lf 1826911)) (node (node (lf 1450129) (lf 1148553160883421374) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 139653278580836) (lf 106114751783085) (lf 106114751783085)) (lf 118211393151171) (lf 59930430971973)) (node (node (lf 101715631349911) (lf 1089543) (lf 101715631349911) (lf 101715631349911)) (lf 9076653869361651925158) (lf 1695823) (lf 1925227)) (node (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 135804653068487) (lf 140203773452495))) (node (node (node (lf 188423) (lf 136905775456473) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 17114587343)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 119310502125765) (lf 1044961022799544484)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 11511308769138242404376) (lf 1513254010252525584) (lf 68726792478821)) (node (node (lf 11476967587) (lf 688145) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 48933972287513) (lf 130857454665904))) (node (node (node (lf 368669) (lf 8255266875) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 119860189937736) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 14832836817)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 8560262138234951729288) (lf 135805189808295)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 6107586627) (lf 139104127639757)) (node (node (lf 12148121765) (lf 17046683665) (lf 12148121765) (lf 12148121765)) (lf 35738356244511) (lf 52233044189267) (lf 2023635))) (node (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 4228128799) (lf 13422362631) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 4280040988602572242964) (lf 69826438291503)) (node (node (lf 100617059360931) (lf 100067638165556) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 51133398294605) (lf 2023543)))) (node (node (node (node (lf 873787397950718084) (lf 16577650871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099600830600) (lf 126456051843126) (lf 828759099600830600) (lf 828759099600830600)) (lf 2398355985748246003744) (lf 69825364451407)) (node (node (lf 10134659219) (lf 70926889590849) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 139653412798566) (lf 12953460911) (lf 12953460911)) (lf 7896134315035445444742) (lf 4280131071041755430980)) (node (node (lf 119307817394325) (lf 1089553) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 14027448523) (lf 61030076604459)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 9076798002144061571222) (lf 16040960209))) (node (node (node (lf 1237127) (lf 136905708339384) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 109964048269376) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305052832) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3162383) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 114912455614601) (lf 61029942616135)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297269) (lf 14027432137) (lf 68726792478765)) (node (node (lf 15235113123) (lf 14630469649) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 14564384969) (lf 958563))) (node (node (node (lf 1679505) (lf 70926889492573) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 122060556402896)) (node (node (lf 84023517546408279781031942) (lf 3195173) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2213861519564692815892) (lf 58829979607107) (lf 9076843046387410583718)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 14430134419) (lf 15906676909)) (node (node (lf 8412526040113556504708) (lf 102264782405656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 4501419935184131276826) (lf 1728691))) (node (node (node (lf 1433735) (lf 70927023595583) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 4353710855362368126998) (lf 7315497029) (lf 16712016103)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 52232775721043) (lf 16040943823)) (node (node (lf 8486322024707295297670) (lf 12080283700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 68725718605853) (lf 8121147447))))) (node (node (node (node (node (lf 286739) (lf 7986798647) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 128654940913716) (lf 12416589991) (lf 12416589991)) (lf 140200551833775) (lf 16980353243)) (node (node (lf 927837191354318982) (lf 140204310388959) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 3246879176145877778452) (lf 3342703) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091751) (lf 14027432133) (lf 136904835899593)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 4353854987594686316566) (lf 17114718415))) (node (node (node (lf 565253) (lf 70926621024313) (lf 565253) (lf 565253)) (node (lf 1044936280432214152) (lf 105565599039546) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115691421881) (lf 14967070935)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (lf 57729259987013) (lf 4280131071041755185188)) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 14966972619) (lf 131407411765419)) (node (node (lf 12953329821) (lf 12215001142) (lf 12953329821) (lf 12953329821)) (lf 68723570810909) (lf 48934106603593) (lf 15906709713))) (node (node (node (lf 9740205138888510980100) (lf 8389615723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981860438178) (lf 126456722931776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 9371950412022486253726)) (node (node (lf 810733704834072708) (lf 3326223) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282388627) (lf 114912455598217) (lf 4353927054535982596134)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 16711622839) (lf 5839167571) (lf 15906726117)) (node (node (lf 10773348923200854310916) (lf 15436226662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100905971869) (lf 136903762043033) (lf 974899))) (node (node (node (lf 1679517) (lf 4722929499901061201980) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 15301640276) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 120960776274080)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (lf 4279914871868140847124) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 14832378013) (lf 12080701492) (lf 14832378013) (lf 14832378013)) (lf 4501284810151336230938) (lf 51133264076869) (lf 9298226494919463764140)) (node (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823216672815) (lf 122610245066955) (lf 8121131061)))) (node (node (node (node (lf 1597573) (lf 16712130775) (lf 1597573) (lf 1597573)) (node (lf 15637880999) (lf 102266795671606) (lf 15637880999) (lf 15637880999)) (lf 9371810785588751548574) (lf 16980353229)) (node (node (lf 663569) (lf 140204243271870) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 128658162139236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 8634112179769926238370)) (node (node (lf 88520954929301) (lf 3178881) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 15906480325) (lf 2040041)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 119311441649815) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 4464643554372395663416) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 14967038159)) (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 3837319128084159971336) (lf 130307497435301)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 12886089792) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 48934106505241) (lf 130857723297968))) (node (node (node (lf 368657) (lf 8523833435) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 14967054545)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 8560262142083443769540) (lf 131407143526599)) (node (node (lf 981871590655615122) (lf 15704563818) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 6107619411) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 136903761928345) (lf 679987))) (node (node (node (lf 385041) (lf 16980476092) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 16912449620) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571348) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 4280059004650550607940) (lf 69826438324303)) (node (node (lf 12282355879) (lf 136349643374616) (lf 12282355879) (lf 12282355879)) (lf 106115691405471) (lf 990912328639266970) (lf 7852564565)))) (node (node (node (node (lf 1335443) (lf 17114783927) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 117659958689846) (lf 15637880997) (lf 15637880997)) (lf 1581121) (lf 52232909938767)) (node (node (lf 1712273) (lf 70927023841401) (lf 1712273) (lf 1712273)) (node (lf 11879702701) (lf 128658296356966) (lf 11879702701) (lf 11879702701)) (lf 127007486173379) (lf 59930430971941)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651925142) (lf 5436465223) (lf 61030211084387)) (node (node (lf 10625473221738958618640) (lf 16912539772) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 319495) (lf 136905775325369) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 17114587295)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 128106595147973) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 13422862408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719541) (lf 14027448521) (lf 59930565189709)) (node (node (lf 15235063971) (lf 1187924) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 66526426865689) (lf 129757943038128))) (node (node (node (lf 9887797121271134814212) (lf 8255135803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 14832836769)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 4093911069) (lf 16912523388) (lf 4093911069) (lf 4093911069)) (lf 12953526425) (lf 6107586579) (lf 139104127639725)) (node (node (lf 15369347237) (lf 17046839422) (lf 15369347237) (lf 15369347237)) (lf 69823350956091) (lf 4501428942933745877066) (lf 2023603))) (node (node (node (lf 1433745) (lf 139104060407996) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 1026932878649892996) (lf 6913024035)) (node (node (lf 7896026202252887867526) (lf 3178841) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 1053962173398221003) (lf 15638257865)) (node (node (lf 6375612447) (lf 13422878792) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 4280059003001081724948) (lf 13503516619794991923246)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 68725718605909) (lf 8523817079)))) (node (node (node (node (lf 1089541) (lf 9372063017957162926262) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 128655075131446) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 4722659250934311747632) (lf 69825364451359)) (node (node (lf 10403094675) (lf 1729453183866994752) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 136355146301546) (lf 12953460909) (lf 12953460909)) (lf 8486430125394151096454) (lf 4280131071041755430948)) (node (node (lf 101715631349897) (lf 1187973) (lf 101715631349897) (lf 101715631349897)) (lf 1515577) (lf 14027448519) (lf 131407546245323)) (node (node (lf 10805829785) (lf 10201735192) (lf 10805829785) (lf 10805829785)) (lf 68723839311925) (lf 9076770979996205891734) (lf 16040960177))) (node (node (node (lf 1368199) (lf 136905708208312) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 12885590080) (lf 129204361715875) (lf 129204361715875)) (lf 869299194036617376) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 128107668906183) (lf 61029942616103)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 14027432137) (lf 68726792429645)) (node (node (lf 8338730055520019054755) (lf 14630920282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 16711885015) (lf 958547))) (node (node (node (lf 1286277) (lf 70926889492541) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 999920078052524192)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (lf 4279914871868140961828) (lf 12175328513094859710530) (lf 9076870068535266164902)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433594008) (lf 14698569923) (lf 16980484301)) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 4501428942383386017818) (lf 135255098540210))) (node (node (node (lf 1695879) (lf 4722938507100450308190) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 15772459235)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (lf 4353683833214512447510) (lf 14027432139) (lf 15638257865)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 4353854988144777773126) (lf 16040943791)) (node (node (lf 11879637157) (lf 117659824472116) (lf 11879637157) (lf 11879637157)) (lf 105015911309471) (lf 68725718556749) (lf 8523800679))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 7986667575) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879637129) (lf 136351522422836) (lf 11879637129) (lf 11879637129)) (lf 140200551833759) (lf 14832853149)) (node (node (lf 139273) (lf 140204310257855) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 15504007331)) (node (node (lf 3246879172297385738248) (lf 3252619) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091735) (lf 14832771277) (lf 16712016101)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 119311441748167) (lf 17114718383))) (node (node (node (lf 1122437) (lf 4722911483303528562776) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 14967070927)) (node (node (lf 14161207443) (lf 3227907) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (lf 3837319128084159971396) (lf 128108474425541)) (node (node (lf 7969822186296669536392) (lf 12214255621) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 12953329817) (lf 12482723857) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 66526426882133) (lf 15906513073))) (node (node (node (lf 13490135177) (lf 8389615707) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (lf 14161584323) (lf 14967087321)) (node (node (lf 810733705035423876) (lf 3162391) (lf 810733705035423876) (lf 810733705035423876)) (lf 12550824099) (lf 128107668906181) (lf 4353900032388126785574)) (node (node (lf 120409073901723) (lf 15435874309) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 6107603027) (lf 16980484331)) (node (node (lf 11611185315) (lf 15704342545) (lf 11611185315) (lf 11611185315)) (lf 7084401006900703232156) (lf 16711885001) (lf 1007715))) (node (node (node (lf 1679533) (lf 4612235521360850026556) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 15435874388) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 1859683)) (node (node (lf 118209782161559) (lf 3178801) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447603) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 12684861589) (lf 12214255623) (lf 12684861589) (lf 12684861589)) (lf 4501275802401721630746) (lf 51133264076821) (lf 1957999)) (node (node (lf 11745419427) (lf 125354526933016) (lf 11745419427) (lf 11745419427)) (lf 69823216672799) (lf 999920078253867210) (lf 8389566565)))) (node (node (node (node (lf 1204359) (lf 16712130743) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 105565330604086) (lf 12416589989) (lf 12416589989)) (lf 9371810785588751483038) (lf 16980353181)) (node (node (lf 1187977) (lf 140204243140798) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 1876069)) (node (node (lf 84122774184073) (lf 57349) (lf 84122774184073) (lf 84122774184073)) (lf 135801968320663) (lf 15906611405) (lf 1908937)) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 122609976631495) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 4722911483302723125304) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 125356808634426) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 17114587351)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 3837319128084159954952) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 12885426181) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 3422871587) (lf 13422362641) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 66526426882073) (lf 1071986469257216176))) (node (node (node (lf 630801) (lf 8523833403) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 13422461000) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 14967054497)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (lf 31339638579237) (lf 7969930299079227113608) (lf 135805726941351)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 5839151171) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 16912449553) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1117012018962432152) (lf 4501537042519412064306))) (node (node (node (lf 647185) (lf 16980345020) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 17046683732) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 6778806307)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 1302559) (lf 12885426183) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 3394597273064513765396) (lf 69826438324271)) (node (node (lf 15503581351) (lf 138548666662936) (lf 15503581351) (lf 15503581351)) (lf 140200686117051) (lf 999919527894007962) (lf 7852564533)))) (node (node (node (node (lf 1597587) (lf 16577781975) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 119858981978166) (lf 12416589961) (lf 12416589961)) (lf 35738356260897) (lf 69825364451415)) (node (node (lf 1543675923) (lf 70927023841345) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 136354877866086) (lf 12953460911) (lf 12953460911)) (lf 127008023044291) (lf 57731139018789)) (node (node (lf 119307280507017) (lf 139269) (lf 119307280507017) (lf 119307280507017)) (lf 9076626847213796245654) (lf 6375989319) (lf 61030211084363)) (node (node (lf 10625612834976808796176) (lf 17046683655) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860061) (lf 9076798002144061571270) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 138550948364346) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305118384) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3244301) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 87421711769747) (lf 688133) (lf 87421711769747) (lf 87421711769747)) (lf 12416639157) (lf 14027448521) (lf 59930565189677)) (node (node (lf 11476983971) (lf 14362001425) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 66526426767385) (lf 974965))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 14832771233)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140480991253) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 16711688377) (lf 14698602707) (lf 16980484325)) (node (node (lf 15369412773) (lf 98966247473176) (lf 15369412773) (lf 15369412773)) (lf 69823350956087) (lf 4501428942933745877018) (lf 1859795))) (node (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 7181459523)) (node (node (lf 7896026205551489900678) (lf 3277145) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772698647) (lf 1679437) (lf 1908967)) (node (node (lf 2080595991) (lf 688135) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 4280059004650550493204) (lf 16040943847)) (node (node (lf 127005875298467) (lf 105565196386356) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 51133398294557) (lf 8121147495)))) (node (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 1044931881714614408) (lf 136351656640566) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 4722659250934311747616) (lf 69825364418639)) (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 1450157) (lf 138554169589866) (lf 1450157) (lf 1450157)) (lf 8486466157489772093574) (lf 3984965149814424109092)) (node (node (lf 119309428072601) (lf 10200743941) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558581) (lf 14966989007) (lf 131407546245291)) (node (node (lf 12953329823) (lf 12080021521) (lf 12953329823) (lf 12953329823)) (lf 68723839311917) (lf 9076798002144061472918) (lf 16040927441))) (node (node (node (lf 1630343) (lf 1121531562716496056) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 117660629778496) (lf 129205167055019) (lf 129205167055019)) (lf 869298094524989600) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3244303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 119310502125705) (lf 57731273252903)) (node (node (lf 120407060603027) (lf 14630469637) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719513) (lf 1712333) (lf 68726792429613)) (node (node (lf 1351717) (lf 15301640209) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 14564384921) (lf 958515))) (node (node (node (lf 1417349) (lf 70926889361469) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 122060556402848)) (node (node (lf 100615582834835) (lf 3162407) (lf 100615582834835) (lf 100615582834835)) (lf 4279914871868140961812) (lf 120410416455883) (lf 9076870067985174806694)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 14698569875) (lf 16980484269)) (node (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 122610379350219) (lf 8389599349))) (node (node (node (lf 1433759) (lf 4722938507100450308158) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 15369789635)) (node (node (lf 48930482233367) (lf 3342701) (lf 48930482233367) (lf 48930482233367)) (lf 4353710855362368028694) (lf 13758980293) (lf 16712016101)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 4353854988144777773078) (lf 17114718439)) (node (node (lf 12416508069) (lf 119858847760436) (lf 12416508069) (lf 12416508069)) (lf 140200551866551) (lf 68725718556701) (lf 8523800663))))) (node (node (node (node (node (lf 1204357) (lf 17114800375) (lf 1204357) (lf 1204357)) (node (lf 15637815463) (lf 138550545711156) (lf 15637815463) (lf 15637815463)) (lf 7084410014100092207262) (lf 139103053766861)) (node (node (lf 270353) (lf 140203773386943) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 15772442819)) (node (node (lf 3246879176145877778440) (lf 3187075) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015642841255) (lf 15906513101) (lf 15638241481)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 122610110881991) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 4722911483303528562744) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 12482936890) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421857) (lf 17114587355)) (node (node (lf 7748434236364146507923) (lf 3293443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 3246987285079943315464) (lf 128108474425509)) (node (node (lf 7969822190145161576584) (lf 12214902838) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 48934106603545) (lf 15638077617))) (node (node (node (lf 7379382255801213173892) (lf 8389615675) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 136352327729216) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 14967087313)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 119310502109321) (lf 4353927053985891008550)) (node (node (lf 120409073868947) (lf 15436128358) (lf 120409073868947) (lf 120409073868947)) (lf 12953526453) (lf 5704933443) (lf 15906726093)) (node (node (lf 12148056227) (lf 15704662122) (lf 12148056227) (lf 12148056227)) (lf 9298023808194401632412) (lf 14564270233) (lf 1007667))) (node (node (node (lf 918828892453732484) (lf 139104127525053) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 15704342612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 100615985488019) (lf 3178809) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 14832345237) (lf 12214919222) (lf 14832345237) (lf 14832345237)) (lf 4501284809600976371738) (lf 48933972254741) (lf 69826438324327)) (node (node (lf 12282290339) (lf 126454038577176) (lf 12282290339) (lf 12282290339)) (lf 106115691405495) (lf 999920078253867162) (lf 8389566549)))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 109963377180726) (lf 11879620745) (lf 11879620745)) (lf 9371810785588483047582) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 1369121227842879504) (lf 138553766936676) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 127008023060679) (lf 57731139264549)) (node (node (lf 88520954929289) (lf 1105925) (lf 88520954929289) (lf 88520954929289)) (lf 7010591510958326464662) (lf 8707854109071898132676) (lf 16712016073)) (node (node (lf 8191210140627843104918) (lf 16644104312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 118211661586583) (lf 140203773485231))) (node (node (node (lf 73735) (lf 4722911482203211497528) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 14967038111)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 114912455614661) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 12885991488) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 1712209) (lf 1941613)) (node (node (lf 11208532131) (lf 13422960712) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 66526426865737) (lf 130857723101360))) (node (node (node (lf 237573) (lf 8255266907) (lf 237573) (lf 237573)) (node (lf 7315234853) (lf 117661166649416) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 14966988961)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579221) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 4093878299) (lf 16644087928) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 5839151123) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 16912621692) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 1794139) (lf 2023651))) (node (node (node (lf 9961593105864873607174) (lf 139104060407996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (lf 1026930679425286276) (lf 7181492323)) (node (node (lf 6715326495144419672198) (lf 3211601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846776247694688404) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 4280059004650550607892) (lf 69826438291535)) (node (node (lf 15503646887) (lf 139648178307096) (lf 15503646887) (lf 15503646887)) (lf 106115691372719) (lf 1810525) (lf 7852433461)))) (node (node (node (node (lf 1597603) (lf 16577781943) (lf 1597603) (lf 1597603)) (node (lf 15637881009) (lf 125356540198966) (lf 15637881009) (lf 15637881009)) (lf 70922862583869) (lf 52232909938719)) (node (node (lf 1812127763) (lf 70927023808577) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 138553901154406) (lf 1450159) (lf 1450159)) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 1187845) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651826838) (lf 7449862223) (lf 59930565173291)) (node (node (lf 10805829789) (lf 17046757502) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 8191327264458147414166) (lf 16040960233))) (node (node (node (lf 1122439) (lf 136905708339416) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305118368) (lf 140202699612375)) (node (node (lf 99516071190675) (lf 3326221) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 119311039013063) (lf 1892455)) (node (node (lf 102815008792731) (lf 1089620) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 1712335) (lf 68726792478797)) (node (node (lf 12013854883) (lf 14362484822) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 12691760790363645214744) (lf 1007733))) (node (node (node (lf 1417361) (lf 70926889558125) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 14564335777)) (node (node (lf 84023517438318590189256710) (lf 3178789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638464533) (lf 58829979623499) (lf 8781695141208057757862)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 14430134467) (lf 15906676941)) (node (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 4501428942933745811482) (lf 1859763))) (node (node (node (lf 1302663) (lf 70927023726687) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 7896026205551422750854) (lf 3342685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4353710855362368127014) (lf 5436448837) (lf 136904835915977)) (node (node (lf 4228112407) (lf 1106004) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1761367) (lf 17114718443)) (node (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 68725718605901) (lf 8121147479)))) (node (node (node (node (lf 172037) (lf 70926621139033) (lf 172037) (lf 172037)) (node (lf 1044936279761125512) (lf 138550679928886) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 4722659250934043246624) (lf 69825364418591)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 139653681234026) (lf 12953460909) (lf 12953460909)) (lf 8486466157489704943750) (lf 4280113054993776934948)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 16040730831) (lf 130307900137643)) (node (node (lf 106113677893785) (lf 12080783412) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 9076798001593970114710) (lf 16040927409))) (node (node (node (lf 1122313) (lf 136904768684216) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 119859653066816) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 140202699579599)) (node (node (lf 702645114753925252) (lf 3260687) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550856883) (lf 119311039013061) (lf 61029808365607)) (node (node (lf 120409073885339) (lf 14630821978) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184567) (lf 1712329) (lf 13429720636300764741676)) (node (node (lf 55528894275619) (lf 15302008932) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 136903762043081) (lf 1007735))) (node (node (node (lf 1679493) (lf 4722929499901061333084) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 14362001492) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 122060556337312)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (lf 4279896855820162596884) (lf 129206509478091) (lf 1908841)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 981902380672499858) (lf 139104127590605)) (node (node (lf 56628540203047) (lf 10201235480) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 122610379350171) (lf 8121131109))) (node (node (node (lf 1695903) (lf 4722938507100450177086) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 15369789603)) (node (node (lf 48930482233365) (lf 3285391) (lf 48930482233365) (lf 48930482233365)) (lf 4353710854812276670486) (lf 14832738507) (lf 15638241481)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 4353827965996922093590) (lf 16040911055)) (node (node (lf 11208532105) (lf 125356405981236) (lf 11208532105) (lf 11208532105)) (lf 140200551866543) (lf 12839492372788972978204) (lf 8523800631))))))
set_option maxRecDepth 524288 in
private def p2458784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x251455c8b631842224c4a8853705420eec31582e90b3e080458587b098431fcc4124c1783aa1c04462c67b0e861aba06cc0d9032a231448388d0982b2e444a68b67172225341978939167a249440c8bc7003e007460b893192aa04240c8862d182a1fd441586e5170e24c260bcb91129a0cbc5e38bb98fe62dea5acc7f310512cf65c8894d16ce2f1c5c8894d12422d6449683271272245c00f801d00362cf43e9881112aa04241a38191177225441dd886b10da10f4175850d0536059c0334bb9978e2e444a683270ff22ee259ecbc71722253460b8955064e24e400f801d021218b45b98b3d1289307e1a38bb6967b064419387f910561b94498853f1679305e5e38b91129a24845ac892d064e007c00e81090322305c4498951183b0eec60c4c1b891e134a60cc3471705305e5c8894d064e2f1c47d4c138eb6019a5acc3270ff224e45ac881112aa2d9c5bd4b5996ce0c9c49c801f003a304c4aa81090c5a22244468765079a2d6460acb7f12892d6619387f910561b945ac893098270c9c3fc8b7a98230ae41d282e8975f0d1c150843291f71fe441448c391f622a603788a911852eae1c8836297232e440678925178e24d45d789210fde2eaa598c7e916612f4e2aa8bd296b725145ad8940972324e42dd80c7178e24e449a880b10762e443f7834f1241301e220849a97df1fec6034b918046007c5c84bc797de2f1a607c3b110e130364058bc89797051c1c14bc797962f1a605c75700cd30263f9887e980f1dbc43d4c05912e1fcc4134bcb979624e2601c62d1119300644a887e97ff0e6c20e4b5b804600845ad4bfd8eb61eca5fdc7f710492d8e48b801b0dbe1b943708b63126225041db83b9084a14d40338bf98eae1eca5fbc75b17a12fd640983f317112fce33386c08d47199c362469d8d3a1ee43514bb387ce2eca5f8c1ef0da92ebe5d78ba897df033c49285a10b5a25345f6c80d17d70d0c41d4be98a521ec25f3c63f17cb1e444444be3891e1b4a5f0c77110f92d8e36f86e50dc22d8a5efc28501052f763f78b2497b70ce441d4bd9869620ea5ebc61110f52f562dc8598972315c45c88541127a2f4e3118598978f2f1c4a64bd18eba019a5e7c80b06aa20ea363c7670d8d2f3615682f69797202c2d089350b6224c45e4c70f106d233648388cc978f16cc49a4bc58ff22f0e44c8bbc97831fe45de4bbf831a103a2bac87f0a2e21f22b6c56d0f7615d25dec7dd10512eee3f188289773224c4144bb7854210ea5dac3b106f92ece15f831297631fdc4144baf901a0ce441c89350fd61c144a04bad8c2a21fa5d5c023003e2e925d4c023003e2e9449a4ba78f0614dc3d74ba58a8615c25d1c80d056e0ce41894ba1871a218a5cfc63509d617b245dc917121e20441f683f507ee24a404188510c7e252445d8888973b1d840334b9b8df22e661aa883896c724c45b18940972f1df44454b95892a167a5c9c80b16952e46011801f16812e3e010801f054a0b7a5c6c3ed15a92e2e308859897130adc1998312970f16e429f8660970b07541744b83854210f25c0c7650da92dfe3168b7296fb25545bdc89710512de627685ec96ef0d545bac2a104412dce3be888896e318444404b6f877a019a5acc1910b7214fc330862d16b225525b6c2b7066a0c525b5c34f10792da6426895496cf1f8449a4b65868e075410d4b63921e006c0ea82e90fae0af415d86b108ce00625b0c7df0d3d2d7e31b859e96bb11f43604b5b8cce1a7a5acc89710f9237e48288de85c70cfc41c42d985b21ef41714b578efa1b6a5aac6eb106d2d4e3a5886a96a3120c2bd85170d812d3e23a857a969b0d2c41c4b4b8b7620da5a4c48f0db12d1e3f0882a968b20042a58613090615ea5a1c33316752d062a28570967f1df43d84b3d8b7218b43304b3b877610f259cc2b7101a0ce418a4b378de220da59ac3bb10d52cce3f1882a96630a9c1c882da965f224c4134b2d8fd6118434f4b2b8cce1a6a594c807164f172441d4b25909e2c8e2a287cc960b13fc5824b218d621abc285875900cd2c7e35886af0a1611b2585c52916152c7611f872c96371f844124b1983d21be436c4b178efe020a58ac7750e592c4e40487da9623224c587c7f310f92c363988b0696170a240414b09900e2222583c7e9073622544304b058a0221a2581c7d906de179a580c22f06fd2bfe20083ff01052bf63c1888895f7034c0688af983ba077c562cac500092bde192882695eb02a42b74af386fa06342f34af1828e179a577c0cf05f12bb6067857c95d71184574c5a30ad52b6e00281c115b52b9e303806695cb0ed43a84ae38e4e1cb4132850100cd2b8614281ba91771e3c3c68082916722ec451c053114622ca44ec89d00092b7e34384ed0e552b760028adb80a6227448388b095b3168441247518ea61d440334ad789d618ec2f24ad585720e941be4ad38fc60b6a568c7d70fa62aca567c7ff07ba21f2566c39b10c12b2e2478594959320043604ac789ce114a562c06f1142242445d4ac3917601ba55fc12b157d2b0644c8826957f02a40534abd855a1f3255dc44708861c92417c341024d20b641787b510592ae62ab855900312ade0f486d8956b03942cd4ab383de1b62558c7e110512abe0ea86b0955b0cac5064aab9552283419589f095530c8419289f4954f20943ef87e114c5) (q (ReplayFast.packedGroup 6 0x23c046807112b603dc04c8359025133de047808d00e2256c67c8cf713962f6c07a8351025133de0638cf7136d33e606389b700e2256c04c80f717b6272c67bc5a519ed2f6e4068bda99ef150c3fb857c99db33b40904cf5815202c4175899e99e71fdc40289cb0672268a675c5a719d533c6038895b014a03c2677c9cb0fee16942be4ced81523372675c7ef190d33a6230856a99cf189c32f4c8f8e12323c4d74ce58a8615aa658c7650d8132b62ae8148991f20cc4e38669191e1a6c049809100ea01cc3978cb10de21e543d74c8f99ca32b441989c70126024440388390de2270c23f8b2b0e5e1ebc3b28c8e99cb20cc4e38669106a32c434d4ce386860c52670c4cf08aa15c266fc34f107133762a1856e99b703644e14c898122023418d8327191133662a187cc99af07d436e4cd583ea1b62669c60310d933462f7856e999f15142b74cc989e217b25afc81116bd320e3ef8c82924b1d9c3604833837a24944e588331991331e2a18bdd88c215c2419c9251396271c6638ccf135620cc1a7899e906720cc41a831b037a19a4048808d06860d6410e89a31336076c15282fb05ee033c1e683d5136e274c4d9888d0c6e2f744dd4ccf924a272c1aa8925139606f46644ccd819e332e15682f899930244046870b0445331e49289cb195a16ec4db4c918fbe2dfe3fa86e1104924962d08c9113561f7c0de89c70cd202440468b7f198e270c370882b06360cbc4cd82190b7a171c0ed89b7124a26ba663c7df198e20ac18d83251986268a663c7df0122023436f8223167e0c6c5bd89d296ff1fc43f987f50fee274c4e18b7f136d331631688889987024404681ef043132460de89c70122023c6488cc30fe61fe44e989a3067631e2661c7df0cd20244047808d19860c6c1a3833b1056267c4d186df0dc20a9410e89c303b62cfc17b89d3079a0f7421c83ab134d330e048808f011a086411181db0dbe20ac21e83bb133e0c8464f89a313a607bc4e18cc18ece1b0a65fc333087932460de89c70cd21a3402c80570ec602440468c910fea1fe44e189a303de0cec10c4c918fbe32440498091011a20ac18d82190446076c37a87af13861d943614cbd8a9a227265dc3cf05f132e6334873308c61a6265bc05512360ba417882bd017d32d63788838996702a41764cb181260244657c72f0f6532b63fe880113a6270c655c6f1167d32a64288abc994f033c0834ca5868e267a450c909114122ce459806e99470a9417c4ca190921d9c1ea8b0e993f0244047832b064231f44d54c9d81622e9264dc387083932663fa882a992f1fd4370882a992b0cac153838715a52cfe0498091167d324e0f78318916322c40294c918126024436f87b2991f19a404980910e5e1ecc3be86df0d82270a646c38510c5322e1c88862991308840f789a2990f150c642c0b10add320e3738b9e99030cbc414489f865a2cca44ec89f113931fe23f857a98f702440478b1b10562264449831b064e31ea63ecc79134531ee4d589a313a631e61f9843a98ef0e6c44c886298eb02c416e4c738e622e7e2308698920315545cf48c180de1dcc46088f9120131c6113822b0baa174c096813109b2135c56e4c6f8e621a62636c44309fa11c2635c6670cd22a543ba8a9a97f314f45fc40a3814603ba634c33b18cf07bc1104b6f877e2dba632c5070a061ab2631c1f30db131862aa860e98bf1e040f986d498bb0cec1884c5b98b6182c3af886898b72e74434886b0c1a2dba62ccb0509dd315e444888d07ee2c2a5dcc4971771315628680670c1a1d8a629c50908d931462dd8a70989f14242384c4d8f021ec2625c08f012626dc2dd86609893015c02c80930ec61eca620cc3d0ebe1d846204c47928e250c622c6790d61310e61e875d0eb631065738067187f0efc4364c3d90d221ac1de8ae6896f166425b859e987705f40c4843895cf18245734c398a4a14643d84c378f0614d43d84c3587e62232619c353034a049a618c5c70cc130be24686d2962f1e0458b4c2d834a2e0a5fdc5a917f52d1e3fb8b4697a3058c2868bd098570a8421a4c2988ce1ac2613c2970f6130963d9827d0f51308e0f2821e9843079c18a4c158fb20c4a609c6e510492f1e426887e97731dfc3694ba98fc6209a5c8c76510f52e3e3fc882696fb2524398894096d309840334b678b4220a259ec3d510f925561a8883a927b170c41e493987aa0bda498c777161124863ff8920924b11fc362492187aa21fa48bc7cf122b075438086ae80032e444a68b670001243630a88bb87a621fa000c001178e2ea2437c75d04030f04435416f87860f0460940d988fe1b02027c67b0fb500065c8894d018e24e4000804f06360cb4193832f12422494496881917662e2449488bb16d1013e0008939172225345e3804f125a05bc06c89551176300a0b7c81112aa03664268841109621244948951127a25241d587450c0621ba027c7bf0f6e013c4088b7c809f1efc3db801f003a20a444b893080032f1c5c8894d1272080448b892510322cf4196804f122a007c00e8001121a04240b780d8967b0cb43f1801f003a2cf44984b63865a2eea59ec32d0fc62ee248bcb91129a0cb43f18b8e84032e444a68b671722253459e8925182a24b40638921127220645c483f312aa245c48783f107de020c15b8333062a2f1c00d81ef03ce) (ReplayFast.packedGroup 6 0x16842dc85bd0efa26bc4cd89c30fea1b9463d4d7b933603944d14d79909221f26bbc7f5104935d61a984329ae7180c3534d718efa203c4444d6f85921f6a59bc809166d35b61528d6b8a9634826b4c1e90da9359e2da88249ac716d441646a78d4e19146aac093011e1982691c8110b29336e277872a90cf1d5404980910dfa1eca353c9bb0c8a015402c85ef0b421a9c4db8c4b0b7216f44e589b30c1e26bc4cd8d550a8a2d0c43389bf19b6348c59f877d1932270a6b0c67903aa1bbc3584d2393a61fcc5a1809301221d546ad87b29a030f4c43e4cdb99b61b7c6914cf59022222266dc99b139635545a1864510561fc43f9888913a5219e2d08ce88d4f16844dd85ef0a96219c4e585c5136626bc35389bf16771fac67446a790ce272c02c80550c1e17144d785c9133626cc2d089bb0c8a1a9c3da87b90f7a1fbc4cf8b3b135633d44e98807111222341e68cdb1346033c67bc32305f1336e3b28807067220e436f86eb19b533d62a5861515da268c678c80d1ac11a9e43389cb00b2015430785c9133626cc4dd854b0b4217bc68089d30c2a321c4cf8cfd1676266c2bb807300e217bc4068339056e20e467b80a919ea0bb41d886a70fb610346788ba29a03219c4e585c91336016402a860f136616842f78d631a022cee048808f06962cea6b1c05900aa219c4e5860f0b92266c4d985a10bde358c4d38c87133e0ec46a64d638c8a201c44685a100e601c42f7835d080e358c66e4d65854e0b726b1c8070162267c6b0c3391a9f1bf441c48679376191402a80591aaa219c30a89d31a9e183a6afc6ff0f65355e334869a9a9f353c4448813134633fc68b8d5695f70be457d82f69a2f0c6c64f8d17133d353e3fb8d4f0b8e26bc6aecb3f1ab922f645e806e9a9f16844cd8b431a162d0c3fb85a119fe353a6aec7650efa34d466d4d2988fe15fa683cc131385219e6aa89bb0b4234a44e9884b1a0e2ec46aa87f70b42225c44989ab139e219c6adc6df1055219e0498091011e1ecc69188670eca10e41e688809ab31ba43564d079a52274c6aa85a11376024c048808f0bde0c6c6ad89b31686266c2e389af1ab2225c4d5843d10ce1ecc37a8d069ab3152c3fb856b0af6128c58d4b43865e0c9c19689ab13462d0c4cf4d5398fa26aa694c05500b234a46ac8cff0c1d34a64dd854b0b42191418d8c9f133e356c68b89a3102634a444489ab065e266c2e38d53135d356e02a80590c1d35666aa8d578fee16844154d558fc226ca6a9c77d1aa331fc4e14d4f90562ccc3ef899f137e0eec6a6c75510d533fe049809119fd352e3b3887a9a930f7443f4b3f8dbe1b9459f89c2999300540a38cc89a8f20442cc4d459086218a6a1c5ef174135060de869a9a7f21144314d3d8122023c1f9833f0875322e4238c8a978b0c945e24ba1908e2e8269dc39110c934e63ee8d378b5a2ec269ac77d0eee270c33789c69a63210404980911a6134ce15c837c9a631ecc397885e9a5f2254696c39b1a571fa44314d298122023c63c4d278cde1b02692c2a505b532c623a8cb099db1b84413464599da18b43224d23812602443d84d1f8e5e1a6268ec5bf1079307605882de8c8b33b44d985ef0c8a30744e5880b107620dc1a7899f0dfa26fc1ac870f133626bc68dc0b11a3316c4230856c9a1f0a943e64d0d90162cda60ec5ef136634344e98ced0c4626ec2a2884b183a267c3228d0f135634644d18321054a346c4cd87f30fc234742d789af1a3e1bcc37f89c3137e348633387cc9a3f024c048808d00ea01cc26987b30f62123c3a287949a3b1fcc0498091011e20ac36f87b310ce0d4c21e4d1b8fc2346a68cc7e10bde34644cd8d1b8b66321268cc08f011a3456072833d024d34463f08d189a1f1fcc6768623137626cc2a286450bde225c1958d0e983b33b431189bb1366191468685ef13a615140478d111346345444b8c1d135534662d9882a9a2b345c3f98d0f8fc234546874d178122023c18d8325167626aa68ac7e10126023c046882710521b7c2d789af09a613542c984550242344e05485729a231fcc047808d168626ac44b8d111902266c072812699031f842d98c809a231f8418d83371a1f20a42d9899a968702440478b429a1b33b402c80550c46183a685cd03135531fe4008c7e9a13150c6744d0799de270a647c6df191d33ce22a856a99df20042a18c7e99db26cc4db864519de33cc67689cb13561f842d28d051a072ec444b889913a6340c4e74d05811e023418d832f024e266a681c7f7012602444158cff8dbe1ec43d9877d0eaa270c37089be99db26cc4db8cf3139616943f08cef0bde016402a8ced133633fc313860f1a02024404783bb068e10f267fc9b70b4a1fdc3f08091011a01d403889d30c86180c4e7889318f620a436f831b065a267c64482231386075464889be98fb0244047831b064e31f2676c5a50fc2023c0468cec99e726cc0468cef011e33cc093899b19fe20ea680cc87133d33fe4db85a70a8618444068cfd95da268a67cc3a5082133ce4db89b30c2217bc6798359133533de38189af0b463372679ccf319d6267a576c80515d933ce2a18bdb19e60d444d1899b019e169c2be4cef818e26cc4db85430c2233bc4d985ef0c2233dc4cf87ef136e33e44cd8cfb8b4e321a67cc08f011a015448d8cf901ba0d14061812899f3))) (q (q (ReplayFast.packedGroup 6 0xe9c0be80ef002616e40ec8595043618ac0f680829c832b642cd4ab9902a1f5455b8ab89c17382c4bb89b3126e170402280e309a6134404185030a3a11c42ab85949c7f205437d848f0b820114111822109a606bc0f68ab90b361654071851d010538f640181dd0ce61b0a71dcbd30b3215640a54d77861a28444018a5f1aee277c5c28a691c2a0c9c71bcc031c6e29b2657c38507560ea41d38a6b00ce210429d8caf10c138e611f837a8b2f1f442cb4d779c660c34508880314be35dc3838e0f13f2300c5368d1d14d238541908e379c32209a569c1bd15a534764058d1c9c5f119c3564e1f8a7e1eca6bbc30d142235dc5348e0d14da386470a88031c16298c6bb8a691c2a199c52f8977126e170402280df05421c341118221037a06bc00c848709a2115434f4e0d94be300e4088c029c17277c19388269bc727e419088269aef297c5c2c80b1bc50c364d98937067635dc3e787f1102e2064406881314ca29a45368e19061a38bc36f86e10dca38345318a4d170a38b44fc8e0b1c3d38c629f81a31c2d382e1508045033e088c60581d31c1538be19d8d77101a29a44098a6d1c32385440c8a5f0fe238c47174e35833a05140c74e33808a06942e381269c6335dc19d830d101a29a44098a6d1c32385440c87f1104a38b65348a5f0b4216b44ef8e2b808a30ca186c33b1aee2034534881314da386440c8a5f102e29943f8830d1c561b7c37086e50542298c5268221170a01144fc89df0b5a2d8a609c5a9182538ae6bb833b101a29a44098a6d1c32385440c8a5f0fe238b47158e2f949a16a44124e2d94be277c2d688249c570cec6bb880d14d2204c5368e191c2a1fc449b80dd008a20942d081a5086e38a40944d77867635dc5348e278e1620e26f1c70f1a3935de19d82bf0622079c0f58bb312ee26cc49b8d770b42389c52f85a90b5a29344ef80dd008a378c0d280190252020c242853309a6081c2198e29874a0ea40614e278b4225dc4d98937157203b4075808300321244712c62b0b2935de19d82bf062207ac5d98977136635dc5368e2391162234295818b010538862a58a609aef0cec70c8d769c3f2d8c4ef4e1d8a7e1ec270dc7470e4938664498a6b05420eac21a4d778676385415f831103de29943fa81e703d62ecc4bb89b3126e35dc36f86e10dca298c5268b8513f22d8c4ef80dd008a378c00c8083090a119c29a84ce9c2f302c3d94b8586760afc1d28b849c2b1f7c3f18e1394c638464fc8e0f83aa3042706ca65136624dc36f86e10dca298c52682a108660ea41d38c0b1c17019c704c46b0d59381e1c1837b02b62b8a605c75918153816195832114760f9c5084e0383de0c42700c2ad07ba0d8a567cacf10fa37fe1e98a0c9bfb37f43ff880514f537f650987fd144137ee3fb87f9142537e654c87fd14e537de0fa831888171794132815b160a019a204c7bb0f6a37ca18bc40b00fa1022187c3170fa60c3a5f8c81717e137d630f887e99ab1a1440b8cd49be7033c2d5857e9be31f1c43e4def8932146c29487ac9bdb0fec5854deb8c1618340334de980c601941e24de7831a1032676c7f50fbe33b26f2c2ed05d2059405f4de387e203841894de19006377e33787cc9bbb28c41c68a44963f2c7c6edc02b0d6137663338b9e9baf0ab46eac3cf05ed374e3858cde9ba307243574dcf8fd615aa6e6c5451675372e6c38a549b93200c3604dc78dfa2d2a5efc03b17bd37163c283ff1115370e40187cc9b830a5c3c287b09b7f202c2df8bc89b7b1bf435a4dbb880a22326dcc80b1b6f1c2c5a54db58aaa179a6d9c25d078936c63168cf49b5f0a9c1528a0a9b5b1fbc3f68a6295ff020c57f8641111936ae4c780829b531b8c34c4da78312167a6d2c807102229da6d1c54b0f9936862f385e9089e13c26cfc6670cd22a4a654c805195122e648388b89b3b0a9c3e64d9b888613c20b7c94302de27fa6ccc5a51635232e3ef882481ab01bc06a88bf11fe232a6cbc2a705b53656063857e9b270ff418c4c8f900215ea353c6a70c06323a6c8c6fd1699363e1528aee9b1b201c41b4d899082217a647c9cf1896323c3228093011e17bc4d986610b4217242e2899b135e270c400854308fe36244df8093012201cc03a86fd0f661ec43a18795100e20e42bf80cf0686268a6c4c7e719d1323e3228093011e323c4d785c50cc1323e6258645191e1a9c6c4857700e6015c4ad807509421dd434088090da6126400b855b09da1cb42f6824106f21f6a6c5c7871111362662585ef0dd61bdc4df89af1ae6273c3f289b30a862baa647c6f1191d361e3f58b9e991f323c6c2c809106d34c615f87da991f312c6b989cf1a621bac4df87e5191d34c66b988091072273c2d08c4b012602442f787b10efa274c2e489b313361f9c6438d31133e22541a589aa9b070c7c17c4d7f909a2b3a63dc4610949312e63d89cb0c8a312a6bec8411a5931ee4db8c7b13a61fcc6b989cf0fba224c6be8d7f104a1b7c63d89d30fe619140498091011e02344d986610b7216f44d7899b0dca32044e18c691355360644987dd16b135fe40c86a70aaa19142d0859901ca266c2d989b29afb31ec4e989cf11261f743f986450126023c6be88290b4219826bec9a30c8a024c0478327133616f43304bc1864a2f0263dc6a70c06273c3ee86450126023c4d9866119ea) (ReplayFast.packedGroup 6 0x29b47028b171cfa29ac1d58e149cfb0a844bb89b3126e224c534835510123a0a70ac86d10d618345fb4b17861a0fb45368e8514d22c5c1a389f90fc60f9c50882a506a6277c214831b0ffe25dc4d983e907d6020c1e685371cf92c5e150830d12ee26cc1f483eb0106385458b8a649c2b3a1470a8a689d1301140934e8789d61792742ce05061a25dc4d983e907ce24dc1aa880905423a0e385883f0b9217140238221044606bc0fc4e7f879a21f2702c30d12ee26cc1f483eb010638141508b17962e1bd429b87b09c87125c36e4e2d8cbe19640d285cc9c0b0c341f38a1107da29b43ff897713660fa41f58083079a29941508e051c5a0c6c1aa835308520d1c53489df13f2224c1528a6b0a6e0be40678a5f0c56197c330860d0b42390c5994e2d9c0a0a8418683ed14da26cc49b8e171c5a29a44498a6b07562fdc4354c8f88fe18542a58c8e9c0b299418683e714220fb453687ff12ee26cc1f483eb01060f3429b8e1714d2381470a835308520d1c4ef89f9054a1f8c73ec2f91052033c2d08a5f0c56198270ace0512ee26cc18683e907d6020c15083e714220fb453687ff1c2a38b44138e43936624dc36f86e11c1a302c5314e05861a0f9c5088e05064e27e44ef8e31874a069460c4e2d8752068c21e4e1786aa389a708c52b0a3a1ec2706c7ab0a3e1eca68ec3cd157132be02284d295ff13ac2964ab9908221f2186c2a1061a26cc49b8ab9195e203c4048a6d15fe29a2657cab9061a347436f89b3126e2e645348b9714da2bfe4498e0c9573347436f89b3126e299457f8a4d157214fc71887b308720ea46054ab994ca2bfc5268d1d0dbe298c3708e7e861b0a8418646cd9012353a186cab9149a2bfc5328e7d1a3a1b7c1868a11195e202440a86cd14d2297c37385a914c638445b289f90fc62ec2657cab9149a34741868a11195e29a43fc86e714c6384470b8353068e277c4fc85b51775385e73e8ab9149a2bfc53289b312ee2c5c6bbc19d087532be55c8a4d1c862bfe68e86df136624dc37286e314d2298c15083551a9e10d43e783a9074e019c6058c650f652ae61508ab9074a27e41d58a6b0fd2385c68e86df1aee2bfc6578a6c9c47123c2dc84ca95ff2ae41d289f9061a284453483210ff20eac53587e91c2e39f44bb89b30f221e4c4078e2315fe38b255cc2a11cfa385c21c8d1d0dbe2e6c1868a1118560c6c1a389f914d21f8c4bb89b3126e2c5c61d81811d0620542478ab90b3d3a0e53487f91c5b38b44144e53808a04a270bcd1d0dbe26cc49b8a651d060ea41d380671ca629a437082a10a76385c5314e5386aa1b7c7294e8394ca347436f89b3126e3a0c53486e10542298c71884389d070d546154e8183a6088a73ecd1d0dbe26cc49b8e7d149a3a045328b9b14d21b9c53182a10f56302c1d48e32977320545dc4e819a3a1b7c4d989370dca1b8c5348a6305421eac1aa8c0b075210d2705c61510f52f8e40a8be29aef0d544048b851a9e382c6bb8a5e9cfb0a8473e4e7f94d20d547294e7d9a3a1b7c70e4e1186360c847084e7b8c2a2982736c1d30d5d38660ab8436973720245cd4e13900e222a6b3c46b0d6934761868a111a3a29347098a690ff239b46b38e1906360d4c1a389df13f216d45994e798a96297a73bc53d0cbd2f464358bd110d939d63a3874900cd22e645c806e9cdb0c345088e1314d21fe468e8a4d14da300c52f85a91cda0c6c1a38b3313f139b67098a691a3a29345368c0314be16a41868a110ff20a8421a83a513f20c845994de384b2090a6b3c30d1422384c53487f91a3a2934736830d1422384c53487f91c2a359c6f14e738c62223a738c47f1a4d359e7098a691c2a0c3450887f91a3a29341d28d67086d39be13a827305ed39b61a9834713be27e42da8b629cd71854734c54b0af5359e0d28d6713bd39660b3865a9c8b1f641be4e139a3a0c345088977136624dc1aa8e5914d61c2c70982a1086a10ec1c283a513f206944ef8047063e3912733c6570f6539963d585070f61384e3f287e91c25398e40388389cc3060421d4e5f86aa397640585bb1075396e23a85949cb30eac435886d086a10dc12f850d02c6019a721cb9b14c9383653583ab1c8621aa68ec30d1422347418d835514d20d4c1a389f905421c343f189df1c1a39645364caf936624dc6574e598ff226cc49b853f0f66390c5978a6a9c870eac5fb8e33834610e2714c84110c138363f187f91c663832450c8a1000934761868a111a3a201471489df1caa390a72bcdeb10d939563878e538b8a20fa728c3211055393e38785cb107d390e5348e150b5a0c9c4154e338b5a20aa6bbc30d1422277c21a83a513f20c7c6d6843b03220e14067870f1aee390c7224e299c66011449b85c7034a04a471484369c171c3c7054e4d834a10ea725c09b02b2030a724c1b103b1391e121837a9c8b0a9411181bd05b5390e01f81069c83033c4ef4e3f837a076c10d4e37808a1352714c0991c51382e2e5883c9aef168441e4d1d861a284452f8d7714ca1bec7058e0f1a3a27e453483211c2a1fe471b4e0b926e25dc52f8d7714ca123c37d8ab9102a0c345088b85180629a45368e150ff238647208a5f170a29a44d989771aee299437d8c0314da38641868a110ff2385440a848f126e38fc14a8e0a9c7f123c37d8ab9102a10d421d8e3f074a)) (q (ReplayFast.packedGroup 6 0x3d5e3a588709eab0e1c1b14f538aaa3be21f0c3e107be2b0a775c2ad1dd505d64cf800d0022003c484413381ca2064189409782ea025c0994f51801e2562083c0c7020d3d3e37e82e29e9b0a7c3d94f4b8ece2a52771c33f1dc53d262f78c8a8003007c00e800102093d1e07281249e8b1524056856e9e8718745f7445b9172116c5614f418cd2280a79fc86d10d61d845734f3d88c212a279dc6f317c5116e458845b11413b5e4068ed69e7306d41204b8b85f221fc0638b8a9e6f3c643a88c3c9e3b172c78e4f358a8629ea799ca4b079e2882798c38705b93cbe63a89ee9e5b0b04161893e9e570b5c5964f298b82123c2cd4f2783ea125c787445b8a8e116c2b54f2582560d8a768c2f91cde3b4406b4ef990323be2791c5bf0ded3c861e2886c9e3f19a453a4f1d8e0620da78dc1db19813c663048c3e9e2f151c33a87cc9e2b1a2411a87269e27150c2be438f854e0e3c788c0b305b906060c084389e1f0044006803a9e1719e43a18f0a9e1b19e4785c6e90d5d102e43688690816179a784c75110d53c1e2918d9a9e0b0c6c16e4f038eea1b4a780c5470a92227277fc0e502452ad640c8ab49dfb202c41b4efb938226144594ef981ca166277bc1bd19293bd63aa87a89de703941894ef18ae20b7c22a81bd18893bbe2a1857a9ddb0d5c41f42e3901a0b8a775c3dd05f13ba629484989dcf19e437588090da53b9633c86ac9dc7203441d4ee18fae0c4a76fc80d1dbd1bde40486f69dbf0d1441d4edd818e0c4a76dc13115b91bde37b88369db319a43e649bb93760044006800f11d53b5e1a288389dab21344298a869da721a443683bf0ea13b4646488bc9d9f2c14229850b0a1221a2766c4630ad53b2e426884b14553a5e4268dff9bfe3a5a764c2310e513b1e31f864100213b1628e852709a53b0e754844d0b353b061e7838d08353afe11f8e069d7b286c3988a169d77061c0a54eb985060a1c0dd41f383e61b7275bc23f1cea1c9a75ace750e493ace04085231d631cb44bd82409d5f1bcc3694ead908e210c5184eab9bf62092754c03d0072166a753c5ab15d93a96293849e9d4721144218a80998319bc3fd8cc09d433a5c6ff8d490ff6286274fc3d307ba28326ffc87f1a9237fa74cce991d3b2a7c3988a909d37061c0a44e99953e3a4c5484c6f9b3e31ba74bca231242282a74ac91911fe3a4e33486989bb700a46ed4d498ffe3522748c029004e0bb2747c847108228da746c18b01ed3a2e34186d29d0b253c4e580669d07001c00482c89c93278c0678a149bef03ac1894c13908a211c5154b1984a61c9a4cbc2c9007200ec187499380c605224c7c029004e0bc24c5c03d00761b724c3ca17068a27924c1c4ed08a525fe381883c92f71c9412c872c92ef1fac74249738fea304a4b7c7eb1d0525ae2d18cee8d8f1fec36349678fba2cba00cc93b0031258e49b896e92bf24bc4b5495b924e259a4a9c95312c525664a7895e927f255c4ad491992962562487c933121d24264918908920f247c4834905928e241247fc94311fd23e649588f891d724fc4754911902e37da471c8091631020e48d808291bb246c47148db9232237201bc025006d00b6488802c8037006c46d491380523922023c025008d01060428040808702140214041805e0102021c02f0085020e489808280230044041400f801e020a006c00d010500664bd801892df25dc00c496b92de00624b3c9670031258e4c9801892bf263c00c495b932e00624acc98b0031243e4b980189213258c00c490792be0062482c987003123fe4c1801891f325ac00c48eb92fe0062471c95b003123764ac801880f301e400c407780ee006201ec03d003100ee01d8018806f00dc00c402d805a006246dc90f003101ee03d8018807300e400c405391d6014a002c8f9000901be47f806e914b241445248d9920a236a464c905119122be48288ae917f242447148b79212236245ac90711b901be45f806e80a722dc02948a7916a014a002c8a7000922964528004963b1a2458e4afb90062bea638c85118e13a163348b249d071b8c6ec4b5190022d4257cc03315f12f460478bd09bdf00f46f74df18f8637c2688c32d1a2133262ae8cc898af00f462b4b0d90862c3273ec8051be505be3aa816e98ef1fa463b4c4981223122650c89719411b1e33786c6965f1fcc5974e4b86b2393a6f6c03d1bd92e663828b989bef0b046fb4e05902e3812701c8171c05322e3f48c8a976b0ae45da4c5f8d0a317a631c68518c532e63f58cb8993f0c6c64f40d78062035a58ac68116290a3e044828e832b021c0ca4193810e064a0e1c0210385078e01981e283c300cc0f04b198d0a2c62020c01d008114c60458530808700740214b0790822c1a588c8411621392612a8e489c1f0d1c7074c07807a301a629c02b18a530d64098c34989f00ac62740a38072028a24fc03d093d126601e8498893b00f424e449b807a126a237c02b08dd02f601380bc8183009c06040bf804e02fa061c0270185069e04781a6808f00dc0234b0b807a2c2a077c03901dd03c601c80f081eb00e407a40f3807203ca07bc03901ed11b6015846c818b009c06241f9807607e2238c02b08e111ce015847283b300a40ec4e15804e392a6cdc4fd1b3531b60158c6c9c0b0afc7014b1780ca0f2a186c9b3126e0c341f383e907da) (ReplayFast.packedGroup 6 0x2400382c912b2009c01282b7131e249c1c290071b92255c02f892f064a225c49b90110b4216cc48f90138252064420e50118016002400382c912b21f8444b88fb864a23ea02fc00b0012001c02f8962a01b0a84111405f8016002400382c912b237244ab82b9125621344c783bb12a6224c1c287dd00be3a5e2f7886280bf002c0048007059225646e48957057224ac426898f0776254c44983850fba218c8038dc912ae002c00480070592256415c892b109a263c1dd895311263a5c58787650fb21f5c02e805b00be17cc47585e70bca052403f807d033a061427882410876197c3d287269d2f0ae4495884d0016002400382c912b20adc493898f0c223a5c1dd89531126352274bc00b0012001c1648959124e1fe4495892f112e3a5a6e4d00d0c5a403415b89270016002400382c912b21f4c3ec87d7111a22243b2877d0f0a1e0c3bb89050106252c0c4866f0b32167c23a849b0976376c4a186e11b914036803800b0012001c1648959056e249c3fc87d30546009c012893b201a223444487850f06020c1fb817f031224bc08f8325201f2bbc483500d9276401c15b8927004e00940038e8d2012247c092900b8c9a047a7f9c7851fe540260058009000e0b244ac87f90546033c19382f8a00f0adc49382b91256263c0058009000e0b244ac87d3079a0f3c1ee895f12ae0eec445888d12a61df43c287830eee1f7448280831296190431e866f127623ac2a58ca897b316ec5ec4b8b8ffe2e2a802c5c31ffb0d6441d4ff98e1e243a164c70b05913d1e44586410c7e0fd40414dd9804e00947a34b2787360b72164cb930fa6002c004800712760b244a989370fce2c9c4848dd9120e3fe44a1870b106e17147f5c93308c23f526ecc3590b921f4c41d4b278592009c0128b27123e17247f583511f652c9e151893b056e249c0678805164e0ae44958dd9069632ec4974dd9856e249c49d87d3107220ec2e289371266150c7ec86f9128d2c9e3e98b271ba6248a593c31b0fa63764593891e9bb3001c004800b063e0ca44ad895f15d71c2c17142c992761f4c02e805b001600240038aeb10d221b449b872f1ffa20e441d86df0b92171448389330592256c15b82bf12120f143f78d4f1736250c6ec8904a007199c34c4ff781623fd63f782dc859321b415182f31fca24bc19182c912460ae47fb892a85930bcc49b800b0012001c1658fff059218445818ff511d618544ab4fff8a8640027fecffd0c222bac436800700123ffc4938937001624ec2a18359120e40062d38aec9ffb001c0048aeb10da0b947ff82c900163ff458188ea9fff0b9402e805b057e0cfc1e24ffd95d621b417289371276150c0058009000e0d0c1ac89270592241c7fa85a712ae3fee30a8aec95d71f4c0058009000e2bac4878bc98b8a2f22575c93712763fe44a187eb0a8617bc5754ff98fae00ac01486fd0d613fde1e78fe09feb1f4c4468b09051210047f9c78301053fc629285ec9fdf0fb44464fed8dc6199c564c47f15913fae02e805b05720d441e3898e9fd3118c22e8adc9fcf06142034fe58012001c1dd83ab05913f8e1918fe1900a2bba6abc1a70c9a05fc446474f8382355a3a6c74f0e9a019a7efc06300c21d8a566c7e915993f76400857e9fb71c2426a4fd988fe39f2241c48109062b127ebc3c10786019a5b4c86b10d21abc0b48b68881311fc2044fd58a86169c7bf4fc99f920b727e9c53f09a53f46220849e9f9f14fc331441587360b6a081c80d1442202c53d87f106360d541ac8a4b1f9e0a944f780cf1f920be453685a70206105416e4fcf8fde29b27e6c7d306fa0e0c12b83ca9f970df412b83829f9302c45364de39a660e041408de29f8f07543574fc58d363f0e3e482da8cdb19b415487cc95b706fc56d4f038d023c0a7e0c7e507421cf44304fbf8fde0e4416e4c11869230427dec18301dd3eee17c827105f53ee60f78343043d3ede383804509a13ac63eb8eb09f6b003c00880389f6706940944fb18dbe259a7d7c61917dd3eb62da8a4c9f571dd436a4fa99512352c5454fa78b6a16ac53b4fa58b6a2ef2663c93b198e24ca7d1c08b010a12b44d64fa18c3221ea7cfc53d0cc53e76220846c8bab15142ea40bd813202f27cdc29f0f5d3e662d98b629e2716947894f97816204127a4c1a51e92197277fc1a5067a3bfa7cac1a50cb9230e1948c748c43230c3104b5590122d527c9c4490a4212627c8c60d10d9331e0588cc69f1f17143228703106e1f3c6ed8c5b0c1a30fa7c3c22506c13b4e769860d1f0d3e36317862b1e1d3e2e04780931896197a5cec75f17393e0e0d2833d086d35566aa8a81129631026aacf830cf61d2c014802b0d6519166aa808f012619143314d15834a16f468a4f899bbe2a527c3ced31e120ef46f54f85806a00c42bf4f8396a60efc62d4f598cf23d627c0c5f10ad53dfe0588570959716e45654f5b85823d6a7becf7113e93dee2e08ef89ef311fc2524f77915e229a2a6c5450ad511de23b854c812b025406b4f758b9625fa2a6c54d0af53dce404880d14313dc61e98bc69edf0b0c160895e9edb19943e64f6b9d3617aa7b4c52109e13d767ae85e49ecf1d0c3564f658dd219e43aa86ae9ec72a6c3348a8c9ec3031c17c4f5f85821a243ed4f5d830e17aa7adc1f106213d663768be2982b20640728c151df1)))) (q (q (q (ReplayFast.packedGroup 6 0xf341f683f507ee22140418f6d12460bb421182ee9edb001c00580090c7623ac31f893b0a962014293892b108e0ab43f49045204a24647b68eb2a04b0ab43e682f70cca19bc0ed86dd128d3d1e00380090016384c4a98927205240d47a389590fba405c3fc904111153d1e003800900161844316903d1276241c7ff89629c2740a44939031202e253c7099035000e40a47a38e8d124e40c480b894f0012002c80c8909063e247c8128b9b0636009401483f503f210ac10c5031a05240d4003800b0012411c4ac90310fa2410a823c8072087222c1fa83f70c62020a7a3c8111e8d40c64939035205240c2820c811208540c600480070016406448487e30ff20a9402f90310fb6222c33283ed07ea0fdc49580830c7e18ec49d88eb10a6368a818c00b0012001c40788112072241449d9031193140d6814892700160024003903512122c244448cf512b21fc449d90170fc64102822c321063e253c81e891ea08724ec820d039206540fe577893aa07b0d5c594503b8fa2222281ac05f004e00a417682ef0846223a814c927001600240038ff307ee40a44ac90351246300c319893b111a203c81c9017203240c448289530fba326281ac00b0012001c7f983f7206a300c00c50398016002400387cf101e40b448250378fc60c843fc882aa06b249c7f9800b0012001c81489590fc60c843fc83f70c6622343e7880f120a40b4819c82b2063002c0048007205f16944b1502d805600a436f86e120571ac44a1502987ee201c813c63311194096013802506ae047a811c0b11f7d402602f802700524022810c3f71119407e2d98906a033017c013802907760bba80bc05f06360c847488922a0130d2c1764fe59a22241a741c3a506f539be0058009000e17bc3018ccf999e23aa6edc7e119b9054e20f8153083534062e0859896cf1f4c1f6894b8c4e2232183c5b312c50c060f583ef061d0b961f18e6f161d0b2611e872680bf002c0048007059225643e9805f05ca0c1c3f987f912ae256c180888a860f0b9402f831b16ce002c0048007059225643e987d7060e255c444888b031a252c4a18d010dbe1b844a3901b0daa07b40414d018016002400382c912b220ac49b862d0b4a24ea4a5c7d7005600a438086b0860f252c497800b0012001c1648959112e0c1a07ec191018e009c01285a101fa048448f430785ca017c18d8b670016002400382c912b21f5c41383070dbe376c4a189370dc21b9c2d28947121e3cec00c42e5929624bc02f831b16ce002c0048007059225643eb82e512ae1fcc44b8827060e1b7c7418ddb12861b9c29f890e86d3213468042e580be0c6c5b3800b0012001c16489590fae00ac014877d120a1fd47f286b312861b84413894b125e017c0058009000e0b244ac805d00b622644a9886b202e0b941b483c49fcb002c00380090efa241416489590fea2d9c3eb87970f32376c4a186e110563a0e0058009000e0b244ac802b004a1684730c4d5126e16bc4994b678016002400382c912b21f5c01580290fba1f7c4a989430eaa1aca4a5c05f1296255c5b387850f06020c1fb901696cf1f4c0058009000e2224445818d079a0c0474183f5124e0d2404189070c7e402449d494b8016002400382c912b21fcc730805f063600ac012802916ce224c4a989370fc240644a58fe50e5e1d544a18669190620ac48786df0dc214fc2678947054208743678e1ca033017c3a28fe590d60cec7f24e618016002400382c912b200ac01380250b4224dc2d785b30b4a243c48f80190a7e13340d281210b2619825b3c00b0012001c16489590fe6017c18d8306931f1dd479d43078016002400382c912b21f5c414882d0fbe1b7c6ed894280bf002c004800712c6017c3e9898f060e255c5b38e83111622343c287830f3639840414e8387da0fcc7414b67931e0c1c4ab901f20322d9a80fc00b0012001c16489590fa61fe43fa895b128e0fcc5cb501990d63f941f9901696cf0c1c4ab8b67131e0024003800b00be2424164895900ba016c80c832112b60a8415f83f3079210d280cd0190016002400382c916662562183c00b0012001c16489590fe6263c80c805f12121f8c0128029054240743868219126616bc415800b0012001c164895906420cb44ad891f060e393280ec0250052403280cc02500521b7c80650078a7e13524c7c00b0012001c164895900be24243f1802b004a24bc195898f070a0e6c1c3895311f221ac15f8755124e250c3fc900712ae225c41488270b4216bc2d286df0dc2243c00c84d1091e251a0c3c18d030d401e43587450fa601740048dc50486406c0418401111a061e0c3837e931f002c004800700be242449787d3131e255c80b9007123e406480d80831b8a100c741501b8c622bf280cc027004a066c0c4811ea02f1f4c80ac88b111a404e3c28783202318cc04150078fa6401c4448afd0f0a020c20084051d05401e0058009000e184431686310c6624ec0418fff0806256a5b3c00b0012001c16489590fa6246c0158027004a16842d785b30b4a243c48f80190a7e04a4601862d099a066c5858888931f002c00480070592256419587e30fe6225c7cc891f131e256c5b385a10b4a37266ec801896cf002c00480070592256444b87f306562eea4c7c00b0012001c1648959112e1fcc1ea8b67004e0094809405f8016) (ReplayFast.packedGroup 6 0x1c2d985a5123e006466788110c5a3fcc44450698222248c02f831b1d21419e3f08962a0cb017c01380290222248c1768423125e002c0048007069a241c64089629e431f9c69fc5f31a7d03f607e905f129d03f649382f905ee04444918423125e017c013802905de0e1420e841b01fa3c8441650638a8a17cc2b750618fc224da82fc111124640b602f802700520d3c1764397872e0b6c124c249083540ae37a86d499770a9418e8cba9ffb08f41c14f61909e1f32746c5150d81333e2de8027004a066c0718120822304444ab8007001600247468019199e247c211892f0b7a3d8444b894f10163ff27b0c11112ae001c00580091d1a00647b0862311d6212c3088423125e24844934f61884624bc493811112ae1ffc80787ef000e002c0048e8d00320c747b087cf101620544ac8905112e40b44134f61884624bc493811112ae0f543ff82a5063a3d84815505d912e16bc414502b999e247c003800b00123a3400c85bd004e009409285990faa04444ab800700160024211892f124e1ffc667891f201e1fbc74680190b7a0c74015802906b2256444b88270dbe401c815505b91be078a826c2a5063a3d82823c289081d0446667891f000e002c0048e8d003216f4408862d1112223475d8289209a256482d905d0222038c8238660a0bb16f448d8027004a04842ce819b1615416e49387f9199e247c003800b00123a3400c85bd054a108c497831d004e00947b08124a09b0d645944e8d999e247c2bb8e8d0b920d648264ebb884624bc493805f00b6002c0048007079a0f3c446888b11f218c431986271d75416611e83ff0705415e0cd8660a0ab1c2c41b504f912a17cc6be4f118736225420d4e8d926e249c4028ccf123e108c497831d0016002400389590b4a3a342e38c4716650e663f783991e21311e499802b00521b7c37386e5188d3c8614681db004a00a436f821c8c3b187423d857a9d1b0b2c2118ccf123e15dc49b800b0012001c4ac85a5124e2014497831d209e225c44c895712a63a340cd8ff320ae3c8482a88889e43017402d88850c9233ec79050579116415681c8b329d1b009c0128009000e00a409080f71d1a01f40c48d710cc2223c0fc879d0f42087264dc31d079e326a829cbc512a5413e49b85a50fde249c211892f063a2ec2803c00b0012001c373890f005600943869006a09b009c0128007024a04a40be80f6907b1be441e4e6f88ba2292667c00700160024211892f124e0c747378959199e17bc3fc904d209d414643f85750c41413e3fc800b0012001c7cc8962a09b0b2c497805d00b6002c0048007112e22644ab895310da0f1467d8811207224ec49b85a5166533ee80d8dc5010610048134ccf801600240038e6f12b21f8c49b80b10b66333c00380090016108c49789271cde25643fc89372096254c3f182cb00ba016c301904d112e255c3138cd3078a33ec00c855518060db42f3504d800e00240058423125e249c73789590ff2320449b504b91323e62823c51f010541161cd87e918e93aee75d808305060e0a737c927054a108c497831d201e1fbc05882dd208a24ec825900f0b4e02c43f78423125e39bc823504b800e00240058953084624bc1cd87e9124e0a9418e8c75126d411649b90450bde02c43f78927054a108c497831d208e0b72824c705106d411e0058009000e0e141cd886d12a541063849040a08b16ec405900f106e02c4382870f1286346449950438f9e20da80bc5c9202d4026384883e8847108c804894ea07b1fa4430500986aa2f3e385901c88472f3c02f80270052108c49183a505dd3e963b588b89e8f1ffc1f282f902f221fa211c42312ae4024449892706421ffc821903d1266224c19087ff001600240038f471f4a241a065c7ff07ca032c17c503d91261ffc81e4f4786a63d1a821c5a1177940f6190870d2079410601580250a7e16e426a503d805600945de85a1200d40d63738966a03f00ac0149028a0132f3c0058009000e254c1d59009203e241a818c7e32061407e49b80b10b661f8c80f50318ae20b7c34a8b32a03f24dc737886ca0130d4c5e783ab004a002401482a1203a30ac10c86f507d207e25e7c927084624ac8048bcf203e247c4ab800b0012001c4ac8953034a0024003800b2032242419083dd055a1ffc013802505f2031c1a9811ea03f002c004800712c6255c00380090016254c4ac8327203224241ee82ad0ffe16cc80f82f6a0531c0435a50258dde311280fc1db004a00a4150821d1f671b7c5994bcf800e0024005900912a6108c4ab8bcf124d384e1ee82ad1fc12f3e004800700164064484892b07ba0ab43ff8e131f660024003800b2032242470987ff202e241c17c80cf179e006280bc3571e8d3fae0058009000e16ec2e485c512763fac483500f801600240038962a01324ac2118927201e248c80b9009129d405e4938423201e248c4ab901711261f743ff882900be009c0058009000e00a41768349203e24da807c957055a002c00480070fd20e44709900f12b2224c81282dd1916002c00480070aca258a812c8930fd21ffc414500f9c26255c1ee82ad0ffe002c00480071eda3ece2dd85c9201e24ea7b6c3550e1620fa7a3c027004a3eca709c027004a0c6c18f8321123e253c2e48fb28847249c02f8027001600240038029205240d470989531e8e)) (q (ReplayFast.packedGroup 6 0x254c44989571fe62552817c0090016001c6db895f01fa0cec0128bcf12b2414c80e86df1a2a241c6679017a032227c484500f81fa206402f83f11bb303b41894db781fa20641038dd912ae225c6db894e9bb303f440c8c032036020a667c20701fa002c00480070b42405c48f904112b240bc00c8dd9067a24bc44b8957199e403a817c00b0012001c820902f12b1410680b891f0b423b7c07e50178016002400389370b4e16c42d98019121e41044a74dc987e6300a103c00b0012001c6e48959040e403c2d9891f01fa16842d28019068237626e4d00f040e168407e800b0012001c1a18dc92012243a6e4c5a101fa002c00480070b62168c6e4891e9277204c80b49238d021e2c164420781fa24ec1038335124541d63c3888a921b1fdc429890c840f001c0058009040e258a839c18301e141be3cc865ea03f1bd45f84b578676257a4a3c5c5106d081e08889430fda002c004800701fa24ec1a18959203e251c0f78817040e04444a1882d060e20a436f86e700321fcc487848f16ae255a80fc93b0222250c07e800b0012001c1a1906e899b126c2cf402b80b600ac012800b099a127c752807f203d41be6488958a0d703b418c50398e1a4072663c27908752d662a5907292770024003800b198e2564837890f207224ec00480070016331c4ac8111128624dc3f5820716b2020e04180fca07341ac0058009000e331c4ac8111128624dc3f582070056009429a84cf091640e2839c6150af941c629b87a896b32d644ab506f801600240038cc712b204444a182071ff141ae0058009000e331c4ac820720d31b7c416506191560102663c111128624dc3f580fd00160024003880d1d22242441d85c90b8a16ec6638906a0bf03f402f83fd11160c4444682872021405e1fe888a975b212c5d64ff98dce20b249dc111128603f402f8c911c06251a103c00b0012001c4b1831b00160024003905f129e3a444848207120e0ca45e7895e840f081c4ab905f129e24ec18d906e92770024003800b063603f4406805f0626031c072893b20c22414385906a840f0024003800b0636417c4a78e91121203f44068207125e0ca448f9061120a41bc83490171ff141be07e8027004a41bc01280290e16087a80bc0fd00be0c4c06380e51276150c23f8fdc840f417c4a7901701fa203418d805f07e60c44189800720d2081c21d817d1cba03c2837c30b0b920492835c5430ff600ac012800b0012001c2bf847508fe243c2e284d0a0d30c6c07e9065901a20e2748c05f1d21418607e802500523ee637c8fb8a0bf0c6c088894301fa00940148c91128e07bc37a821ea0a703f402f87f50fe6251c4ab83f31c0540fe2a1857e82e71794295872482e305c40b9887ea0730c1c49d503387222182812c32b104d2f0e19e80e51765108e07285bd17a50c1e2d28bb08223002c004800717862564088842312a62264183408388061014041501f834e198275dc5b11f2d39863978b06988f0d0c41c41118222253c5e1c0fd125720341a18d4e924f211c430491b81fa017c013802906660bb2088c00b0012001c088830792be03f419d87012039044600480070016246c48487e3022224143fa80fd065620a44938341060e241a493c009000e002c48d89090fc6044448287f5065620a42d0802b004a00a480f870104461e94730491b81fa017c0138029066a0bb2211c755203d05be138816e84d706b40d582da82df09ac20d4111805600a481240fd80be246c013800b0012001c0148927084624bc088892320d203f42d0905f12b21fe4495894305de407c0b78bc312a524ae493800b0012001c82f89590ff203f42d090690fbe24ac48f85c7188e20aa495c927000e0024005905f12b23aec3ef87f901fa1684834892b126633ee373882a9257417c08889230846249c003800900162564497889912a640e449582ad19f61fe407e90690b7240fa75dc00b0012001c82f89590fbe249c3fc80fd0b4241a441445138a2614c256ec45715b933ee0058009000e417c4ac80fd0b4204444918423125e249c1e788f92072414a4aad011111d1ef62a18fd881fb03f449387f9129e200c59b894681fb04444918423125e249c0058009000e03f415688f92072254c3de88951132255c4a7880719f51ef6088892300be009c01482ef070a249c0038009001603f415688f92072254c3de87c710c60444491805f004e00a41768423125e249c4aa8957000e002400580fd055a23e481c89530f8e17bc49b85f311d641944a78351166e241475d861112413aee00580070012241c49382ad11f21f2c211805b0cba19640d3853f028a24cc2f38fd90aaa00624aac0070012002c0888923124e03f415688f92072254c211805b206617bc49b85f311d6189c75d880712aa223432e8401034d40e602f802700520ec4177503381fa1ef43e381111246017c013802910c60e141774ebba0ca256207ec00b0012001c07e906b12b2249c211892f07aa255c1e690691d76300c81c893b20c240ca836c5ef0cb141ae4938423125e0f544ab88071d7503f6088892300be009c01482ed01fa0d3c4a750118c624042803c6030c4e1974446817f034d03f6088892300be009c014906901fa0bbc211892f123600ac0058009000e225c44c895712a6418449b8ccf10561b7c803894302de1ad2667c00b0012) (ReplayFast.packedGroup 6 0x26fc6b9886d20be19143ef83850b42340c4d583ab0e8a269c4198d9680ab35cc02a886c95671bbc559405599fe219c4e58f8b1ae6015c049808f0cbe184432285a1136601542e389af0fee023c0468f13018e2cfc18d8d17193e047c4d1899f05ce330a59fcb3f168d01564e589b30fc216844cd80551686342e4cf83bb1a1533fe7c5807100e601d46b980571376152c43389cb0126023c32f86110c8a16844e18cff210626bc2e389b313361f845a18c98995732ac6a85091888a1f6a433c645136617144d7905f10ce1d14847c9bf08c21fac39789c7106619a43504d7b91a2064a682c3251a0a0cbc6bd508d8dce232a845c2ed01322c82844c44d0935092e125841aa10f051c1c0508580e601c403a85f30c4e26ea841c5a918fd42062f9885ea0ff1cbc4b7507d83b61b12637c7e518dd41ee2238470a0f3051c2f550778b76191283ac75520bf35cc4344f8b936e18b47c550538fea4106372882aa073024404681ef06820882817c72f0f591b6e3e786daa05b205c3ed501d89a63f4426a501986660baa80bc2b9056e28341c68a0aa02b0a843d55013901a1c2c6235011901e41d2807c7fb1af1401e0b38c531fe7005405f4feb847e1caa7d9c2ed05d205947d94fe585720ba47ebc3ad075e019a7e1c2bb0cfe3ed617682e90d5e1ac40b2850b1f6709940334ae18d121c6c1318ae116dd3e3616282c712b53e0e3e787269e7f1f4c1be838302d2095c0334f378aba156c4ad4f278a1a05a40334f0f8a7e1bcc4d18815091e16e47118f271e6e3c3c2388c6d0a163cfc7c18ea90c5e196c0be859c9f071dfc315852c9e7f1e0436d82790f593cde79389a30de6123c2dc853f1c463c3c6274f2793461bcc24785b90a7e388c78784d3102a19e47ac8bb90db21e04754862f0b3a03a40f480369e1f205400b8557088e3a2c2ca86d90f0237aa784cedf0c1a2e3c57283b310d53b7e4368869076a2b92769c5af16653b0e3a883c310d9381e703869e9d7f1bd475bc1ed0da93ad63c983f511153aa64d1800f001a00444ad4bd990162f62748c2a10f653a1673a8a49112e2a9273ac8931132292a6eaca49146a375450f4e57857a1a043e982bb13160ae475884490dea1b4a39fc05311fa1cfa483c99b001e004400689069c170a9418e82f69c0f1ee47e1409f85da027c5904007800e3f5a6f5c0071f1937960038fb4973b001c5ce474d800e1d326dbc0071e112da60038b688817001c2054ce7800e3cfa670c0071e6d30f60038c3c999f001c7934c5b800e3c3a62ac0071d6d310e0038ebe80f3001c03c4c41800e3ad203bc00700ed00e60038038932f001c4cb407b800e01ea01dc0070075302e0038ea8807b001c01e498b800e262a5fbc0071d852f460038bd0979f001c6054b8f800e37aa5b7c0071c0d2d5e0038c40969f001c73a4b21800e3792573c00718a92b960038bf695c7001c62d4adb800e2dba4abc007188525560038ae6929f001c5904067800e019a4a1c00715c51d46003875080b3001c57240578126023c673405580b2015c02a8e85128601d403880731376152c2d087e30aee024c04685cd133602c46708c9f0fee3eca4a1c07500e201cc4dd854b0c2216843fb8b4e926f212c705493389fa13ba497c2550481247e05f82ee92370d1c21a489f868e227a46ec15d0295227e150800707762f4421e46f786422e3a345c681101e1b722afc34f05d5081e003875311ba1d4400383c31cad04460038ed281fb118c22e8ada8107069c32f405f8d021dd436b405d8afe14542be402b86760f9c7024029800e00ec01c82a3054a0a9c4ad88f91026364a012c1bf05520b7a005c3f300130cec1874007800e002400580fd040e009401489570056256444b895f067640e2015c0fd101a2f24012402980560094014894f00b7171437b402b80ba03f4409802512aa15dc088805f00b6002c00480070052253c2e28edf1dc6401c015855f0a661f6c041868b111622343c79010805303f4409800b0012001c44f895f186a0fcc014489f840e03f444b889f1026255a012c009000e002c0128962804f1b9c5994025926601744aa82070222250c07e800b0012001c48d89590fee1b9c013881312ae225c4af90191212247c0128fe4923f0024003800b1236256410380fd004e204c4ab889716ad009e088894300160024003891b12b21b9c4aa87f70fd6333c013831b1055227e44f8206804f081c0058009000e246c4ac8027125e227e44b89572036020c80a4029a026222a013c00b0012001c48d89590222250c37389550fee017466790191212009444f8906804b009c01281a5023e03f4012802905420864185843a923703f448d891f0b923b7a48dc009000e002c81689090222250c23089550a861fac6678f7e80bb002c004800701fa081c4a9805d125e22644a783430012001c005820712a601744978899129e3a4448489370222250c3f2870b1fd620fa02ec0070012002c4a9820701fa01744ab8893129e0cfc5e7405d81fa246c19d80fd07e6204c4aa857700be017402d80070626417c1e484371f0605f40784955801600240038019199e081c07e8025001600240038db712be3454483833b179e40744ac86df20a625541f989571126405c4a949558012002c0038db712be03f419d900f004a00a4150821903d62f3c4ac8207205e))) (q (q (ReplayFast.packedGroup 6 0x418e42887cca0bf0c7c7f0505d80aa003c008800d12a540e624f903389a2134c2818470a0470624585500f808a088a7f5c04504413f561438c5a9fa303b42cc4c5b80aa316a7e2c7fb1a9520ce19188329f5f1fcc7d74c6f8e2231ba6c7c31f1b1d1d3e39a874e924b1fec4924bf78f9e2fda6fbc2c31bed1b6e02a815900cd1b5e36d86d6921b225c48640fd8fee2ef2010c02101f9120e01a84829f7f0a9c7df4d4b9092352a7dec5af211920ce3fe88329f5f1f8482e4f8b854e408a7bac7ed1f893bee3f78fd4928b251477d4acf909a2b3a066c7fd019924e63ff89389b1f20146c74f458652411230ec7fd0c391bde3f186f68cdb1fb4336474f8fda1d3a759c52b1d652496337892497ef1f545fb4be790222f9a79cc767201d3afe3c08ebe9bb716946ed4bad8ffa2eb2794c7e720c52d663fe8b58860f1f8418340258fda0092789c84b1f5d35f644a8d7c9d6320547944e018fde3d121c7c7ef071d07ce34281f29a9321346a44df7903237da6b9c84d1c0135763448fea8d171e1c34544239032108a180c33b0601040e40381029ab709fc79c40938a42024a497c1b1125d354e0508fbc9aa30154007800d0022241269fc055001e0034008895e985f30bc69a4d3d814241ca69ac055001a0044007898a9a6307bc54a4bdf80aa2f7a62dc00f18b5349640683451ee9312e1cd83291895345e1d5886c9a1706f422a86b49a0f0f745e64d058026073c5904d038fd20e6c67fc31d1a4933f6222846c99f70e6c69f4ccb8fc605d2661c585106d32de40982bf07fa0c42655c2b71032039419b8314983b1fbc60e4ca58b82135264fc84710bd306e4238c1a990f02c418f82dc98fb06f45984c49869a0bb260dc7e920652ec63ee885e97470f547054b8183b62e025afc4491d6106de0db81f893a702a417849cf847e1c9a4e5c55516bd271e0f383109387004c06149bf879e332a4dbc0cf13670a9417d49af9fb63f4426949ab815204224d1c6670d8519161118221035e0762049c449093502463a2886880ab01544d9408f8fba2092046c7e900eb0e6c15282dc80e3206469840578c2a31fa02ac055139e015c04789d300e2224c32285c9139501c64db80931356023c4e9805700aa273c3f386450b92171c4e589af0fe601c2039c87f02ee15f2038c091011a01cc0388075104a2ef436f86e50dce0c6c4e189bf18d2088c4d181d5064205d24dbc5a10c89269e3f3839f133f17f4431409380ae19142e389af0b42023c4e9899f13961fcc02a89cf112a1f9c0498d0688bf1f9c2fd845f0ad5267e02b85c90c89266e44a8867908221fa049c08f13a61fcc02a89cf112a015c3f38093136e16944128bc50dbe40e44d14093811e274c3f98055139e225402b87e7012602342de8d0520ba209c4d786df18351a9e19282fc811f023c7c580570c8a171c4d785a100aa273c3f386a710ce270c3748d09137d219e35380570c8a171c4d788671335023e02a89cf0126023c2f790850cbd266e04880930f5e1cbc4b78701137d219e02b86450b8e26bc7c5847f0d4e1b7c2e489cb0fee1d9469a86c08d4f3e2c02b86450b92272c3fb85c7135e024c0488d5d0f61015e02a89cf0122219c2bb80570c8a1a9c4e585cd1126274c4cd89c30de61df470e499b9336015c02a89cf0d4e272c44989d3113226ac63e88670fee169c3f38d5b1336015c02a89cf0d4e272c44989d3113226ac63e864510ce15dc2e687f70a86169c3f380930122023470e87b30eee31244cf8c351346033c2bf8c9908ea1af426782fb0d560a946528222933f01544e780570d4e272c44989d30122191443385770b9a22644d58e1d0eee271c42180930f661cbc3f3808f210a221c21c838510c91a9e02b864510ce150c4cd85a700aa273c049808f0d4e171432f89af0c22267c4e9889513561c2c6a8809101261ec43d985430b4e1dd48478f4f19f9267e30885430b4e32aa02bc867133601544e787e70126023c3228c9f13a6015c3f887f7100220144e589c313461a9c2e2865f135e42142a185a7133d015e64f89d31336219c2d38055139e1f9c02b89cb1902354c5d84057993e274c43385431336169c02a89cf0fce024c047807300e201d4353865f00ae184484289bb108a2bb42be89a3018e269a4cfc56b190e11844cf89bf06721bac41c49a79a7a26ac6968ba1133e269c1fe8ba2993f219c02a89cf0126024404787fd108232dc32f861110f61d943d8870b193d32de3538c9f8c8a219c2bb85cd139601544e788410ffa266c2d387e70122023c6408bb1104a26ac18d86df087638741e68765161d322619182a51065312e05882d8819b033430f857c968f0cec7014af18aba2bc259fc1cf05dd219e4db886720ee272a433c99b00aa273c3f385b310ce26fc59f8f8b13a6224c3f9882519221b7c64489c290cf266c5a38867167f16cc02a8b3f139d2d1e62589b700aa273c3f38093011e01cc0388075070a197c7c5862313a626ec5a1c8931a7d2cfe7c58d8113a52bbe423838d10c1219e4cd831b065a267c0ea8cb690670f54577469d89da179202ac64520be1cbc43389cb00aa2d0c4cd85c7135e26cc3aa8745137e20cc23086e70d39015643389cb00aa274c3f986450b4241d44df8b3f0fbe26dc2dc8cfb135d2cfe6b9886d10ce272c32285a1137e1f7c68588671396) (ReplayFast.packedGroup 6 0x331631687f50fe2290c5178d5114ca33144e5859f230a29fc2ac9187152e222428f8de5226e2e3c32f886d231305840d3518791320e347904cc596161fc46625185a2ca167c2ac8904a3070044006800f0031460615b83350b391b268938d350d921f542cf517f91322a5a739c2b70fe2144c18c917f03ee316c3c88e72a2ff1fd43fb8c0314e545f60fb8ccf0b3d457e45580428a27457c07587f10c5a144c4444de5a1e245d432f45138f0a1e0c6f244ad8952144c256517b8806300a8bcc2b7066a424a8bbc403111d45d60b380bea2e71a143418038a2df1b540fb8c2ea2bf457c8b9840322dd45ce3fb87f514e645c68b687f1111545be3189094a2d70fcc44751678df61b5a8afc7f10fee1fd4539916d1111457628d84989de70adc3f8833722ba457c779916701c245b48b78de522d601ec0fa86850dba149c444516ba2ce03848af87f1056e0cdc8ae8ef322de3794249916aa2df07dc2018310a2d73bcc8ae916701c245ac8b6c7910f2642528b5cef30d06459c070915f22ba1fc436e830b03ee39cc6f251679de60cdc15b859ca2cb3b1c2ab859e9de7457419b82b70fea1fdc3f88a731de6039420184051aa2459c8b251698916165a8b3c7f50fee29cc31f85bd0b2e14a481d51658fea1fdc539915d066e0adc3f88ef3080a100c6a8863f22c716f477c515fa2ba0cdc15b87f50fee1fc406e8315062610145ef915f14e6156431f859f22c314a4444515f8fe20cdc15b80dd03de0c528aec7f50fe61fdc53d8a9903de32aa8adc3fd112143e631490f8a2b31dec8abc2970f59455640a87d50d96166a8a9c353034a048a728c6e11ca145462a187fd0f9906e63948725037209027d2c76d1f49453e19e8bb2a29b1bd4748514b9b8a222c3c190948b3b07bc40b83148b2f165c2ce45d98be617628a4c3b9076e019a8a3c5e70bca04fc272806691af0e6c0b787e905b60e5c0f188d703851afe44a884107aa1ffc35f887c95f71f343388afaa28b1fd43fc8a189f670cd415b8fb2a287450c4ed832513ad450e1978327141945064f4832f148944fe428884f145544f60cd840501c2063a89dc86d10d21d6c0034ee98daa3ba436c513987ee409a11dc23b001d22ee3f988baa26f1f640e583c105dd44d63c9888aa2670ea41d3806696f70ed41d980669183185484142518fe60cbc5bd424d8fe62c3c2ba88c0849709441254249849a0922898c31b104d44be3f287e913fd44b63bc877b00193c9e3ea87cf1595015602a8f269e7f015479f4fb380aa3eca7f2c0551fc93c2602a8f089dbf015476f4fc380aa3f0a088c0550221001e02a80069bd701546f54de580aa37925cec0551739355602a8d548e9b01543a64db780aa36da5b4c05516d1102e02a840a99cf01546734c3d80aa30f2667c055199d315602a8c54988701546214c4180aa3102007c055001d003602a800c802301540084ec780aa3b1a5e7c055179d37b602a8dec971f01545c74b6f80aa2dba5abc05516ad2d3e02a8b4e95cf01545734ae580aa2b92571c05515c5315e02a8c5695b7015456d495780aa255a4aac05512a9253e02a894e808f01540234b0b80aa2c2a033c05500cd250e02a894280b3015402c48dd87020dec0c288dca2571bcc3bf9129891a1b5a893c05518b60034008800f007a1b5a892c7450e51448e2d48d28a24309840ec511f86823bca88ec055000e21ac13182ee9ea301540088f509b57015431d863d1b55446e4458fd506313ed602a81d51f693f5e02a8fd6a233098488bc169078d4456132826305e11d4602a87510e4d444e2ca859f0b8203ba811c055102e0c5436c90230da9444629285550bda272c2f2815d2131443e8868aa5108a2a1a886c84110962a12885c72b0e4a0a0c120510780aa003c006801111f13b0e02a8ec3220e0f045c751098e4a1ca434482810481441e02a8ec30c1a36da761c0551d8621a2882ca45112e2a6a881ce851541440651188971465338602a8ce0a1ff01543aa8e0916d120f6404883ca1fb148422484eea1f7005c2748242a1f3015427280670c0a04e42f34b498df62d2287bc0eb06313ae60e48eb8a1eb0b1c1628908a1e7126400a80f0a133060c84c50f182be069a877c6e90da931ee2d786e718f543b63708a00a1d7122c2ca50e98ece280a7f5c70d1fd5439e19389f0a1cb14fc32d50e39e72280a870c2a11c21437e3978aee91af22d446b50dd8ff22bda86dc405080605d286cc1a50cc1435e18389faa1ab1c343d950d387ee0fd40ba50d18c9210e2867c29f0879433630a8880a19719a464150c980aa1eac3d4829f0a7a2e3c56d8872a18f03a403b50c58e5e36224d7c215135d430e1ee82ad05fd430606d8076a17f015432781a3169e1eba85ec1eb18b942ee0f4821ea17316ec2ca50b783ee1b5285ac3dd110142ce2938bdea16311fc3b38bf295c3015427684e5027e051c0338ae100f142be2f98d88a15b210443d50ab98fe2802854c5f319c9429e2d187fd0a86199c23f86e318fe21dc36050a588fe2fca851c5c506aa40227edcfdb09a6110462750a193e60ab44f8509f89fe13c284ec189080d426e2f685e502ba052284cc0a10291425e02a888d2046222284ac055001a3792849c1eb0621423e0b283caa11b199c66c508590a61f32839c40320e541de31f90758f1a2222839c78f1115)) (q (ReplayFast.packedGroup 6 0x7ca4cbc2c3001a07dc87b481f858201da3fbc0e50b7a165c6018cf5080a2c2a3fac0e5067a0c3a3e1c785111512466f287f509222992364c1eb0631162e20184050021161e0f5830e8a271bec2448ad08923161c28987f50fee1fc424889fb140207bc36487c30d0a162c2c747c38fe2161c28984910fea28040f78ef68d93144c24885870fee27ec3fa8a0105860b0448484950d9112462c385130fee124418d832b065a1f0c0f7881f147a27841f9800b1f7e45c240fc1ef0fe2207c4ed80e5062a1b2424a8f6e903f1fc40f78cb707e631746fb82c10d9212544cb47c389220cb4195831b0b0e144c3fa87f70fe229cc52189e707e603948a78df7223e0c04160899722ca3b1c62b44918fea161c6f287f714e6124431687f50fee29cc07289e70162161c3e187b5186a290c40f8f31145d207e3fa85870fee29cc1fe8c0289231fd46f287f10b0e1fdc539881f09220054316918722c2126a248c7f51bca1fdc5398587092210146014bd59f16279a248c7f51bca161c3e187f10f6a2f543fb87f51bca29cc2c387f122f600442489164903f1fd46f285870f861fc43da9069103e2f5648282c103ce002c18c831514860ff41a08a2f13ce0e1c63a481f8fee1fd46f28a730b0e1fc42ac906b103e19045ea481f801a122c40f506b8586100c0f590f6a0d31fdc3fa8a730fe2155c24385b90b3540ae201888a9ff31e448944de58b0e1fdc3f88ff9180607bc77b858b880a100c6f29137103e1f5c2c54ff9972e100c20291830f223f2631888889f7f1014797c0e1061d3bde3be902a9c4b13b43924d638162288c7df8a48957f125401e46c98fb21f5c0f787f10dba1b24076916c903f461c31f800c8b171f540f7858b0b1e100c89b91730d9318b42cf458f8b160c6487b916d22e6469c01c458d8b6616bc4ee458b880a41aa2c3c5130fea1fcc3fb87c30fe21ed453d8a991412161c3ec918b14da07d42c5831506320c6c2c7858d23221b245258a37070e0d04797458f8fee1fcc53d858b0fea2a642c3918b03ea1f643f883190faa1b748cc85970b421b6436f83150636155c8d0882c8b171fcc3f887f515321fdc53d80ed0b0e462c0fa858f2365161e3f987f515321fdc53d87f10b0e162c076881f03ee333c7128c5a903f162c3f987f515321fdc53d80e513de2afc52e848f103e16cc5364abf8b161fcc3fa8a990fee29ec075917301ca27bc07687f10b6a207c24b8ebf2129207e3f887f30fee29ec3fa8a990a26282440f8d631496162c0759173065641a22c5c7f10fee1fcc53d85870b321fd454c859b092a3cb42c58319031a125c2898a091ac6292c1958ef7157e24fa77bc685001e0fe41408a371dee06ea55fc3cd0f861ed43df800d07f228dc1c382dd157e0d8a2c5c7f30fea2a643fb8a7b0b0e1fc42cc81f703ea37aa2c3c7f30fea2a643fb8a7b1ff2125479685870b16144c5048d6314960cac3e187f10f6a07bc2ce8319068227bc3648a37070e3f22364c4971bda0fe41fd86c89ff3168428987f31412358c525832b103e1fd454c87f714f61fc47fc80eb22e607bc8344ff98fe61fd454c87f714f61fc42cf8ff914ba1bec8cf4ff98fe6463c54885a10a2628246b18a4b0656207c7fc5199a32a46628cfc1ef19aa1b5c5689199063146767ea86d8a31f1fcc3f887f515322ace33c8ab2a31b37ac2cf4d638fe61fd454c81ef103e46b43f987f515321fc46b187d72339358e8d687f30fea2a643fb8a7b0fe246c48d98d63232e0fbc3c0919f231a0c626b1c7f10fe61fd454c91ad0fee29ec8c7833d13de0c6c3bf912b1ac61b5a8d9c6850dba1dfc3c0800ea36303b41f88318a35b1fcc3fa8a990fee29ec24a8f2d168e464624b83f107de46426b1ca5d0dbe358a8d3c4950db9467e16181f707de43da40fd1a70fe61fd454c87f714f6144c40f8e85233e0304061833d034a05945c1519f81d60b0c19d859c99a30f9c1be481f8fe629b48d380a9103e1f043da8cd10fe6469c3fa8a990fee29ec28987f103de467c8d091ad068203140b2886ca31f0c5418880ed07de463c24b9094a35f07bc19d86f5235146b6796831501d624fa8d5c0eb22e546a68118b46a34f1fcc3fa8a9903de144c50487f714f61f0c3f887bf233e3cb48d0893f01d6029c87b859d02560f3419d8a4b1d0a3c247aa8a36a3431fcc7968a6d0fea2a640f787f714f61fc43428b4923422a448d2c6ef2347072458f51a18fe61fd454c87f10fee29ec0f786851692297440f851314121f043da8461234603948d051a38fe61fd454c881f0a2628243e087b50b3a0d048d0cf7f13dd467e3f987f5153207bc3fb8a7b0fe21a0c24a919d8dea1b628cdc3bf15c546660c6852b0512465e0068011127d4656295818d0512003a834d0690db1461e07585590b3d144e8c387f30fea144c54c87f714f60adc19a81ef230203ac8b986f52045464e1f88bdf056e0ccc1f79095062946460079136a31f03ac1858ef3231b45cc36e518b8ab2155c49f51878fe6144c3fa8bf515313bce3bf87812129144e15b87f10a26101477980ed066a0c4a8c2cbcf0f593bce28984050fee1fd45fa8a729ce71df44474cc589da442a5fac2b7066a380a289c7f50fee144c5fa918114e52fd6739840307fa144c5fa8ef32302331289bc495092e003401e4de583ea1a1400787911c85) (ReplayFast.packedGroup 6 0x1bfc83d4e878aba3a1c0065273830a01dc2ae85e6a0f74964939846c932712cc46589929d93285c19389e4932731b48ff8ec9132648c42f28eb30a5641ec0329108932731b44c980110bd611c43ea927380ca442a764c2891d924422938c93f24df184491d887ea4db003429190798aba41e246bc26b11ad49ae5039269a08227b2933ca5d14122a6482089eea4cb499453587ef140d49963f487e713f1498e4498a6b14f22a5c52d90838a86420a930c5bd1aa5497e24891cd154548ee31291870022003491d905c811f1244047525d949a16a452f525b8b521694526525989fa110c23644b38e0212ca92bca33140a0a9c1b152558922209a929c7e10fba29aa48ec2b721160c52000c00112393d561538f54a4a329ac1838a78a49f0cac183524d954a1fec54b524b948a3ce4521504b94da292c50489ef20962a8a924c081080d491e15b82eca47344bc91c50e9a1d22802858ca8d1536296453b90b11529491650f9243940e29e46c789eca48328841908a08a47f2a4453d8a5d214a2a6291ec767110148e654787ed140d2ef62488bbca46f110424c521d9466306c50251d79126475a8feca9d0ece2a5a74ac34d05d512ce43488cb096648743858e9518da47fc1e692392406115436f92370c2218948c3800d20ba3d448e6889323f948de6368af10bca48dc2ad8953127e48ee4498958a4733a5463691ff079a0f9c881920308aa1b7c91b86110c4a00347a8849123f948de63686df15e217942ad85552462258c4ac9183244e366274ad20318da47fc22a86df24660044006905d123223fc3988e94a46b22646cc4aad955a287418e8a46955b2aa455651e394760c9450844c59b3216bc52744b3919648744348c6d23fe12cc36f91e30822103426289932462472a262c4c118da17ac3e887d90ab615742378039007613128f1cc6d246611544c991e2a46718ec2f292318ab6157403d51e3a3c617ac2f48011001a2f7c82e87d50fa2221c48c88ff0dba31ba4c9c011001a264c238522f8c4a004290fc2a722a1131618a84c5243d48b63f587e1151948ae915884d109228c2915ca3710a22a7a913c491244e2a8a914c491152a1fec55151f9813647e2913c7fd14ed489653892239fc22792910cead146a214454e521f8852198a898d13104314876144827b09821eba90dca6b1b3229e290cca57242f16bc53344c18982140c23952158a061eba909c06300ca0f1a259c4b3088211ba903d2071442200c54c5209a4121f743f48a04a4132a843f18a06a39f1fb434f51cd89221ffc50e48cba39a005c46592090cfe1aa4908800f028a06342f48d9b09ca473a908c2c5050a483e11c81baa413005c900c70d08dd47f67b5887f1d31474e8a18826a37f1f54438836d0bd53a6674c8aa49ed7474c90448cb802e004c46587d50d4a11c463680631ed61792465d1cd2402130426288cb0d5247f46cd9205237e003a906ce8f109a28d2902c28905021c9a8fed1fd240a06340078bdf050206ec3ec85eb02ae198a905c7dd0fce29a2902c5e90272003c5ef828103761f642f248cba39a4804259801708aa11c463691ff00c647f4009800f02920a2439292050bd61f442aa81f30e1e21a46cf81bd079a1b7c90188cb1d1e48268ee8aa4a40f1fec3ff8a189197232c34f8a8f1522224c54648cb9b3e480c34f8df914c629c454888cb0b4a476a902c0130292189c2f45203a38e2a3c3f58a6aa403005c237846d0cfe1aa403184fd23fb47f48ffc18d030a17a28fec013001e2f7c0a482810bd61f640dd51fb880a100c00751f982b205228fbc491104947d61538baaa3e7155440c8594a3e30494093815f0185479624891e514ed3aae3ee8eaaa3df155469151ed95b621c28f5d14923d30ccc17451e79452150c51351e58922200454a51e38c7617a28e8ca9f154a31bc5484df9a3a237e453d51e1904a477e3ee87df151d477642088491539440e8a79102a3b72a6c79c8a94919721f48ec88cb1e973d2c54d51d995161d9c54441cb83963f928e6c7012399475e54d8c6f151947563428b129bf31fec6fc4d9f9b3e2a2c3378a88a3a721044218a9ea3a320046fc51cf8e0e11b28e6c625002e11bc23884c50a0619628e5c6250bc9472617482ef069a02fa8e3c7e50fce298a8e2d1c5100a200c53951c59426200450c51c38982131432c51c1892228744028a7697cb203c5f251bf8c5205fc32d51bd897e46ee281846ca3730c6c19083151d5146de40a859aa36b2be417b51b39082224c43f51b180ce139462051ad850a103a8d2c183014203da861c7ff2185468654b85f314fd467e03180650791465e24886e113451a762ad869c9f2307541a382f095c73e44571504189220cb4820518f8b3616642939088a31718bc3159187801e465a8bdc29507de10ea8b8c2a10dea08828b6c7df1931459638087a8a2c30e148a48863229f39d4523889515454516672856b0a8a29ba894c1c7217530c629f8c30a1df1c047da4129808a171c094506b8fb60aec15e803ca0d31f5c1764f6f8cf21bbc3694edb8cf24692763c1d105e137ee6918599092e038c84a4de58c5a223a65bc0df0b3d1fe633c90ee8fe704b476d4491892245146fd87f30ff2265c5104c578d0a1a0c4ad49978c5a35c22c7c6410c7e265c0fb858f0fae0b0455f86dc8b1f07dc18c858f0b26))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c380806308e53d76248929e8d534be443d44c1853210e21bcca9514b229a44b58a7681e3225c51c8a3b147a420c521404f90d24804221844702e6156c2f5813f1eba005c02780f10c4e440c91d829906f24a84281864f226610e21bcc3790c4e188c91380172476440c14c86110dbe13043d787652516119491f926321610de631380170d5211a40339103247644cc1bc40f18c4e03c25c8cfd706f50de611792e086df28741ea8a46842713148f040f18dea03c208ac5a9147903c690084430ab617ac7ae844702e61c0409f80f1057248a47b58611009e115436f862500220a5c1b7837b1fae476c8e8410f8a3a14ac3d740f1a402110c2ad8f5d0e0218443128623002248a44c992010886111c0b98f6b0ab617ac09f8017002a013c22a86df052e084c1b7837b22424a948e880f106f22e44281913281e30a5c36f81eb05161e74413831b061e0864078810f022a198a1bcd2a52452264c95f436f845e0a0c90a806684270a5c9148f6b08aa1b7c1b782bf06f24a6c109826700ce476e2818b908427264c36f8213086a4afc8ed41738ab63d740b992c300214c8e4038dc4a643286c53a8fff13d14c7e403888c9c730b1471c530f858a4c3a944c78525114c7650d83d514894c6e11981baa6332a6498bca5d14f6288498acfd913dd4c4e52183d514314c4652a8a391942283a987c23f07052fce3b28bf2a61b29043988a44a3b7291c8ed83d514394bae0a292eaa41f483c0074c1194aa16a4539491f85720e94608891ea3631ddc8d852ed8c4e1962078d2ed01e14c2e0fb8310a6130bbc1748351017d252e403894aa60f3a3c43153059d1e218c83c8a3713e635f451153039476366451e5301a0f24b544f952ff81c2425297eca37153e2a645108f35259d48063809200a547184432e4fa7a5463e9c2d68a4ea5f321fc97c928ca5f7316c84a830ea5f31d9c97852f78b32149c24d52f58aaa188c2f252f383d60c6c18740a1814200e2799cf33146d4bc651783d314854bb60c592eca5df095c0dd52ed830617a279acf3514d94bae31485e8a5d3193c21c52e78f3a197a972c6290bd205ec32f417389d605ca971c23125c30a4413352df807200ec00452dd94120cac52552db9a7e441c7b89186a5b30adc19a82e8a39713ac8e552d794e62bb44f3526d95da27a21b2c26f14ee29a42d389ea84df49b452f85ad13bd08b61b2836304de08b296ac39b14454b4e3bb888e9c33056c70c4bbb89222eea968ca0f18fe2862967c66f15794b36905925315414b165088bc5147534d69628a1093170ab450e41f39a6a07cc4c552cb8fda0b72964c09900714b1e3ef8a62a58b0f3c51d52c38e4a0a0c39552c186420cb44eb52bf9552209a95ec1e503754aee53c8a6b140e32744f652b9828601da40fc2c3103d4ade54887df15454ad651183d514154ace0ce8fce9817166c04c8c0aa5631a2411d8726a55f04e40a180671e2a01da956ca79152e31fc52d52ab879e287a850cdaf21414aa61898311007207c484a52a787ba2842952ca8d153631bc55052a393c216a44ee52a18f024a2294fc993104d1b2640c86c897232e443d74aa995522ab44f8529d946a0f7450f529b93263a6294cca2d07a6290294bca3507a6292294ac76706d14a3651883d314894a2614c87aea50700340a45271989e1962917c3cf14812aee312852c919720343ed45e3850209ec133404fa51a1aa42f192710ab62aec46584410886013c284860500ce4a0c2ad85ed06ee0db413387a725112aee22384430ab61cac9028abb06ee17b40c6922ea52720542ca5291942e0c844ff528f846e1caa946c04f0a124a2e3868472a513099c352879f0a5a0042465c18d11954a1e40a87db058e0b146054f1f9e3e29c28f7c63723de2c2c67a51ef8c6e47ba8dfc2b9237d49c60279271189d4a160c49094a4fb460c6c7890688df156c00a84ed08dd178e2f1927d009e0634941c6250c8e1a9400852818c0a019a93fca6b0a8629e293ec04f0bc600542ad844308dd49e6533927914d949ee50280b10ad9499e4499266a4f33ce4532527782ce05a41774eb380fe3aca923c335248d49d651480cf13b1178e2f1804f24e31c1c629526f8fc61f844fc4429885219828f5c2b723d549b62d985a513c148be2958010a0f706240c280770586029a83cc391071a27d27abc50908e53ace04084109327477c54687e5154111be23785ec919701fc0c28d9b0bd9178e0278c4f0982178c0c6922f0d4b09ec14487ae8bc7013c6368c4f002a11bc2ad85ec896705fc330446f82ba06140a4404f8966264c23786a5009e3d5c1d983b506d6019c27e872a809f12cc23786a5240a264c46583cd009e41ec0c6926d0bc61bb43818467245241e449f45e3a0f606344c984b308de1a94902804f11960f3492c92750a564664008905d10821bf4759404f88de1a944c984b320f6221c44292750e4e178c1b9804ea0f7264c259846f20f61c1c92c51bf9fae0bba83cc953108249ba237c9930966232c1e68c6d23fe41e483d927124ea221c8cc852b002211bc8df872b06d621c2237c76508de01ec4a9870916223d4293ac7250e521f541bb85eaa4e30a2455d8078a0f717942f487d506ee1caa759c00d1ea2124493849938966264c3529205119649d40c68eb3002241ea93ac4b313261a94465869d20f7) (q (ReplayFast.packedGroup 6 0x7448e448efa45218444c9935726fd12b645688ef008212b29bfc825042616847d68f5326fd4d5e0e8935681d303a45a787490f461c343088db5a502196432f81a102ae36d42e6538394c616bc8f051318e1a071c15d9377032e04e432e85e70aaa44c2074c0e9009e184438089930e1a48a436f88250b423eb4940865d275a068403353778d124cf4743ce87001d274e0de89d2998b005c3438cc4a5c715749bb51318b9a02ec6244e878ef64ac2074c701245203a438693cf14a524261a38c1927a60bc49ec80be81d303a4484870113261c3491486df1d0e4e0a133c1c5046a099a743c6110d3a0a7436f81d10416050c89888251e2a16843ce86588417074414e806100ca0d1c8a493d527a64b8c1788e87017d050e0e8829d0aba179c8e5809b0286003489682310e4e41a4923820b062e0a2a898c037007644c2074c9090e02264c38692290bde03a49ed93c8a7072094109938326fd4f6e2f7829d0e1a1b7c9829307070a4f4c7d68aa6a7b3067432a912d0f5d4f4e1a993d1834a10f256cc68709da25ea074c6df24521c043868909241a4f240e8829d00c20194308899322c203a4133855b0d0e13b4118933d0bda3104008879d02f62b6433040e983a20a74032920d0c22264c914916104ce08d411893d10aba4f4c2f684eb0126003441282130b4203a42cb53d7945e2e8452153d5833a30629e9c2bd01360bba9e8c8f900ee01ec01b803b174208641a38d3e9213184448487a30e922d3c9b7c13f25024ce49b749098e0224243868a5324524f3e36f8c8d991a298a9e6c4e51ab94f2e0b38066a78f1a1c276933d05924caa484c70d0e0248a436f890914aa2994646c5af154d242602786110e02264c38692290dbe085c4849281228e15541094909a75a18444c98237053a2b7c9e38c8d15e2242434481c5058a3c540dd876503b6465a646c23715be17bc64653c7a2664f1c1864c8d991a4f2652d8fbd14d532364208c8d147631dc4fc4c8d991a4f1e1339087038a3ef44874217809e4eb48128fd700ce085c9dec1a318314eb629e93ac842f4ef410882171fc940961d6829d278d2426484902512bd084e109925d10494ef615c93bd1fae4f1c0339281027e1a74578914707021f4411f828124e600e401d8b6d081d4f1e11b81d104cd4f16003886ca733255c523534f952a2a6c3b390ac9c4b310c4ac86871c4924060a382c7269e24041c18639047a0032621c689058a310a57fc53f0c4616e49cc8aff0cc21dec0ce8f50a7870b1c9a753c187d20fac7a84aff8ef214d42458afea77f0fec1fc8f50978720645e153bd85723f5c9db53bb810e022420f5331969e4cc29dcc77b05320fa485f8438a76f0df41bd813f275d4ed63a3804f27594ece39e839d1c514aa619982b71032122c24391931bee4aa24c1c68713054ec629f93b10e923e6a9d8c06703464d329d7c23700cd4eb63a384e50c02143a9d5c03500661b129d4c6030121267e1d1899ea74f118c39d8698a74b180c89d53a3834a30c29d0c3ab10e54e7e0bd939d82ae069a9cdc53f0b7219629ccc53f0b72188c7cd92810cb13eb62c68fad13bd4e5e8c98312a72b1684940865d0cb2068c29e8066a72728942d78a269f673ecc90992d8a72328bc3b38a30a71f289c1b48a3aa71b01fc3148da0a7171d549ae538981ba00e29c3c0bb05e14e1633886c08977167c25d8598a707188c8f9538182ba17b28f9c5a1103215548f98599012617942f6860521314dfe412882726fa16bc9bd537d93ee0c84507537b93f20c8450853798aaa224c940862312a64dde09e85e6895322a447884a8832b065408453758b5e29aa27bc391054e0d82254c4a9095613dc2985373941e16bc50853718b5e27e29b7d1470bd21f6438f8380a6db0e9c12c837aa6d70f345884cd1857e33421b7c36f15454ce60b0865ea4674ce491953698c762bf29b3ca5b08fe29e29b2c7830f5d4d8e0eb9280a6c30ecc4aa535f879a35e29aec60310d14d6e1fd83f9001d421e1639086a6b33f5c1be5357904e019418d8fe4a66b0ae40a3933515e14d1e9408af10bce179409f814500ce168427084dd253e01e49a35355a502179a9a9c55b26a3179c2f2813f09c2019a9a7c14715e23f2c940534da502132632f84c90cb93d460068f50a6974a048a353498a86448a9a3c00f002200348c185a9121d4d1618c895aa6871f641c14f8d857e3e32164c77b05914a063009280a68316f486c533f8126167a266c011212a133299ec4eb0ef21c9299dc3e909814ce6273807aa66f139c00853358bda13fc7eb93339a660e0414082429f2b16f47ca53319f36019a997c26107954cb633e867f00714cae2ad8011028a17b2994c785111d4c9e523839b14093a7e74f8f32a64b124454a880314394c6679a9318a6133f5c15c9308a5f3202c85c52e18caa10e25c8d1bf057209545c852aba55628d2963c783111d4afe3988a40a53f00f401c8596a5170a7c8998266a4c744cc1bf4e71900239c26d6cdad13f21fac4ff523f94aa16bc532404f809e1424380928aa47748b49638a68a45f18943148010a42b0dec13b8434809f1c2c02752018b46169c4ee51dba14e28e28e8c2a1067610ca027d2010886156c02785e486f3498c1bc513594d2150c53b50b1901e44d274dd22f1459013e3869201009e156c22185eb002a) (ReplayFast.packedGroup 6 0xf349e083f113d628cc6668a1c81e30de44ab88270c461844074870d01e10de6413861101d2188c3868378904f3c6c41391090e1a21a43d18db515c944263ae88689ea714fc264865902f6171c0d34f1b904e1c0491d80e91126440c54b8a8f14d6199c8e48f1b22121c3452d93951ea647cc8cf853d1c5a197c7ca819d008e49a428092f4a4d30d1c29e870d14b60a8436f804f0a1e1ebc26e8fd5043249760de8b2ca3e7118436f80672292068c503865f208214bc7bc89ed1f2a29e27a9c70d272a296c1508701151e2a5c91d86df27a627b48f981a300ce14f47168f530aaa0a841a3843524ba14042f2525d8a7a013c28787af0d4a13743ca51f3854210f418d916ca2133c6c074889323921c045478a9714d6440c41386df11de1a748f9806714b64e540d18db508c2197429787a30f3a44240ad85e70aaa49a2884d1030542068c9e984390b9a44242aa937921f24dda78dc0e9112647243808a8f152e29ac881882724761b7c032925d0e1a296c9ba84611e364524503904113da3e5453c926b9c5a14bc7bc4f1b94b62a7414f8f1b152d49760328701151e2a5c535923b0dbe1d2434e91f314b6082c9ba8461140e497412b926b033a197c3ce8727255e1f542f3526b94b61a743a48061152e4ddc4a9855d225a472c2f387271f36126c84c87cf0a5e167c934cf7914f1497614f93d324d147ce26493b1033a1de43bd905ca39303a44498a972206209c380923b15e21c341508a5b26ea47248f9925d0a7a38b432f855525ea06749a8850109ba254c3d7905d058a08e4144837b1f2a0e94935525d80ce04fc6da8da10a3217a28f9caf111de1a748a380672266254c3ec813f047e0e028e4c0e92206224c3868a5b26ea0a844138701152e48ec1d393d313da47247a9d041140d209e30188270c2203a44498a9714d6188c53c896b0e1a296a646d13307d210e2413c6030e021c34413923b01d2224c91486df22062a5c5478a5b14d6180494082a126ea199c2308c8d153a47f47a99149140e41044f680d91ca229e42118a1e9ea7296c78dd3d3008e27b48208a071e361312646ca5b26ea0a849408605152e17bc5a78c8d140e41044f6835327a6069421d825708de352c6728a789a9715542de842321b23acc3ce849b0e4e1f3c2ca4c8d8c0a2d3c15092810c0224248a48c1908de099c9ec8952904f03a4449870d0c061c0491d9103152e296c302860125020a849ba913327a6011c4f69041140e24241a381d1098a0f9c1f482f103f2209600980be898b0d1c0e8821881d303a496f84c515362a54914933114661d9c1b49398898b1c0496f9229104a18442628a891a962a2a262c70d0dbe1f7c5538623098a4972412c70d0e0248a436f8825191a294a412c6df0e1a03a491491f30fbe209441385a10b5e16a47d68a5f274a3d4c9bd51f3a6621b7c38680e924521f7c52693a5104a209c26291f326f94cc607492e38c063b7a262c4c510494b7e9d480e8a263206419d89c71bee4b7a7d4c3870656106a0a1ca29054e27ea074d22901d2050c7d4934f15413ea60a180e90e1a1c0436f8f6b24523ea49148f6b25c6367c8988a5515262994973c73119054b8e8fe887aa26321ec3b3921923c1271e16089c69efb3df44f94e25811602144da847f0955240689993b6828703a4386922902862a54550884110f621fc3b283cd120228cc7b88d49148e287419d82a10e1a23bc21d8435034606740d280672662011c1308537043207ac62d4901879a29a452c913119de29dc480862325ce3892898c3cd0b4216c42d189eb14ee108c480862306de38943d190d8842f0d344f541438e02264c91481430e1a1b7c109862326fd050e380922902861c3410b4aa991de24220a1caa902864834074922911de21fc1e689091f7a289c7b88a3a9553050c90680e90e1a48a451288ef1ee221fc51c83cd12130a841a39149086923be29e93b4842f1b7c47741438e02264c386922902861b7c31182128287409455440e98e021c3436f80e914b2050c5348a9b151a2a842308c6e828703a455088410e022a3454a870d14b2264c91486df14d2085c0a18a051f822104519839108c2199c98385fb0d3e27244cf894d11620a9c333898d037e3c043e641438e1a184497380e9042e18440a18cc5009e4a04898414381d2085c55087011326184491481d1053a01840328a331082242434e820b148e050c4ac8f150eca0da210bc0e915421c34308821725c64b9e3d187491b6a2d3a971d2e325cd09c63b889a304e221f2973d3c7009e4eb49408067228e2bc409f87d512b24c3c11f937702fe4b9c39352e3a78e2814420829d22c20e9c5238d2d278e17bc5788b0312b23c549bb879d028a197c0bf8fca842f03a4534870d14b21c045468a9520fe085a812c7492049458611b908704ce2562898d3ad00ce44c49718958842f184410b49098bde45845d08909148d4e0e501839114612bde13581e091df4e0c52940e98e0203a4308870d24521b7c4778993104a084c7d6939508464dcc57b9347947216bc51d4aa98e02264c38692290dbe209441382130b423eb49ca92810aaa4bd432e8423268e024c55482c5038e165c0858c4891df23bc308899324524dfc14e80650c22264c9148825042616849c98fad1ea64dcc57b83dd24964d5e8a493d2a3932bc403082b9075a))) (q (q (ReplayFast.packedGroup 6 0x74496c537f8e9a1c6c302937ea7034a0487c85e4a6ff04e42f453798dbe47da888c52922214dde2f684ff0bcd25ee275897aa4cf204c446828924cd4c0e2489302a6eb250c12b83c6a6a30fd41fb905ca69f0a6c219521b8922486a9a6c81324f6222a99fc78507ea223a99ec813266222342028f50a663204c201888ca63710049e18076a55f19ec99e40d98e020362941c5e70cbe05ee0bd815725054a6e0bf8406a51713740334dab89fe17b256bc1750722441a3a8c7770e86084a27bc84709ed084e33d92050e4e24bc35940d981b24b8c07486270425132617a86c48427084c06c8a8d152a03a431b932509920fb425d92af14ed132610980e901b218dc9928a95151a132444692af1b49132610980e901b22a844c98a95151a199c1ff84011ea21e0c9b4903b0f9e29a42ee8a9b0e62210c36f869910be11842f784c914b11776275929b27022b5a06cc21301d24a2c25d8a7714d2150c8f2923b14662a5454686670bba03646d587c31026287415693310e8a1d422eec21301d24a2c25d8a7714d2150c8f2923b14662a54546866724f62874156931b1b56221c2ee9331a0c62a6a2eec281224a1774048531b899a03a296fc7770e8a1d4444452af8cce036294dcb4f26794a2e1098aa1132628cc54a8a8d0cce03a431384bb23ca29dc534854301b2211c93d846f957a287206cc6df111e1d9406c846ea4f7204c202840326d23d427a9c6df111a22241fb8f52a2970afc8a5526b94d6169453c4e25938238944d6514b87fa204c8a5911aa4d3003c00888fe8c6f0ff431b515b9026456a109c0e90426189c266c6030999429657e88131aad3d4e3b287851aa2003c00680112306243c85288fe9aaf01fc0408783080e223a266c4cd0fa2102a266c8890f2e21a2109c70d0425132629f862709924bb42e384cd0fa2179c0ab8f52899b4da46ab806302ae3682109c0e90976264c10944bb8c4e15546018811225a12ec8f793690f0a16e42665267880a417231bc813111912ee31b8189030a17b440884bb267d47ce0d1865ea3af0d4c21d51cb87fe310c03c5073902641ca493d079124d1d463a8895510d1084e24886df042505ce34384ed02e5472639387d707051d4603087770f9e1d4412b886aa2c31f4c175512d8c6e33d2884c3f70c7a223a4c1c55b130542fe3e8888510260ddc2f3508781be00e26dac7a3169e1d243028db5269a055c2f34377a55e0ddc20350838cce2cac01086989f2b051c03d4e998c0e21a271cca4306562802666c6671a8132ce2e3834d0176068472948f794c616cc4f245ff80a623dc2ff43798642328a133c32b13a9082e2f792811bb6074465941c586760f9c18740e981d21c3452e81c50c222a8c54c862314f6420c53641c586f2255c0e280e914da2a941bc870115222a6495b8aa324521b7c3868a5d0b5e118410582671f2a49ac53d4267941229b452e85af13de499c7cc420b81d21c045488379038a2a8c54c8667256e29b4548870d14ba118436f8c831d321cbc477820b22924ef403341c581d229b40e283790e022a4454c92b7154617bc1338a090e1a29742d78461208227bc71c82a10e1a1b7c94081a527a6095c1328ccd1d3138e65368ce514f5099e0748a6d038a0de43808a910dbe18049409149053e1c349e98a5d008e1184133929a838b03a4536870106f2071471c9086838b03a438083790c024a040e28a6d210f2a4436f870d14ba118494d4e3995e238e434e9133127e1d1c9e641c5874e1d2411b93c7210e4a2c0e2893e86f30de485f8cd306f13c6e162931a9c732bc434e893f047e0b1471c8381030a04fc5a7937686f3440c38080e9154648a436f91e10e1a29742d78a6c81e30b141c040e9a45203a40788a9506f23c6c4ab8611148e180c9718a33109a0f4c048923d22093c6e78d8379217f180c9ae8f838f464ce45724f1b99a60de20c0c18d0301352e66c8a7695ff0f4c4404adf85020df21bcc0f1152a0de4308862314ee1c3452c896b14d125662f7886486f303c455080e90e022a3436f870d14b20de457f8a6886f303a4881870101e22a341bc870d0542296454a88ef14d2429c53b85551a9606940d1819d085a109c5a7806726ee095c56f895927b244b46fb92f50bce250c6a980930f9e167a6a5c0f1152a1c0454680e922060de43868a5914d2429c53b855511de44cc6a5865f25ea179c3ce809302b64264033859f1e0b095c3e789429a9703c454a8701151a03a488183790e1a296453490a714ee23bc8999149140a17bc3029281169e095c6668d1b13d5333656f82a106a6352c21d4cad85321dec85f437981e20de43808a8d154229a407486df0e1a296457fc46123ad2aa62f28cad0bd1209e117837a86f303c45348a9506f218443118a7712d611be3868a5886f303a447780f114d22a84881870113262a3454a922906f2296415093d308c2429c02389eb14ee16c42aa8827146611bc97a91cb0bce024c5548a0501622bfc0d1819d169e019c84c92830462167c3bd8f8295ff0a9c1c88f0508792aa615088ef155230649ea8bdf03461314033446f8542209c9e989eb0bde49ec133d281054218145a7826715523064262846f27b200ea413c8270d3a451c3a49160904f18149408b4f278e45821bcc8ef27621e5c3cf87790ef62bfc7a88a77033a10f421c8c310636) (ReplayFast.packedGroup 6 0x3a3c4d78a3713e6282c64489d8935f41e44d790db13e2230c4eb50db8a8634246b7cddf13d126be4fc8a1113be033c65d49318b8a14fc41b883f0cc219643e789af03424a044a78bcf04b61eca2c5c155100e252c4988b091b1a4da43c285c50b9235bc20291fb21b6162c56b89071a7e00344b18029118535be20381851ade1f542ae855b234601da9fecfd913d94fee9fc8b1ea21719ec3a186ad0d5e49640e981c922154fe60de8cfea7ef073c58f52c3a58624bc39553e798fa2c7a912c359107142e64038dd29adf179c2f684ff09e24f9c6b74159a44a05645358a79146a480c0aa90b9154a483453c8a8f152e4fc415682a7143e0ce450353f19002423208dc5c5107e046c4d750b982b22a5c5478155100e22243b288370b8a3fb452d50978aaa202c2dd8599212e42e2912c80b0b76055441b4eed8b923bb219cc80d067220e2911c5c920cb0d6441f4fdb854e230a77ec343107d05660ac835502aa2e4c0ac834302b23bf48f38a0b06b228a4517815513b23f6451285c50a7e26bc330880712962c249b4817f0f0a441a77ec15906363bf45218a1914e60f3c1568fe106b2279a77ec1591dfa290450b83cf055a0d6418d92249e2b17249114efda406056477e8f1506b2284c1568a3d071a41944f04f159e2a3bf208dc53f1862196408d8fda9e2b211c8e28f14935f14fc330865902c64a040d3807f00fa26bc98bc7b30f621d243ca506591860d3c4fd4f15a11a0d3c8504efd86aa289c0aa8f151dfa0d0c51383591a693c562dd85c9068634d20acc155107e16ec0ac8a2f23ce20fc2e28a250b7628a42e489d91fb24194505415982aa05641718f149fc71a5c1704e678542088411181af2242076421e82631ccd3c560aa8e63907e17242e2804719ef0a841108223035e07e414382850f62195c21d415982aa20fc2dd8fe3238a056467b8a43112a398c54c4cf7907e172478a8a4118a2285c4f280cf055a3a6c67b4f15907e17242dd85c51a6a398c98b88951e294c5e79a93169fc705548324df388c23bea0acc155107e17242dd85c5238a34d40ac8a8918a2285c4f28a530a8611fc6f9415982aa20fc2dd85c91a6a47140ac8a4313ce28645398d09879e3f8a0acc83f0b9216ec2e285a124064fc441c87d10fa605642f385ef174228f46848a38a7e320fc2e485bb2142398c9f88a0913ea4fd64f889d5279227ea9f8d07927e24fcc4eb88c314194fce18e831f13b54fc683c8c75108e42344f04d359476277c69a8a1114be3f8e1568fe2a7df28f467589da98df1b8c63753ed825635ca9e4c2ad1065056605f82eb05da484c9e440bf8136056405f53eb854e3d1268dca391a36276a9f4c50d0a0a1eca9f3c0150aba4f742f64f1982b605846d085e90a32197a554ccd30c063c6456d8b050a0e4b9455453578bde34629a6c263222a0ba404e80bea5cf2bbc52152a791121e349334fdda12a00348f84edd9dba3f72934c3cd1fc1497614281f8a43329b453d8ceb13dd341615d8d04a3bf425c69151db88c229728ecc06300ca13943009381155142fe403931f11121e349a84f53801a49a278ad1db14793a6685087cc9bb7168c2d589de93a7118459689d30ae136d692e82e8993329ac51d8a2714da0ddc63dc89506d131ce00a80ee96c34a9c513498394f61d9c53a48ef8bde33aa2ffd0e91411177652b876714b913368ec8a9086ef299c3b38a6c82ab1c2c074815525be0dda264c74b10d112ee12d826108711276156908c88e71f3c444446fa5024a0a1bbd2cd01d2036425d86df0e1a1c041bb8a95154229a452c8a77151a168c3338461173e2164672437781d2036425d81550eee40ec44487cf0bba1c3424e870110261f4c44788ef1b6a11cc3939205130611bc203909d06ee42fc9c085ef1e2a01dc05380a90992376c53c8899147913265358899147511be3bb82a122121ebc9588d51001a460c297890f11fe258c23f8c7a849f1d7c74c415581d213340aa420b89221f320aac46f01d203640aa870123be1c3425d84910dbe299c5498a9d14ea486452b8a8b0a86226423f84c91436448c35182f510550556237870123be367c38680e909761b7c2e7820b151e29e44a889cd14d649ac52d84610a862d842b585710d3232e412781550bfd082e237870123be367c38680e901b21b7c44c84c904162a245328c7314a913264098c35266222349b484051a7d082e23780d911321c048ef8d9f0e1a1b7c1058a41147231cc51d420b88de1c048ef8d9f0e1a082c75e8a11142e320c507420b81d212ec38687010416293c52f92e714e1082e07484bb0e1a1324150870109221b7c64c820b26d23d4a64cca4d0b523264193937b26ae277a264c53d0c0238b2105c4910a8616944158327041611fc264912284170c6c3e982a126fa277410593d31c5a14f48a4533d89923262237d221153603a425d8a7723ca2a543378a3314d24b342a1934d0f064cf4237534d8cde4d3423753e5854e1fbc6a553e381a20be29f0c3f507ee3d426a5d1e51a951d863b081cd0d654f7e51d89f5183a276a9eec52509e14f6e0ea92469adf005c33e8d6ea7b3180c20553cf948a0c9450d524980fe49229e6d0d713f14f2613093c182b6019a9dec71b10d14ede301903b08154ed636f9254954f124455353b19a7e0f3c75453ad944e4e661838a28a72b)) (q (ReplayFast.packedGroup 6 0xd5c727541b87ea1f0a831c00d0022418aa0bc3cd179950560068011001e243a953c32913ad48961ac8d4ea0c7003c4b150438e1e311a7edc3871185355633d87432409342e9f88a1692ab29247b88aa4849f1bf44aa9043049d172e385922489931c242e58d8c89871c2c3d5449f82aa032c54a849f0992199c3378a9b151a1d0c51985cf1aaa2a841c882a714d2130c9d1910a89871fbc4f580b105ba0b8418d81bd05421ad411187b30986011a554c29b03a6403a339c7ef01623bec68582e08993127c0658a33282a2aa461e449f81962a5424f86030ce6199c33784c9151919ce24f8603019628cc1538a7714d2150c3f791e50ce62a347ed84c989922a6a7edd063146519ce24f80cb146629dc5348a95054e4a9c9f8467188d6019a24fc0cb152a505c3378a9b0cce2a3433986710cca2a845198a47070e0a9c53487ef131a27244a681550426127c55193fd0bf617f4a0c4cc58bfa15ba24fc743019628cc0aa8a6927d627ac7ed8245198a127c8858caf8b8e14fc65754198fde22c4453889d11b202b40e182e084271d0c3bb888f0f521c94109853f24b1505e0658a33282b2a8442382a714ee29a42a187ef23ca1f3293dc81324f622321e8c3d11ea9504e29f85c725d92ff629d8bfca823066421d53a9816615ba24ec7eb09394bf691592fca37342548dc458f8806163a728c7df1ca143fe37f90fea33722549d450418fc641022ecc5450bb1335e40b8cd6a0ef204483b50f7858643da437c86f171e44ea571d19b15c546d640082f901a603448da449d900a127257dc80515f54bf66fe92fc9ef3168c7bc50838fda420a818c49120614fc63f593f0a7c720149f14ed389223b4aa07c7ef19b94dbe030936ea577499495d51b998b646e288dc81322353e0e02a8f82a42b0fa490a533385724cca8e9c49123a52ea62488ba8a7fb22545d0458f8f26163a8bec81922f937ee40a8dfa9ca3200c7284ae18e3e2b829dbc89515dd4476032911ca76722546c44e078fda381a644c8051911378e15c8de29563124455848c38fde230a9bfc62926fd4ea63f293b2a69320049a453a78fca4e9a4cfc7e9133d2e460328b90a4e706349395235892248d28f0c49123c1483e162920e9db7005c76d50418b6a41022ecc8450bb142be3f390aea24712448914fbd89223ef2688c4911a210de62488378a3971e3c8e544c585361312985c81726154d563ae8f9aa3eb211c8fa513d8c6644f27ccc4911f313bde4078ef6959720545654cd78d0a335a98cc33b22f545b6370916c9dff16f477f47f78c5a1fda75cc67f1d71447e40c911e9b3312446cc50f7903243da5a4c81516913bae3ff8eea999f07dc6674c558d123152640c49119012d8e2488b62a5af1244599482b892220aa414c49110512c6e2488b1a9d3f0d7474f50db8826436a84bc623212d1d8633f8760a55f189c9db4aad85962ab27d3c81d1f4d2ace40b8ab2a31718b48c550fb810243ea75ac80f1d69483643a920ca333221c8cc50f5857243d2499c443126501561328054a54f21444268a9b25be2a8a807c353201d46f604380890841457e40992a6a17f3244520506d880a441a82fc75510d13f6e3a192ae9f870e1c67f4fbb807e042278cd2d71431390653d8a3713de292c6848a20927b202c49e40cb81964ea40658ce792ae4e943018cd310d237a478c8ae492ab339c3aa824f10d219f44aa826104ba36f48de87b2849f093c3aa8b68993b290c5208a3d148a21449f8458b9c82297a065c1551726032a0accb6103aa088c10f829503f1032e0ac81550b16032c1a58eed169a20fc3e787d10fa6171464e91490c02179492c8cbd8a021ab264ec2e905d6075c05f9354990f075496c454f8a9e32f25b0c1cf1f852b5e28486ac8197162c0aa82e324ca162c0ac8155238a428477680cb146a2a5c5358a79140e287c4f68543063e033c7ed8eeb154912fe5b08a6c8197055477690a10196297c5148a1313f627841c88c86820b19ec3a1910b097e1ab2065c155238a2b5c77690a120da32744d28a2f144e25a48f389f3141627642d380b1063e033c08280cb1f7615fc02e88b908fe457a64ec1551dda2b5c83690a1193a280450c89e707ba417a64ed1c502aa3bb456b906d16c2150c74790a1193a27c44ea83dd0b4e033c17c857f063611fc41f85c513ed32760aa8eed072242fc4eb85a701620b8464e81bd08aa2e643e786b0a17f05541ee91f502563db42e2940117312d864fc8a1116c2363c4ef506d94da282498c89ef0b8a14fc8368cea95af3bb485088071296408499f883926d2003c0068ad700220c6c86989071fee258a7edd0bf2442378454e44bf9eda0a8425f87b29263282477d89ee8b1705640aa858b14d629e42a18fdb217229e454b89310672501452d93fd143d3f6e2c58a0724ca29ac0aa8a49146a0e1c7ed922313d9162e0ac858b21720554498940506725036023940b83aa0d3ca04cfc3280f088c10f829703f150162e48351107d4e764eb87cd0d7e382a4d7c65f273a17a22c5d26502b2404c0aa858b126237e48509405135e28bc5328a43140241e4461922313cd50168508a5f145228f44fd90791186488c4f049afa142442c91189af144628ec4ed8a0d13ea41e4a01c31f1fed50063e887cf0bce17b4940925927ff1d6435650dba7e60c8c4ea49afa142) (ReplayFast.packedGroup 6 0x3232a2dc7051dd91d3633d82370e9a1caaa2cc2bf101a0d0c6718bdf0625515e6c789eea8ab4ffc356850100cd500e1529402a613075c9845453953229ec52e8fed152151460b8841c9a2f051468b92eaa3cf40240a293c3261e01da804c07d00fe402265ec14525d6179c9c692590faa32f268bc65b09f64e324a4c60319a6479c68b83b516f6141c582865f0cb24bac2e481a686ef0ddc53248b3929226244e288b2928325044c089bd1165513e01e80390b3d51365038a1f054a281c50f89ed28970c7c60e52fb881a4beaa24c297288f07ac110543d952e2a3c333943c95bf2b7c1c054458c122b92a21c731140551060769094a87f0a5c1104d1b9482346c4fa543d8dc62cb2a1dc2a51e8950e61ac893ca86f28ec4ef8323142150d6382940aa13f17b484f85e6888f13442239032a1270afc1fc909299470c74651543383a61ad2a18ca1b1f8a2862a14cd530bd9508613283caa00b202c8024c2181ca3082a0fc03900760c52a0eca4314023d144f3540d8fa220e26dac6670dc636d2a04c4eb246217aa9f2c80726464da494691829cdf1f342b582b1055e39ba704c7571c114e4603081d7129d4e16382834f1f69013e359804f0d5d4d861eb8f389f1b4da482e4d9398b6004484a8ea91f1a364a990cfcb04854c6e400848127094a6637e89548d7f0a9418e86bf1ef94a3631e926d88022232671c80d057e338a8f3c86926c221aa8e5c4012395400680082c7028e41628e5c145261e01f431e9009263541962fe8cdca01313b499550018f1e08f48e5868709da1cb27bec8411a1d3d9e51e8d7d14f13b8e276823f00ed398e2e28703107d331e06586290c4a398c1a5880d1dc60adc8c983110c9a331c97d4e638696398a76ec96b141d398e3858e629c83032c600861113f227ec500942d2146480467789f6980330044f980cb144e18445178a29285232663848d4e9803300464c86fd280a0ce4a068d4f8b8a0d3c41f497f8b8a25fa64ccc011932290c6a793a5152d353e5328a890fd6032c3138a990c5218946a893b70e5e1cc4549877b0985326660093a50196189c6fc8611283e032c3138c9919c3211c4268aa49933326406586271bf218448098e9f1a9e21fc7208a1f1ffe33844f64e418a862254506896b14721c24a02900113b5353e7208ce18e16501264cd3a5019618a431290630c4e29b451d8df9240629ac64c93b70ef61cbc2614c018196189c6fc89f50196189c50483d3109a18446008a070c06220404885fe980327d444a8f7c930f0754a0449558cf63d9a3e2d26d1435161e7be8a08897f27945768a16893f127c0828a69152a28cc31486250c4e3d4407484bf0b0e199c3378a8d15361ee614c87430ef61eaa2c3c627154621349f244bf820a127c3138a33152a47943088aa3148e0f4c4268f711102440c3b3860301222a6a127c3410b0d041624f86110c5218943138df912aa1f1425f8a2f220e199c3378a2d1462093c37e8104849f28b4518824f19c2261a25fc6270c4a18a430887b9097e35445398a650c2250b414c89e71ffe286419f8f4f07de367c656843a897f0b2c333866f097e428ca168c011e9e1bf488593209803507453847b98f72180c12780911b3d1ee63e286271bf218443dc8a9914862a5c9788c008f7318443138df90f8a199c33787b9130f261c6a786fd22162a749468c011489353e5479299180229024c3ca91153e1bf488547b98c22189c6fc94210c4a18a42e2866f0cce1ee43328709107e353c4c38e610e5e1d0c54e93b7148939862e28709107e14fc3d9820d0d5d261e18d86670f922a3c52093eb130e1afe35f89389a9f461c5488a9f19c31d0c6124955893e18444aa8a2f19c2353c4ab8a969a9f299453987ef145e0a9c1c8942d2146279c52a80b11ffe3bec16e8f7308c20c6c6a78a8899c30a9c5328a43070e230c61ec9e716af1724385906492ab127c31386250c5218444aa8a29146e441c7308edd0c062d5c6708c3d19a628b49c88adb1fda141c8048a249dbb289c3f7910723ce28a4165920d2146289423f85a322a20a8c850880d067e0fbc76e4e61946e289c1658e610c0621a44368265078a0584a1794289cc33984a14c96b144939865118a351cc230924aac49f0c4e18444aa8957285140262e28663085a4022a15d42b106d50a6301886d059621a413283c502c237e43a2922b285250bca188a7b147a260c57f543192d628e452e85dd15fd50be2e28fcea85328ec536837715fd255624f86270c4a18a430882cb12aa12fca148a7912d6428c52d54298c52189431386110596255425f9265285a1c2c4238391054e37e4851942919b227845388f4f2806284aa14c04705961a3473344bf94be50a45318f4f0dfa3bb425f5429a14650a4a16c70b1dd950a634680470e16399e1aa8e671ed9255616592651bf250844aa941f94f628f4a0f8a7892ab50a44aa542b820620faa14d429285625ac7258a5aa85725aca1588951c9628e2a15ce4b14b950a6153942914923f6c4f65429854e0e444b59425112a28e44ed85c501620b7418d9008a84b292c46189eea5b7461c44a8d3e92ab37e4165895512d6249c96d872f284a3096384853f1849509e13e87b2a84b28e47b88a5ca847290446189e489870a5c2615421947629b4535941f912a3dc2a0ec96b14a5410e40690429c9f)))) (q (q (q (ReplayFast.packedGroup 6 0x353c08d490f82d618a4259411b921e020c2e28709106e20343e987cf107e3c2429f8cc702361894314901d0e12392c10a93c70f621ecc1418fdf28420dea663ce610eb22f3c940813f285e05841be490f810617143848837101a1f3c29f890f198e046c314816ba08e05ac207490f810617143848837101a1f3c41f853f121e331c08d8625203a1c247258215278e1dec3d84cc78e863982600c3851c512f2ea318aa4957714cc242933715752b5633e867f00f5243e31491e6920b0b1c5e54083903a020c0828c01198e3902041c083121e0ae41d2834b05d62b541f3942d008e1c2c4824ad5874a2b5421b81a5017d33be29b86250f620a7c21592810cbd2c867198bce88630a7c940865f0bca10c4a06490f8106243c586c70b1cce488c023490f9e9e1bf47768047120b0d5467b8f6c89871f4c3e7823d16dd06de75e931d07aa4afa060ca43147a28e47f68a4081071c2c9118047010618443128629121e0a5c060834f107e088432582870f61030678490130e16488c04186110c4a18a44878297008e03046fc81b7079a411c26187b10e5e14bc81e8905147629ac58389f8920b480c48292431e2a48042a18df110822c3452193f114812c362a188411ffe279c9ce89d4920b284c9008d2e836f0a5c31486250e163c2448288370c961ec43d98fd5036e08741628b0384c60762482c2970e161f4c0db84c31cca24143e98fcd070608f47ef490fa30650548318d51240233ba041c70b2446011c809808300fa0a5c487834f0442088c8d681e503a24f0c03c8b01a5024d4a487c083052e01f43859223008e404c0608f091bf2243c1e69047235a130c3d88e65043a088429781bd04c60c6c9408763228e15043e888371b422a645368a5d1522282423086e30cce473a487c083052e01f4040870b2446011c80980c11e12243c41b883906362c0409f939f16422d3ca108b031faa41bc10e826325012c0e3d8852f0ca24a641bd828b0546076c5818a3b161a29b2581cf6b1606345c54c8a7b14ba2a4423086e31ef1345e6fc8cbd1a1724e417d80cf13b52c8614b807d01021c2c91180471bf2130c3b2877b1faa06dc7b5821d054606f4a298cbd164228ec586ca6714d6298c58689f8997b29d451e89fb14e22c3453c4b219606480ca2693df07aa35ba581ca131a162862580cb0316424a0402a8b0096434a649a185e696070a5c38584c30f660a0c0db865116060dfa487c2970e161f4c0db84c31cca195c482c13f00ce508441346578fa23cfc2f341b780fa02041418fd507060dec10e813f265d020e3859223202603040db82b91ba60d3c3e8883f0cae103c9e18b2103a2071c940935311fe258c4878905010636d232bc07f028a179c9408651053a4c5a0dbc70b2446011c8098f090cae103c9e385371c8a1814940829d1c1a09641319421043a06dc1bd46578e1601fc0a2865702fe32f43ca8d171dba197c3d487b104be4a0276ec53d0ca24e3268bc1450e163c2468b88370c0a4a043e9829d0f560964a108380997b195c0bf83cd0e16488c80980c11e1237e465e8749169e4a049c0936f0cba15043e8852f10720c6c9728da18b42480c76e8d2f9426284450c8a0f142e11fc23086e3094932f632b83cd028a01fc3859223202603047848df91dc61f442f393810bde0a7498b87ab0ca21d9441f8cbd0206282265eccbd248621046d08a3b1a5e27e26d0cf152402150c6d088411b1e21f444a89da9dc74024385922320260304784883710720c6c846829d041a080c940938115e24bac93987d50fb23b8c0dd508d879a05146fc87ab0f661d9432885e70a824234972ca7b1442515c504508da40632f476ed2431dba299453189f90cce3df276ecedd1e2b28f44fd943b13c13b762d08d6f1be30a946d0c9d513ee28040678d289adf2104a0e908d1e2932f69018a13143e28445068a19142e210484688951be1195e0a2807f0e16488c8098f092786479c0798795031e065c7e688370ca6195c972938d0a021ea20b5c27b0f61030665e86290c4a24ac37e9223008e50d49e3829717f25004302813f1ade0e1456f87d3058e20dc060864d02d535be784892b197a18a431286fd2446011ca1a93c71b4249943088df9207a518c76e90471ade130a76ecf09125632f430886fd2446011ca1a86290c4a4f1c6d0903d28c60a5c5fc9401027e49946fc94611adf1cbc6b787c90f963b745088f7d13f13b7676e82a513ea280450188951f893b765098edd143140f65368a7b14423ffc4f74d6f9ed64994a318d6f1476284444a89209adf37e4a188d6f147a27ec44a903c9adf150c7ff8d6f13cd50c650688952861518e5248a1f07aa4912a30c2970dfa1ecc261864b050641243e983829b431d0c33d82c8997b24ac65e8da10102103c29b86fd244639143029281179e517e14e8e0c9c8b197c9cf81a70bce05847224da1997a24ac6d0529995e208e4117935300f1020e7eb83af0a7a020a3ded183282a418c6a88ea90f7a241a6d0d2990dfa488c0239435278e0a5c5fc94010c0a04fc6d05401852e1bf45e780670986074c7ea821ca78f34fc8c191871d52241c6448174a5334a643a19259278e314c236853d0cb217244d74cbd8dfa01fc03e8145280220dca2f8cbd0f2a18143288bcf0f51517e94c900923ce496462991fea8bb011ca1a42918522) (ReplayFast.packedGroup 6 0x353a1edc4eb0f9e1f444bd872d2486004c120405d855a38f498d854f00ba22740ef83db01a20bfa6c5c80f1b15518e80781af03f1504641491f706360a843708f3f142e30dc1938f5313ca0fdca085461952e287c18383211922281c547945985420d1c5b28b6103f1515e1c28d44a8a7075435a544fa76e29aaa22c13f2515095612a8242a86b2aac1835079856e41e2a18c1ef0ff141e60709078a07f00d4018903f12f1017645c889d01a201725e5c685179550be52c84611519444e00a9112a8471b8486e440b9ae2102a889c48722254cde3468b1b1052399c372831b15564cdc5e28a0f283b01144c3533790520c6c99b8a38a76f287c9db8a48a81b253ca00c1d300cd102e3c280d9265240ec13d87ab288a102a9ffc6df1b310e261c488a290a3214476c53e58dd619e456a53df8fc220a41908e0f02e94f1e5b68174a7871b7c58d53b7864a0c1a9cec321060d4dbe3f088fa81ab00c406a5353947629ac5e28a10a68b2bbc5135343886a10ec899914904ca05841e4533794820a5c0ea8223043601140f58e66a057204c81553219e7e295498ec6e715114c5e5348bbd14d54c2657689eaa5f311d477752eb870a33fa720c6fb1c814b961838a6aa5b728cc10b8a46a5ab079c18c52bf992227fa7fcc1ef1ff1472e8e585eca54f32445b189e4a533011410e51679aa21df48b3527d86820114a245273808a4072623cc47148526de53c89ed140e287c19689b6a48701fc275909a86b70d6c10d51e7955a2aac50250e7a582439c4ea51d583a6086a8e5c5210892427a744c3531d11052603184e100ee052276ecedd145d46b634286d49d372a743348a8e997b285c74d8cbca33b16845de517f8df6086a8a3c3f50f1e223a893d1cb1ea1425e2d091f6980f422460386aca11b290c54b8aef145d364e6c988131d5141e619b8312a08f3cfc415503da2fe290a804c6e524a9085e50e8d09042d3a0614d8e809ef30a740e882229e9f011c10e41cd8cfe07343574f3f8dc21b945294f15853a088c13187ac9dc70d347da4edd94020e4454b4eb79aa6167a733d1431051124e3418493002135d60cc8d749cc32a6c54687311541392e0f687f89c8b12242654e4183da1b5a71ac2b9237e0eb412a83809c531df45844df1880642c2685c2c123a9338e0068011006d315e9d89106988f279c5398a2f1a12286255fcd2b20f24b5231dc63b17c905ae378816a8f171e2c75b499b83de0d0c8118e02929727cc5118a0b1912276249fc9af08922b52487c8090df2311a482c7e7276d09de3c5872c82d71df4893411b957e27fa01dc0cb0df200644a580cb0c4e2f944049097107220dc2e4834f121d0066065801900761a0c3428681023605140c68cc8823705ac06580191012189408d416b8196202470b80cb10120064378827f0c4a05ac49f800d120a09dc626493f8196006401d86231bfa4b8c34286830c22315c49f895f12a60f544cd4cc980fa01dc163835098bf317c007403b8032032c40486f1086200ec62f8629001d252652483d5143d00ee06580190c52202437884311b4225246b7800d007624124a4c8090de210c40088781060609fc3d844318a4e14ac3694351a6420e0a181c27d04f21b5213fc64b106d00ee13f82830da90066065880906a2385c40486f1106e17142dd883912921a047b586850d061f5c3ea8303199212648b9803b00f201dc4a9893f12be006436b92db0ffa1d9443e83cd07aa4d12181c07f010201ec9e1840f06060c146714351819620241a886f10efe14dc4d787b10f52097c940865f0cb217a42e48431273d32f65388a171b1e27925e5c1e90f792c4e9008ce4958f1a8416a87cc957f298c68b942286a3032c40486f11be22afc009801718be003c0a2909f0aaa20dc2e28350957f032c6f886f1101236d46648d6f158e2c043008abf22660a7c589801107d630ec71a4abf819620243788df11b6a33246b78b01158e2c4c9958449157d2c4e3788809052638a46264abf819620243788db51be233245638d6f16022afc4a48b131ed61b4c56a86d90eca1e040a281db2656366c9ff87db05460afc41c88371bfa2d5c18d8653179603cc0c783cd25ca32f443e88951a162832714c651106d37c637888090eea3c0c6fc934b160215546f84df9846e1d243934df1906e171424c4abf957e4be2664c14719922bc26d5c6cf0f592c5e0318b16999336ac6644db58ab615746b74da195aa2f7c58586d49adf00ec01e86d8958f17942f3814515aa112401e449389262b1a589c2b91625353e008800f289d34be3418685289d345e4ff82a5142d07ce8ce81f299ef0d0c7024ad58db23f5436943518df2202424c88e306a126be29285210da51ef636a85290db10d4624c803b0db1032e08288071792041431380cb100e22243b2894b08020ffc84b835126d24f94a0a8f531fda35421bad0db254d0d4608286270196201c4a5909706a24da437e890f0b9236321a8c1050c4e032c4a5840107fa0ffc4038fef1112425c1a887bd0a4a147c4d783750c021814940855d26110d461a88b2886eb17b40a3837515aa1f6a487c40107fe0f340ba927d1b25046e08d890e8bbb177452a4cc7912a2ae2487d09528b1046e1a19092820b36e4041c81d0106046c0828c991c81046e08d90a30105046e04185c50e1214fc41b880d121e)) (q (ReplayFast.packedGroup 6 0x82c6718d9e841728bc15685430415257e10b81cb0c4e0174905817b123e210c0aa840b0fa22d9c237819d07ee29944af8af51c3e482c415495f8c4e1b949768a4c88df11bc313891f02aa102c3e887d30f9e215481e8a23147628342d282ad12be0c6c5558fb51939257e313916d105629043728a390a7e4a0c411c6052502074c4a7446f8c4e247c0aa840b0fa22d9c3e987cf1046257c1fb819d22120c1c18d843b0f420a7c2374e1f86362eda671ca19054251646dd8a011dba500c4f34b678c4e0044007814892bf189c0aa895f15eb09bc2d493a31499257e532882928220c6c7da937a904728ec52185a5060e50d418d8fb5217d102e42a8889111a102c3b283cd0b4a257c4119139220e316c0078d511d520ab46718af51fc220ac48386e527465052411c3cd207a34fc5118a0d02fe0ab470f8823228639c45b34e1f9fc220ac4ed86e516cf30c451c495f911a257c89c8c5b001e338c1838af586362dd24afcd3f148605fc1839143186236644a8c6e51471247e3138c350c7a34fa205d063227228ea0bdc05d0396482c10b86271132210c0bd88130c7a418c0088c5b212a003c8c181490fb20c5418d830682f7189c0bd8a5f1452284c1c683cf064a226420e8c81178a06444f085af1862293a0bdc62710aa104c44c891f0b4a102c44687d1023a282c50c895102f6366473386e51862283a205c62710aa104c44c891f02aa3f9c08e8a0b286a25443ea8f3715de1cbc2058ebc92a322643138d430bcd247e831935304de16a40cd8c311499072e10b86270cae18dc0e585551022300c67a854f161647bc29289cb0b7a50a20e5c05d2416085c3139111123e072c1f692c68397085c02e920b2222247c8dc89510c4e18dc42a903d147628f429b93690f0616943e8895f157601941b68a4122da0c6c0e58aaa9577189c946495f947616942a1878326d214dc313863712be2aec5788aab250245b41b68a4095774da43e88a3b0c4e257c5788147266a17bc3008af51c69257e3c193690a6e28ec32b862712be48cc5808abb0bde0db451c856b08c2290248fc9510cae35448c190631b2600340078d3f0b4a0fb45b38351027e247c0ba83211056394436f86e51ea650545e782a11c3d247e1d2891f04aa0dea8dcc21700ba25448dc9111042e017490589510c4e18dc32b8d512306418c6c98d3f0b4a03649ef9410a223085c02e89510cae226488891b98c4e036429b93690f061ea43d887d104be4a0432f85e50bce055c9455111a306418c08e8d929f1b1cdc39c88a692a3195c313880f0c7622348c190631b260044006800f07da16945e2895e92330044006800f1231242e53385a514e9226e5e28a44823b16945e2405d842e189c02e85551022300c67a897b0a9e2c2c29291ef2222272c2f685bd07fa354a02ec2170c4e210c08e815500ba01fc9b487831026223c677840680bb46e408e8a35042e4b34421862702aa3e3454b8a7924d626444a889cd092221d482e816d0c7a287c9718a4911364d4489c819d2212242c3e8876500ba1b9452d92ed854214fc21c928300aa1eca971c3251a1220ac4f686e5033630c452d411da372085c4218a9724d6189c32b905d0a6e4da43c18813111e287c1f68a49064a0474940836d23af45b4547436d8eb2475c12d87ae823b4da44098a1f0c4e1e0c44783ed14920c943e885370cae179c976865f027e0db40d38119282604748b08a5b140e1b9496b4f8d842e46e4421862725c6055497a88130c7a3e3297ad26b14f229aca30944ea5c7085c8dc88430c4e036432b905d0a6e4da43c187b10f521f4412f928da5021794a2285e68caf189c2008145251a195c3e89376a373085c31392af0c064f644468ead161646e44e592f50a4a42528dccead27b2085c313884325c6406c9c593a51aa2418c8c18011001e48ec7a981750b4a052437087d9237220aa933c5c70cb13ab631393d9111a180c0c291ff160a4e32421c6271ae1102e0e786ae842f189ca3591772662102c5348a9b14ee2a5450e8ead1542210c3c2933f1112223c52387cf0fa60ffc0aa849f1466281415693f1042e3ed4546440b8816189c998946b22ee4794994815524ce21549058899266e1e1499f888f148a283451d8a3d04f619bc2d287b10a7e28e4372847f267a4d2299bd33f2079499e313946b26520554998917724ce1e1499f92af111e287c9358a4904f60c943d8853f14b61b94966882aa4cf2a5c756c785255d2f06a268a6a8817189c998946b22ee4794205920b26523ab45e08a69153629dc54a8a1d1466150c967517798060a2467a4bc18c4e102c42a920b265251ac0aa926722ee4cfc3c2888f04f61ec429f8bc10b5e16945274bc1a66e28f45e08a12a66f4cdc79f8d98a4cf297c3c2933f111e4d4c13d85a90f6214fc526517794ca29cc50c85a5267e2f04521512d8b4a2ef247dc5a511f5102e313840b154245dc3c2933f225a513c53c51778102499c8bb546b901e1e4c444440b8c4e102a994c62707fe4ca29ecc7d10c4e4f62835c67920d5475e3e7804e9b7706648eb463d902618f46dd54698f0a40aa84fc6f919bd426e22484988293003484f909b001a052427854679fc228f2a32cd35144d4c6e3ac87aca48728445328a3b14c60c946764d4f83d23bda680c0e31a0125ee2aa8189030a472c4e5454f801a) (ReplayFast.packedGroup 6 0x34ba8b4c8150b26062c56a50f78df20adc8c091ab13353ae6559849503de1bbc40a86790f7a50c487b8d6f0582244475c9440a2bf288c44c886f1469451e3e987cf068e3ed2893c7d326b1444680e807f1d8a442632c866102c6069a883c52909a5110e02a81690d0e1acc284844300ce095c39550bf937201744e8508f908a288402e8a148717275c50689f11422169c9f580b112963ca401d8a1487130e2c1c4508d84560d9a831ceef147540e689590949d573aac4335001855a25da79acf3500ba03da7f3c76518f53e5623091449e67225443e4e2193da4f2453c40f79c4203dc52f4e9f9e663a7c95a4f899446225451a4ebd9d7a287a74ece9d15493cde53e8a850e622a02724ce4914dd3b7679485711d8f296c2308a8e9d5b17cc4324eab942a0f5451f4e2181ee388271bc809213d38d652485f3147538ae5068895143d387e53c889514790c0e1818c4c9b5720247b7877f27c933be3ff887c96d71c2c5b54ce39f96423c1be4cb5959e4ad443e4c9d9092212c540475390da1d4c5c74be383de2d2223ec47908fa2b125b3c62b22d12c661908af58dce3b4a1d9c86b10d20ecc5c749d38d021be44cd49cb8fd6274a4afc4b108d9211e4d784f08ce32aa433845038442087c14d81d889a319e45f88ab307e22c2a262c04506a62aec1509171201e316c0cc84c504c210f2262c04501b60a841a99171201e07a4262819900ce36ec21e818902ca047a262c06300ca14ec0ec846b179e36ac26744478fae1f6422940db8b8e036a0acc353008a518c11040db81b638aa085c4c500cd036e38680da81d3017407440f78a8a150c53740db81b6171c1a9804501ee01fc07180e102b2042c00b90388217171c1a980f70332394c05d80e301b60384022807f203a501c0e8853900cd03de2e3835301ee069472940f781b6171c1a98045016e02ec08584652592111c2688485090e425407b8295288d119600b81c716c2308c0078847091640ca223d2c908ca4524033829b1395036e2e38353008a1bec8948abb01b64254246895f09a6134405b92c90a3e119c2238bf117c603da06dc6fb06a6011489485c701b606240cc80771ca6122405d84d309a2140c8a4934f00cd2aee0f682950441272e4bd822108660c2c0fc497b810201f414a822117be10ca4afc353008a394c26984d1033e140c48fd1491d8e019a423c03901ee210e0e381e7043d201628f852b0cc11af64378e848caf1514543463d8b32038c2a7463b820620f40654103869e282408188368c4f202465a449f8be633aa24eca0b183627c2237d0dd1495102e51e85a514750f6e53691db1521085ea178a6880bb189c02e8e290195084e40282ad1db1036650689db055a519a02ec62700ba084c20580d90c4e01746c5863b07b6085c24f8a050fa247649f091470c7a3d42205c0d90c4e01746c5863b07b64f6410b849f140a204c50e8a33055a2a844238155259a1f4c3e78a6914ee150c8f28a9525b63ed46908a8c87b70364313805d1b1618ec53b8a69111222343c78f51080210142058a3302aa127c50e8aa107b62812191c32313d50f6e1ed937f0cf63f1a1edca95108e1274546421781b20174800912681b3017431380d9042702043c6821707b6222206cc62700ba362c237863b123e03648a388430eee4b4c444910907da1f3c0088ea9220e00340078d512306418c0aa8213108e0ab49f888fe81b3036402e891f0c4e362c31d846f207a1ddc444903b0f9e195c0aa82130d7a226451e8a2314762834520884709391af69358a49143e0c948eb46578eee189c32b40d980ba247c3138d8b0c7611bc96686bd228e1ddc06c92d3111244241f687cf20c635448c182130b4a5042421d35125a51af602e891f08de4b3435e8842923f189c409877711111af63138d8b0d7a055431d846f0eee222481d888f0f9e084c44d9381250246c420385e704f648140ab87b10e5e197429f908d0b423cfc755489b8e922c643d548438c4e01746c5846f0c7629ac8af93b714f11af63138777111240ec3e786579bf24d2a31ec627270206748a4829b087118ee31385551022300c8bb854f031206145e989cb0bda16e4049446f8c4e4b7a205c603255e4ef48ff436d8a6638da10bc4eb0f1a189c58e9231269617b456c8f948397425462d93c682f71bbc7e3405d8c4e01740bd863b0f0649ec44781cb02aa33bc92441cb80ba05ec9b487830a6e1f4455d836d151a4f647308a9b14d24b3431d8a950cde0a743d886df0e1a50bc34c417b80ba085c3138f5102f625ec601417b80ba085c7a88657146618f450e82ad1d5a48848e08a6914ee150c9668a9b10863e2202ec1cb0c4e017431d815502f61e0c677888e8417033c17d86bd0afd05ee0e5862700ba355c409936880bb085c313805d0aaa2044601897b0a9d017602e81cb042e05ec53a89190c7a082c1fb819d1c3e246431e820b123206741fb8a310c7a286c1568a670542307c6dd938314063fdc4f4420b9436299c2d2889a82f7085c0bd891f0416284c51e9183033a0fdc52f82a1183e36ec21c89fb13c20e14a01420b8396189c4218155042e05ec48f805d10aa4884905840b0fa22d9c237895f041612443378543033a0fdc150843b068e3a62105c21702f6247c4218a1912be072c313805d2416055420587d116ce215423783f72442))) (q (q (ReplayFast.packedGroup 6 0x5247a8832b0fc200dc62d895b1b26204c47c8889070e230c16d8907037a0d0410f879f0431153e0f9918702923d440058d3f10760044007800d05ce256c40981cb06562ac2173c1491ea2002c69f883b26dd081e1e681f3230e01740058011001e003426789530a9e081c62b88130395081e0ba8011001e00341738bb5040e052c0ae8c0e8a9f003c008800d099e254c2a78f0911f1016602c83b28a9f07cc8c38011001e0034014800b1a7e0f3484a8c5b27620e1c1878341120e230c4b144cf801634fc0a48f51107622645ba42e78022003c006817521ea0d440a58061075e391a0f9c1491ea2002c69f889703e60c9417341f3801e004400681491ea2002c69f889710762dd44a9887512b607cc78492fa85cf003c008800d02923d4441d9067105107ce0a48f5110760c6c19a8ccb1051002e3a981491ea220ec84a8011001e316c00682e72306133ca0a81f31aa21b9400582e72306133ca0a81491ea207cc6a886e50ea620ec008800f001a153c94f85bd120e23ac4159041064e072c4ad48eb85ce460c267941502923d440f98d510dca1d4c41d88ea8a9f0b9c8c184cf282a05247a881f31aa21b943a9883b0a9e23ae8dc91f68a9f0b9c8c1887503e63544267941502923d442a785bd0c9a241c82081750396306467c8c1e8a9f07cc6a882e72306133ca0a81491ea21b943a98011001e003401b90951866241c82081750396227c754905d064e2cba0f9c2a105ce460c0078011001a00f401b909518b61bd48b8881517ee07cc10e83470faa19e40ec854f04c6192c3d9400ba30e462c005929f1d5216f4483832710551d4e0a48f510022003c00687dd0fc6254c44f8174899f003c008800d007a00dc2dc83458a7e1c3426942e78ea6461c02e89bb0a96425462d800b1d520044007800d006e0a84267870d0dea50546a8847f11d605d41a38219068a0d1c0d293d305ce047a475c4cf02923d4436f8753230e425462d800b1d5220ec81b44cf85421d4c8c3805d1376152c84a8c5b00163aa40a48f51001e0044006803d006e088410e834706a6241c06784cf282a448c6a8877d0dad133e29f84cf0f661aac581475390ea0044007800d11d62dc44a981110ea61e545bbc2a10e1a38723a9c00f002200343a94b7182923d4441d889316e923ae0078011001a2ddc3a9cca911d62dc43a9405f8dea017a3a9c1491ea220ec008800f001a2dd43a94ca982923d440078011001a00f401b8c5b0a9635248dc889312a61bd41508f031e12227c36c8c69123223e40ba86651d521f8c6544d498c2a212c008800f001a35244a98111123205247a88491001e0044006803d0dea47ba6a4c1491ea220ec5ba4b77a82a20ec6a88b7716e20524a0a8d511ea21b94008800f001a36644b14b7182923d44008800f001a224c3a9c95712a5016602c8752965318446a4414982922ca4a0a43459cfa241a0a4c70b001e004400689631b5623fc3f58461068a3aa40a489bb16e235447e99187217205d4152914b1b72460a8a5c96327e2214c42288f91e12254a7e9c011001e00346d588ff12c611843f5814913762dc46a8883b1fa605d46e9880b191e460a7e9c1491376212c008800f001a36ac47f896308c21fac5b88d51068a3aa415293f122952dc62a2883b1012374c0ba883906b23dfc4834149801e00440068fd3068a3aa401e8c5b00ba032c00c918710121b5c78186d918ae48ac3ff87650faa2dc40a451d98be615aa6d5c00f002200342508345007a00dc6d586fd23b2502c0ba51d9801e0044006803d1b56032c4dd8963244217bc2f991d8a443003c008800d12c600f46d580cb137615141a28ea90dfa3f4c69f883b2442254c919c75524631fbc2b584550d6a06f4975886aa443003c008800d12c61fbc01e8dab019626ec2a283451d52354440186fd1fa634fc1cd92210cca4fea910cfd31a7e0e6c3f783451d520a947be9187118636342e48906a2972e4c8c14fd398b60044007800d006e2ce25bbcc8f13752ce63858b769653003c008800d007a00dc5944345901a385c0078011001a258c1a2834324412ca62e28fd2868b425462d8b3902ea34fc1a289070022003c006914b00523f6c47c4345868a2ca4910c011001e0034406941f057e4bea03ac7e9063a01d241dcf530b42003c008800d007a00dc4b1883b2306168c7e99414a417159c16f4fd38e123f4a41dcf531016168441b883b0e1e505241dc5a11ea6202c41d85b106b2241a7a9cf51001e00440068f5312c616bc3869414a3ff226492a4f539ea2003c008800d1ea650542d789629ea716840078011001a00f401b8fd297ef2fdc40a86d896eb1f74008800f001a00dc62d8bbd23ee0c6c36f8b751a7e47fc1958d5102ea1b8410f81d51ea52dd68fb86df06360044007800d006e316c5ba51ff8022003c0068bbd178a0cac4ad8817039547be62d8fc510f635443b286d6a3b722648ecd05f12a5475e62c8724a373003c008800d1126254c43788971a7e49bc4ab89bb12c615143f881751e1223e41538ecb022224645718ed911fd46c62dc848f0b2d46ae0b4860e88cb1704022834d01c6037c232803c9bab0adc7da4cb79baa28d41568a1e91231bd43be8815196e125c24a88911a5f038c06f8c5f0071224637a877d102a16643ea85591122353c03b8da0996f205436987d5196e) (ReplayFast.packedGroup 6 0x1fc040840c8e1f1c3c64c8a090b8a50aa568cad10b3941761c0837b030a103a81bc3d5175940ce20083ff0019402e07b87cc9ff325bc6284fd386fa4db40ae806695e30a94a254add8d3a2bc403b445f8b524782057c39b1e4102ae3f385450b623ca42b5845f015e02ac56e4b798ab62de2078c23f01e10f7e3b883df161d3eb61fb83f500193eae3e8901a9f4f109c8c44f5195422a8c52393fd14653abe34184951c8f4a4c31591b722d24a4a2d5cfa714ee27ac2d58a58841305f432d41ff86ca391c6db81ff0ab2155c03b87d5102a1bec55b41ff9b6e0d9440a8e470b42166c949818b03fe45cc3798ad483ff16847238365102a36dc949859b0316005404c8ea90de630cc56a90330dae08240ff90689d5319e43768ad588622b5258ac6ef1629027e3ec809e9c8f0d942478db79f5a27ac53485b114b136d61f5837a9b570fac0064da780ce0a6c9e94d6f905635464f78327144115762ae855b00ed34fe765887a9a5b06346d34b158cf23ed2489c6f50542086a03cc81723262fd203bc07700f101ee0678b5880f301ec03c800c8da33e9c8fb44fb827217aa120c5f31a59047e62d8a210dea244c3408aa304820a8414b8a4b064a047c0068bb908dd047e12087750dea316c5108aa30542292c19289130d02047c36a881508df29ec137c30714d908163a3853d0f51047e62d824105420a5c14e86f50eea1a040f48203040a047c3a28b8f0e4e1c943d488731ab613ec5bd411f95462884525811f178a2a9208fc7750d02047c39287a909f614fc3688a5d1e0616a440a8a7a823f16845a787a5032e19843318deb0316059c08f826e84831bd43ba891315461eac73287b10e861d143a485370a7e2a444c98d6f001a090423781e914ba1d0c54886e70e921dd4340872d0da22c5478146d18da23542237c6f50eea1a0402f86d50fa234fc39642418dea1dd43d885370f562d3c29f8743152235bc0068a5d0e92399462d8a210d0211bc120805f0daa20548ae4241832e1b9c0f4824088df1dd437a87ab169e1ec429b853f0e862a446b7800d032e297437387491cca316c5108017048309042374d6f94ba1b9c3408ebf162b20545fd8a7a92271a0467c91030eea1bd41508b77202a39943d88743169e1d2429b81a31ade017c36a88150932005c2248b1504820034140883b183e011c489821c848301f46a482409adf33e4881877515461bd480a8b4f03460a843d885371cca316c55281db03da00346a48a371ade316c3ba86f5202a2d3c1dc924114120a8473281a30f6214dc0f6800d1a9228dc0ed8a210922505c41d8d9393de3e2c5364d6f94420a8424893d508724904a0b4d518d0243f46da8d3e9a9344cc1f584389a7f43e487e4cf98d021dd437a889b171e0242654c1a51951332e2d2882a9953171c7444c838b5e20aa62dc81703de1bd45ba435786ae24f262cc5c9166d315e53485f3150530ce3c0877f00192fde32f865d0a7e17325dbc61515092ed656d8436973b12347574b758d023eaa5b8ca2f1486286468489e696db1ff42bd8ddb24022932585caa1215a2a8a320c63f0c82123c720800c86b74a641ad4afb942226fc5134963866e04ca4adc7dd24a9254e373925492331df479d43458b8e01141a24907801a18ac88448ff8b5a20aa232c48708c923e6373882a91d7100c2028ff9001923761a680450e0e07547718b61130e31143e982bd08ce35ba40fc81528623ae40f78ab31616062418a8495103d236e2a087cc917f190431f800c914300c401989b312c909d643d827510fd20ee1a98bb6845b22fc450813104591e7e006863120e91d4e0588f28876b0ecc5ce860d076a21b23a5c34b107d0e2e20982cb0b760e2c509455f8cf61d2c43486ad0a9f14245b444cf880a0032228c86d0c1a36da1d8c61512d50b9e39489430f5e114429b84ee840f4924445852b111907ce040840e839711844ee4175a1221ab20a4c149007605d20a4c3b110d621b428682b9002605246db80671bc6026c88e4175876221ac436850d0572237412c80670293059c2af403d9dd2112c36c40378c5a45da00dc5fb0e6e3622007c89323ed00360078011001a006c4b1402d8dde19e436c40298dce4b5a00dc1f3230e01744dd800b1a7e05247a88011001e003400d85ef0be6254c2a7802d02ea0cac8ed8011001e003447f81491ea220ec01e8c5b012221a448c872f0cd2320c8b691672829006e008800d001e07cc8c3801b12b6204c0e5909518b62db441d80370ea6462c8c1940f19d602a44838341201647c200dc01b03e6461c02e89bb0a8a05247a8800b1a7e20ec0078011001a00f417983250052101c173889912a6300c8c1886f15da05d4483820711fe4b5c36f86e7195e5052103c89912a61d543809230805b34fc0a48f510022003c006802c8053002c69f81491ea20044007800d005205d4173802d913221bc4a9402983e6461c02e89bb001e0044006802d108a213c4a98029123100b60a48f51001634fc7848c7720b900a63bb805d0e8a00a44458c5910d60dac89240298f9e475a00dc011001e003426789531e1218440078011001a133c4a9800b1a7e05247a881f3230e21bc0ba875305e600a41958d711aa201744dd85450fc2081c46d801b005a23e420388531806460c3098afa8ea707cc8c38011001e0034014800b1a7e)) (q (ReplayFast.packedGroup 6 0x20e4434886b02d209740338509041a36f22a7c54f10d141ae5b486fd0eaa1abc12d8be896d31d5437e87b316d21f3c41b865110d12da63aa86fd0f6631945b4502d850e09e43d54fd3911a3e3e1fb800c9c131bfc7044f878a1a098c5a78bcf0ec53ccea348cf09e630a641fa843a9e5f143402a8fd29e3b3c745c74f2d8f5e1d9455c4f1d877a433a087c873084a043a779cb2d05ae15c2678c813186a44e46784ee984fa0032756c1a50b8e198a0e5c1cb13bd398e340902c90e31abc35a867d18a621c26bac34d270d35661dd887299e318c40064c0b8e0a488a4bfc5bb1b1924f624a906a8fdf005c33f93f68f6b11a4033417581ba4cb40ba80768ebf202c6e345058e0a337a003c58b000e1f9c3f08505154249944bf80070fce49943f08aa11c6e1bf43da940528b9141600387e10fde21bc502875f0a0a3c743e790fe8ebf001c3f087ef140a1bf43aa875f1b7e016c731853f127a08543d9493d8dfa3e3c29f85c522211d7e00387ef0fc22814282c6fd0eaa21a4435875f15b61414748475f8eaa21ac784875510d205a437e8de9078a2da4130867d18a636f204cd175002a026497b8c0a881319e46ac42bd85760af403b40078812207491d925324de24f43af80071a9924f62049253127a2fa65c78868927b1024929820124dd249e6508a10817302e403b44af895e46ea204ca690812249c71b9264924f29a42048b9b14d2102478486f110122d2c62c901328c9236e31889268f7702fc1754409881229a23dad26519e2480a204c4090b17480c4378dac881324ac2048be913f249947c78a3b14220c7438285c5076a488c2c544098e0a299452687b50f76236c4ef8a4d081228423ddc9df149a2844532880b0812297a3dac70506b220fc3828359127a297c0658a6114ca11fc912880714da18543dd87b50b4215ea5f4c705069e261c5f4897f92fe2bee3e78afa92ff0d3c4bf4be996ae011a57dc7d32709162e41b8a110f6a202c2c58afa924f18cc00648db9696297a3dec5bb0f2f2eb452f42c7858e01da3bdc49922ba2fa2281c52703160032263c6f5102e07bc2638f2d0a061af41a18341154627bc248877b0632031c3de917301d6039c53d8ef30b5a1b5c23a87968f7b3cb440b8319018e2a8c36c86d508ea30cc0768a7b0b5a29ec55184910f2f3cd42bf477b898e3cb428186bd0676292c1a18aa306362a4450487ed18b62a7c33481ef102e1bd41e6877b0db21b543de8da11bda28dc91582a7070e1e5c64a82dd037a02a483d8f8703751e5e153849111b51dee2638f2d0a061af419d8a4b06362a4450487ed03de1bd43ea86850ef644ac3cb800d052e14fc6264797a0f60fec0548a37054e3cc23bdc4c71e5a140c35e834113de0d0c551831b152228243f68a5d0b6a23e235ec1ef0dea380c2ce818920463bcc8b986850dae03ac06e86bd22ba011c78a81d9043d1af60f786f50dae44ac0068297289245fc25c8b030f59140e2638f2d03de1bd419a918117ea38dc0c4902315463bcc8b986d701d6037453d89ef0a0645c403c848d008d140e2d68a4b065e21bc35e8bbd1549131e0f786f50d06131c19a82b720462fd2263c6f5102e07bc34186d9092a29ec2448a5d0daa30cc00b8a911412140c5259013154616a455186e7098d1c761a08f2e8a0707bc37a82a10676140c1f88913008e44846ba44c78fda0cac41544bd802e1a1477443798ef21dec006417d82fe05f418c41f380fe07ca082cb07147d0326386835a81831d0c5a787450e5e0f343b2877b0e3a1de43ba87970f361c6c3bb800d030a06340bf91250182481c08284c701920c5c078838103f22c0c3ec87d3058e17b403b910f043612f48b340c982fe10f40648355154103261e68a8f152e287c503835313da0de406486e1132227340a6908314d5131e2238c19062d111e15c8380820b1d0c8e387770eea1d143a1877b0ef2003489280c102fe06143cd87970e3a04142638447062e306451b8317063628241a98d92888f1d143a1877b0e3a1dd43cb879b0eee1de4006818502fe1c6c89280c1098e063439783eb01e20e040fc87d905720b1c2f68b03141201dc8878927088e50aa493ca091496440c56644c7887a0c5c078838103f20ae4581821a820b1ddc3ba8745169e1d0c38d877b0ef2003489280c1240e06143cd87970e3a1d941e68841020a0c5c078838103f21f4c15c82c7160601dc26388392295131e3e98927097b20dc223c359043a011c25e84c7088d249e420914a820b05fc0c6879b0eca0f341f5843d020a249c42087990eca1cbc5888355140a0e4443285ef23e5249e5888355146504160bf8c1881831e5c3b2872f079a0fc41fd917722d203049148339020a1fec5218b07140104160828e8f149628dc5368a87071a3ab2060c3cd0eca0fc41fd916901820fec74783f10eca0f345118f33146d03061fd83cd0e5e1d943cb83f122d245dc0608a4b124e0ce48818aee924f404c881892681830fec74783f102fe06343cc8765079a31ec43e914f0cc217142dd80c0a2d32a94926920d22d145de4c98339247145a68099167954a452e881887ca24b05fc0c6911d80aa41ba87ec6e124a943e63ea90f58e4e14943954e438f12390a84ac7270e5a140427745598ab2155c03b50919112222c6e29075831a00325d9c33b17653ff61fc8ffca0cf) (ReplayFast.packedGroup 6 0x48ce3868dc0a2bf21bc4f987e3184e282c29f805d1456152c6b88a27145e16949ce915f105645b42e386df145a19642f79232896741b43168c03006e16e4613853f0966101a929c5b3156141b608d8a3310de288c4f9832b1da6481c4078df111b62f94836888c9da7289c5128a2f0dca3b4a839d26f24a62a068398a80a4df28d4670805d1825494e92982e7146d494e3a2935d1d951e7e409879e85cf01743a28777012218345c7860b05ce1142926c1ef102e04ec18c45178a2e09b445c523b8ab232ac8b181eb1bd548c63848dbf0b8a28a46c68615146d488619d843483030a8429f870d16ee1ecc3a287550eba2b94573800ba3e6068c295818108720a240054871a44221c2915cbf90eaa2b6c786922190e6074c5c7520d929e0ee46ba4b4995963c9c5a48558825321bc61390a1141627cc02e8a2b15c6289c516920d13b204a49c985a5274618b45144129834a15141909031163202a45128353025148365138c27141621bc4f98321214248328afca270826457c61390a113e6276419789d9241b02c42d9805d145615143f19031145a1d542b785ef10d1309e4098c269beb0f646fa51698dde42e62688b46a0e70174915479f8f3e41cc8b4497f9446440451b897f1452046c51a805d145636342e48a2713b242e424f89f2a40f203c6b886f50efa2e5c103913f0c5a236c7a28bdf1b821a0c36b853f22b944062098f899f12046c88048e191c2078a7bec6830d0a4b22737c19d0cbd04d609a80a68fd71fac73744158fd21052593c7e9164d1afe40186be958f1fa47be40998ab202623f6c7ed158d15f62bb857ca3f71fa416d49b7892226da06ec55d01b936f64248dbca31b15648c651f191322ea28b3c2a527c5444e2d78b1a9ffb005c8b343df909a0f7a31dc05d0c75006e3f3801a95574bcc55545578aae444a610c2c1184133260a08cc883770aec0dd4eaf8aae3aba4b1c7fd126d020e02e80828a270afc7fe42c3856e258a09dc51301870b040614077827601da09ac13500ed05060a0807681d703ac03b40b5816a01da05bc0b700ed051e0a38076813b027403b409b813601da061c2c300ed02960528076802b0054061414b802a052a079c01501e5004e009814a81df004c07751ef9c6a28fa8edc0071051475e7cc89e6a38f064432d46a789221a9a8ddc007105520be022882ea37305840ab80f09e3302c42d88f28929325245524833906627c22bed1c51e324b442be8c7f019e27723cfd073080a1e7a8d1c16102be0bba0ddc1cf03751e3e403931f11161e3c46d51a1948628f44ed8a0d1fb228e28a2c45522893a3e8d08a649bef20646fb89c700ed04f609e807699c333847478a34a32b0c6c69c519383924af28c4c5990b3e16e424d5173902e50c2163d30f232a2c72162c2c5058d39162338e449f7306942e3865a96cf16e45b344938a1a10dc21a816304be019a06ec0e101ba124a06fc0df22e520f61ac85c310793d160c68da09a1b06f47dc4d0b98661b5a0ecc6f9068607625c2d0db13ae27c41948a0c906727d41ea8a08803300641ac80cb0b9220f200cc0cb1012385c0658d0d00310dd637c8343170a342c02381d99f7207646334019a312032c37c880900ba006408d91832346011c1ba84bd868607bc7dc8c67097a076612d81d886eb42841ba8a3b106629b21bac37513ea28249fa89f286eb3a7c6fe837513de0f6c77d8a7a86eb4284003919306ea28ec419ca5f13be20cc5084375a14246e41ba8f4513d227744f289e1164e19a439884610a862b1a8dcca0d27e603628d1c05b0195464e8c989ec84071b5410187b0a32728d453c8a492792287a8c5c0072609462671b80ca8927124c03b5187868620f2745c4951d15460e8c1805d007648aa8c1c11b22ef3a8c8bb8a9c84870e0456f82429bc327d41528de0a2ff003407185969bc337845224d0d8b76343267ac63f0f0633d28bbc84f1509358e51d89db1ac627d2661d1fb092e335a471c55910161be466188e2a2eb327443d51678cfe468a86dd0db27e627d25a4c1e916913f0e4eb89d51f8627625cbc80f172d21461538850a27716842b7501b90d2402e3058ada9e832f4421e411b8e16046a76fca7d0a8a298a673c3790f5d0b9e12b825d05cd336e03f807d0f29309e80d8b698f86133ea3484ce927f1a0c49f4b09947e0f4c515411b99b6459c89d8edf0e8a2da480990a102361fc44038809101648ac6cf80070106402a053c0a700ed046e08d883722ce3b7c66d87450b7603dc67386290196189413f85cb9866309c006411b99b62b948b3886d077e3b7c8098b090e8a20dc2e5913b070a2da42dd922b000e37f485087cd1e82046c3348a4513d2230c5334b09a2ce336c572886d02c245d48378b08a2eb236c13f8dc08f871f0c8b4c8db1119036606c8a22a2cf336c3ae874516d22b9a8a5c84f1e9d3d067a089fea27f222c0c68888a24b0fdc21c506b8eca2202073ca37054e282201cc0e700712a0689f8a3110a62a0232bc65714d93d3e00387cc9b7b0f7491e4cdb90d2182c6de880d1012201c835886910d605a4033825704c209743d987ab1c1a180c29f8cdb1e9d433e539861514fd3d3e5ab8f4e99b740b40fc8795002e336a6dec86910d605a46de506b90d221ac0b487cf1b7b20dc305806704ba19443d94b698dfa1d545b4906b0f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2484308876d242e43dc8c88def9e4e3cea518c8551bde1df474e889314621bd40b58ebd0e5e067415087b30a7e14f487b8ad5177a0c6c190843d22923b828c8d275224939ce0ce87a10a7a35226f7c6f50e5e4052667c6331ce528c637a872f20e1243e2d4882a8dab28c43988a2c82d71cbc8ca84a1121e1b540b586f5203e0a8476f86831bdd324e39d873715152f2e3fe8e6a929717cc66e416b82d61b54892890f232a128437a901f1dbe1f5c341849925b638dc1a186bc82d71b5489291950e5e21545cb83f3080a100c986800d02d639842d488990dea2f2c5de46d5a5be125406188170daa252c0768c9292971b5496f84950186205c66783190dea252a36ac6f503de4b7c8c8930d10aa125c975800d080a3a7444a818d01da1254061890f102e0c5436a831b0faa16642d08b4b25c63982975c90f0e5e09ec37a87aa8dbb335c40b80eb06161a0c36e52df921e3b7a946ccd7102e3a2c07592de9dbf1bd40f786d6922316d4415490f902e1dfc619890f224a03b4317928d0b3e3b7c2ac904312214a364879125092a030c9754edfa61a30cc48791250c5e21543be8e9d251a398407691950942205c2cf85970ab216f488081f51dbe3eba975c8550efa3a749468e611866243c89280ed0eca205c367936b06314a364878db92249243e48788550efa3a7461991951cc216a494652e39562440296fc8170dae07dc8c652dba61a21547308bcb1d3a22548ca92d18b522ef25e5c77f102e0cbc1958bcb203e3a8477092cd8d064e248c0414b8efe052a8cad19521ed4b0e6198bdf0dad4abe4498d38a32b205c39781ef02764abc8ca912501da2f8c24783190faa34b28cac8550e5e380c19d930d0686398444c8341232a3a82957c1ef22561bcc0068c33052e14fc3d64e0383de44ac09d86f31c0616740c4800d186609eca248e4109721eb2946c89309422ef40f78edf01c21c748c083f11dc20cac9864edf86363a84023832f22e24c32714cf3f263937c63d58e0d0f2914765448731152505ae3788df10efa38a45cb87a9080a14740b54aeba55e21545ab8ea12202032c79b8aeb1dc202c49468f2895d7032c76f885516ae3a845448bd90696449472a90f708fe39f45758ebca57b1b7c74851b78f9a0abc0555071986641c48db52afa55e016c87b52af9c6e12845864e7387ee39ca8dbcc33001a0a643d5494b892a125c40a80ed18be03aa448c8551d42037c24b894b1d7a2244a1c831b257a39849618325252207a452081c71225252e1a092ae91233a8442a889128723982448cea101be123c87b889112962b562d791009297252c52048919d421bd442a92cd01be123c87b8ad511223a7488088930b5e2ef256ac6f501be125c40a8ad51d7e4556317800c95ab1bd406f8d2f0e5e455480a40df902a2adc8db859501c6037c56a4ab7902a1f5455b8558a59b16f475052c38dea3a84697849510aa0c6c9578ebd287239841929291148202dc0cc85bd02454af637a872f1866003414b87aa9a5f125424b88151a5d4ad661987aca55f0394568859d092a030a94fd29f15161cf4459529f8e721cc44a0528b8b5e478293ac5a5220148c62e38fce80e7187c039512594ea1cc4538510194ce1cc453150f794ae1cc4529504387de0fc40064ffb856e4e5a770d44313fd3a864f4873113c93a668a484371d1b10d40d18dcd853e019a0c1c8db111d052e37985350f5102860508183002502860508183029536163e78ee09a5306748924d25a1b24a2446d4d0d853a43525f7cbef0ede3a32669d0230621321637780e8956b16f455a4c0d86420a947a34beb8ede2d7255fc6f520290b9624882e493a7186c1ec887e9337169496b497f834a20ea4a5c89917790dd687b837492530d0c40f44c9946a2afc4f941d98df2266c4948ed705820adc02381d8896712cc59b84c88967172451384b30992276471b85bb17d512ce2598a26925304ec4e944b3899238dc25947eb800e15c2259c4c90df21fac2598a2317361322259c97f0b9227644948a250b46150c4f984c91012104c194894b146a20e41a18a0b21423fdc1c28cd3096628ac7fd8a369297276420980470be628ac02e8a37129627cc2648d0d189525fe6c284c89253016c26447eb972628a2264c7eb12521c0c0658a2b023648c49378c0d1a4a13247278a3712fe3a82606c9d9019628ac513811b146a17cc3f589290e0617146df883f145233ac1a789f297d72fac5144929925224ac3f54beb99d627ca494cb571252202c2dd90490fd524a650589d9144a289c2d88a2f1006032c5158545145249d469447eb8fd6282c40680cb1b9a28dc5178a2b144e410c51283b1145216ec5f547eb96ae276451387eb0b4216c42d38a25181a28a23f5ca2f019628ac6e68a371d962d5c5168007144e32143fd85450cce24a44d289691d32046c9458a35144617cc42f89a723361cec3f588a69d330bcc51787fb0a8a199c74c4c8593b228dc51380072202288c2a2811b146a17cc9458c85251b16847b6528b97b20d2c5148e5507622892642cc8513e537366e68807179137365168dcd0b4236363858d8c9b9b032c5158a27023628d42f98dcd14494a0e961804ea4f71c1c4c3515f8a7e48ca836c1a5067a10ea094c4b3023604a451944b3823641b42598a291466288c4378c270a7e27cc556915f11b6) (q (ReplayFast.packedGroup 6 0x15f408d88af055a14145cc90db248a2dc469a851d00021e3c4cc89e30c2617cc8da84570ad522be40385050e0a2e645c28c248a3b34248d040418b7621d479a85c50b9201045298a89142e3f644f240418b762cf425985c50b9216845a2811b10ea3cd4403805d008227745078d091c2e28e2020d1c51f0a15f4333800708fe1b8c2bf8a8b1c4a2d447248179117a12a445780411422147450f404188fe39f40204b45823621d479a800700ba29545328e8f19d12cf6068880707fe100446d8afd95fa003256ac2a512ed034656a80d0910f280441acbd514c91e3e4fb8a4d1f16277228ec5f31f2902ae2f980aa81a303445cb85c9110e12cc02e8a7f106a280408d8e8f152e1e3c8c18007167a290c1c6851d0dfa0ce45b8451d8a3a219259eca650b8a295408d8a97100e2d346c886df1b3e2a2428e8d86906b046c54b8a65093e279a068c8870b7617142e4901301a1116e4f180b114c1091e0a9896e81a31adc08d84b310ea3cd42d0880700ba2cf418d88350afa0004308888f0f0a1e0c006816d184a20047c2811b0966001c70b8cdf1a6a358c6eb83cf1a1226fc0ef81dd248a27544cc89e31f86034427b838f0be62d14123845a984b287c4eb8a111f16337c4f84b3d900e389a56ad32315a9221e2dd878f0b8a293c52f8c25167a29cc44385c913c216844038c930a0a27ea649c05d0ea629ba612c5bb17b3046c53c4b3da1622b5646d931e910f221c7fc45bf8a0a314225ecbad13f9085634180ea82d738dc40684bc82a7215459e8e6102a62d5c750415395aa43dc42a8b3d1cc21c240a9872f17b205ac2df853f184a20fc3d987a9042a441c3ca416b82d6215459e8e6102a603e456a90f70e5e308e384853f0b8a1ecc41f8bdb842a44425ecc855167a39844038ad5179243da59ecad521ee05ac986889922022cf42e38bd8967b215459e8e9d15aa43dc386853f1b82236c39787a90f060034880816b261a2264330819b17b332047504b3d95aa43dc3868b3c96fb158403a4b3d95aa43dc8808b7d0a7e05ac986889919023a84022872f02a6207443a8b3c9707121c24580450b4211940928127016e066c0e38c231ea52df60b5930d113244046408ea115aa43dc42a91e1177a2f1436f831b06563af47708843808a210c29f85c7195e135422080b72712049259ec5a10f521ecc2698cdb0a5209f47a94aeb903218bc7e84ad590aa221c7308ad510aa12840a988871cc238a40b5930d11324782545c6c504e61b02448c3d928a1221e42a8aeb1e6e44042f9851d110e3af4401918316fa001c2a28b571d4222444de81531b3e26045458739236d221e59e88870b76449259ec887224a40145ed8ee110aa2bac79b8ea11e324402443c855110e3cdc575c1530195221e2a5885520263af428e847f16ae39f4750416b90aa05ac7308aeb06964404443851d17b23954892896b21ed2bae42a816b1cc228c68518b0c910f21540b58e6102a6221c74e80cb1e6e185489290a317b22c32443c85502d639844438ea100ba3cdc88085f30a8a2bac85190f7112316c459d488790aa05ac5ab8e6090af0a8428f416b8a3a1cbc150851f21ee3cfc0b5451f8a7e43520b5c8550a3e3a840b585b523c114760a9851c8a3f44040d281530e5e224442b86df257a20ec80a851f0512221c3ca4857912206940b5872f10aa28c479b88570a7e171c6928e9d1e42259c1c2831b170528c60b586231b324492448c16b02a621549d190f71c524a2a42bd0f70b5e21540a98e2923c105ae42a816b1cc2224c74e805d1e6e1cbc42b83f525124cfc29f86110c5a193c87b9125263220ec2d4854b1d7a2bb475048578e5e21540b58e6111263a741508ba710ae054c006819d07ee36ec21d8ea10636224429f90f70b6a38a4415489190aa0a840b58e610e5e224c74e8ba7001a06741fb843b0636236c42b92bd0cc2168441543578b4a45b219fc5ad22d905ae5ab8ea10e16440442a815301963cdc2a28aeb0e622a4c0b58ee106721d2c5ec8ebd0b8a44947ec90f682d7440442a885b0596500c75e833f1caa2c320a9c85502d63af40a98e610de222443be8e9d06ae216c44a930d1c6e3bb48808ee128063a821abc35710aa05ac75e88910efa3a743b281531cc235fc01d84b286af215479b8a31261a0d5c750885502a6398440486f1169a3b840b58ebd063e0a94897910115d602c42f98545183a1a5c2b9435790aa054c73086f11e6e28c498688910efa3a743b2835712c64492518c85502d63af4448877d1d3a1ffc3b281531cc2460c59e489190aa054c730889109661bc439787a91c6e14fc880803b1dc243dc79b8a311e323a82518c85502a63164730489190aa054c730889118b23a82448c85502a6398471b8ee1220205ac75e81b7863e3e2a0a9ca3110aa054c74e877d101e05ac75e930d11320c943ee93b5036d1b566e288db111106de39787ab0f520a3429b8ec121221b520a9ca31261a226442a816b1d7a0c943ee872f036e324c86e88910dbe43dc29f8b110eca1eb41468152912328c498687dd113221540b58ebd21ba1b7c5e285a10dce16a42da88912249324e518816b261a215475e8bc5146205ac0db8b110eca4c3442a8ebd108222644908611092215d46498f3b253e37d48928def15aa43da79dca3102d606dc5888765261a215475e88411132) (ReplayFast.packedGroup 6 0x2ddc4d6804723ee1b7c3728c691381435615090d50776074465f8b8f03462b946ac4b5f96be030a7e1c13b22d11d663ac831b21b63aa44ce832b13521f8c150897f20864de47a947598636436c754899d065626a40d282a112fe4f443ac904313a214dc44989cd15b61d6c78e810f0cbd3aa675490451352069482289a918323ccc1dd8fc2a2031c1c6ea4ea98f1e26d40039111220e44044de93790fde3aa46ea5107800e441c8fb511193621e3c4da806d00d601a4026804900964f6c4a091011b32441e36f8842a203001c4d686e717f5436e18d90db13520cbc192832b133226844ce878f21ef12ac4da478f90321e3a86dcfd121b626841908327133a036c4cc50db895626d485c89991a2b011468a50d5856e0eec8f44e278e12389a85cc5b3136142c61cd91bca123273457189a895db2bb44cc48cb912a232a822c89910de2732815cec1134940660a9885e9f4711547d15005860e26c27fcc7430d021dd43934ff1919627227edc257171d10660448087079e10627e8cfa113593f0e4e88893139912ae2d289b08117021404584aa9f4316bc4d84f95950a2f2c53c49c3865a34e24c7c2b7203124c6340898e8e1f067432a8ce68d9b0d249e846578d0e13b40b9928f250118ee64089ee82071c3c49887050c7629740819223125616ec4f78a2114f6195c3668fd91531195e498892b14421c1491189ef02362a94536831b069e0d545048a4b054a411231dc6571e6a16ec31d4931926229ec2dd89c292633e541ed8a6d16ae374c4984f958e16202454c880b1e6a29ec4068a2124464c5452e4f858b7a44d27a9c1a527a23d1629b8e0d0f62384488e4f3b864228344bf92c09e6f0a848364f19901e392e72581829def3cc446d4ee5a67e1e0c068906e958b26344a68ac49dc32a0c44c8a3e9d7b222c44483f511b5036640980d89d632a6c44c8a449ceb333c8384c858cf61ddc3934bd38f9e223257dc7012029270e3858103820620fa218c4311e89232e00089d090471b7c96b475986420cb44d089990ce30a841f9906c83b31a040ec44bb853206949e8843b00aa1a9218ecb4513dd05d62d98bbc82ab1b944ad40c5866e02fa027c05d018a3ac402786031549013e06280cb00ba208c33d867f0cfa1f3c062804f154605545de85a100ba29b418385b314f627bc8438bd282ab017473a92810c020a7c3ac87ab0f6637c429f8655051211b4086c4bb0d6903761838a7a818b19e43748822817b011c740404f80ba2bec504804f1442490418f831d154627bca2d8a4a809f2bec02781671d7a017418d80c502aa05d433c8ab30a5202f496e8aa3002a232a05ec1ef1566207c37790432172271c004813b017a043491b8abb01b905d6062815515f6013c0b38ebd063601744e180cb1c2a3b84551919925ba3fc482140c5809e059c02e8afb0f9e20345518c8525ba05d406280150ce21ab20aac04f02ce017457d831b2862270c0658ee115464b748218afb00ba50c40658aa325ba0c6c027816713863b8475e862502a93b8606280152712030c1894ebd93861572758c70501d10556027807f07ce47e4a1881670bda055427f851900ce0a6c98d404f809e05d63ac9280809f05d4758804e82eb017433c817501962a8a0bac67f0cfa19e43eb87d50f9e017457d8a09103a4b74920832d01d227bc0ba80a7027a3ac435a86718ce2314a758c1d325012bee18d8afb26c641a41788055009d2bee18d805d1d622a8c3828afb10713ac69b1816706363ac417487d7179e013a758c81d00ba015402786790cfa19fc07480b70d6a27bc284832f2292292a754c67d016d13ee2ae816902ca13ec27680a69d43205c98592ff062539ee2de855915d5395600b86891b193926130816500cd232e06188ca9c5340dc5084e278b8a1d2a712c5f327f914e629c846b09a9385e73d8a5e9beb24bc0408932826b431c09a4def858a1f6a6c8c19d1a91004e0c280129b1b1c9c395852509dd358e1bd83fb07f2003269ac08100fa190a674c081246d23ae4758bf4992702dc05347eb88c21faa628c7fd1be924a63758ee486eb24a41ba4c45903a1b8408f8a9895e72bcc56f85e70bd6148c0064af3828a2bca612c08103ca483a5eec9d311723e947d040fb81f6326a5ecc47f14712f564878a3c96e3205475885c101c63aa49494b4d93aa27e45a2c5b310552cf640786d50f221e4c457c8db24da00323c7cc21247516fe3c288da8afb0a24942451d8c5a1e143c1879d001a198419cc17f180500060008d8c81b33f2489f902b001903460ce800c8003201c000909f0002034406c8403080a236c5f2800c81b30ce459e800101a20f342dd85c50b92147406c8a131422283c4f88df3142d036685084b31736436c06c8fe10082297a28ec8750b763cd400385c50b92168402e89e313be27940e5856b0be6046c4f6433980022cf406885bb0b8a1b345cd92490cf21bac3be8ef71dce07f491b8c4480032cf425988750b763cd400385c50b9216840008a4f14be278419c8a130a3a27ec18f8f8b016229e45ee8c5115c6010451e451d8b76000452f805d14de171452788751e6a201c5ec85a10be62cec2df43398b76034459e84b30002297c2e489e107e628f4020870b067101064fd81431fb500068098b3d096603441e688750b763cd400385c50b921684403805d0082))) (q (q (ReplayFast.packedGroup 6 0x2d1c4144c15818e46c25a3c5a10b5a198431789b48d67021435988af95da274408389a10eb216444d28419105b1c3429f8dc111b62ddc42b82a10f0600340ce8d2900aa197a359c0850d661f0a40dc10713421d6440d47c39352041c4d087590f86274440dc3d527751f0e4d48759168e1f0a2c8c6d51b8a1e0c45742c185420b02255c70703aa0ba43eb8c29057902160428591011612ac4e88811136a1d6480244ab810a26942c8808b020e26843ac83dd182a02142c8808b095626b4359c9b1000e1d6415088290b661aca255c06900d6012c0368049009a251437284ab133a001c4d8882d0b5e26a44d589bd0e02451a255c6e50eb22ea2045c06900d6012c0368049009a251408389a1095626b440d89a9011626d440889d111262734571886f128226c458c899c811701a4035804b00da0124026808b1289206e44b89d1102226d4045c5a9011512ae57689d1102226d4255881a95db225c44989a9139a060642b8181138b1d6c56d481b934a1f3c08389a10eb220742bb881b138a10664d49045133a0e1c20c49c580ba01a4035804b00da0124026894505421c344e28aed186e18447d6933f111e003442b8d291dca14348d54aed90ea42fc2a5810713420a843868c371f5a25fc57649c5820e2684036806b00d20134024804b113e43fc4ce8e511281164608389a1010a2694248806d00d601a402680490096203c40a89d1136a21341ee8591112e224c4d489cd15c6001c4ab8941136226e42d289ab0c2a26b4440876516ed164640a89b5095620546534085810a16441e68e7b13520fb44e88fa3000e2712653d0b91369164604283cd0eb216844d885a50b5e16cc4da89ad133220444e88fa30e1a14fc657859121b23052416c10721ba2682359c99905830d4c7f5408580da01ac034804d0092012c3598fa1128a021416080071f723e8c3e7810713421d6492a86e1137a26c42d989991e1223744bf89cd133a26a4420839b011a1594431408580d201ac025806d009201344a282c1105a3e8c4e88811136a021485f488391063cbc77240858a961f3c0838759103a02148b68999137a237465390ff139a4824754482d80d201ac025806d009201344a28759217226d440889d1105a30569dd89a8905b1d64416916d133230544de50b9810a20b44cc4fa1902a26d440789d1000e3e8c25589c4858326b43ac8fa11cf626a416089cd177a3f4644989d112fe20444cc8085136939ee7e888991cf53f463ac93ba9f87225c86e46b3820e26843598fb907aa26a44d885b312fe26627dcc9d1102243da7d1c8931cf73c244e64c159c1e26745b1889315c62732416c75900da01ac034804d0092012c414882d0fbe250203bc07700cd20b63e987cf0eb220a441687e30dbe3b8c4ce46b380da01ac034804d0092012c60a89d1217e204440789b5128a02144cc8e7b0d653aa63e7870713621ab46f5c5f319e51ace4da87cf1bd626f435981d50e02267435687e308aa153c4e690a9136137ae034806b009601b4024804d1bd6251273dce7b1bd626f43ac8755177a273273dc75900da01ac034804d0092012c653916d1281329e3aa89cd113225fc4d44085820e26843ac8085010e329a6f5c75922d9305608389a107aa26a43ac82c11b022732359c7cf0d5e1acc36f87071f450b063e983ab07663cbc43641078eb2041c4ce87e3058220a460a90f685830b044d48897184e274260ad0b910320b044d487590682039461085591cf6458c316862b13a2003444b824f168f0f349dd49c58eb220a2160cdeb020e26743ac92d700d201ac025806d009201345a38ea905823f0c4a28707067630544e682a117f2215c4e29342858337ac16089b5067626b4023808b138207bc8b84ea99bd60b044da8b4712f626b404589c115531bbc2688f3681171b9423f808a92f7069419d85c70e0e32a40228e531552038429c806702ca059c4bd800d0a663b147dc4deba1ee0b06083899d0fc61d646f589cd058237244e8881f912620a2160c06900d6012c0368049009a2d1c19d881f128a37ac4e689c5058244ba4e2cb47079a0fcc82189d111263ce438082a11c1a1d0c4e24deb95c62d1a60acb470dca26b43aa8856968f041c4ce875900da01ac034804d0092012c4a08b4705824b5c37386e1135a04ec4e042c1a1720b041848ca91fa10b0685c85a1058212ac4da833b01ca30543fa83011bd52d1e5a38ea9220d44be88f90b8a20f3cdc85c4ea9968e410c29b8ea90c5614ac4da8b770b5226b2754c5a121b242e25a3c04b009a01a4035806d00922504083899d0eb24b5c8b686e7138226b40f78b472256410a083c335220e3aa40835125a11616540e3855893571d6447c41079332441c3ac8085010e041c4de89ab27b5041e4cc91070eb202140438107220e1d64036806b00d20134024804b230245b44a25107a20e42e685c8998a20f43dc796c3350f1d1d6618d84910eb226841908327064a26744cc89a9034a0a844bf86cd079a45241dd853d139a436c4e888931e5a197c30888669e5b143479650db8a7a3cc41fb88db001a197c28693648eb3436c3ac8999065a0cbc4ce89a900da01ac034804d0092012c1508f3321aa27444e687dd1126441c8fb86df223a251437089bd03aa2fe48f5511d8efe01e2888c70117f1441e79989d121aa273444987dd0542) (ReplayFast.packedGroup 6 0x25d44b08e851f311f262488033006200d436287c905f51fd625c896509221adc01980310fea1b9437089711302011441782fd079a0f544bf896c905f259418d832124f625823fac0330062430c4b487f506360c84192896112da0e9461647f5806200cc248896713662644437896089731d2c4bc895709721d664ce8558897312e43a5897912ae18ac8b144b9897225c4372874b12f2255c2de8aeb001a1d644cc44b98e9625e44ab80e50b822d9c25c882f1952066c4b6800d112e1fd492a499d90320d046104999a4aa225c4b69043053241b23fac6df24f912e618d874b12f203945b38759033618bc09386610972165a3acc74b12f20394006875905862aac3fa827920d91d668218bdf12da32ac3ac495792ba255c4b0899d13322d8a4cec893112e26444b68181208225c24abc6b712ae2664648882913020cbc08b896c933316cc4ba49579126225c4c890d512d912ae35886b50fae19fc33e8bcf01720bba08bc1d5068e0a843808b610446086c4a58f9125b212ac92e8047022e2eba4a5c3470e020754150822316c245241dc8757129e1ad433e906908d602dc02349458eae359a3f2c491006600d43f2494186422592465c6c7131122ce4a1823f26e921c63fd80011329206e2bb881a900320fc5ed87b08e971d2c4be854b100200c401a8871131a160c30a800102051d2e3a5898d10e320042bb89751037169481f47e58dc21a8a3acc32b12c11d2e35b80ca8d6715dc2d1903e8bab49ac41544f58de6313413d8b9689c728442d28a12883f494455043e1856e07bc5fa83352302408c7be82ea845b304c4298a848357496c52785af14bd04de11f8237028204dc2718066820f01f403f8d6320b9022e3a281ab045a022c083886a86c704ac2ea422d8e8a21ac3ba87450d021c945828ada8357046c54687010abd022e08d874514b221ac0d582a1011506ae29e8ada8117012408d83ab14662b6c4ab808910a629a43a28b35140a0a9c27a8385152a1b8c23086670e2225344c6808b0f5e2a8c914876517d61b0436191cf08f206ac0e087f3045a0f841b1410795b61d1429d870d1d21022e1de8adb07561d143bb9289160a06e2044c11b1505021e5db8a78810b088411181e9224101b60358ba313b628f451d91ef19d501ae50989d71422285405885a7129501a63588441163d013645f8dfa80971f942fd8ecc803b012400e8f770085012604289c90112012406589b8809301a4035804b00da01240268089128a021c4da8085139200044e88615011617144d8896b1359022e04589cd020e17cc4d84107883e041c4d8441f810a1c2c4e44107810a27240838efd1341041e20f8087136a02144e4800113a2041c6758bad133a0f543a589a8883f02144e48b571331021e083806900d6012c0368049009a02244a280851392021c20f89a90d660d3c1a1899d1342200c1528759139a1d7c4a089b1019626e464d89a500b225dc4594759810a2724359834f133a0c6c20f89a9020e42c2359c0851cba272220fc0851cbe2722083c0851392041c08d89cc820f02144e488cb13523db42d082a10e160d54034806b009601b4024804d011225140009223214616ec4e88999135a011c00389b1019626d411189b9214e17cc4de8cdd03aa02c44ce4089810a272440486f90112337c04589cd119626a45cc8a308117021408d89c8811302144e48627011602144e48089010e0c6c1aa83431352107c4d0408b9fe20216025804d00d201ac03680490d66250404586e113821b9c4d686df0fbe02143ac853f10e2273408389a9105a2ddc4e88c330d9e224c0ce8caf168d041e43889cd00960134034806b00da0124359894101161b844e0810713421d6404488991036274459e902a903721c44e68899103521c6784804b009a01a4035806d00921acc4a0808b0dce26b40c089a9010a076c08389a10eb2124443848af8b6602c4818408b9356012c026806900d601b402486b312822bb44d48897113227444e68c290e1a14fc6e088db1ae222bc784808a95db2bb44e8804b009a01a4035806d00921acc4a0882d18512bb64d58aed134a02140ed810713421d642488d0695db012c026806900d601b402486b312822dc44e88aed18533aa44d64b7187da20744168c030b2225fc78485ab1fa227324d5c04b009a01a4035806d00921acc4a087df13552d962ac848f16e126ae3ac925490e3375c4d246b38d6626c23e1c4910eca2f5c83746b38e021acc3e182a117f226ac4498aed139a1d5456d887093571acc3e182a10e0202144e889ab138207b43be8ccf18521ec24d5c6b30f86274441689ad0b5e1f843ac90528f871c0404281071352225c44c89d1139a1d54784902d17d2481c0e681f88d671f843808085020e1d641838829136a16bc2d989ad133232bc24786b313521f0c40d881113a11ace1508b77050e056220cc7d50ab206bc357408593623e8c4e88e7b0d6626b44d589bd1e5e021408389a10eb216444d2841905422b8c5b289cd133a3e2c4cc8f8f834a0d4c4bf93d31e623d147c74fa39cf61acc4d689b1135626f444b889321213e8629e914c9c2314dc70886589e5f1acc4d6804b009a01a4035806d00921c044a08ea9936226ae3ef85af135539ee35989ad0eb2001c4d88ca78b5e20a2614c5370019107e1ea841e807b1f5401e4b479332)) (q (ReplayFast.packedGroup 6 0x257453c470980821714403880b10121fc44be87650e1214fc5ab880092fb331c0814975823625c402088070206202c40688090fe22d5c61192450e8622544ba8767157125e644e87f492eb2a748278a0292e320245328c3d1016020c40488070206433c5398fff00d50106405808300d6201c081880916ae010453990cf14ca3ffc4f3496d93be297c7ec8a4c80832d5c405808301ee01ac4038103008225b44ef8e171d4e29324b6c8070206020c4b689e3076227724b6d20100d6202c04180f7100e040c03d8fd914a112f644a83d5191212f24b4c9df191227e2020cb571016020c03587d30f9e297c4f08a3d149e16c44b48a71270a27ec0588961076a0104259496994de297c07b800708c2046c8ec8a7892cb21c43fa496194f201d44fd495da4722a5c5478a851ada281a4abd1330869250673e89e28107202c404808280930124562473f80921cfa017c02f00924142476c02f00922f7228bc049005e145a1c4c049071111f6017804908f902ae01780490155238e01780491fd1232e0248f8c917b01248da40d58092035245cc02f00925062458c049005e420a310c049005e1882254c049005e12a2126c049005e09323f9c02f00921fca454c02f00923e92010c02f00920082241c0490905229e0178f00914b00bc0248ed0800b00bc00248a3805e229244ec02f1139228601780491585222e0178049117921c6024802f117120f60178049115101be017804900dd014e0248052905f0124453481b8092228a3fac04911611f96017804918e11ae60248af88b4f0de4620406b901a01ac08d8a1e89b7212c866406b901a202c40484db13e2032c0038b5700d5136e40687f5141e1c244058a1314221f4c3e785a709b64e1450b45a78b4e50144eb44db9ee6203440d8a0d0fe2202c40381031012032c3fa8a0f0fca284450a80f71426012401788411e8618544b18fc504ea274c45488ed1dde199c30a85f310821ae424093a709b6174a40dc80d0fea389c50747e5800e215471587e51c4e27c23fac80d1016284c40381031012032c50a8615142225ac7b947e590aa38ac727806a8f933d9c4fd47939aba13fc72a474b8f0a3792359ca4312de28ea353c98b1465132e38684ca8a471cb42919094842b06942e082151f9d08b6116926e833306640718122806333d401845c39d86327225cc841211d09460d28ef72745085629f90d90976016e3159154806b06949184031a67e0032017c05b131a001c4ba8031132a00d44ae85b3005e09444b64033891e1bec19d8be315a2335410a402f8066261437a84b9005e00cc4c2867912ea016c4c6803512ba16cc0038f991052258418d83270b8512e6017897500b6263401a895d0b66001c019898513023e64553882912c21b9c193897112ca44745bb43758c5e30ca017c97500b626340188995006626144498991030225c417d802f13010bee15086f5245500d6018899500b62634019898506ea224c44b899112da0a849e98adb0eb63e82017c05b131a16bc017803505f50dd64ba800700b6263401989850dea0dd44b885af105247dc18d86e7130219e425c896d06560c944b085c39baa259225cc033130a19e437a805b131a2aa44b2832112c2075490643758066261437a897500b62634282804512f20c1c1ba896d01b60a844b08c6912810dd601989850dea016c4c6832b064a25844b281ef230249f489592fe85fb224c8964031897225e44ba805b131a00cc4c2802f006a18b45a489710b5e00c436f86ef1e7a2602018c9750066261425c897906ea258401887d51a9e1562018c033130a00c424a862d169225c402d898d009a257419682fc809b18b440785bd0b320134843879303da46b217ec05b131a16bc17e403180b6263401989850c5a2d244b885af005e00c455b8d230b7a25741968f9686eb12e44bc8033130a0dd4283c48f0df62adc3168aca8a0b1bec24785c101bd0dd64ba84b912f2141402e897d0a8a001c02d898d12e216bc1ba856a8a0b01744be8033130a17bc2f989910c5a300c434946b17ce4f14006850702fe197a25cc97500b62634248881a86eb00cc4c2845508c235844c042fb8dce3cf202dc033130a0bec02d897085f70bec4bc8975000226543fe86b285fb00bc0188f9685f70bf417d895d006626147918971101200bc018909f11c60dd44b08b851d7625d217ec0331736261217dc033107a2612019c03310e200cc3a5897905f60bf44c086e31b7e25c217ec74b12f200cc17d86df12ea202c0178031107220dc18d85a10b8625742828f9712c10bee3a5897900664eac333875f130100ce003898d09221d2c4bc84b9132a0bf44ae86a70fca1fd41a989650e9625e4019803111420bec4b082ad0f9225a23f2c74b12f21f944c4866f09221adc3fa89650642258406d81171e7e4eaa3fac0e50fea30d2353c96d05fa25744c6874b12f212e44ca8811006600c43fb859112ca25a41e786a685fb1d2c4bc898d09722654601898d097226543a5897910220f3417e8965080a100c45f8afc85fb263425c8995105e1244019803105f918fe31f92c68fcb20443bb87e4905f0c9c19789651e6625b23fac301117d1f9683b8fad11151f2640883a505723fbc90a88be897312e44b287f512ba0c9c3f28981006600d43e486e512e2232c38088750e8619ec2af891510ae) (ReplayFast.packedGroup 6 0x2c44f4406d80da1bf403687430e06046c04485f30cf61f9c02088370d5a16842dd914483b326bc84d406d8002040c0fe88950e0621543f3804113720d5434081d90df2488c3138b9b106e27d42dd87751e06080c5ba86eb04fe19448ae81db0d3a01b21aac001020607f444a8703019602242a285f30e160d641aa8a39148216c459d470b9372000408181fd112a1c0c42a8b0d0e1628e45208a43107e429c2dd8e1e937301046e945b193b616c451c49298faa463a0fec0411ba607f2093c19b01c2049a171c00d0a6e18ac9a041fda02607f451882e2897b13e42b542e38e060004081804105c62d5c82a85bb097a022406586810de2189c3ba8f031136080c940827f0d3a4572171cb5703fa00040818db9097a006404441fd8082371c17181fd0112000408180411732489425e42e38e0a2e4c1718ed703fa02242f985450e06000408187e7137227dc4fd89d50b6218545898d8908aa1cbc49490aa937302242f980af27dd07f606581fd000224ac5aa85bb1bf91bae00080411696404c6fe41fd80822e6401d84b301961c0c00081032026189c0fe8765159d07f633c86eb00821fe477381fd00d112f62e789b913ea27ec4ea84bd13e126e64dc904f13b526e62f980af19d628f24dad3011e41163e2c788be93632aec00649a993ee02c44ee411b819619e401d874313524964494407b823601ec381c041179105060a0837c810f274c13a88a080f726c45358a5b00022a940208db914f2021c03d909f136901ee52d8a6b1b7229e42d18001154a26c404387030112151403d8ec7255a4aec2e4918693631c0c03d80cb03b2006203dc07b137226c42d08a1f00022a942dd89bd150a00ec2598e21173629224dec9ed143e29e4067800116b22a9203dc9b91362287c06585bb00f629e24dcc5c9136126d64b58a9691ab23540c949b196ae1c0c5358ec713da296c2d88b371362281c0208b6a936329ac05889b080f729ac000808914b627b42d8807b154926c6535800701962d0404449ad89d600324a3c8a90fe9235603788d48ebf06345ef47038e0625f40008aa50ebe0f3494b8cf712911d7e3818c591c6e1d7c49592448e07010438185a120911c0e3af800101962a943818a9726ce3e52381c7030082251a15dc2bb167d26ae3ab8ad693531d0c94148278d0237bc276882704ee4caa050c15b0141238605680b312f1001600288e0934b11fc4d0c57f05ea1a8a4ccc3f71b75265676a8ecb146d25ee843812491670cec09d81ef2351210e51c889714b914ee386853b09a92076246853509a5088610f825b04411e363708a7084a329843c68a7d04a203945378b5715060d044bd845b147e493c4fe478d8d1a1e32128cb571506171c26181a51f9e0cf478e8251150a224c543478d8a7e171c022870d195e49f426a8503088249c2261ca83147e225c6138a8688b71c3442143ffa21e45dc36a83ff0687130c0c1416b8d1222ca082c7af0a6e14f46c8800c81132074044810514fe1be400081030f1a38dc5ab89fd13c60d0c2dd85c514de011c0b58b0d142a322451f4343820a29fc71b89fd16ae2a148c38f6d142a116c51f4105950a2984020870b16ae337c4f189fd0162041453785bb1eda20fc51f834313290416020800102062a143858cdf13fa2d5c35b8577133229448518c230e5e04124ccca610f1a29f45ab89e300821c2c66f8df313f9265603a8a1493231ffc705478d903a022460589910f1a28fc0208a850dfa20e422d834f13f9116e22d8074932324ac50a478d903a25f454143ff90aa443c8bb8c1308020ffc006878d108a0ff450a83ed147e1edc3e78041101e2a0c7708a7f284629f43a187010e4a14643d4498d85723a0a0f0c88b11be07824c5c19b218204824c4c75b10e5261603f807d0936005c0fc49758e1625d24c1c18d216526064c18a72904f1e2439645e38bc6209a4bec041173125d6020883692e3018498d825b129d25768438120928b2ee461990b700192506344872a906319f433f80b6900f0afc403800c901b075419a89451fc9202e4f385ad14e520267eb8ade900f0fec1a848019536280c1908a1a89f7051403e8fcb06fa0d4427d83ca8e132a8c548919715310d2e2ae81470bd506ee39c87370fe906be0068bdf050206ea0a4d0870b31020e3e9891703aa2f3c93b91a30cbd01ae3f486be8083046c0d780411016020c07b8807020601ac52f8e172146293423f8b5716d901ae0d781490082202c04180f700d60d2c53790a314a211fc51887051dda25021a5c041214606bc0a488071016040c1a589fb076227da1a5c1490082202c1a58a7906aa2c34382883f1dda16843a989e086970d2c52d85f319d62d5c4ee434b900e040c30a896b035f0524041880b101229cc5328e8f140233ac61e414980823db402090a3101a202441885c9008e0d2c1508b39044606bc92e81f912120a1c73240419016020c07b800700d6201c081804112e2052451d811b14d61afc64c89f882930524041881d0112201c0818083147e25c4020880b01ee001c0358a850d7e32644fe414992e2020c03588070206202c406884b0e120f5474f8a3d10020f5407b8007029201646f047098236202c3848a3d010620068f7880113ea33ac5ab89da9003326402047098082326408d88070206212c041806b101620243f889750e12)))) (q (q (q (ReplayFast.packedGroup 6 0x12441fb8a8712562a14887889315ae14dc29f904311fe294450a8daf181a0b945de85a9005d2b5e0448a8307ee2a1c4958a8505423ec43d8492b85421b344fe8089150624ac3d787b10ba22b9436f81a30cc6168496b492b94c21b344fe808915061f8c29f8a51125616bc41190c891ff0fa46d543f785420fdc1fa88db001a23fc29b8ba70f6217447c1886c91ff022454186cd13fa1f8c29b8ba70f621b7c41585a10cc219640d1850d0c1d1b3615088ff14fe02245418b35167e224c543877d0d9923fe0448a83166a2cfc4498a8711fe1e143c18fad001a067460f46cd81122a0c59a878f0fba1b3456b882a91ff02245418b35167e224c54388ff07ee2d2c15086cd0f5e1cbc35b808915062cd459f8893150e045c53e8667105a29443ee8b9f14c123fe0448a83166a2cfc4498a870f1e1f740c18de5053229bc3668b5511fe278a5aac349034a3cc25a5c5370a7a00348a4933f07ea0a649744b3f967e2a1c5a58b3714fd2d2e59f8a87105a294459a878f011205545414b3f966a1e3c0448a83167e28544b3808915060a84366911d14fe045c5764b4794fa1b8453f4b3f966a0ffc0448a83167e1d945878d7f079a28ac1d2891b8542246a59fcb350f1e02245418b3f12cd2d0639d881a967f0a84366c6df0f62399470e91490d9a011c0854b3999ae1b748c64b37901e3ad489c8ebd0f22003256bcad714c12cd64378a848f1f2cd43c78a60966b2c3418d80891506224c7708a871e66285419389e3034a25fc1508c191643436c8a4478f961a0224541878f142a0c941938a3f13c6036c56b81a514a230644a58a7d0dce2c823c7cb0d056e1e3c56b8b3514fa45a408b4b358f1e2c340448a8305421bac59086df0dc21ec488e8a7e96430224590478f961a0c6c0448a83147e0cbc4f1878f14de169459a8a7d08b629443738d98966b075441b93c31ba92c860478a82961b27f40448a83065a278c1908a15065628fc5868b13933a03942ac830100b6458a586ca6101122a0c537832d13c60c8450a832b147e0c6c586808915063cdc150904327fe3d4a586c1a501122a0c449931919e22a1a46ec70703aa20dc6ea88dc8d7f022454187dd14de2c3435f808915060cac192832f13fa28544f181d50df24f6a35fc08915061afc5374b0d81122a0c36f86ff17f62942584c97d150d2bf60448a8311322be67848a84932b0d34383941c88430224541849108422a1c1ae899508262c241b483870656106c136841d02e21afc017442181122a0c19587e3084218b446d8a6f24aa1b7c14b8af8884310840c8808915060cac3f188290b42198429f8a510b5e2982210c38701122a0c19587e324aa1b7c57e8421051a2be45378a611f321fdc4f14afd9936285257cc08915060cac3f188290b4216a42d68a5113c614fc61b87b10f0a236c82b800c8d7f0c1c53043ff87fe304a046c7e1011a158435f498781122a0c3c792550dbe3cb40228505069a29fc4c38aed8dc229f23c7c08915060c6c192878f14292b5e0448a830b5e16cc52880db13c52b3e0448a8323ee495486e831b06560cbc50a89fd13c61e3c53085a514dd2b1653e805d15212ade3be8ab6958715642cf4ab78dda19e455b4abb860e27e255bc80f155310c44444a3187de10e2185c30b204520e61a3883893a3072437790ba939b1dd43d64209831608224e4c2a1086a306480a817f186527163728e709383199c3518a8b03c126f640787f8937328444d7c01900f526b65e78f9a92fb204467a8dc5001a22fc9364969800e2184432914f00ba315a1ffc855221e3a8c3bb83fe821714dc29e8909229230640bf81a317be042a495c5af0eaa23e453e48878b72206424786f319aa3abc2ac80eb0b3520fe50e89eb146629a40db8a04907307547da86b1057a119c023900c906f20c4834470b8e1620fc21c89c50e1620fc21c805512561e146f28a7308760c6c0008a95110e20dc41c4887952e10ec18d8439179e0ea41dc8a2f12fe221a495c8db20de060a41fc2990f36060a41cca65152e1f7466548379512000454a86e7105a2952385c70b03460fd41fb800d0a6e10ac9b28ae500022f3c4c987830f621b7c1f98a19152a06944f3832710562ddc2da8a548e170fd41fb800d0a6e236c32f870b084b0fd41fb800d084a01549b2470b87ea0fdc00687830a6e236c32f85d1152e0fb451783f300022a5460c82a127a6280496088868e0b215c4bf85cc8dfb0a7c6a446f9817620c44a745f189ae17c42e946eb866614f429b90431d311a7657283bf071517469aa8b8e8b931d942d885c58eb614f415087ae8b632b6c1c5c2a127a50d6638082a1164240521aac9ad0e5107f61ec8f3880db006451d81fd00d909fe1ea89908407297c6478a4c83fb1c14000810305960064020904916ae404c5a5838b12d2297a036c06d0002040c00c8a650ff6032c5308a3b112a2104531866703fa284456385d1124107f6000810317da16842e285bb149a297c07b8e1718fd01b60008103003235f451d405787aa284200cc001020607f444a87030406015c0368855003226e45ab91ef1a35080e02b870313722c3202bc0411b8e000408181fd112a25f402090490b92276c42a87e70e0628e470f80571c6e27d405886fd10720c6c2d18543125628341528ef080af168c2a180cb1486015c044411b9406) (ReplayFast.packedGroup 6 0x1c473186850d063324075917d06311b3641893da8d931a146a746bf8556228a2e1c8150da5162675a88be8aaf3ad44078be51fa5130e2ab90868807001c8fb4251915235fa018c8110062506c45f403190224084018410f892e342a046c559047e43e2044c58914fa09440878089011a28542618a3f0d7e043c044808d142a130c5308403147e2a0c2df8c8113c516fe3ac91628b1309443c7810f0112023450a84c314c22a0c2c485a50b5e29bc528888719da29fa2c4c10f04a21e3c044808d142a130c2c48a8284a32a14128810f01122a0c51f832b10de27f2210c53f0b724422128c08d142a309c543810f0112130c5418a610fc2100c51f83071f5e20a4640925514de29442d089e30dbe14fc93e866104a23cb41a0804503362d9c7ee408d81122a0c53087e1021e28fc192808d13fa1084414842101122a0c53087e1021e28fc2d285b30b5e29bc4f1898714a110860878a3f01122a0c44c8b34811b0224541810f147e0bcc5308403011a226444b8a85150e3c2421085a50b6616bc53789e314a2300c01b929b186110862018d7114fe0224541810f147e0c9496b8e510dca29f452887550a7e34345f4408d821e28fc2108a2b15f2043c51f842114560224541832514c2100c24885bf0b4a16bc5378a5116120f540468a7f182a328a2dfc10f147e022454183250b132ac453044a990e241842544503916e070a201c10f147e022454184910c22100c2c48a6f0b7e2a1c69a88970b861e3c36486cd14fe1bcc69c89e3195e140c9268eaa8d9b170c0878a3f0b7e2a1c2c4878f01122a0c44b89670d7e2bb2364c5c30f1e0224541810f147e16fc54388970b1229bc9688a508b872a140878a3f01122a0c2df8a87112e18442488f0911ad16fe2c48a6f021e28fc0448a83184e285419285bf13fa1f8c2e18a510b5220ac41486e514fe2bf490345c3a2be236a2dfc0891506043c51f8c27142a0c9446d858914de21bc54287dd1dc21afc5de925514fa16a43708a5114fe14fc27a45898b860224541862d150e44340878a3f112e18442c48921142916260448a83021e28fc3168a87112e184424888d700b6100c15f86c90d9a1b7c315805b080616fc0448a830b26162405087c3251a08e453e8a7f01d61b94528853f08ce132a366c5c3150a1e3c0448a830fba18b4543810f180a28fa050c2bf1ac602841c145c380b6100c2e18a1510321b348bc89fc8d9b043c51f8089150618b454388970d99170e0878a3f01122a0c3168a87112e170c4fe86cd88423c2451545c381122a0c0878a3f0c5a2a1c44b86110b862482201c6cd10fe100c8af8a508807022454185bf0d9a21fc3168a6f132229f43ef8403142a043c51f832513771b9c487499181122a0c0878a3f08062854192827b132229442d487010f561d545428ee11779264629f86ff0f6121fe308810f147e02245418491150e225c46b80891506043c51f8a87112e18447848491079a443443f48d79ee228aa366c18d0b7e043c46d805b1376379c543840f0a4e1b3453e87c3000e043c51f808915062a1c44b8ace8f87022454186e11dbe29fa366c10f147e022454188971e121afc54245bf8b7e043c51f80891506225c3b2861109221b3469f479b8736264415288d68d9b043c51f80891506225c3b2861109221b3402c810f147e022454188970eca184424891748d9b443443d43ff867a0afc75043f7a75e3632087c3f701122a0c36689fd0fc6043c3cc800b150a1e3c5a385ef07fe3b9432f8a8715ae2cba1ffc3f707fe16fe2df8a8687ff0fdc087800b150a2d1c2f783ff0f1e022454186cd13fa1f8c44987c315ae4952005c7990f361d6c5728adb0c1a002a5b1c28916ab0634295800c968f0fdc087879b01122a0c5a38893150e1e143c188db001a3b9402a8d28968f0ffc087872f01122a0c36689fd0fc6217a56bc10f07ee022454181a3033a2f3c6198b46821f043c42b8a50877b224c5b1410f96aa2b5c5428b6d0d9a27f40448a8306420cb450a89e31e6e06941de9043021e2d825b6ca7d0d9a27f40448a830dce1f8c6418a6096c339dc8f64ad781122a0c53e86e715ad2d561fb876501122a0c36689fd0fc62d543728a7f0efa0bec6198a87150a0674449878f10522c442da83cd1076278a5aac08915061b344fe87e315ae2a1417d8a7f2082278c0d28a610b5e20ac18d8f1d167f47b4586c2a122212b5e3c783f70d9a27f40448a8325ae259c2d48a8714de18b43c188111f5a2232411c89320111e9e29f86ff0f51171644793b903050fde2e28a8507ee1b344fe808915061e9c29f8a5115ae1b9c4118a7c95af1e3c0448a8325ae259c2d48a871bca29ba411c6cd13fa171454287a70a7e29441fb808915061b9453f897f13c616d45b188931e322a1a3d3c5c5150a1e3c1fb808915061b344fe897f05422ddc4f187b114a216d441145c587ee04dc2e28ad70f4e193c3d2843895af17141fb85d110e62b940d182a1087117162e28ada826f04dc56d860b0a7a1d6c32f842f0f5d04de09b87a715ca1e9471947a78a7a43248f687a725c104de2e8887323e62b9203bc23d046e04dc00684df21f601da495cadb1d1a2ed21fbc08915061b344fe83f7161a0c841968a85142a278c4959042877b18345c7860b077a369a495c2a10a6e1a743d743f7879a1b344fe80891506)) (q (ReplayFast.packedGroup 6 0x2cdc6d8879f06962d3c38583b906a620b42d5904706850d2e000831b053218cc4c992890f5614fc5a586df06a616ac4158343800220fc55040b58cf61ddc3a1872500ba459429b8933016a355400684010ea102d63bb8743016a19ec392805d02d61c043a1867b0d5e37d44aa42c78022218a05ac7431909028605a807d01020ff415f805d1276446c14180a0845b0004952418780023d720a0c00106ca2ef205ac8db0c6d004e000921b15410046008917700ba3daa008c011221e1ddc009404f858a0502009c011221e08b405a804f00261a1c0c34013802602d4008822d221e0b1482c88da802700441168013009e01dc3e782c680ef1c9c03b8724858f004411686d5221d02d6008910f08e6004405a888f221d02d6000804f0e4e004411680130e4a01dc11e8089108a443c8ad8a1f15420f3420083ed06e6003452484e909be0c941fb82c70fa2204453c87c70f7e0be47f080c7016a27b2163c0111112443a05ac0b5014d061e393823d11b5013e3a18001002202244228a8f154208b488787b712fa24ec50f86d5101e2a5c370804f14920c942ea404f809e2d3a0b9c83d120505ae1a18590809f0fb41d485c4802700441168017047e1a2458e8523212a146400980f10f264ce44a14013802208b46218b1d002e08fc34490950a461464008822d002605748dc865e802301746708011028a013c1628147047e1a240b5872d16de1e3c57084eb11fe4d6c207416b80ba33842d38010809f01746708011028a013c1bc8ad8809f01746708b0100ba3384008813f0bbe05ca008c01100ba3384162804f070203c411b855d25022bca027c18700ba33841aa816b000201746708187058e21041aa910309b22824027878f07961d0c25c8a91188a1bda027c05d19c2061c1638355162e0d2c162804f15ba50241d38513001a06340c584fa874f502456e855d00ba21045048a4b058a1efc25c83a700ce059405380c70316003411e8383079a328a1d3c05d1082282452584d9046e0994393867b152231148f8404f80020174163884119c2061c1aa9103009e0d2e02e82c7108213640c38ce10696490496e83cb074e4a042c4434b80ba061c67083a502d50b1e000818700ba33841628aa1083e2924163832f06560c944f68a07143e0f2c202855d19250b1e000805d083e440c0c38ce1058e05ae1d68fd7075e13940b5834a883f061c02e8ce106ab0e9c89984e5163a0d2a163c18700ba338416282c70a260f2c2ae8405014e0594671942106d60fec1aa440580ba33840c383cb0a2600e4006840528110f2e58e930f09d64d6a163ca49140e0e140c3805d19c20b143db8949143e0b1c1e5816b02d24fe402e8ce1261e1a249088bbf083e179a1e5c05d19c20b143df855d209a029a163c001162e281c55081651c92338c5d48067284205ac1b586df04ba1c9c340867b24ba2a5c1ad8f3e830f000402e8ce1058a1f1c3db8765030e139427587210e461c6c1c18381240a23fc2be8b63070a3f5c006910307f6479c20f85e702d20f2c99782c7014e02a4027884105ba281a027c05d09b2013c5048a91188a2ea2163c001083e01746708f1b03b616ec42082c7009e1c2440a88268b7700040ed91e70f8e2a945248939143d107e00091e700ba440c2aa841f058f210425c84d914da29ec08e8a4a830f017467081870bda17a42ae823f12820154078418780ba33841628187058e0d2e940834a8ab70cbc4f74187846e3f2c1c0828904ca1cac3ea8b550bd9004602e8ce109da156c5bc85eb25022b642958687046e4a3c132837f030e0a2400845a7828a0de2202c00100ba33842d382c50b7631545a78147080a003411e8923239203a413d87aa8b7733840b4815d15be03c4202800c8b4f0174670868709da16ec09f81450b4d16ee5bc805d19c216ec56c92808b774a049178657046e0994144837e82e72d3c0b945898aba50242f588ff09ca13b41628900880b2a948ee910f0aba13ac31285ec867f212c2ed410380022a8400382f313da292419780fb152e040c29f8405067e48cc3c1800c880b101440990268aaf379431f84b38f0a00321a7c0450e1a017429f85c711b6198432c84d502c61424307433f81b2287a081ca790b5a414c52d40fb8efa036207bc001148e276c8a1833e819707bc40b813b0cf2334a00cc7d50f9e15f42cf844d0d96126a000c0191736000203dc5890aad00060658db9135e29940448001020626bc52f807b0032323ca168dda80f71c0c4d78a4c80831cbc6c3403b80ba022200cc07b003200ec2dd8a3a807701ec00c8001020600ec2598a3b07a601044fc834f0c4e01ec00c80010206032c04487bd12e9010603d803b0966000408180191476404c5ab89b9286e277c77580fb00e900ee3cb807b003228eca16807b00321bc48098041137200ec07b8a65214625b212ac1b104a916ee000807b112a040a036c8031a1d01063788041135e0c3403d85bb00da2dac4fc46f1935e1bc245bc2a51db11bc603d8001202626e41868a3b02060f5444a87ff00761bc45c98e1710cd1e5e6dc9013137200ec044800102060f5403d889500321e5a43fc96114791e4e11f80550f2520c607a80a6879705a41e54807912a258a3f0c07f00fa201a3efc0a506311f0e2598a3289b3040c55144d789b2135c4bc478f8d12273a3acc817057e) (ReplayFast.packedGroup 6 0x117a46bd37d08092226948827690834dec1fb483fa7261f0a418d24109b1209e60882e690174b7426c458f901e163a400d14108bd12be22084ae8ebf05fc7d3472d88ce3eda2ffc99d0ab22ad209dc79f063617b418d879f13ea0cb44ed812714720c3c51e85a903de1244070871d1f7e06340c2859d25ba1f6462d86f515a211d48e58e6b0111049e02285c7024e04ea2f6cc33089904ee0f7804502750c3e072899d0ab20c3a2f4d11f0ebe2002293c5e9011104ee09d86fb0b3a512481c430f903207bc2ce830f0fae030c24a91a716c6167a211c5ed01110a060f3830e849f1c3493e8045024e14fc657800d0a52149c3d48ef51e2a19643a28ae682d736b40b5415781ca26742ac9163156a016c0f5824f10020a0414487d701861124396405d93ea146c44c832f13aa12443cf831b00ba055c40c899d0ab2458c308862d00b64b742ff90931a7d055e02e89fb1c7227d428d889924ca0cbc4ea879f02ae17fc074834f92e627da0abc9fb13ea146c71c879f01120cbc4ea889912c6282450189c513ee03a6386927d069d017650189f50a36226419789d51c721e7c18d805d0bfe108c4fd80e9138a27da074c9fb01d20114657853f0b8e407426a86250a4214a478a92810bd2196c0ab806713f211ac2d292be889b1bd40f788171dbe1fe45f8844d0fae1af228dca07081e0cac52444b78b3e146c25b849a90032064072834106291f1e1738fc508bd1efe33e867f01d5170e34085c2800300044b447bd80023d2a382c0010e091ede00088008f3f00048f346a780021a9a024c00100911e5e0008f848f270004758477780023d8a3a8c00117051c8e0008f508e4300045fb435b80020d6a08fc001023d1c7e0008b0a8b5700042d5471b800236da0ffc00103fd032600080c88e17000490e42178002085a384c001262d1c0e0008e608def00049df46f18002352a074c00101d11b5600093e08d170004992436f80020dba32bc001264d18fe0008e2c8c6f00048e646278002497a2efc0011559176e00092288b9b000491345c58002495a2ddc001256d169e000922c86cb00041b245898002412a296c0012381148e00091e48a3300048a74513800234c227dc001220513a6000910489bf000463544b980022532239c001148d117e0008a9a883f000450e440f80022a82202c00114b110060008a7687fb00042e643f7800229a21d3c00114090c8e00089ea85cf000454a427780022a320ecca2f19da28b20d3c21d06a6011a0b5c82919220cac4ff411383b21b4a05acbc5142e324450c40778eee02d43cf8db106860b9c03b816b172e069c0c1915f0225069e0008183152a2a5c50c8a43178a457c6084077800201dc1a187771b621e7c05a81a7167a2a5454b903d0002290c5398a19152a047492141a780ee0d0c3cf8777249203dc521800100ee1ddc6d883430f3e492407b8a19152a2a5c0d388db001a05fc5e28001152a202c6188c10834f000403b877706861e7c92480f7152a28641928a2f00ba02246d88a730a960ab405a89932382069c3329084834f000403b87771b620d0c54a903d152e02d44c98011240a1cbc5de885f101630442f7832281ef01743408d8b031a236c5ef82810d1609dc224909480ef00041a187771b621e7c05a86b700ee40cc17381130a7e03dc50e8a77148e28cc684821113d503de3bb80b50f3e0d0c03b903305ce044c29f80f70dbe1b843d88a8f145a285c520828d11320c9476040f7800202d43cf834300ee40cc173899301ee28d45058a231132437207bc7770f3e0d0c1738db101ee069c50940f78eee02d43cf8343079a01dc81982e7022636c407b43238a7e171c33186590342236c5a786a481ef14fc35b8323074e290410880f687971c3493943a7855a14fc35b832506e63f8410889ec86e722644ad43238a7e287c506889912b603d4108c70d008a171c80e41139b62044a0d3ca79147a2264192895a8233152c48785a91349044e000805d0112264c00891c10232044c00089931e7e069c5ea8a38834f000479f8993034e243c8ff8a5a834f00048e08ac114f104660008119143e28745068a0f14263cfc44c845e823300048e0805d0112046479f8325148228e451e847f0a9616a44d0411980020174044899300224704089c6a714ee35ac54640f58002450c50e8323148d029e0008a1d261229da03bc00106861ddc6d8879f0c623eac29b8d5711121f4c10886590cbe03d42e687770c6222243e987cf06861e7c6ab8fab0342044c08c8c55169e310403b84e9014d03d603f85c701ea069c9cf90f12372029c27484850a5908463bb83430f3e18c46ab88890f9e1f4c78485371f5601fc6d880b506e6059c0b1815d02d2198407882110e4a14b439783a71862121441843a7800216840b481670b9a3a5400083551e7e0e9a108c0010a6e18c41a1879f1aae3c243bb88890f9e0dcc0b186610b4205743e98169070203c40b388751b623cd42f78fab00fe02d4274871f014e1ebc3d480f50dbe1c341088c49079629645348b3b15190f2e00083a7a3ce264c41543738eee017430784ff18810d560008354868700041a18fad0a6e1ddc75e88851b6220b41508ba7169e068c8f98661084a0e2c2e6435594b229a44b78a8c869706ac415434380021ddc0c192d3195a3cc418d8299087205ac05a81111326))) (q (q (ReplayFast.packedGroup 6 0x1eac0fd806883871ce43468387083e0f3c25c8e0b03b6253417381dd1aca02cc0e18d029587103c239841f09b213ec79c879a955b1cbc5568ac18c0621a255ac1bf19fd2ab63538a8107ee001c22f8545155a0b9c3458dde955b0fdc2a286a71502001c4b986270f9a1f0c23988d9074e0e1c20f83cf0d4e2a0422f871706c1236646c886f0e05236620f87c30d4e0fdc003845f0e5e075478682e70d1619bc43788d9164a00ea46cc47308be0b9c1e784d909f63ce2067c0cf137d232e7868a588387070c46c88ca95573f64173421d87161c041508afb008e37c4143821c95471ba473a4aa19b46100254dcdc3083d00e601c831889ff108c2f384ff108d2a567c58322834f0a840d38912951b1bbc33c85cd0c4e134626881ef128a03b40044a878c4e0dbc6bc4a858dde19e43c081ed052e1b5c3d684af0d590dfe38087b31be21eac144828306fe0dec09f87d718ca17c2541c29d263529fe79c845e94fb19fc6e84a778cf21bbc7364609975a1002223c609088d29be0a380888987156477c85991a02130a31cc40914b1181e15287c30142107a223c60700cd09562238adf04a918d631c8635001929a643588690c0e2b6a530c8a70f99296679c82e6948f1a1494345df9f8a0b9a2ebc3a7063611342ef438986c20d9c1c48a46825b21243b5876d0e2a175c097812d12c9291e09788a08903120477746dd860e29922c7c4cf0f22204c2c7849719861b7456140a5814a0c523c3c6852599183653c92e5081d0a56306880f0b220a544b940f78f0e203c7e480f7202118361d38a010c1a27fc3708dad052a27d45238a5923fe281a52cc60d148e29644fb89ff14020e9c29f916d0e1a37042d088db0cc219645e88b8f00aa343252cc3a7140218344ff8a4726e245b2523c295184e1e7a306ca470c1a29644fc47698cde1da45ae4a59852a281c98083a713ea2264790803a8c1b0a543aa8d4d20be2fa46f4860d04ba0984380851f0be21ad433e846c948f01dc14a83a71e12281c02e8a4713f12946372890e948f0e9c14a89f5113225f486b44859e4227e21e1cd9913f50a5679983a707860f8414a882d13ee1b9c37289ff1402203c3be8e4a87c325fc87343c3874e0f0c87382950dbe434c3c1853705421ec21e1c3f511b6434c0d285370cbe10941c54295800e0e9c14a89fb0c5a0f0c869853726822d321e1c82d13ee001c1d3897f1222275214ac82d13ee001c48783a6850b0fd414a831b1c9a439a091c353087a059409140cb8de60adc40b8315062244ac18281891efa003417583f91c06032c3ad921281970cd462d80cb1c064454033876307860f82087c6f503de043a127c5b900b60034245912483c332ac14282c2827712444fa813b0f3e0cb452189db03c228f40ab85bf01ca27ac52286110c5a188c555884f14960f3491e41e18f3e04ec52189f5065a276c5158491063615dc0f08a390e1a01141a285c70a7e407429484851d4a093c78a80e9149613ec52385770816418a523c9db0a7e171c022870d09aa15dc30a840b143a019c201846b147f1b845204a1d8342181432d41e18f3e309c4fa832d13b61e7c09d8a43145616a45258bcb0276290c0f084fb149628742d4860318fe21dc7f6905f148128ce0d08ae510d128762a18a3a83c31b9450e40038d8a2a2c0f0800301a928ae23a85ff068a2f6451e4a1d800e2fea4f5c05b0b7d27266488a428233124408c49af8dea27224b9cc27240d169e2a285a68a3301844f5430b8a32462a184c84f06150c1618283088e9b20544d74643902a25ca307c0610e99173e2e786428bd7173c30744f38b9e13ca277c5cf09dd02262f580888bcb179404445e78bce022250ad2b90111051e0a38088827b04f404444e789ce0222304c609011117862f08088827304e4044413f827e02220a2c1450111138627080888c0f181c04446398c720222314c6290111189631280888c47188c04446058c0a0222301c60301111806300808889d713ac04446358c6a022226ec4dd011113b6276808889cb1394044455d8aba02222aac5550111284e3f4839b058f21541634a0590aa004463b41198dc604623a8c34d0ea1021e425808693930d1c4e448ed909223b24fec7fb17dd01ce3fe80728b4f169c76e46a995021aa205ac8990169132600884c8848f1a3412346bd81861af24f5c2652699257e220895e8c6f18dc65a49e3a4860fda4dbc9b7081d1ffe3ff8ac693a74c44202493d8c6e37fa470c815127917c6380940c861715142f8430986120c2a00fc01f11c1251640b8944901b1bfc40649cf86563cea083cdb5020d238e3fd8bea9007212c4e9445b866e116a37dc8031b79131637d84c48047008c471436d8b8e0db24dec3ef21790ffe82183fe903b1bcc40e41af8cfe06ba475c6fb11d522ce37d88b293730cd488049af8d06469a4d2c7ff1a0d00f63e8803c934301f4612499386663fea249c055092526463768e44930f19fc8c94979902e42da4bac77f173925ce3408e4292db0cd46ea491f868e247a268c6ef09a125a6386927c85230194148478b8d021e2a4b0c8871e1d0c3e1a0830e91bb0d3446e494d8efa26f2421c8430809138e271841e9287311426c4941902a3a2a49dcae51f0d047e03b811e82f719e40bd440b881611ca49cd03d05cd24ce71c82e6920749ac2074901a79e) (ReplayFast.packedGroup 6 0x62c3e1913306ba0c8c477814e86bb14f41ff81a518620b9c32f8405076218020c5c2cb08020e14083904300121cbc1ae82a703161c0c1be8323034a0cf4836917b053e00341e480e11c32063a1bec7010ce5062e56d853d0c161c1432c4009820e117c39780090e061ddc61384d91092001c43783f7074e062c20085cd0a860df41d58d9d0f850df64398b8f0c92191c2e8829f0a56410c21c418b80b60fbc14c901b21a221ca004c701020e1cbc11980090316003414c87b30c9e4c62119c5370a561ea20c5c2e70c2218cc3178cdb08021e9c202896b07ed002633c9071102e10c40c581ef0011087637486ff05ce31fc202414f820e1cbc15f83e727421c0c0a7821d06fa33441bd813f161a019c14f822f04660414006855d0a560dc629285e4843b2c34899414f8e5e4e8408380a109b21c0c0a79133043a1f3c40b88191c120b9c20084050b56323a10ec0a1057e45a438082a1137a37c20d8c6e920e1053e083812b85420f9c91041078256041c0d88e0f029d06d630086051b9a08720a7c1070256053c0d8872f036a1804302913300ce0a7c380821d9c1a1ecc47f92e0836b107c1d3814f00761364083812b03622b8c207821d08be0fdc39781b5079a0dc41c19403064511a692c945487cb0514314819d0bce15543904383834a0e041c1800d0c520df432f853d22650e0e01a8405034a0a64646853d1f3e2fe495085bd0dbe0b9c7388400870314dc312865e86e3053c01d84d9083e06d41f283e3074e041c09581b115c6103c22f84b90e5e0e141d181bb10e214441b8437d828a18a41be87d90bcd0dc61b885d300190dc601d8299150a0dfa0dac72f0256041c0d8814f15c6103c12a841f074e00ec26c821d08be189c1fb8007036a216c6bc4255874e107c18f870105420c8c70688ff12fd06d61528ae3081e1cdc39c803b09b22124a0182dd064606940da8d0f0a861e5c20086230cb906d633a87f28363041c0a7812b0e5e1c0c30193a0820f117c0a7803b09b2212431383f7000e107c3978473020e0e9c3cf82a503621c0c13b87770c061ccc39a8873070a0e6415284b90fea2ad453041b1883e041c3cf814f0076117c26c862702560fdc003868d03620ed420741b1874e0a94239884909721ce439b865704fe01d478b826b016622e2083c14f00760dbc26c862702561cbc46c8703081e13ec08386010c0a019c0eb8f0d0f7a2ae2083c1070e5e04ac0a788d90e0600ec27d836f09b23f5c0da81b100760dbc31384d908be13f42348255028e073c78687bd1af1095615c803b0706022429387d50aba2efc0e79210836b3f5c01d84d906e206c427e80890a4e1f542ae86290c4a073c0da920e836318e422f41078e5e04ac0a788d90e060ae401d88cb03620dec083838103e606bc09f814700ce138429e84690a1d06c6465872f0256053c46c87030572238478684090362095409f87b5028d23860a7803b09f60dbc22f8a5909b1232e397812b029e236401d84fb0e060dbc22f84d903ae232a46cc603181d053e095814f1e12103a129c2530526417238bd33b00191c5605584048e2714fc6af4251874602cc7fa421d82a6117c25c872f0eca1ef437490710f561ea40b6829f0a7a22a4033814d0375070e4d381ba829f053c26c815307ee151420f845f0e5e070c3de871302f61ffc1d341c3838610040a98701029e189c26c885502561cbc10e8679150a2ee400682510ba71c04150819d17f2352210ec1530e02053c095872f0ba60a8442b8bf91be244cc99d821d034650022e9c62709b22154128c36f09f62ae20e1c153029e189c26c83f708be213c095841f0c2a070c12882e70ba60e9c707836f1101174e30a85f30a8a01ac675888108e60c8c1b3c3cd12fd094626c86150c4e0fdc2f9884f0e5e05ec1d38ceb064622041e6897f06dd070e1fb85f30a8a117c42787150ba5053e095859102a6107c22f872f029e0a9448b83a6829f2cf4173866f07ee15144278007153504ae20f845f0e5e2a0435381c311b21c0c0958aa305ce19bc1fb803b0a8a001c6e1412b88be236420787370e721a9c3e18a8107ee001c20f84b909b2189c1ee83cf0c4e136446c840f0e06070c35387c31502107c22f812b11c23d3c38b872f0dd241c40b684b907ba0d9c1b0814f10b609440dd48e18256189c22f86a71502001c6ef82e6914f452429e934082570fdc2a184010c4615043e1841f09b20f7431388d9081e1c0c0e186a71502117c25c872f15a223843e78aad0bca179c0958ad70be205340dd908d114d2b5e27e87010d592ab630086050be123862a184010c46150447084230bce1804302806708920a7c2cf8595187616f43288c7327ba3e6a470c5430802188c2a0841f11c2018c0d186050cba17942de84491d6d23863e183dd155a42641d3859f11c2045a568c3f70a8610042a087c307ba2a041c28f250c461f0c1ee84230bce18040b4914908920e9c56387cf0be12b1e2cf8ac70b292b3e18f8322958f16f40638d83064511262248f68955b1f0c09591f491b3070c3538a8107ee001c39788d90eee24645918a689233189c018852c91b32b8c0e147f38cee007a1e7c5451e2e1f3433b87170fe60d9a0e1c8d90f3e0e9c20f87c308e60f3c1fb800708be1cbc5568703081e1a3456181c30fe21a2c296877d0cf21ba44a689191ede)) (q (ReplayFast.packedGroup 6 0x4b426c884905ce176c3378f090f8606ec1e08d9d074d06ee397886b029d06b64248afe829f04b426c80c50012041c38184fb03761ef40d686250c56053a0ddc77f22e506b622f81070012031409682e70bb613643de81ba835306a40d685591cb61b1a13acceb064506ee337840f09b214dc239872f07ee06ec2008275080a201c68684d084eb168c5648c8f0dbe517c26841bb89b213ec28881d7080a06ec0fbc57709f6103c26c84730e3e2ae40fe83d70c41075e03f8b6701ca10820ddc5110102128425c8473081e1ce41fb80070bde200c79c83cd07ae21c40dd81d713d61c6a0ebc4b901563ca419180b305860e9a055c5450cde21243e680ab0ad606b466084a30d8d053e4b18400818b031432386110bde0024239845f0e5e001c1fb81d70c4618b402d862f109e151426c81f7171e0a4c3d7876518660b9c2ed866f029d07de26c8009020e117c38184fb0362177a0ebc107184e117c083800908e60314308800703ee213c0eb881707ee10042a186470bde1cbc26c85cd0b9e05b40c6822f171e0d743bb8f6106261f0c1e982a7056a0acc1d3907911020d943b2876d0ed61ea402486f308ee1012117c45f109e001c004847304ea103a0fbc5ef0076180c26884d90b9a07da0ebc007018a191c30885ef001211cc083852303ae00ec30184d103ee13620ebc2e707ee1004397812d09b2173c66d87a907621c34202414f9ec20c4c57f87c2825b309c08340c5820e04b406284d9099e2f4c0a787011355053e0a7812d06ba031426c810700760184267888f0f0a00345e983f7080217bc397806702ba44f41918ceb122a0e9a030c06500c217aa062c14f025a0d7420780110802001c2f7800908e6041c179845f112a09d430084d11afa35145d083a7070a405c3e181d70dee46fc17480c51f9507de207889510ea4ff43e182bf0dee3f2c0a2800d045e0a4c38f87650f7a07dc1454275912a1ff425c861506c60e7c0dd827511d90d8e44a8d4486bb0fdc2008007001211cc083845f0972309c3018b8f076a13642e6884f048a1f0c30a83d310de0e9c1538309079d04b61fb814f0802150c00385ef001211cc083845f09721c0c13b8777184e180c5c787330e6a13642e6884f0c2a3d8418987c307a604b444043138546117c42781070dee0d8c7e5414f87ee001c0048473020e117c25c872f029e1c0c13b8c270c06182c399873509b2213c27981cf0bb63c2443787c3074e0f4c15383ce84f30a743d741f1880a1c6c59d41cf87ee180c2a28b8f000e17bc44382171eae073c06181f122c61c6c2b541f18faa156443581f504c24bba0e7c0170d0612542ac8452829f041c397814f171e073c53b800d01da2e3c61387950f4e07c43d7865115d6096e2cb844b093507c612e8d4c839f041c61384d9001211cc1da87c307a62e3c12283f70c06151422f884f10aa1a3400385ef00fa09a40d885db0f7a07c42d081ce83e3309c03e81b10bb609a426c8b8f0c0617bc397825b22c603943ec855903e2165c3b084af0d49096e23983b50f860f4c12283f70a8a21543468007221214fc38d81cf9102186430d883d11fa12f43a0414f820e0fdc004847308be1cbc008840f039e134412d800d036209a40a784d909f6176c3de84b910f6070e30c861b10e2070a0f8c819063207c414382790ab2166432887ae84b7041c0048819000e17bc076825b099e223212dc40f1032117c27d8723057e1bdc1898d45066a195a0e7c8190bde01940308c610bd6073c0768aeb0b3e19442dc835d0dd212543d98c5304b61ad21aec03b19b645920e7c03b09f6103c003845f001a1c8c15f86f7045e515c1bd41b18cf21ba44a2414f899e1d2a004c00907ed04de564840080130024083872f026e073c439840f0362197c3758537074e410c21b831b067a0c8c0a78f8b0f8506c609b872f039e21cc3818009020e06740d8835d07e60fbc21587011be10d760d1837d0cb20d74382437d834614f4033829f2441073e09b81cf17a2073c5c7829f0c06151408385ef026e001c0048439197e10f482183a7067a14dc1918661016244ea0e7c137020e1cbc38181cf06fa1ba48389043033a47420e7c703026e0024083872f07fe10142168dc90e020a843d98df10caa28c204cc819074e0ccc15b8cbf05d2073c4c78653013110b617384010b4610b43808e9089a318043028066885b14f429b8655208610e414f87a100ce45ac3028c8f09b10ffe39788568317134c294901c826f0024083872f031604dc805870302d20d721c1c753074d0d762df833b0e02215c58680471d02019a09bc107031604dc1ae83830cf213421c1c35d03160024083872f1b9216fc19d82a106e3215c02394491be10d763808137820e062c40c80090e5e1c0c13b83bb15b62d841d3853d033a06943af842d085e196419181370b4216e40588405008e271c3f591210ab2151410c83711fa9062e004872f031614dc1c1835d0c7e197c38193a30ebe10bc56d8bfd026e470c292850e87071cbc0c583830e02402c3814383854238321bec5370e5e1dfc2e887a90dd21c0a0c5c40107ee150c0c5421d833a30ca0c5c1071e66100400481070e5e062c1d383bb0dd64524381835d043a168486c836486bb197c31f842f1abd087626c86010a121854204821d17f21ea414c8794831713642008009020e) (ReplayFast.packedGroup 6 0x224c79088630bde0e0447f919f23ee053c190879f025a235c06086df0dca1b9c80a8a01111230cc33c84090be204e431492590a4d0306115814f0f3e0c6c397814d1b5a0a8434e80c106420a545048a07112630049e840c186c61e7c115869d081e0c6c0a682a1111236b40d2897f27a20f0402a8841036616843cb80c1079223fc2b585f307010306115831b0f3e0534444814f074e0a941b182a105fe1a744bf93d1078221040d985bd08021e5c2d08055034a103c20280111b5a3f7c0ad80c10386197c29787a30c8a4fc401f82e7094e1a0423a86d30fa247642f341c38c22192c4b587b10dea0b9a0d9c2a127a201541e0897f034a0bfc202869d1b5a1cbc7cf865d0cc61d8c899818d0a6e1e8c1a1841117be086c89081b3002e070c17386671b510d8e18d822b029a1e7c15082ff042d0c7e40a80df1a5e166217fc0450e1a191413182228457053c8738acf074d078e10b8698833f01147298e8913a24b24244872c829b0c6c3cf814f029a439c190829514121d5450388930eaa0a849e88a0724ca0a54504872f18010536397814f0f3e0e9c18f83230e021d545e7801124ca103c1c5838500aa056c01a8865029a184442085f306fa179a0a6c72f0eaa103c93283f510620c6c3cf8363074e053c152831f0c4e2f3c3ab874300220a84191819f04fa1edc1c5838510ca20ec47f87c3029a12e444086fb108213dc3b68227045635cc2f985fb0fea233445a809703c60bfa1fac7550f3e0d8c36a831b05421d5c9a143f3808a1c1c65243cf9a761f0a1e0c29b04ca4f4a1dfc0450e0e14cc2e38e531d8a39621becffd0ab90d8e0a7879f06360a843808363074e0c7c7a9832286c71e7c150831b1ea6439a13ec3cd07ba10cc89987c2829f1e7c18d841f21ce053c150870104fa28844cc835d0eaa1d5c9a183f51ea600321aec2a1202a383425942858cf22ee213ec41f04fa287c449814f0f3e0a844f890e70636273c9e88b0d079a44cc588876515f61cbc24e427d90ea1e7c150841f13e2439c18d89cf034a07ec9e8427989a2157411cc4eb041b18942f241f78b7a3aba0a7c14f083e439c3cf831b1859075e27285e4829f053c46b841f11121b9c4f887e321ce1e7c1c289cf034a07dc41881fb0022287c4498e97083e224c0d289f10fc6075c30890970cb9075e20f889303ad07ee56d83bf07562b94805853d1d661a9483a8b6083ef439c3cf81a5050a236c7d68537084a197a0ebc3cd1811070e03e80810512368436b8815093106a61509341102a16f429e85990cba048c56d8c6082b31c3415080810a6a4ad40ac414f883e04b6873879f07c24e8c1a289830581041e09f808881b3343c20f40c58c2a06b2055c1d5066a247201cc8190e0e29f42ac859b0f7e38bc075402d820e1cbc00480c5005a04b40eb83f701b200b426c87bd0e5e041c00480c5007221a42ed812d08be075c17380ab03ee041c0048473018a00b4173803901861cbc4348011025a13642ed84fb0f7a206422f836910fa21ec3e183cd0a2a0afc36381db06321efc3ed40ab89b2103c39c8011029e15143f391630646206433784b90f9a02ac5758595035200342458714815717cc3f384b90b4216e40558404829f103c26c847309f6004425c82690386053a0ebc86905ce117c308862d029f136427d8fc4825b1cbc00480c510d204b426c84fb005a053c30887c6829f00b439781070012031401c80c310d2103c0a787c303ae036426c41d78a4611cc0bec7bd18f5053e291840110d2103c17380a109b213ec3de814f12c6117c2f3813f0bca101423f92591a4e1b7c35a81d30392019c2708136829f13643de84730a7e1bfc3d3865f0cb21ecc66d85c704fa4e7c0068525100e149a09bc1470bcd0366409888d01b21e0c26740c3829e1c0a01cc0c50e5e21a401c8702814b413c1fb40398e5e00240628107018608bc22f8869081e1ce401684d90f7a176c3ec87d10faa0b9c0be8039026e1b7c35786ad1be211140fd81c9041a029209bc537018608bc434840f09b221243ea8bd70cbe19642d08137080a1bfc0eb87a70b8e001c1fb86ad080214949cf84552152149a09bc66f026e168425c85550b7a001c1fb83230be602aa0bec0c30bb613640be82e6845f21a427d4039805a041c06184d90f7a176c17380c50012117c397886909f600e40bec17d045e101429f86ff284e1e9a117c66f08e60da43e1820908021f643e887d515921b7c35786ad205a072422287de84131f642ac8239130d05f6061935f09b100e6061886909f613643de845f1092176c0068e7f01861c043ec87d10faa37c435786ad088a07ec0e4803881871f447d58b68805b1cbc0a78703020e19e4374827922e61df4204802d09b201fc40b80c501861f6411786cf02fa0d7491b8e0909620824218865a86bb18bc2c2865a845f0fdc3978107029e1c0c33c86e9081e205c36c8cd5083208bc2ae40c38e5e041c0a787030cf2102455988170882030c3ed402d829e1cbc0838703102e07bc01684af08110c4e076862f19fa167c4af865c845f08bc2004209902e110425786cf08da0c64258820885d31ba433c881718663dbc4bc8c2f1f3908be2f9822e84f330cc80f41bb91860c8a0a7c72f10d2031639780c50a6e053c5c781bb0efe09e2145cae9080106ee0a7860307ee15140038b8f08be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e00381ab10de005441480150356210c0138a9100522822013c0150c4e225c520802713e917fe1928a208bd30c9450786e7142d02762dc831b04ce03944ce80450bfe16fc0928b67090e02742f4464b808a25721fcc2bf223e0fe44f540719032155431180710f7e1662324ca93262635e2323c4730652055c191464382ae276a31ec15713dd18e60ab82668c67055c4f346138aaa188c2ca40cd87ee10042a18365019917862aa8aca8bbf123c720805b169117467bf8322892f20541fc86f70f12125c59c86428b8b18a400645b1827a179a2cdc84d20e5161e0ab8a0e8b0718842c1802e8b0b15142318f808b073dc4839417382e61dca2c0c6230c0614ce2aa85e4819b03341914525904a02fc6f141378aba04da287ccbd22da311a27ec0a9259513de15486be87a3214c09783d089e711d45f944e78a5a1f32270ca2d13b21b842828a2e89bf3d7c5af87da897b01c434284bc892b20549498599092a291c84344bd903201c43ac868307f20fec07591370b3d12ce2728089025b04b40a28378896327d44fd89f30c2a22ea257c54b118112a652e89bb1521128e2e689fb0c2a161a24ec9f70b6a2752133c13b065e099a195c32b02751266429907288f71d9431b443f802a20a2216c47b0c2639a2215ca5d0dce2a42206c6e115210ece0448f070bcd0dae273820c85eb477c6a34219856e071c10c427b93ba0cbc51c421983ce271c18a8219031209ec206429b912620ac503832d13d90a4e90184d914ba2a4454f8e9d0dce3a4a08dc11b0ae10a2e1fb85452295099620f88750c4e42d43e14255818a078c37d8611273508061fb81cf92de1012062c20105ce1bd4388829b04ca0804173860307ee15145c7875d000e182c2f780c50c8e14fc29b8405042e13cc0e7828a818b1c4414d826504aa1f0c10082e7171e1d7430586030f661ea414f87650efe11cc27980c50526016c0e740c590ea10042e680c4853708041738b8f0eba29da132c20105ce2e3c3ae8a7704aa1a9c43a86270c060fdc2a2800710921c443bb87cc84ab2e3c3ae83b284031fec337860307ee151400388490f9a2e3c3ae8f09171e1f0c1538201074d026642482e70ff61c44016866f04aa060420282650c062e3c805800707ee0a7c2a2896f04ee3c243e183b108021f3435382a7013109961328755167d099600381e3880a09dc3718711005a19bc0f142558cde21242d883f7000e06943ad860b1f3e35649d085bd074e1f0c90f8400845721a443682650bca179c58293c084371c04a2941fb8c0213448a4829f0e921c3c21e414f8432086c386804682631394395412d827e11f462a814681830f745e34015826200ec00a812d08020304115879f0636069442b8c2d12fe10140fd9265029e17bc26882611082168c67284552052085a0a7c12d0f3e08ac098803b0182215c2028831002a14b420080f9029e095455f901515f60b9c36f888908fe1a8c3338a8b05ea238c14d85a307ed0a6e254861f0b010956096879f063608ac61681a5026200ec4bf81fb04aa44cc7598011079a030442b8831002a14b43b282891102003430881850cba197c29387970f3a496414d866509be1ab413b429b825a1e7c18d822b185a0694098803b12fe07ec1d39265002200542968d0f029d0956300919f070223fa098c79f054204b4115831b0262103c0d28c2d12fe2b6c86d81fa826304b409887c30536199409680c104561e7c18d8c2d12fe09541b588ff21ea1dda14dc12d029e0e9c15280150a5a1fa44228aa0826304b400a84010f3e08ac060814f074e0a9429687e9108a04c441886150a960f74440876516ee2afc80a8afb080a0b9c36f888908fe199c36282f50b0504c6150807713320d743808777154100563cf8031085a1e7c150814f025a0e9c15280c104560c6c41886270536022c008840f03520b9c0d28c2d12fe16f41c283cd002a222424c87af0a7a14dc899813108fa188c2aa849b0cba2b1c26886051e0904c620286e30cce0e9c3e183cd0aee0a9407c8131074e1f0c47184b90b8a13dc097822508561ca43b884ef111610fc46486b901ae430a098c131175512662de897f185a0a841bc87790afa18bc1f581990b2e4d048cf8e49130a1e7410d40158b7a25fc0d281a905421c0457d87b91ea60de42be805b0332165c0918015093511f627686870e490f8e1f18be088a71cf40e0869a85370304115879f063606a414d44318d0a35a20d4c6f505420694616897f202a3d4c619857d0c5e06a214dc8310f6e2124096879f0012053c1d3822b05ce10c43e1829b0fd20e440d285bd0df618444ac865c853704b4060822b0f3e103c0d2829b089707ec4bf4433842e36a2218c79f0542030411581a512fe16f447f83e9100a0412216c79f04560c6c10a4237846e4a3c47f85e124c510ae71e86c30d82077c23e414d8b7a1e3c4918559029910962de814c883317cc1fb43ff8cf20df42f292590d590fd60e481e904350f062de805b07810f863088615080216f41e0c55903ee20540a4436389d6183c6ae8278864318442f2419f834a171c0cf4159898a01fc0ac429ba7a621cc14d8b8e825b04b41c2831b045630b43cf41c38e4a37e42728066829b016c31e412d84561e7c18d82a127a22104003814f06420a54504822b0f3e04b41f081a511ae07ec2d78011140e) (ReplayFast.packedGroup 6 0x16bc2d98687067e0e241b4883f04aa27644b4805a8713225c1e8409d912e001c1c4838f10520cac499809d0dca27da12aca2f0dca289429f87a70b7216fc66d91088453225c0a1854f1e1208a20a1c0270286095451d8a451482290c370886f13ea04ec96b89250b6628ac4ed42559e1209540a18027000e225c437822908864c840b585a50b6612c43708a7108a22792258ca7313ce11464b489ea8887225c1c4838f0b5e0f4692a832b013a27da1c7c89716350e2644b8491067f1aa430a8a7514524a5453943098b4a09ae53886e114e505ae44b816a84cb15142fa93a8840706ac1018a6484ab180c32a886f0286001c12a8a41148604ec2058c9684ab3c244378143000e225c12a816b06ca06ac2d2834514e229d4539825788ea1b84492416b905205ac4994255912e08a6248822786ee4e3a0f1ca41148604ec8b64143804e050c443886f03c628ec52089f502762bd451c41e3910e225c003830f04ce077e38d88288287009c0ef8f090922001c43781431476291452089f514461514428414383be3c2400381e3112e2a040a1832b0961050e2a28897150212441838f1f02861f320f1ca27121a297a0efc6030caa05860f786f50c0621a40b0853f0f321e9480f86d7025f1a0c3bd40e18636099c2ce80e10bd9025640b901f03de30cc18c871d018e0d945ac40278c4e009c26c836f012a1d14097809190d20244301412f883e21bc1d382a507ee001c13b809705ce199c784859b1646107c43783a7054a19d4378409790de0e9c3a284730eea1a0411787270f86166c112838706c1025601384d908be031482f802708be107c26c8473000e025417387bd1e121f0c04b82550801025e3e18849018a107c9e4826503c60c8c308853f24cd0256013877709b2117c424836f07ee11cc31380070d6e3c24353809508022c8c12b40958d4e1f0c424841f012a21bc1d38015070e328c13f838f1eaa0d8413580970452416c46740958a861a9c3e188490972185413283090ed61db41c482270e321f9419f85f5025e251a013c027012a21bc00a81df0cea02441e88a991e120b72048c86f0e8a3c2433d8b5310d202446f48443171d0f46013809510de1d141e88a3b148228344fa8b19147214fc3868d0d22b22e3c02d939a87a3009c0ef809510de1d147848e9f112e005400389e324aa3ebc640835709c23ea4146851f1e7e29520efccf9012902460488fdb08a1025601385770c4e001c7848e9f150213bc33a81df149629b45108a9f146e2a6419282ad179a26fc0ee82dd0d1a21bc5048387192a0f444618d6506c202541138503118d0b765368007152216048b68a5d0b4216cc29f870d13de0d1402284870ea213542388c4f09d1077e2778f091d3e0b7401384ef0cea3c245408627000e077c51d8a451446290c2a292ce83bf077c339875509de3c245408e9f112e49e47d78cef0d0f1d943d385dc83bf13bc7848e9f03be0b765068a1b1432225c79c41df89de009c33a8f0915023a7c313886f002a0b744968a3b148a290451189f514861d9c3708bcd11021d3c65c81df071e186430d896485bb428400a8a811d3e15dc3138007112e278c7d7925519020d5c2708921070e186430d82dd0c6e1a1605688a48ceb180c32ac5550b97188c11544e189c22892277cf091d3e009c313800709de292c5368a21146e172c54886499eca21bc0de86488b970c944df8bcd018e076c2c08a5d0de6123c8d8862f1a1516062d788f889df153c437801509de258450b8a1113e22bd450744ef802a205427788971f1228ec52089f516322f3451c81db0de6123c68586d90c5e3c9a277c0151502001c92a88290dbe16848508015102a2e2c17b86370faa2e021bacb4906ea177a12bc81510de180c2aa86230b02179c274844904ae4a4a274cde913110d5e87689fe84af49842cf4027804e1d1443783571e1219ec5a988691bd22e3c30182570887098487a872b088613ba1abc02710de00541ab8a6d152229ec504894313350d5e013886f09d2005444b8a4108160d5c3a280070eea20ac36f86e70f5214fc42144e9804e21bc00a87450b9611ee003882924aa16841b281ab0dbe14fc022818b0f5108be34087750e8a37e45c7887316f61bd41024027800e009c3aa8f091d3e1954339847b045e29b453d8a21146e2a642d282ad1fc227bc380882b0dca210c29f87a7008a171c0c5422f88f619540138f0915023a7c3aa8627112e13a451e8a43045e1d9c44086150c0511ee339847b08dd19ce437801488f7009c7848a810eaa19cc23d87a68ce7001c332c1ab10511956013854f8eaa1ba433c854f0811192664a8a08804f189c0038649004e367c7848a8106ae3cd45108abd146d0d5e44b8a410816290c43786e1002a4b5c4fa421394f60d5c54c40278c92009c31380071e122a0432a8a911e6a29ec5108a9f042628da32ac6f30a7e225c43789f502c2001c44b84e9109628ec5208a0d0a8a22da324c0070c92292c5368a7b11f62882324c86f002a172c31389e30c920c1c4c04649800e19244f1465194ce19a453145cb804e21bc00a800710521bcc29f85a106ca194402283451866135424487a90eb611c20b0c60310da21a457281610702197c31485ca8ca31bcc29f85a106ca01141a2819b09aa122462786628c9f051431485e68c934954183878d0c91)) (q (ReplayFast.packedGroup 6 0xc400c416186261362013c027045e0994301816084cb009c00c807b0302044404c871b04ca298c53282cb22d9099600c82a1067602640c081cba642367c38d8dad10562d6c16e81cb151227944ff904114a5072e0e589f714022cb466081bd03b6053a0e5c71b0b0a1d3c132832d103627740e584ac85bb0b74501402780f600640c08111004e0262005c0190542002c6f88e91051214f456d92e123d9026600c809908bd110e5048a5d13de410454c43d1833a0fc421d4027a6421c6c01340c5818a00621dac545054a2c644d49030818b29a43ae8ae5088e30fa03dc3d100320a8437a8181071200546d680c50e3601ec53188f9149901ee00c818107a20a8437a8389002a01ec1da8a91142e27944ff8f09145a0f7400c8181067f1bd419f8bcc8813160452e43b5818a0f4400c82a10dea06041c483b50ce90f4600c869d06a606a21dac71b07690f1647f8438867f2bc40ed833e876b00542a2838f13ee26a450782a520610e3e00a8dad0b01046e52b84610235031600c82a10dea06041c48cf91b5a0fdc3bb80c487130cec187804718cd031600c807b09b233e422f8849018a0e9c20f82a50f9a15042a285ca867f06f40d3431380320e9c01d8ae30222372413b845f083e2b541fb42ed8aaa3dea11bc67b046e13ac30742e98892041a16ec32d13d10b2e4ef832d13f10986054891e84ab17bc2f3422f9032006419d805b07de26f41808df712561f5c3ec85931d9d067e1a9819e82d30cb458989ee8223044400c41298a8a39e202ccf930bc9009e00a8dad10550066013886f052a016411785a11a9a417c3aa82dd02d23c240948b8f0c1600646d9826108e60fdc20f87131eca101434585a3197610046d280c7125217c200cc059004e353482f81690eaa08bc2d0886f1e122e3c12a8db304c21c4c0d5862d180636c400c851d129d08be013886f052a08bc16e841f0076016482f85ef1a9a0e143aa83f708e6001c38082ca85bb309c01342cb8a8a15ac22a93f90d6908be01380591a9a417c0b4875510de0a5419583b5171e36cc13092d70dbe253c3d986b50cfa14fc629422b8dca293207bc1bf05b501660138c27004e00ec11583f70a8a09dc4378295000e107c152822f01ee0164173868b09323482117c027007608ac22f884f0eee21bc14a841f054a0fdc2a28007045e1a2c3e6422f845621bc013803b07ee0a54003899708be213c3bb841f054a1514273422b804e309c11785a10456009c78482cb102218b46018037040e0bd4203909d0ab205fc2cb80170cc214fc24d42cb845608bc78485a103560d9429f83cb04ab009c31890a4845f08ac4378027052a0cac117862d180600dc12a840702fe4b5c5c3932084ab009c4be822f845621bc013829506563c2428792d70dbe4c8402285c70a7e37040c583cb030601fc203422b804e2cf44b94229856e0cd458a41e3a00228320ddc1bd1b2d050e3ba8142835b2724520419783b6050e40a87f8813b2a1c26c4097857a02dc17640918f0e407a013c007004e027423984d907ee050c048886f04ee0e9c04b8f090f860a9c1c3819702ae06ea0cbc86f074e1f0c153859b02d70b9c33386f0812f21bc1d38473045e1f0c1e982a7012d050e04e84d908e6117c06281430b4205ac2ed87bd1e121f0c0cb86110cb2197429f8a330e3505ae0a1809d09b2117c062802702d6221c187871a82d716841fb840106ca168c202853f0de6198c0cd81a118662b943d44143813a136422f80c5005a0fdc2398027000e3c243e181430bb60b9c3de816b032e184430a8401273610144b7905f04ed065e0d6845e82d7117c43783a7054e0e1c0b586230aaa458c0dd416b854e0b9c33788490de1050e04e8f090f86136422f80c507ee009c0038817028615140b582cb09d2078c443822904ee1d547b2840905d221cc1308313032e0f12114c887080a118418785d083c7027423983f70a8a13641e98849004e001c2e684010c2a214413b906b22e505ae04e886f074d050e04e84d908be031432a814282c31554115414382c2009a04ec027013a050c536816b0b4a16cc31e8a7a82d702740a180911522250c437880b2375050e04e8027028605ac2d981e30c86102a0f1c027013a050c0b585af045216cc2d2809110de1d14003889703c60cac92a847b0c66055c37089e483c70d5c1e889fa82d70274048886f0452078c04e822902d5093644b92f1145e28041268b0f04da3ea20b5c09110de001c0b54229804e316c04e4143812221bc0038a3b13f2225c1958a6318b643f453240918e8a024204ec027013a29b4114875505ba16942d785b3028629ec52e825513dd0b7604e8a6d04521d547848a371496009c003886f1016039c504838705ba2a646b280a925ae1c0453e8c95284a1b940de834114ba1ad429f87a708ce171c022897b03150b7604e82291e1228dc3248a4a84530274536822915320cfc2d28a7b1e1221bc40582dc867f02745488229153221bc405916c845302742638026828716942d78a7b110e297204ec02702861d542a7809d147608a420585af0b6628e44ed82558a7e1bfc3d380e50f66336c5b38ee8845302740a18f090eaa153c521886f13ea04ec96b86e51472147c14e82970a7e1e9c5c7879510e614ac99c8db2813b050c3aa8ac1004e153c7848491000e225c114886f013a) (ReplayFast.packedGroup 6 0x26417d85a10b5e0e3c40a850514b629740a988930dea037c6979081086d0e3e00580110b4a16840d5890b120629c453d87311126011440e84c5159a102a17dc00b01320f140139203077a10fc17d800b004e02641e283bd087e480c18785051052224c1c78a5c887f002c547830f0a0a287c58c8a5a886f188c2aa8598878b0eec19543bd80160ed490182fb001600441da80990922480c1de8bbd11262a7c79a88b714410ef66c084c6876b002c04c802714f2002c1da851b0777046c00a43b580162a3c90183ab00160d1424684c509f64e7450f81278682049a04cc027141202642d285af13f614144fb40998016281c4498027001627fc90191e110521b9c18d89f7024e0052013c00b0022480c013803b052a01dc59e8099081e0fdc1a1c02d0f8617cc69d40998016009c0c0877d052a02645318a6b05960a4c44c8a3b25ae2ddc0dbc6e7149906063be8db106c90266008803b0a8a1df459e8295013217cc63b80fb002a42840c089e513ae276c5bb83b4830315147c588af145902660058a8f13da28d419680b1054e40c2013c027102a026426c81810d021dd462d8015083e1bd42188b75128215640ed8def134a1f0a0c0c00b01320fdc1d383230162103c013802d0302107c03a8473036e168438d86f30a7e3abc71184710a16215a0dbc00b01320fdc1d383230162103c0168181083e01d42398277004e20549018343080a085c2b885410a8a188c0db87c326ae0a8437a85e50bce0f9461c893f18be051a1a1c8150de6123c2dc853f0c26388c2a28dea8303026419183f7004e221c38d800b110e0e9c0588181023613ea0c0c00b081e169c38586230aaa12f204cc00b004e026400a818114da29ac449829306ea1c6a149c00b0e110606005834303022a3c54889e511263e620c0c00b004e0604498871b013200549018293087e224c08f4293801624c490183aa8303002c04c801524060a4c5478a9103022792149c00b00220d0c04c8015004e205490183bb02a60a4c2d0871b0b66123c4f7861311264202149c00b002a0ef44f78a21054a22bc2a085450c462b2c1ed8292877b002c00a83bb2406207a1ddc00b2406287c4f682a5115e15042a2862315960eae2c08a5a8687002c04c80152406281c50489f913aa060644985b31051058631185e08133002c01388870e3602640b08a6d13be0ef4535416198b6002c44384c702c22a3c1de89e482c305840a983bd13d2432c4ee41618016480c4f68a5b065a160204cc00b004e221c38d8a0713fe28244fb88930dce4782013c5cd030202641d383f706461364200841f191211cc0b0877516ee009a189c3a907890586005920302c10bee40f8a9085171dd434086f30a7e3874102889b0532019c26881a323e60e042e240998302002c00a836505160bec536809914d50bee00a836506260d0c5488f3513de0bec5104343802a3602189c00b143e2a3c4f6927f05f70a94457428b801600541b28a071b0228220c0c00b02360604239840f074e13645838c5b0059080e2fe80228303002c1b28267240613ec414411b85420cec1e885ec822305141f28fcb09a1031615086f518d102664498bba81171bcc15081ef11660cec5bb83d10d96342a008c00b002100a647f800d033a10da00cc45f05ce19bc145400b8032002c01485cd166e148a014c01915c6002c00c80290302026443780150116100453d89fb166e080a045c09900320604014800b002a031404581111e122cdc14a90a10236080e0d58158823709dc22f897707ed044600a8dad09521362045c0190302022c1a1811f0406110a062c099002a36b400c81810052002c01d8ac509b2297450485a90235026600c81810052002c19d8313184e044454c8d9f09b229ec2dd8a9114ba1b842d480c50a9602641dd8a6c8133002c04c8a7a845f185c0014159a6422cca08dca6d1e6a288415284d9003240c4058916d0b0227bc54c8a5d0d3a056204cc2fb1502152c07387cc80533c2408d8019030221d4101886f002a002c2d58099045e29c44fd8029149d08be06286150a96044454080190302002c43a811b040616ac6d690a10f9a1f1433484be840708bc00c41cb8dce283a08dc09900320a84005833b05f6044454083131b3e060499081ab018a04a4101811b151229cc52a861507760eac2e481ca87770eec00c411b81320444189800b003206040628203025206ac9908d9f000e0cec43a8447099a17243b385dd0776046a223c09902220c4c005801903020314101812903564c846cf80070676111c5388a4f089627ec1ddc3bb1395112e4158f2b0fd5111e04c81110626002c00c8181018a0bec540833b0c2a21bc1d5c2030542072c1b388808627006419d82a10dea00641898adb0eb64fa443443139e82006217dc01906760eac1f38c2a813321d400c800b08020fdc04c818110de085c1d38efb064608be0d2844b0715026600c82a10676026417385131226227c35e85ed002e0fc489084348133006404586b70131058622f8777109210041528cd907ed009e10b8efa8017002c00c82a1123208bc2ed86f500660e22005c22f10de009c00c87010abe1d5457d82fb001501ee6d68277080a085c004845f05ce1b8c7494027804e00640d2869d06a616f478e8f9f23d9009e00c818100f608bc013844302c10996196916c845f))) (q (q (ReplayFast.packedGroup 6 0x27e4096871b035605e401f41598dc2259a096c00b14d6224c5bf8a6480a7014c3fa88f1113a14c422c84790949004e005800314c6009c53286e114d6004c01f8a6d06e620b451d403f80161b844b38a6a802727e413282ca8007002c0088491004e480c009803b00ee15146cf80030f9a0a5468b82a7014228b2001c00b004e004c03b8d9f052a480c01f93210006054c096871b03561fdc4be8015107e1a641c885671ac904b6008803b052a01dc00185f318ee4c8468881531b3e04b46e5896f147206940ac831b002a0a8463c4159852a12440ac412d93ba091c4f3400380164c846cf803b0a8a124452d8a97153a16bc58c9041143e27b43fb92ad0ed229e49b386170006448a01fc00b0022009c00980770076480c01f85f302a604b4370882d1272217a096c00b002601dc01f8153007617cc29f82952406344409685a102c618b44be939b0cc2018457381a90fee4e8c0cd8d570367155c352800c8353004469d89d882c7004400585a100ee054c29f803b06ca2ec444c840b1d5a34940308ae6825b004414a803b0be6344463b812d04ca20aa096c82d13b500fe005853f002600ec14a8027152e1b8401f862d0b724e6c33081631a2217ac4f68509008a14ea01fc00b002600fc90185d4807f002c416851a8027002c0138013151e2a44449803f2642444c5294127827e2d3c096403f8016004c5478a91004e2a2401f853f024e1b7c0d985b9035216cc4f28045068a13542438c4f006a29042288a1716fa01aa0d4c00b004e00fc0098a91151e224c544827d001606a20d9c00b004e00fc0098a91151e224c5448a710b4a06cc13ec265177906ce0058a710b4a06a65478893254d049e0058a8f024e16cc13e89e4824f002c0938a8e80db188c9cd4013801600fc013806d2642004c0d481b3053613ec4498a5d0b5e45b40b480148537002c9018027007e01b4990801323c2495438d817982f20caa0d9ca9914aa224c88941a980164c849018aa514b616bc88984fb25ae0a6c0bcc31b002a01d60d2917b13d5004e99084910356004c03a86670132224c53d8f3514ba11fc4b5904126922d447288179000502669908b1a80eb29cc54c88931b31004e0058aa524fe296c54b8a7918fe3fb443b801280db002c008803f0922009c901853f013203e42e38265035215dc0d9806d0dbe1b84022834509622a6426a84871432224c22a8c4f177a00d45218d0300ea1a4c34785610fd901b600580112406009c01f8099035206cc132827d1532199c92a84fb27463454311806d144109f613289668367002c0088a970cce06cc27d93a31a2a188c50f806d8a8a01b20d9c6e104ca49520d4c00b007e02641328027240606a40d986e114e62a642d2881e84cb0cac109d3a3068a0b044c1897e8367259c10941a9801602640d4831b0a3630b401a805510ad06a60058027152e240c8b64099807e009c0d481b30b72026444982650dc2475a132c011112614fc24889670636099c42b8b770eca2c4443d83cd0c22124c32c4099801602644f64205801645b454b4099801616cc04c41a9835206ce54c89ef0dc234420d4c3650352224c09386e113ce270c53941a980160d944f6809984ca2a5a01fc00b004e281c5048357112600fc88989f6807f002c504802706ae00fc5038099002a259a04cc00b0b720d5c5048a071032026407284370352345431c8966835300440058a071126480c0a9908081330264504412791262c6a04cc00b13aa16cc503889306ae478201fc00b140e224c1e14027801600449018099081e0e9c1fb8027007601dc59e8342804f0044005809907ee09dc2078027240600fc40a85bd0a0a085c18786f501be0ed4697802d086e420427d8353036606a2042c5f30a9900fe04c84d907ee0e9c01384010a8600fc2d085a3080a1bcc29f8085083e0e3c005840f0eee1ffa06cd20b0d41021604c83f7080200fc2d18405024e009a02fc657000100fe005801101320fdc20085430b9a13641d38277081e009c06c83ab080a085c62d8015083e0a9401f8473164e1ffc20a866d0cd607041de403f8dea0e9c1528775034a0a841a9838b040a09f43d880850a5e00fc17b84a703b611d402f43bd8096007a1d5c0d9004e14fc2e386f3071d0bee008915081b3002c00880990eee117c1fb84010a86173426c83a7004e480c06c800b068207bc08d85ed089a13ec38e876526bd026600580272406026414a877d078a0a4c17d8a4d14c61b9c4878db114bd0bee013809905260a541e282fb0016480c1d58a8e85f7004414a803b0be631dc17d8b3714810bee0058011052a00ec2f98c7705260f149018581166e28e2149c77d00ee1bcc2e3853f09ea1ec43d488db04be2b9c32c40998016009c04c89f914c629b453583c50526141481a8a4c85270a4c2d0809913f229b401381ab0de614fc17d838f8d021dd4022834509aa12246368e1b08e10bee0058a5f03561684535889309221944093804514222074262840b07aa1ffc2bc88668527002c04c8a6b14da224c4fc83c50525026601382fb076a002c008838f0b4a02641e282fb0eea124490181ab120629c453d889318b62ddc271840b10fe0a941cd856123f61f34347895a871f0bec013838f076b20543ba86f50f1610c41e0438f876a02641e282fb0016480c40f811e85f7002c00880272406) (ReplayFast.packedGroup 6 0x9dc173866707ee103c021870d008a0d1402984d508ea13ec32b8c6d08823c841168c4f08e2019428586c122b21d940dc878f0aba12ca029c12d10ad010e005801f0006009c13b82e707ee0e9c20783230162010c59384728087002c33392031a3e215a00fc00b0022000c01382772406004c00f86df074e0a9420f82a70f860a8c29f84d90b42103c010804307f201140c58b7700bd010e00580110b42103c1b2881900be00961f3885716ee0a8419d8c5d09260f447088fd48043002c36f82a5083e0a9c3e1853f0b420fdc207872f005a1a4c42b84730042055c02283410796062c3c78f15209e09e2010c00b07ee103c6258322803f0e9c00f801100160b9c01083f70ac6103c59582d110c9008600582a905560fdc2b3840f0e7a1a5c01183a305b1007e1d382e70cce007c152841f0042473c2ed82e70cce06f43868045068a0d0410f847520f9008600587cb07ee103c1b280730ae5007e16a91ce8027002c0018277004e0b9c33383f7074e480c0098405042e1b8c0108025003e0c6c00a8ef30a82150c2a284010c4620648b18323065211cc03d82a107a23d7c1bc80430e921d1c13c90432685010e40c86230f5e11f407584b6804b01dc016896e803f002c17386e30cce103c25c85db09b200942a48547003e2cb40df88a30086070407b85fb105d010e1d192ca803f002c25c840f09b200942a285430802188c2a385490a8202c419187971df2107c4b780b101661cf439d881b003e231c0ee89b305ee05dc06b40258dc6199c59d82510d3215c42fd873d015a238c59681bf00a50086371866700420b3434f402187ee1f2c2b886e305aa0b4c7034013801600440018277004e0fdc1d3840f2406004c01d80770be600b4010801501420f3a010c00b00ee0074016840f007617cc2a2853f04a20094058802106461b7c2e3804519e61352012c00b00763ca4207402185ce02b4458401d854e181a009c00b004e000c17383f7074e09dc90185db09b2004c18d8015003a00842a085430a8a10042dc88190c462bac30984371df2121c245832301d600341948f5b07de11ca010c00b002a0c6c33383f7074e103c012845300410096005840f004a15c43488695160e0b84239838507220a8421a83e70f85009605480b10646171c022834508a2049423a8d95080100860058011081e0fdc025801505e60e9c0108571004a195c7f18000804b0c6c333870d10ae2ddc150872f0eca1a6c71f89a28043002c333840f097202cc05882d71036473c47485691afa0cc200ec00b0a7e1284173866707ee103c25c87cb054e0aa415582cd059e007436f80210e7a1a8422e889d1156239c79484550086009423983290646171c228836d07950096005824509a21f0c179831b08260f9c42b8b77054200d41f28331268610ec28081910202031c5d981c50fa23f5429585e48043002c1738667081e0084348857080431a84101856e803b002c16682ab0552199c1fb840f0d3e007406a8022803b002c3e582cf198a103a009c00b000609dc1d3840f24060084084800b0042000c013827707ee004c26c84a1074e103c901802509f6225442b812d0646007406685450c464e6c2f780b1183a1a542b640cd816215c434a8c1c803b002c1fb83230162103c25c84010a860944025881b003a234c0668194825b0a841a982fe804b0fdc0128051801600441fb83a7081e00fc32b80010d260b6a01fc01110ae1cbc840885f0c4617bc9cd4025802205aa010c00b0006009c1fb80130dbe0e9c15382a50f86107c01084fb10ae0a841f3833b05fe4d0c21d832300ca06440588fbb0c8900860058011000609dc1d3840f1f82002c00183a7054a107c15582a90f96009c13b83f7081e480c0248023004211442e840218016103c1fb804900160aac15487cb04ee0fdc90180230ae21004152841f0f96176c1fb80a901620c8c2e38045068a0d0409284751b29004e00584d90bb60b9c1d38277081e480c0098021007e13ec028802502130e840e082da80a3002c128840e804b002c20780510a8a188c9d1939b064617bc058802501ef1524011856c807f002c1d3840f025a002c2078667274e0e9c02484b9007e195c08485490a8e20bc07b88a28213004469040498022267a01fc00b00221284333840f097227f401f93a7103622b445081711e8e107c68a83230162010c08440218016480c13b83a70026103c3e582a505520aac20f804909f6345419180b10ae23314011802107420b62024c00b074e09dc2078049025b1cf41d081c11ee90126005827724060e9c26c80130016480c13b83a7009211cc2078d7d00e717bc2f9806c8093002c00882a5083e0aac15487cb081e345419180b10ae2267c011401380160b9c20784010a86012427d801300e60944458873d00a301cc458805110b603da039c0ad1c02217496540519162008c42c856a8027002c20784b905520aac009845d09ee01cc02880d58e7a22c2039c46308ba20bc00f906480930044200854309b2176c17386671e8601cc01f86f10a8612e415282a90556120c024857f08ba3bec06a403f802209c2009c5431df60c8c01a85ef1b9d000e00580272406000c5318a6b14ca1b84009803f14da04b40b1871b035618b492a889914764d044bf85371f59058e0059203105504b64fc832b002a19c4165403f94ca)) (q (ReplayFast.packedGroup 6 0x4612172c003051e0b940dc818b06ae03fc153802f03f20e5e3378240805f1bfc29f8743004a1c4c0ce8629053e00ba172c003051e224c01cc53f10520d949d180350c221814268821f179e1d947cd402f89a2197a008c44b0072004401780b393f227d47d789f6805f112c01c8011260209f42aa86230aee0a3c05982e524aa20a4354871b22c600ba172c28f107e20a2059c44b007200440018701221500e613e828f016606e2008c44b04fa00444fc8a0113ea27cc1e9803921c505262f791c68073000c33d85b90a7e188c64089d507e6287423585f080230044225930104fa15dc001828f24aa00e43548149005f0a9c13e8e9f005e286412382e5072e18820a4c5b90aaa188c40c806d0c26166430086050892426421140398b7215543118a2709063e643e7867d0cfe05244ec4011889609f41479255000619ec38893010b7215543118577090600e474f802f1432290c1cb8010805f09341ef8a0d003e00ba01cc53f0dfe1d0c8ac867b0b72206401c8aeb06f2137a241c53f144e3e6470489d9143a17c2225c003088e120c4fc81b9140227dc449844a8907000c223828f08c2000c2238623051e224c41485a10e363d2441f44478c464e6c2238605179d11ee0dc8a0108f327dc238c6e512cd118e40c85550c4608e42f2809309da167c0768e8701d511860c5845d832a11660bc84538dca320a225c6e52225111e311939b0e260a7c2684443979e057c32e437f953229745288a7a86270a84586913306fe2f3c0d18381062510fe1c09043087500963a180248853205c0a287e1002e13fa0e1c28f1051013e093930f0e4e1c940e1847d047a13ac1d4804e88273ce40fc440f849a283a082c5ef05f102060408779020909b6016826c849b35fc35d89a48023004412643e380220f8a1f8c011210101860088aa08017002c03043ef80162b0a074c00b01d10f3e00585ea8793002c30643c78016146a02ec00b00b90f160088c088787002c95541038016040a1dec00b09910eae005887e8003004400043a3802240621d0c00b0f910b9600882e4872f0044606402f802200ba1c7c00b22310dee0088c5086e7002c5e0436d801625221b3c00b0e450d860058e3486af002c93f4343802218da198c00b26850bfe0058e9a85f3004469542f7801624e2170c00b28790b7e0088cee85b3002c88b42d78016240a16ac0110de10b4e005937485a3002c7d942cf801647f2166c00b25590b06005929c8557002c92242a980164a5a14dc00b24250a3e005926484fb002c27d42798022269a138c00b196d09b60088acc84cb002c7e6426380163f7a12cc0111e85091e0088574848b004449e424180221f32116c0111241087e008887a8407004443e41f980162a720f3c011110107160058a1e8383002c20741bf801629220dcc00b140d06a600589ec832b002c535418b80162a5a0c3c00b154905e60058a5a82ef002c53c417180160f220b5c01106c1058e00583c682af002c3b1412d80162a3a08ac01110bd042600888608203004443240ff801628d207bc73d168103be59380ff17fd03664b38a90819b002c06640d780160a9c1528a350142287a06ac53f16ee32c426540cd8dc2061a012c3790f521eac29b8024818f045451c40b3801629242488a35252e0a9c1c383691ee23ea400f826d0a2e23941cb828e815b1bd440b901f1dbe10c43418f9314dd028e1ea879a80f71dd401040738016287c4db836705ed017e37a8eaf102a1dd4781878b086244dc02d90c70b31010e37a8042809f013c0064053879a38ca028c1a30625010e39781530eea4052013c00b030d009614c800c804314fc37987a8803f004444840138676031402381ef0bda0fc438e40038016009c0018277074e0fdc1738013003e0c6c00a8021080a085c38d86e30b46100403a8647045900860058011003e00540018277004e0b9c33383f7074e480c010802508e60ca419184510de1009600f80150636004c2d0870d00a6215c5bb82a106ca01941e888191606098c1bc89c715ce38448214021801614fc00f8015002616840018277004e0b9c33383a724060b34012847306520c8c386804509aa115435080e909b2008413b82e70cce473c1d3402580060e9c15387c30546007c00a80130b421c34029802510320d9200fc02700060b9c00f8077005a0d54005801100ee00b4207882d00bd007e0058011002616840018277004e0fdc1d3840f0bb6007c202871b0b46100402184fb08e601cc152841f10320394120843680870fdc20285a308021c6c2d083a7008625fc1c583cd070a13f48a98eff018e0be420f4043854e0a943e18bc3083d007e00580270026000c13b82e70cce0fdc1d39203003e010c039885700a21cbc34a80d880e7002c1d3840f09f611cc32b92cb0aca284a028c00b0006009c13b853f002616841fb83a7081e480c42b82a100a60d9419180b105be06f4032841f00a2151431186590cc2143402a84d10c0a067412c92cb07221f0c039842911fe0fa40a78b6701de07e2039c37b24c61f4c0518e3a80a3002c1fb83a70162103c028940310ba15ca032c2a116ee0cec1e8814f103207ac0f38fd500b615648754043801614fc00184d9004e176c00985a104ee0b9c1fb83a7081e010c22a85631afa11cc5bb84f30995010e005853f004e176c00985a10006) (ReplayFast.packedGroup 6 0x18a40a2811306fa193c211860508d1044e0cd81450c5201fc374853f0b8e264450e865b058a2f3c30084d11f960fec08989cd09e2108c0e6855c8223044408342538fa2317c2ae423792e21342089c25d04a5041e61980e70dd20df4089800d03da2a146858bcf1f26181408341138dd214dc312811315061342089c6e907fe179c09f8bce822303cc2e3853f18661ba433c8bf1068a011424684d5001a07b454282970d560d6a079c0e7022608dc0ce862907d60514088818f058a0afc07942378dd230cc13781a30591044e07386e90cf2069411b826f0226180437e84d082270514314864f0c7e149c3e88e73022509be3748c3304de0b265e787a90f5614f46e6426f8c0a0ea41c0871683272c34899838a81cf1ba433c8bb90aaa188c0b088151d7e00340a2864f084618142689259179e50ca01cc039032629ec073827d04dd039e01c8187141228dc1c880e7059227bc7fb8a6c859300e40018011030e282451b86e903a6004c4bf8a21079a2f340ed8c7d034d064e01c8187141228dc1c8800300221ba433c828f02c201c452e89ef0b6a20a413e80131442500c5364039802200e40c9828793f606e4132c8931575064e0dc889300061ba433c828f02c201c424e882880730044147803904fa099414381bf02ee03fc15483871ee20da41bd82a71f52107428b88d1032634dc0d4419381f2064c1cc8194850f0994008803904fa000c147828685230a3c1cb42878cca1ba429f8283a75a20a420583d31f520da41468765205e306a132c011000619e4374807102c200e413e81b5851e077a038c555102a16f40384039800606d401c817705060a1c0d4801304c90a1e01c8003036a05dc1418072837706941c0833d22f6171419e8817034a0e0421f865f20863a843d087d902261792039c0ff054e000c374828f00260e2c1c2807303b606ec0d342838dd219e429f81d30352099440b8975060600340ce86290cbe18142688bcf1e9909960e282c11b1d074e29f93a3006a18a430284d1186626b201cc1b500060a3c44980390cc906d60da8003023607140b086e9032a19e45dc8555102a0a8475f800d084a06740d48373280606f41c2843900d234b20dac0030cf21ba4224855502c220542d0871b00e3391c6978436809f1ba47fc87430f7224bc78640118006004402781c1074e136417383f7036a09f423980710802150c035841f04da032615f867b0e86049c1b182c90dee00347e5930f09a215743274071809e07040da847304fa0e9c0088003052209b2027c011000601c454c8a6d009e09f406e8a4b04fa2824001828f0c461554229882924aa3e6452e85a10dbe27bc29f82ed143a0d140228a21179e122c29c8067053a074c3d680c903b60a1c7ea8e0b084a05141e6826480e301c44fc81b91126435c03881b9112628044fc801100060a3c311828313ea0a448748453190227dc4ea82ed10662ae2141ca0100060a3c223845313ed01c6001828f036a09f403888290b420d940d5853f0dfe0c4c1a280450c4a14a429c8a1d1506019a038c1b504fa000c346828f00e2290c53282831f5e2952141ca430316188c7cc89e705da028e0518a1880e3115c0da8071037e065416782831f5e05e2141c62304fa3e640d482ed06da0b7c0e240718aaa188c22b81b504fa0044001828f00e20a0c229882914ae1c6c8b189d28507000c00881b508ae01c42bb827d0a7e1bfc7cc84a9094e01b44f4860509a21d9c55c90ad179e0a740e983cd07aa0f5c1ec86210f5a1ad44eb851119b63f543ca828308ce0afc40c8319130e03aa253c5b90dfe14fc2aa8623094d12a62dc86ff0a7e155431189db094f28741a2804507e6122c24385391b36019c21181d3028a051c006867f134101c613e8a3b06ee00bc2dc8ab907aa01c450844998dba29ca22bc003002206d4148827d051e19943a1836306260e5e1b28828862714fc1084291824e19ec3118555155a179a0dac0110006013e02781b4846f4e8c0d280350c4a18a426882910019013e33d8743024e0d8c47f804f261e0de42ae864f0c0208dc2684255a08205e20dacb0d0e020c4c8998605179e06d2017c47114990046001828f00222a64536818709b2282451b845314ba14fc37f802f04fa162452583070b8e29ec31182ed008a2874510853900ce375c0e9829d03b64a62017ca6d09b2061c2298a5d0dfe0e446b280b1166227bc15081bd201d00461478011074e0b9c1fb87c3054e0b9424c84010a8600bc1cb845e805f0fdc2008543074e0a3c001802f080a168c173896b0c22187415384a710f2095419183fd19d617bc32e819d0e02009212ac3f7080a168c2a184b90952107c45e84570e0225fc1be856b004a061412a44a9867a129638082a10949129e0018743094e080c3b28afa894f0f7420f870105420cec252c3d1004912660e083a70f860e4415383f700060a3c24c85550c4606942de8ef90cba107c26889a50e020a7c0ed835323a9126663a8322890717bc23142e583820e4413e847300924fac1e98369003e1074123877111a900be15382e7088e00bc22f866f05a9004600882e503560a3c241818b20a605e2241c1ab08930a3c40f42e58022000c29f86ff05ca09f4224846b832a112e183817688934c04001828f275a20a42d0836508160f4c7b88369083618443b2828d143a)))) (q (q (q (ReplayFast.packedGroup 6 0x16413e800926021214086805904fa00440b6800900061a34147881f0b42259c03780a301de209c06386e507a62eb452740ef80fe18bc57580ed04b5028e13e80ef0146290a077c14512cd01be147881f26021284077811300de15dc30a8f710815044e98081119e422992037c81f07be3c4c03788f51e4216da086c05904fa04440044059802200241478059153228240e6818700fe14fc0828a6d14f617cc675821113dd016600880590372280444989f905fa27ec082815513ed04160ce853f00490166008800900060a3c02c81050316065422c8105033a14fc01281130e86215a082c893103e0e444b38105247e1b947908a4c820b16841c88105256501660ce828f01fe224c0868a270a7e4e64012c62f0b721982008c0090022070425c83a709b21f0c1538391004a09f423983d31ee2200c1b48b27082a2ffc20d824902a2145c3fa85f7191500960018009074e0a9c3808024807f0fdc54a81c0804b009400c4011851e00442308011051e00fc0f68a08807f004414781d3002200fc02c416f945e1b94512403f912617bc645803e828b1b94207403f945e11c4512401180060a3c37f8011007e06e40bb81950226009413e8306822703fc1538145030d00fe008803f141209944fd403f8022000c37f80590bde002401f8a7b14da11bc675827d13de4e8c87085ce807f004400186ff0a7e01642f78009051e224c0b988930dfe009408993a30b9e43141194011800601642f78009051e00fc0c38a09146e29b41c8801102cf09f47904011830e0e445368d65016227bc08093a30e5e004402d403f8b72000c37f80590bde0024147803f037203fc0ca816f04fa06fc1548387083a106c7cc8191051a06a41a280450916121c29c800d079e059c32581e503924a620b7c1950a8a1bfc29f802502de0854410856b0ade115405883f3035108560fc818b1a2224940d48475068905be7cc816f035100fe02c85ef0012085418589f911260a3c01f42159126322c10a40ef912603e42d980ee84df1bfc46242159126044451388931f3227640b7c35304290166004828f00b205bc1bf825d844e062c0bb84af02f1089e0d5881e82df05bc13e8059051e089c54c8251a0122972113c16f04fa01641478227031609368048178844f05bc13e8059051e043440f871b12ce48fc3728227147217741b4422792ce1b94126858683db280441189f682df0164147816f03a72a640e6ca5d0377114c536416f80b20a3c0b78460832f114c0ca416f80b2000c1478893103e168438d81a512ce197436f8611004a087c2ee85af06ed04365178a2708a6289202cc059021a0a1c504410d82de09f402c846f0522171c00186ff0a7e05cc08680fe82e70a3c141416f80b2000c37f828f004a00d40898a09037227ec95789d48227044c0c381619b2628da089c36502260a9c40f8145831605dc0ca81f90cde0bea089c0ff13b24abc514405980060024147803900b228240dc89f313f238944fa4059800600e413e85b9001201640898589030d044e0018111051e043498088291e4203be1538a3b13be0f4c077411181fe289c2f983bc80b3000c01c827d00120164079c187136a29b202cc003007209f42dc800900b2043498080f30cf63c84113410d8dfe14fc0c581bf05520e1c7d4841d051a064432d86111f8a07e43a183790f5503ce0048003007209f402c930112ce03cc3088f711e4228ea079c0390b721bfc29f865b032206845e780f31032130c0e68e0900cd03ce13e8e9f083a290c1268a0c80b303fc5178a27144615140358451141500e62dc853f1f9e19640d1805b179e004614c87128013000c00886790dd200e41d384d90012039c079811102261004239832300fe18a40a28c89083e0afc06486f708523f2c0f684d104a5002601c83a70006004414780590bde0d9c0e087c30722013c004810080b300e402c80d3864607041d387c307220a9c1478c7507ed016601c828f000600441d380d302c205b40e087c3054e136407c83f704a2016413e847307a63c447b8817306d1016600186790dd201c40f6819b0c521f0c0dd863f083e14f44d281db00b21e642f385e50272061492c810d00cd016637480590dad05863e1816108020fdc0b785ef19d60c8c0e9836682df0fdc0b086290382097419193eb08e6067439040d380720e9c3e1800300221ba414780d302de17bc3028bcf20e20d9a0b9cbff0a2e35ea0b7c011186600e426c80030dd219e40b78323032e107c4bc81730019065e70989a5032e10020b9c0030dd219e45dc84011c2645cc20f416f807210140088c33074e136400186e90cf201c420081ed07ee150c2d1816f001a25e420f89a503b6342c23a8f93064215ea0b7c1c10a6e189411c863f005a09f460d40d3986607043e1839109b21ba433c86b70d1a3d64200826f083e0f747098eeb134a0c8c06981d304fa11cc1a183ef048e05bc0b9426f902e45ba12ec53f038213640e985c704fa11cc1e98f7117fe18448e340398006004401c80f304fa044400180e70521094e0a286290dd219e432785270fa2113c7048847046f1d0c03d41ed8dd20df2089c113020d07a60f6943e822730cc37486790a7e07a411b811283d31f444ba8252822730cc089800d150a39043a18bcf0eae0ba2089d12b0c4a0dac0f48136822303cc37486790222) (ReplayFast.packedGroup 6 0x14c5254011800a0024035800504fa025400980090022013e13e846a80230a3c00885f3105216941d0401194be38a451d40058012004c0088187141229b42f980052431004604a80130012001400881c1074e0c8c1fb849f080100461488051112621e40bb819503523ffc0e24005800a064c0014005812a004c004804f01f2001413e8e9f018e0044035c1c1014a0e9a008c46b2142004422486150c3618642718a2913f6297c1d586851afd013e069807d06ca42841478829112601aa008c28f103e224c27180110b4a030451440118182289a002c00300220254850800900261ba40cf838b12fe0e141e6800509b228245108a37179a076c56981a6800b000c15086e906a60fd44bf83cd033e013c85081290d6e0a3c059807309720e9c20287c307ee100420f83e108be168c8b38f61134a11dc0f3867704e60012039c003033e224c03940b392fe0f343048003033e03ca039c0730371025600980110012000c059827d01de046c1b28121057e1ba433c8bf1156637b404a818701fa1362090c40113c2494c52f411b81de004400186e90cf22fc455983411bda3812077c013016609f40638009051e03bc251811b044e029208dc2a9175a05da079c28f0cc903be00980b304fa031c29f827d0026000c00886e90012128c1e4828f050602960528472818f11bc26c40b38236004203ec18702c22822028c051112606e415281c480d7061c1608051912605dc0d48fe1038900be1fd8dd8802701ac0018011002600bc028807d0166107c0e083a708e60c8ca1d83f68167000c008801304fa00bc028862f169206d203ec3fb1d7101ae0018011002609f401780510c5e2d2438d828f1052034a028c07d0dd21414028402f805e000a009c00300220024017810500d6004c1fb83230e360e0c0e0401380060044017806b0026061c5048a6d13de3e2c2e98a368027000c0178105051e004c0dc89f713f2224c6534013800600bc2e98012815f224c1634013800600bc082828f0dd202bc0ca80ff00d606a400982c1067e0712057c679103e168441f8eaf27cd01ae082807d0dd2014676d83c0805f1ba414288150cf23afc0064011801200bc0e083a7002209f423980af07ed00e613681c0802300bc0088009000600e40e083f70be610041d3819304e900e601783a703820044004800300720fdc0c983230e361d4a01fcf29038100be147803f04fa00bc332802f007e09f40048003051e4f3413e8051030e292c0638a6c80a311ac028812100a202bc094806b14220e5c037c6ff0a7e171c1898345008a0d0429485391e2a019c0d083be80a3102c414402f807e09f40048003051e01440178a9904a214fc37f8a6d24a601bc4f7402f807e03cc059803f001200bc0774121818e2992017c0f3005d04367d7819481e700fc00480f301de2802079c0030dfe14fc028803f04fa002407981b9032a01bc7cc81a881e7000c37f853f00a200fc13e8009021a27d44fc806f01e5043600186ff0a7e014401f827d0022002408685b90dfe14fc037811312ce04842a2925300d6275a090ca1104fe0f5435d8b1082270afc40c8aeb01da0fec96a855880df16e4317806e821b16e43178a3b24a6276c037c19b01c6196c00580450a724f2c0904051807e01440c38a09149609f40048053815e29b2028c05108f6014401f827d00a60a3c91f882880a70144017c03f04fa0044004828f049a0a3c0ef828f07f200bc2a288290b5e28e40358a0e80a3000c02889f9007e27d4500827d00a6280c03780f399022752037c9f508a232844f84051800600fc13e801100120a3c028806f01df062c5328a43018f17cc502406f80de06fc03fc195190206a2037c06f24a602bc4ed406f80a628ec53389270b7228ec1cd805314ce07f4179881900de09a41048f131f8a222c30888df0b2a11d457b86c680df16e429f890680a716e437f853f0cf61d0c137837922b21c943d6800d0a42083c2694051851e000c004803f01f21bfc29f84a10aee09f422883450916003402880530316299467d8a4280a709f4029836d0825014e4148053015e15145228a0d0cde0a941204053947624d450885b700d609fc47985530aa2077444e40518e86456201fc0110012000c01f8a0900a2014a02ccccb14d9014e0c38a6d0be6064c90c4051807e2a640018009002200e452e828f037500fe0088009000601440dc8a0100a627ec257803f13ed014e0dc8a01000600e423c4051851e0024028825d00a20044004805307d6016403781a904aa062a037c71b08910166317819d0b7a038c9a0865d031e14f40ae83ce80a70144147846100a20044001828f1126077c0d282e3053232345fc86df12b50146008800900a2000c01c8b0d10ae064c1509133179e068c21e843906760f3415540518006004401fc893161a215c1508b7722662f3c3b28053157100e601c85b9161a0a845bb83cf03462014028401180b20e9c26c82e70f86004417283f6802301643e183a705ce1364008800900de101401f840107620fda01fc19d0c5e00fc2de934101c6197429e82a102460f3a037c1c1074e01fc08283f7080217cc675831306450166004805904fa01bc07940a38be60be2037c05904fa0a3c037818b049a01bc0dc805904fa00440ca8f99089606a431785b90336038c2df8045062e048470a818e80df)) (q (ReplayFast.packedGroup 6 0x7e00f8582803b0164096818b0dc2009c2c5801c80b301cc4498a9115321b840138a7b0b160162039c02700e629c41838a6280e7009c0668498804f162c013827d00e6062c096819500eb000c8b684530b6605e406d81a880e7009c13e858b11262a645368a91009b000c8b684530b66297406d89ee804f162c0268073004e290492a86df2642000c531858b1052320405189e4804f162c03e8027009a01cc74f858b03b201d45218a65071a495499085b90a7e2d0c04a40a38ea20d1204aca43071a188c9eb8149083901d60ac804c80e701cc53180030b1620a492a85b32642036c4f240738b1601f42c581591052000c532923f0b66036c4f340278006162c013818b025a0654370807304fa0ccc03a8b4503510186001806506660182039c027009901c6038806d0c0a2d3a013c003004e09f40398a631e5a05d44f2407da1fa2a62039c02704fa15dc2c5807314ca49549908175096101ce013827d019901c62aa88190b722bac309843706f2122c24392b101d5009e00480d9001201c454c8893004d01c600180090666162c066889300ea0c74536400980060ccc40c82b7264201d44de85b900120414127805b0b2d01be00186eb06660f443978ce702a501960018555103216e457592a90c2501860fd846280bb103454c404d8b16062c87e812c807f07dc02640398dda203c5b28f59091e17046318791117e45fa00ec2d71055005e0d591f6802b155431191628027193c11c800c800b15540eb4003800a005400186b700260f1c00b83a708e6175c19487650efa30cc3c08513064613644f5871d0b9a0fec63d87c2802f001400983c7002a000c18d8491065604ec0708295057e11344058fe713e5004e00183bb0009000e0028015051e000c01d8077052a004c195893308e6007422f83290cde0c8c3fb852300c1004e00180051e660052001c005002a0c6c01c83a700260c8c19484730542000c2528b0d0e020dc45e783310346410c7a2843c8027004c01c840105ce13641d381c1000a005400b8473000601bc01f802d160d00fe1fb84050e020ec4064910a8073001400a831b007e28240dc8a011126017413382a100ca1294586870105ba00e479c83cd087610d419881a302e2215c05e406580ba004c01f89fb13aa16b450481b911264afc500405d807e28240dc8893002627ec5008005002a0a3c001806f069d00fe0098005065a0cac00b89e713de0014196832b002e06a44f082a1002a0c6c4498003094a2c3416e8767138a3ce44ee83cd0662215a01cc3e712ad005e1508005002a25fc1c581a520863d1438080028027001400a8013074e005c13e84730c8e00e200bc3a7000a005418d807506460a841e880030e022c3400b80470e360fdca248e810162016c0068067007e14dc26891f28027001400a831b002601d402e8a09037228044498003002e12744fb86e508050176002831b0026005403a832d02d206a44f3889300060b2c00b89dd0e361b9458d40178a7e16e442b800900ca1aac2654013802a18e4195805c8013121c24590432261001600180050012005c3be801322e614b2009c017000a002424880130006005c00487f1000a1df47b786e91a5e18b42de903b1a8d005e0048491000a1a2c05080d30d161fdc2914013967a034a004c005002e0704004865700ee00b401d84190025005e00b80050efa000c33c86e900d7203c5548b9680a71df429f8ab709ea060a00bc017000a002414a803b00060a3c02981bf02ee035c0c58a5102f214fc16b8195105248cc46d806b0352040c4618417055501ae37f853f0b8e011461886590a7206841e74053802e002400282950076014c1b281c311320d849f78a3a80a7001401d801700120a54147806b035601c42f98829140a014a038ca6514be2944526406b800a005c001806b0b221f3c70485c70a7e0f2c2f8863103421982035c5c70a7e01ac00b800500120f2c3188d5680d7005c0048003051e01bc0d581c31132014e17b8a3d14a228e200bc0050012000c4be801700a61df44a68de503b6163c1384053800a0a540048017037e25f407f838701ae18b401d8003051e062c0ca8d6508a602c40bc82db03521bfc9cd8c31037a002c0d08048802f0014316881116e600144be862d00120a5400b80530e36009629f842106720092029c1c3113228ec5118f8b13b5005e002897d001218b440887f70b7a355c601803705ea427400685590b2e066c00b8c31093501265e78d6700cd00260028003001201240298401083e2cdc01d854b00d60c8c555882d080901ae380807080a70124002828f00a605dc0358b37031501ae528882d02f1014e0028b3700a501560d2853f0b8e00d49d18d2500aa18c446d8fad0981014e0248009000a0a5401d80030e0220b4035807100a620d4769407185423e3a035cb0d0e020fb42c885d322661f4c1ae888306b1014e14790a100a6152c527904113c1014e2d5882b0dca293c507820b13b9014697c8f6e809300c40024013851e04040e040118be60402004cf33000b000c14780050fe21f0424885cd0c4e176c0e083a709b206c4076800904fa11cc32b801101460fda008c6e90cf212e40e0868d01ce10dc03887c30b420c8c1e983f70162012460d8571005a13e412587110e7d002600285db151a000a002c009000a09f400881871412) (ReplayFast.packedGroup 6 0xa066c03f003a031600186e90cf205ec41c81d5129635d45e740a58dd2039c3ba8ff91e1625546ad892f028633a436b405f8efa163c6f2403f819a0294010801d0dea1b2402f810511322ef40c081ab0ab200fa02fc0cd014a00ec02f801d0922031407d895b0f2603be44c8a4103c628ea066c0cd0149031601087dd107e20aa02cc5f900b10296062827d00be054c01087dd01de0294577810594721b9c52040ef818a09f44ad40c580421f7406288931522102453640c58006008400e83470dea0a8407780c500f23d4c02340ef80060a8400e86f5068e0084077800322922ef42d0871b034a14f49f4866281fb155437a85a10e36188c18f40ef985a306448d8047033a3acc4d840a5944a1b9c516405f81de008403b827d014a007440a80ef00ee09f43ba86f5086215648ce805e81df008400e80ef035603f2077c01d01de000c5a788150eea1a0437a8ebf177210c44a08e57001a156405c813481df03bc00e409b800611f415e872509ca1c9c082806705a608d404d82ee820b11f409c92b1027902de00182c3195607d45ef80b720f5040e37a87750d0220542aa85c312823afc21891370c6a431c50a8599031e194c2f340fd9b02047a077c775157d033659b801c818f000c1a3809f0bce179405f813909ca247a04fc0030aba071c04f402180060074379853f019a031c03b877d00a613d42ef80210f6223ac14988db0306097c203817f15ce1c82073c0030cf24e42063c003019a09f400e86f301ce03bc06380f3800614fc2e388dd069a01147bc84d50a16055a077c00301ce033413e801d169e32cc06340e78006033413e801d01b2031a070c3610be64d1206cc0030a7e1bcc2e3834d008a0d14894881d0912036405b898a81bb0e1408440d99866455c00640cb800607bc19a80ca819b007459b8003003a033406d837501b2224c51b8a7b13de288400182ad1fc20d1c5bb82a1079a35dc61940d98006007406d80c681af0674314872081a7000c5bb821d18310336045801c818f07fc5de40bd9e5a000a01bc5ef0745007e2d78194803b007c01b81bf0316007407f80bd0352309c0e283c3055a031c0bc86e50b6a46ea063c1a9004a3f840bb40bd8006007c0c580bd11ba05e40038196817b007c0c5801d0b16117402ac53f0e1a171c1a280452466135422088db24e100de00f801d0006062c05781a9022e20b42c58f3f122205e200fc01d00aa02f401b80c702de309c00f8c4709221b944ee8a39141e033c527401f8006007400f80bd018e309c0b780370dbe015401d862d1aae1c6c3f780d30e5e03343ee86e5149a28e42f98899193d031e001801d00aa00dc012801f0a7e02f436f8c271b82236c04180c6819b0bdc5de40c7828222645118a0d147a276c15692691119025e00182b703aa25b49ed8c87066a422c14d81651b0a019c267829d0f0614d498d4037800602f436f8055003e007461380c703aa0d347fe88370d62025c77184450fa6081c01b81ab177a030617b889912a100de01b8424817b033405e801d00aa033401287dd0181034e00185590c5a20447e38c070cfa2f4c2cf8037218e101a066c0c7019a1f741a540cd818e007c00e862d0b7a000c0ea8701069a3ff441b80690ab2348a064d0ef0005031e00188dd003d01560018117003f1f7400e807702a6007c02a80c70dc20bdc9738a2e818f01dc0a987dd145a290444c8aee80ab007400f87dd00aa02f401280c18e3620aa012c62d004902f63ee8365105502ce0598a2880ab007400f87dd24aa20ac44c8a411476102c2c087f700aa28e2059ca23246a289a02ac62d1aae0152058ca23144e20fc44c8b1a80ab18b403b803b0a7e4e6c618800b15ce066c0d9401f803a007c3ee801d105600c41b28055035502be00182a1068e06944bf8b21185901661ca8100803f20b4990401d800e000c00f818700b209f400e80af04fa1c040518828815f305c1678342803f007c02c827d015e28dc525838d1e4229b2057c01f00b209f40578a2f14860e3408840af80b202c474f801f04fa007405980af071a02547909278815f007402c827d01623a7c05987dd14163f0c057816e8167000c79c8c17148902c63ee805904fa00744b388290dbe028e00185a1056e075419a8c8727b625b40b286f91fe61f3c3ea83650156422c38d8df715d62d9c5ef407d94ca16cc4f3401f80061f7402c827d003a007c54c8a4b14da01f42298c8114ba26544f7407d94da09f406e8a4b04fa005431d401f80b201f400f8a4314ca2864051811d14e5028e02c801f148628bc1c68a6500fa3a7c3ee827d0c464f5c20e8faf105217bc0c88a550b42439200fc00300b21f7413e801d003e20a40d588dd06c9007e02c807d1d3e09f424885770146007a057c0031446289c640899513b1007e1a18f39048e492c3b88ddd003d028e02c807d1d3e09f400e84910cf61d0c31185550aee0d0c12282470eca1dc423e87270e4a188427284eb02da003411d823109a216c4033407d80b209f403e80a3014b06ac5de40a392ce1b7c02c801d000602543ee81d5066a116c64393db013e0b4435a8385017e02bc2f783b2812b305c001407d80b209f400e801500fa1c6c5de407d800620642dc84370f7e26e2031c0030666018c0d186051d320e048214073816e049202cc003022e0072013c1170005))) (q (q (ReplayFast.packedGroup 6 0xc004801d06361bd406282a1016e0dd4023810b03d2088c3d887b300b61dd46198263127639ba072c1c5064e06a205bc033003a0c6c00f40338012007418d8033016e033600182b70dea032c0f78bf52302419c811818925861e1c87940b7806601e400440b58266078465590671bce07d42ac80e5102e2e5405b40798006032c5fa9181019a419c2be40338012005e00b8003056e1bd40f791af054201e488e8edf225604ba00bc6f500660a841c440098006007418d800904fa005c07a8e9f013202ac09c80b50e02265460b81d5106e2abc9c8894f12021be41788b1f088a056c16c80eb0766185479c8a72816b007409d80ab016a290c52086e1260504ee2718325081504e6001801d015603d418d85bd02721c040ea883727221be4178894f05b2068495180ea827300740558135016a00740d6813581ea048c9a3832526e5048e00183450e1a1d42055c1bf064a071204cc5ff1495005e001800904fa007418d8017037e0cbc0d4845b1e5a04840ca81ab0131005e00182b7001209f400e831b0156005c07f81230dbe1b84372827b0a7e046c0648c87182e07549ed87cf0536422c48e816500ce36140f5829d2636419c3ca412386ca100a00bc0030156001c004801d0636116c0909321002d048600182b70d9a032200bc27d002d02ae00182b70012007418d8f2d1032048438080c9190e07549ed8d05015619f43df829b05a205940f58df7231a019c10d9067211212d47bc4121800600740048f2d01fe0484001801d00123cb408c800704fa048c8fb801d04fa04d419789d913be0e342f99306826b28ec2d989da8247000c00e8f2d01fe001c8fb800310323cb42d0871b0c2601c423a892510010486370811b93ca0cbc52041198ab6292a07fc9e7065e290a004c003003a0c6c004818b01fe06a419381c5022e04b43708119023504761bc8b4f0f5d046e00181170316061c0bc819505420f44375812d023607e466081db029e06f4170411b86f241fc3d74119800600240c5801d01fe045c09686e10542001c18d849110ae2ddc39787651346076c666814e81ff000c00480ff0316007418d84910232071415681170b1604b4333801f06ae090208cc0090316007418d821302f2061c58980cf095e05da007c1ab001d043600180cf00c60adc14c829f01aa1344033872101ae10bc00684dd0f76149a06ac6250b8900260018009003a045c06a811b0006043406a811700121f7406d897f264206ac1e6811d1532288453d8a910232297208ec893078a2c6c30a8a5e821b000c06a811700120074086811b9aa2224c1b2811119223b22088c9e7064e2862068c0032292242460c8eb305120342086c00301aa00243ee801d0636036c4bf8c2d079a0ee48a486010a7a18fc308862908221a945a792fd01d712448d940d58006045c15080090fba007418d849100de0354075810d15322a4433386e114da25bc52e8b770eca1b0c0ed8d41029d04360018117054212444498365001e1b7c9908e1d0eca0434648893714e1043649b8a7281d7000c08b82a100de002406d93210356003c54c8a9114ba25bc53640d58006045c150806f001203ac54c8a910cce1b8453680d51b0e297206ac003003a0c6c067885701aa146426840d58006002407582a1003a0c6c42b811715322a44067809f0dc2199c248843f00a6142c28080d50c9a1792075c003003a0c6c0678117054201bc3ee8491112603ac5bb88570eca043468e8492821b000c42b80cf013e014c2808c0112360834821405380c6014a075d3210da1033e00182a1034a30b421f860122910026001801d0636124408b8009003e35444498039019e163404c40cf96ee215c3b2821f157218441e68493273500e6508832713bd007e00185bd034a25fc616801f031a10448a4853d09763e7a00fc003114e30b2004c003022e0a843ee801d06360adc589881900de0f4400489bd003e008401c8a9915220f6c801408b8006206415b89bd003e016c5898063011617bc30082611a31022e0018063054210fc02984dd0a4e02fc84c898f084e2e22029c00322924e54033403f800607ec11c403980062c4c00e831b056e206415083d1137a007c010871b022e0024007c7dd001d0086001824f16cd007e00188192882264a00ec0390042007c0bb801d01fe12440298179166e00fc4a681db01f609c2029c491166e06fc0298293019606a406781c480d7000c3778838803f00e400e80210a0e05e4075801e807300e4010801d04fa01ac04580c502ee05e401fc5a9007d022e001802100d600e413e801d02ee061c07f808b038a0b0406d82ad1fc206a2035c039004209f400e80c506ea05e400fc01f007f162c47c812c80730084235801d00d600fc01c80eb80061df4374880f1ede19e408840398006007401f806b007207fc8ed403f80420074035812d0b1600fc3be858b1052168436480eb02ee16b414981a881d7123c3208559252503360018817066a07bc8c0830f0e9a011c10c80ea80d7008400e80cd00d605e40c380c5021a06fa066c0210b1604b401f806b8042061c07f801d032a0c1c0bb896116522d2201fc95302f1008600e803f0cf20334010827d0dd21df403540e181c2045206fc0030e5e05ea010c03f00421f7400e80030cf2495441486df0b421c6c0d580df02230754034410982f6) (ReplayFast.packedGroup 6 0x2cf4004411f823e054c13e802f001202ac00780b50dea057402b82a104c605bc90a802902761dfc732411f82a6224c08f802e82a700bc007815282e702d456f80d50bcd04de37a88150aaa188c058864f127e30cc218813682a70504553407d801e01f2026c00f11ed00be017804d001e002405080f50b160526048882a809b002400780b50156015c0a480bf016d00be026827d001e05cc026827d0b16003c8e9804d04fa2a9c004804f1032424c05a802f001a003c010871a809b162c007800901560c340a98365154e224c0b08a9115320f9c6a8804c82e70d94553415380120c34055858b001e054c449816113de0f9c2d98d6e82a705c40a98009061a162c1f8817102a6162c08a85550012015c055800f016a17bc06e862301620f9490a81a30bce003405f84dd027505c602b800901560554040c0dd054200a40d18b4f010105561f4823d02a9003e00480b5004a003a001c229000505be292800282db086c001416983f6000a0b2cc870005058648d80028217042c001415d935e000a0acc6eb0005020e041800282af06bc0014155931a000a0a8c80d0005053e2558002829b116c0014149971a000a05cc0b9000505161618002828725b4001414183fe000a09ed127000504ee48f8002827314640014135a7b6000a099cf79000504c69c88002825f45840014129a666000a093cb910005049693b80028247491c0014121a37e000a08bd181000504468a4800281fb2fd400140f99fae000a079d08b000503c6707800281df34cc00140eb922e000a06ecc1900050366199800281930adc00140bb85de000a05bc2eb000502d615c800281670eb400140af875e000a055c3a5000502661db8002811f0744001408583aa000a039c1c70005015e1a38002809f0cd40014039866e000a008c3490005003e004800f0142004459e897d00720b5c09680ab040900e6007807702a600244be8b3d0022015499081ab0169003e001800905720094007403380ae28ea012c003069a075441b80c880271bfc33c80e7004a1344009402580061bfc70493911fae019c09f80bb05764cca00ec8150299004e00182b900250056397807b02a5004e093801d0025003e008827d001e04b40ca808f00060024007812d069a0044022845b0e1a171c29f8cb3068a00cc7bc80ab09aa019c22081f9009e31b42858d5d08ca01ca007c015002209f401c800f152229747de8a6c801f004400781052642009407480dd0be62ef42c581ab076a054c9d9400f954e003c00880b2801f000c796800e80730054008827d007202645368b1b1b32048c53d40398e1a14fc2e3804509aa115405b858b007202bc0424099954e000c22d8011024604ec4b34015802209f40048015025a010c0ca81f90066023e7de81788067061c05b834504ae062a00ac58b002209f400a8033011e2a4453680990811023e008808f01ba4c8406c8bbc81d306dc53140e18dea188c2aa85bd063d036607e81aa811f004404780b381b2259a021c00305724094093801d09a2004e2ae8089002613944044033800600541a6801104fa011438680b70b8e14fc6598f7909aa019c2688c6d01620c4c02191a5024a02a438680450b8e14fc26a8455016e162c0198039015e2e9413540b18c4614ca057c0b70072048c18440338806162c00881230276495200ac003002209f400a845b035600ca056c003069a1bd470291810f0e0c1204bc64f186602b200ec003024e0072019c403004b000c1a6800905721b7c9908e0503de1e1c811401d847e03c43448fd70e8e04c2008c0031c62002600e80090066004407a802500064f6c64381651fe60a6c0ea82d10e02086c04b846c804b00940088033003a06fc19781a8804b002403b801d0066004408d80f502a60244012827b0dce2a9c44c80fb0d65009600180090066004403b8153003a046c40086690b1603d401d849111d603fc3708025016602c444c892d015e28ea058c0330012038401d40918e3600941b2401180060244003801d0636075441b8033001200ec0908701122a02ac4a7872f1aea0e14008803323c60072057c5f30a8a0164080824107260ad4159835f09ae1762048c01d012200cc05780dd0156002401d849100ee240405880d901de2a9a06cc135027502be02a80088123000c79680af0356002401d812905e603e424880770122367c99080d902f205dc0c5847f059a10b4117857e81b34c840d5803302a602d655382f71132290451d896f147102be07480088123000c3be8090807329943708a628067000c05780390066045a01cc009003a02bc05a8ec901ca00e403b8b37105a054c088896f025e2772057c0af001102d6799800880d7000c15b80b48087180431284dd0a4d00ce33c806a8013000c00e831b001200cc02180f51d3e026405586f501b2039c58a817b1ac207543e982bd179e110437c82f103423dbc16c80eb0c2241ba06cc01d008600cc004827d0132036407a813b016e100c06ec5e90209036600e80f50dea20542de8245068618443b2831f0862156205bc0030dea32cc06c8b4f01e5010e00180b70066002400e831b0dea0a8406d8d5101ca224c021804702161ec43d98c3301a214340ce83fd1f3d010e06280430b16037406940db80060a8437a80db12fe30b48a4853d1cca4fa4619818d0c7d04be1938a0e816f)) (q (ReplayFast.packedGroup 6 0x1f0c002847309b200bc191800d083e00649e4840080330024002800d0b16012400c8009001e1554311841f08e61f0c26c838d27da179a006c009001e162c002802f009211cc3e1803304fa013c04f804b00a6184400683fd1a86179c9cf865c801b002400c870d0a7e013c04f80c9047217942f384ed017e34f402c800d03d6456418a8b4f02b604ba02cc04f030a0a0450a4053801213642ed8f7080970024007858b000a012423987c3006601c41fb84d9120a4ff439784828093003c00483f7008b11cc3e1838d02cd00be00483f709b2001423987c304fa0b9c13b86670b16176c0228401005e00242a1827705e6053420286e308fe09647b8861f00920acc4e04049801209dc333858b04810116004800f07ee162c00284730f8600cc1c6827d0b7a3c842aa8623008a0064004800f0c4615542de87c308e608e405885e7012613b43098597210e2bbc3e780e300e61cbc1bc809a808b14fc3868345008a13542208c6d189e1792019c009001e13642ed817c803317bc1b34005801209dc0028019001202ac05a84d90bb60b9c04080dd0716058401687bd03460f3447f80490066136c200404980120802019c62b00ae215c5b3939b127603ca017c6a705a90066004802b001e00141fb85450be61f0c17382770b1613642ed8057054200bc200861512d600cc202806f07a205345bb836506f2120400c82b50566228c025810100b20e4c417402f80120fdc0178032807f00240f883f6806700242a2858b04ee199c3538240805f003c00482a100ae0fdc13b80c9103201bc1e88b13137a00840e7400580121364002800900861ef422f80ab016a09dc1738057054203741c58161242a068c04f88ff01aa00bc2008fed080a1c3442b8c3902de1794300813a805f002400782e704ee00bc202821718dd00be02b885700924e6a002c009005e1a9c1fb82e704ee199c2c582d500120014016802f05ce09dc333858b006610cc20240338c462ddc9cd860101a10016004802f0d4e0fdc17382770cce162c16a805702d2007c2aa8623016200fc2f38005018e13b46a991f9022204bc8c4402f80120b9c26c802f0f7a002406c80cf04ee027c01984011fda101442b805b00a6140402e83011a7a022202ec0d9019e027c06a85e480b7215c06c80cf009304e4268403380120364067832307ee09dc032808b080900be06c80cf02b2018c0b48b4f00c2035c086811c8057002425c400f838200260198009167a00ac017827d037e003c03f402f801203c40158009006602ac017812d0dce034c0bc402b806600bc36f800f001202d4015867901ce02140848095129e1d5c0578121017e0124364824280931f74004802b01e209f4019800f00060504733402b8066002459e802b04fa00bc02d810501d23204024405b805609f4007803302821f740658e66809b0dec454402b801e00cc0a0802f001200ac026805b177a224c215405b809200bc0078ec9064e072a026c009006602ac0694049805e003c4f286e713b900ce017803303161b9402e81788067013400480f1005e017406080330076016c026800901e2003c048804880bb00cc0268009001e021405a807d017602fc56f85910a7e236c041405b801200cc050804d001e03c404892c4806701340078009006606a4078827d037e32040ca40498fba003c7948e67015204d2019c05d04fa1f7400780330e36399c0198049005e1b7c0268ffd001e1c6c023809500ba09f400480b5026a013ca2480bf06a22ac41e6811901fe3ce44004049805e08ac532403380da013404287dd005e1b7c00480b500fa02ec0a780a908aa012401985450ae500ce026800902a2017404a827d092229b41bb8033157101260268009016a021403e80bb02a2017400780f500da00bc36f85ef0be6277c53692af14be16e4024867f14fa268402d844280930134042802f0dbe01f40a784670a7e002405a80bb012a02e49648bcf00922d9c14e85e30f2a4c6a036c04d010a00bc36f800f001201b41be8ffd00ea180407c8121200e053a03ac085001e002405a8075017602fc0b9407580120254042802f0dbe03e40578757129e05b433e8147076501b6026807500120254042805d005e1b7c00780b50a7e01f405d80bf15be03bc03681f309a21e54541406d80ba09f43ee800f00da0d94733407d805e1b7c00480b3015e012203ac02f0dbe003c0048143026a1f54020c67d017e010202ec153009b00bc051805d00ea01345de8899147e0bda026c02f009a1b8403e40218042003202ec02f264220b401782a1001202ac05193210dbe38740b08765079a2c4402e802e814700bc09686e1031501d6017800f02361b8407f402f801e00bc0d481950b66001c004812b00e900be017800f001201d405080f50fba0522017c153005d01d600780a3035206542d9800701ca028c00781a9032a047c03a40a3805e002405180f104f9028e4ad802f02a600bc00780f50e02028c201404182ca02bc5e780950081054e0788008808305440b68c53076500be007802f035206542d9858b00120104095c0a101c90106007802f035206540208075837e09f4640404182e201d4017819505fe0024055812d01a60574020817881cb03944154075823e00bc0c58195025a162c00780e500e902060aa80ab00ae020208fc009015604aa017c11f005e) (ReplayFast.packedGroup 6 0x1e0024002800b001a11cc00080df167a0062000c009001a11cc005800507ee136413e8011080217340008615000610142d1822d12c6107c3b2881700a1000e004800d000209f400a802d0041000600580050dd2039c26880011ffa1574001864f020d000e004800f002600b4006827d08e6001c001401380020014011800a80072bbc3e14001801e002400580050dd2039c268800d04fa11cc33c80071c12019c0018013002a00b40008aef070a1f0c09f802f04a604a40f98156802b002c11b80048027003c004800b000a1364006847307ee004c3e189050e5e01ec01640118012003413e84d9000a002c3748679102a0044001862706de080c3b28f6f010a01a2001c0050006002a008c3750009003600280c50017003c0048005001611cc00b8009001611cc00a841f0036136413e800d001e002400584d908e60fdc00d85f3000e4ecc0078009000a00441fb801b0be6001c0618931003d00460078009001611cc0028011002f01dc59e802d00310046004800b002a006c26c827d06de182400780090016136423983f7003617cc00393b300120054005827d09b200140a085a108e6107c39780c30eea08b43088011003a023424a40118012003c00583f7008a006a005c009000a002c59b84d88017003c004802507ee006c2f98007003e002400d801708021854012801507ee15140538009004e1ddc29f80050036005c200801507ee001c0088035001612ec17d8ae70d4e052c0558028804f00143ba8b76804b00140a0801101b6005e004800f07ee006c2f98007000a005c1ba801f842e153200bc009001e00541fb801b0be6151400380050b4205041ba8031042e344c008819905c625fc1f4801e802b003c00483f7003617cc0038025080a085c00a84010b46153200ac00f0012006c00b801507ee17cc003800500be136413e8d88804b005c06580048043003c004802507ed00560078009002e0fdc00d85f3000e001406180fb002a101410b802b004e0082015c009001e0fdc00d85f3000e00140a0854c804f002401c8145092e01aa012c5f3000e0452010c4010b46339200dc009006e100401383230042107c01280f5007611cc13e84d907ee09dc70987c30086117c019801a804300dc01380250041006e007802b233609e400d87f4804300ec00286f5019607bc010804f007a011c11084d1012d00de004800f004a00fc01d800504fa11cc0038041005a01243e18037026d0126577800e808300ec0028043062e040a01fc03b004a0024002811701fa01e4076810f0ded009e004800f0076009413e8473000e0014013840100920dbc01f86810eea010c3e18041044a437c3934041801e002423987c3071a1a9c0b5403f8012003c1fb827d08e6136413b845f008217ec2fe919b005600fa024c03b004a001405680208083003c00383a2807f1fd4019c00904fa11cc26c804d150d009e0708004804b00940138033008e001437a80570542042c09987b109a2035c6194033800a0a2c013802501a62ddc42b809918662b9c06b4027804a001400880da804b00141ba8025008e188c37a80570542042c09987b30f621344619819d20dd00963118011034a16f49a0865d0a7a1344088829f27a1005e00b80048047010c0524021800a013c03c80cc801b40dc20040058012008c003800d00420014173807708be19bc3808085184e00cc15186a70b221f3c0758131129e1d5c09281210db6057c09e88850e41008e00483f7000e003401082e7000a01dc22f866f004a0a8c16a400d8012001401d8021001a0b9c03b845f0cde00b42c5827706aa01541b28027083e00cc15882af0012003c1fb85f308e600041ce839f00461532019c00905aa0fda013c009001e00140108077005a0b9c01d83f706aa0034386853f1b82236c02a8365019202840278f290152048c05b808f071e4ce40b140218012003c002800d08e601dc016897d00331f0c1c68000801b009c00482e7000a01dc016882d06a90016004800f001a09f400283f709b2006401690ae800b002400284d900420034021845f0f7a00fc01980b5004a1c0409a837d0082050a01fc00904fa0272019c00502a20082017c0f901de04fc05f812700cd0086004800d08e61f0c0198019812a0012006c027000b002400c800d000a0b9c2ed80090802136413e89630012162c13b84d904fa11cc007919b0ede1dc40178115058e0e7c010402f801e00ac2fc85f7103600242008615010d0086004800f0056100407b837b1141003600482e709b2001413e801908e60034021845f08020dec12c802126c22282010c009001e0fdc2c580210746003c01585fb0bfa206a010c00f001211cc8cd82768033002400c802f001a001417385db001209f423982770b1613641fb803f0042107c116861b0c320f8c007802b0be6012445080f707e10126007839f058d00862dc80b51032013c0899093004100fe004800f07ee17cc2a2803f04ed00660048577001a02d4002827d08e60b9c26c80430032117c1e6836f07b20f5c40c8fc50c42145436381db009e0c42017c009001a001413e847305ce13642ed80bd083e0dbc00c802f0c361864004800f07ee09dc1f188a1215e00ac007827901ed00be00480bd045a107a00cc00905ce010c53f400d8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458784 : (runProg 6 (evenMask 217) (s2458784,get4 s2458784 0) p2458784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h84 h106 h112 h120 h122 h125 h128 h181
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2458784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3013 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z981 84),Z4057,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1576,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z313 71),(R Z3237 u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨(R Z549 u140 140),Z3824,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1349,(R u70 Z1941 70),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R Z2195 u171 171),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3069,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z1002 84),Z4076,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1613 u160 160),(R Z2404 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u120 (R u84 Z1207 84) 120),Z4165,(R u120 (R u84 Z1207 84) 120),(R u120 (R u84 Z1207 84) 120)⟩,Z1799,(R Z2566 u178 178)⟩,⟨⟨Z575,Z3907,Z575,Z575⟩,Z1379,(R u71 Z1997 71),Z2738⟩,⟨⟨(R u112 Z778 112),Z3985,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,Z2223,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u57 Z3106 57),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1051 u69 69),Z4095,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨(R Z471 u106 106),Z3388,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u121 Z1257 121),Z1837,(R Z2615 u179 179)⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R u84 Z1409 84),Z2064,(R Z2779 u56 56)⟩,⟨⟨Z863,Z4003,Z863,Z863⟩,Z1525,Z2258,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3180 u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),(R Z4114 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,(R Z1294 u154 154),Z1883,Z2649⟩,⟨⟨(R u70 Z673 70),Z3947,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u157 157),Z2121,Z2797⟩,⟨⟨(R Z919 u20 20),Z4022,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1550,Z2311,(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3027 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z985 84),Z4062,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1582,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3258 u125 125) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u121 Z2532 121)⟩,⟨⟨(R Z553 u140 140),Z3868,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1360,(R u70 Z1949 70),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2203,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3075 u188 188),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,Z1619,(R u112 Z2412 112)⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,(R u57 Z1225 57),(R Z1823 u164 164),Z2583⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,Z1387,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨Z792,Z3989,Z792,Z792⟩,Z1510,Z2231,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3116 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u112 Z2465 112)⟩,⟨⟨Z477,Z3425,Z477,Z477⟩,Z1263,Z1842,Z2623⟩,⟨⟨(R Z627 u69 69),Z3929,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u57 Z2074 57),(R u120 Z2783 120)⟩,⟨⟨(R u84 Z875 84),Z4009,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1532,(R u112 Z2268 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,(R Z4120 u106 106),Z1110,Z1110⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z513,Z3582,Z513,Z513⟩,(R Z1317 u122 122),Z1890,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1455,Z2135,Z2818⟩,⟨⟨(R u84 Z928 84),Z4027,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1562,(R Z2326 u125 125),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3037 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z990 84),(R Z4066 u106 106),(R u84 Z990 84),(R u84 Z990 84)⟩,Z1586,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3263 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1191,Z4152,Z1191,Z1191⟩,Z1783,Z2553⟩,⟨⟨Z559,Z3897,Z559,Z559⟩,Z1370,Z1958,Z2700⟩,⟨⟨Z739,Z3975,Z739,Z739⟩,Z1488,Z2213,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1630,(R u112 Z2416 112)⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,(R u57 Z1232 57),Z1827,(R Z2591 u122 122)⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,(R Z1400 u20 20),(R (R Z2035 u48 48) u56 56),Z2758⟩,⟨⟨(R u65 Z824 65),(R Z3993 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2238,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3123 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4104,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),(R u112 Z2472 112)⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,Z1274,Z1849,Z2640⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u57 Z2081 57),Z2787⟩,⟨⟨(R u84 Z882 84),Z4013,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1537,Z2277,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z522,Z3696,Z522,Z522⟩,(R Z1321 u122 122),(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z694 7),Z3955,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R Z2141 u170 170),Z2824⟩,⟨⟨Z935,Z4048,Z935,Z935⟩,Z1566,Z2334,Z2999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3041 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z998 84),Z4071,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1608 u160 160),Z2396⟩,⟨⟨(R u65 Z396 65),Z3277,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 Z1198 120),Z4157,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1794,(R Z2562 u178 178)⟩,⟨⟨Z566,Z3901,Z566,Z566⟩,Z1374,(R u71 Z1988 71),Z2716⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,Z1493,Z2219,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3100 u122 122) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4090,Z1041,Z1041⟩,(R Z1637 u128 128),Z2421⟩,⟨⟨Z453,Z3382,Z453,Z453⟩,(R u121 Z1249 121),Z1832,Z2600⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,Z1405,(R u112 Z2048 112),Z2762⟩,⟨⟨(R u65 Z837 65),Z3997,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,(R u112 Z2254 112),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3172,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z500,Z3489,Z500,Z500⟩,(R Z1290 u154 154),Z1869,Z2644⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1421 84),(R u121 Z2106 121),(R u120 Z2792 120)⟩,⟨⟨Z896,Z4018,Z896,Z896⟩,Z1544,(R Z2301 u173 173),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3221,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,(R Z1345 u155 155),(R u6 Z1924 6),(R u84 Z2682 84)⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2171,(R u120 Z2835 120)⟩,⟨⟨Z950,(R Z4052 u106 106),Z950,Z950⟩,Z1571,Z2339,(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3014 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z982 84),Z4058,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1578,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3254,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨(R Z550 u140 140),Z3825,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1353,(R u70 Z1944 70),Z2687⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),(R Z2196 u171 171),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3070,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z1003 84),Z4077,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1614,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z408 65),Z3320,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1216,Z4166,Z1216,Z1216⟩,Z1802,(R Z2567 u178 178)⟩,⟨⟨Z576,Z3908,Z576,Z576⟩,Z1381,(R u71 Z1999 71),Z2742⟩,⟨⟨(R u112 Z781 112),Z3986,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1500,Z2225,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u57 Z3110 57),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1053 u69 69),Z4096,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2434⟩,⟨⟨(R Z472 u106 106),Z3390,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1258 121),Z1838,(R Z2616 u179 179)⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R u84 Z1410 84),(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨(R Z868 u20 20),Z4004,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1526,Z2259,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3181 u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),(R Z4116 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,(R Z1295 u154 154),Z1884,Z2650⟩,⟨⟨(R u70 Z674 70),Z3948,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u157 157),Z2128,Z2804⟩,⟨⟨(R Z921 u20 20),Z4023,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1552,Z2313,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3028 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z986 84),Z4063,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1583,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3259 u125 125) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4148,Z1158,Z1158⟩,Z1777,Z2537⟩,⟨⟨Z554,Z3887,Z554,Z554⟩,Z1365,(R u70 Z1950 70),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2205,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3076 u188 188),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4081,Z1022,Z1022⟩,Z1621,(R u112 Z2413 112)⟩,⟨⟨Z425,Z3351,Z425,Z425⟩,(R u57 Z1226 57),(R Z1824 u164 164),Z2586⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,Z1388,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3990,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2232,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3117 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z4101,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),(R u112 Z2466 112)⟩,⟨⟨Z480,Z3427,Z480,Z480⟩,Z1269,Z1846,Z2632⟩,⟨⟨(R Z628 u69 69),Z3930,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R u57 Z2076 57),Z2784⟩,⟨⟨Z876,Z4010,Z876,Z876⟩,Z1533,Z2269,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1116 7),(R Z4121 u106 106),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,(R Z1318 u122 122),Z1892,Z2675⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,Z1456,(R Z2138 u170 170),Z2820⟩,⟨⟨(R u84 Z929 84),Z4029,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1563,(R Z2327 u125 125),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3038 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z992 84),Z4067,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1587,Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3265,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u120 Z1193 120),Z4153,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1784,Z2554⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,Z1371,(R u7 Z1965 7),Z2701⟩,⟨⟨(R Z761 u48 48),Z3976,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1490,Z2214,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4087,Z1035,Z1035⟩,Z1634,(R u112 Z2418 112)⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,(R u57 Z1234 57),Z1828,(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3916,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1402,(R u112 Z2042 112),Z2759⟩,⟨⟨(R u65 Z828 65),(R Z3994 u106 106),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2239,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3124 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,(R u112 Z2474 112)⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,Z1275,Z1850,Z2641⟩,⟨⟨(R u6 Z647 6),Z3936,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1418 84),(R u57 Z2083 57),Z2788⟩,⟨⟨(R u84 Z884 84),Z4014,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1538,(R Z2297 u173 173),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3210 u122 122) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u106 106),(R u57 Z2503 57)⟩,⟨⟨Z524,Z3725,Z524,Z524⟩,Z1322,(R Z1902 u69 69),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z695 7),Z3956,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,(R Z2142 u170 170),(R Z2829 u56 56)⟩,⟨⟨Z937,Z4049,Z937,Z937⟩,Z1567,Z2335,(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3050,Z35,Z35⟩,⟨(R u84 Z999 84),Z4072,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1609 u160 160),Z2398⟩,⟨⟨(R u65 Z399 65),(R (R Z3288 u48 48) u56 56),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u84 Z1200 84),Z4159,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1795,(R Z2563 u178 178)⟩,⟨⟨Z570,Z3902,Z570,Z570⟩,Z1375,(R u71 Z1991 71),Z2729⟩,⟨⟨(R u112 Z772 112),Z3980,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1494,Z2220,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3101 u122 122) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,(R Z4091 u106 106),Z1043,Z1043⟩,(R Z1638 u128 128),Z2422⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,(R u121 Z1251 121),Z1833,Z2601⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,(R u84 Z1406 84),(R u120 Z2049 120),Z2770⟩,⟨⟨Z840,Z3998,Z840,Z840⟩,Z1520,(R u112 Z2255 112),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3173,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R u112 Z2483 112)⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,(R Z1291 u154 154),(R Z1875 u5 5),Z2645⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1424,(R u121 Z2107 121),(R u120 Z2793 120)⟩,⟨⟨Z898,Z4019,Z898,Z898⟩,Z1545,(R Z2302 u173 173),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3232 u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,(R Z1346 u155 155),(R u70 Z1935 70),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R Z2191 u171 171),(R u120 Z2836 120)⟩,⟨⟨(R u84 Z978 84),Z4053,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1572,Z2346,(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3015 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z983 84),Z4060,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1579,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3256,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u121 Z2529 121)⟩,⟨⟨(R Z551 u140 140),Z3854,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1354,(R u70 Z1946 70),(R u84 Z2688 84)⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2198,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3073 u188 188),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4078,Z1004,Z1004⟩,Z1615,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z409 65),Z3321,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1220 57),Z4167,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1820 u164 164),Z2570⟩,⟨⟨Z577,Z3909,Z577,Z577⟩,Z1382,(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨(R u112 Z784 112),Z3987,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,Z2226,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u57 Z3111 57),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1057,Z4097,Z1057,Z1057⟩,(R u65 Z1675 65),(R u112 Z2462 112)⟩,⟨⟨(R Z473 u106 106),Z3422,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u121 Z1260 121),Z1839,(R Z2618 u179 179)⟩,⟨⟨Z622,Z3927,Z622,Z622⟩,Z1411,(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨(R u84 Z872 84),Z4005,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1528,(R u112 Z2266 112),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3183 u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),(R Z4117 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2488⟩,⟨⟨Z510,Z3545,Z510,Z510⟩,Z1296,Z1886,Z2655⟩,⟨⟨(R u70 Z676 70),Z3949,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u157 157),Z2130,Z2806⟩,⟨⟨(R u84 Z925 84),Z4025,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1553,(R Z2323 u125 125),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3029 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z988 84),Z4064,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1584,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3260 u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,Z1778,Z2541⟩,⟨⟨Z555,Z3895,Z555,Z555⟩,Z1368,(R u70 Z1951 70),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u71 Z732 71),Z3973,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2207,Z2846⟩⟩,⟨⟨⟨Z88,(R Z3077 u188 188),Z88,Z88⟩,⟨(R Z1027 u5 5),Z4083,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,(R u112 Z2414 112)⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,(R u57 Z1229 57),(R Z1825 u164 164),(R Z2588 u122 122)⟩,⟨⟨Z590,Z3913,Z590,Z590⟩,Z1391,Z2005,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3991,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,Z2233,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3118 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),(R Z4102 u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),(R u112 Z2468 112)⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,Z1271,Z1847,Z2638⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,(R u84 Z1415 84),(R u57 Z2078 57),Z2785⟩,⟨⟨Z878,Z4011,Z878,Z878⟩,Z1534,(R Z2273 u106 106),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),(R Z4122 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u106 106),(R u57 Z2497 57)⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,(R Z1319 u122 122),Z1895,Z2676⟩,⟨⟨Z686,Z3953,Z686,Z686⟩,Z1457,(R Z2139 u170 170),Z2821⟩,⟨⟨(R u84 Z931 84),Z4030,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1564,(R Z2328 u125 125),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3039 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z994 84),Z4068,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1590,Z2394⟩,⟨⟨(R u1 Z370 1),Z3268,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u84 Z1194 84),Z4155,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1786,Z2557⟩,⟨⟨Z562,Z3899,Z562,Z562⟩,Z1372,(R u7 Z1976 7),Z2703⟩,⟨⟨(R Z763 u48 48),Z3977,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1491,Z2217,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4088,Z1037,Z1037⟩,(R Z1635 u128 128),Z2419⟩,⟨⟨Z448,Z3375,Z448,Z448⟩,(R u57 Z1235 57),Z1829,(R Z2593 u122 122)⟩,⟨⟨Z607,(R Z3917 u106 106),Z607,Z607⟩,(R u84 Z1403 84),(R u120 Z2043 120),Z2760⟩,⟨⟨(R u65 Z830 65),Z3995,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2243,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,(R u112 Z2476 112)⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,Z1277,Z1851,Z2642⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u84 Z1419 84),(R u121 Z2102 121),(R u120 Z2790 120)⟩,⟨⟨(R u84 Z886 84),Z4016,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1541,(R Z2299 u173 173),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z525,Z3729,Z525,Z525⟩,Z1330,Z1905,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u7 Z697 7),(R Z3957 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,(R Z2143 u170 170),(R u120 Z2833 120)⟩,⟨⟨Z939,Z4050,Z939,Z939⟩,Z1569,Z2336,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z1000 84),Z4074,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1610 u160 160),Z2399⟩,⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4160,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,Z1797,(R Z2564 u178 178)⟩,⟨⟨Z572,Z3903,Z572,Z572⟩,Z1376,(R u71 Z1993 71),Z2730⟩,⟨⟨(R u112 Z775 112),Z3983,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1496,Z2221,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3102 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z4092,Z1045,Z1045⟩,(R Z1639 u128 128),Z2424⟩,⟨⟨Z468,Z3385,Z468,Z468⟩,(R u121 Z1252 121),Z1834,Z2604⟩,⟨⟨Z613,Z3921,Z613,Z613⟩,Z1407,(R u120 (R u112 Z2051 112) 120),Z2771⟩,⟨⟨Z845,Z4001,Z845,Z845⟩,Z1522,(R u112 Z2256 112),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3174,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z503,Z3498,Z503,Z503⟩,(R Z1292 u154 154),Z1880,Z2646⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u121 Z2109 121),(R u120 Z2794 120)⟩,⟨⟨Z913,Z4020,Z913,Z913⟩,Z1547,Z2304,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3233 u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4133,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,(R u121 Z2522 121)⟩,⟨⟨Z534,Z3817,Z534,Z534⟩,(R Z1347 u155 155),(R u70 Z1938 70),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R Z2193 u171 171),(R u120 Z2837 120)⟩,⟨⟨(R u84 Z979 84),Z4054,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1573,Z2348,(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3026 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z984 84),Z4061,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1581,Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3257,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u121 Z2531 121)⟩,⟨⟨(R Z552 u140 140),Z3866,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1359,(R u70 Z1947 70),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2201,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3074 u188 188),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,(R Z4079 u106 106),Z1013,Z1013⟩,Z1616,(R u112 Z2411 112)⟩,⟨⟨Z417,Z3325,Z417,Z417⟩,(R u57 Z1223 57),(R Z1821 u164 164),Z2571⟩,⟨⟨Z578,Z3910,Z578,Z578⟩,Z1385,(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨Z786,Z3988,Z786,Z786⟩,Z1509,Z2227,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z189,(R u57 Z3112 57),Z189,Z189⟩,⟨(R u6 Z1063 6),Z4099,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u112 Z2463 112)⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,(R u121 Z1261 121),Z1840,(R Z2620 u179 179)⟩,⟨⟨Z625,Z3928,Z625,Z625⟩,(R u84 Z1412 84),(R u57 Z2072 57),(R u120 Z2782 120)⟩,⟨⟨(R u84 Z873 84),Z4006,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1531,(R u112 Z2267 112),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3204,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,(R Z4118 u106 106),Z1105,Z1105⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z512,Z3581,Z512,Z512⟩,Z1312,Z1889,Z2661⟩,⟨⟨(R u70 Z677 70),Z3950,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u157 157),Z2132,Z2817⟩,⟨⟨(R u84 Z926 84),Z4026,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1561,(R Z2325 u125 125),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3036 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z989 84),Z4065,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1585,(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3261 u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1186 u20 20) u56 56),Z4151,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1780,Z2545⟩,⟨⟨Z558,Z3896,Z558,Z558⟩,Z1369,Z1952,(R u84 Z2693 84)⟩,⟨⟨Z735,Z3974,Z735,Z735⟩,Z1487,Z2211,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3078 u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4084,Z1032,Z1032⟩,Z1627,(R u112 Z2415 112)⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,(R u57 Z1231 57),Z1826,(R Z2589 u122 122)⟩,⟨⟨Z596,Z3914,Z596,Z596⟩,Z1394,Z2011,Z2753⟩,⟨⟨(R u65 Z821 65),Z3992,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2237,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3122 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1076 6),Z4103,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),(R u112 Z2470 112)⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,Z1272,Z1848,Z2639⟩,⟨⟨(R u6 Z641 6),Z3934,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u84 Z1416 84),(R u57 Z2080 57),Z2786⟩,⟨⟨Z880,Z4012,Z880,Z880⟩,Z1535,Z2276,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z4123,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1743 u106 106),(R u57 Z2499 57)⟩,⟨⟨Z521,Z3690,Z521,Z521⟩,(R Z1320 u122 122),(R Z1900 u69 69),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z691 7),Z3954,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,(R Z2140 u170 170),Z2823⟩,⟨⟨(R u84 Z933 84),Z4031,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1565,Z2329,(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z3040 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z995 84),Z4070,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1591,Z2395⟩,⟨⟨(R u1 Z379 1),Z3271,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4156,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1789,Z2560⟩,⟨⟨Z564,Z3900,Z564,Z564⟩,Z1373,(R u7 Z1978 7),Z2707⟩,⟨⟨(R u112 Z769 112),Z3978,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,Z2218,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,(R Z1636 u128 128),Z2420⟩,⟨⟨Z450,Z3380,Z450,Z450⟩,(R u121 Z1246 121),Z1830,Z2594⟩,⟨⟨Z609,(R Z3918 u106 106),Z609,Z609⟩,Z1404,(R u120 (R u112 Z2045 112) 120),Z2761⟩,⟨⟨(R u65 Z832 65),Z3996,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,(R Z2245 u48 48),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3169,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,(R u112 Z2479 112)⟩,⟨⟨Z496,Z3488,Z496,Z496⟩,Z1283,Z1860,Z2643⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u121 Z2104 121),(R u120 Z2791 120)⟩,⟨⟨Z889,Z4017,Z889,Z889⟩,Z1543,(R Z2300 u173 173),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3219,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨Z526,Z3749,Z526,Z526⟩,(R Z1344 u155 155),(R u6 Z1918 6),Z2681⟩,⟨⟨(R u7 Z703 7),(R Z3958 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2170,(R u120 Z2834 120)⟩,⟨⟨Z942,Z4051,Z942,Z942⟩,Z1570,Z2337,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3058,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z1001 84),Z4075,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1612 u160 160),Z2401⟩,⟨⟨(R u65 Z403 65),Z3318,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u120 Z1204 120),Z4161,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1798,(R Z2565 u178 178)⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,Z1378,(R u71 Z1994 71),Z2736⟩,⟨⟨Z777,Z3984,Z777,Z777⟩,Z1497,Z2222,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3104 u122 122) u128 128),Z141,Z141⟩,⟨Z1048,Z4093,Z1048,Z1048⟩,Z1640,Z2425⟩,⟨⟨(R Z469 u106 106),Z3386,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1255 121),Z1836,Z2607⟩,⟨⟨Z616,Z3922,Z616,Z616⟩,Z1408,(R u120 (R u112 Z2054 112) 120),(R Z2776 u56 56)⟩,⟨⟨Z854,Z4002,Z854,Z854⟩,Z1523,Z2257,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3179 u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),(R Z4113 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,(R Z1293 u154 154),Z1881,Z2647⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,(R Z2112 u106 106),Z2796⟩,⟨⟨Z916,(R Z4021 u106 106),Z916,Z916⟩,Z1549,Z2306,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3234 u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4134,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,(R u121 Z2523 121)⟩,⟨⟨Z540,Z3823,Z540,Z540⟩,(R Z1348 u155 155),(R u70 Z1940 70),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R Z2194 u171 171),(R u120 Z2838 120)⟩,⟨⟨(R u84 Z980 84),Z4056,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1575,(R Z2353 u48 48),(R u57 Z3012 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458784 ok2458784)
