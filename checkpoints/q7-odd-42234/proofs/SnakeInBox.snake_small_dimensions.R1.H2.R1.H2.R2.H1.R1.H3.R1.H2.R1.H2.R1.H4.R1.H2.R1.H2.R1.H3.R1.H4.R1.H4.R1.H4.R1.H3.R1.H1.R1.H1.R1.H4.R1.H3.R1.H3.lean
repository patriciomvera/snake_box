import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16643981329) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 1679437) (lf 8389533741)) (node (node (lf 401425) (lf 117660227125306) (lf 401425) (lf 401425)) (lf 104465954168982) (lf 118761685827734) (lf 16712016089)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956087) (lf 1826911) (lf 3326221)) (node (lf 11476983971) (lf 47833655337027) (lf 495453140528414758) (lf 15436128358))) (node (node (node (lf 303109) (lf 128653061865496) (lf 303109) (lf 303109)) (lf 7449600047) (lf 14027448519) (lf 132507192090855)) (node (node (lf 1946361877) (lf 128655746220096) (lf 1946361877) (lf 1946361877)) (lf 106115288719529) (lf 6510288921) (lf 8389369917)) (node (lf 981871590655615122) (lf 105015911309471) (lf 140202833862871) (lf 3350935)) (node (lf 30239321546787) (lf 127008023044291) (lf 66528037642343) (lf 1474567))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 4501284809600976371738) (lf 4501419935184131276826) (lf 8523849841)) (node (lf 6375858207) (lf 106115557171377) (lf 123710025212113) (lf 3252619)) (node (lf 127005875364007) (lf 128107132035271) (lf 132506789404873) (lf 15435874311))) (node (node (node (lf 1679517) (lf 16912908412) (lf 1679517) (lf 1679517)) (lf 11289668611578869858322) (lf 6241804357) (lf 1007715)) (node (node (lf 3246879176145877778452) (lf 125359358771296) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103916399665309) (lf 6241869853) (lf 8121098305)) (node (lf 53330676293657) (lf 1613893) (lf 6778806307) (lf 12214902838)) (node (lf 8560118009301034123428) (lf 58829979607107) (lf 7181262891) (lf 12214255633)))) (node (node (node (node (lf 1335429) (lf 17046683665) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 13758980293) (lf 1957999)) (node (node (lf 1450129) (lf 126456320278586) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 6510288983) (lf 8389615723)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 69823216705583) (lf 69825498701911) (lf 3293455)) (node (lf 55528357437477) (lf 56630687899719) (lf 131407143297191) (lf 16107217008))) (node (node (node (lf 1351813) (lf 139648178307096) (lf 1351813) (lf 1351813)) (lf 16040468655) (lf 14966972619) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297241) (lf 66526426767385) (lf 8523735135)) (node (lf 10805813403) (lf 140200551833775) (lf 122610245099727) (lf 3195211)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 66528037642341) (lf 12483354682))) (node (node (node (lf 7379382255801213173892) (lf 12215287862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 104466222637226) (lf 121510733373595) (lf 8523817057)) (node (lf 12819112095) (lf 7121298999747529801888) (lf 123709890961617) (lf 1089543)) (node (lf 8486322024707295297670) (lf 128107668906181) (lf 136905372803301) (lf 16107044871))) (node (node (node (lf 385041) (lf 117659958689846) (lf 385041) (lf 385041)) (lf 846777897163456660) (lf 48384015106068) (lf 811059)) (node (node (lf 84122774184073) (lf 136354475212896) (lf 84122774184073) (lf 84122774184073)) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 123708011454623) (lf 5167980613) (lf 7181459523) (lf 12885991488)) (node (lf 58827831894059) (lf 113813212455107) (lf 15973834922) (lf 13422362641)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 14832738501) (lf 69826438324327)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 66524279136297) (lf 53332287348809) (lf 8523833435)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405471) (lf 69825364451407) (lf 3244315)) (node (lf 99517413499043) (lf 98531217821735768159698950) (lf 127558852591782) (lf 16912523388))) (node (node (node (lf 188423) (lf 105564391079976) (lf 188423) (lf 188423)) (lf 12819226791) (lf 16040845519) (lf 140203907735727)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 119311441666201) (lf 140203773386943)) (node (lf 10805813397) (lf 9371810785588483047582) (lf 140202699612319) (lf 3211601)) (node (lf 100616656707747) (lf 3837319128084159971396) (lf 57731139051561) (lf 14362001415))) (node (node (node (lf 630801) (lf 14362771542) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 745555) (lf 132507192074417)) (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 104466155389082) (lf 122060556427418) (lf 8523620417)) (node (lf 14966579355) (lf 869299194036617376) (lf 8302034753247350751392) (lf 1089553)) (node (lf 3837174995301750325284) (lf 7969930299079227113608) (lf 136905372803273) (lf 16912449543))) (node (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 279253966913945638) (lf 423386749323591750) (lf 2040037)) (node (node (lf 101715631349911) (lf 128658162139236) (lf 101715631349911) (lf 101715631349911)) (lf 139101174472861) (lf 139103053766861) (lf 3260675)) (node (lf 7084274890716363292816) (lf 125907840311491) (lf 6778560549) (lf 14362386518)) (node (lf 102815948431523) (lf 129206375243971) (lf 7584178277) (lf 15033573472)))) (node (node (node (node (lf 873787397950718084) (lf 119856968712216) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 7449747535) (lf 69826438324271)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 48934106505241) (lf 8255135803)) (node (lf 102815008776339) (lf 140200686117047) (lf 123710025195727) (lf 3178801)) (node (lf 8412490009117514285188) (lf 118211393167559) (lf 62129454243941) (lf 1105937))) (node (node (node (lf 1237127) (lf 123156577386536) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 114912858317001) (lf 140203773485263)) (node (node (lf 47830836387863) (lf 136352864600136) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 1117012018962432152) (lf 140203706269886)) (node (lf 8117414157133615939732) (lf 106115691421873) (lf 9371954918371161129118) (lf 3342701)) (node (lf 127005875314855) (lf 3837319128084159954952) (lf 132506789404901) (lf 15033171975))) (node (node (node (lf 1286277) (lf 15436513382) (lf 1286277) (lf 1286277)) (lf 3691405347) (lf 5839151171) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 131956025983066) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187757) (lf 6510321755) (lf 8389533793)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 1013430876934635680) (lf 11275378728)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 9150666052579048063176) (lf 10201735192))) (node (node (node (lf 1695903) (lf 138550679928886) (lf 1695903) (lf 1695903)) (lf 279253416822489110) (lf 122610110881943) (lf 1876149)) (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9298023808193998979228) (lf 1135030266232520908) (lf 3178761)) (node (lf 3422855203) (lf 1026930679425286276) (lf 127558718357668) (lf 15033475168)) (node (lf 129204361715875) (lf 129207314800843) (lf 7181475885) (lf 15704342545))))) (node (node (node (node (node (lf 548899) (lf 16644186232) (lf 548899) (lf 548899)) (lf 1053944579064430763) (lf 630859) (lf 8389435469)) (node (node (lf 663569) (lf 119859250413626) (lf 663569) (lf 663569)) (lf 101167352037526) (lf 999917878962077846) (lf 16712016057)) (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576148527) (lf 53332690034775) (lf 3162383)) (node (lf 93469629776035) (lf 56629748359235) (lf 468430992672604198) (lf 15704342533))) (node (node (node (lf 565253) (lf 131951596797976) (lf 565253) (lf 565253)) (lf 11879702699) (lf 14966989007) (lf 140203907735787)) (node (node (lf 10182728842672787832836) (lf 131954281152576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115288719513) (lf 8120901705) (lf 16980353213)) (node (lf 1946378261) (lf 140200551866551) (lf 123710025162911) (lf 3162439)) (node (lf 56627600613411) (lf 127008023109831) (lf 66527500755017) (lf 1474695))) (node (node (node (lf 79791760533807327459983364) (lf 136350717116456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849709) (lf 132505178579145) (lf 9372026984762366017710)) (node (node (lf 87421443301523) (lf 125358687682646) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559963) (lf 4501428942383386017818) (lf 8523849825)) (node (lf 3468267126628559306774) (lf 106115557171361) (lf 123710025212065) (lf 3187075)) (node (lf 6715398561535624495238) (lf 128107668906183) (lf 132506789404841) (lf 15436144742))) (node (node (node (lf 1679533) (lf 17047126142) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 6241804309) (lf 1007699)) (node (node (lf 3246879176145877778440) (lf 126458870415456) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 139100906021045) (lf 8389402717) (lf 8120967233)) (node (lf 87046201075363972919820304) (lf 4899512387) (lf 7181492323) (lf 12482723845)) (node (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 4501501008774590709802) (lf 12215001142)))) (node (node (node (node (lf 1597573) (lf 17046839422) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 14832738507) (lf 62129856929895)) (node (node (lf 1712273) (lf 128655343566906) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 5973401673) (lf 8389615707)) (node (node (lf 50031738707987) (lf 139653681234026) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705567) (lf 52232909938767) (lf 3326223)) (node (lf 10773096719422698307588) (lf 56630687883331) (lf 130857454854342) (lf 16643981317))) (node (node (node (lf 1613957) (lf 12080971816) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 16040714443) (lf 132507192058063)) (node (node (lf 702645114753925252) (lf 117661166649416) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115288703145) (lf 123709622509769) (lf 8523735103)) (node (lf 10537361557) (lf 140200551833759) (lf 140202699612375) (lf 3244363)) (node (lf 56628540137507) (lf 1646665) (lf 62129454227497) (lf 12886007872))) (node (node (node (lf 7379454313395251101828) (lf 12483723322) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 118208171548823) (lf 136353804124246) (lf 118208171548823) (lf 118208171548823)) (lf 104466222637210) (lf 122610245001371) (lf 8523817025)) (node (lf 14966595743) (lf 869299194305118384) (lf 123709890961569) (lf 1106053)) (node (lf 1384489) (lf 128106595131529) (lf 132506789388489) (lf 16107233392))) (node (node (node (lf 647185) (lf 119858981978166) (lf 647185) (lf 647185)) (lf 1499191) (lf 50583441014804) (lf 679987)) (node (node (lf 101715094462613) (lf 138553498501216) (lf 101715094462613) (lf 101715094462613)) (lf 106115557138589) (lf 123709890977997) (lf 3195139)) (node (lf 106113677893785) (lf 6778593349) (lf 7181459491) (lf 13422362629)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 130857655943338) (lf 14362001425)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 990906280989769924) (lf 61030076833871)) (node (node (lf 3422724115) (lf 139650460008506) (lf 3422724115) (lf 3422724115)) (lf 66524279136281) (lf 66526963769431) (lf 8523833403)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117051) (lf 69825364451359) (lf 3277089)) (node (lf 125906229436579) (lf 113812943986883) (lf 1071984270166769830) (lf 17046683653))) (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 16040452263) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184553) (lf 136904298930377) (lf 17114710238)) (node (lf 14832378013) (lf 9371806279240076607646) (lf 140202699579599) (lf 3342673)) (node (lf 127004935774371) (lf 3246987285079943315464) (lf 66528037642313) (lf 14362402902))) (node (node (node (lf 237573) (lf 14631207002) (lf 237573) (lf 237573)) (lf 7084346957107568115856) (lf 680003) (lf 132507191877809)) (node (node (lf 118209782145171) (lf 125358956118106) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 120960977551514) (lf 8389599345)) (node (lf 12819095703) (lf 869298094524989600) (lf 1013431976714764448) (lf 1187973)) (node (lf 3837174991453258285064) (lf 8560226109437932765320) (lf 136905372803241) (lf 16912539772))) (node (node (node (lf 1433735) (lf 128655075131446) (lf 1433735) (lf 1433735)) (lf 279253966913945622) (lf 423386749323591702) (lf 2039989)) (node (node (lf 119307817394327) (lf 131956697071716) (lf 119307817394327) (lf 119307817394327)) (lf 7084401006900703232156) (lf 139103053766813) (lf 3285391)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 468429893160960036) (lf 14630469637)) (node (lf 129204227498147) (lf 129207314784459) (lf 8389533803) (lf 15301640209)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 7449731143) (lf 69826438291535)) (node (node (lf 84672462880915) (lf 123158187999296) (lf 84672462880915) (lf 84672462880915)) (lf 106115288719541) (lf 66526426882073) (lf 2072701)) (node (lf 120409073901723) (lf 140200686117039) (lf 140202833862875) (lf 3260721)) (node (lf 8412526037914533249156) (lf 127007486189767) (lf 66527500755045) (lf 10201653272))) (node (node (node (lf 1368199) (lf 125355600674856) (lf 1368199) (lf 1368199)) (lf 35737416605737) (lf 123709085573321) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 138551887888456) (lf 47832447000599) (lf 47832447000599)) (lf 34638576115755) (lf 1794139) (lf 140203706269886)) (node (lf 1302559) (lf 106115691421857) (lf 9371954918370892693662) (lf 3285391)) (node (lf 100617059360931) (lf 119310502125765) (lf 136904835916005) (lf 15033491552))) (node (node (node (lf 1417349) (lf 15704948842) (lf 1417349) (lf 1417349)) (lf 3691405331) (lf 5839151123) (lf 132507124760752)) (node (node (lf 7896026205551422750854) (lf 136354072559706) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187741) (lf 68725987057755) (lf 8389533761)) (node (lf 1318945) (lf 13624713411) (lf 6913040483) (lf 1474565)) (node (lf 128104447402149) (lf 1663051) (lf 9150666052579048063144) (lf 11274616849))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 105015777091735) (lf 122609976533143) (lf 138555109966004)) (node (node (lf 7969714099905612644488) (lf 128658296356966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 1135030266232520860) (lf 3178765)) (node (lf 2886000675) (lf 1026932878448541828) (lf 1892455) (lf 15301640197)) (node (lf 129205167055019) (lf 129207314768067) (lf 8389484621) (lf 15704662122))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 6241787981) (lf 8389435437)) (node (node (lf 1187977) (lf 123157785346106) (lf 1187977) (lf 1187977)) (lf 855785096552431766) (lf 122060220711062) (lf 136904768684216)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 34638576148511) (lf 53332690034767) (lf 3211535)) (node (lf 1351717) (lf 47834058006599) (lf 495453140528185382) (lf 15704563818))) (node (node (node (lf 1122437) (lf 136349643374616) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 16040730831) (lf 132507192090831)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184567) (lf 5973286937) (lf 16980345020)) (node (lf 6241394717) (lf 140200551866543) (lf 140202833862863) (lf 3227975)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 66527500754985) (lf 12214255623))) (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 103916399583387) (lf 122610379350219) (lf 8523849793)) (node (lf 10805829787) (lf 106115557105825) (lf 123710025179297) (lf 3219847)) (node (lf 8486285992611741450374) (lf 128106595147913) (lf 136904835915977) (lf 15704342535))) (node (node (node (lf 918828892453732484) (lf 102266795671606) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685058197) (lf 50583441129540) (lf 1007667)) (node (node (lf 3246879176145877762056) (lf 128657893703776) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 139100906021037) (lf 6510321693) (lf 7584096321)) (node (lf 106113677910169) (lf 55530236715075) (lf 6913024067) (lf 12483338298)) (node (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 131407411765419) (lf 12482723857)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 14027432133) (lf 69826572574823)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 66524816023607) (lf 8120901719) (lf 8389615675)) (node (node (lf 10404224882845128286226) (lf 136355548954736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691405495) (lf 69825364451415) (lf 3178773)) (node (lf 95119098552483) (lf 56630687948871) (lf 130857454854310) (lf 16644087928))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 14966972615) (lf 132507192058031)) (node (node (lf 810733704834072708) (lf 119860189937736) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115288703129) (lf 136904298930391) (lf 8523604031)) (node (lf 12684861595) (lf 7084410014100092207262) (lf 122610245099679) (lf 3342667)) (node (lf 56628540203047) (lf 48933703852103) (lf 66527500738633) (lf 13422362631))) (node (node (node (lf 237585) (lf 12886376512) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844155546) (lf 122060556427466) (lf 8523751521)) (node (lf 10671579287) (lf 869299194305118368) (lf 123709890896033) (lf 139269)) (node (lf 31338833174565) (lf 128107668971721) (lf 132506789388457) (lf 16643981319))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 30239992635415) (lf 1761367) (lf 67076786634802)) (node (node (lf 119307280507029) (lf 139653010145376) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472885) (lf 139103322218715) (lf 3219847)) (node (lf 123708011454621) (lf 6778626117) (lf 1876069) (lf 13422862408)) (node (lf 102816082665643) (lf 129206509478091) (lf 15772237994) (lf 14630920282)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 846773498580123812) (lf 1695823) (lf 61030076833839)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 66524816023593) (lf 53332287348761) (lf 8255266907)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372719) (lf 69825364418591) (lf 3178789)) (node (lf 99517413531813) (lf 118210990497987) (lf 130857387475110) (lf 17046741118))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 16040583343) (lf 1712209) (lf 131407411994831)) (node (node (lf 47830433718291) (lf 128656283091016) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184537) (lf 123709622395033) (lf 17114710206)) (node (lf 14832345237) (lf 1581121) (lf 140202699579551) (lf 3342685)) (node (lf 100617059377319) (lf 3837319124235667931144) (lf 66528037642281) (lf 14630469639))) (node (node (node (lf 368645) (lf 15033860192) (lf 368645) (lf 368645)) (lf 8855234388183685070992) (lf 679955) (lf 132507124957392)) (node (node (lf 118209782210711) (lf 126458467762266) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 122060489179290) (lf 8389599329)) (node (lf 14966579351) (lf 5570650179) (lf 1013431976714698912) (lf 10201636888)) (node (lf 3837174995301750325256) (lf 8560262138234951729288) (lf 132506789159081) (lf 17046683655))) (node (node (node (lf 1695879) (lf 131953610063926) (lf 1695879) (lf 1695879)) (lf 252231819058266134) (lf 396364601467912214) (lf 2072805)) (node (node (lf 88520954912905) (lf 136354743648356) (lf 88520954912905) (lf 88520954912905)) (lf 9298023808194401632412) (lf 139103322218701) (lf 3326211)) (node (lf 8265006124671624773776) (lf 918844288368394372) (lf 15638241477) (lf 14630821978)) (node (lf 129205167038635) (lf 120410416439491) (lf 8389484645) (lf 15302008932)))) (node (node (node (node (lf 73733) (lf 125354526933016) (lf 73733) (lf 73733)) (lf 4228243495) (lf 7449862223) (lf 69826438291503)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 6510288969) (lf 1024123)) (node (lf 120409073868947) (lf 140200686117023) (lf 123710025195679) (lf 3162419)) (node (lf 8412526040113757855876) (lf 127008023060679) (lf 57731273498697) (lf 11274616839))) (node (node (node (lf 1630343) (lf 126455112319016) (lf 1630343) (lf 1630343)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 140203773452495)) (node (node (lf 30238650327059) (lf 139651399532616) (lf 30238650327059) (lf 30238650327059)) (lf 34638576115739) (lf 4501428942933745877018) (lf 140203706269886)) (node (lf 4228112407) (lf 106115691389089) (lf 9371950412022486253726) (lf 3309935)) (node (lf 127005338427555) (lf 128106595147973) (lf 128108608659657) (lf 15301640199))) (node (node (node (lf 1679493) (lf 16107602032) (lf 1679493) (lf 1679493)) (lf 3959840803) (lf 6107586627) (lf 1085498367650955440)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 6241869901) (lf 8389402689)) (node (lf 35736342749209) (lf 13624729795) (lf 7181475939) (lf 1474693)) (node (lf 128105521160359) (lf 58829979623499) (lf 9150634525732254580904) (lf 1474577))) (node (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642742935) (lf 122060287959238) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356244535) (lf 1135028616763637916) (lf 3195149)) (node (lf 11208532131) (lf 1026932878649892996) (lf 56631493189671) (lf 15301910628)) (node (lf 129205167022243) (lf 981897982156300482) (lf 8389484589) (lf 16107044881))))) (node (node (node (node (node (lf 1204357) (lf 16912621692) (lf 1204357) (lf 1204357)) (lf 368677) (lf 14027432139) (lf 13429788193594112835628)) (node (node (lf 1319057) (lf 125356808634426) (lf 1319057) (lf 1319057)) (lf 104465886920854) (lf 1777753) (lf 8523849851)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705591) (lf 53332690034719) (lf 3244303)) (node (lf 55528088969251) (lf 56630151028807) (lf 131407277777063) (lf 16107044869))) (node (node (node (lf 1220741) (lf 138548666662936) (lf 1220741) (lf 1220741)) (lf 12819243183) (lf 13893198023) (lf 132507192090799)) (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 8120901657) (lf 2089087)) (node (lf 6241361941) (lf 140200551866527) (lf 140202833862815) (lf 3162443)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 57731273269289) (lf 12214919222))) (node (node (node (lf 6198790635083801870468) (lf 139649252048936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 118207768879251) (lf 128657222615126) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 122610379350171) (lf 8523817073)) (node (lf 10805829783) (lf 106115288670369) (lf 123710025113761) (lf 1105925)) (node (lf 8486322024707362447494) (lf 128107132035269) (lf 128108608430249) (lf 15704580202))) (node (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 12148056213) (lf 50583441129492) (lf 811091)) (node (node (lf 88520954929301) (lf 131956428636256) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 8389369885) (lf 3162371)) (node (lf 123705863954585) (lf 6778560579) (lf 6913024035) (lf 12885426181)) (node (lf 8560118009301034107016) (lf 12175328519692063703115) (lf 15973834954) (lf 12885426193)))) (node (node (node (node (lf 1335431) (lf 12080840728) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 14832771277) (lf 62129856897071)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 31339772715033) (lf 5973401625) (lf 8523833451)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405487) (lf 52232909938719) (lf 3277077)) (node (lf 99517145063587) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 16912449541))) (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 16040452267) (lf 16040714439) (lf 140203907735759)) (node (node (lf 810733705035423876) (lf 123158724870216) (lf 810733705035423876) (lf 810733705035423876)) (lf 136901614280857) (lf 123709622509721) (lf 572024230268092478)) (node (lf 14832345243) (lf 9371810785588751483038) (lf 140202699612367) (lf 3178833)) (node (lf 96218610196643) (lf 44535120453641) (lf 66527500738601) (lf 13422878792))) (node (node (node (lf 368657) (lf 13423247432) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 712787) (lf 132507192074449)) (node (node (lf 100615985488019) (lf 139652339056726) (lf 100615985488019) (lf 100615985488019)) (lf 103366643761306) (lf 999920078253801626) (lf 8523751489)) (node (lf 12819095707) (lf 869299194305052832) (lf 1013431976714764496) (lf 1187845)) (node (lf 22542605918217) (lf 8560262142083443769540) (lf 128108474212521) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 125356540198966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307581975) (lf 47834326425623) (lf 2072825)) (node (node (lf 88520954929289) (lf 126459138850916) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472877) (lf 123709890977949) (lf 3227907)) (node (lf 123708011454617) (lf 112713432342723) (lf 6778806341) (lf 14362001413)) (node (lf 129204361732267) (lf 120410282221763) (lf 130857655943338) (lf 15033171985)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 5436465223) (lf 69826438324303)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 66524816023577) (lf 66526426882121) (lf 8255266875)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 106115691372703) (lf 123710025195735) (lf 3195179)) (node (lf 125906229469349) (lf 127007083520195) (lf 1908841) (lf 139271))) (node (node (node (lf 1122439) (lf 119858042454056) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 101553901350691461298487312) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 131954818023496) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405299277976) (lf 136903761928345) (lf 17114579134)) (node (lf 14832607389) (lf 106115691421881) (lf 8265145767599913156766) (lf 3318163)) (node (lf 127005338443943) (lf 3837319128084159971336) (lf 66527500509225) (lf 14630838362))) (node (node (node (lf 9887797121271134814212) (lf 15302295652) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959873587) (lf 6107619411) (lf 132507124957360)) (node (node (lf 6715326495144419672198) (lf 128657491050586) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557187765) (lf 1810525) (lf 8389599297)) (node (lf 14966841503) (lf 3615931174303144902723) (lf 1013431976446263456) (lf 11274616837)) (node (lf 3837174995301750308872) (lf 8560262142083443769480) (lf 136904835670185) (lf 17046757502))) (node (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (lf 279253966913847318) (lf 423386749323493398) (lf 2072757)) (node (node (lf 119307817394325) (lf 138553766936676) (lf 119307817394325) (lf 119307817394325)) (lf 9298010295745849426076) (lf 139103322218653) (lf 3350935)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 128108474179749) (lf 15033171973)) (node (lf 102816082649251) (lf 129206509461699) (lf 7181475917) (lf 15435874321)))) (node (node (node (node (lf 172037) (lf 126454038577176) (lf 172037) (lf 172037)) (lf 7449468967) (lf 14027448523) (lf 110621361578709332567638062)) (node (node (lf 1677893651) (lf 126456722931776) (lf 1677893651) (lf 1677893651)) (lf 101717107974297) (lf 8120967257) (lf 1024093)) (node (lf 837756402579759250) (lf 105015911309487) (lf 123710025162959) (lf 3195187)) (node (lf 1368103) (lf 127007486173379) (lf 57731273498665) (lf 11275395112))) (node (node (node (lf 1122313) (lf 128654135607336) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 4501284810151336230938) (lf 4501428942933745811482) (lf 8523849849)) (node (lf 6375596055) (lf 106115691323553) (lf 1843297) (lf 3342703)) (node (lf 127005875298467) (lf 119311039013063) (lf 136905372803303) (lf 15301927012))) (node (node (node (lf 1417373) (lf 16644472952) (lf 1417373) (lf 1417373)) (lf 3959840787) (lf 6107586579) (lf 132506722107568)) (node (node (lf 31338296188951) (lf 139652607492186) (lf 31338296188951) (lf 31338296188951)) (lf 103916399665325) (lf 8389369947) (lf 8121098337)) (node (lf 35736342732825) (lf 111063963566275) (lf 6778806339) (lf 12214255621)) (node (lf 6789194545579406164104) (lf 58829979639883) (lf 1925227) (lf 1474705))) (node (node (node (lf 139273) (lf 109963645616186) (lf 139273) (lf 139273)) (lf 104465954168998) (lf 122060287959190) (lf 8121032761)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738356244511) (lf 1135030266232406172) (lf 3244301)) (node (lf 11476967587) (lf 1630279) (lf 495453140528414790) (lf 15435874309)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 8389533797) (lf 16107315312))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c251cc66b04e928de2868a3588ae11c2375c6eb000928ce0fd82c89463011407c4a2f83020b22516c1ab0ace1602515c1fd059128a60a2812902e52896512857e944f094432b4a258cce11d2511c4470cb928862218658943f111c32f4a1d845617a2391c7430e45286e0dc827e943306fc14344f78176126423a44f589ea13dc03242f380c2018c1794a178b36160a50ac31701920a024d6c03b1359284e31883250d69091e1238a118c62197224ec49d08a22762507c32b0d6d2836113865a94170cac504c5350d6d281e3e7807c940b156c2ae88fa8e071d0c38149eb86b60ffa4f3c50308e1276e1918286901707f42f648038c4219623fac3fb0bcd1bee37d89e710051bee37d87f48fff0dfc40347f58fea27ac40547fb8ac618444a647f58fea1ffc4ed87fa940702c42424a0186d60ec24ffc0150742035c24249d58c661aca403c9d50bcd1fd637d88070bfe1fd2306c2b1069116662cc860c93fb128c232426f84de1612383c70700dd27ee1c484748ad715ac33649f98176278235dc62906321aea4fbc45713b927d62ad89a693e719242f349f18ac615fa4b3c96700dd27be06682a3020127b6227898093d71afc40349e985ae0cca4f3c6730fbd27961bf83d093c712344f0c44f08e5277e058847293bb02ec23949db81160224311865a93b30dac23249d7889e11924eac6090afd274e227846693a306fc2ca49cf837e16424e6c3ff09a9272e308857e937718442c049b585360d4a4d5c25f0cd915c62b88464934f06a42c149978d2e264612b866c8dd71d1437546fd8dfa01ba4c4c0bb08e9100e2f1840307c51fee3fd86fb8cee1f7a374c6fb00ad1b9e37486e693030e2423847fb8ff62604403498786320d424c0c5f50feb1fd433c87de8e4f1d0c393497f86b610241bd497d854206e40f2497785e225fa4aec2a104fd1bce1d186f292b710441bd493d89e624f23c5c31b0eef18c435d47738c5e10f432e476f86321ada3b5c2b102de04023b3c4b50aad1d7e1cd858a8eaf147c2a7474f891a265a3a6c18f0e3706bc0f147138a3e1c2e1cc84828de718ac2c545b393761e0a235c19f05050ece31186b282c7065c0f14161871215fa029c9cb00a5015627686a480a725743c580530ebe01543b380b10eb6262c18c89b50f2501564ae878b052e1dbc4d380b10046007c00e80e502b605843bb846b1356258426b84ab0ee61dac28b83b280a702c44d3895d0f161d6c029879312b60a4c3b7801f003a03940ad898900aa1dda06fc2ab133d01562908023003e00744c840538162269c4ae878b0eb602dc2d9876705261dbc06e874f0e8e0154029874d003e007400d80e502b61b1c35f86c90f0e1e3c3bb816305da1c4c379871b12e61d5c023870b0efe25f44bb81a5047a037a4bec5970b6e1dac2558447073a0f5a4b9c2ab130d16ce149876f003e0074365879301ca05843bb85210d661adc30482fb12e61dfc31487870b6612124b9c97305261c2c3ab89810cce1214138837f12fa15fa4c8c9ab095611ac3b584d7076712142aa837f086a0eca2d9c023003a0dfc1ce85b30ed52626011801f132125ce33489728e1706a44c445b38b660ed237bc06f0dee1c2a4e5c9a7132d272617d8280938f0d641d349a792ba269a4e2c39d0901270e18c898a8c1b18344e0c55b0afd26fe1c489bd8ab6160a4ddc5f50ef526e61868280936f06e42c649b58d7e256a4d9c533136318f435949af873a162a4d6c23100f926ae4b087730a2e11fa4d4c4470baa197a4d3c4a70f15268e4d1875a934b095c13849a38ce61e2a4d0c5210d6d267e128835085c70b8c16549978046007c4cb499d8c5e10fc32d499b8b4226662b18580932f113c23449958a520fe426a499385ba0b2a4c8c4e308d5263e31486b4931b0c4c498498b85360a024c4c5a512ef008400e81d292e725dc2cd8972930f09441a9498587f613524c1c6290d652606011801f08d125f62cb819f0b42166c2d187870ef61dac4be876704a225e43ad497f85de01924bec15b02c21ddc25584470aae1484365879292f70a7414149758ef625d43bf49798556065c0f049778cf21dea4bac55b12e7008c010857292e314ac242496f870e15fa4aac56312a925b62e0896b8c52164a4b4c38d08e210742bf495986fe11c206fc77f033e037c05d876f12d225ac3c589590ed616c4338877a92d7165c2db876b073a16424b4c021003a075a4b3c7070e4b1d0439249658ac619b24b1c4570a160e3423849618046007c228846892bf12ac290855692bb19cc3ad495b8cee1e3a4acc39d0b8a16424abc36b0ae5255634a895388a219b24a8c42f12a117be0fe85ee92a308d403e494f8aba178a4a6c1a90b01252e21584cc929318bc35940c1818202fc49549478596055c2684945823a13424a1c0bb04e525060d48270927f188c35a493d89e20192382c42b0bd91bf638286ed80ae1bb437e493b8be22392373c6e7000924e61fd85ec926f001402b86e70e861bea49ac3f9126714bc266493185ae0b2a497c39d08f924b636086c711d619bc474492b835606b4494c00500de1bac3a28704924f1c1403749258bfe239a491c35b0bcd248633b8854923f2124146884c923b247447a88ff0b32243248ec91d11de1684479491d8b3616a447e49199232246e24f848d11812466465848911d1) (q (ReplayFast.packedGroup 6 0x14944a44b098d6a1adc318862f160f149c03e4b058a02278a581c25103cd2c06318862f00f9157e2af85610dcd2bfe35a85350a660c6c03e49dd889e123c4ee4afd8efa17c400c4afb8b0602e453a4af98bfe006257bc36d06ce24da4fcc741091227e257ac5a70b052bce2e883d895e30e2c1c6892895df0d641d4421b8596083416841eb843605ec0f54aed8296021a575c32305911fc63f8800f001a1d42574c66d04e609c42b280b3016e24aa573c14d01ad0876139821d04e92b96007801100712b8e310858c8eaf10fc3ab4ae1895212644654adf849e0d3a56ec45109792b6e2548a8895b3093c32d4ad782de0d3256ac5a910752b4e2f9890695a30ef41ac8376959f17c446343a586ba109c1d24acd813a11a2565c16f05460d324f7c16f095e27ba00ec6f90039137626e8464959312bc53c4ac7895624ba551c57f0cce11c210fc5ff1545086610c821f03a9159e2b381a30b012b161ad840906ed2b0e2ff88f8957f1144232438187022afa10bc21703a92b062ff88e0957f11642384abd8bfe23ba55dc4570cd92ae6227847095632ac42664ab7920e157447a4ab58be2241a559c04107692ac60a884d2955f07042ca4aad837609fa555c1a913492aa62de89ae954f0c2c1848926954b052c29d4a7184ae29c23efc7df001a00440078742954719c442b479787ca1cb402b879700091ca600787289543003c3a5408f811e116c2394a9f8ba21a1254ec0a101c92a6e2e089ae953315842af86ea952f06040ff4a95803a074a549c44f119d2a4628489e0938b12c44e24a8f837e0e8c5454a8d8432087c0e842d38d4a13441698105057d2a2e008800d00752a2602083b8950f10a44f54a858ace24a2541c39d0b822a06310858a94ff114c22a86e68e7316c44ab46078c0e015c39c4a7d8fee1f0437e4a7b8b6e22c253cc0cd08fd15a62b48a7788ba19b253ac1a7034624a2539c0cd050129c6183827294df182432a4a6d856a011a535c421011529a62ae866c8217042c49b47ed8fda0044006800f0e3d299e2f8890e94cb114423945eb83de17aa531c5330a6a004250bc423085a0f5a50ac7370bea1d1a416c0bb08ed204650a882d0532204250ac293052220324ffc8730bea21ba4fac8f90b5e211a4f6c14b02e5271e1178233030526ee0de8594932723d44adc5f5120d24b60fe85e88faf10a42f347d38b82162a3e7c68d0d12222a3e5c42d08520d7a3e3c03d007212023e1c42d07511efe345868911ad1eee2b189ba8f6f054408f47b3921617d447c47af8f5e24142fa88f28b6b23e4423890313ea21ea2d5c68d0d0e224a042c5ab0b6a23d2025c08500951ebe2f985ff11e11eae40c80bb10d51ea606982808f4f1a2c34688828f4708242f4479f8ea2124c3ba44db8e3e136c3a8479b80c2047a3ccc03d00761652237c66d0b0611bc13a4791898a179a17ec3fb06bd0a2e12b82fd051625023c0c48b13d900663c480188eeb1dc43d5476d8ed21ea23aac7610f4d1d4e3c887a28ea31de43cf474b8f1a1e6a3a4c7950f311d1e3c287468e8b1db43a247438eba1d0a3a0c7550e811cee3c0873a8e6f1df439b47298eb21ca2390c7650e411c7e3ba871e8e3b0c344c9407d8ea601f238bc7510e3900de0128036805b1d24016401b80361c5a025c0250095011e012804680930094024401d80fe00bc00e407d8e9601f2008c01100f9003e007807c801b003403e40198f9600623d5c7b300311ea63d580188f4f1e9c00c47a38fa600623cfc7bb00311e6e3e780188f331f5c00c47478f8e00623a2c7af00311d0e3d180188e831e6c00c473b8f86006239bc7bf00311ca63cf80188e431ea400c471f8f6e006238ec799003101ce039801880e301c400c403d807a006201dc03b003100de01b8018805b00b400c47178e8e006203ac075003100e601c801880af1c8402b40058e420012037c73700dd1bc639d86f08ddf1d0437742618e8a0982384c7450e511c063a287168dff1d0c37f42618e3e098237fc71d04c101be384806e80af1c0402b46f58dfe015a002c6f500091bc637880048ddf1bbc00240c180620302495c0331255113600889fe886f156c50b43918546285211ec0810479062e010818a871f00d41c74043806a0e4200ec01d0085028e0418436803f007c0514449807a271a015c02b12b50ea601e83a8874b00f41d243a7807a0e9a1bcc02b06f1012e01b804a8117022c224444b8116113212ac08b089502ae01380aa815b009c056408981120952129c08904a505c6366892c810f021c0b84047806e011a024c037009105ce043817292a300f44a840d78072035a06cc03901b1071e01d81c6838700ec0e140db8072036a1bac02b06e902be01380ae833b00a40ce4175810e05d20e4c03b0391071601d81c486f700ac1bd437780560dda1bec02b06f906660148198833700a40cd4a29810e28a24f5c40913d525fe015897e94c3126c4ee4a5f826e13fc03182f894bb01140804a5b87f2133252cc43907a1295e1d1859494ab15542a7816f097128de1c48a3694a70fe42f34a518862108c32e4a4f87f218d42f34a4d87f210ca525c39d090929260228102948f04a41a64a4582a20b2a521c4450aa929060fa82c88e071c0c0374a3f8a361ada512c389144928f629286b89477149c35b49f1871227c2110c221043e) (ReplayFast.packedGroup 6 0x2c462ad859f12992c261ae83a69603004c08f4aff851a09da57dc0b90a2a11ca572c2a114352b2e33c85da95470fec2664a958cee1f7a0eec28703ba0a02547c11d059d2a3624b8980951704742694a3b891a2cd24fcc6790fbd25de0818101012a036a4b4c3d715de0f6249ec3710bce10bc1af4937861a24dc0958930926f19e402f830d053609a413f82c905960604094819903b20d2237cc66504ea02fc05d8271027a19842c0838904422bc438181870df22a523f1c4a313b11f661418b2705011f1e16f82e100c911de551847108ee186c333845908b62bea3cfc49913011e66315851f08651e5612e866c8f1b0e5c2c847898c7e0c6c35a477d8fc6003c00680110ea91de63b488a70d96245a3b4c6bf0dae22a23b2c4470ab11d7622a82590ddd1d663ec800f002200343a04007800e2b9238fc007151d185e0038a8a80e7001c0394071800e01c201cc007007101d600380748077001c01d44f5800e1f1a01ec0070079136e003879887cf001c27a40e1800e25da03ec00712790196003806480b704b408f405992d20e2c1f383568053069c5468580804f06240c38936804b0a841868a1a80170c641508284801302ec0704007801600240038785000e00240058753004a2cac3b44025800e00240058753004a1e5435f8764804b009c0058009000e00a400c8b290f1a0a943398024805300a43bc802706322c22012c0290ef2009c18c802508da016c02c800705021d7417b834d1596051c06c4029804e0c64003800900161d4c36a86d90f1a1e24152871f04fe28ec1404025804e002c00480070eea00943bc80290f1201f43a986d50dba1b0c3c6876d0f2a0a9418c8b1116021ad203ec007001600243ba80250ef201f43be876880fb001c00580090eea00a43c480250ef2009c337874b0d921e543b7853516022bfa014c0250ef2009c0058009000e1b7c37286cd0f1a1db43ca82a500f90096013800b0012001c012801916521e3433787530db61b04597876c804b009c0058009000e1e7c3b686170eb20a8438f874b004a0c6426d8794804b002400580070f3e1db401386170eb20a845888025005209440ef81b50e3e1d2c4fc87530d7e1e545808b1c9623009c18b86bb81aa0a0230bc00b000e00240e58b110e96185c004800b000e1e7c3b680270a420c6435d8b4116021ae226dc6bf09b51aee004800b000e1e7c3b680270a421aea3cfc00b0012001c3cf875316571b5c3b2479f96561e7c3ca4b2b93422c2c5954b4d8c6e2c325a5c6330d692d263988a8980822a2458f83b4968f18842f34b45829a03624f3c38908ae279a5a1c3a709090bfe05c8b428287042417f81429687143c4f04b3d80822cf25a0c027001201dc06a8b2294771ad435b81551475287650e81c480fb009c18c876f00fa0554140407d804e0c643b7827f0d6a08cc03e4b3f823e134250ec23314391bfe22b86fe96572cac01346ff8a1a11ca231c43f0ca905e6231866d012605e437f4b3d87060ed23aec02706461ad413f86b704661d724e4c0b113912cee19186b4964b115c28184729477002451d8b2480fb10c403e4b3987f218942f34b37889e19b259ac44f08e92cce2668b318862179a597c79506322682596c3230d792cae194832b00f92ca6013800b0012001c37086c70dbe1db43ca87790ede0c643ae85270a421ad4119827f050e0a8c06c4b2784620712592c23303892c8e0e2828696430c6435a445584b611543364b1f882e028a58ec75d0d712c4e1b38464960f1a244b2475d8a4a2c1a013c75d004e1da40058009000e19dc33987530dae1d2a588c6730eb92c0e22884df08cd164e0db85928efb1b8c3be4a3b8c7a2c42504c4af08fd1e7e365877d8cde1e323b8c1fb064a0b423b0c5250d651c7e2e98b028c2f1e540058009000e1d7433b86bf0ea515be30b8702804f002c0048007004e136e3c28752804f1d7401386730f19009e01386bf0f29009e3b0800b0012001c3be89f90ea6009c189831b063a01f4299852f0a4a1c7c26d877108ae001c004800b0ade1d963c686730e8515be003800900161d4c3b2868d04ae1e7c3ae86790add009e01386b493f3002c00480070f0b19dc3a1477d804e1aca02ec5f30031009e3b0805d063a1e1451d875d0016002400380270e960c743bc89f90f3e1adc29881510e3e24c43b282570d3219dc33c875309c615be2b7877c93f30c745044027863a002c00480070d6e1404293853502aa052c3bc877113f2009c01282b501f11e1602e878515fb0c7435b47858016002400385310a6a2c8202ec76100b2002c004805d000e2c7c03d822f063618ec31f83ff15fa1e1433a8451089e2c4c38f8775099a268427f47858016001c004873b0f0a2c8c58e896495fb2c7c31d87850016001c004863115f92c8e0058009000e1a2434b8753164a1c82589c00b0012001c228844f16252c7e03e862f0c722c7c0058009000e00645918784964b0c4c16e82c89647002c00480070be619d43a94b1d801600240038257163a0c4c3904b218e3e115c3b84b1f80fa18e43c2800b0012001c3178afc963b002c004800704ae1c843ae8b1b85ae0b2258cc22901112c5e24689d2962b12c423f4b138eea14ac38f4b118c7e01f2587c1b5062a0a12586c1fb0bd10c0618082708adf19b42b78464960700940148b029617))) (q (ReplayFast.packedGroup 6 0x11f4428850d0d5d0ace37d867510ae087c42f84b310b2166c16e86a301c2212c22282b302d20cec1a283430cb6182419b82d310922e0c13f42d38d2619d442b855b04ae0c1c33682d317190cde30486930a0210c4533827f10920c1c35742b38df60b74425869301c21114351867510ae087c42f84b310b2166c2aa85590a02121c159865b0c1210c41a08337163a1abc23c819f100d0d061a88a43046a1f7a159c6fb01c2111435185590aaa0b74425867510ae087c42c855b049209441a0868510a2113c4f08ba50fbe10c421482b308260f242ee49e193222122259c6fb0cea215c259862d0c4218ac42d87df0aba1a3c0b489e1049e194c1f386a50aaa0b741a08685174a212c428884915df113c4c849e1896618b431587df1486278442785c1143d290e37d816906a60d4435180e102ae290a4f0c6fb0cea215c10f885f06d6128c259862d0c561f7c0b4862110b61a3c30484ad0d4a0b740708337109611142aa865f0a0205542c386af100f0a1c57944b3843e217c15985c1109e128c33a885706d612cc33885c30096196c3528249068a0d042aa855908f21a1442884b9089e2b3407c46858a3e148c3ef44798a0202c423c89e110a119c637d8ad907cd12ce37d844501c21a94256c4d709da2ea2159c6fb0cae1954127844507ce0384352421f8ce619c4337885710c22e7c42d8aef043e21741d98863100e16fc540837f0d861b142598855109a21442568ba117561a1442782b505660dac407882b0b6316c455940d181a201c25d5c673043e21745cf885b100e188454d884f0b7e2a041d086f30b1a2bbc24384a508fe203c06380cb09ea06f43ef48078ce6201c42884b38ce62e7c42d8aef043e21741d988630cde218425986c310a9201e3398b9f10b62bbc10f885d0766218c33788610ce21b0c3628855109a12b45d08673109e216433888570b3a2e7c42d8aef0ab6201a5d4c465171b1144429480788fa0dfc584880695e70c1c4244279860e095c13c4aef8ce619bc430867110ae2e343398af30ce2215c3378861173e216c5d48aef10aa188c36188629753189c5c64ba582aa055c1404af38ce619bc430867110ae17fc42e8af3173e216c2f48ba510c61b14361884d10aa2bbc1118ba70cae1a0c1a84ba78a8e196a5d2caf30d692e76227845110a214ac4294af382ae19cc5cf885b0bce17a4214822d0fbd06ce0d981e295df19cc2598aef10a2147c3ef4aef8ce612cc2918850953f0c6c29287de94db055c2c6858b085a26b215ec2bd0596212a320c4310a4e18c43ef44b38ce619c43378861173a2e944278af308da29b421887df175212cc320886289671bec25986c50d82213442e85d1088e2a7c15a82b3008e2bba579c6fb0966149c0a58ba710c61b14360884d10ba1d942e88447153e0ad45794a6d8df619cc5d2884f09662e743378861175a149c5d38bab10c60dfc36286c1109a21742e88447153e29b41eb4bad8ce619bc4308bad10c6149435a87df044e0c6c42686db10ba17445114bad8df612cc36286c1109a21742e88a9f14460ad41598249008e285c3ef4bab8966113c29388630d8a1b04426885d153e0a9415a8849101e123c4c44ba5973a1404339844f0cde2184338885709162e943c0885912b219cc33788610b1616542df885d0d82218c2928527135a1ad25d2c48b0a02113c5d2898110b12e962188ba90fbe149c43186c1174a21725d4c62d0c7e21743608862974f149c0ab814b10c61b14360884d10ba0acc4cf4b9d8ce619c442b866f10c22e7443186c5109a1b0442e8ba1109e0dac245844f0d3f1a7c2324ba58bea188442d4ba389ae275a5d0c6fb0ba2111c2598a9f0a9e0ad41598af3808e2bcc1eb835900552e7e339866f10c219c42fa8856973b19cc33788610ce2215c5c686730cde2184338885707662e6e2fa885a9733212c12b8848972f102c1ff421f8ce619bc10f8860972b1354266812f023d2e4e44685ff110d2e4604c811e971f1bec35b8b6f0d652e362ff885c800f1bec00680069717138c26f88d089ff103c27f441f883e101c2254b8992fe1354266812f082213fa5c3c1b504fd2e1611685e89707067c58e4b8186522df25bfc5330c721aca5bec63b0d692dee11a864496f314cc5bbc39908f92dd637d800f002200343a94b7387522dc61ea83d7081a0dea5b7c15312a12db602281e696d701140f24a678466185a531c0d508fd185e37d86168ebb299c47b46438df614d4531800f001a1df401d8039050d190631d86310f5d13ee320807b0c8513e627c806109f5009e334875c804300840134af18b4a253253ec03515e129d60198a74927b0fa449e477f8efe29f25b4c48f05fd15a634a856896cf10c43eb49cb8ac6272a5b2c6330b292c3e1508b0e952f08ac54b4b09884e2c22573c09915cd2d8e2f988fc96c31bec007800d00221cea5afc5ff10812d7637d800f001a00443b64a6794ce24223afc75f09b52d1604c8b4489b71bec0068011001e136a4d6c6fb1359185e007861696b7245c24488cc96b3095c13a4b5785360c6413f4b55860e26925a9c32304fd2d46066829f05052d3e00a811e8927124c5924b4182fe066259ac4cb05952cbe18986b49657198c2334b29802e0dea4aec31912b92c9e06c87d895df2bcc57783d6963b156c2c04a91833a060a244c4891521) (q (ReplayFast.packedGroup 6 0xd3c1518172844306a458e841b0cca1be413a827104420e3c09e8966982318943138006981f1da4606c8a50d8a2452605c36f07a63026203835e8367063c0d94c0783e617b23b3c4470ecd301631989ae98070654134410b820e042a600c23103852ffe4bf83d297fb27fc43c4bfb975a231a500c15105a22804106820097f3222c2f9888c97ef09f42ca4bf5819a12bc24189a10d660cac4a84bf38c621ad25f8c329065600425f7c24503bd163e31e858e97db23245d0cba111852fae1d0803c97d3129c251881497b70e8c18b831517b52f9e1d0859497cb0c341654ae583720a842e18ae497c703843524ae595d22b925f0c6d312212f7e00680110e912a762188157046a003a0afc15f15392f7618b89ad05360c54003828297b7003c5e74bd98c6e18d40034bd791521b844884bd58a6a03542c4848497a717d44774bd18c521ae25e7c3a10746003401e4bcd80220034007877497971b8c5ae4bc98fe200340078bc78dbe00625e2c8970dc6230251ec1c10c2e18f451e4bc383821bec2424bc18c5e299a58fc3e9086610341af42eb85d605ca1dac3b5163e0ee25dfc5ff12012e1e31c86bc853b0a745c34bbd8b1a07043af420f841e02225ddc63d0c7e001a088c51d0221186611280888adf18642b74bb9854626e25a8c31d0d691c4e25a8b51019a29cc1c8871313592ede26f84c0976b0bac174806497671344266811707e60192576c55915da153a5d8c6970d2a220a5d7c1b912b9080e1068202975b17d446141f983f2003a5d5c33b0d6215525d4c63f0d690b6e16d82d900c90b9e17382e500c92e862ff88cc973f1894313800c973b179c2f6822f0c4a1ca25c8cb91107616944774b918b3616bc41e471f91ee16bc42246fb8df61c7a007c6fb001d003637d800c80231bec00843e78df60f9a070c6fb01c101f637d807c808f1bec02340498df601224a8c6fb12a1019637d8064971b087c42f867911e92e0e37d82c9059607d408b80648b1f0e6c2c74b6f8df6185c0068011001e00f42c749fb892e27ea550c6fb00222a82503c6fb0a5e14c45034b6b8d6a299c1434af590da06a447142558aa6155c20782548f8f1bec3e34af388fa121425880d68e531bec008872895d31bec141859116de163254fc42b09aa25c4266812f0d45291652286d30daa239a522c8e90db22432521c6d30dae228a500c157148927863328026909f213c48b868b11bd213e343869111b9203e48786871221201e2f685e7045e07fa390c6fb001e003400887208f331de4489475b83522bd2356c01707ee0802088c6fb07e60194277811109a11a8e0a68b908d0b0e8c21f87988a27055c2894671894616b4500464183ea17a22a0c5d516d5144e0a784d08a230cac19487de8967095c34c895288f317c442b4341835206ac0c5433d82de155a19bc5f310b50af610f885f0566218c15e88610dae1b4c36a884d10ba215423c831d06362c2c3ef42bd8566218c33a8857057a0cf419b86b3046a0d0442e86230c52252442d8a050fbe053c193832b09a2212c424885304ae1a5c4a94341867a0acc43183370d6608d417d82bd043e217c3ee875b0dc21b7c426885506320c7418988490fbe212c20a84250c7218f421582570aaa216c42c84cd02de1a5c429880f08a20a4c5744337867a0acc431821f10be055c19b885d0dc21b7c4268a9f10a90cde19e8337043e217c1598863067a0d044248b9d02ae140433a8857109a1b8c42a8b0b0a3614843ef89ad10a62144509848d1096095c34c866d0ab61574238885910b60dfc5b2434182ae0c64194884d0fbe1b8c2928854867b0af433a88570566218c10f885f0d6e1ad42188b9d0c120d0442a86e30dbe213442e86310c4618a43ef885b140a216429881550b36214c34a833d13c21a9416e884a86830acc43186b50d6e10c433a885708f2149c42e87df0c7612ca15ec2b310c6087c42f86a30682217437086df109a215428886b70d6a0af4293843104521f7a288c21f10be0d0442e86df10aa1b84426867510ae0acc431831d06361f7c29286b30c7212ce2f8885a86831bec33a88570566218c10f885f068221343718855161613b41f3885308a211e425986b3130618c43118a050fbe216c193832b0d2a278442544b38a4e150435887df095b090c32d44798566218c35b86410d690d06351867510ae0acc431821f10be0cdc35b86b508622e7430486310c4618a43ef885b10b22814298815502a2166c42982cb0d2a212c4f0833d97060a1a19bc67510ae0acc4318319063a0c4c18d884910961f7c12b862f12922e74297842910a6179c34c8a6910b50af635b8543069d0ace10f885f0d7e1b1c36486cb10c2217442a884d0cea215c25988590ab60acc19b82d30d4a135c276885308a211e40b7833d101e129c1a086ad0cda2b7408282bc88f31bec15986a507ce093c10f885f069e0bec1a08487094612344278851088e19c42ab82350d090d0637d82b30966216419b86a509da214c22883e7049e135c33a8857043e217c2cd855b0fba1d6c33684ad08ce0dac1b38093109e111c338865f0c12175458e86af1056144c2888a7485a70acc16986a50df60f9c2a1824f06a50cde348805510a50b4e15986a505a613b4348885285a71bec15986a509da0f9c429824f06a6290c1a5854b0a9a0bec338860912a2) (ReplayFast.packedGroup 6 0x28346658331002e005419081750cee02b413d82b7164d0b0e1ba841106fa17041978cc306b60d646388ccf0792135c1b0859712222e2426a84ef02360b1c16180651272281423e8c53030a1e6419e8cd10ae623d2668ccd30d7e33444664cd3919e334665889d698a70854506865108660042488c32f19860d6c1ac8c71199e055c4888b8512461894008491182ae314c4888010999f0c9419380110a5e18bc2194ccd8b9a17541bb46b182ae1ac2665cc8d0662054c0ab8482991b0c8423e8529001e3232664c52b198a25443594cc7998e23ac48986e3114d331e66388a50dba23a2663c6d50dae226a662c52b08f9330e1ba8cc18aea00aa65fc153000d0cbe2ba832e9957113c6554ca5802a0fec6524cbd8d961b1c4514cbb89de019265cc1570a5226b400882350b2932de22788cc996b122c4eb4c6580f23192659c18300e532c6253848d102d32be474890d0dca2292654cca9195b290c48686db114932ae24684649953229c48986e1121d329e2f98746993b10c4008432f865e0dd465384c5193a055c0158b6700212be60078b75001a2be2506c235141931f663e88eb0da2229a63ec6c50d86226a560cac111d5319603d8332942b2dd4008800f001a2852358c079029e27ac26a432f86ea0d844bf8c71005600546328c7d09aa19bc358815709da01f46548011065e10c456c8170995313b411a82270cb605c2358c15709da135c358852b0a5e0044113865b0cde321e48c8acf93ae2b3a63ec37508220df40158c7112fe321c6538157122231f40084911844e08d44884ca786ea00ac4bf8015194b319426a4c87802a319426a81570d6214bc643801098cb04bc0a7811e86eb15d4632837512fe17b416384d2994717442e2864898cb15d46324a5b94b60032632cc6506e932864378293103931964bf8c65193a2ccc4bf879a993f018c4034c9d846a179a1bac57506e9323e4a28c8f0999326e484887912021fec422485b90a2212c424885b18f2216264cc6bf119a240445d8c97889e2a32641cc570a322f7c008800d19062dd264ac48d17991b06360891712261b1c4874c938be62432648c5f3114509ee07d827b0205323e4f5835b00e9323629480111917003427a49938d7e264a644c9090c222402643c227122130c661888a30dba239a642c3c7081a022a1bacc3306ea30aa63fc00d00312f8657c875286eb0dd463f8c8517c225fc63285d10b7e0de400884cd0a521464280867310c2242c6264c8597c225fc6328c8118a62f7c0068b750d7e2a82641c6bf0e9532064bf84cc97c325fc632893317c131fe11a8227186631c4488c65b185505c64888171121a1b244734911922223b436f89148f371e6c2694c7d8a32314c2e88c3e97c300440068a1516e91e6e008800d0f360dea485c6c3115e238c3c088c08d1f242c349868f1115242e449869712152d3e352867705e604b45a7837a8d832f8448a86c1121931ee48788a70dca23aa3e7c7cf11221a5c4844c7984ae31de227896495a72b4c4894c75917a240c3c088ce987f30fc48b890f0d9a23aa639c4a3116931c61e3840d06f931be206865a98ab0ef41ac8378987b064410a4be18d7e2f8261bc5d518550dd661b801718aa30f42bb8c6b18de003c08d8157099e27ac1f981fd06ea17a42de85cb0c9131be1188c6d83ee060a635c325064e003a61ecc55186e005c1bd897f06f2018c40584cd02ae003c4d681f7061e0c9463585d70ba230f433b8a90987b31343ae86c1187931ae0ab800f064a0c3c3cc84d305861a92624c90d156a23d261dcc3b189131562ba8c5498d316ac3498890970b08d45c24c55802e0dec4bf806118a9319e48b8c6711f13126624891698cf17fc4884c5598aa31960ab814f099d31560098c5498c72244630c8870bea222a62bcc0f122a315c48b4c378aea30da62fc5f3122504c607f8101026202b262ec44f11912bd657a883898b7113c4404c5987920ef423e4c578daa23b261bcc3700f225fc009801706f6018462ac11f09a5314e28c8c51981e3132624c6870d1e2422607cc0f1892244a607c6bf0d9223aa3cccc0f0f31312e48388f50bea244a61bcc37002e312c627c5d10b920de2625c575186e005c1b0859706f625fc1bc8063081a17042ea8c4a989b1ecc48b4c4b9016281403d84d3099a0b1c28c852f086231340c18185033a19dc6278c4b0ae623da627c57311f131360e3830d1889312e35f8c498d8623a2623c5f511e93116129865a8a13245c466850911d530e661c88c298872444464850911cd281650288f10ac623ba61fcc3f12221b0c4734c3f8d8230fa620c7bb120130fe36c88ec987b244436288a298771a1c344890a986f15d461b4ad395a6243261bc97f186d30e628488e0986f202c61acc2b186719dc15e493b92762382567c8c3159e2322618c6db0db2226a19bc33710b930be4058c2a985b291448789130dbe23aa615c7af0eb911e642e847910b530a647a8c27921a17fc4894c258aea0dea611c5ff0e6d2be657c873698430fcc2f34c1f82a605341684c1d829a026406d42f780c2018c17b4c1b8b362c7260cc49f091a23b428b88ce982f0c0c18289268c2b069c30a8580982b148c28f8bdf801e2f7a609c40d082215624b3c31506a11c7612885c303c91be633b886285df01f417784f309da1c74186811b0696)))) (q (q (ReplayFast.packedGroup 6 0x3ec2978bf3001d03ee13d8342815b02346478a8715162ac43a58073015a1d2464186cb0d4a0b743b640ad811a15d413d8c8f150e2a2c01384d3022e01d4039803700722ac4280852b0a361dd426386a516d60b741bc80ad0eaa27740ba83c901f50b1e046827b058e293c5a6884903fa003c08d82d0909315d4046802710921d0a42cc4cd08123092424c97f15150b1e2ba82c708f11d0621684310b2911e62ba802708f106f642481bd001d1cee0f8818283b7076c11b46a3947e30b207dc0fb0e8110060fe82d082f322742fa88a0804f330401383c90aea0de2013c08d02e62a2c33b857506f2009c2e8885a804f15d41bc808d02e62a2c33b80270b82216a013c677004e05e462b4189801e21244e382250cb505e613d808d02e619dc545802702f224cc514800f03ee0b2416b8cc682f31d2c3a986d50ea1009e2ba837b00c6023433b8c7106f209ec4f985d50d46009c0cc817f05920b5c3cc40278b2e0d84046827b02e619dc545857506f61004608885913e60de42ea8c710d46009c03081790eca0b5c0b78c87059202ac28c8269068e196c117864a82f31a8c3cc4027857212ec2ef880b173a1d2c39d8737005a006c38b87530e921dd42ad868719561234227857309ce11a40c486f500ae1ba4336872d02f2016401349f3811a05cc2ba86771516216e6178be090b3046c28e84ce909331b400746a38a36153a154c5e70b6a19220b9c57512fd0236046866f02e50a960e0827e82e715d40b9808d06f2174461f8859011a15d41bc85c50ba20dec030897f005605cc13d82a9169e0a9463382b518d2216a152c2a50d450aa642c808d0aea0de42e285d70ba20f241bd806112fe31c4015817304f60ad42cb82a918ce212464d42a985521a8e14086a309a52166339808c90932fe442c882b109a0a2c42442b58b6a2cc44f942a985522bb20b9c1730cde02320b9c27b011a28fc2ba837b06f2018403185d10bae30c433986b70d6a0bdc2988b1906960d3c15a8172986328fc6184ac19582239a618cc3118f5205e40b8900811b15d40464a438192001a161ca430585314e65588cc9823145c2664ae1817629c2075c27f01d60a1a40ac81515c2126c4554b4f8a2e316204cc09900712d1e0aa814d099d2cce2a3834e96630fe459941ef83de2c46120821485a7095c14882d283f307e45884b2787f22cc2591c3f90a321332588c5e914ce32cc32449eb89a2134c29789ea94eb238c0b088ae948f32c4465848f104928a6298827b0d6d26ee31186b8932704b4523493b87121d6a49ac6d516e924961a5834f056228a20e7c25710ed02360e7808c812b025401c41cf805625fc0e784cc878f1b7c49d408d878e023433b8478902f138c47145b58bce08bc2f643c7811a16d449286c10056146c49a8b27099a13441e483c707e615440a2812906ea205c0324925811a30b20e7c02b06f625fc0308063039d205e31d879b83de17a22dac08d185511de4e389ba86871af41a184cc86ef24944704343885627aa169c307128106ee0fc85e8811b00ac04681bb199a1754030806308122c9c0e7c4d30f6e004c40341bb811a09ec0e785c1037625fc55841bb837618243138b9f0c4a299c608800f0e522d8439b828716221df2159c1a91835073e5628b470bb906ee4bf85e681cb233448089811175023e140827f007206ec003408d8f361a3c13d83610b2e023c0158c8106f20f241e385c10baa28141bd897f00c2134c3db86a302a2023407285590d4a2d3c33b834305020b4c0e740e5811e00ac640837907920dec4bf84d300c21edc2e0808d0f3628142ea83bd0d1e09ec1b0859701ca073c33b82b2839f20243c987d511f2224c48a8903108e21ec12b81a9052219b42b984530b6a2c7413881870dd6106c60b40e5805625fc269837b00c21edc00981510d46120429d807b1645023e3cd859718a632e41bb83c9078e17042ea8517005614043478361189a1e642ac815b02de023c4c98912811f281435f889111ee1e3c3e888051202242442288cd104e184414c849b08ee15cc58e86af07160e340e7830b14ea023c07243778f36314c65c85170b2e0ddc2068cc30b862814626879904a2196c3048993117624040b088cc902b205c24b88149987146428e85dd0f321ac40078c828d6318b43584cb98f36315a250c8e90942209264ec891060e21e2646c891122621e4466882704ae0c1c4088942990f0f241e3854e98a700ac6404b27958a0ddc50ac41109991e6e13d802b0d6e2fcc4bf85310a5e1e6a488c6310d63092432d44c78a5e14c450a4375801a047a197cb210c62299c0038286858f17041bc427b8aea0cbc66182c704f60dd4208837d0ba219bc61543cb8a3210ca198c5c90ba20dda13dc57504f50c7e1168227042909ee1978cc304f60b1e1ad85ed170a248c16384d502ae327213dc37508220df41e48c7104f6330c1ac835b065e135c1b086b1079613b44888b2709f60c7c6438331061e00442948432866301f41728331045a11f426382ce863f0c7c6468c86964f33146434911990e32e423e43cb84f630aa161c90f0dc2229a13dccc306b60cbc1ba82c300fa09ec15bc1f50bd909ee161832f06ea01f417284f309da10441be85d50b820f2c1e48c7119860d641ad80170d6209ec1878ad9002219dc218819b09aa0b1c629427b999e) (q (ReplayFast.packedGroup 6 0x5427980f1023e051403b807909da01f413d81db124624e4328820d0d05076e638864b15b21922078c57512fe009c208837b00b602b426a807d18e22b4413d82e5056e046c07885db09f610cc008823f03b503c62ba897f004e104402d80ad00fa0adc17284ed06fa0f246388ad109ae09ec1b085970baa11f416489190412196c304864905de275c2e440ad815a009c208857506fa0dec00a83c918e225fc02d8b8909aa13bc15940ad804e10442ba80ad01e225fc02d8253971213bc1298064815b15d4013841106f600541be83c918e225fc02d8b8909aa13bc159827b004e10442ba837b00b62e2405684ef00ca25fc26a811b056e30ac1ac8777002102b601384110aea0dec02d8b8909de25fc26a801506fa0f2463880ad0567047c0a28556815b009c208857500b62e24277806512fe0adc61585d3004e10442ba897f00b62e242778065056e0df41e48c7109ae09ec1b085d50f320b6c19e824f148e196c1a586090d020a6c05689ff13ae232c41a88c50566230a340c0ad1736275c46145d3804e10442ba805b06fa0f24568847c8ba313bc2a58adf00c9172641a88c5118e21a40d489988b8b26642c2838911690f2e21f83ca8b77156c0b044ad8c7e23821acc62f0d710d0e01e80390905090e16d81f51456066e0cd824f05b608520fcc5bb0b8a0df20bac20d0bd9016e02d866f02ea14c429781f9004e1314208857506f6090c0084253856e30aa0bac05b0cde07e461f857503f2009c262802b02ea090e2da8c2a83f3016c013841101e317242e8837c80b7009c12984ed00b603c4295817082971b7c45140f1804e094c276891900b6052c26b83610aea2b3a02dc02704a613b4279807d00b60d64208827b068607e42e982430c9219d407883c906f903c6070834f069627b4078848083f30d0c013825309da01f4208827b0c920384127834f03f22a921a1c02704a613b403e805b0a5e14c464280110c6212b2129c25300b6315c298834284a711e428d80270822150c02d851d04f615d43cc8253176a19ea0a5c05b002e009c262827b12722c9c2da8175002214c40a58681100e083410486828d63334c48a4683869e1922340c53103ea01f462b40ad98a6244a02dccc1004f009c1ad805b0cde02b4266463f8bea23922e9c5290a5a00420bac5190a3a0042056c02706b606740568174898f09241a740ad804e0d6c056805b0ba2172400a837d00c21edc26940ad80b619bc013835b156218fc26380ad18fa245c47686dd115102b602d85c9004e0d6c0ce8ab10c7e313402d85d30b92009c2e8867318e20d6c558819d098e16fc13d85970d0214a400882490d06196c533827f01591a06280890b10c118fe2978a130021131e02d866f004e0d6c28e8519002216d428b827b00b628fc2df85d10b921404263863f18ea1a0445d89010f022332340c6c5112e227c3c088948c7f30ec280816f0ce6218431f866b173622c446188ef0f3e207231fca0517362cdc46144c78b9231c4340855880b7009c1ad805b099906f635f886080b7009c1ad8015037a131c2698ab100b61a92265cc990995131e23c81bd004e0d6c00a827b09a62ac43db805b068604a462b879904a714641a78249002106f6013835906b609ec2698ab1022e06f42ba8c710d4a0b9416e806506de094c29786b5002218fc263425384a60dc448a890d0d9e22921b8ccbd17ad094e1b885c304a50dc61b886498aee245445286d111d115de2bb86cb0d92226a2bbc8ed0dc622a21b8c5010a2e0dc4265c8ff11721e04465437186e21b2c44a8897192e227a263cbf30bb20dbc03282e50d490de6115822f0b290dc645e89030663233c5498a8c837b009c1ad819d09a6045c558801704f611e41a18c570f32320c12481bd0d6210342a382db069d06f6198834318ae145c00b8501037a0dbc6268c99189506f623c8c830f3209240de827b05b60b22198c343002e15dc1b8833100c90d0e23c852f0a3600446638c8512210cc63cc8c8305b607b458842c7894622ba0edc1ed03b60852129c2530c5a196c112859484a7004412981f9884610c432d41bd83da08bc6378064833b2ac459881898b6a0042056c8610d86239457a87bb11c5009e01380ad0cde313c0bac575185505ce5cd8856804f02b4046827b02ea009c4a284cd09a22ecc08d82c504261adc204833107f202340b981bd03f105ce204833107f201cc1a185e8804f02b4337827b011a0624013827b011a06242ba8173033905d6056808d04f619bc163817509990d0e3248ca30b762b12163c2c704f602345158575166a0672163c27b011a28ac013c0ad0b9202342e88ac51516009c3a140ad811a09ec05682c706f2216423c8675068511e6360851b18590de635286a30d810b1e13d808d015a0b1c2ba834392fe03ea163ca2b0d4a0b1c4a2874b0ea61afc4dd8748858f28ac59a8a8b15621d2c3a980730daa320c28d8750833b2a2c5f041899016132c200417588122e0a07dc4d3058a17b2056c08d004e15d4056847910b22a1c55880fb0d4a0b9416e837918e217540ce818900f610c462240fb811a216454384d3022e2ac423c82c701f602b42ba802704f6165c62b87990a32145c00781f704920b2416c8065081a196c3048a67152217546268c4b0d7e240446688bb13e2242207dc479011a27ac08d80ad04f6) (ReplayFast.packedGroup 6 0x146435f851d16ea092428b85d3011a1ddc3138ba7022a177415e8bb512e5045612485d10d7e17543b284b5037a3232000cc33000104461f98be2800302342e986bf18ae1e6448088f70ab600040f68111121205642ea81150e120bdc2228a550aaa047c0b48049055611142ea88bb04a2165c01384130cb60fac53381df030a255a08ac11502da0194430825105560d2c22280270826196c50683eb0c9504564b98860822307b435f85d30f32315c04687771546066c03285dd02da28fc2a9864f022204b426841118f32094462b8a250972179c08a8111146507b635f80010f32315c046806303da24240ac85d50e12093c512804910c227c41278063149a06540ed831f066608540d8820482b31afc000889118d2174c47b89010ab620143c7879918ae02342cb85dd108a0f340ac816f090e12ac41388cd089e19b412e825f034e272c57d8a7c83db018c2e9819b0bba07bc430419b879a1ea40b486250c4e2dd2000c6bf0f32315c046894500021754128819b03da111452a8555182205a41f783eb0ea6196c5ba81f7046a0b2416b886083db24cc032419b8f321afc000808d128a094416c819b03da21820cdc18d06f9000615c86bf0ba623dc480855b100a1f443cc8c57011a165c25d85dd108a111c1e6854f02de05a424384ab104e233422781a712462bec49380010eee066c1fa40019202156c491844f18762424644866d0f761fec2fb85670001066e031884511ee156c0fa8a330f6e066a046c6c905de0232262c0110fe1023604684c50a021afc2cb8c570f32240428b85190a3a13ac1728543049e23345ba8781117617542f5812f037b0c541a78bb5037917ae31385ea8ba30b6c187834e811b1b2417785d30ba2177404686bf0b2e315c3cc890109d60b941288649121219c4384cbb510c119c6512804910c2076c0cf87ba8c93218412882e509d629345da8973194a063451487528ba31b2417785d5011a1afc2cb8c570f3213ac172824f0ba2242409781590a9621845da89b48ba313ac22385d50d7e1ea4312862716ea05a43b385570956323418b85d104872ed415e408d8d921afc046824305df13b449042438ba6177462b879909de13ac172825105b628940248861149a0aac0ca81db061a0c3c13481c9002602aa0edc2ab032a077a046c6bf0d9202342cb85d5048601f4276864911c6093c17781da8487175435f86c9011a165c62b8799121213ac16d81590ba20c340974159888e24042ea8597067a011c05689e5139502362e9808d0bba0564278807d09da0b9c12681f513d60634547875082b3315c3cc877705ca094416d81f5031a27ac5478752811b175404684f100fa13b4173867703ea19244f58243151e1c243a8408d98ae1e64223877709de0b9404681f50c4a189c5ba811b062205a460f8158876f020c03f87eb07120eda20cc41b083219c2527c777149b09441558bb506951dde22287768e9707d4547818d0e9507c6128865a83db251403182df032a08540f881ed09a2133408d823f00ea0ffa51fc2e50aaa04a42684a3396721ffe0078627037507ce1fd87ff06bd06360c681f3042907be0ca824d00be018c1558bb513e228940f7826914b602aa514c1690a9a2e7c32d4a25856227ce0b7835293e305a44b949ed87e6202a4f5c3fb16720aa40784999826a09a249cc19f183524ce08b84d0915f19dc42f476d888e145c255876d115e155c31381690791248e30d838d0afd242e14d827e91db0c3c18883c8915f189421e83991499216e0f98c3c90b30b6c5c14729801a1ca242bc62704920c3c5d3834e909319dc3ee4777804e1dda047c29b07320e545ee808e8f6f165c5da87a90c1219443128627129a2dd443c81691369069e0d3861d16391ea62238ad907eb01940b683f48f3f07d4032477787e613ac209477594561c2659c82a9059e053c007470187e6104a2f1c20b16810f8e33b884480031c24380800084c305bc3b341eb888e12ac2a7400184c200041f185e30bf207aa3b6c4470956145c56c82e50a9d1d0e18682c881c702c40714719872a00f236ecbdd05011b462228064852f0a5414b880c8ba719d42e9408f8f52023a362c0c500711b0e2b2857e8d1312141e1847e84df125c1c4826f14491a0e19e8828822b315c35f82e50a2e1d4c08a84d0842f069c10b45158a2a1aba2e9c6790ba51a06417829110c9174e43188610d7e217a2bac68918ed08de3188249046d13ee297894889e718bc32d44c7872a0d7a1f7c4d1099a045c1f7806487eb0b941e6c555079a154a1e4c00d15410df6551875286b32e1451942e589d632ea163c4af06790ace58484848553189c586427b8022001c5a14253861e131a11ec7030e3208f211fc3f5002107e624f82c683b720e447287fb10d905c633c82bc825f1afc64d411f895e05bc2a9408d95b2019202dc21305f1009e056805b004e10440fc405b84f6016c35b808c81e3004408d84d4811b02b40138411011a13b42ba837d0b8205c2046c05b004e15d4078808d08220d6c26a812f002a047c0a28c7106fa2e241e4855681e315d40138411015a016c4bf837d0b82094a056c0ad0cde016c13d86b70aea25fc013841106f6016c05684d509da13cc00a837d07922b4426b836101e211f408f891900f2076c1548ace83b715d44bf802708220dec02d80ad09aa))) (q (ReplayFast.packedGroup 6 0x1b5c36a87cf028220e4393886d06ae23020a0ca0507de2eb450285c50ec61f944178c5b0d02219443e81a9091a098440980bb0cda11544f1847504b2185413b814114f917165028aef13fd08fe1ba85970002193c0de82150aea0ae436a87cf047e239444288e3118231e443642b98f9e22444668901121221e415c8844847f00041ba864f037a1b5c2e2889f0f1608fc3178afd16c117161ba86d70002193c10a8575037a165c2e488c710e620fc45081a9047e18242e245c980020dd432782150aea06f42b185c9110220bc43f893b10c917261ba86d70002193c10a81bd0f9e172444b873598f2219a2e4c00106ea193c10a85750bba06f43e78597047e182433c8b9918ee172211fc78b02b208fa10ac2150dae1c02393c8910daa2212384c8e30daa24022bac3750c9e173400087090aea318a384c5cd0baa06f448488c718e622d4478844f06d61a7a2bac64f0b9a281400081bd0f9e15d410a84ca8aeb0dd432785cd00021b5c380857517a51c063b781450d6e13ec1958b5c8aeb193c2e689ff000206f42e682570aea2eb2367c4451769193e1ba87cf000230b4654864f0ede1b6c36786f9911a1b4c44846db920a1b4c48446cf8d62158c2dd86d309951b3632281588d6323f4369890086eb241c56986b1108623fc2b18913188e00040de88cb11fe172c45c838909f60dd43ad88768d63244c2e68c468c9f193c35946898ba62dea341c31b063a0f221ffc42b07fd19c647d88a110e60a2c41f46518d6613b4266842b16f61ada1e6c6750bb504a627683cd0d6618e431d812909a1193e2e98b7b1341191603c80770c89192604e8b168bd719e419bc33710c1174e2178a9e866f19e419b42138d6e08d410942f58c72294a106c5e9041a0bd22e8c8f30db622722ddcc5d132221d22a1c14f0d7913c618d831d16e913a61258348899722444668aef10f111be1fc80010c72179a1bac1450d6e0cac1e4414586521ada094c14502520dd215cc56306ad08fe15c8a55099a111421f823e85730b9427784eb049e267415c44618cf221821fac00107ea21dc0de83b311fe156c465844f111e095c48386970cd9038618e831b01c10fd6195832901c313ec1e440558a36015427680e10d661adc2228baa87df231c4458aef10e50df63ef835986362fca178c5970d6e1acc18e82f086af0a440d4825708dd0cc624688cc840b003c0088736837b14ac0de820484db160c136866c85ef13b413d42f38d2e2cda0dec1bd0d1213ec35b8631197d0bc6304863116c2003c0068011179a1d142dd873685df01e403d862f065a1ae215cc3750022273213dc4fb0d661adc31886a50cee0bcc2668513047f08fc1ff42058a5606f427d86b70c62081413d421589f60852159c631046f0ca435a42158d661adc318821386562dd2102c52b02a6053c26a8689056507be0b685548117188c3c8407d80fa13c4126808b0cb506761fd819c83db0c6c11b41bd8a561aca0acc31d0a621ae2013c0c70071000600081bd10c5000600085d3004e23cc36388f4804f00042e985d902b207b448686cf114a1b344748027156907b6363867710b9009e276802717c6110438041bd8cee05620d7c1af17dd066e02b873509d1056600086c08223084c1ac40ad91fa2efc4774059895611f2000c00110c619dc62b8001015a175445e80590a0224544818517066102b662b87990002174c2ee891700b2146428e844717be092408887b280b3000437c8c570002218c00085d3097606f448b81590b56224c0568059189a1ddc0f78bb500ca05b44b9405991f2240c2ad89150faa1e4c40485970bba0f34223816f0a9e081441484ab119e2a4c33686030c0a097402c86b1162e0d9c050811f0dd101662ad866d04ba097c30184e70dd21c9c0f686e70bea0162056c00110c602b462b411f94fe26ac37340ad800205640de85d309d60b945da824f015a17545128049023e3132056c1bd05ca093c2758bb50002056444989170b56174c47c89030ab6165c2ee8447033605bc2a58047015a0f441bf857f0c12196a0cdc557136a12ac43d8a93132105660008917037a174c0ac8c570002245c0de85d303360b920acc7b3128a056455182db13da1d220cdc7b305b207d44f5819b059d081624384a70d0507b61b384610cda097c12e86e6837b1e6400086f88337132408e8c070e9106361c5835682b32514551874903fa1dd2000cc33000104be11682ca8223189c32d40018002244c2e988f512b6000462b879902221ddc5da885e822b09243138ba68223000448985d311ea256c000879918ae23fc3bb81110a02145c28c851d11960f243c082490c4e22e45d385d506a60d3c2e8884305120bec18a888f155621da088cc570002244c34387990ba623d447f855b022217741288a2500920454591885f04a21ddc527897313e226b40b681db00c90456128811510be047e1728251031a293c4b981db194a28a401d4115822a2a8c3a58bb2822b0b944f5874a82231ddc3d486510c4a189c3b683c9119605a4227834f11da0c5c07dc88f132221da046cb3902221a942698ab101f616d41788374800330cc00085010d7e165c62b87990a2e146428e88cd16ea12342278249011a132c23885d5088e0dfc08f812f10c20a6c08a8350823f0c5409741158a8a05bc02380ad07a102363cc800118ae) (q (ReplayFast.packedGroup 6 0x1e14045808c81c302ac37286fb029502ae055852b0d661adc11a814f10e6174c27d821f0626052a055c21f015630b466380e1028a0acc27d89cc81c302ac07082dd065e1c343e7870906ea0df436a8a0086fb23ac47285f50cf223821bac86d0daa2182197c3251026331a192c52f0a62251216ec0ab198e0d6461640e1998e30b449088b51306038429889348157087c055814505ba1dbc18c852f0cee0cbc38688550dbe217216ec145029613ec1598748828b14c450740ab8cde0b74192837d028a1e2c0554145864a19d41be814505ba0dd43864145916a260c3c486b7028a1a0a1bec3250a5e14c41e3867706f90f1e16e8325098a1c3433a83758cee0f1c1ba8697140a215436f85ba8f0b14c429788c717911316298852f0f12231c1e4800d001e131436f89e6864b19dc38688550dc6213216ec32510260b74297853112b624ec4638784864b087c0a58a330e9613ec19286b69467087c0a5852f0a62284c3a4c3c917961312192c3250e920f2437184c493e316e42c5481b894e127c40d476d81962c520a7c153029e1db44b84873801a21ca4f5c181038507560d481d4933724244cd890e93970f340be81c890db21b447249978cf230aa471c01113d5230633c88f681571acc35b831d129202aa17bc67705ed082e105820090db238c2b1886c910b095c4f8486d91822214436844f132d0216042890d139623ca042c08515aa210a514c8b906d623d250dc015072a2bca500c9090ac6132a39ec73d0c3d26462ad899093ff107c5ff49f18d2e29a24bdc7df12f61ca24f5c00d001e329a4f3c01909b718a426d4785801a1e124f2c90d122617fc5c649db911a1a5c2dd495b86360b74164822f0d6922ce4ad88b30b5a23ba2c9c5c70b25238647086d511ed273649a80e08edb1db426a49cb8b5e21024e0cb5f108926fe47b89c11201247e48f885e8edb109c1ae876c93670ac452e49ab9212157447b4645872e0d7a2a1c31b0c761ae21d7c8bb119a26fc47b424d8c8a150a071c37f075e038a0f3c24d032a079a4adc59b0b4622c24a2ca07126b24d4262493b801e07dc63582c88297052c6574937921e16a447b493390760a4443749218f12331a306c1650c1924162d685af106523b61948ba8918f14bc2988010916b14bc4d848958b7e225244dcae9143522061938880912b18a45b7488180ee1d4243fc42d0862162a3a8c75105a1191e11a864690e7004400787e490e3230c47c8c391571219e2c88a670b1516362c6842f0b211086210855690cb10fc28c865d049e0cfc17285549043230c45888ef10de24ec41d4815856e0b92409c3130d6d1fc612486568dfb1e0c3e287f90df91fae3bd87bd0fe61bf23f2c03d007212123dbc1b503c9167648088f70ab61672097c12f059d1ea606a80068b3b16744ab4777904217d440e477587ae0f54206844a8edb13545cb84d081c7038c242476387f2134a3adc617000e276c3be475184360802361c38b0d851d2e29883270d6d1d26192832716b91d161a9822706991a363468693122d1c3610f870d10be19dc62b470d8e1a087c42f86790cee23d461380e181c213ec503868317e5038607086b68e1b087c386471383ce078c11281c88e1b217c33b8cc68e031c3400f46fb970a2fca372c31b16f91ab60068011001e1d120b3c4b502ce154a110c59f044109be2d1826e8c87055c32145c988a21722351c2e1126d1a063198b4b13661acc29a86808d131acc29286b502ae1a065c284da86af16941ab423d810208f2338c01115f1190e03b8a008b4f14cc32142c38b4e2cf20a0c1410585069e2cf81a68c2b158c30a464f853e1c4a2e4c68b176d17162938afc83b7092c0ed45758a422fd2248c49113cd14460e086fa87df146c359414b87de052a237c67d10290ffe2908c1487eb01ec35643cd85622db217bc9490a221ada179ca050cd904ae3188720815700340088b9507fe01842058b3e812f025c09580aa85e3103c32f4131800e003409842ef801e31fa13dc36b117908160068204825319cc4314055843e015203ec17d00750156000805500fa0ecc0de812905e106f61d981bd121a23a437288a50d661adc31c8682837b0ecc1f7814b0d661adc31d8639028b0c74007800d00222f1c3a8407d80fa32a400081450d460504341414588de01520a0c31b063a13c4007800d00221b4c00c407d80aa0ecc0004055828201f41e6800105de172c13d814105de172c502800100aa06f403e814505ee2f1433b8b9905e62214371887c85e70bcc33842f78f16252435b831d0efa003c00680110e422f3457786970e8d0bbe0a0807d0cea177203ec141000201f42ea85cf18920bbc32883c707de0bdc0a543ef8dc21b8c473414b8296226a17bc76f05ed0f1e44686df11090bde1ba869705ed0dd648286df11c90bde50283c70b7501f60a0807d05e319d42ec42ef8d661a2435b407d8002173403e827b91ea0fd435b407d8002050402a85cd028a0bc403e88e30dc6227a0a2c1450e02252435b86e306562fc43f8407d8002050402a81bd0b9a0bc45e28001028201542e68a050b2e09ec177807d0c1229d40b086e311290bc60de894905e1015602a82f68573233436a88c0847f21e410ac6d510d9050600083750c9e08542ba81bd0f9e165c11f85cb140a050444488c515de21c20a0ca050572) (ReplayFast.packedGroup 6 0x173c60e85d5018603b405882b1008a01e403b815302ca0554524809d015203cc031802b06fe0ef41e083a906ba0c9402a83e70765015602a80f105c613e202ac91909ae01540da8466864b054c20980f28057054c079809d0bae17542e7802b012a0dbc1e88441081e101c5a38677056b24640ec402b82a603cc0aa85d70b9e175400b86770362246401583d1083e103c5a381d9958206d427d84668057005c1b0897f00562d1c48c81c988d206d6228844f117d06c622083d100561542062c0c301da01140628079019619e40d8801716e506c607682b1018a059452480c30192011409cc2670e25031606180ed01620ac402281391492131433c816f0ce606d40038399142e0e4c21781b10026031433b81c903ca094419f86b91232144a0dac0ed098a030c1588045048a0f340f2818f036a0c94063839508f61f9209cc0c301da0ac402280a70152039c0ec809502720f541c98395000e036c12287b683b3005c0c786790e36003c0d8839916e104e604a836f176a019412584ec818703b415880450b8e06dc0618007073613141eb80a7084a26dc4d780da8187171c1588045036603b4061815302ca01c4524839701520f5c1ea840d01e72ed4274806481db0ac402281390b8e06cc07680790a5614bc5da40ed808a0ac409c85c7036e03b4079800707360ad45da843303b209a2219cbb506a50ad609c85c7008a0ad421941b7836e09140f2452f818601c41cb8c0a8a5703b409c85c7056201140d980f304d2132c00380c302a601c41a4839703b307642c84433873610e41e942b581da04e415a85c7056201140d980f3096a12dc1b7803905de031433b852b04d2132c00384330b1914ae2e382d70a3607940db833306a10ad609c85c701da12d425b82b1056a09a41e682ed0a37094461642b58272171c1588045036603cc28d824503b20ad228dc5c703ca06dc28d831d06a1146e5dd875e886707641a942b58b1e001c061878d00e104e615a82b1096a03b425880f30cf2146c4b98269032a01741a9834d048a0c7418c8007183a19dc27c813900ca10e46158b670c720fb45c784328a370ad415880f3096a12dc17683c7185a09443b9854101be0c744d643c78baa30b215ac2b101da12d425b82b504d20bb462b42b58162121c25a84b1056a065c33b8512856b03cc158804504a217542a083cd02fa13b45da818f032e12c425a848701620ad401c867706de144c02285d508860f1c1e942b5832e12c425a84b7090e02c41588045018a19dc28985d508860f1c15a451397da2b04227847316b612245618c42856b063c0cb83d306c225fc2088677056a094432c81e50466072215acbed158230a46158cab056a13ee5c584d911b913b626581e5069209f40e444cb80f601dc12281e5135a0d22262c2b1008a29241eb83d502d610341f7cbb5180601921e3c2b1008a0f1c0638399072a032c01c874d000d0f1e1588045078e07941e6817d064a0e4406281b5000e0e4c0d84325839201ec03b8324878f0dfc058867304a219dc33c83b3985228ec5f641b18072036c0c781b103c50df64bf88070cbe30aa192c3a9002a036a17ac63518550bbe0618165146109ee21284310aad06f633b877882b3114446f414b818e2fac2ca408b84f623e202ec21f00ba0bd40a5808b0a36017435986b70c76188c1e4815913c9052e02e82f50116146c02e81bd05de0174045851b02960ecc65442ef8766022c28d85430b8a053a16ec7a30cad06f6045851b029619340a086b68297022c28d867702961adc3ef8159837a022a0a7c01105dd0516003861712f5023633c87dc80bb01740a2890d09f602320a2c05d120e02343268c5f116a022c28d8650811b01740a5808b0a360f24046814f1341023602e814b07921d2c447814510ee095c16e88cb089e241c04688ff160e244a046c05d02960f2416e8913120e022c28d86b30c52324a02ec08b0a360f1c02e808d0ba61aca046c3c70116146c02e88b500aa0c94046815907de1a6c36d4159811a0564192408d878e022c28d805d116a01541be808d07df18bc43286b8811b0c941e3805d06fa22d45b185630116146c3b7808c86fb017419284fb195901760a5808b0a3601744d0814f10e50176192814b0116017419785c502b31b5c450405d82960df41f7805d098a2f344628869112e158c36681590c12132c578883489972f340458169063a037c42844c5878e022c02e814b06fa0fbc192869b0f9e13142e2872116c231e43be44c590fa1cd444f405d86fa01721f7c08b0a361dbc0a28b5c80bb022c0a5851b064a1acc3148c910b8a0044006800f00b90f1e0a5837d078e13ec192808b0a36204c65643c78e96022c28d881316b90df636b832486eb0c8c35b432f802200340078746864b052c045851b064a2684359814f10e625442158cc90ba625c426a84af06462b9a192c32512120cbc48083750f9e0df427d808b0a36158c654876f09950df619283750f9e052c19789091202158c5ba814509950dd6192814b0e962dd427d808b0a36204c654432f8116146c45a86b30d6e18a40a0432585ba052c54a808b0a3613b44a583ee85bb022c28d86b7037b13b4289414b8116146c1f782350d6d038618d834a81572304430408d8be6276a045c21f01c202ac0458c2d064a0eca045c0ab037a14bc2988a070e92))))) (q (q (q (ReplayFast.packedGroup 6 0x1c30b800b0efa0044007800d006e09440f285d50b861ab45b083890fbe0aac0ef824b09ee1d62125c2ab02de289413180f883cb09440ed8bdf00ba1fb422b80070c2e002c3be821f0792003c008800d007a00dc0f282b10eb202ec50f86ad13f625ac5b041db8022003c00680370c2e092c12881db050a1ab410f82af16c204c40008a370fd90abe10f83c9001e0044006803d0c2e16442e186c700310a16122824b8022003c0068019043e1b1c1e4424784a21754511424584a226a20edc1e505561f7a0d9c61716ca06ca0ecc3190509072622884df13b106ce2f8832e826306cc243800f0022003401b81c9179a123c3ac81d90ce604c20ecc1b303922f342478759055e1f7a0e4c487036f00440078c8a8367003c0068011090e13d464a83c88363111c1e841af952a1d4a0cac0bf018216142c1860f1509063e23d815510cd05d623e887f10ce055424041638142119a099c5ff11b9021e2a785570266021a09cc09d08cd03fe09b841106b605d403240f7952601740da40f391a623742fa88d681e31eac45f40ed960611a4063c8bb06d623da062c0bb092a2c92061c383070e24a203ecb8b11ba1364475404594f20a0c14085230a3e26b201dc15500a900ae1588045005603fc06285c7036e06cc06380650186094438e83cd01da185c0b280f9014e00ec1cb807c81db110c31586588187011406285c7056206dc06180a705de00341cd86790cee0bd42c540c38cee03fc0638065018a0ac402285c7036603b433c80c3072e2f82076c37306de2f82061c677018a0ac402285c7036619e45f080c3008a03142e384b50cf227fc32240c7818a171c07640c58cee030c25b84b500560ac4062809d146205941e380f104a215040638c5681e3030c25b84b51859031e06184b1096a00ac4e180c700f608cc11880550d79031606184b1096a12dc243802b056203141bf83c3077e19e407882510a82067c07989c3048e031a079c0f31196231421b88c281e703cc48988e909c6274a079c44f01e6119c438859b102d03ce2338871137a205a078c1d900ba2fb4560844f08ce2ae42718508818b19e4061813901ee03fc07980c500f612c425a84b7090e03c428d80c7079a098c4da413981fe03cc062807b018612c425a84b7090e00ac15880450cf20fbc078851b00c610e40f280c7079a0f4c5dc817d06f903fe01582b1015205ac51840f38cf200ac02282b102ca03e403b80c3096212d425b848701e2146c1e680c704c60c5c30640c7856201144e581e4818b030c25884b5096e121c1588045018a029c006867907de091406380f18baa00040ec40c783ca299c5108c2c818b011415880c5018612dc06380f1000200ec079861702c619c2079c02b008a0ac407c82450996098c1e640f1818612c425a848701e2173c2ea81d881e3011415880c5018612c425a8487007619e40ec403b856201140f3803b00c9031e02282b1018a030c25884b5090e03dc33c83ef018e07642ea803a818f12d42588055096e0114000803b13fe2f841b784cd081e0f4a01dc2b1008a0944221854107a60dbc01d40c380560ac402280ff0ed603cc4d9809d014e059433b80c3018e03140c78139035e03c410f8001032906be09c80c7005626cc0b280450562171c33c81b700222dc2078c0f1032b25a41ea8775081a079c03241398056011415880ff014e030c4d98165018e03140c78677013a03cc3b5803d072e0d740ca813901e3175c0784139805626cc02282b101fe029c0638165018a00f41cb8011161e04e20cac21f0002133427f8968831f120c1ca8342818f030c015870b031e030c02280f3018e087c00081950496019421c83eb142a0f620cac18f0056011415880ff043e000405380f303ca0f340be803b032a0e4c6058064831f03cc02285c707360f5c21c806501db065412583cc818f087c33b802b008a0ac407f80a7013a1dac07880c70cf20ad2063c2b1008a094421e81e5079a0f5c0be83930075030e33b802b008a0ac407f809d0ed6030c50b842d0846173c2ea85c70bae00041e88361036230a2061c02b1366059402282b101fe029c3b58055018a1c64022802b136605943b580c2818b063c0d7800e8187120402ac53700ba14ea015c67700aa072401580cb018e030c06285d7000203b40798121019a0ac402282e3064a091411881df03b6063c032803906de0fc42634325800e0ccc1cc82d7059e07d40fe806500720dbc52c42e386362de400341c9818a173c61b40f3856202a40b58a4880ab00ac06580c701da0ac4022805503920e541e88c0901da0ac40798a4902d60fba079c2b10152039c07941c98072063c0d7800707320f442118b7680ab03142eb85d500aa05bc616409583b6019202ac02b018a173c62a83610bae030c06580010baa03b415880451492027405480f306de02540c781af000e30a402a81b19582127c234845111ba1b6446c40558a3e06c2015c0c3018a175c00085d50b9e0ac401580c900aa027405480e70cee0b8c19f832506c230a45f6848d03910cfe21d8441000e0c540794325808a03b406286770bae17542e780b107a20dfc1d942e380aa027406180c50bae0004078c5d50b9e0ad202ac0c50bae175407682b100aa2922015c0c50bae175407682b1008a00ac4bb805582de19dc616400180ba0002015c0c50bae) (q (ReplayFast.packedGroup 6 0xbb6574827e8257128410f888f11221c9c37c86d70d7e0bb40954045895e0112176c21f05da223a26dc61b12dd0bb636b86bf10fa0bb4449412b90fa224c44485c502561ad43598525001504ae317812a803705bc00d4045854601120bac39d02e90bb63c482ec87df1a041f7438788520e1a25cc6690afa09d2196c16f05460d42176c3711362171439042eb89420baa114c4b904510bae448848700ba1e9a150c2ed0c4624fc5c280cf0659051e128831913860a8406f814705d50a8618c82a10695132e04e809a898b087c44744b980ba1a3a25bcb2107222f044ae44a59122128633b884a891f05a42aa4175895605d201bc497006d09360a8824c8243123c616411380ba3062038c11300e1046608c807081a7034c03840a5814a01c2053c0a700e1047608e8070802b005409040138026048206cc01301b1036e00980da892b182435a448f8d820ea65c083a8841f0d4c107834c890f1a342d58890874f11fc24284ab074d10062008a9d0bdd10ce24f8466844b09fc11283a8844f11b429f85030866310a107c227041d011606680448877243c345880f0867017446c442581621bfa20fc31306990b8e5ed83170b220b8c13e8bc288270c9c00744078f7e101c48441c78462071a207c5210d6510362998948880f1a5446e43ff8c7218ec00743ef969627540ab8b6700a90f9e22888d487c7114446943d788a220da1e6ca05045219b21dfc07900ee192a176cb0b05da0acc00c409b813601c2176cbf3052f0dc435b40cf8d6a055c3594039819e00e2114cbb111161a6446b4161851205844068811052e0a4c418822910720efc36486df108e21043b783590632169a114c82b0452211c35f83e28453058414b8831102220ac144831906fa2104369884505da08a41a5437d85660ea20b0c82b02c220c436b83e282c320ac1e6883902c2211c35f86c7108a0df4420416190560f3441c867f0512058442086d307c505860b783db02c20c74007843f0c5e196c19c83d682c305bc1ed83710ece20cc1a889bb0d722f4441f86090ca620f42b1833d02c212bc41a43db84920c6c1a843d782de0d341eac31b07a70c74585800e879b1b541f143c9907e17d441d43c786f21ad21e1c61904fd0f06124896687531dbc2e283a884530c643b785c50d6a1494114800e877f20e436486df108e21043b78319164218bc01d828086fb05bc15682ed06a6093c1f3837c877b05bc25a85588767041c15f43a98a4a003a1cdcb7f1702282c007439380ba218a1c3c15700a90df617686a486e314941b84379886201521b9c34d06a6089c04443718a4e003a1aec42d02aa003a1adc1b90b86226a1a1c6250c4e003a19fc7050bd10cbe31a8a56864b0a844dc42f58a6a003a173c56514ed002e18e831b00150ad66068912831f0e840bac47d0a3e12040c7847c81af0bbc1578a47056a121c240847d02aa0b9c28f852102ea003c06b82e3155e170431b8647054a0a6c1b88c4885df206c2504175855e05d42e38a47090e0ad424080d308fa0554177801305ce19dc17a837918562f642f442f5801e070c3a04175890e0ad40ba8a4685df170417142e78b7a0b8e43f8866856b291c1ce82af97d2209425288b8850b2fac1d1800f05ae0c4408c82ca84e30c44007426f90520a4c43d407590ea0a4c41140738b8609440f0407180e201d4039800e8497188432c84070bcd085e222865483ff07fc3608799041318842e18a26840b0b6c188834e83ff24540ff86210b8617a42f3865505ba289c203857707ce1a941738a9715c507fe43181e58cee1b020f1c62d0c56003a0edc5550aa6111c25c41d9954e145449341b7835210da0d9c62b0fae27520d7c39b0fa5065e2998535073a164c0074195841202220a7c017193d051624d89f682630a7c539403d8c522a6a016c5210d71006e158899e80330cac0074011942e1dd2007c02d13f20812006c00b16c200440a28bdf001a003c01e801b04960062016c14517be003c00680110036006401e800b03662d8200dc14517be002c26d8b6080170044007800d035e087c1e4800b0d7e2f7a005c05d0fda114400d400780161ca410f83c9000e00440078617001a0a540ca8b5c80370044007800d13f21cdc2ad805d0fda2a545ba868b0cda04c426f846506ce01743f681310022003c00689f90e6e17fc0a786031606181438b801b005a17d419786230bce17a41ed83fd0b92018c09181ff0dea27843ad413d8d2a259200ec1a9052216942c0866904ea09c409e85650b0a159c13780bb017e29f4373801d042d0656144829103b21d52005c00b16ba087c1e48a950dae2dd20a2ca9516ea087c35f83c88017002c10f83c90fbe19dc49a400b8022003c006800b179a065400881450016076c5e641458d4e065c0a781cb036e15143ef814512e627a406f41b7801606dc5e64197843e0f24363819683b7003c00687e4832f002c5e68011001e00340cac3ff0fc9002e0ed8bdf03ca002c3ef403792c6168422b8981071227ec28781948017003c0068011003201743f68457000e185c005877d043e0f240988717006e006c016867705562dd4345819703c6165c1428b6112c619c42e786ad13020e244fd850f032a15941364285801e00340088019007a092e30b8b6511c5065e0078011001a065c61141e583b62f7c02e87ed08ae) (ReplayFast.packedGroup 6 0x1f6c36486cb0d8e1fbc03f87e680e301c403242b189be275a041c2b115ad01fe12287fc80db01fc041836b00d9138e22283db063a13cc00744c78a020982040c081043e200420dc8490d7e2012040c08103ab21244024081843e200436a87ef0dae1f9c26387fd1012019c034804f00d60134028841b0efe1694040807f06fa1f8414881d4898f087c40084bf90921b4c40244bd8be21bf2256c6d30cea201220dc41b0fb9125636b8494893318a41e4441b8836122424ac6771009122633c80068837212420d87dc88d7200433987dc8837201420d87e70dae19cc400441b8ce6200436a86bf1012104c3f7438f922e32244df41a38ace068c4de841b071d118e0b4854d087b0d0c32d442b855a27ca210c3fb102a067220ac37f05fa026a006c6e500190ff6290854307f9104e31983c8801b0f242e2863900190ff65bf83e98b8a003a1f1c3db06e10f2e46d86d711310f2635a86b306360dc21e1c8db0daa234205ec5c506861b9405e4159849205bc50683508273018c02f84fc826b213c0948917120624540ac81350ed20b5c44982570cda156c33c88f8826b056426b83c3119e0ee426b8135014e0194208840b0272131c45e4139825224542518138878704a448a8b17013a0ee613483b38cf206621d7c67907250e7e43d8291108d0d561f98858869f15843ca4339854a290c140420582d20812196c5e90bda10ac1fe40b5817202d4494432b8d6a29b435941438172050a18ac901121e182c48442f5839a0a9400742d585aa04bc26884d30852003a16ac11b128d084618c82a302de0cb41a6821107850b0610f8ca8857f142c287870684d70e2424c882c84ab0dc40bc4229938220ea0e5c52108fa108412a41a5846a32fa0d0c6b3046e0dc20bdc67710f102260b4834d06a20ba4044417988261ada0b9c52314c504fe12b83cc800f1a6c1d78c4b000e05e2079c53305e9001e0b9869b075e312c35f8c4d07d21ebc00383c904a203cc18d831d133a0032079c25101be29340b48445122213cc00640078d360ebc62586bf189a0fa43d783cb0d360ebc625800703962e4435f8c4d07d21a7450287af01e604fc12b8c6106262684477826b039620844a684470c122444274413f800e2814336805d07c503ce34d83af1896001c35f8c4d00ba03cc34e8a0512a6001c2fa88fb0ff21f1434d83af18961afc62683e90b66095c630831313422fec24a801c800f1a6c00384f08277284c05ec3710d6501b62d683b8800f05e4003869b0f5e1b5425683150a4e0ce2003c7af000e04c41cf4007800e1ebc34d834f0d7e313431484e907d1001e3d7869b000e128418a400785f61ebc2e183c90d3600041a7832b17fa08a46308257000e01b44d281a5062a23c430282fb087a1a6c02e831d01e6003420a86fd05aa0eca036c8f10c0a1e0c630822905f61a6c5fe843d02760ccc02e80f3021201b412b82bf0582269413986a105aa05ec05e813f097e12f41aa8796800f1a6c5fe8c6104ae08a417d843d0d7e313402e831d01e6003420a8007021209cc15f82c1027e1a842f084be800f17d43f9877b0f7a17f412b8569134a06940d0800702160b5415f434f8d360d3c18d8314869f1a6c18a87af04922f44488839f0a8e11141a78bb502e50e7e34d83e886571a6c195839e887b180c2fd88f086571ebc34d843d06320cac0bc8c4a887b263c3d741af8c5606ba0bcc6d702f1108e2968529001d0cae2df88ed0c52260c4c786550656108c44a43cb86fa2ff2098c1e308c604c21d7c67302e50ce618e8bd08263078c3f8800c807709642b540078bfa17d43f54001807600041e4821f18960a445fe84f709ea001c09883190629001e27a80010792087c625829117fa13dc144839118560ebc18c83cb07820ce400343e991c21b5431f43cb863205bc35a83790edd0ebe000839f843e312c18ac6bf1899032625a8764807705cc000c861108a00045fe82910ce6312a000cc2b051213d427b821f0076000436e80c916ea0f040b78c56839b0c5418b800e800300ec0e684f509ee087c625871f000230ac10f83af073d00060e6803b09ea13dc10f8c4b0e3e0334000439f985631341448909035e240423587ba80032334615843d189a30ec144821f075e06bc32a839f191200040cf80f304fe143417d86ae875f10c41308c56873f30ac48481af188100ee615828909ea13dc18c89c3072209fc098803b067318bc35a403b94ce2dd435c83db1222151c01d41cd89ee073419c84e3122d0ce627a84f718560a2410f804b039a0ebc466839103c6312c4d58339054a262c13f800f016206fc362839f0796122447543cb9176312c24b84f7051230ac27683e907961bfc07943399176233424b839103c61c7c47b821f17ba303c21f865b067232dc0638957051206145668268839b012c27a84f7043e07341d7c13113de0c6462b41cd843e312c38f8845120222ec1d781cd0b3913de27c884509ee229a27cc3c909f2227414a8b8c89f30f242fa88a109ef0a5427844f589ee1ddc27a83c889ef211441384f5853213c610f8c4a89db2ed41a6834b02da093c03244e986e21ae2271cc2b0c521ad461584a1112223dc484862900ba03cc203831909e22ff412b8a6908ae233429986b2894318a4597414d8d460a6c18689b91262026604c814d0025026604c814d0029))) (q (ReplayFast.packedGroup 6 0x3c3c58c56804f0ab40088269026a018c00b8677096200ac33e80e708fa120406580e9007e009c33c8b7101020f4420483730b820d340e38a9d0306179c11680f318a1020621c8443001e11dc2ed403f86de30241e84011826a018c01583b3030a064c0bf817d027e099c09a8061036e19dc00b84b10422020401582ad01fa004c06d82cf01e60c6c0f6812b04ae065423d801117761652008c67d09622e442ed81e500220d2401f823903ae08a20cac1ed096227142408b9106fe02b40c886e50799064633389a707ad03f60b280cb01f904fe0bf8193026a01840db8677002e12c4108802b0cfa11f43b68b77125e004c00782cf18ae0dfc18d813f0d7a199c1eb83e70c122bc20b5c30f059904fe18d86bd036a18ec09f4035881a00d209ac017032204d4156819501e60c6c0e9816b00ca09041a541e589621204077801083a703cc18d82ad069906665948198832b12c401582ad08fa1db450d847f0732003c33c878b06360dec22583d901de0d241208b190d79064600b84b1005619f40c88165026a074c23e8195073200d20e9c16b00ca0ab4079824101c106560ca839d1595039e07382688323005c25882ad03a60e541cc83c5004e040408180cb0152003c032824103220c7c1a441d38cee005c25882ad0cfa315c616847d07b603ca0dbc6770cfa017462b4027814e009c07e41b59112221c0db882e81cf039c2404195896211f200bc677002d058602e82ad05ae263418981e513260d2c0b2824f002a004c05383b88283088c0ca4017802e01740408211036a00ac156816102de12d40e981e500fe1be412b866d04062ed41748441067a0ef42928371081605041a88b190bce1b6c2b187890d61080e02e8373041e0d3409c831f06e2154a0f2c2d7083d058601583ab0cfa30b415c86790e9e058438486290b820caa0b0c04d005e058447085af0ab606a400e85830c120e2c1108357165e1c9a0b0c8450daa20e200bc017026b19dc06dc67d18ad005e33b8231055a079433b8255088208fc0b08215077a102c25a816f1826155c03180db0caa0f3c13d835d0a7a03f409a86210f86005c403413584c6080c1df83970b12060c05340db847e0ab40f2867704aa11041de816f096a155c26b80630422020401585c10546027407e80b102aa036c09a8a71025508fe15682150cee0954220816f096a155c1de84d700560b5c1a68311001e10c432a85cb047e0274151cb17119e1afc4664255896a2ed40f2816f00560ab411884470eca058427e8679015208fa118c67d0d81079633e823104c2079211fc26901fa178c60e82ce84630ab433e85190a3a003c10a867708f10856223815884230ab433b8879042208fa0bdc45109b210ca040c081052205ec0408291042a0204148867710f20ab410841d382de074a108c16f0d7e1b4c43d887503a70f8c1304161896a05bc19e8159069a033c1b88c6502ae14f2087c16f055a154c08783bd0a3e11040078bb50e89033e223833d02b2032628f8523001d02060158160807b05bc06440358f16003a019c3910063078c5de402f8f4200bc3ea821f0f9a19dc35f87d0805f087c3e6805d0f6a11443d0823104aa00c43d880350f820bac3d08081043e1f3424f803d0f3a033c3d282910f4208c402e87b508a200cc01785af0ae2074a067c0310f621e8401a87c104221eb41db87bd054617043e485ff019d0a8e01a87c1076e0a8c3de43b7873a2aa42de863d0b222f5443342118f4208c402e87b508a2087c10887cc807b00f43d042eb8f72148456342a3980a1f1433b85f50fa100f601887b1006a1f0415185c7180a1f1433c87bd0be200f43e442a3846201743da8451043e1f3412ac7ad0423128c1088464846301743da84df019d08461b58080841b0df410841d585460c6453941678d661ad45c280f2821f148c0b340cf8cee1f4201ac21f0f9a00cc01a843701021e82046c5e903fa0832018c21f0f9a00c401a8a3a810319e43de407f85d61e9c34c88dc80db123425188aa80d7230c40e898910dd01a60fe81f50232043c1f8806480cf19bc45740518ce6214a027c4d90939013623580810fb601ac034806700a201340278255011a1fac03685970b5a166c2d487e90fee1ff40ea87ef00fe1b8c40487e70c52260c4c78251019e29444d641d5809e0144033806900d6013404687eb00da16b43f485a90ffa111c04087db0b2e09143f38655009e0144033806900d6013404687eb00da16a43fe859b0fee18a4365880880db01b425f87fc80db013c028806700d201ac026808d0fd607543f386e30fde125403641d5846207543f742318836202412a83b704620f4a1dbc0810fb6106c40482450fd2013c028806700d201ac026898f003626843bf846f076d01b603687e884ab12f43f4806d0fe612b43fe83e904aa02043ed825112f21f721f4c4bd0fd202043ed806b00d2019c028804d009e0fa42e687eb00db128c03643e987d212f433e87fd095a17621f4c0810fb6170c3fe86c70dbe20243f783e90c7a1d82279ca0304e50fa637087e70f120fa225ec06b00d2019c028804d009e01fc40481d50fde12543fe86e1095a1f9c3f584f30dca12f2279c80907921714035806900ce0144026804f001e18e425e449581021f6c12282558fce12543ee41d58daa075209dc13b142618bc12a407f8102) (q (ReplayFast.packedGroup 6 0x17424382b707e60fe42f282d1059e2e1401681a501be1f1c007832109a2135c09b8a5f0462016c17c809b015e0e4c3438a0905990be610f805d090e1cec17c8687075e19ea17cc21f033e247c3328917114e0c0443c42b789aa087c02e8487056e10040f282e585ca315a040c05d090e0fec2698081056e09fe10f891305ca127c47541898992179c02e848704fe0474264811b03120174243827f023a132408b842f05f109fe264805d1016121a0f9c08100ba121c0f9811d099217ba0f9c05d090e24b404084d70cc607cc1fc899509aa233428082cd13be026a0f9c05d090e2c34007408180ba121c1fd827f0236020410f805d090e09fc17e83fb09ae198c3308913126e11941b080c703e61914480427f84fe23341fd805d090e198c4c285010636055c16580ff12b20d7a18dc98500ba121c3fa842106f109fe1fd827f130a16d4211427f87f60174243811702360bf4040827e85fb046c08b83fb056e16d4032893d001d09fe487805d07f6121c48b88f704fe0be617e8411056e019213fc37f07421664480427580ba121c13a827f0ec6134c016835484ff087c058805d090e244c13f802d07f2265426a8b05119909fe10f805d090e02c448982d110b207ec20584d50a02108c4f188cc84eb09fc13a809d09ae2caa13ac09b00ba121c17c802d130a09d416881fb084509d613f88cd00ba121c331809b130a0be401682cb01fe09d217ccb2713090b3610f89130c92233213fc05d090e134c1f982d50f8e218213ac501082a11c2138c691098508de253846508ce02840db410d8632043435b823704fe08cc07942378d6608dc079426b80ba002a105c257016e09d20bfc17f041508d611c8c01059908c609b82f8844f06040998a2e825304a448a41cf87c20f740e741f1897211d201ac03506b203ca01acafd006904b6096801280a30544440400b844e014400583c311b9021e22384ab010d002e429800b1132014446d86d7065104ce11882d081e31e7c19640df846a055c218800e8017002c42940718bce01a60fd81f500d2003c1f683f500e100b618782708017014446d83290266236435f88df0016126446a400b8266236402888db06521afc46f837d10d600b430486310c4618bc46b800b001e158c0b480df15e220da016c13311b2014446d83290d7e237c1be886b063e00b419e813311b2014446d83290d7e237c016831d06360df443581a903e220da016c13311b2014446d83290d7e237c1be886b063e1ae4274802d0a0222fc1ab881901e209ac0d488ad048a20da1abc2ad02de0f6a078c8bf10d6014446d881901e228e4530433d85f60c4c4d28882863710fc222800f176a1e2c18d824916650cee12882ab06950cae30180da84531e242e283c90c7a003a099c13304510ca633b88dc863f0c7c429828900a2236c36986bf0796236446f837d10d60a4c1488819106e05bc00d825112e6138c5da431f80a20f0a175c0c915910ba612889f2857f193c00842b9868a0d1c13442a384a20d2c4b98a270292078a13dc55b157508f611e8b6484db2a0c0034267873a25b204ac43f088a29345da8973029205b44d68094831f12ac0c7426582de0a7c16b830d0699063e1ce85c1139e063c069848084c718ec07942558536111421f81cd09d904ae007843f0a3e0b1a00fc107003e04ac387417994261034079817882472fdc242410d8d6e2e941e340918122048c086424189b2276208cc119059508fe475807d093908f62f48239845627aa101c20311cd08c60968098845b228c1468874845319e446941338cee04ca113c67710a5081632d843f088a081400742238d6a0e1c2f3422180f601dc02a4215851e2502108c5c1088e1952107c0d30fb1080e11388c880330ca400c41ed903a126c46141e5823a134a0ecc26d08e9074e08180ee839f03f4067402f805e2782026c02f009a0afa05ac02f009a02d20e3c04d005e0762061c02f009a030a00ec02f009a007201bc04d005e00da0dbc02f009a2bda0dac04d0c0d047e017811e833701340cd4195805e08f20c9c04d005e305a085c02f009a042a0c8c02f0abd060e017804d0add0086017804d004105f60268a7c827f00bc53f4139805e2a6209ac02f009a2a9a002c02f000904ae01786f0821f00bc3754103805e1bba07ec02f0dcd03d6017804d124d03be017804d0e0d03a6026802f0e05039e017804d0ded01be017804d00dd015e026805681c3013437a40db809a1bb2067c04d0dd1030602680c0815b013449540818686179a01fc90514f620ea013c5f511ee26ac0638572802f073c4474011855a005c008803f0cee19f4013805d0d81009e00b80110cfa009a01fc4b1019d009e33b816f096200ac156810f0272033c360837312be11045da401180222ed400b8677036e12c4156867d04ca03f40408027020600fc19d800f17e6315a040c67d1859009e2588443007e003c013824901de120423f83c5142214e201fc67d16f2315a013c67d001e0f6c62b4011836e19dc00b84b1042200ac156867d026a00441348027073a0e541cc80a70cf200fc07a80e908fe0204056853518ad02b600783db0a7102060318372807f2e441bf803f01020594065810081030184009800f025e271c09580ad04ae06440dd83cc807f00fc23f810102ca14e4007824901c100fe33e80cb08f6) (ReplayFast.packedGroup 6 0xb861c2850b146905ee4548295108d041e083817b11d5078611782b3176a093c231835283bf077c0f085d500910b6e04c801484972a041258a6b10050b5651681ad0aca040a0d6ca2d0b0215fc0d680c285a32d3449685e7045a07b40d1802d001e0b6c08c42c58c6a0b12166c11b068601c2164c22d047e0792162c22d0bcd0ade01682ca855f0a94157411d823a002a0d0c6b7034218bc00c40638f2a047a02fc06300be09ca15ac0ff03722762159c22f04620192157c6bb001d0a9e0b481e28547046c126800a84c710fc11f855480cf019c08340a7976a1114163401585462e32009c0150026029a115c2630456003a0b1c4e502c50a8e2b682a180ce13c214fc38b15710a1e3368add04ba042a079c09f004501a603482bd0cee0e6c61540698132001c07984f101e600d4453840d003226840344223857a19dc14382bd0446263c4cb4223803218f40d0867904d630ac00388f7035e088c45d428787de0a06319868881e703cc17b427f89b21f8a0e5c4af039509d60df82ec844b026400341bd84d606f2001c59f0005009e2ef802682bb0a6c11240898b860222076c45101d9050e0ae814280e324b40384273897613f2009c4bb0025005625d801480171344005411d823a002a08dc11b0015098e296800a849b1474005423f8a32002a119c517001508c6277800a845f13ac005422d87f2002a115c5290015089e1f5800a83db0fec00541a387e6002a071c3ad01c5000e00181a2804f15b4013408985560a8a035c1ed00d501de03b8088844712ec11f41438a1e050a019c5c10065071e34981c6836f266c08340b58b6e2b6a029c0530169051e1be81468047008c0db421f85361b720a7c409029d07b60f680de822308b4088412182420b020e0c0990381084e49b810684030cc408341ff8d62039a0fec71f020d07ce4fa812881e70acc07941e5899a002a0eec4cf0015076e26a800a810b087c04240fb843e03ea00bc21f002d076610f8ab68243087c09041c5843e076a0e0c21f03fd035e10f80d68373087c15741b3843e28a20d2c21f14a9067610f86c08313087c6144181843e315a0bfc21f148d05e610f8cac82cf087c6164151843e29120a6c21f0f3104de10f88428267087c474412d843e229208bc21f120d044e10f88768223087c4864107843e244a07fc21f117103c610f88ca81d3087c41240e7843e23fa06fc21f11e9036610f85dc8183087c48e40bd843e0cd404c82b481570f9426040a5843e331a04cc0990c461acc0b382228137016c4808879132223da02ac0350132188c4c181b316a2015204cc0bd02760a82046c0e90c0a041c067407f892e0e240ec405d811a23aa028c0511856087c028805d0276026403f8c4a8133087c028867a8103087c489805d00161404079891b14ca233203fc14d000e229c034c6e311d5014610f805115d60c8c03f8287045605fc517828108c2017435385eb0276026c5c581b903ba0a9c2bc82ef06c2020407b846480a30c8c03f828700a2060411582c50ea1014603f805100d20c8c1438587167501a603f8099064601440ee82d1050e01741268069038a01ec5b54051843e026403f8051064a32a2028c09906460b4403f8287014a01441268b6a80a30c8c03f8287014a28640e0800f00a20dd2052c32300ba01e403d8069038a18f443f8b2c813301fc04c817902760c8c14380a5013608cc1108b2c814b0c8c168805d00d205441ba409b838a18a44f885b9165a10b43218b6e8133087c09d8325198d0206079847f165a12141dd862f089101fe191805d00fe04cc164407f80fe0c8c02e8081045e2cea040c7510402017c04c407f8646017404081f700fd020660f806880ff19e403f813b066d01fe1ba821f00ba0c8c1138b53016214040aa80f301b20a7c42f805d0016246c532885080fb0174005805b00fa2b72034c2c9025a0b4202dc05b080e017461d405b80b6002c34580ab043e020402d884f00d2188c319800b0d162404489843b0b4201fc1ff83270c1219842bf86b700b6002c345884f00d218cc4808263119a0e2c10f805b00161a2c466884f00d218cc480891307fe18243c786630a02149c48d847118360e3406084728103016c005868b109e01a4319890100fe0ffc19388790102016c427800b0d1621e403483ff0c7205541094081843e18244898939050d01a62f3805b109e01fc03480810ee203cc1b8842900aa0c9c35a884e8103016c040807f00e301c42f4406980b601a435e884e80d3087c02d85e700fe17a40fd884f064e003c1f683f701e2002c3458b2d10f2244c18988a7051a109c17d808100d2199405288cd04e6250c058809b104d029633284f28137029404d40af8c3e039c39f408d843e244c466891b1649020602d892d00fd016e02e848700b6020408e81fd0bd2016c02e84870102047408d8117031227b45988065001e04444e3408180b606240ce405b811a017402d80810d0e04a41fd84d3130a1404243866305a20b2c0fd80ff0226108c1af8959119d023602d83fb09a6261406f879080b7087c02e848700b60b3c0fa82e505a9016e02d805d090e02bc02e808d0d0e218a057cc210f8d023602e80af00b6121c331886105be1f1c17083f3011a079426b827f09aa07cc2338155099502be02d805d090e0b6416d83f30bde079413f827480b7)))) (q (q (ReplayFast.packedGroup 6 0x1bc18584a506020bb417e855b000a0c84570831d00220d6403f82fe800b0af403782ed0616166c2ad805705fa0c04252832705360d641008329069e097c4918181033a095405680050206043c396813500b2143416a83230c3a184407783e5021209c202cc2bd06160bf42ad8923064e043c002872d020608041ac811f03c202bc02c80e4823f0d4419281c703d20d4a057c55b124600f418e8afb01de069c15b40ad87161b0c3548ab880df0af402b86bf0da6240c3c988cf112623e42ad859b00de21ec0568829002203dc03f88bc815b095c24d80bb0652116c22c894316b2087418281ab015a05f42bf882d0c2602ba037c2bd0d7e23e4481855b1126015c467819d03020a6c07b848d0d3e0d3c3018367011601bc26b811f0c0a0ca412f8793046e0a1c2638828823f0af40f0800680df156c1a7879306ce047c194825f0c0600f44148605019e139c11b40598a02069202bc057030205340ce8059094a0c8412b82ed0616156c180832706522d5416981ab059604fc38a824505fe0d54103834080b3015c35f8903112623e443d855b04ae0cc435f889300ae21ec12b88f91206166c2ad8793033a05340c0832900de26940d5813f0e2a016445e89570c0a0d02037c8f91206156c196859b0f261934182830300b222f40d685f5083201ba0b9c2bd000e0aac128809503c2123c1bd40a3857a08cc0b782ad095e07842a94059857a08cc00384ab088e0dcc08a855706f60d1c0f04057857a06041c4830b094a0c04176859b029a0674363829b01460c7425382bd0536028c18e82ed0616156c18083270a7e05cc22882d5069e0ca412f805905fe03b41aa84db0142081c02b4059857a0b54228829b01460c7412a855b064e12ac1b98245011e011c1e883610ae611a410380a100b206d4280861103a505ce15e829b01460c74176830b0ab60c04193853f02e60bfc0638355040e03541a88371064a2c741c185f702ee047c38a872f1512062a06ac2bd02e60a6c06a4389829a0e2435f88f887130af40c0829b033a1afc0518793112620a430282d9070f129c22884df16060d3c04f8236870b0af412a829b039e0dee21e800682e70af42558173011e0bda16cc2bd000e0a6c16c81e102290b6615e829b000e03560f080d480071c94001416b85b2290208cc11903f605aa173c2e7006d07d60fa82b286870c4c4d042f3875230d20a4c391068501fe2d1807e810f111c04382f3029226821bcc3d500350cde18083370d7e0bf418e894306410dd6130816f04a603221b9c169088e0bce29184ab0aad046e188811a856f091416540d584660b240f28b0903da121406a87ff01a508d609680bd0029076e16681db045a0ada102c07b0c4a081208ccbe5046a16541978be7179e00b408c405b80b60bca055c05b015500be02d802e80c7016c031404d80b6013202fcc3300bd0a1e02d8286820f30cc0834273986609ca05ecc330179026e619809a84f7016c13d407f80b601fa040cc3301010146619805080fb30cc03e405d9866017201dc05b007503ee02d80fa869f016c1a7437198660e3a013cc33004d0006619800086d330cc5d0436580b62aea18acc3306290d7e02d8a68824330cc09042e780b60b9a076cc3301d9031e61980c686b330cc65b41b7986606da1abcc3313550d56619859c842730cc109411f80b6047a100cc33040107fe61981fe858330cc160435380b6100a1a8cc3319110676619819c831330cc0c440e59866039219ecc3319350ce6619875c866f30cc64e40a5986602920b3cc3302cd07f661981fc829b30cc0a6433180b6254a196c05b08a90cae02d8adc8653016c336432798661e3a192cc3312110c8e02d86ae864330cc43c431f9866229a18ecc33104d0c6e619890e861730cc4804309986623aa180cc33122d0bfe61988ba85fb30cc46642ed986623da165cc33108908ae302832a825f0b34165812f005a08ac11681da85530ff400342a385460b3400582a905d90be628681448497092c00342eb8b86001c3108a2685bb215c064421b9866104c61541819866060207ec21b000d028e0b783c105d5015e02b80cf0e6603f4051836507060ec208ac4ab088e07ac2ac811501910b4602d8b36842f08cc56341ef8c4217042238a23042e0b741248065056605b40f7826305c9086e31082d08237046c151821b05650b0e3108210841709442e1897c80b730cc02d41d18c6e1e6a0cac02d001e05a41a641838aba143417f818303a5064e12b81a9163a250430a820b0c26064c0ca810f030e074214ecae1098909062288240839f05a418b8350831b07341574163839a0ce20afc1ed03b5042e25188b68157143437f89c90d5d024657383a6803314941b88019053900be228846506ce119c4b082d50cda095c01787110e56024405540f382c603ca057c41d015d00be3358b13005d018e228804102be042c05a846505861014031410b86d20d8c031c063019d01362fc859b0bee11442ae804d0ae611a423281270aba00840e7818c809b0d9c0118103021613840268adc831f123425188cf031e22f20e9c6910cda0d3c35783090616074a09ec45104ae04f20bac5c102e90bde119847c85df08cc23f42ed847e003a172c24d001d0b56228836d09b901be077806f0e7a0b5215dc4570a1a2a320e9c25f0576253c1f083df03a5) (q (ReplayFast.packedGroup 6 0xdbc10740ab908e0a6441440a782e20b6203bc181000a0a2401f80730d7e09ba039c2bd00360ba4039815706662ed4222815880e70af405382e8807f0af433c8251070a060201ac2bd03c20b22018c2bd0f52087a002c005007e1294018803505fa01cc1608167057a104c33c826b08ae0d5c194825700ee0c82039c2bd006200fc01a82fd000a129433c809904d60d5c1b2825704460c8201ac005006200d4160822902cd00d601880050c5200d420780a4806b00d4018c2bd000a00c40ce803f094a0534180818100e619e417e82ff092e0c9c17680ab0642095c5708a71017e0d64063832913ae11a40c881270e0102ae15e82fd05fe125c17685ad05362b94165804b015a02ac22b850d05c21bfc1a783810162027418e80410432014a04ec16f01f2027407640ad85fa0bfc24b82fd016a031c5d1403182e20af401f8073033a05340c080050602129401883210022095c19b403185da0d6410082fd064e00cc01b831d064a0d7c12f825d0bf217dc11b803103061384067403189ae00cc2e08079006101ce01f83010d9206040a6819d094a0014056832102e205d417f84a304ae1934180832705da16b45aa8a71033e02c407280730596012c030831d0166031c22882d506522a2409c873080e70af417f82ed0b5a170c155807315c60614013832481cb0af4176817505fe08cc1778485095e0dfc18e8049018e16c416582ab0e3902b615e817505fe011414d804904160b2c2db80ad0b720392056c175008a012410582cb03720c7417f82ed018e16c41bf80ad01da0b5405080ee815b0af405682f7045e0acc2a58bb5049e26d203bcbaf057a09ac4e180770162124c18440ef818e0bfc176864d064e0c74024809f04160b2c544872f0e62064406d82070e7101de03b82bc81cb1bcc17182ae807f0af433c803f000d01de14d831916ae01dc51e40e3857a0a6c141898b090a0c5c28840bb857a0ab4215816f0492093c131834d001e054c12680f9034a02a436840b5857a0a6c12a81a5049a08fc17a40ad857a08cc14d82550aaa05a40f18087055e13b41138684810f2f6c091403f807e05e401f8099029900fe002803f00b70674140815080ab01b4026c6bf0087022c15888ce807f001402a803f009a1afc45e808b08a2137c4fe403f807e09ac0ce403f857a06f401f804d000a010c31085e70bd200e41d282390b29010e1048004807f0af4326826b009a00142bd846d041200fc0c086d50d7e028c11988f9117a211c045882901ae010405a84350c062acc1da841701c61cbc0ad87230aaa010c26b845308c900e615e829b00720b140b1404d809a05e415e8679057a001402680870446004413580bb015a016a05dc39d0176001c319823c8177171c6028006815b104c003405b80b60ddc2ff881d118603144374039857a0a6c16281cd043e242c15282af168a06fc007803902aa057a043c19d009b05c4002804d0586001a040c5c1026101e60b4824d038901be15e8247054e25ca026c2bd030202642444037857a170414d8275150206bc01883970072087a002c03700f2020417e8005009a129403782c1063a126c13584570616018c19080bb04ae07c41944063857a0c2c5ab83a900c501e601b804d000a01bc18584a500f20b02040c005006e12940b8826b08a201a404d407986360c9c135808700fe01ac17f832101020bf201bc2bd0cf200da035c16f039500de0268179009a01bc002826b0d4e00dc17980ad00f20ff407b806b157901e60268c34806f01e402680c100de001413586a700fe02bc4ba82a900da03dc26f85ff08ca0da443788b106c600dc47740af91e622dc08581c880ff0af40b782ad063205744c34079809a0304037800504d61a9c04382f3015a01fc4ba8601015e03dc03588ef070e207a035c5ff103a21bc03c88c300d602ec25c40af87fa30d2056c04d000a09ac47988fd111a21d42ad84b2810f0af4008802b0419020612b82e680ff01345c9406f809a059a031c19f062a06da02dc203119221d40a28822809b00141358099010e0c2c252832501020c7c05680af0596039418e804d00b60bfc02084a90b4a158c193806f00c5016e18e82cb0b4a0c7c04c83250ac60c9c135844700fe172c17e895504ba097c0a1861502fa29bc2bf404d810e039418e830b015e0b2c0568081063e001404c83250ac61294193826b05da013417f84a90bf2018a026c2ed063a0c2c16585a501320c94193826b00fe0bf422b849b009a016a072c171010e0c2c05782cb015a020418f8005094a0394145832081cb0bb42d28099064a0c9c135857504020bf44aa804d84ba097c02640af815a021c185800501320c942b184a504d602bc2598320815f0af400cc019034102b60528081810e0c2c00284a501020df4190825701320c944aa826a8103021c1858005094a020417f830904d6124401a82fc810305c41858081063a0cd404c8325064e193413582ed0b3602b416585f9015e0c84442845f08ba064a057c2bd05360432056c2bd01320c941358147027a0c82040c2bd0022270c0ea876f01620884040408782e20894002407f8a42021a026c615009901e644384b310dd01be11d820703ad001615e86790009018615e816f055a12bc080405980f208fc58081dc80af0af414d806102da08c42768263039900160a682bd00ae) (ReplayFast.packedGroup 6 0xa6008800117ca1d0c02c80970bc60152010c00100220014119800b089a2b9c08e8485074600b400781f700f500760218071125a0462002c05900ed000e0068003000e1b4c000809902f204840b381ff10821e1c18980a9068621d427488c90c120072001c007033a000c00286bf002205fc006884711f21e4c48188290156233c26f8cab162e156c1b683670142027c010802916d2258c11580f4800b053400080430152076c053818080070534236800d0022000400286bf108e23e43c98903105211442ad84a70d3e0ca4302860316060dac05080930046000c070400d800e02bc0068099058100360038099001a059a057c14d000e00fc0008043015206740c080ad84a208140ca40a9861e07ec03d402b82e2084a008c02b00220b02052c1e10579027615c82bc812b0cec15e4089812a0af2043c0890579020e12a82bc80ff099415e407b96360af203ac42b057901b642d82bc80d7263415e4069850a0af2031c0d7057901760f382bc80b30a6c15e405584d20af2026c2df0579010e16b82bc807f0aac15e403d855a0af2015c001005604ec00880a480670acc151402b8022053200fc2cd054607d4167401384660792008c2bd0cf20004008801f033a0af415682d704d626341898b1b0bc60504134834901520594009401f857a000400882d7003e0c4c0418166803f0674008c2bd00020ab416b801f02c200ac1808011009600cc0c0816f0856094c1a6831102560bf404380ba80230af40008161002209940c0402b857a000400f8161055a0b5c015804b006606040b7842b04a60d34188812b009a02ea019c2bd00020b5c0fc806d02de018412980cb025500ae15e8001003e0ab416b8011061a00cc003816b14560ee450e80ea803f0af400082ad05ae0ba40c08019857a094416b898d06262492002c2bd05ae04ba000c2bd0cf200ac0028019007a05e40028001003300140158019007e02b4002802b0032018c01f4019803200ac1604019857a010c00c801e80870294015c2bd0cf20014015805d00b2007c02a82250085017615e8679057a00ac00f826b000a017404e89c3041a02c4066830909260bf202ec02b003e0014034820d00ba01ec2ff89328003000400f406982ce017600f802b000a000604c800080570af433c800500560174650801f013617fc112807480570af433c82bd00d200ac02e801f04d601fc25282ed06420bfc12b80af00d60bf413d821b061502be228827f061101fe15e802b00d2007c13586d3015d01a615e802b003e09ac04c83790cf207e400382ed05fe09041844063844a007a02ec2bd0cf20af400f807f028e2ebc03480c9057a270c058826b00c60172064c2bd00fe007c0a3816707521eba034c069003d01fe00f84b700fe059a056c1110bfe174203dc87505222102021c5ff10460a64420401f833a053400f8043015a001200fc07b0086007c00282890302006c04d817105d5006e15e82510b8600ac00d82e9176a111432b82f103c6055c0d2407b8086001403d80ad873e1afc04ec2cb05220c8203dc2bd003e170c128807b013a05d402480950cbd0276002804300f6026c00f817104a2170c1258005008601ec04d801f02e209b204dc32105260c7203dc043000a0a240398180808700140218289003e0d6c01e86bf02f5010e15e8679003e0014144818100ee2b9403d8301015600cc05a818f008501ee00f800515ca01ec35f805480f7007c0c086bf057a00cc0638005051201dc17e80b502c618ac03d8ae5009601b412a809d13ae135c0d2835d0e82274413e86c509da1f2c0a78000810f109404e4077857a063431583a30a3e2744071808701a62c7c276405585960a6418e401f803e053201fc31f051a0c8201ec31f052a0b2a00fc2bd000a0a2401f830b003e0c7414c829305960c8433c82ed0b3600f40c082bd0cf20c2c18082ff04a2073c12a843d064a1eec0cf81df030a0d5201ec03f000a007c18e8299059609140c0401f857a00fc25280050512007c1908291059619e40c0807306b2026a00fc03f0616001414484a5003e0bfc1808181008a02d415d82fc803f0af406e830b064e00440b882ed0ab6060415f8261007a02d417e820106b2140426b829f06522c5c195825f04ba007a01fc005007e015435f80aa80ab0af40568077019219e402a40c9815a01dc0c0845102de1d9c0b885010d7e240c3c98893119e23e42ad848d053e00f426b816f0ece14043028603050d02fe15e8bb509da09cc0e680a9067e178c13440ad807e001405f80ac81770af4124824f014e0acc05d86cf034902fe002803f0512060403b817100ae0e1202cc83b0532207202bc2bd016a015c124824f014e0acc03281c500f20d14007822703ba016404b83b8816b0af412a816f0782029c2aa822f05662ed4127842a814f08fc172403f857a029c01f867900ee1afc481889310f6233c47c825704f5029e15e8679030202d415e8251048a012404a80a702e502d615e803f0cf2094403b8181000a0a2400882e9176a02ce1178445034a029e126837a80ef001403b80a7015b1afc1cf40a7857a01dc0c08005051209540538171011e036400083850caa09243128030811f0af4022804709560dcc04781b1015a017c2088bb504e606644cc40ad857a12ac1b9808f008a011c0d881eb0eae03240e68aad09da))) (q (q (ReplayFast.packedGroup 5 0x119405c836d011a0caa00cc447077a052402c80bf0816179a00bc00100220034228818101ce037c2ad80fb0002000c06f845109be01640478045002500460008003001a06040738251070a0042009c00105690046000845101be156c07d400d8002060400680010302039c06f855b025213140088113002e004c09b801905a203c200cc00101ce005400083070146085407440138002005400080110302039c06f855b002603c422780fa802700fc05280730466004c01a800b03da0242008c0010302005402c80b50106029406a8079087a094402b400d803e0052004c0010029001e00089a28007019c000c003001200ac0b880090002006404c80510642001c09d830900220034314826b063a0c7c00181fd05da16b417f80c505fa099c0cb8a4b033e1af405882fb15fd00660a6800d82e20024000800709420c04021800303fa0bb42d682ff00de1b24184400982e200240018085044a002400186bf03e500260b8800c800f05c400180c1001208940a6800311662e440608001000e091400c40078012001c0018b910182000402d81808013000c176859b0615000e0b880030012008418d82c102ce08a418582ed0ab617c4008800100d60414189831d094e0bb419280a9052e0c94135830900fa136428085050a06141c5c3802f05fa00c419040218022000c18e84a70002002404c805104d61144190832500760bb409d8309020e13642fc80f3157d0026004814c803f00cc026801e8013000c0148339000600a4192807106020bb40c0800908a20154165835f0bee17e4010802d0641008600184510a7e1934008831d094e0bb4193825904b60be411b82fd09c205d401180db16920bfa004c53f0c9a000c1ab832500220c7425382ed064e000408d802500aa0c8404d82cb065a17dc2fc8009042e008417f80c7004e135c02083b5030e119409f872e8013004418e84a7064e0bf41ac803b046e066c09280a1001100a6034819c804b00040218025005101a603880010152010c001830100220c743108181003e016c016892d0642070c17c82fd00d21652038c19d005a000c185819d00e20c94180835103020bb40088b1d067a067c01f825103be0614122802680e3000400182ed0ab6010c1808011063a0c9c0c0801f08a200b4190809b06520cb412c82f905fa0b7402d82cb034e06a44a689bd0d560dfc13b80b1016e120c06184ab05fd016e0548043007e02b2016c001008600a418680948007001c016805b000500b6112802c80ab00040218086805b1afc3d98001029a010c0c0819d0d7e000c0088621038202a43208033125a018c01484df03862afc04585c115c5) (ReplayFast.packedGroup 4 0x1c0f781d90102046c07d400f8006002c0088007007a006c007804b017601d40598242801f00f4223826102b2029a005c0010022001c0ba80df001a06cc00a8001002e04dc003801300c605d407f82330c42179c11681ed0346090c00c800b0566093c0e8806d0cb6003c2a480d105dd006600080e915ce12141bf85b0802f001c0ba80130092170c12880890cbd004e119803d02de12bc1638553088a0acc121824f13e500461358180801b000c00080df000e17d401c8116800f000416d8006801301840588278800f05c40a6800101be04a4073800d0302001c00481370b3e004400b811700261fec0894017800203c4286878101fe004c089801713ba03a200bc0a9008600f41308b670329004e0218059061a01fc3a18be506960d342f1809701390046000800d0302001c0048011002a0004001845109be037c009804305ba02a401e82c7087e0652008c00100860dd4023801509560dcc223804301520b7408a800f0aae017c1cc816d00ca10440d840098002016c00a40078002060400680e701be156c09484c508a2004409b801701e214343c080ff0012001c00c80fa800f000409480f10a1a039c06f859f08a203a40bf829f000e11c41c681a70dfe159c02940078002000c00380e701e204a428680df09be114430d861d0dfe)) (q (ReplayFast.packedGroup 3 0xc00382a10c42003c10881b301fe002c26f800501e2122c55f40058002000c00382a10c42003c10881b30016137c006800300020a84003800f05d6188400e84c50422012c04c8129000a044c03080090196067c19781bb0295003e00082a101320602002c001000a04b405e82a0801b018c55f40058006000400382a1006e06cc07f800b09be001465a80f0800b000400382a1006e03fc06f800b000a013c099400b800208d4000800304d604a4003800d0022002c078800f01d2004c0248015026e03f40008113051e0a7200ac0070b8600fc128808900ba1974159807903c5004e0018001001603c42278011001a) (ReplayFast.packedGroup 0 0x3000205c40c4400382e2000416d814d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h64 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4009,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),Z1905,(R u54 Z2768 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4080,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u122 Z3092 122)⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,Z1541,Z2382,Z3380⟩,⟨(R u65 Z830 65),Z1748,(R (R Z2616 u59 59) u179 179),Z3928⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4027,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z2833⟩,⟨⟨(R u42 Z434 42),Z4097,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1406,(R u42 Z2236 42),(R u54 Z3178 54)⟩,⟨(R Z628 u69 69),Z1572,Z2414,Z3613⟩,⟨Z900,Z1786,Z2652,(R Z3947 u26 26)⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,Z1191,Z2048,Z2853⟩,⟨⟨Z493,Z4124,Z493,Z493⟩,(R Z1454 u157 157),(R Z2301 u173 173),(R u64 Z3266 64)⟩,⟨(R u7 Z706 7),Z1624,Z2463,Z3854⟩,⟨Z942,Z1831,Z2679,Z3967⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4061 u26 26),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1237 u26 26),(R u42 Z2122 42),(R u57 Z2923 57)⟩,⟨⟨(R Z550 u140 140),Z4140,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1513,(R u42 Z2336 42),(R u64 Z3282 64)⟩,⟨Z758,Z1693,(R u57 Z2497 57),Z3910⟩,⟨Z999,Z1869,(R u54 Z2710 54),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4084,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,(R u42 Z2224 42),(R u57 Z3110 57)⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,Z1549,Z2388,Z3388⟩,⟨Z858,Z1754,Z2639,Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4031,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2837⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,Z1411,Z2243,(R u64 Z3219 64)⟩,⟨(R u70 Z661 70),Z1578,Z2419,Z3663⟩,⟨Z907,Z1798,Z2658,Z3952⟩⟩,⟨⟨⟨Z189,(R Z4048 u26 26),Z189,Z189⟩,Z1198,Z2059,Z2857⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,(R (R Z1476 u89 89) u125 125),Z2311,(R u64 Z3270 64)⟩,⟨(R u71 Z720 71),Z1634,Z2472,Z3897⟩,⟨Z950,Z1839,Z2684,Z3971⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4067,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1316 u89 89),(R (R (R u42 Z2141 42) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z555,Z4144,Z555,Z555⟩,Z1518,Z2353,Z3318⟩,⟨Z775,(R u42 Z1704 42),(R u57 Z2505 57),Z3914⟩,⟨Z1019,Z1879,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1097 70),(R u70 Z1949 70),Z2817⟩,⟨⟨(R u1 Z373 1),Z4088,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1384,Z2228,(R u57 Z3117 57)⟩,⟨⟨Z610,Z4164,Z610,Z610⟩,Z1563,Z2396,Z3445⟩,⟨Z876,Z1772,(R (R Z2644 u113 113) u123 123),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4035,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2841⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,Z1418,Z2258,Z3257⟩,⟨(R u70 Z670 70),Z1585,Z2424,Z3690⟩,⟨Z926,(R Z1820 u164 164),Z2663,Z3959⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4053 u26 26),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,(R u57 (R u42 Z2070 42) 57),Z2892⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u64 Z3274 64)⟩,⟨(R u71 Z727 71),(R Z1638 u128 128),Z2483,Z3901⟩,⟨(R Z973 u148 148),Z1847,Z2690,Z3975⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4071,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1344 u59 59) u155 155),(R (R Z2191 u59 59) u171 171),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z559,Z4148,Z559,Z559⟩,Z1523,Z2363,Z3323⟩,⟨Z786,Z1725,(R u54 Z2560 54),Z3920⟩,⟨Z1035,Z1884,(R u54 Z2754 54),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1120 7),(R u7 Z1968 7),Z2821⟩,⟨⟨(R u65 Z405 65),Z4093,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1395,Z2232,(R u57 Z3124 57)⟩,⟨Z618,Z1567,Z2410,Z3545⟩,⟨Z894,Z1777,Z2648,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,Z2038,Z2846⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,Z1428,(R Z2273 u106 106),(R (R Z3261 u125 125) u128 128)⟩,⟨Z682,Z1615,Z2432,Z3817⟩,⟨Z933,(R Z1825 u164 164),Z2674,Z3963⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4057 u26 26),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1231 57),(R u57 Z2078 57),(R Z2908 u118 118)⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,Z1509,(R u42 Z2330 42),(R u64 Z3278 64)⟩,⟨Z735,(R u65 Z1670 65),(R Z2487 u128 128),Z3906⟩,⟨Z978,Z1851,Z2694,Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4075,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1348 u59 59) u155 155),Z2203,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z574,Z4152,Z574,Z574⟩,Z1533,(R Z2376 u106 106),Z3351⟩,⟨(R u1 Z800 1),(R Z1743 u106 106),(R (R Z2590 u113 113) u118 118),Z3924⟩,⟨Z1043,Z1892,(R u54 Z2760 54),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1054 u69 69),(R u54 (R u6 Z1915 6) 54),(R u54 Z2770 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4081,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1372 u89 89) u123 123),(R Z2221 u123 123),(R u122 Z3093 122)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1545,Z2383,Z3382⟩,⟨(R (R Z840 u89 89) u113 113),Z1749,(R (R Z2618 u59 59) u179 179),Z3929⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4028,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2834⟩,⟨⟨(R Z442 u26 26),Z4098,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1407,(R u42 Z2237 42),(R u122 Z3203 122)⟩,⟨(R u6 Z638 6),Z1573,Z2415,Z3642⟩,⟨Z902,Z1789,Z2655,(R Z3948 u26 26)⟩⟩,⟨⟨⟨Z163,Z4045,Z163,Z163⟩,Z1193,Z2049,Z2854⟩,⟨⟨Z501,Z4125,Z501,Z501⟩,Z1457,(R Z2302 u173 173),(R u64 Z3267 64)⟩,⟨(R Z709 u143 143),Z1625,Z2465,Z3866⟩,⟨Z945,Z1833,Z2680,Z3968⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4062 u26 26),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,(R u42 Z2124 42),(R u57 Z2924 57)⟩,⟨⟨(R Z552 u140 140),Z4141,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1514,(R u42 Z2341 42),(R u64 Z3283 64)⟩,⟨Z763,(R u42 Z1695 42),(R u57 Z2499 57),Z3911⟩,⟨Z1001,(R Z1874 u5 5),(R Z2726 u181 181),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1089 70),(R u70 Z1940 70),Z2807⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4085,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,(R u42 Z2225 42),(R u57 Z3111 57)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1550,Z2393,Z3390⟩,⟨(R Z866 u26 26),Z1760,(R (R Z2641 u113 113) u123 123),Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4032 u26 26),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2838⟩,⟨⟨(R Z469 u106 106),Z4103,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1412,Z2254,(R u64 Z3220 64)⟩,⟨(R u70 Z664 70),Z1579,Z2420,Z3665⟩,⟨Z913,Z1799,Z2660,Z3954⟩⟩,⟨⟨⟨Z190,(R Z4049 u26 26),Z190,Z190⟩,Z1200,Z2060,Z2858⟩,⟨⟨Z507,Z4129,Z507,Z507⟩,(R (R Z1477 u89 89) u125 125),Z2317,(R u64 Z3271 64)⟩,⟨(R u71 Z721 71),(R Z1635 u128 128),Z2474,Z3898⟩,⟨Z951,Z1841,Z2685,Z3972⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4068,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1322,(R (R (R u42 Z2143 42) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z556,Z4145,Z556,Z556⟩,Z1519,Z2357,Z3319⟩,⟨Z777,(R u42 Z1707 42),(R u57 Z2506 57),Z3915⟩,⟨(R Z1025 u5 5),Z1880,(R (R Z2750 u118 118) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R Z1952 u118 118),Z2818⟩,⟨⟨(R u1 Z376 1),Z4089,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1385,Z2229,(R u57 Z3118 57)⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1564,Z2398,Z3472⟩,⟨Z880,Z1773,(R Z2645 u123 123),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),Z2005,Z2843⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,Z1419,Z2266,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z674 70),Z1586,Z2425,Z3696⟩,⟨Z928,(R Z1821 u164 164),Z2664,Z3960⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4054 u26 26),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1210,(R u57 (R u42 Z2072 42) 57),Z2895⟩,⟨⟨Z516,Z4133,Z516,Z516⟩,Z1481,(R (R Z2327 u105 105) u125 125),(R u64 Z3275 64)⟩,⟨(R u71 Z729 71),(R Z1639 u128 128),(R Z2484 u128 128),Z3902⟩,⟨(R Z975 u148 148),Z1848,Z2691,Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4072,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1345 u59 59) u155 155),(R (R Z2193 u59 59) u171 171),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z560,Z4149,Z560,Z560⟩,Z1528,Z2365,Z3324⟩,⟨Z787,Z1731,(R (R Z2565 u58 58) u178 178),Z3921⟩,⟨Z1037,Z1886,(R u54 Z2755 54),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2823⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4094,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1402,Z2233,Z3158⟩,⟨Z622,Z1569,Z2411,Z3548⟩,⟨Z895,Z1778,Z2649,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1174,Z2042,Z2847⟩,⟨⟨Z484,Z4111,Z484,Z484⟩,Z1439,Z2276,(R (R Z3262 u123 123) u128 128)⟩,⟨Z686,Z1616,Z2433,Z3823⟩,⟨Z935,Z1827,Z2675,Z3964⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4058 u26 26),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1232 57),(R u57 Z2080 57),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨Z526,Z4137,Z526,Z526⟩,Z1510,Z2332,(R u64 Z3279 64)⟩,⟨Z739,(R u65 Z1673 65),(R u57 Z2490 57),(R Z3907 u26 26)⟩,⟨Z981,Z1852,Z2695,Z3981⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1354,Z2214,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z575,Z4153,Z575,Z575⟩,Z1534,(R Z2378 u106 106),Z3372⟩,⟨(R u1 Z804 1),(R Z1744 u106 106),Z2594,Z3925⟩,⟨Z1045,Z1895,(R u54 Z2761 54),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1056 u69 69),(R u6 Z1920 6),(R u54 Z2771 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4082,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1373 u123 123),(R (R Z2222 u105 105) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z580,Z4158,Z580,Z580⟩,Z1546,Z2384,Z3384⟩,⟨Z845,Z1751,(R (R Z2619 u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4029,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2835⟩,⟨⟨Z448,Z4099,Z448,Z448⟩,Z1408,(R u42 Z2238 42),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨(R u6 Z648 6),Z1575,Z2416,Z3645⟩,⟨Z903,Z1794,Z2656,Z3949⟩⟩,⟨⟨⟨Z187,Z4046,Z187,Z187⟩,Z1194,Z2051,Z2855⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,Z1462,Z2304,(R u64 Z3268 64)⟩,⟨(R u71 Z714 71),Z1627,Z2468,Z3868⟩,⟨Z947,Z1835,Z2681,Z3969⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4063,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u122 Z1314 122),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R Z553 u140 140),Z4142,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1516,(R u42 Z2342 42),(R u64 Z3284 64)⟩,⟨Z771,Z1696,(R u57 Z2502 57),Z3912⟩,⟨Z1002,(R Z1875 u5 5),Z2742,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2811⟩,⟨⟨Z368,Z4086,Z368,Z368⟩,Z1382,(R u42 Z2226 42),(R u57 Z3112 57)⟩,⟨⟨(R Z601 u5 5),Z4162,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1561,Z2394,Z3412⟩,⟨Z872,Z1763,(R (R Z2642 u113 113) u123 123),Z3934⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2839⟩,⟨⟨(R Z472 u106 106),Z4104,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1413,Z2255,(R u64 Z3221 64)⟩,⟨(R u70 Z667 70),Z1581,Z2421,Z3670⟩,⟨Z916,Z1804,Z2661,Z3955⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4050 u26 26),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,Z2061,Z2859⟩,⟨⟨Z510,Z4130,Z510,Z510⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R u64 Z3272 64)⟩,⟨(R u71 Z723 71),(R Z1636 u128 128),Z2476,Z3899⟩,⟨Z953,Z1842,Z2686,Z3973⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4069,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1336,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,Z1520,Z2358,Z3320⟩,⟨Z781,(R u42 Z1710 42),Z2541,Z3916⟩,⟨Z1032,Z1881,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1105 u118 118),Z1958,Z2819⟩,⟨⟨(R u65 Z396 65),Z4090,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1393,Z2230,(R u57 Z3122 57)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1565,Z2401,Z3488⟩,⟨Z882,Z1774,(R (R Z2646 u113 113) u123 123),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),Z2011,Z2844⟩,⟨⟨Z478,Z4108,Z478,Z478⟩,Z1420,Z2267,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z677 70),Z1587,Z2427,Z3749⟩,⟨Z929,(R Z1823 u164 164),Z2665,Z3961⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4055 u26 26),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1212,(R u57 (R u42 Z2074 42) 57),(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,Z1491,(R (R Z2328 u105 105) u125 125),(R u64 Z3276 64)⟩,⟨(R u71 Z730 71),(R u1 Z1658 1),(R Z2485 u128 128),Z3904⟩,⟨(R Z976 u148 148),Z1849,Z2692,Z3977⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4073,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1346 u59 59) u155 155),(R (R Z2194 u59 59) u171 171),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z564,Z4150,Z564,Z564⟩,Z1531,Z2369,Z3327⟩,⟨Z789,(R Z1741 u106 106),(R u122 Z2581 122),Z3922⟩,⟨Z1039,Z1889,(R u54 Z2758 54),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4025,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2824⟩,⟨⟨Z421,Z4095,Z421,Z421⟩,Z1403,(R u42 Z2234 42),(R u64 (R u54 Z3160 54) 64)⟩,⟨Z625,Z1570,Z2412,Z3553⟩,⟨Z897,Z1780,Z2650,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,Z2043,Z2849⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,Z1440,(R Z2299 u173 173),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z703 7),Z1619,Z2434,Z3824⟩,⟨Z937,Z1828,Z2676,Z3965⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4059 u26 26),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1234 57),(R u57 Z2081 57),(R Z2910 u128 128)⟩,⟨⟨Z527,Z4138,Z527,Z527⟩,Z1511,(R u42 Z2334 42),(R u64 Z3280 64)⟩,⟨Z745,(R u65 Z1679 65),(R u57 Z2493 57),(R Z3908 u26 26)⟩,⟨Z986,Z1860,Z2697,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4077,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1365,(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨Z576,Z4154,Z576,Z576⟩,Z1535,(R Z2380 u106 106),Z3373⟩,⟨(R u65 Z821 65),(R Z1745 u106 106),Z2610,Z3926⟩,⟨Z1048,(R Z1900 u69 69),(R u54 Z2762 54),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1935 70),(R u54 Z2777 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4083,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2223,(R u57 Z3106 57)⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,Z1547,Z2386,Z3385⟩,⟨Z849,Z1752,Z2627,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4030,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2836⟩,⟨⟨Z450,Z4100,Z450,Z450⟩,Z1409,(R u42 Z2239 42),Z3211⟩,⟨(R u6 Z651 6),Z1576,Z2418,Z3661⟩,⟨Z905,Z1795,Z2657,Z3950⟩⟩,⟨⟨⟨Z188,Z4047,Z188,Z188⟩,Z1196,Z2054,Z2856⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,Z1468,Z2306,(R u64 Z3269 64)⟩,⟨(R u71 Z717 71),Z1630,Z2470,Z3896⟩,⟨Z949,Z1837,Z2683,Z3970⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4064,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u122 Z1315 122),(R (R (R u42 Z2140 42) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,Z1517,(R u42 Z2348 42),Z3317⟩,⟨Z772,(R u42 Z1701 42),(R u57 Z2503 57),Z3913⟩,⟨Z1003,(R Z1876 u5 5),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4016 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1095 70),(R u70 Z1946 70),Z2813⟩,⟨⟨(R u1 Z370 1),Z4087,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1383,(R u42 Z2227 42),(R u57 Z3116 57)⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,Z1562,Z2395,Z3417⟩,⟨Z873,Z1768,(R Z2643 u113 113),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4034,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2840⟩,⟨⟨(R Z473 u106 106),Z4105,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1417,Z2256,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u70 Z668 70),Z1584,Z2422,Z3689⟩,⟨Z925,Z1806,Z2662,Z3956⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4051 u26 26),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,(R u57 (R u42 Z2067 42) 57),Z2891⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,(R (R Z1479 u89 89) u125 125),(R Z2324 u105 105),(R u64 Z3273 64)⟩,⟨(R u71 Z726 71),(R Z1637 u128 128),(R Z2482 u128 128),Z3900⟩,⟨Z954,Z1846,Z2689,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4070,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1339,Z2185,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1522,Z2359,Z3321⟩,⟨Z784,Z1720,(R u54 Z2547 54),Z3919⟩,⟨Z1034,Z1883,(R (R Z2752 u113 113) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2820⟩,⟨⟨(R u65 Z399 65),Z4092,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1394,Z2231,(R u57 Z3123 57)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1566,Z2409,Z3519⟩,⟨Z886,Z1775,Z2647,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,Z2035,Z2845⟩,⟨⟨Z480,Z4109,Z480,Z480⟩,Z1427,Z2269,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z679 70),Z1614,Z2430,Z3756⟩,⟨Z931,(R Z1824 u164 164),Z2667,Z3962⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4056 u26 26),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1229 57),(R u57 Z2076 57),(R (R Z2907 u118 118) u128 128)⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,Z1508,Z2329,(R u64 Z3277 64)⟩,⟨(R u71 Z732 71),(R Z1661 u161 161),(R Z2486 u128 128),Z3905⟩,⟨(R Z977 u148 148),Z1850,Z2693,Z3978⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4074,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1347 u59 59) u155 155),(R (R Z2195 u59 59) u171 171),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z566,Z4151,Z566,Z566⟩,Z1532,Z2371,Z3328⟩,⟨(R u1 Z795 1),Z1742,Z2583,Z3923⟩,⟨Z1041,Z1890,(R u54 Z2759 54),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4026,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2830⟩,⟨⟨(R u42 Z425 42),Z4096,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1404,(R u42 Z2235 42),(R u64 (R u54 Z3172 54) 64)⟩,⟨(R Z627 u69 69),Z1571,Z2413,Z3555⟩,⟨Z898,Z1784,Z2651,Z3946⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1190,Z2045,Z2850⟩,⟨⟨Z490,Z4123,Z490,Z490⟩,(R Z1451 u157 157),(R Z2300 u173 173),(R u64 Z3265 64)⟩,⟨(R u7 Z704 7),Z1621,Z2435,Z3825⟩,⟨Z939,Z1830,Z2678,Z3966⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4060 u26 26),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1235 57),(R u57 Z2083 57),(R (R Z2911 u118 118) u128 128)⟩,⟨⟨Z533,Z4139,Z533,Z533⟩,Z1512,(R u42 Z2335 42),(R u64 Z3281 64)⟩,⟨Z751,(R (R Z1687 u105 105) u113 113),(R u57 Z2496 57),Z3909⟩,⟨Z998,Z1866,Z2700,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4078,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),(R u64 Z3070 64)⟩,⟨⟨Z577,Z4155,Z577,Z577⟩,Z1537,(R Z2381 u106 106),Z3375⟩,⟨(R u65 Z824 65),Z1746,(R (R Z2615 u59 59) u179 179),Z3927⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R u54 Z2764 54),Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
