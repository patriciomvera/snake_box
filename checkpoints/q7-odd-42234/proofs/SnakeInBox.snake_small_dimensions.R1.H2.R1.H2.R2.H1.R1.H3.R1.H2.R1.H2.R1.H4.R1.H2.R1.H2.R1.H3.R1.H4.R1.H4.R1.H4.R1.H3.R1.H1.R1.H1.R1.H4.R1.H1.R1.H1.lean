import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2432697 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 576530579479838782) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 123157382692916) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 122610379350219)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 1736816) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 14564368533) (lf 69826572574799))) (node (node (node (lf 873787397950718084) (lf 70927023808625) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371806279240076607646) (lf 68725987057693)) (node (node (lf 5570207763) (lf 3227941) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 14630649946) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 123710025212065)) (node (node (lf 101715094446217) (lf 12483338298) (lf 101715094446217) (lf 101715094446217)) (lf 252231819058266134) (lf 990906280989769924) (lf 66528037642281)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 122609976533143) (lf 1076488969238724782))) (node (node (node (lf 1237127) (lf 141304358969569) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (lf 141300197695665) (lf 53332690034775)) (node (node (lf 86321931657363) (lf 3211583) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 3837319128084159971396) (lf 6913024067)) (node (node (lf 120407194837147) (lf 917509) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 16040714443) (lf 1925227)) (node (node (lf 106113677910169) (lf 117657945423896) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 66526963769369) (lf 2040037))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 117661166649416) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 84023517438318590189256710) (lf 3211601) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91880723694654925561987088) (lf 128107132035209) (lf 56631493189671)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 136901614297269) (lf 114912858317001) (lf 8389484621)) (node (node (lf 3615787041520735256611) (lf 119858042454056) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956079) (lf 136904298930377) (lf 8389615723)))) (node (node (node (node (lf 548883) (lf 141304358756543) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 12080513076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 122060556427466)) (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 119861129461846) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 1843297)) (node (node (lf 18143619751945) (lf 1089543) (lf 18143619751945) (lf 18143619751945)) (lf 31339638579237) (lf 5436448837) (lf 66528037642343)) (node (node (lf 6375612447) (lf 10201735192) (lf 6375612447) (lf 6375612447)) (lf 4501284810151336230938) (lf 14295802005) (lf 69826438324303))) (node (node (node (lf 303109) (lf 70927023743041) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 12214829110) (lf 127004935774371) (lf 127004935774371)) (lf 4722659250934311747616) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3309863) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 7969822186296669536392) (lf 13422862408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168998) (lf 6376005711) (lf 128108608659625)) (node (node (lf 14966841503) (lf 1187952) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 118761685827734) (lf 8657969263))) (node (node (node (lf 40134926082057) (lf 141304291852512) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 14228652096) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 15436054630) (lf 12819226795) (lf 12819226795)) (lf 3837319128084159971336) (lf 1876069)) (node (node (lf 102815008776339) (lf 1015813) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 8781650092566125297862) (lf 61030076801067)) (node (node (lf 123708011454621) (lf 128653061865496) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 136903762043093) (lf 1876149))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3342685) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 8560262138234951729288) (lf 468430992672604198)) (node (node (lf 6241624093) (lf 1736711) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 1008921229322190992) (lf 7584129069)) (node (node (lf 93469629776035) (lf 128654135607336) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 9150593986187843240088) (lf 8523833435)))) (node (node (node (node (lf 1335429) (lf 140754602934462) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 102266795671606) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 122060489179290)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 3246879176145877762056) (lf 10200743941) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 252230719546621972) (lf 630853) (lf 66527500754985)) (node (node (lf 4228112407) (lf 12215001142) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 52232641470487) (lf 110620845065368920025317422))) (node (node (node (lf 1351813) (lf 70926889590849) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 14228602938) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3260715) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 32437539397651) (lf 14362386518) (lf 32437539397651) (lf 32437539397651)) (lf 104465886920854) (lf 7449731143) (lf 136904835899593)) (node (node (lf 53330676293663) (lf 17046683665) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 53332287348809) (lf 4722875450107657584688))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 125357211287616) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 15704490090) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 468429893160960036)) (node (node (lf 837756402579759250) (lf 1105937) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 62128917192783) (lf 130857655943338)) (node (node (lf 8265006124671624741008) (lf 139648178307096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 123709622509721) (lf 70926620893241))) (node (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 13422788680) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 14832345243) (lf 15033491552) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 5839151171) (lf 8389435437)) (node (node (lf 55528894275619) (lf 139649252048936) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 52233044189211) (lf 8255135803)))) (node (node (node (node (lf 1597575) (lf 70927023841401) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 117659958689846) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 53332555816989)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 499757) (lf 139652339056726) (lf 499757) (lf 499757)) (lf 98530627489893313900199942) (lf 4722803383716721328160)) (node (node (lf 119307817394327) (lf 12080685108) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 14832738507) (lf 62129454227497)) (node (node (lf 10805829783) (lf 1736849) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 423386749323591702) (lf 140203773485263))) (node (node (node (lf 188423) (lf 70926621089889) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 125356808634426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557171377) (lf 1008927827197329564)) (node (node (lf 29138736029715) (lf 3244337) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 7181475939)) (node (node (lf 50031738707987) (lf 15301640197) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813337) (lf 14966989007) (lf 1117020816129425608)) (node (node (lf 53330676293657) (lf 102264782405656) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810909) (lf 48934106505241) (lf 811091))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 136352327729216) (lf 128105521160359) (lf 128105521160359)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 47832447000599) (lf 3162443) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688745) (lf 17046683760) (lf 62125695688745) (lf 62125695688745)) (lf 114912455598217) (lf 15369543845)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 62128917192777) (lf 8389533803)) (node (node (lf 6644080675) (lf 105564391079976) (lf 6644080675) (lf 6644080675)) (lf 69823350956091) (lf 123709622493385) (lf 141303956185305))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 15034122336) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 12684861589) (lf 15436144742) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594008) (lf 12470404365078690807826) (lf 69826572574827)) (node (node (lf 88253503491431971867082756) (lf 109963242962996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96114251522628260181950494) (lf 4501428942933745877018) (lf 69827243532351))))) (node (node (node (node (node (lf 286725) (lf 576530578674532414) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 122610379350171)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 16644735096) (lf 129204361715875) (lf 129204361715875)) (lf 8412634141899923931268) (lf 8265145767599913156766)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 2214846491) (lf 1015815) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 14832804037) (lf 69826572574767))) (node (node (node (lf 1089541) (lf 70927023808609) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 12839366271999406604316)) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 123710025179297)) (node (node (lf 6789122479188201341064) (lf 12885426181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913847318) (lf 1695823) (lf 66527500509225)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 122060287959238) (lf 1144045712696787118))) (node (node (node (lf 1368199) (lf 141304358969537) (lf 1368199) (lf 1368199)) (node (lf 2066251531580122365960) (lf 12483264570) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197695649) (lf 53332690034767)) (node (node (lf 117108257235091) (lf 3244351) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 3246987285079943315464) (lf 6913024035)) (node (node (lf 102814874558611) (lf 1089648) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 14966972615) (lf 7449960491)) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 66526426767385) (lf 2040021))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 119860189937736) (lf 128104984289417) (lf 128104984289417)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 84023517546408279781031942) (lf 3342673) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 6241394717) (lf 12885426183) (lf 6241394717) (lf 6241394717)) (lf 106115288719529) (lf 123709085573321) (lf 8389484589)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 123709622395033) (lf 8389615707)))) (node (node (node (node (lf 548899) (lf 140203773386943) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 136351522422836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 123159664394326) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 53332690051161)) (node (node (lf 3246879176145877778452) (lf 139269) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 29140480991253) (lf 6241787981) (lf 62129454243913)) (node (node (lf 2080595991) (lf 11274616849) (lf 2080595991) (lf 2080595991)) (lf 4501284810151336165402) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 565253) (lf 70927023611969) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (lf 4722659250934043246624) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3162411) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 7969822190145161576584) (lf 1736709) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168982) (lf 7449747535) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 999917878962077846) (lf 7584211025))) (node (node (node (lf 79790579942186610048679940) (lf 141304291852480) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750308872) (lf 117660629778496) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159954952) (lf 7047258211)) (node (node (lf 120407194820755) (lf 1089660) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 1712209) (lf 131407411765419)) (node (node (lf 123708011454617) (lf 10201464856) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787683500) (lf 119311441764505) (lf 1745077))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 128656283091016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953832472922519257092) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3211615) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 10805813403) (lf 1736839) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 1008921229322158224) (lf 8389533773)) (node (node (lf 1351717) (lf 11275206696) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 9150593986187708924056) (lf 8523833403)))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 105565330604086) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 1810525)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 368683) (lf 14362214486) (lf 368683) (lf 368683)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 88520954929301) (lf 11274616837) (lf 88520954929301) (lf 88520954929301)) (lf 270245118056103956) (lf 761933) (lf 57731273269289)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 47834326425623) (lf 140203773485287))) (node (node (node (lf 1613957) (lf 70926889525345) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 117660227125306) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744825) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 15033401440) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 9445746397716005126304)) (node (node (lf 50031738724379) (lf 14630469637) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 7449862223) (lf 136904835899561)) (node (node (lf 35736342732825) (lf 92369177608216) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 66526963769431) (lf 1007715))) (node (node (node (lf 6198790635083801870468) (lf 3195139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 126456722931776) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 47830433718291) (lf 3211591) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 15638241477)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 53331750395977) (lf 15772237994)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 136903762043081) (lf 66527500640313))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907571876035) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 864788446912544912) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 10805813397) (lf 15301640199) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 5839151123) (lf 13429734147099646853164)) (node (node (lf 29140078370853) (lf 100067638165556) (lf 29140078370853) (lf 29140078370853)) (lf 96111964126363120197550110) (lf 51133398278171) (lf 8389369917)))) (node (node (node (node (lf 1335443) (lf 70927023841393) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 68725718605901)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 123159932829786) (lf 11879686315) (lf 11879686315)) (lf 98531217785703672605851654) (lf 4722803383716452892704)) (node (node (lf 101715094462601) (lf 12214255621) (lf 101715094462601) (lf 101715094462601)) (lf 34638307581975) (lf 14027432133) (lf 66527500738633)) (node (node (lf 12819112095) (lf 14362001425) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 396364601467912214) (lf 140203773485231))) (node (node (node (lf 319495) (lf 70926621089857) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 126456320278586) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728441) (lf 995415378645057692)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 15301738596) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 15301910628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136309) (lf 16040730831) (lf 1117020816129425576)) (node (node (lf 87045020344130017658339344) (lf 105563317338136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95507501207548606221221916) (lf 66526426882073) (lf 811059))) (node (node (node (lf 368657) (lf 3260675) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 12885917760) (lf 128104447402121) (lf 128104447402121)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 47832446984211) (lf 3244363) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 16644014200) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906181) (lf 127558718357668)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 106115288719541) (lf 101553310987325458780586000) (lf 8389484645)) (node (node (lf 2886000675) (lf 109962437656616) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 136904298930389) (lf 141303956185273))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15302557796) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 917511) (lf 14832345237) (lf 14832345237)) (lf 9150418326558640242840) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 88255274378863047984037892) (lf 14228553780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 4501428942933745811482) (lf 69826438225983))))) (node (node (node (node (node (lf 286727) (lf 141304358887647) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 126455917625396) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372703) (lf 121510733373595)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 1736828) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 57349) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 2214846487) (lf 1106044) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 121510330671253) (lf 69826438324327))) (node (node (node (lf 73733) (lf 70927023808577) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 12214730806) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260897) (lf 12839492372788972978204)) (node (node (lf 3422740499) (lf 3211559) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 14630748250) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 7969714099905612644488) (lf 12885991488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253416822489110) (lf 5436465227) (lf 136904835916005)) (node (node (lf 12819095703) (lf 15704342545) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 999917878962077846) (lf 1144045712428351662))) (node (node (node (lf 1630343) (lf 141304358772929) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750325284) (lf 139650460008506) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197630113) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3277119) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 15435956326) (lf 16040468655) (lf 16040468655)) (lf 3837283095438648967176) (lf 7181459523)) (node (node (lf 120407060603027) (lf 16643981317) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 16040714439) (lf 7181459531)) (node (node (lf 123708011454623) (lf 125354526933016) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 123709622509781) (lf 2039989))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 123158724870216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3277139) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 7969930299079227113608) (lf 495453140528414790)) (node (node (lf 4093878293) (lf 12886007872) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 123709085556937) (lf 8389533797)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 136904298930329) (lf 8389615675)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754603065566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 12080611380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 122060556427418)) (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 3246879172297385738248) (lf 1187845) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 270246767524986916) (lf 663629) (lf 62129454243881)) (node (node (lf 4228112411) (lf 12080021521) (lf 4228112411) (lf 4228112411)) (lf 4501275802401721630746) (lf 1761367) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 70926889590897) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 105565599039546) (lf 127005338443943) (lf 127005338443943)) (lf 4722659249834531618848) (lf 123709890977949)) (node (node (lf 3025491222364862709779) (lf 3195179) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 7969822190145161560200) (lf 1736837) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352037526) (lf 7449731147) (lf 136904835915945)) (node (node (lf 1318945) (lf 1015825) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 122060220711062) (lf 7584210993))) (node (node (node (lf 79791760533807327459983364) (lf 141303889002688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 119859653066816) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 7822230220957683957892) (lf 3195205) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 15704391786) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 6778806341)) (node (node (lf 120409073901723) (lf 17046683653) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 53331750412361) (lf 15973834954)) (node (node (lf 8264866511433774596240) (lf 136349643374616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864795044787683484) (lf 123709622509769) (lf 136354744402100))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 13422690376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940561512599404548) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3277151) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 10537361557) (lf 14362001415) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 1008921229187940496) (lf 8389533741)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 1794139) (lf 8255266907)))) (node (node (node (node (lf 1204359) (lf 140203706269886) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 109963377180726) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 53332555817037)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 401453) (lf 136353804124246) (lf 401453) (lf 401453)) (lf 56630687883331) (lf 4722803383716721393744)) (node (node (lf 101715094462613) (lf 11275378728) (lf 101715094462613) (lf 101715094462613)) (lf 270246767524872212) (lf 14027432139) (lf 66528037642341)) (node (node (lf 6375858207) (lf 13422362641) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 1105927) (lf 70926889525313) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 123709890928797)) (node (node (lf 84672462880915) (lf 3178801) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 9445746397715736690848)) (node (node (lf 50029859659795) (lf 15033171973) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558581) (lf 14027448523) (lf 128108474212521)) (node (node (lf 53328528777241) (lf 98966247473176) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 53332287348761) (lf 1007699))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 128655746220096) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 30238650343447) (lf 3227975) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 16643981424) (lf 1450033) (lf 1450033)) (lf 128106595147913) (lf 15638241445)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 62127843418185) (lf 130857655943338)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 35738356244527) (lf 119311441666201) (lf 17249018089))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 14363033686) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3342701) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912512144) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 12684894365) (lf 15301927012) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 6107586627) (lf 1957999)) (node (node (lf 55528894308389) (lf 102266661453876) (lf 55528894308389) (lf 55528894308389)) (lf 96114251527134608856825886) (lf 52232909905947) (lf 576529479968194620)))) (node (node (node (node (lf 1597587) (lf 70927023841377) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (lf 98531217821735768159698950) (lf 4722803382616941264928)) (node (node (lf 119309428007063) (lf 12214902838) (lf 119309428007063) (lf 119309428007063)) (lf 279253966913945638) (lf 14832771277) (lf 66527500738601)) (node (node (lf 14966595743) (lf 15033573472) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 423386749323493398) (lf 140203773452495))) (node (node (node (lf 581639) (lf 70926620958785) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728433) (lf 1008927826794610844)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 15435874309) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 13893198023) (lf 1117020816129196200)) (node (node (lf 87046200935750735069642768) (lf 109961363914776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 95509714830349899919622172) (lf 66526963769417) (lf 679987))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 139650862661696) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3342667) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (lf 128106595131529) (lf 1892455)) (node (node (lf 6241361947) (lf 12214919222) (lf 6241361947) (lf 6241361947)) (lf 101717107974313) (lf 101553901283135817486237712) (lf 7181475917)) (node (node (lf 3422871587) (lf 14228455464) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 123709622493337) (lf 1153058409375531192))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15436775526) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 7896026202252887867526) (lf 3342703) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3557187603) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 14832607389) (lf 1106032) (lf 14832607389) (lf 14832607389)) (lf 9150449853405299277976) (lf 14832836821) (lf 62129856897103)) (node (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 4501419935184131276826) (lf 576530579479969886))))) (node (node (node (node (node (lf 286739) (lf 141304358887615) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 128654940913716) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117047) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 17047388286) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172896167501956) (lf 9371954918370892693662)) (node (node (lf 18143619768329) (lf 1105925) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 1679437) (lf 57731273498665)) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (lf 4501284810151336230954) (lf 14832803989) (lf 61030076833839))) (node (node (node (lf 172037) (lf 70927023743073) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 136351656640566) (lf 100616656707747) (lf 100616656707747)) (lf 4722659250934311747632) (lf 12839492374438441746460)) (node (node (lf 5570224147) (lf 3227943) (lf 5570224147) (lf 5570224147)) (node (lf 846773498580123812) (lf 139652607492186) (lf 846773498580123812) (lf 846773498580123812)) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 7969822190145161576596) (lf 13422362629) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 5436465223) (lf 128108608659657)) (node (node (lf 14966579351) (lf 917521) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 122060287959190) (lf 7584211049))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 1122313) (lf 1122313)) (node (lf 3837174991453258285064) (lf 109964048269376) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 117108525703317) (lf 3309887) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 3837319124235667931144) (lf 7181459491)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 16040845519) (lf 7181459499)) (node (node (lf 106113677893785) (lf 126454038577176) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 119311441764553) (lf 1876181))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 125357748158536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3277149) (lf 100615582834835) (lf 100615582834835)) (lf 91882494649641645356941328) (lf 8560226109437932765320) (lf 495453140528414758)) (node (node (lf 6241361941) (lf 13422878792) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 941365585509941392) (lf 7584129101)) (node (node (lf 11476983971) (lf 126455112319016) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 136903761928345) (lf 8523833451)))) (node (node (node (node (lf 1204357) (lf 140754603065534) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 120960977551514)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 53332690018385)) (node (node (lf 3246879176145877778440) (lf 1089553) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 270246767524986900) (lf 6241755205) (lf 66527500755017)) (node (node (lf 6375596059) (lf 12080783412) (lf 6375596059) (lf 6375596059)) (lf 4501284809600976371738) (lf 52232641470535) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 70926889590881) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 109963645616186) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 121510733455565)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 15033303136) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 6375989319) (lf 128108608430249)) (node (node (lf 53328528793625) (lf 1187964) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 1777753) (lf 8657969201))) (node (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 6778806309)) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 62127843434569) (lf 15973834922)) (node (node (lf 8265006124671624773776) (lf 10201563160) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044384964764) (lf 136904298930391) (lf 2039929))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 136352864600136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 1663051) (lf 128108608413863)) (node (node (lf 12684861595) (lf 14362402902) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 6107619411) (lf 8389435469)) (node (node (lf 55528088969251) (lf 11275305000) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 52233044189267) (lf 8255266875)))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 14228570166) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 68725987057755)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 368677) (lf 14362312790) (lf 368677) (lf 368677)) (lf 56630687948871) (lf 4722803383716721393696)) (node (node (lf 88520954929289) (lf 12080021509) (lf 88520954929289) (lf 88520954929289)) (lf 12685090997) (lf 13758980293) (lf 62129454227529)) (node (node (lf 10805829787) (lf 1736721) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 423386749323591750) (lf 131407411994799))) (node (node (node (lf 73735) (lf 70926889394241) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 123157785346106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744801) (lf 1008927827197329612)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 50031738740763) (lf 15033475168) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813353) (lf 14027448519) (lf 136904835670185)) (node (node (lf 53330676293661) (lf 100065759117336) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 66526426882121) (lf 1007667))) (node (node (node (lf 7379454313395251101828) (lf 3227907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 12885819456) (lf 101716168335497) (lf 101716168335497)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 47830836387863) (lf 3342663) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 1015920) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 62128917192781) (lf 7584178277)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 136903762043033) (lf 16712016057))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 14631469146) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 3162479) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 15435874311) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433594024) (lf 6107586579) (lf 62129856929895)) (node (node (lf 55528894341157) (lf 105565196386356) (lf 55528894341157) (lf 55528894341157)) (lf 96114251527134608588390430) (lf 4501428942933745877066) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 70927023841345) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 68725987057741)) (node (node (lf 3422724115) (lf 3195173) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 12482723845) (lf 101715631349909) (lf 101715631349909)) (lf 279253966913945622) (lf 14832738501) (lf 66528037642313)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 423386199232135190) (lf 140203773452463))) (node (node (node (lf 1122439) (lf 70926084087873) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 12483166266) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 1826911)) (node (node (lf 10182728842672787832836) (lf 3162431) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702699) (lf 15301836900) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 7181492323)) (node (node (lf 102815008792731) (lf 15436128358) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023607) (lf 14966972619) (lf 1117020815994978472)) (node (node (lf 87046201075363972919820304) (lf 14228324376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187765) (lf 53332287234073) (lf 67076786634802))) (node (node (node (lf 237573) (lf 3326211) (lf 237573) (lf 237573)) (node (lf 128105521160357) (lf 14228717640) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3178833) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 17046683772) (lf 62126769446953) (lf 62126769446953)) (lf 128107668971721) (lf 57731273252903)) (node (node (lf 2214830101) (lf 12482723847) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 101553901350691461298487312) (lf 7181475885)) (node (node (lf 6644097059) (lf 117659019165736) (lf 6644097059) (lf 6644097059)) (lf 69823350956087) (lf 119311307448473) (lf 8523849851))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 15705210986) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 129206509461699) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 16643981319) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 14564368581) (lf 62129856897071)) (node (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 4501428942383386017818) (lf 576530579479969854))))))
set_option maxRecDepth 524288 in
private def p2432697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x945d3894d022206e449a866d10220f445d44ba7804a009c1a28111037224d449783df174d130e4978bd5098625225b7cb6f1279130e4918b7f128a0d1448b8bd3019e24344838027004a04440d684c3129a211449a894112562e5c49385c716ae12942d384a9101219dc340893d1266021c5da8bd112260e841b582ed088d2e5e01580250e3e2e5a478c02b004a122425488f1124d2e2e3848b8a976b085c5da44c3804a009c5bf8945068a2f4c40b811101aa033c02f890b005624146248935037e22544a0885110ea30445a587fd07de01e45df852f0a5217342614c11921624146084c498fee2dfc34488488d2300ac012863f0d2224ac2d385ad0b8e12242614bd596fe2f4c0678bd491e31c7c263487f91e2218603c886110fd2f560128027128a0d1408881b9126a24bc5ea894d07be2f044954c4787560e22622c5590d35310e2b786410bf131064008595098d30fe5e3891a98432f2448d4c0b88ba12d25fbc3df0656246a5e9cc21019e24bc5e9892f0b5e033c5bf89450b862fdc4958927129a300c067892f12822d5c60584a90ef624f261ec8250ffe1dec4a04c3b8f1a1ff25e5c90d120e08d45e5808697a72dfc4a28bf717a530e63278802986f12a42d44c35880e2ef2619c6b70f7d30c63bd8c2f8d6e1b92616c6b70dd130ae35b877b0e021b9a614c3fb0655309e11786f4984b10441cc4c238c962002610c5bb1801307e33f8c1d8f3a2032261c4c3124d306e25486f298331e3c3ff4c1786660caa60ac20f0661304e166808698231e043c18078981f208c327869b181b14ac3fe4c0b8b4e302631f87fc980f17342d34c058cc6169a5fccbf9180720644a44c0196fe25125ffc4a90b552ff63e5891697f70bfc18e488f9202223a5fccbbf10012fde2e08bf592562ee449a4bf3804e00940884bf1900214cc3ff4bef8cfe021a5f6c66d10212246481889097d70cac21d839897d30a243a74be78b2e14c43fe4be58f021ff25f1c65510012f864a487e50fbe247c208894c8487090c4894bdf8d7e1b9a5eec94907660c525edc3a50fe92f6633a85010c212f5e200891f0fca25225e9cbd312992f565dc892a97a71f7c4a44bd1902e2e0c4a44bcf927a2f36117832c979719bc2d34bc98052009c5e3c2f706212f162008b149787208c3228800978306e44128935100217145dfc63f0b4d2eee5dd8912977b0d6c1954bbb96fa2eca5dcc5c50cda169a5dbc913176b1c445d9c029004a091a5d8c6790b592e86485890510021ffc2998ba0975f245c5d6c7cb12552eae5ab8926975306e449a8ba7925617142d3863f0cda25344128800974b140c3084ba38c5218325d0c78f00f12e7e38f8940973b1c244a04b9b86ba0cb25ccc939170e24f25cbc55909952e565b8891697270c4448b4b918fd625325c7c5c50b4e19b4331894d0fd224ca103c36b040e099a5c6c8210ef61ffa5c5cb870f9224e25c3c6b7170d2e2639a89410eca24e25c3c02b00521b425c2c6770b592e0e30b87f4970312443724b7f8f8624aa5bec72112812dee47f88a696f30cc45bbc90d120e103c206808696eb01e4291808696e70be45b8c029004e0c425b7c92716db12a45ab4b6b88fe13b25b4c4970b2e14cc3724b678912165a5b2c4a90df12d8e43c88d591fe23525b0c6bf0f7d2d7e24984c696bb15bc32984970b2d2d6e24486f896b324ac5abc5c70b5122c644988f911612d5617c83ab06192d4e36085710f7d2d463b5876d00c52d262a28b48969f1e7c2a28086969b0a1c3aa4b4b90321ffa5a4c2d1010d2d1e281828700412ca65948aad0fc22aca5a2c2170dcd2d0e20a8413010d2d0606e80db16112cfe1ca861096771054340881496532ca45594b31816e0c42596c86916612ca65948b2d050a0a1c13f899d12e224dc3ef87e3156a2a6c281850109f60084043806b1676053c20a817d07312cf61cc81a90c192cee5948b2d050a0a1c4ce8971126e1f7c3f18ab51536140c59980211673053c3064b3781b20c7a59ac21706392cc63b4806296532cc4594899d12e22acc3f18a9b029a2cda594c971133a2ca459a861115361fa455a8399082a2cde593874c966b2ca45968285166a2a6c3f48ab50e9a202c1cc4b35933a25c45998b3096532cb4142899d12e20e4c5948ab515661f8c54d8611166719f433d8086965b25c44ce8b29156a2cb4593874e965b2ca455a8b2d082a0e7a596c99d12e22cb40a6874f164e2cc65948ab4965f15043a94b2d95361f8c5594b2b8f361d3a594c7df15652c9e3cd8799010d2c964358903112d2c8e43b8b2180c6215642a886a963f1ddc3734b1d909e003258dc5030ea52c660068063109e240443448df90ea240446f4b178a0219ec3044b15877e0e62589c3e90ffd2c462a185a10d0d2c3e25485a2961b127c585c4fd08c52c2610d821d160f003403c8853120621da582c855160721dc03c4b01816e02d257fc765155d2bf622f874c95f713ac274851b0ad1262611580870122024c4c48af986ce04aa57bc0ef0b512bd611786f895e728143848a0895e30d2c5094aef94fa1c245404aed95da2a2c2de8a6095db16cc2db8a6495d728542db8a1895d32b9c509834b13e52b9e19d833f13ed2b965728abd158e1c0456a4ae595ca2adc3848aba95cb1c0c38a8ac495c72a342d98aa895c32a0c53a85b314f1) (ReplayFast.packedGroup 6 0xdbc5c3834b0676248c48d85a90b4e150c3378989010d2e1e1b78bad122e033c5e48baf12352dae6008935120a249c2de80cf005600942d48489173e131a1b7c00112220ccc1b783671842245a482c00112222f4c482490b87a2101c4a687eb184524164958001122201440678bcb122e2e6c0958029004e24145db81cb175124165ce8bbb019e2f2c48b8b9b000224440288129018630040958173120a248c5da833b12362dac238890b09d12dae48380231755242e5e589171802242c497824317362e7449a85b30002244402880cf025604a40b9890512462ed419d891b038206b4486890717662f4449e8b6b10462534203880f10222f541974b6b970e1a6c49c854b16d52ed60678be0973b000448880cf00a22f2c48b8b9b0252030c600890700461bfc5fa833b12362e74274847117572ed40104b9d9796245c6008001122201440678b9b025604a40b98bab120a248c0e086ff17662e7449e4bf58002244402880cf1796245c5cd812b025205cc5d5890512462f865e4891b18522dcc48f4bd58a8a0b3c599868297571bfc0008911019e01445e58917173604ac60081c3173a24f45d58bb3921a241c2538087045a09b416286f4920b30041a58423121a073c5e48083120a246a5cdc001173624425d5c4e908fe2eaa485cbcb122e000448880511802033c48689070baa2f5409585a90b4e12940ce80871216248c5d9893386762f22485c90d019e000448885d500a22f54095812902e616a42d3819d095224f46008423039e30143368933129a1fa44858c3c97af0b3c1364bd5800224445e58917173700a4013833317352f2e000891117962f4e2ef892a97970004488836f00a2033c5e54bd18c7e243448381c1039624d4325894d101a2d244084bcb825203244954bbb8e6a1cbc5cc4243848624aa5dac22706592e7e5cf8c009757250438a89388487130c6008bb51756130c1998c01000224440678243125e2eec2ef89270f96245c19d8b5f179e246a5ddcc01048624bc5d584c30666033c3e589170676246c5dd892717832d7c5e74bbb898630043e58bbb122d090e5fe80cf000224442e585a909122eac600802b004a2f0449384c70e36090a5e0c4c318022eee19d891b0696248c19980011222033c028812b086e0caa5d5c92b0b5e130c600800112222eac49785b30b6e24d44938bb700a22ed25dbc3331802000448880cf025604a40e580c912460d2c48b4bab898630045d58bb592260d3c5fe4bab819e16bc2d485a70a86130c1998c0100022444486890717561a943378127010e032448b834b0676248c5d9c91b1313100c4c4832e9757033c2d785a90b4e150c261833318020004488890d120e008c49a85bd124e1284028812b025205cc0ce80c90186073c0438917004210dc112833b065e246a261cbab175a245c5e4891b019e00a4013831516e6247c61484c312452ebe2d485a70a862416067890497572eb448b8bc9123600044888029004e0d945d4cbdd12452e860678029004e00941888b73048e0bdc48f820f12360cc41e88411100225325cdc367187d2de660080cf0052009c0128b6f06222dcc12382f7123e083c5bc891a9727122437e4b7f841e0c725bec3e918452d7e01580250e1e2d7a5bbc20f0659242e1e88bf6920b2dcc48f8b7706551a460148027062910961ef880080bf0b7c1254001819e2dfc4a2800101b2246c02f835906a2244c48b86911735017e00080d912362dfc4a280cf0052009c02f87b717262f8421248f180f20fcc462c87b11f2231242cc20f0dd5017e00080d912362dfc4a280d717a6033c42c892300be25342038029004a0cac1988363041e244c5be824680bf300c4918027004a0444495805f122e2dcc48f8c2907f60d8c1988913041e2ecc38e82438f8e24e202fc92300be242c0148025120a2ef41ad83d1065a20043ff8c23041e19740df889510a221d44788079127a0ac4117824297231afc3848b8b89261b9242cc029004e2f745d744c387662522212c32b06620d741078bba80032dfc4a280cf000210941998351068a0d5c48b891b124630a45de891f17ae2e42212c0010f6e00a40138311175d00060678bd316fe251449780010986246c212892306a22dcc48f8c2907f60d8c198892b1226083c5b78bb2884b0d440148027004a0c5408884251751130e5bf894506a22f22000cb7f128a130c48d88591246033c48b835b065a00041ac89130d2308bc5c5893c80032dfc4a284c31236216449180cf122e2ef4203894d1806130c48d88591246033c48b892f177a101c4a683d117a6017c4858027004a000448288010222064c34880e3037e221c480889496df1c443918b6e90b32dfc4a28357125e2f4c0678027004a2e845bf894506ae245c261891b125e2f4c0678027004a0004482882510b12e864a6811103722fd242cc111030a038c445885910f223c449e8ba112552e9e2948c0c974306e449a8bc10b8a0f442d383310cd62f2a478cba107a20cc4195820f06ba2eda261c0cf17a62dfc4a28917098625344978bf512562e2c497893d12822e5c4788baa97172e2c4a044c396fe251448b84c3180600940138b7f128a0d145e9892f019e2e9c4918111035a2ed44008691126a24ac2e28bf8976b00a401283d106360fa448f83bf089a112c16a836b04852e9e1a2892f004e)) (q (ReplayFast.packedGroup 6 0x3d40108999045603dc043822f14fa1e1466eca7f19b713fc3a64ccf86c60ca41178aef06c60ca41178a7d125a25ac1138b4714ea26641158c2901ee021c07a80210956336c1078cd7150e333c3734cdb8d6e1afc53d8a7f08e6336627f8462999f0d8c667832899af25ac4cc867f19ad335640788110a8e069c0434b47968e2a1c1b18329045e29f41078c29019e335452f870f092632cc31f88150eea1baa66ac363065208bc5778b47150e0d8c194822f14fa089c115820f1852033c4b58999125a33540cf81a701e230941cf881500420f0c1e0877500d60a2c37584f908de12242314cd592d626640438cd519af20543ba8b270dce1afc53f4cd58c7e19ec2cc8cd38ade29da668c7b90b352d1e1b18329198e2d1c667c22f199b29f4665c77b150133262a584ea998f20645424b4786c60ca41178a7d044e08ac6148aef168d2c7658e87fc998b11cc2744b478652083c4b58999125a331431f865514ee1b9c37586b70d7e124c53d8a7f14be331c043814d01e20e7c5a38610998f1404308814f004211cc5864cc58ffa1ecc3da86e70b32083c067832e99870ccc19d89fb077e111a166c9dd045a29f416382cf041e0b34543877b19890b364ee822d14fa0b1c16782a9041e265c4958969198a1ddc3be8a7f059a29d424986e909921ee43dd859b19560c740c8804b00f2325443142cd859e0b346618814998b1b9c35f874f14fd330e3ba896b13321a0433f808719830b1c3a745958dce1bac3dd8595064132fe3b28a7a997b1d945404cbb845e0ca265cc2ff07d20e2265bc233066132d625386f89967124c2ce4cb18c421fd40b08696995f0fc4656c65f100132ae06c85b90b3532a62078b48994f1edc186442f887610bc1944ca58e061ba2651c40501d60caa650c8371735304e0218c12993f10644084c9b85f20bdc5084b43810e2d0c64d4c9d8832326e3408810993326040434c978d6e1ae45614c95920221d2649c6410b2d324619f831e991f20544068401109923de48088f6991b1f9c3fe4c8b80f2037c43d88f91119322617c830c990f10441984c858fbe2f22641c2870ea53206281874c98ff16542644c7d8b8e2c3a63dc6bf0f0a2d1263cc2f706760c7a63bc0cf0b5931d63f387fe98e703e4638c0b3073131be24485a298db1fa441187fc98b331642d34c6b8e0230c261ec5b1187931a6024824698cf124c2ac84c098cb0f643ff4c638ef61ff2630c31b0dd5317e18f8b410639317643c807898b7124c2cd4c59819e0c7a62bc56f17b92c763da859893531f9458e49a1935e26844d44bdb8fca2f6a62ac7a50e99314e1e88800934326643e38765134131463bb86bf0dc9313e3d58694989b20e42ac85bd0d29312e17b830c98930c7437383d118831dd44074b8781de2e1a5fec5c117f930fe17e85770f7d2f563f38bd496c72d8c03c4c3d8ab21a52608c1f50619303607783650255300e077812a97fb06e434b4bf983ea0c425fbc1f506292fd60958be1819e16625eec0d90b312f563bc87fc97a706bc34d4bd184661bf25e7c2330df12f2e3c286e49793192c3fe4bc185fe0c7a5ddc7850dcd2ede2b88850976b0f4c18f4bb3836602f40854baf9206214a591cb2300f12eb606c859a975703641904ba9817a0c3a5d0c34b05f20e8c1864b9f8e5e1bca5cec86900c52e6e1d987f4963b0eac3fa4b05960a21aa428c85116392e3e249859696f3101c2274b6f876620c43fa4b6b80f21e4443e88ef11f52d6630d861d00c5236648088d8879b117c28b848487970f3403283ca96af08bc136498984621bd2486c3630651242e406881108162d22482c51f09091f461a684c3809204421b7c4071021090e1b881cb0255032660080cf06de244c5b7892309860d0c1a7891b122e30d44a68c03019e2dbc4918c0106de244c261834f122e0d0c48d8c35129a0ccc614891f0fd62ef41e880c90fa224bc01580250486249c3918c408487033c5b7892318020dbc48984c3069e245c1a1891b186a25341998c29123e1fac4868907177a100c202808707a21f44497824300022444400890b0c7e24d40e585630bc61ad21b6c4a70de503265b78923000224441b687d1125e300406785b3125624d40e580c88fa326244938c0106de244c3918b9b16de248c1b78c0100022444067890d120e00a401380230b5e2d5c3e88905124e015c2de892b126a1f2c0e5891702560d9461f4905925630045ab87d112092d5e2d78b6f12460dbc4898c0100022444067890d120e008c4c4892700ae1c8c2de892b126a072c5db8b8f0b4e04ac31f836d1742245a4c4cb6f12460dbc4898c01019e2434483898906860d3c48d8917177a10142018087094a2d624c4c92b120b24141b78913000224440678b6d16ae24f4252898916f2246c48b835f16d52e6e0008911019e00ac01284c7091224ac5c3c5cb0b512dbe1b7891318022eb448b83550052009c5ee4b6b86de244c600871106de244c0678029004a262448d832d041e091a4c4c36f122600a40128217048d24161b789131802033c5b7892a86df30040678905124e0dbc497898906662eb448b833b12362f3c6008b5f8b6e2d7a064c0c90bba049a4c4cbad122e2f2448d800112220d9c6008905124e0dbc49785b7019e2f021b7c00112220dbc2e5892a86df300400080cf121a241c5b58bad122e) (ReplayFast.packedGroup 6 0x33dc40b849f142e073425e823f132e24ac4b48cf505aa0bb4222843d150233bc53d87350f9227ec17b87c115060cec0da8a87166226fc06c8321041e2a146808a7d0dea1dd43d8876b11bd2cc63e489fb093e285c541833b19d22cc20dac49f142e073467b8cf519de29ec17682ef087a1f0454188170b1a339c3e489fb06760bdc540844505aa108c1bf899712561fdc4228a8514f22cc44df85e901b20c8418f82b91a3234340da81af07ea2304481886b16a1346610787f70e6a0dfc4cb896904d6080468f8a7d0dea1e4c68c4d1f9a3a1ec4668854b091213aa68ecd090dc606542ce4b31942e27ec17b873512d626644968051024602dc18881eb04d6346c11e8b31003a11cc25180cd09ce1bcc033853b0ad1346e0f383969a330a2c1cb4d1795f61dec68b8a7c96632cc40104d1794f2192c57d859d0eea12243794d138ffa1ed42cb4cf5893e285c0e68b470e6a1f244fd82f71a260e8421f87c119e9345617b8cfb04dd344e24f8a17168e1f244fd82f70e6a33dc0e6858d132e24ac4cc892d088e06b43e08a8319ce0cec686826f04da07ac102820f061a0c44190816501b2036c4df80bf038e220c03588ff0a0e21b403183b715091bee37d8a7c99eb2a0c661830d19ea07ac107826f06420144688c0d9137d32f665e8a7a9a1b011c02889bf01b20d140874cf7893e07342c6896b1a1a10f467b4d0d893e285c5a387c913f60bdc39a80cf039a16344b587c115060cec190820f04da33d40288447033203fa67bcc7119ee0402667c0af199d211e49688470f8a26fc028826f04da078c10682a5053a0e5a67fc77510292bee2c68a7915c2192c58e41cd893e285c4b5899914ea2bec53e84a90e5e2d1c3e487c10df21bcc4fd8a83041e08b43ba82f7067633ac0e68a870642033c2d485ad0b9a33fc53c4ceb92d6266419080cf0b5216b42e68ceb14f233fc5434ceb900a2fba662c75b14fd2bee53a849f142e08fc4b58997125625a44cc892d15f62d1c36487350f921f044fd8a8305ee0cec66281cd150e331c5eb844908960b541778a810ef61ec42a58ceb137e2a14680c33b0ef6341c17b87df0ffe0fc41f78d009a0f086c36186e699d71cd42ea8051038e33ac2764bd7933224b468641cd901e20440e6867f00a22d0c1768bd6998b1f0424f8a17097a205c66282d51502341c543877b0f62143446fca87102e265c4b48a8510921f7c34487fd0ffe2e9c2ad819507de237a683ca81088a0bb439a896b133224b4542875914fe2fbc4028b270b5a169c0d581490942133401082010db5331639a87c913f6127c50b82f70f822a0c19d8d07198a2a043e08a870ef6205c54288490fbe1ff431f8c069a1f15943574cc58e6a1f04541849f142e1f244fd833b05ee26644968845198a34361d083c307820c3403581eb1a1711f436d4d098efa1dfc462c079118a0fd2683c5d500a204a409580b7088a0c440f5826e9a0b33b41cc41cd901e20442a386810cda2d0c1768449089e0f0c0e645d38e6e174c3ee48df91be01e25f7cb3b17de2052636c64518d933fe4b589990c7e33fc63680870cf229da681c287072d33fe31f867518da29da662c39919da111a598c0b107312bee24f8a1714ea08fc4b58997125625a44cc892d019e2d1c36487350f9227ec17b8afb150e1f045418b310676331c18f832107e20fbc107821b198a26fc5428cff05aa2a04680c7df0ef61ec43b68ba700f221dc481889f90d6227c5a881fb017a0c4267fc44904ce33f61d08cfb83d60c32662c73501da175402880e904da09ac1768201010e00842528cc496631cd424f8a170f9227ec17b80cf166226fc19c8321041e33d44b58cf896631f244fd87350baa01443e08a8306760bdc190820f04da09ac22281eb166204b257dc73512d6266457d880f10221a04336867f16860bb41678449089e09b41e1811703992bee24f8a170f9227ec17b8735019e25ac421884515062a1419d8321041e2bec67a8cf998e203e467bc19f073133d61d0843d19e92bee540896b133203b42ea805115f620545938cde95f719fc2d08afa99eb0c340f5826698e7066421f8c7299e718fc2d14cf18cee2052677cce5150133b60cb816b039933ae23e806a99d301440e585e30255339e5418a750b5e2b842dd89bf00a2090a668ccd10dc933963b28a84893f127c671ccd7150533863e08a7a99bf1d6453f48478b5e16d42dc8a7914be211c66ec7370fb9335e3e08b4795021b6665f8a84893f0d8c1948227045630a44b58999125a1f3c36c85af168e29d457085b70b76297c4df80e700a2328c0e58021025a021c24f856309d609542238ccf877e0f0c0664b478b5e25ac4cc892d01de03dc07a89bf010e00842e084ab14f22c9633585a28db30d8c194822b185225ac4cc8b4714ea03dc04386d9102e331c543867f10211b665a38a7512d626641b18329045630a407b8087125a089c07a8021095603bc4df822f14fa1f3c10780cf0846265c4958ccf14be01543878cd7150e33743ba85410a8e1bac37385a30f661adc2f587ff0ffa118c53d8689032a11dc3e489fb0da61b645408351150a09bc16a82ef0f6201ac25f8155021e2d4459281be99bb0d8c194820f045e29f461480f712d62664115808719ae2a1c496822701ea008466f86e70d7e337266fc96b125a0d8c19482271852))) (q (q (ReplayFast.packedGroup 6 0x2a1453c85bd11be29d416682d3932e24ac4b487750eb229fc3c98a7d09261bac3728cd10f721b042cb864916810b3624f8a1719ae2a0c0da8a5f0b7a156411f896b1332205431f8c4d0d36185c0d68a7716660bb466182cd05a5237e24f8a1719ae2a0c0da8a5f14f216f42ac823f12d6265c4958999118620543ba87b10eb21d943b6876b05aa29fc53d8793164e1f2453e89fb1a0e0bdc19d88df07420c3418781fb114623bc43880630c42057c34e48df888e07040cc85eb0b4d230e31f8677189a21e630b8a7690a71f244fd46e385ee036419c832084a71f2465f41b5836a0dcc5418371137e0dac4fd849f142e0bdc371823f084612f41998853150e094c06c85bb063e0c8410789691256265c1f783f1113e2a042dd882110f22c7244fc64b0cba01e443d887511f2240444d8863009e043408780bd037d21e62dd8ccb14fa1cbc37b4253950206d4199836b13f60dcc541849f142e0bdc11f8423097a0dc44df86e310a62a1c4108c3f14ea227c53e872f095221e412988c30b9a237a129c2530df1227e44f8a8091872664453489f94ea21e411f8423093e285c25e81b506660dcc5418371137e0dac4fd86e310a62a1c17b8997125625a44108d07175e30fc61885cd113e2d0c5ba86e50f661b043ff831b11862a140d68d0105aa113261fca850eca29ec39a8bd69863108c4df8853150e20844cb892b12d226646728a851a020b544534c0994fe2fbe3ac8a84975f127c50b81b506660dcc541836b13f60bdc11f8423097a0dc44df86e310a62a1c43c88210b5e170453c896b16ea29ec39a8bd716861b943d987fd0c7e33e42d34b7598622d0e24488df91be33cc3fe48df8fd229dc33185a2913f1b9c67487b3181121e611f8423093e285c25e81b506660dcc5418371137e0dac4fd86e310a62a1c6658a7d0e5e21e2429c2f71882214c2dd80d90642227c18f48c3821e042c02780b910ca22e65d7800c914f3414226489f81b225ac4cb892b12d2266440788110c7e2f742ce85710ae615bc53b8b330f3e29f46838497001a2c2442781871202043c431804e90a70bdc620896b132e24ac4b4899914ea203c408866d0d0219fc33b8a79164e2d0c53b8a7f05521e7c3f68a8114fa20e435f8c4904362d8461f86e50aea003442b885311fe240c45c88d3093215443d8829505c11b8e24f8a17036a0dac4fd82f706e62a0c1b889bf066612f4211823f132e25a440b8cef14f61cd446185bb01b20c8418f82b9113e2a1c1f886e3163a197403c8a81150a21d4480876d0ed622d446f82e10f611b8e10787750dc5227e0da8333093e285c1b98a8306d627ec17b8371137e230c06c831f064216ec2c68cef14f6108c1bf884515022a1453c85e916ea0bdc40b80d90642083c53d8735113e29f437a879319bd227e17b80d9063e0c8415c85bb14f61cd411f8997125625a46838cd10912125424b889f17ba15cc5848187114e332434d489f8fee265c495864d07ea2304481889e96eb2a043fb820f0e6a108c4cb89690eea347437a8a7c918706d41b98a8306e226fc24f8a1706d627ec220833319de29ec39a8a7516ea0bdc11f8bef14fa230c5408423150e2a0c40b8d0705ee265c4958969150a1f7c68087ff055e1db4675c89f05c2240c45b4ce98642313e37580cf091216aa461c423108a2a0454288c314f12fbe39a84a90df2083c1168cea9187205c17b896b132e24ac4b489991a0e230c107821d17de1db43ac8a7f164e060444f890310ee22dc03c82e10aa21ec244fc76d113d2fbe4b5899917de0b4e169828519bd230e68387f706fe24ac4b483210dce0c74375819101a21b04244800d10ae23fc67588c305520fd25bac855150e21e643c8a8090ab1dd440b8845102a2a045428a790c7e19dc2e08a770c2e313a37dc2e100c6215445b46e38ff6167424486e30df52bee35b86e50f7e116424c48cf91fe233a43cc7750ef6306c53e46a3855e0ab418e425d850a0e5a0e6c1eb0db506d657d82ef093e285c5a38879137e1cd40da81cd133224b43e08a830d46097445381ad08960f0c685806a8d472d1c3e08a8315021a8c598c82d15091a8e25e823f132e25a44958879137e07345a381b50f822a0c2dd849f142e1f244fd833901b20bdc39a8321041e09ac0f5830d0742112c0d6810f009e218c4808875063e0ae457d8a8105de0bb416a842312d626643518a871a2e0fc40e28b748d4726fc3e08a830b7616344088d190d4617a257dc49f142e2d1c3e489fb10f226fc19c81cd0e6a06d4224844f074206b468a88a70f822a0a453c5bb1a1921e649681b5199e29e4028849f142e2d1c3e489fb05ee1cd40e6858d12d626643e08a831a3e0cec19182ed05de2a0457d883910f2071c0e0806b010e11f42b084e70912129c2a28a7d101e2a1c3bd864b1a2521e62258b31074202dc1874323889233f413743018cbe1fec03c8323063e21e418088ff114e0882667c051199e33a268fc051125a2b846678ce6908f127c50b89bf08920efc4fd8339089e06b41d080d90e6e211c68a8047021d33561df87cc95f706d42f38a8300a207342c6896b133224b40678cd5150e331c6678ae115f6345c3bd872f14f9333e2f181cb025a333c22545e78e6e179c3ee46f78eea1fec37b4cf78912167237bc59d09121bda67ac1e504192cc60288122836b) (ReplayFast.packedGroup 6 0x118a461c6f50de6346c43a454f8dfe25ac4cc892d0dea1bcc68d854f10eb129c2518b5890d31e9c0aa454f94be1c5c67042d383460e620aaccd715060b4c6638154836b15bc53a410b8172042a0aaca81036a297c0aa8371137e0dac4fd849f142e0ccc1698423047e265c49589690a9e2a1417b87df10d1153e54282d319ae2a0c0da8a5f02aa0dc44df836b13f6127c50b82f70666265c49589690a9e29e443a88c314e921d606c831f0642083c476454f8f021e0c58241559502335c54182d3093e285c0da8a5f132e24ac4b486d913f621d40aa82d50f62153c542859586760bdc3ef87ff07de0fc403c8877120621ac1318b508647059c3fa415590ea127c50b8cd715060b4c36c89fb06760bdc58a8a7902aa06d411f896b132e24ac4cc892d0892113c1d081cb150a01543ef8765064629ec2ca87291a0e29f243aca85162a29e436c89fb05a61dec53e87810f06127c50b8cd715060cec17b81b514be08fc4cb892b12d21f7c3d587650ed629ec3948c3114ea16dc657807910ee21d4481890110d6233443188df0096332236cc7c90db12c5658a8a80992b325403c4b15893e285c66b8a83036a297c2de82d302aa265c49589690ab22c544fd82f7067633943d882d50d46113c0d68a850d36193c5824ce5893e285c0da8a5f0ab22c544fd82d3132e24ac4b487830f022a14582c7df10aa32fc5824b1585a605544b58999125a0efc224844b05aa0bb417787b1162a1dd43bc819702d629fc043806b09ee1d32169ccd715060b4c620ca85105a2a02593ca83105e2a12453c44906e2229a169ca8702aa127c50b8cd7150606d452f82d306e226fc2e18b2714f22fb453a8c410ade29dc66ac667102131065ee863f10212c9e0da8a5f150e0b4c1b8836b13f6127c50b833302aa310411f8b271501332e2498cd0964f0bdc4df8423132e24ac2ac87b1052a1a8c17088b7120621ac54288df918a2d42169c15505a629e45408a8512d626643ac8a7f101e2c9c339881085a72a040da8a5f19ae2a0c24f8a1702aa2a142de868911be29d4169880e82ab05545404cc98992132c229846c997f1884638c3b90fe92dd615e82bb063921561f882cd8ca220020aac817093e285c66b8a83036a297c4cb892b12d20554199837106d626fc4fd82f7059a215453a80d9063e0c841f783f1041e2a143ef88c511da1ff432e8b05960a2d42476c0d90b861dec53e8baf0ded21561668cd7036a297c0aa8371137e205c24f8a1706d627ec17b8333084608fc4cb892b12d2215454287df118621a63ff83ef07e21db44628b5110d221ac480890310ea22dc03c82e10a9e1ec2462c0bd07720c3a461c36b0ef630c453e87290f9921563fb8848859b335c54181b514be05541b889bf0b86205c24f8a1706d627ec17b833308460dfc4cb8969150e211453c8559059a29d406c831f06420ae442a864d0c92231242ac69b0b3a06bc24788c4859b06d452f884514f215640aa837119ae17ac5428a83137e205c24f8a1706d627ec17b8333084608fc4cb892b19ca215446187b1102a0a543ac8a7f0f2629f46748d07043a33aa0aac817093e285c66b8a83132e24ac4b482cd150e23b453a8155150a1f7c65787ff0ffa0fbc32e807910ee240c435876516a229ec3e489fb06030bdc19d8263877230fc3fa4155893e285c66b8a83102e23b453a82cd150e098c4cb892b12d2266449687750f061e043bc8a7f16ea2a143ef8caf00f221dc481886b06020bbc3b28b510e9a29ec0aa87c900d627ec28b82f706760ee4624ccfb0db50c064cb878112d21e0c24f8a1719ae2a0c0da87df195e01e443b890310d61dec49583010396111c66183a1077e1fd44fd8b5105ee30fe0b3830e8603297c2db823f12d6265c4b48999125a26fc02a80d9068a09b4180820f17ba1ef41904b75859a335c42448ed91da2a125accb75010d23b613182cd150e335c4248c310d121f7c2c68a83102e127c50b81b514be08fc4b58997125625a43b2876d14f61f244fd82f706761ffc3fe83ef07e230fc35282d50f62153c03c887710f6240c47c886b11da2d4433083b916b21fd261fc63f0eca29ec4cb892b133224b41d083c307821fd42ca830d00d6184c0ec81eb0f7e1b6c2f785170c1229da618c96b133224b43ba877b14fa1bcc37a84b1095e08b41148087004219bc0e2814901e606aa131c26315092dd635583988b2b1db43fa830d061e07ec0b388a30b2a2d42438c0630b2b23bc438426399ae0b3454387df1506205c24f8a17036a297c4cb892b12d2098c53a85b716ea1ff432e876514f61f2439489fb14fa0bdc19d849316a616545a08cd096eb1dec5d78a7c96871954599c56f0b2d098e66b82cd150e2124599881716860b54222843d04c62dd45d7c729197d2dd63ef8cd71506127c50b81b5047e265c4958969125a29f439c86c90f9227ec68089bf0ba2090c0968c710f621ff4066854b0c7e05ec3574b4399ae0b34543884916661f7c5418817093e285c11f896b132e24ac35283a1077e10fc4fd8cc305ee1fd4186830f0eca1db40b38a7b16a21ca44368a7d11fe341c45081fa9667127c4b58999125a1dd43bd877914fa29fc3948cd50d4a0bb412a86fd096212bc043874f07320a1c355c14900411a9622386a50d56072c63985a6859b335c5418817093e285c0da8a5f108a)) (q (ReplayFast.packedGroup 6 0x26040104901930e008247fc967004123e64ac802091df25e401048e592ea0082464c955004122fe4b08020915b2544010407d80fa008203dc07b0041011602280208087010c010403f807e008201ac035004122ae483802080ff01fc010404180820082031c8c900c50036464800c80f323bc03c485d91de2172437c8f910dd217e47c885e90b723e442d485791fe215a450c8ff1141222e47f888a910723fc441486791fe219a443c90311592206481888090fb240445f487b920222aa439c901110d15e6472857880f321f403c486f90f601e2031c87300c521b6436806290bf21bc031400d90be003242ec85d0019216e42d800c90af215c0064b7d8ef634225adc5b719652d0601c8b40961300ec5844b59907a2ff2485c0451215213e014884e96a31adc6524b4f86922eca5a5c7eb16f92d263bb8b90966310445f54b15808a32a2589c36519452c462de8b96920b01145a740e180720382172c08d05c90b8e04682e285cf023417341bb811606ea0dfc08b037d06f604581bc817f009c05f489f8fd62c4a170c08d05c107e601481f883f700a40fd40e38072038a06fc03901bd088601d8220843f00ec10f42238076088a24cc03d0931127601e849c893700f424d446b805611aa236c02b08d9156e047855a809b0094026404b804a012a2afc08f0abd1576047855c809f0094027456d8fbe2d2a2b5c29d19e9025604a889e8ad3011460540338066241204bc0970ad512ee02284ba8967011425944b7808a12da25cc045097112d602284b480af00fc02b4567812e15b217ac0970ad1032e04b8566805f00bc06540cd805e0332178c09505e1074604a82f48127024c0e84053807e014a02ac03f00a923b60228b4891bf069c58840f9808203e207dc04101f503fe02080fe81fb010407e423b808608ea11bc043046d0406020810085e7025417941cf8126073a11ec043047908e60218238890b00cc24244838066120a243c033090d0836018820c841700c4105420980620822461c09319d90f3601983cc909f1adc36086c3001a07ec42789011139229e2dd8bdc913f0a6c179487583720d24214486980d20f3a36cc05102551a96280860882ab2a0466b81548a9312c437e4155950605542008a8707a22a143ef8b4b02aa2a1454186a507f6285c1e886d913f60bdc19d8baf0a911e8e2498b428d5714043a646a582aa10045438a810d4a206c54246a594fa2a04542815508022a1c3bd83d10bcf1f7c3ff454f984629d22a4c77516fe1bd224fc5010f2a1d321b5c3d114fa2a043bd86e30ffd09462808548849b0ce459b4155849a2a045988a831502093440b81550dfe0dcc3ee87c1150a29ec419871714f2178452f424d849a297c0aa854f049a297c1288154849b09341df89fb093e285c17b83c1133224b41e1806b0742055437f8cef14f61f0423e8a8306763122127ccdf150109364cc896b02aa1bfc12788df0d4a0dac35585e715062a0438a8a7b05de0bb412646ab85da1e7404382d310210dae4cc896b049e237c352844d0d562a1c1b586e38fbe2a121b5c99912d6093c46f86a5089a1aac0aa86ff0bce1b8c1b587a28d571e7c3554847895216b23d1c6a51332229a371c99912d6093c46f86a50896112417686ab02aa1bfc2f38a8315021c5453d82ef049b25ac4cc892d04991aae3ce8087033a20422f3c37308961f742f385e11a091a963528155087a335c24f8a17150610fc66186ab14f60efc4fd82f70dfe2f5a355ca830e2a2a02352c8df19ae2a0c0aa8a810e2a29ec12786ff12d6266449686e3108a2a1c54287df06d61a9417682ef049b09341cc83970d561e8c145822919691aae3ca82870db6021c23986aa86d70dac4fd8371137e2a1c24f8a1715060554540871514f62c5446f824f10d21bfc4b5889f07320e5c43a87a30106158c2538cb504ae13ac2e680ff108d21d61b589fb06e226fc46f824f10d2127c50b896b133224b43ca8287010e21d40d1819f0b5a211a44fc2cb072d1a964228a87150a1f7c66b8a83093e285c58a886912d61f2422389fb039626fc63986a5108f12f4211823f132e24ac4b48a7519ce036458e865f113e0fbc3ff424d8402093443a86f88dc7335c540884911be093c3c98c088ba71f0465e459580a204b221cc20f16b5093e0aa824f14be10e42a7cb51150510e652f82518f8229ec38b8a80849f094443481550dfe127c50b8997125625a449688ed077e27ec542824f08722a0446f880f150e153c5418c1b14ea211c66789bf01b216ec58e865d0b29153e2e985e714ea26fc37a820f0dc5093e4768a850782266449683c300d6094443481550dfe25ac54088df101e2a1c2a78a830e2a29ec60d884708fa1bd4379822d094e021c0e2844f049e1b6a423ca79190a29d22a7c3730ba61f042f3884714e909460aa825105da10f454088df1186297c38f854f1505230e496896b02aa1bfc46f8251087a230a128c15519ae2a0c1288a5f16a31c7c5404b158676214a582c14d0731094624f8a1719ae2a0c0aa8999125a23b41df83c3087610fc1e089fb198601ac5418aef0dfe2a0438a8a7b08fa0e8436d86f504a23452476c8df02aa24b44b586ff1187266437a822d1185237e66b8a8315de055243bc16b089521a64348a8090d71f7c65f878900f221dc481886b0ec61d8403148cd88e6) (q (ReplayFast.packedGroup 6 0x1f7616a844e8ddf079c14445d7819e2efa1bac3750bae1f7458980ef0b4e16a4195832d0cea1bbc2018017047134a60268246995f03bc61bc5d5186d303e11984b11a552bee097860c92eb0ac415d824491f70adc59148df825e0e22458c31f16ea32bc070475f974e1a522a9c77b14a5131609e88b104e50e9e52a877914ad0e0e13e874e85af0e8c0d88428820b04140abc7eb15bd041617c83830bda21d45428983135a25244f78adf15b60d3c0ab87c7157e07d438e888307520e9c082863f0ca2193c3258a9715f61fec6078ac918fa29c416b89cf1a3e172c62c8a2885af1dd438e8bd700920ac41238b03041e2c8437e84690aa61224262410595b60d3c54287c7157e07d417c871d0622220c1d383a907422b7c0ab8a5b135e25244a589ad13061d7c40087fd12fa0f441f683eb0eea28a46948ac911f6148c5d3853111be25d454b85b305ae16740d6810508960d944e7497598fa347c53889cf12ce25d246fc8df041e08cc11a824505aa34ac0ce844c9a57006400a804291bf0cc446f86fc91f72c0c03c8b2111f61d9c3c84d278092092257dc71d152e25244d689830ffe227c1f58a29160632544308b21116a235c68f876705ca273c5eb8a7115f631f45644d258092132a0abc34f135a260c1ec87ff100214cc3288156981f07d435b878f181d055e17c83d90746055a441c1f5191121d63e18a848c4b2b5c3bd8ac885af25244d686970d36142c03188e90c49055e1878389084e21d4214809d02ae0b5c05f888318b9348e3608d218d862c1a659caab0ef62aba1c1c38315092dce1a7888185f2220248cc77b113d149629284f08f1315642df869487072acc1c18a0c8d2715dc42b438395be1f1c3c48cb31a4a27bc6918abf1a4e07d41a782f90e3a0c341d383a9062202dc5b9891910021ff41e883ed07d60e0c3ba8aa5130626b45688a5b0d2634843dc85f90bfe18542968b229a431b44232874d0b1613bc6904d2983ea1adc61d8c0f8da22c0c2888b208d2726b44c1834f05f20c341d08b730b5e172c2e389cf14e201245eb82d5089a06b4607869b0d2e2c0c64a85530d25349e3228aa4893b114c24e4d2593de2b7c3e38cb3154a2afc3228949135a260c3af8d238f862b6a3afc1f5069e1d7c6444977934625dc5914d218c2617ea68fc5cb1a3b03bc2d346c58d8a34662ba87be9a2f06ec34e4d15842a084c5834d138c2a34362a986949a1731f45b68c1b0a8e069c3424d0985be109a682c36519cf03bc1954881874e07cc1864693910218643498b21021e07cc673424b849609240ea8222853b0b7c14e41378aee15d409b8b069a032b342ac8a6a8f131e2454247458e8a17da3c4c7c70f1133f616f8347084d33ee1f4831e99cb11e423147898f122afa544c2d90f611e265428a8919661f0c5528ab3141a2b6c4a48a9713de2b7c2b785b303ea2464672475f90021ff43c4875d0ebe0ea467cc3ed07d62c8a672c5970b3233944004cf58d721efa676c0cf065533ae09c8b1899d3220c4364ce58322333c01e83eb0ffa14c44378c95110a226c67385f90d2e04cc6724ce785f2186430a8b9d074e0c4c644809b069a02fa672c38303760d346444ccf811e022c34d4cc785f21efa661c75715ad31ce639813a996b06140518157027532ce3f587f1154d32be4458c5c995306ec652c85f1135328e4ff864113f931ce4488b02989315bc2cc4c3198620d541a589d2986327641a789f695372a6c1a1834f13e52a6e4e9833b13a924661d18918951330c45448a9b0caa2a2a544c6450c962a22618cab5153219045534c1184f21d42551cab10c2e2a8a605c67f0d020062604c5390a8613aa5fec5570aa22c8a5f5c0d90b392f5e1ac804904952eee16582cf03d12ece11886fc975f0a1c3a74b978a7e1d325c8c7e50fc228f25bfc5430a7e118a54fc045008216a207fc1a701fd28d629c8096930f150c25d49858fc61f8454f49818d7e2eea4b2c965159a1d6c55d497d87d220024bcc55912eb012426449718a8e1e944b7c0810d0d25ae3f287df1489259e4b3896b0b7a170c4e1496b94ca17044de4967956227342df8a6e92a311c4272493f92a224fa048c7190e422af202bc09100ad25963ac8765157125863b28abc92bb2aa430b8a9c92a3254454585bb1385256607a832a92ab1f8c3f28a3492a316cc2e089c0929f26a44a3c7651405250e37a86fd09a61cfa49fcab1152a16d44e64937940227f42d98a0a9263019c0a84929808a010c37e49258f7e1ba42c983208413289c47781e7065107960f28208924307d45aa491d8c021d3248cc2f9068e304248ac50308c50a760dc83530859082614e8208867b0bfc1e9833d1669243e40e8c848043250c010490992622582483c92d12b9240e4928958920324744aa48ff9296254247cc937120d23be4a3890291cb253c48048c9925223fa45fc91911f122b649f88ee915724ec472456b922a232204ac921117d00fe48788ac805b00b401f4035921200d2011c023115500c6018856a810f0afc04a4057805a015a029c02d00a501560168054809b0224026404b8112012a027c089009d013601b804c809700dc025404f806e013a00cc019010d005e00b8086802b0054043402192fa00824b0c96f004125764b5802092b32594010495592ba00824a8c9850041241e4b880209207) (ReplayFast.packedGroup 6 0x30fe17c8c3e9aab1c9c60d43058eea0c1261fc3a9187d34f62898b209a2f0e8c1c44ba984e60e3a4ffc27303b6091a4a9c2f907522ea21d6c387060b09c43a7410b811e022c34e410586fe04144b5810b141e27ec18287c3140227fc322880107b20fac1f683d112fa27cc5058617131a255c48b87f505320ebc1d685c107150eb64fb898d12ae245c500895313690a4e1d68293070d33ee3e189fa95131e0c5444c5987da0fac5814bf38a9a123c2644305821627ec3e18304926f2e9c29884c891230bfc67d43058216282c082837f12d6283c4fd898d12ae245c50089370b820c144008cb107da0fac1c5861f18b2283c4b587fd0f0228221c5c80107d60fb43fa86950ebe0eb42868b22860b274c2f6898d12ae245c31f86510c9e192c4fe8bf30c3e188469e87ff1a2e2c0c4488b21075a0a4c1c3838b060a04f268bc3590f1e345c502872318fa27e269ec98d12ae245c1f58c599ab22c0a5f9c64b13fa193c328863f13a60d644c68957122e1fd41d683af1aaa31643ff8bf31a2f0ac43c782bb140a092463e804913f131663278651131a255c48b83eb17e72c0c590876f1a2d24de4da8a0b13f626344ab891714022fcc30f862118b225f440089f307a20fb41f583d913ee0d9467389371a7a356659087711a2d316631f864b13fa172c68f89f315360bfc1f48c5897e726d450589fb131a255c48b8a010fea2f6c1d683af13ee2fcc4be880113e60f441f683eb12a70d944a98ce7126d355638e8d178f8e280a5f9c9b5131a255c48b89d30c7e194432589fd1a3e27cc54d82ff07d2227c5f985bd13f231f459a8a0497e72dd44a9498f931e005400c8017117d254e3af8c951a8e22542868d1686eb1f1c543410b821604144a98375069e2fcc6a1cd5515612fce085810517e61f0c1ba834f020a042c55189a886eb042c082837512a7278c4a989e086eb04146a183749aab1f0c53c4d4f8f8e29e26a1c10b020a2fcc4a983ab11061f1c54e4bf394ee254e30b89a88217042c4f88a8712a60d3c5f9418b8316028c09e49538216254c0824d378f862a1a4a9c95313e12fce3e18adc933306440c3810e93171adc38386d092b706346a14953950e0eac44189138f8e2b02085c1050216278c53c8375069e1f0c55848e98c46217c473437594f20eac44182b78f8e2aa2086c5130c4623a44408062821704141bf896b021604344ee82b706ea200247dc0170ad50dd669b8a9b06a235544d942b79002193c3288cbf12a6244c4c583ab1352187c17c8c89070e1ffc14b88fa821b0dfc4b582b7021a0cdc1a7834d06ea2002345c01711dd0dd63e18a2712b62732086c2b70f860dd42f68d4f021a25142a7c93312350dd62f68d4f100226a431f864b0d161a340868bf3125e347c48842b79332356415b8337068e0d3450b8a49137e0dd42a742b792d2265c4958801197e193c32889a90c3e220459082b7160533a667480be9ab3265c49585ed15060d3c086c2f9075626a465f83891002187c3288d4282170dfc082896b021a27740858d378f8627b2686c61f1a19042e1f489d507a217b4085833306a226cc69b83e907b20fac1f689dd1352187c65f89d5136635544a98913131634f459087710f8e27926abc59d0b2e029c06f4d558c7e192c68f89de82170fa44ea89531226262c1ec83eb07da0f4417c83ab1aaa17044d48cbf19120c3c30f82970172042c590885f173a21c43fe8b03112621ec479886b0f0204f43b9838d03e209ca6aac9d912a6244c4c589b306ca355469bc5b31a6d35561d589a9197e322430f82971a8d0436082810d1aa71f0c2e94d479642351c581410d820a0dfc4b5810d069e354654187c7157a1d9456a495b8c7e192c68f8a94821b256c08687c3132d33863e18ce09a8f193c3af8ba7177f187c654869a821b17b46a34001804e0094000810c82170fac1f483ed05f2193c325868d10de2c0c5f98893111a2c84149838d027a2efc0854d4785f22dc46a387c312d1256e4ad8d4f8756265c44187c7133d256e17c8b7112b626a430f83ab197e0fac1f685ed05f2353c01c8005006e25fc2e088811a86043c438838d0d1a22cc3fe874304e5353e2f68d469a9b1f1c55e4d479352187c65f83eb07da0be41d58c891102350c0f68b2110e20e3458188b30c9e09cc43587fc92b70eac6a3895b137e220c3e389c49a8f0be43258d4d16e2351a6a6c03d007225fc2d9859c9a8f16344d4861f197e351c57085b30f8e248455e4d4b9912220458cc1ed1631351e32583d907d60fb46a34d498ae6028c2cc495b8756256c53a88831a7f1f1c546495b87b20fa41e88d491a7e258c682895a9a93248c682891a9a7f26a430f83ab197e0fac1f685ed05f234fc34587fd10d635241c68293164221c458188f30f0224843b94d4987da0eac6a1c2f911020c3c42f809d112604f269fc3e90756350c1f683eb07b232fc4d4861f1a7e351e69e8d4591022c826a1ca17110635063e38a1e8af3001c00585789a7b225c69e8b029a7f0fac1f6863f0c9e347c5818a8316e62c8269ecba703761a6a15bc7ff05f20eac15b83868e931d241394be78cba2f9a69dc5310b2d34e632e8c3a9a6f339c4ef4d3584e60e323afc64f0ebd04160828a0c9a6728243bd8a049a63281c3bc8a089a5f12a437e4d2d8d7a1aec45c4105820a2aca5dfc0a301c5))))) (q (q (q (ReplayFast.packedGroup 6 0x36d618f82b9064136ce05c82fd061d2c7e35f8b1e9b5b005c00c80409b4b196461d4da38f8e29226bec7c714a135be2e185b9152934d632c87fc98ff02bc017495b98fa2a5a069c0d3021a256a567c387051f075c1478272934b1c544f2496183b207ea4adc9eb0eca27943e389dc821b034c6a9810c91031f0c540474385460bc2086c0d3020a2204086874312c1220e3ac8ace8e870eac3f582f9069e1c844d4876d1afa0c346068c3f0ed61d640f68743070e26943ff4743987e0be41d58d7d0fd61fec63f8b9d12b621ec2f88d34821b0eac3f582f90d122b544bd8941134e0d3c4418b73135230fc289887111e61dcc08683870e861ffa086c9a90a260d3c61f8cf90cb20432446c7c71575220606987eb111a2004440834f12c12206440896192c2355e3e38a8291031d943f587fd1102267c6a2c7c7132d22361d58ad5069e220c6d58aba91031e043bd888105f22dc41f583e90e4226a461f876b0f5a21b467c8b7b006e092a43fc61b0c3a33e209cc139026602fa3e8c1cb0d61034e43a80d28703133c22e8482848f21fc33041df88c214f425940d393de22341c080570fa20be4082842315ae2b6c53880d3069e18fc0ef89cf048e072c54b85d113fe1ac435a8a290a3a0fa418f80cb019e14dc2d54c7f811e02343d84c0d8fd60fac6ce49ff839617446064381870222366d88ad7111a296a1c0c38115ae2b6c31f87eb13fe04125d4cc6b14f926be01e80390b351f76431804c870312f43e887eb020a2b5c4c189ad15b60d3c390880112fa1ff41e883ed07d628a43ba877b0f0231745818ac910ce2dec1c089cf009a072c1b287dd04951f460828da30fa2212a4a5c5d11a3922361ec8dae8fa3015c3f582f90846260c4d68adb15ae29c41a7888101a6077c4e781cb048e2a5c2e88c0d14520fa418f8bfb113e08445f8819305761de403c88b11166028c5d44247939e072c31f834f15ae1c843f58655154a091c3ff877915a22a142ee86290c121abc28084fb0195091e32a8aa5139e072c31f82f907a20fa43fd8a29150a0d942ee8629025a1abc05b854b1b5a0c3a0efc34f11021c844a489ad13061fac34480490b86254c1238a970fa2077c3ff8783150a012431f85c50b46169c24480cf0992043c2aa81891add1f465d385938a5e1322123c953009222043f5865f0cba077c3ff878310de2c0c44d8d45037e155463f810e83bf33e42aa85111a49034e5388ad715b625244d689830846015c3f58689100225f43fe8bd507da0fac51487750ef61e044378b03111a226c06989cf03960d940ef8a970ba2300a0efc9cf14522b244d683eb13060fb4437888d15a229c456d80570b6e355c24486fd0de608d4119873f150a26bc4a585dd025a04ac06180eb11fe34ac23c8cd881a71c841a782f90092170c4a98d45037e155408787d10992034c2c981ed0f7e077c1234da3820a368c6d2884a9b630d3c1a38a589b5f0e8c6844dab8f8e2a026d2c63f0fd62b6c56b89ff869e1c846d28bf10ffe1dd43bc877b0f062b246d589cf0bc627fc54b84a90dfa16ac10780ef17f628a24ffcb73069e26b44c1863f097a1fac17c865f0caa31745818aa510ce221c0268a850c521f1c3068abf025e07d44ff838e9b5718fc6d58a9718fa2a126d5c949135a260c32f8b031b5635126d2c63f07d228a46d289cf0bc636bc68e8a969b5f0fa451489cf06ca178c0e587fb07a21c841a7863f0caa2a9454286290f8e1abc55f854b110636b63d883a105aa111a6d2cb73069e25244d6898312a636945648dad0a5e31ac6d44da5869e254c5b98949135a260c6d28dad99f236ae3b38da9957e369e3e38a849b4b18fc32e8a97161f17345874da38fd620041ec8a5b0fd61ff43ba83eb07d20fb41e884bd05f2260c4d68adb15ae28a41a787210ef61e045648c5918ba219c5bd8381139e01340e585e306ca092c16a84470742220c1878abf016e1c9c09386f50de6039c11984a311fd0e064a489ad130635143b38abf0e4e1bd4379820f09120e046aa8a9687030d3c17c85bb0b2e16743dc80d303da07841c0830c9b430f646bd4d9f8b62124c2dfc6e50f72165a24ec5bf093936763c187fe9b371db46b6876b173935b631083af0fe91e262ac85bf0f12343434d86211ad9366608382489b2f280c6cac7c713f5216624488589b27175468e4d918d86084c3734d8f88be363628b84829b171d945604d89892613026c3c86710d9361634a81890d39122e2458d809b0706dc0b386969adf35145814d69855e09224adc87111660eac17c895a8ba71d9455441059ade04146b485d29af71fac400495b96aa256c6bd4d818ae2165a6bfc765138935f601380290625269613887750f0609cc45988710e9e26925fec08f17f935ee1c681ed04e535e63b28a669aef333c6b1869a9aeb1d9455b4d73825204ac0b981ce9ae315bc3df4d6f9ad22a126a2c34d12a6351267ec3a319f935b60d78b229ad714dc17a4d698f8604126b2cd650c11359e2a884f0994b21ec13945578d2e1a540c281bb0aae329261ec5b10ab230f40b1869a8fa301243e8810f0172038a6b2c1a30c1d358e0dd886f1135142e34d850b0d2d358611a86fc81a7034c45c85710f7e116e22d85969abf1bcc55b4d5d82da02c40174105909204126adc7c7157d127602484c9093a132a6acc21717f5) (ReplayFast.packedGroup 6 0x210477f8bec9e071e644b24f018e9a259277fc9a10b9e19b42d3880d0b463bf60d288ec9df71d945494ef980a209ba77bc2cf1a553bd607b85a69a5726846954cc399862afa779c9a10d02302c00b80151322010c02083309de31e6c4b24d47903a351a069c30701a5366e3f28d9a821b08fc0864eed8fee3bb2741c3071d053b3e4138ece8c7326840b6806a8c6f18dc03386389a8f1f7c6a34557999e155a069c23f01a5366e4198d9a821b1fdc0864eef8e222d12583c03d160d3bb618380d285271f941494e838fee041268ac03b1a2913ce2798e829ac7022c6b14977927a25da61cc827187135b63f28d6c9b9320ec6e44bf38b622fca362c7ed0d892e5e2a38b9697af1c8c5eb4bcb8d7e2f2a6eec70b1bb914a604785289b4b1fa46d24de3903e378a4bec7eb12f932e63f58cb89dd71e4c37e4deb86c637aa377c2c70ddd3abe29e8eae9b7702cc6dd4ee995861d645624ee789d214dc2764ee58eca2b12771c9a1002e005400c88ac9dc3251c5044edf8eca27aa76ec76514ad3b6e4d08017002a00644814cc399862b421b6c36d1db139060598e409db3268400a8019002e24a2609c9a1182534ae00b8d2a9daf20041e88bbc9dab0fa45fd4c4b87660cd46254ed3874236da768c0b906213aae73e8eaa9d9f192c5ea4ecd88220ca2765c64f0f0234a2764c64f18753b1e0678ec58b663882761c22706512f061e98bc09d83181c1cc4dcf992a125c6e74ebf885210b415782e29d7b0bdc1904ebb81aa043a75cc40712193ade3c7856d05723ac2126c2f704993ad60dc8c449d67144c286869c9d631adc3734eaf88c212d2756c72f18353aae3c187b09d53058c2144ea787660bdc1874ea58c3a186c5904ea390023a860c8859885bb0b6c16e4e9f8f060fbc2b64e9d86c632ea69dc5331a750d4e3c7856c80bf01241a9805e9d37140c3044af58e522bd274cc1af0d2d3a5e14a84269d2b0cc412c832a86470ee418a8ca706453a4e13a81e09d2316dc5c74e8f829e183a746c3b3061d3a2e6fc87810f6a1ff2057c12d025602bc0804bf9869e2fe2744c6d10f760c42743c4eb1ba213b2742c0791152087a741c4771d031d342a284629a5320843fe41ef8f6e0c8406d80d9063a06443d986e709262dd45838c9503de218c6944d8d95fa36321e3c3c5078e01aa24dc64b10461ff42cb8531093539fe209879b102939f61578d9c875f1fd43b583af17391a4e2ba869298e717fc2fb818d02ba31ca73dc22d0de939e668686950d2e15340b08b229cef288c3ac8a249ceb102c4084e738f3e102440749919322005c00a8019120139c63fa868d8d1a10a2158c7ff17e206241588b02904b39bc52d882515bd39be40c883114b939b627c87529cd7018c47a87729cd31b3c6e34dd79bae1832733c2f71865371617b833506390b7616e8b229b03114c6c0400f801e37126d6c00f1b59303e0078c0e9a57003c695407d801e01f203dc00f00f50106007804080ff003c03f4043801e010a54fc00f153d011600780449253003c494406b801e01aa732c17d02e20e6a731c7e90caa1ff2730c5df0249397e04d88509cbb145c2824e5b85460bca72cc16f02a1395e3ba86fc9cab003c72a4db78676312a294c5291b6d39563ba877b125222b2729c1db044139462cd852f0b31393e1b183fb19753936007804300820bdc17c8901190e0252725c1f105f60c42724c363065d391e07b832a9c8b1e5c6f34e438f26203a720c19f01f538fe32a8bd49927124c2b78c929c7b19e471dc4b50b5938e63ef87fc9c6f0ed430e87f49c6b03dc1984e33877202f418a4e2f9c5e08e2718c4071b7938be1678cc09c5b21242254e278ade389a715c78518e938a623386bb0da1389e32a85989c4b10444074e2387c62c8a5f1c7e917c538862b786410b31387e07785d10b5138763048e1b8a8e1d3270cc7990cf620520c4c1870312200270bc2c305e538561b280ef1851384e2088814838b071435742ad85720ab2708c1dd03aa0c32156c2ad084d383e16f8e0d8ab21ec2705c84d10212ed617b833517693826142839e9c0f361c0254e05914207ea701c52f0dc9380617b8335063d37fe1428413073d37f630986b09bf70ecc40f8426963307cc58c4df98cba123c2cb4df78ef231d26fac80117e2091a6efc2370df924ee1f8831f0326200245ec09d02750ef61de885f117910c621886b0925b03742cc43bb90be22f41dd4011829a004430840138cfa1822008c74b073d003e0098011001e00846ef892d1275377e0098011001e377a496c7c7125937ce16282f085af0f5c16b4df18fd60fb41664c398f0230e26f7c42b02c2109a6f6c5d50b4d2f9632e8be49bd708ac201832e9bd30fbc5ba87fe9bcf0a143a74de587be0c72632c7eb18c9378e3ef8b9a9bc31aec35e88509bbf1d9447f4ddd892631426b5c4e91ad613b26edc765004137660cf860c9baf14fc3074dd5842e1b0419080db10ad374e2498caa960f125424b8b069ba3117425d4dcf8b6a19245f54dcd87320a7c1cf4dcb832e1aba6e4c2df0e421ec26e3c7bb06192676208839691f3267400b801511f13716306861102fa14640354dc38d7a0bec3df436186c20ca26dcc03d164236e26e0c7bf063e0c7436080d101aa2c226dfc67f0f3a20526dec84517d936ee0cf80f89b7314bc6dbc1951605)) (q (ReplayFast.packedGroup 6 0x1d32802c1a5033e0e7a080c19f01660402801c7031d6140061f283e716053ffe10a87870dcd3f4e00b8fd296c70bb4201844e83df085c75885310f6e07bc190831d16ea12640c88b629b1b36343a64e6f9cde296440f8adc9ffb09f43a94ffb8ade19042d985969ff31e4c40a4ff78de61bf439482369fdb1e4c60d4fe78b46169c25880ed1b59381e0db81b91c0d0fe646383f89fcb28947eec7651451342639486f499d704cc675435590760d546844fcf8d023f3a7ebcc7d16da1a0433f8dac9f9f19fc6954fbd81ce0df27d6c4190ce620524bcc9cf15ae25e45594f4d947a1bc63ac8a3e8ad715ac33f86f1101220147798daf846a0cc47eb85a117651bc62b5867f0d021bc440784171db11bc62b5867f0f3e202c779456b8de236bc2b546f180363f3c378841708323efa378cfcf102a1bc47b14daf9b5e20547d68cb71fba16b26d7c4170832201c7de8fbf1db201fc7f38327864e1bf22b5cfe5183e0dbc4088fed18620f44208841708323d3404a8fbd002a3b6c2b58daf00413f9640b8c1f06de20447f6841708323ef400a8fe49feb1dac4bb4ff3911e04ea783c5c71e0d3fc602a82649fdf22ec75f4fed882e106400c4feb84560cba7f1c3671fc53fa65428cc5998a29ea7f3c01909563d927f2cedb107600827f1c41901d60cba7f0ca931fbf3e745464fdd895e01127d6c0f71f593f5e71a83311ec63eb47eb80409c6b106471a4fdb9dee1be27eccac10eca2b7a7ebc4af0df93f561fd839892a320b456c453998fa171c29c89509f9b3f3456c4fd3802a00644724fd18a8e06a416880169f9b3f345694fcf81ea16b27e6c75715813f2e3cb87951b593f26450886c9f8f1d644f44fc58d0203dc37885ac9f87205c4084fc18a063daa1aec35d19753efe25784b1002a01127dec233002e1e742a44fbb8032005400b89089f732f6c1c48afb8c262bea7dbc76515910bce136826b05420bca7dac79910293ece033817301961aba634c35918d13ec637a823506d93ebe20b83289f5b1e743cf8dac9f5721344064f65981616b2752c6691ec90b0616082f08f5f1ebc3fa4dfb86ca30a269ec60d0c12051c27d806a85630ecc40f87df1bf610a45cd82950562058c69e4dfd876610a45cd81ad1bf921fe2e485a286b708bc75c40d395321ffc44f83d114320ca4486835b13be034c4fe43af8fe2303475283af0f02196469443af87da1db43f8887f192a0eba752cc0d0eda1fc44008bf10cb632545818ea5075d3ea63b28a8c9f4f014c2724f8787a63e1a141c283002d3e963cf880e9f4708cc113873c9f431d645484f9f87860f040354f9d8eca2a5a7cdc3fb06512dae3ff8bf116d53a5e14c8e96970717b44aa8b829f333e644f28711156d3e66381871d13cd268655f871d13dd003e4d0800e981f268460740179342005a00ac9a1002900664d08018981726846054b1593422c52485c9a1121524164d0890480a72684029405593420152476c9a111d901ae4d0806a87770a641dd4f9793420e5c1cc827f028e01aa7cac1f705320c32601c367180518c64d086310c5e01aa62dc5b718b53e4e152820c9ef72ee433685c501ea03dc40a85a30a8a36b47bd82cb073e05bc0a94f9186ce339a1a4c3491b651a2e4d080190d1532664d0867b0cfa32627c7c80f1dee0cc27c6cad907be295a7c5ca1d042e2aaa7c3c33f1f0d3e2635886b50a3a032a7c3c83519490f1e4d083c691f7268400c88fa9dfb268419686f91dfa1bd27c2c75915853e0e2a08611170a18247c0c1711eb93dfe7bf882d105e2aba7bfcab110662b527bec82d1062295a7bdc413072e0b2c40a42d383520b4a7bcc4910a9a13227bbc2cf046d18d64d086330c6a01aa7bac62f0c1d3dce41483df10053dc63da864b17b92a9e7b78adf0fc62a9a7b7c7df0fd22a927b6cad70fbe2b627b5c7530e9a0b2c14440959342005c00a801901293da61e98c5f867e317a7b3c01f09fe0a2a7b2c9a109f601ac31681410c192d963978b649ec703d41984f6184022eea7afc79f10293d760cf8f269eb706a47a84f5984fe1d3a7abc66b1e0d3d563e38f3994123ce45014f53868a27ca7a8c1a10c19365e6cb8a069e9f281c3ad8a0c9b2f28343ad8d969e9b106420b898e9e97085c10d81f88aab3d2450644698aaa11a42604f499b2a3b827a3c1cb0d693d163ac8a06994b1f941d282ff17b61db45fd8389070e144c0ae8759173a0ab40ed8ca4917b17f42fb818f11793d0e2448eea99f71f1467d4f4181e601ea60cc3eb18313cfe072807a8faf1f5c2274f3d84562432054c0a902753cee079814b01693ce63b28a0c8b3f197c40081910b3d3cde40087fd0bee0af42968b6a8e0b1adc3824f3593ea0bfc4f94f3394ae3cc63b28a509e5f1844304817102a13cb6032863c9e5728fc794c76514713c9e05981509e4b26844088efd10193c8e3b28a089b5b268400a8dac9e431adc37287070e0227aa43cc87914f1033607480cd02593c7e29a86110c1205c428e863c8a6b14d428a82f49e3b0f34308860902e2147c31e4f1b84560ca2049c1cf012605cc02881289e3309fc78bc179079d3c56164874e9e27083c7584f11882e3c22787c40b082a296c1d18a429e1b19fc785c79910193c263cd880e8f430b443d04f07894a168a382c4930e0a1b92782c9a1002e006400a88fe9dff) (q (ReplayFast.packedGroup 6 0xa260358289018a01f2860c6092182183a864c5830065431e1c1807aa18b2a5c5648b8f14e13cd61e98a289937326c79a50c387d2285a860c1a3204542fe5388ac917162a5a85ec9c10b6e26f285dc235066142e65738af113e542de51785bd146d42d652183e9145142ce26d84d70d5942c65218ac915a228a43c2889ea15f171460250ad94720f6452850ab82960052854cd8f0906147c30450a794860f6452d50a583ea2832851c01502a1428631480329263290c56d89ef1452296c1a183d31261426e6958dad06612e5e51c8a511a2e280a43fc3d314a1182e305877b0ef22b0a305cac50f0a2b321d6c87f213616a21cac6d30c160eb4661845f0ea63c5457e83950c2206a45cb509f95ae20ec52d509d943e0cec501509784fe1d4a1d6c3ad0b06425a84dc6751b5920c64188ab315b620f452d42518cf61e6412848319062296441b8ab0906320bc4188a4ea13319dc2d15097875a1b4c01950959e2a09fc3a787530a021e92849c1a51b59182e369860aa0e341c454c50918c021d342a387a4a11f243c519508d935227ea845cbdb14912cd61a18b3489eb007428184f4a0af18b40354f4da1123d3280ad01520ad42264d48f44a0e7254483946f1947a1bc45215041a0822822843c1e900f942165188a871dda27ea7a3c8451e8d42068408f7d15aa20d452c508194b62b6c41d8ad6972f151c00c460b99860eb43058601210206a42c18033172e0062305c3ad0b06182a841cf2b1485356600b8d58a0fb0eac1d289f69ab33c1400a90089263290c5148ac91ab227ba46fca3917b62942405c80b156620ac52d480b903e207452745d38ba62aca352cab30b662a5a305c033079a007427ac61102e206840a843ad8da61a947ad83ad101624c483d907f09ea182c23890488c17363c305480b875a41fc27a8e9b167222ac27a907f075a2ce474d807d00fe3d6c7828e9b1bb51a961d6907f079a182e3a983950c1d10c639587a4875b1b4c1d644218d4a00521d6c93120fe182c7ad83ad0f961f0c2bf85550842202c5cb80148843108420e86090a02304c04a80151b5a3c147e9868b065a20641b184311d05202e31f893109ea41fc3058f5b075a0f44405847111fe23944b587c320f9202e6c7860f02a201947b543ad926213d483f860b1eb60f4458b80950032005478287e50f96155472683ab11be202c1d648df91be1832498cf1520fd182e1e6860b210238741e68930a1030b443a6507f8da6330a83ec8ef100141ee00a853f1d1d41e68348ade91df40e43328fd3003200544778f04a0ef006483ac015120d40868108a4292a3254456f8adb10422b5a698cd31141d10c62198430a0e7290c56f902193de04345065015a042405441a8a5ca0e328cc77689fca0df0004488506d94aa1d6452b4ddd9496291c5298ddd14ad345e17c8d16a0d73d147768f4ca0d32b4c3ac8ad8a0cf021420d50658b8a417a831c33b061d41865148a0d152e09344e7505f8b4e168c6d680f50956011282ec4cf08ba12ca07dc0b301f5416e56887851591406e80d8a57106e2aba6efc72d1bbd412680488fe91df20644774b1f842e2c7a578caf1144e0cd452c4af195ce2bc2498c60f00320054498848492a3254456e881b15a9408e058904897232b5c52d883f15651fbe5c88a430fde2b42441c88315b5209e8118adf15ae209c559505989ae146c243505795be2b5c4148a5aa0ab29441d98a028daf200456f44f589ea3d6c00b82c91826415436b81e892a320644a850559e2a330a829c2df14a1414614081e8a09f104c20a8016a02b206c81047e18fc24052821c96b0fd6290a81bc8010ffe40a43bd902a9e2b0b4478a502f95be375c56050158fce2b7a7e6cadf1baf1d9456c460b8352068430544f5a02a40dc27a904309b6133c26b847f1bae14043a68fd10c11375e04180850842107400d8dd702a241240b587cb0f86155481786750cca3f32817c01b0b461abc7e6cfcd205e413c11383630b2a03ec196504f9d06290c51c875b147941360828f2aa0971d9451f504982da0542821c6d3208540ce37f8733204e408c0828a2f148a28cc51d903314792bb65768a6f152a16c45585039a05e2b7481c8adea08f041452150438106405400f801b0906019c0a88dd689eb40dc33d8b170c1213d4821847f1985411617c8c46a087007c3698482a08328144fe8a071bba27e281bc6d3206d40fe53f8bef15013e2e7c589e2a07b101c7d5503b89b6133c2d15039905e2ad281bd01501060f3400d801f090a019c0a8860ea06b2ae45468ab714ce40ce2498bca8fcf1f7c3f38ad0a05f40cc8178adaa06720644118ab2a0631b4455f502f903a2ac2813ca71204e2b5a816cadf152e192c559501da03a2a32815caab0c962a3a814cad91526192c5575027952e2b446ee8ac8a04b2b142498a6c992f325c55c86bf156d408e8118ad9103a2aba811c81b10662ad2810cad9103e295a3f0c7df0fc22b4a80ac6d32029220e4418ad4a02b40542808cc2a03f2a543258ab095c72b8c55e501d8c962aa280dc8351066293a80cc2f706393d167a28a08a02f0bdc59a50159906330a809cf7f15ae2b6c41c8ab299872594661501195a21d5c55f500f957a2b543b28adaa01b1b4c2424dc186660cec19689909a4737043df83ef1a45402e584831ca013376c455500789f6) (ReplayFast.packedGroup 6 0x41343c984cf19e212ca88ec5430a8e1bf2646d0510462005a13dc27b03d11e163c28c8ca14b42944f74cd5902e3354809477995ae1de456f4f8d9f1a289288dca5307be288288cc27b00d5445e143839ea22b3adc5915051a0a2005a889ca690b6e2a3a888cc8300fe443e3a684430f4925be042896ea21b08d4194510993a62d144f94c558886387462a403380661f0c884510b9aea2b12884c6d3168d174e2e98aae9723406c5c8510790823352019c6d3006544163bf8c94a2071dec632510192d61fd483e8a4513ea378c51650ff8fea41f451b89f5194228b287ed09919e2151425a4c6795922a5c56b8ab318ce29c287dd07d1b1227d287cc7f50f661f945178a3b171628ca84fc0eb1b593df67be909ea17b198c3044115865204541984d6fa17a35bc2dd8a60a1d3058c2165075802e41d24d8c9b115b941ae4a8906a936326c44a68a4515b243a456f506ba0d641ca875d06f21d5432e51f8eed1411407e80f8adca11f432c6328a43211e28da70ec5011c3943de17582a6a1eb0a0c84350f3850607a2878c0410086392270dc5011c3543be51b864b146543b6507834b14b9154e2a98a56a1d730fc47450e994ba3e1c5154ff186c600541158deb05da039c7f850e78a02199430450878e9e3bdc84387a4838b19a40e250e5871a436e1c3818d0279123604d8491091a2c2202ac05506f209925eeca8f17ba271a655ca6d139628948128caa852b0a543d850d9950629d42dd89be84e70e341c482b504e5435e3d98b8aa19f050403550c98fca433a831c4930dd5417600a8145041936261d98a2c90ef285450e8a190ab236220b7c16f10ed414e12a84469ed728545c78a209b1328546c48a20994b265c4958a311502285c524827919493b764178f049b9729044f68ac714b20cf45134b8994ae0f4c512427984f2285a377d05313c9111676c8bb3125109e61e98a488077182c3fe40338076428401986692152183426d84d71b9500ce661803b0dde0e5413c863f0cca00cc39d8d5912a2111486444839fca287a222c2c720c62434817904310023b746d0908288871d3416587528067330c01d86ef04f2198c332905d12a200cc2418443002a005c04a8fd31dda1f2c45f44438f2e1d3c16386fc84f3330c01d86ef12a242841ca84650dfe42a485986090c1a136c26b884b0a0213ec357816b088610fc222806b1eba428c19582790e9e0a9c3ba879703d62e225f4c33b06a226da5c4d02f20861ffc85a90db1472227c50f46efa142199c58b90a90c12183426d84d709f61abc0cb816b2146083686f806a8077330c1ca8f6b090600ec10690d70106020433c81a7033a1e943778be920262e244b588490c7e1d3c14f829b089a43625f4c08117d11bbe31f901307061d3c377833120c5436681788011dba368479550d799863dac241803b041a435c4b886ab0d0d4326864874ea1af330c7b584830e72133c26d9013007608342d4863f21ae03d4831d063205e43643bd8a2512fa28fa86cca3b12fa288286bccc3202600ec10686751ab218fc03e90cd21931dd4831d02f19a3410c3fe44dd84f2334403e420d8076330c7b584830e72135c26784dd09b60e5412890990cfa432483185890f96356486f867d0f3643343a6874f101e01f410686070dde0afc42680b504ca24341b880fea0c712141e680670c1e1d343cd90a298231e6c6084cd1844a07a25e4ca1f20c6280a5cbca2520c62822162c79b0443433403e403b99863dac2418739099e137426d839508ca1bfc78e847b21b2403c86485890f96168c304860d0a02034c162806b1eba00ec110893e9713290c56b8a9715922acc56f87eb0ef62f22427c1fd03d100ee1ca909b202600ec5218a97156628a45a58ade844339840948371039d00ee0a8801b072a330c86b82e9025e212439c84dd08ca1bfc01d81eb1f26097c2248b968077435c13c874f059e0ba401d82a704ca0dc41e540d381021e94863403b8dfe404c4b5828d025e1ce411f87412136435c0a88c9b05520ba413c80990e9e0a9c3ba82cf07420f2c427803b1e562e24069838d0712076c13988b3115e21745bd821f04420c6c24a8cd0858b04bc424814102de05140b5909b21ae01f414190cd044a07a416281eb089a2e5c5218adb15ae2b2456f90b50fd62e325cbc96b21b62b048568b96a1b33c742c190d8a1c71fd43f28f2a9e5343844a78f28a1c328fc4d48a08a1bf1e6c13c874ea1bb052c03d50db8da21adc77250d999863dac2418739099e135c1288f1d08f6137411f83950dfe182430685890f96205440887750f361d2c42690d7032e067c0a0814b1cc201ac03d828d05de07f415381e90742083c113900f109f213c75890d91591213e4b98a1f156e280c4e28db70dce0cec6d9884ea1b33ac477250d7884243567829009802e4022241c72f093e00cc6c7848321521d347ba80670f2e068c851504da1aa3fe27b5ccc30e7e1cec2678033072a413486a87cb20263daa86ac49f1c8619f44028eeb0e9e0b1c76c504d99861cec0199013072a1f2c7fc8f6ba09a41ca019c49f006612141e680690ea635941418f6aa137426c07dc22b06520cc41b380faa1a71e7c11686fc9dbb42b476e8a5aa1a340e408250cf87560e32866c2830e9d431e0a0814b218e01aa7dec33106523ef402050cb94ba292c52790431791)))) (q (q (ReplayFast.packedGroup 6 0x23ec032898e840729c42498a9683cb103c206801682ef00cc39b820302ee242447281e51c36097c78a81a91fa5080e641828712de13ec280874f040601ac3d281471e2a445a0bbc7c90e6e05dc70d910f0c02140c12f8f1503523b8c83d801700421dec398425f9c36443c281860109f62544890912482ef1cdc01986ff02ee1ecc7b687df15921dec373820f1212079488888ff09f61404143825f03d105de39b8951006623bc48481e502ee23fc8888ac915ae0a1c10184fb0ef634f403587ff07a239920bbc03312a21cdc477890903ca44440bb84fb0a020a1c12fc2030e9e34f403587a51e2a39920f2c14f0a322ce430890951e2a13ec280806b0e5600520bbc0331212254445f807f00fa444445680210f4a13ec3bd874f0ffe09fc0f283d11a7a01ac24f825f0c2605f40bb8b9b1c5a240a477c96f11de2b2456b877b0ffe0f4428c88ff1213140c231874d0a8a443a477c96f121223ba4b7cc83050e07a4280874f059e1e92484c14f0a322ce430883d11e2a155430985010ffe00545cd83ff0aa523be47785011d0201fa477d10f0a06011403d807d008222b401090870b5a1dec13f89091a7a243c24f88f89087128423147d795a2314456b4519829e2ce46e683990c2218c424f817d0a3218f2007cdcd001d1cde3e3903e801f003c1cc44df8d66137c3584733961a01fa398c63f002e3c144778e388e570694395472d802a1a2a395c17b01691c9600b90768da71ffc2b687b3217d136e78a825c893f18ac82b44878b5a03b42f544859d5e16b2218c0191b5a38ea1cac3b70fe90e0664a88b505c907b60f682fb042607821b0c4fd00310d760348f2c85d70a941e740658686405a019c3cd006610c428f858305d500ce1ca83cd00ca00cc7fc84310b0640fa14fc019029a1842019c3cd00ca10c428f8613072a1b4c1c0872b0066007422f861102e23d740a8806b032e2ec46618afd16361dd414f829b12a22d1c314847110921cfc226836106ba423c4d843cd90861b4c218851f090a007424384db20b20f3403286131e3a1844316849f0e5605440cb86b5102e2114392449f8862147c42186d3090a019478e862d079a184400e872b02a2020c24f472b8862147c42186d3079a019478e862d00d6425c7f44725950a422c51846a194f2156452f45ab97da1a9c84c458593ba085c50b457b8d6e2e2a28bcf351485117602280410b550d8681c9101211e2b7a175c7250e56121a032c4310a3e1ccc28b8361072a0bac88386d3090e1cdc31e8b9100ca05dc0be845c85d710c428f87330a2e0d8440b8395104e18b4350901500d61b4c2428ddf05d61f5a28bc7c30e650eb614f875286c31ccc218860106c219dc33a83ad0e621cac24fd10f19850eb61d684310a3e1b4c24343ad88621ccc1b086010a3e1b4c1c0900d07590e6e7cf839a86c30d8433e867b0862180428f849f0da612148068018893f0d8436984310c6219f433d83950c0618046e680330032304466143618e6610c431f851f072a1b4c819896f093e1214243863d003e1cac032897121220a2c7328360893f1b4c6619033086218c46f984710e66127c39680570b0a15ec31f839515fa2c6c70d877504fe0a7c14d8687034e06740928517211e2b6455a8a9914e629744e885b11d691f6e7ce8a928a2f11343ed8446893f40cc21886311be611c436986ff12e241e464b9027093e1d6c28b4df38862180c1ca8df2a0f310c43008afd0ea209fc01950338da610c430090a11bbe40362218cc29be73734019473390861ccc3698fe88e671ccc218860115fa386c22187751bbe0064421867d0c7e40e45438e391509210e2c184308e6710c41ca80330a3e40342e4c6031b9a18c222ec843089a37cc40743619986007c3998725047211cc413845d06c240ca1d6c6790b920eb26efc6650cd200626eecddd14a9117622e801f1bbe41e43f0803a886310c422f8ad320fd44be1cb82bf0891202e4058adf156a20dc52e505386c6414c486512d94be16f453c512b88e21cfa5d5ca17175626fa43fc87f1471448e7cf8396a1ef434c39f5035878209dc87b4e7f9cfe3e7a760c29b072d39fe23a87cc95a7359470e87d58886006228bd0351581127e5618ad314d62a443058b8a886341fc24f8033072a145c73f8b390c12183469e814d07260a9421887d5102110c628080330862323487a44318a0201f4218874e9cff0e54019912d0da644c4369849f0f860f3228bc033072a145c895860888631e9421887251b1d145e1ca80331a061b4c7609130893f0e5424f8cd512a1127e83f849f00660e5473f86d3225e448c28b912d2242447c824512f8da60e54019907f1cfe44b489791319d1e4122897c39500663b0473f512d9906181c88b512b8a2e3e5a890d1230c0e445c31f839f04fe0a1403581792252448483d5129915a008447288ff224f1dec71c51259d82443a891c60f07261d4a890c1a70169447e33e814f1bfe41ea73fd07f093e00cc1ca86090c1a34f4280827f0da60e5c13f814d16720a94843814d1cfe3562826c2270652097c0f44e5581b23af2480c04100860ccc19d832f1201127e019839520fe127c7228e55050e005c0a6839e9cab41fc82686d30066391488f863f1caa053c747907b079a069c2c480b49cab254401088e511fe395471c511f96724122826c49f072a) (ReplayFast.packedGroup 6 0x2434057431b87a2083c067831b1c9228a20e2c8431a7a3194824416d81622b5c01780b30e721cec31f8cef020313742ec8629079a31ac615858b0912083c3e58ba30b4605b431c8d5d05de0dc40e5805104ca04ac01882a5020225bc7ae40b1805e254405987390e7633bc05885d90c521d944bd8941134e1f7c1e687fd0f0a00ec4008c3b0eea439c1e887cb1412316451f8eb51bce159426e81c51bbe356226ec5d90c5211ec2b2858b0d5e1f2c5d181cb1ab902c631f85d90c521d943ad8acd079a439c74d858b174618243e5816d0162357427d904906e2072c028806b025607f40cf84dc85d32ebc69e904882e740ec421411f850e07a2017c9510166403c39c873b005e05cc1748abb156e2afc528877b0fbe34a43bd8aa9157e25cc4cf89390eda047c2b642e985d213467db8ac485d312f411f86ff0d6e0ba456b8949130626b452d8ab30ef61f2c506834b2006083c1e6876718d63fbc24484d10f6e1f9c7ca89090e56200c1e883e307c213843ed85b3163a2f4c0678c95065e218c5ce8367009e360c0db8111139d13862e388431a7a2a7c143904c89a3242469442e98dfe1d943ef89a7128225ec52b8aaf0f9628241a58b9b0ede0ac461d8771197e3adc71141738166403c4a8802f1fe233bc49c899f12e62aec55f8aa914a21dec3ef876d0ada34a408fc76b07c22c6a017c84b12a202cc80787390e763f4c017863f0cc6199433487cb1fe2047c55d9127157d047e344823f0bda047c56b8f050ef633443fe87e7050a1cac206909b073d047e3b287df134e25044bd8a5714120d2c3fe878d0f1e1dbc15887711d5100be2ec86290dfe42cc26f8fc10d5a162c268856309c21f2c5d180b702e602c401785a3032e18e40a8811f1fe20ba449c899f12e62aec55f8a5114062a343bd87df06960ecc3fe830f0cbe0ac43dd82fb05fa1b941f08b0685d337f456b8f050ef60ba4801820f1986099426dc2a509b537f63b287df14ae28241a583b3061e0bdc6fe8a2507a2426a7f8cac51f6e2ada7f7cad714b6440c5214fe98b9a168a7e9c0b3168d137674d84dd1ab13f0631585650d59028605080be9f472dbc309858a8607001c18181d7070e0e341eb813c9f3b09fc1ce4f7385920e6279ac7cb14193cb63f58cc691f3006447c4f2786c63b0c4ac90f09e330e8c1a584269dd329843258a649d03058c75f499b8f96282a047c6290cc617147404089811e02244cd849309913aa63ef83b31d513ad62c58f970e9e3e7c78c4c5985f20eac3b789a90ee2200462c8cf9110e059c0ae831303e209ca754cb6f07c623a403c81631fdd3a1675882b90ffd3a0685e8eaf0b45399600f8fc09cb307f413e82a69c77012c2654e3994762f6c5294e2d945e2f6c5234e1b89f6320a6f9c4fb02f601aa6eeccbf2229375627d87529ad3083c8014b3f967e1d4269ec14f0a322f641cf8679050a005264bc1890d3131966418d0309f63e7a2aec0631642238c2ae4bd38f1a125c372455d960615745e94c618c6234f2421c5031085315670a89f497973e7c7cb4b9b8ede1dc475b8b1a921318fc484902c92eb3e7c12e42af92ea15b415782b904892c6e3ef864f0ca22c0c5908621076a1fd2586c27f00d52ad61da8ea90fe926c627d8520931b018c59088e3160615740c4869a88b314bc2c78459093125fe3e58a7a92e32344235496f87f60e5a484c5c70b4516964df85c314bd0c167748ac8841319a430640b381660dd20bbc5cd0b4902ce3e480b312de1cd456383cd12a22b6c0bb8a4115aa1dec4b8898d141625fc10490430ffe31943fe83d114b218fc80f89090daa0ca474a8fa3060a43c428080f11fe125fe4d5897f128a0ccc1b18a5907b20ac2104c97112de263418c80b3158e2b543bd81771482410c4a883cd0ffe31941e88a5912b22424104904d21e12636059888292e302cc5638ad50ef605dc5208951113e289a4b7c0b302ee29044a88eed0f92282a4abc0e7008102ce3e480b28da71b0437240b382ee254405987350c4b1f1c8424305a21e315430880830c5a3c9a069c5ad09a6169a059c0b302ee0f344b787a50f8e1b54484873d2086254437f830507a23a544ab8ccd047e0c64369830507a21ff4312863f1352184c3048e1d0c1a13ec069909a92af03d407b804121ea140470d8f2e8da7260c4d68ac914e22b5c54b877b1a721b4a182c7ff060a0be46994625931a255c50289f90c4a27f24b7c0b302ee410c4a8896f0f8e326c86183048c4b197436943058ffe34cc31283ab060925be0bb87a48c170b843d843eb8b6e124c6308cca816705dc821895120d625bc37887350c161ff431f87ff18ca0f443e38e9507d641048138ddd1352184c3068f5d0166067c72c816b20a50fae1e88e9507da0fac31f86ff0bda16347c880f501ee3cbc75785a30bd61a244b88983135a2b245688a71048e12445e5497187a23a5407b80f52112184c3068f5d1cb205ac829906c92df1bc430590b1113e39da481c9fb0676285a263c86111c6131a182c387060a1ffa369c4930da62e2c37583eb07da1b0c74248fb83ce38ba477c3ab05f20e1a45fc6c31ba922b61a7835913691e963e38a308abf08546b444c7898e1324284855e8e633e7c7ea472b8e563db43ef8ac91452296c3bd8f728e5720043fe8f8d0ef6446a345c6310c19097e4c88ee30d16)) (q (ReplayFast.packedGroup 6 0x1d3c4228f150aaa13ec28182710476290c78288df05f2431c07981a51e1e42e41c1830f160201ea11dc02f102a0f44406884504763eb485c8ca4847723bc04a40f3893e3a9430440c980261f1c064903e81a715147c140c98192004c1e6802f0f321e6c12f873515a61b543e48f1f01a61cf425d80f3150a1e6c3cc8725192208ec24286130c1218343a5814b1325324620c8b131c1503ce2f48fa681a7210c0698dad033e03cc07b80410c2208ec3a581e88e7b3a6c1aec35d1cc9097e00987c7150a004c1e680c9005e1e643cd873d0f8e097c25c89150f921bfc04b877520ea29d4242861314be29f4304860d1362124c3a5814102961bac035807b041e213a242d08d1461097e12f843106ba1824306819f0909121e87f88110c263d4212fc02f08621f9c73284b5090e43f2064c0c91b4e004a064cad3049e004c0648735005e1aac3e4880d102a2134205825e81930324632cad3049d032656983cd005e1aac06484b9122a203440a8f15109a102c83a4bd3a19a417403e40c9805e2034064884c95a71f1c00940c999e22f4c3f3840901a610c2056d03d1029004e39c8013015a137c0648a8489bf18a45d190b309be065c56940ad81922a140648a4315ae004c39d823f0e7200bc63287751922200c5148ac9157e1adc4d68983129212f437f8eb10dca12246538a97092e12545cd8b41015a0f9c63c8f34815b2afc3b480ac900720441688802994f171c84c4c6580262034017499383d201ea0fccf1509a904063cc86aa819300bc39c80131022203463282d10eea0f4437f8c9118b2102c0d084190c1a184c4658101019238e40fc8eb10d6e1f9437289931466284424b8495168132463cc8cc298cb0b443f380d311da3e0c6d64b9b85fe3da246fcfad082e3c12465c939133e2aec51c8a511f0e287a18dc19b034a04aa080c10111be07e63fa8f2b0eca0e9452b41018f6e1f945168c911421004e0098a85197a004e66187390e7600bc00988451746040431486091d362e8c3a5803315a63a940a587cb026301ec1e581fd03d2095472c41018202068440a4101879a2b4a009cb9b0e7212f439d823f005e1bfc42684230202004c56b8ac9157e290c5e481310c1a182427d88150eea1e6c7588f05041e06040a0890d00d628a414680ac82632f245648abf0dfe04045218ad7084612f411f8631051a31943ba879b1d623c141078181015a243451440ad952e2acc55f86b70dca125424b87671d6226b44c1894905fe341c10e8b4116120c6c64a85730262227446580ad08d602ec0fc903098cb20545e4c40908163c12009c02f0e762e6c4268c650026442a1e4c2ef088d004e37f88150eea1e6c62c8ca71d361834009814b028213ec3a5807b00d6074c0fe82ef054e0e8421d83c91d86213c1078c9b1d621b9c49c899f12e62aec51c8aa9143e280c84e8bc90d82366c72f8ebc994f184c3e58f2898cb2134204840b18b3006426ac015201104062e380d32076426442184d517a633c43ba879b1b5a03cc0cf845d0c1a1a2c13e81fd0c260bbc15383a10876040410790e31592400c55f4bd388121f9c6d64b9b931a330a569c6291746176454fd0230b152636280802f0f321d32359c4150a3201ea12fc3d1080e102412f416b8c1a1acc0cb816b214523be3f288ee924b0d0c10b82ff124902264d18089132925fe00b80191155097e00a825e92132c2437448ff83ea2e82425c417101d200e20c8f048fcf19dc0d281a10c22121606984848c730dc4227460b975e01f2270c50315a5137620a904f20ed0ba67168a7081d303a402042658efe1eac6c28b0282e7170453c416d93ea0d444dc4101854a0a8c13240b394a60d2c50240b185ea1392017c0b3205e02cc80780b102da2aec55b8abf0ef61f7c017901d1a5100be05880b302da2aa40178951201e1ce439d82e914062afc3ef8abb156e1dec4b9899f1272108c11f86ff0eda32fc3fe8ecb0ada18fc32883d106363a7c50f875906c604040b98ab8863701e45fe88bb0c150ba6059897f02db02c401789510166403c39c84bd0e761bfc0b682e90eca2b24559902d152e1dec61585b3163a0c6c40142e9934e25044bd8ad7158a3db4557902915261adc2d9876f19621dc45e98eb7131905b605889510166403c39c84dd02d9071655985c1139d05b60b681c505d22f543b28ac9139e2834568877b18560d441e68d291006083c668884307a234f447f8d03050e0e840f481eb194d1376059873b0e72403c4a880b102da0714174876515921dec02885d5079a31ac694880309121f9c82183d109ca210c69e8535190644a2174c765159231ac2448909150907165578a091eda2b1456b86ff038a2b147b68ad712f625044d3876f079a1dc465f87fd0076200461d8cf90eea210c1e882e9147d07164bd8941134e193c328876f0ee237720b6c7cb19dd02c6059900f01622aec55b8abf0ef61f7c69480b101661cec39c900f005e2adc55d863f02da071453d86290bb218346ae83cd0b15071655f877b0ada0f441b885e300a2072c096812b0c7e29ec31484dd018e01ac17784470c1a3e7c0cf902282db02c4059897e8203256476190488163134401789510166403c39c873b016205b456b877b079a30ac6948803041e1f9c82183d1038a1f6c18d8b1d0b5e16ec54289cf02020dc40e580510cd2) (q (ReplayFast.packedGroup 6 0x21dc51247d18bba1f427e9c7090e1e29b2584c3dd16113f063b68bde9f6f086c4c94fb3952e29c43828d5a9dbb326476e88f89f5b24f44d18a531f0e2b2254fca0507562b22434c7c71ed221a433b8ff91f5a13d48548fa70c5242bc5d185c5034a2a7a7d6c7930cee3c7c3558b3b1db121a67b488690c52199c5d18b171d363fe40d084b318263baa434c7c71ed221a47d3c793101a3fe43e186ab1ebe2134660c40b1db12ece6608eea90d319ec33e8bb31ed21e4c7b987c31f4e12cc00e88689f4f43dc75a4f958e3e299a38bc71715793e0e56b8715157d3d7e3cf8f5f101a10244264f8195ae2acc6268a709ef7290c68b8a5a9ee719ec33e8ed89ee32c2c00c4f698f8e330a7b3c41721753d4620b8fa49ba337442754f4d8cf619f400c46b38d66182c080898e8d67020c3594f3194ae3cc452d4f378cf619f46ab4f358f36355a73dc7971cf53aa675484611d6905c63cb875482a31844304817102a12ece00f801709661e7c5d94f2988263e9278fc4131ebd0a2e14d828a9e37296c1ef8a289e1f150c2a386f29e131fd43b290549c47388c1cf4ef9858e0b2c37a4ef3951a287c12689c497572eac53a4869990224a2033c06710d1010e02180450df12c2e2568b0a9cbf006400b8e5e86c3021404183610c113ade50182f7143d3ad637c8ef70de53aa62a0853d0de53a9637a85450df1376e6ed8f049d1f14dc35a4e8b829a06940074e799afe273a399c73308e601fa73ace41073d1cae80a872a9aff35fc4e54e71a12e127a28cc18908510a7e14f814d0a32445c03d429f8102020c14f4e65927225cc4cf8b229cbf011402085ac9bab0ff41428dd5179539767b9839c8a3703dc6d644eb89d613a428d82f49cb31f046614e39881a3c6a706c5010c1d377e3058017209e377a472ce8f11c9321e3858e0c932334ac6d68c87132138b67098a249c4737341454e078ab20b743d846d3892a1b4a6fec4530da1220e20a8dde8d53220c6ef86a90c17182c0a78dfe9bbf053488b86b29107104c82784150032220a359c0810cfa1acc14fc503053d182e3cd82850c16140c3aa44dd882613726eec79b1bcd37063fe8775175d055e3f2815699bb0d9c7f5437386e6337240dca9910362a4a5eec0531d0d21ae2048f088e0f005400c801711910816177820517b90e2e40e838a83df1c1c0f7478b8f1621aa1f5c70f07d536163fb90369b07052c6c24d3d9b5a360a045c08b1a79344620b8d1098d31c8c6344b1f8e1a2c7a60fc7931c86307c40686811b8137663c98841101a19c440781a91b833c5476c4ccf863e037406d900a8717333c1c5455d999e15726d7c7e91e6d2c6e6678e788af71c5c2bd483390562c6a3c4c8330f1121ae40e886a893716cc24d49258e2224921d7c82d075d36264178e70816300b40584d85820241726c1cd2b1b810e0632e8e8a811b02341c04d6f87fa44ba07dc08101f5355e00c8d589a7b00947034d118f3e36ba67cc17b1f6533be33f8ef299ab1c0c75b410d860e043210cc6c3043114e6252853899a31afc7ff4bc38fd22f0a234c71708d1332e2088f7a8b6b16d47b8460b8f36182a12ac67304a9329e88f8b3883db1b0c0f64c9385f2432227ac4f51d3532463f2904496c70d8c5b145b18b62324a607c235181d2bc61838af098cb1f3c6b74c47810a3d9a620c7f72085301622f8e5c97bf2c845ce8b03043221425eec3711df108663bf82190dcd2f263bf82ad0dcd2ede3be8b028f0f1e1c10e8bde969302741394b0197ba288257dcd1114e92b4e25a8b84932715cc5db498d8eea1ec24bfcdd3138923ee4a790e091570f4461144df9476137c564433d947e0cf4562401380261f0445548df901a1e6440148ab80261f0c5a346a78d4e004a441c01511551f9e35b8f2c8fb3432c56c47a195ae1dec56f473d95761dec56040b1808a01fc05846a787961f6440886a7101a1f9c78682d108611aa600a897e89bf2b2c555881d02090f2e2d385a31d5e16aa009c013210200bc26f8cd50d520f2a26fc98d09bd1b568408cd50d5310242058bc9002e005400c882d00411a9e40686a71021137e44180132026137c6204337866e282a26fc013102e137c3e387388d4f034c3d045ab8c123e04308434181b20d041904485840a0a9a009c0131aae1212262c40910291216009900e87971024205872c867b295c512833d13d50e0e04190668557105c40a41518106007427e81510c21097e21384290556060c262423b883241d2064ca030d6e2812009c0130f8e2a140648c6483a30be47a68afb188d04c6422836e81cb28ec51f8a2f14662d2451e40c98192004c01787c701ca040436a87c904762a143cd872501e609540e883cb054e1d2c47d8609090a184427a819f066204c212ac8451ce904c654d8ca481cb004c3e38a85005e08ec3cd801302021f2439a80c90f8e0f3439280f300d2032c12f84b9122a12143a580e50c1a05ac0a588450261039611d802f00261bfc06487c70e6a1f24080879b0e4a03cc1e6825f09722454242874b0eea1b5430983831022211435483cb0c0a0a9c0d58255019e213c03d80e521b20ba471c90f9199641f451944858c223ff486e4383881615544d48d8921f1097e3f38bed04be3abc3088609033e1a9c602425f8b5a16ac6ec423b805e004c08087c901921f1c40688150e9a) (ReplayFast.packedGroup 6 0x23e06185df0b150226204879b102500863e387c30042403a011c79b098a3eaa010c0211ed21f0c8098629162e1b52010c7c70f9600840118f690c522c5c30484fb01962e8c04a81970d5e16bc434808f0f862b9404485dd1d36052c03d81d3110602040b5884501e60a340d08181025e1a243a087f70bda20543ba815122160b5c770907d0fca0be44d48c93192209cc28982b5110e43ac4608ae706960fda16bca2f14721c1451941519f662b2204ac0230c523da458b8f350042008c314860917463da474d84fb162e2f4c6ac40238f96008a01fccf1101a102c426403581b20d146da8dce804702540108f6910d200d401183cb007e1e64218857d00d33a6c30684b5033e2e1201fc02310d200d401083cb007e02547b48cf1081610c42be8b16804700d443487c315da05443ba80691f66008c53687650f8e299a011cfd301121dd416b87c705d2008c54987051575008e6b685591622253c30f876500450ba654587051551008e54684930da6008a16bc77514661c143e38a3880d321a40344151806a054401f8021012a094420588148513264c3df42519e0a1f1c62c415180423da44348b170a02054431784b70ace0942034cac515921d943e38ab6807f00d40108f6910d21f0c42682d70f320a2401f881109ea069471e403f90d2008404a80350f8621347b482d70f3201a47e987410bda2bb4044803f124e29b45388a4714ca27e451782e91b361db41d18ba11ada0be43f28613111e21ec3068303025e09ca01fc7c315da21a40108095006a21347b482d70f3201a47e98089051206043ba803f07a61f9424343d3946e247c4af8a33147e27d4516890917161dac32487b3197e381a01fc8690042025401a87c3109a3da416b879900d23f4c3ba8a5b141a25245598a971486237c51482f91b3e0f4c01f428990d2008404a80350f8621347b482d70f3201a46d68019096a2e145da40699dc6327c5628a3b1f5a288201ac0211ed23184034803508020f047cb40359ed2025443487c305123f4c16b87750f32377c44186b31b5a00644c880151db6393401a8ad30e0e23e457680891f7624cc6cf86d307d6192462f42d78f8600847d542899ed221a4144879911063b8a144c0210f86323a0fcc64d1929060e64a8d9a812b02540108f690f36131204ac7c300423da43cd8faa807f2bb47e9808914b6260c5598a9718ce28a432487c718be119c55f40218f8619ec33e866700423b747b4802103f2205c43540218f86008456a87c3004229bc3338ab110d22b1c7b48c990c16290433b8a9515b626ac4a28aed13361f9417c8b530ab226a4310861f0e16124c011c4c10eda21b43b288cf08d900863e587c30cee199c576848d1fa607e433e867b0c7e3da426a81831e9a23e404a80150e0e005c7dd8f051a1a35b401f8023006a00845ad8b8f091621946cf41839ed21e6c15481f90f8619dc3338aed091a1354211867d0cf618fc43485ed011220c40c1892714da29944fc8a2f1b3635b41d582f913521f94447861309c2433446480990e9e09c487241838c7e19dc33387c315da07e4211848d1ed21354154883110d20224204890903060a2430987c711f5060e04488311212119416b892f12da2a2c54989fd1a1a35b42ac876d0d36130459084911606061c0c18c9085af02245af849316b62e3c29580cf0f720b5c43b42898c7e19dc33387c315da12340fc8423055220c41448a930eca34fa144cf6910d219dc33d84b9122a18fc33387c315da12340fc84d50f3628d433e8b5b019e43344d8807d21be1d3c5e982890169242651b891f12be28cc51f8d0d09262d6c2df8b8f091630f4432c5590efa1ee42b9869b0eda06145ef483193062acc5388a9715ae367c2498b5b187a15643be84c90d3606140838d6289ab108c333867d0cf619dc31f860b1e9a23e400a8707002e3eec4c880350e1e00842498b5b01b2156406e85bf0efa1dfc61e8d76891b1f0c33b866715da21a433e867b0c7e3da45348a8f15562b147718c4d0e3e1564154860b0f3628ec56487e51962187c3b6848b0d361f2c49e89a310da233c56487e5140a2a7c17c876508da13043a7848f04e225dc0c3838683f3199c3e1883103f10b5e60a86e883f31f0c33b866715da21a47b481f914de32645588ac7152a2b5430584930e16156452084c9109a3c446e5823f0f96289c17f8a5907a62b6c4d58945141626a4578861f0c421db45908865063e036402541f98f9607e43e186770cce2bb44348f690cf619f44268909172a0b5c387863f08ca12346338f111e9a1f1c26a41f98f8619dc3338aed10d23da433d867d109a24245ca82d7097218fc48a8bb50f8e203c1e881f885af249c5368a71132a291c51787071f0e3c4450a41f98aaa07e438780891292260c5598a5b152e2b5c7c08a4318ce3ecc61e834b1e32143c16b877d05b92ed63e387750f3613547d94b95958a28ec7718fad1e222882484c6670cfa19ec33b863f0c16377c7a688f9002a1c1c7718fbb1db6263c782803f004600d4010870f09262d6c1a58e4d1d1a1564626809b02ce187c2df859709161df434d87b903623f021afc35f06551236387808915d2326c5ca88770a562a2c5258a93146627f45da855905ae0f4c1d184c11b8a1234187452b8e1e124c5ad848b171e13042df80a701ba1ee4295890890ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b617f83a51f71065e38a8f9482970084671858d032e008457080f303da29e45428a3114fa25a44cb892b05522a04127879b0556285c6cd8f87029619240fc4235867e3622109caab0e122aba0f6c60b0129076e326892c832f3d7c079c67d0cf603cc0108724807300e464540f38042335c07941218042335a079c0950c1619dc01080f319c604842118ae1055218fc2f6892b132e25a453c8a7514fa2a1451887e515022bbc0a58a171962366c4478197092e32540ed8599132607b412989fa83db00843cd874f04e209840f689dc83b7033c0c58191186a32444fd419792d224ac2cb859d0f72264c06786e91bd6084c4ee414b85fe1f94658876d1b36052c24b8c9501ba0f9c2cc8fb7064903ce04a81210042108c33b8ae10f36182c31f8a7914ea2a045428a310fca32c43b680f31ac212242ce80cf1ecd03ce010867714ea25a44cb892b0f360aa431f8a1701e6052e2ce8beb01ba155c5fe8bbe8243008431f8677012a182c0908ce30cf619f40a5415194ea29245428a31142e0e943f28279067e0bfc55a8293070e0e245fd81db1a92097a0a5cae1055221347888b9514ea2a045778a31149225a44cb892b142e09e419f82ff17f60c7c10d80db01ba2c1c2df85970efa15c45cd4121812a213478a8e4281ff008454140f389122eca062c0210f9902c62b987bd067e2c24667409580422a040108a7f00422fba022cfd314d21c7c562403d80a2398201ac415102900b6116802380a209a2010cf690046199c314860909f62e8c58b8021028a329c0a580b1214500863e58f690046199c5d180210f8e18a458b8e9b006a1f0c2ec802d1aae220c079807b1eb6065c0cf827d1ff21abc3588bb915ca403c26c88450b1220547308775008a0df4195803d12610116427820f044e3fc475880c4805b3da40118667174600843e38629162e3a6c01a87c30bb2162c05b8d5d005a220c12a81a1033e3fe45dc8013097613a40288121065624c4807803d867a1d94465402d931e36b4695872d1e0a005c69e8e4d005a011477584e91d1a1cec1218eda80471f0c8098022806b020416240238f9600f47b487c3006a02542c18023162e42ac30640b19b06437c3454095806a0264010803d08f611fc7b487c30cee19ec33e82f5002a182c3cd857f0b121d3430380b50162025407382610e762f7204ac47f201e15fc23d82f50c7e326c07f8103012a356c55d8939133e2aa45018a3915c642743f283ab19620c3c3b6876b19d1025657284651fe21adc1e6809500a23a1a064c71d13d502c60198ef90e9d02563688095214a07d479140959dbe27ba01ac021007a11ec238847f08ca3da43e1809501622b9408085830afe1624011860d21aa0604441807b02a23d6c0cb819f0026403c13e88151022169c3ba884d1ba20324029884f041e089c01a40c9824e2c4c24383330876110415381eb1fe208847958b5501924422110cabf131627ba0a8d0cf0d1503160a88a0281633e9c7b440959ed200f40108471012a15fc33e867b0cee00cc6e8802d002e0a0c59540958cfa19ec3c984451ee624a42678988807b1f2c01e403f957e30bc564403d9ed2031401e8fa70c5e008404a857d0b0e00fc00e8235002602c43cc82f5002a138c79d84ba81633da43e18fab102a1aac2058014807f1f0c7b480c5007a3e9c3e3857d012a18bc30980210162004c0fe82f509c6122416b884308ba005c110803e85af00f42be8f69018a3e9c31780950162004c01081fd05ea138c24487c30f8e184c25d8c8104431dd411042358202220c00a422195ca3fc437286b7157628e44a78abe841b2a5c4e78a0d14520d4472a41fd8106140479740b19ed200840808ddf110611b204acf690f86008a047c37904cd00f63e580c50c1a3da43e18023007a052c210403d80420314306808f1aba162c2e387c31ed2008c3e386090a6a13ec74d8b1701623e9c0098ae50976139c04a802d002e06040a081a100d620540fe827d0eea07a41078227201e00d664d87c71fe21bac758803d1ab62aec49c899f155228e44e28a1f151a00d46cd40b1818a18343e18f6900461f1c74d8b17029a377c6ed86a8811f008430686090a6a3da427d8e9b162e177c047858b0162031c6ef8f5d1f4e169c00984bb09c503163e380c50c0218c47b48c111e6d05ae5788ae91415031633e867b0f8e355c3e180211ed219dc25b820d0f8e05ac33e867b0f360314110801b003a261c11a84171e2209844268e2f07a509861158f111d72213211acf690cee03fc05a8607088508863a68503044103167b487c30cee008425b820d0f8e05ac33e867b0b02430428184fb0a6a10c427284e3012a098412d90f3018a01f20b5c5df0b164304281853502d508c65f48f53136908360108f690f263dcc26284b70cfa19ec33b87c30f8e0ba4269860709f608c42c584b9018b031410642318b0208c405a80ff1ac208d416b44d3a1821d542c582c71df21cbc4a144c58a060a32174c08f05d2140c25cd0cd125112de33e867b1ed2182c128448d8b161f2c6ae448786e21b62236c019016110c6230898687ef143c284869487a700843e183311d72390404a85350c1d0c0e56886b9157d0ba6860858b051a08c603e844504620b5e26986f4851b128c231416b930e138c27280510e75054650f887f1de5025639d805309cd) (ReplayFast.packedGroup 6 0xe722bfc6c11a3103960728a408a77272c2dd8a928a5712bc28ac5a30cd60f2e2d483cb0b45143e6328a95139a16e4537450983321aba0b9c173150513d600a8237223913a67e5874d1c8a13dc00a44e79e1e3ad2271c5a5150513760d380ae89b30ffc1cb44d58f2a1e5c00a44d387fe005203fc655152d01f62d685a7095217aa03dc07b00fe01f400a44cf8a2a1d320a0c1410c1d13360e585e3090d0bc625490d31fad023e4228e728047008c047429b85360bc2262c5bb18ad12ee2eb8890897307c40038e4b061a059467444b78fd61fc425aca5d00222932049c0511a3a03bc601819d0125010e1418043045e2bd447681a5065912ce3fe82bd100111b62d9869688c300543388f0a88bf28ac7318a1888bb1ea43d6842c888b106400a4441858a1efa1dec311061a059414c83bc886f30ec3c6852f0dd510d63dd82fb05fa215c68a8c5d0f1e1b9a219c7bd0f721c445a287fb16690fae10b83430e221b9c3dd8321063a064436086eb1b220fac06c80db160e21443ee855e886307c434987be88430d2c15843d38ebe358c34b42519072311200ccb5d0e1215bc5c7849318b6195c1e940178fd219546314015802e006400a8251120d0ba63448a9710160ba21f2c5cd17fd0f4e06d8b410dd61ba43bf8d20879b18cc68743cb8b42069c75a43ad8b463c3c75a81a70b510e967bb86f880872bd4257822f0e523a941418f63008632dc7b0851a87071dec694437982fa147c22f83ad00d50d7e27088e486bb004455043578fc60d16515801114350c9632287e90ff90c163e18cc485d3273c52d82e914510bd629f827885d32b7c81685b508490b16543801119a629d2155c22b1d710a9e6e68f1707310a7e3b38b2c84fb28ac56582171d7909e60d381f8845b309c57a840511d9081e43c8a8483f31a0c0088686838f071c2ca402f802200ba0f6c22d05da09b20f1c4a70ac2139a0e8caa1155e38845494151810a0204176826d1826111a080c35105fa3b4207fc53b0a8e1ad2079c5a701da0542069c805100e06aa056c187030a0c7a04ac5bd14d90086524883515010046008802119c5004604a8101058a02540698021002207b405680ff01e621ac0e840ff9e22078a056c1ed084600840798f11015a1c92069c09502020084540801100422114524809501a607e40108817146203fc008866703fa00843928419040e0d2c1ab89fb04fa26fa103c021132e24ac00886890bda2f6c3b685130eca23a453d8c3f10a507f63cd82aa83f30044333860b053d034e0088845102e02540f681f9147e2b5c3f280d283f30084008884503da03ce54280f3149107b6010860b11061c920f1c0110cce04c40568eda83a31c9412a8a4882971d843b1886c828b104440841218f3e203207fc0211509034e51f8b8901a503ce495899714623e1c50b40d38022199c51f8a5703da2892008c02119ae00440108b2714f103160e08638815b19f464f40118242004201ac4610965004600880fe80273f1471a4011802203cc00981e301a602b407980130022078c0698021018a2f6458b81fd028a00d2062c01101e603145c280cf03c61fbc0fc801301a633c41e887c90de2365c0e88c79145103160f187ef03f203cc008801301a620340628cf1086a10dc21983d10106052c24484a50a7a12c435386f105ea3cbc30885ab0036408c11e812300ae081c6cb81d1060a3f4c3eb41f981e6004400981e301a61aac66141e3802603cc1748094818b034c1c18cf080d3294c5348e0f13cd004e008814b01e6054404a8883054e004c0fc841901ee382c61a8b850b4e031403482f5099a0cac19883630472078c36d41f981e6004404a814b02a2220c153827900d207e42058cf10eea03cc010892b132e29e45428a31142e29f45778a81137e0d146cd8d07064a2ec40cf860d0f92184c846432592d224ac24487c90dca27ec36083ab1b6621420b9c173137d0bd601085eb079501a6441802101da08ec5c2806906ba12d20fcc01101e6052c0a880951c16220c1e881f8854f0254079814b002205444418ff905ea0f4420581f8847703b46f64151802a397a008c0ff012a04040108011012a052c079827902a20bd411d8407102a1dd4495899714f229d45428a310e4a29f45778a811ada366c3698853111e06043f28969125617b417c83ab162626fc1a88db316aa2144130c13d03ae0e3211dc0f30296025411d8151812a00840088ae1029603cc0a882a71256265c4b48a7914ea2a145188a170e4a29f40c08aef1502366c130877d2209098617f8d070da6264c1308851043a0f9406d8324854f3fe43c98cc082a3025401080110e822b842f6815084f300845a3423b8042004470584f5047508d63bf82a682a329e454281511462285c52482790fca0e9411a433d83ce08da17acff90f26106476c429f8632104470c829f13210ba63cc8c8e806b401c31e4011812a052c0798021006a1e6426e80110e4900d6079814b004200d440a87250a022cfa16bca2506762822162c02115010a9e10e8eb085272bd411782831fc62412141c22f1a1109f6075835e84c3325442880db1ca1097e38f872113b503260488ad501922aea048c091134a27b2129c19715aa2aec38d8a6c832f065c38b8a6e8297008466b8021012a052c53a879b1e2a33c20fcc021150a28c45248a170fca)) (q (ReplayFast.packedGroup 6 0x1ba206cc7c501b20c144208121082e10643058c1d0029048609083050bb633ec50b85e10b9e0ce42bd45e181b2376440d45cf8bb617944df457b99360f4459b40d98b9e176c53a80d91082118472c40d98f82173c3fb85db058a17842f280d914ce2adc4bf8a1e81b3176c53e80110b9e17942f085db0fee0b14090884f0e0e16bc42086b701b218fc7ee82ff0f7e1fc44068a630eea15ea090c121060a10441e885cf0bca1f14830470799562a4a090c30508221c2c09083d10bc217942e787071526272c512824d0f8a4102383c5cf0e163e842f081210b9e0c1438585db0bca1fdc16284110eb2250c56146e99cea3e3a182c707060a1ba24a1ca6b1392374c51146e98e0e173c2f086e9204d206e18285cf152d1ba64208fa510350c163e08304824321040908f290c1517e61c28bb881af15bc32b80d70b310b361f182cc8b1319bc77a42bb8dd20aec372451987c614621c2cf250b4504a60618128814b190430b87f505320292085c67f0b1102962d9856f0b321b64236810b0f7e17e40c280a5173a0e147f9493386c638e2498c61d18e11f4631a87d085c70b8c215492d87fe2c12494c5430a7a1822493c7c319ad242640c8c84920f19e433a8014920b0d9c48045a98b52168c07684e6920303bc5e648fb8cbe3a8a202c403080a0052476c66b11d923e64228b7891db171425885a28f1b30ec3c68e0291cb3bf419448df831206fa465c1f10da1232619d82f7127510861ef8420917f196c1f18800910f06444004883845e3a741b18efc8c7314fc31c446188c21c1a370c7bb0dc20c8243fc1cb06ca113a43dca4302ae00444aa41db83b61ed442a4879816e02d243bc76f19aa2c8a434c3e3195921963c183e10ffd214e520884f8f8628c2421c65103121a5a41cca310f8e420a41ac6511d3108b6394822d1d39024e1b385d5012520c62308f111037182c4084537943e1c5451240cb819614dc5924813891233ca403cab30ab22b5a1c5c7df0715060e3ef8182803316dc00c40b18ae202c2402c02119491fbe3dd88be81b3163406c435f80220d7a3f3c81b20e115ae18c856a8e5b1cb480947018fd63062128c5bd04a10db63c9836c846b1c0411a47e18022332a0a9c7930e99050e0d38e8a80f7050c03d4149829201ea07ac0f500f50306060807a8187030c03d414f829e01ea04cc09900f5007600e815281fb007407e401b8036054a07cc01b01f11f764f78c6914e1017e56b89ef14b6017c53847558f421dd467f880f0cda2132399c085010207e40fe436f908a0dba396c81712a20dbe788836e8e4b014457c471d950a1f8c53b471b9e362b7a33dc67b13e51c6604d8ebc8e2f302c2d140d996023dac2cc8b8f01b226f2230cf1108321182385c8410e0e105420984608e0f2104408880f0f36182a378cadf0f421ffa0e8ce7b03a1060e1c1864f181a060a36dc9591d8601ea35ac5270dd5055e0ab896b1485193688b8fd116990d760e585e30d5d074600a879506d9039e2c686890c820d74814403394da220456a86890b1a040c4d3897b128200cc562902520261ad2019c6891102404c512836511022b542d986890b1a00cc56c8011080e33b40e840338c960d9407380cf0065039e6148a3f21961fac76b403391022b542d9864b06ca1a242c68b1d0b3216740e887750f6a12243798d6110022f4401983d101ce30a45de90ca81cf03ac073864c8db305840b4846c8dab29b44408689204a404c4408ad5158a1a242c68103134e25ec4a086b58b622a840088ad920521c3c2d986890b1a2e3c245859d0f6a1ee42b98c3b0dd236142598b410322322a359cad70fc60d747b646aba12e18c2354c56f0fcd1a9e76684111082204440786730ce23bda18dc07300ea1e420e7c32b025604a418d80c7039d1a1e6ec8cc28d07399c5624681836e1a6a174c2e9156519ee4fb83df141d19de0758bcc8ccf0044543464d9ee201ea205c40b00221f82090c811183a048420a8014881726142058ad088f3066c7c4440b8fda2a92164c7990f3600520b8c22916c900d61648d61006a05c2078ca190ade286a05ac0b500f50106078804086c32044205801483cf079c33389ef03ce278c1998a9b1862274c1a889b30c9a00444f88677020a275c67389df0c9627ac3e787df0706279c8868b131bf60ca400a80e704662404585867b0c260d844ee8f0f08f244aa33dcc4d0eca276c39989e48c9b274c33b8ce713c627844ef86410b66274c33b89ef0c2e1f8c34b87f5135206b41d0867d13ad079e4e9864d18620ccc54d83510cf627bc4f5884513e23bb44eb86771366072c33e83c11f3e0f0c5898dfb0652039c0f381531f8e127c8738329002a3bdc6f341e7873e079c163823909d2388a33ec4471d820b0616083288cf726cc0e589d30cee113c22582a305820ca433bc40707f627c477689d68c9b27bc41689ea86df0dbc12a864c8ccf278c41789ee874b0e94379464d8ce20052324cf0d1e22327400a463d93fa328c3258011141d18e60d481f88c1719c430546338a8e07e2305c6730029181e0cd819906611806597874e8a931e542a445bf86c630a22dcc40d1c1116d616f8719048916ae0418085083916965368d7914e1107e1e88cba83430e741cb81a1083d168620a8413002916263408014830719440c145839d362ce403d4581850e) (q (ReplayFast.packedGroup 6 0x2214459841b06a2353215ac28f0756354c09c89510eb21f943b687f50a261c2c30e802910e222cc15a85f3114607643b282f90f7e1ba40868912851f1f941d58d53027225443fa85130eda1c2c183838d051e00a41a6823f069e434461f868911d10d361c6828f1aa604e44a887650fca0eac3fa876d0eb20d321c6cd530eca35340eccd53150607646a9813912a21d943f2876d07561d643fa828f150e04341a6c34d02ba324c15a81d71c0a22ba1a6c0291aa604e44a887650fca0eac3fa85130eda1d6438582f910be21c43e08893114622cc3df81fb056a02ac0eb90da851f1f941d58d53027225443fa85130eda1d6438582f919120c4c1a8802702ce092e42f8871110a22cc20d41d98fca0eac6a9813912a21fd4289876d0eb21c2c17c861d15062a1c495896910be21c44368885116604340a58c8906260d4420d414b8fca0eac3fa861d0a261c2c17c881b103d04e66a9870b0fca0eac17c830706fe0e3484087f50a2620342208b7116aa0c3c61f829710be21c44498885114622cc0a58a4915021d6415a809d049604f42f9813912d21efc0ec86e914ea08fc6a588050d8215ac53e424b80e60f5c103c28f11dd052e17c8207071a354c840880d08822dc43f283ab0fea30fc385851316aa0a5c03188f510da1a24474824b12f6295c0a584310ee5092e3f283ab1aa60e3484087f5101a110461f870b05f22dc42898b55052e21c4459875904960ad63f283ab05f20e2464982b5051d092e3f28d53071a4204103880d08822d5414b83ab0fea30fc17c8b710a261c2c42f888510e222cc187875908361a2447488a30be61efc374834d07560e346a99081101a11043f28b55052e1fd461f82f916e2144c385885f110a21c4459830f0eb2106c45186e90e421d9459088a50d8235f47c382df19fa10b41ea8109049507661d5838d1aa6420440684411b661f943fa8c3f0a261c2c17c8b7116aa0a5c43888b3114615bc2dd87bf0dd2076413989af0be2116c6a544418696295c2208a48903f1f043df480d9aa63542383c84510d62032044c66d108a022438346c7908a1e4c204438d840e1b1c1c6880d908a102412a879900291c1e4228f0d04aa00521c6c38d0e0d1b1e1c686c70e0f25943e38a7e8d8f081c422886a871b1d643a08dab1985052e38587e507561fd430e838d02951b163a086c4871b144c38587e507560be41c6881b0f7d1b163e38964871b1f943638763071917e633685c50bf11026407880d0812182a103cd531efe1c1c00887e507561fd410387c712b90e3636287470719206e2f9869303ae324a383c0110e0d0e36675838c88631f941d582f906962e8473484308e0f354c3f283ab06fe404c3fa876515462abc3838aa08f8b1dc43b68aba8f830a5c7e486e88c47378c1ec8c9102ba144c40f87e505f23a0c3df86890be6188a144c1fb0dd21d944bd828915251c2e02e805900de01c402d806d1a8a39943b289a68e0f20bc5c146e98d9e25821a6c34d075636cc49089531a9625a43e389728dab391400a46ad80220dd22a8c5510c861a521d4c3a904e51aae27d8bca8d4f3f341ba8ac0828305f40bc81410a0602d2343d10d213e0caa104c629029a0822088c16102ca0442338c3631bd60cac4838405125216b22f2c56508fa13b21afc6ab06bd15063a787530a821412206c397081e103400a45db810a02040fc8f1e84871e845644225844a3974306860f0a7e0052112c14d167904b6042822520a100ce1b2803315262e1c68f8543080a339a019c5db1542004456c8033025a2abc36a822f1c9e3104455890c825b00cc2ed8aa100222b64536888115aa16dc4d3897b06ca1a242ee86b3025a033c12180470bca1ff42598801126e0f440c8832f098e08bc81245e591022b547e98bcd158904b65368ad50b6e2d6c5628cf7045e395c58e40338bb62a840088a6d11022b542db8365063227ac02b8033155e072c2ee87cb025604b41608a09019e02dc1fd867d069e16641d087bd061d176e536888115aa16dc1b283190ade176c02b8033155e072c2ee8bf48bb722042ed8ad48bc317742bd8a928bb729b42b78e91158a08bc74e8eb907a22f8c56c45cf8e5e2d5a2bdc0ef0b12347c6f5866b00290b0656c895121950a8e2038365039621fc22582a305810086010908088f3357415344618c82192c25a4021a02a008480d44418eca35f220dc0bf000e2d2220cc4f10bed104e3978c26872b1fa43c08d3486e7185c1ca4369986e17542548d550e4e03b42d185471fb50726406880f0826042a010c7c10041048630e886c81ff19b42d18e8f1f1103663bf8bb68043048443a80211de2182a010c8750042048406c884110220b4407f8f03002903fe041847880430484010860b0f36330a010c1210042210406c837300221f0c408825512160b4400a856301fe1ab47a381c900a618ec28f84e4804300843858368804300841b4c96510e900863e187c502420da416880d910820044230841b10ea066c4aa90fb0d62184c01087f486d32104408433985a2424a090c7c510820c14670868702421f0c77f887506721adc53e4339802225543fb844082432104182812119350c16407880d0826182a090cce110821184090884f05f23d3a165c80d1096182a0a2c965157d048642084110d4e05144078bed06d219cc30586710596) (ReplayFast.packedGroup 6 0x17c4e743778cfe3c1a073c0e715250ba62d38cf918fd0a9620b844484af06c416e4209952e171455941f383e60edc6db419b938e16ec5474143938a16ec546412790161c6c36b400f824e007c0a680810286066c1ff800f10a2388a0cdc1430f96049c00f87c7029a05040d48ba5198505060a680811b9a0e647118141079d049e104814d00223da442b860d0d16373413f83d10336069420783ff00ba202c1e282a50f86161c2be874f016a169c3ba81e9024e0ba42f386a6824f049c092825706ed215e7b481a9034e21462e48d65029a0e646e684fb222e0504035484f829e183a425c5ff0bf61a4c30c83d2866f2a6c4f68337144d2106683866f185d20ce3dd834307d619c45ba843086272074189481f8ed611041c446df883a0e22055c6df1e961b4202cc05901551f0602c87c090370164735442180b232a2130c26100b21082406c26100b237d206cc26100b203620c1c26100b2060a402c26100b223c23f7c05904c221da14fc059053d12e602c84b88fcb01641308b1887d7098402c83ea803301641308018886b01641308434877b01641de40b180b202c201cc05900711f1613089928df7016437d42dd84c2016416e426584c20164132408d84c202322aec2610ab9091e02c8261048d1e2e02c82611065131e02c8261098d1e2602c826116d507be130805903dd1dce02c826120011d26130805919d50ac602c826105611d1e1308de08e27098402c8d22875f016413083ae877701641dd470b84c201646d746e984c20164639469384c21a4a362c261163514a613085288ce309843f7466f80b22c1a335c0591b71188e13080590f1117c61308d2c8bc3016447445ab84c201646a345a984c2358a1c5c26107150036130800c8a67098442d446184c222e209bc26100b204da22dc26110ad11061308850887b098402c8b028863098402c8c5c883b01641308c948837098402c886087db098402c886e80f3098402c807887af016442f43d580b221c2031c05900c50f4e02c886c871b0164590438980b22e721afc0591a290d76130805916f90d5e02c82610f150d3602c8b40857f293c2308a4a85231c4c5c541d18e5e0742053c05904c20bfc44f897d07d222446f4893b0a6622c403c80a7014622cc3df8cb9071e0a443a4429b857e0a6a189c261096632c41e9418b870e0e3c0ad818a85831f7c1ab42b5908a19b4358426f8cd619bc00a4261930625ec130826e82271abc089858a851f0d8c02142898e5e12a42ea85a884e70d942038ce684df1d944b942618f8e25a201ac5ab083a0b4401a41a190f625543f88aa482bb2a344e28bad143d01c63d986e680df18f4500406d850e09fc0a4813f09f201aa02ec081010610340d0405b887a09b413782291f25013e0858fe6804b01640128d87009d00de02c8025006e2c8a02cc9a700b60174036806f00e201646a2815c84970f4480c420598ee0c7a062c05106e2072c26680af034e06943e882ef018901ee03d806a82a3072c1b185e30e6a13340288595040a03ac2f2806b02f205ec0a880150ac630241ae415d82ba39920c6c0f71f9505763b289ac82971bf47e5832c827b39f41704121950e048452287cb000a283a090c121150d04e62818e7109c104866ea812109f614047cf892d00290486641835e815702ac30e861b10e102ae3fa83b50ede21c2002c13903b22b64055818d0fca0eac6a98139027a39bc3fa830718623a0c0a58004815706343f283ab1aa604e409e8e6f0fea092c17c837f047e02ac0ae8c3f0712324c199835115e20d2c1e881d7137629244b18ce714960ad43e390ac8157354c09c813d1cde1f941d587f50a26092c14b80290e160be442f87c111261efc13983ed07b2258c09080ab000e0982139c7e507561fd412588ef1922075c2f980aa831b354c09c813d1cde1f941d587f50a26092c14b802903b21c2c17c8a5907b223bc64881d702ba21c442f88f311ce06343df85f3015608fc3114207981e1bd20c6c2970d9e1d1c3b9413d83b2354c1448ad48157092c14b87e507561fd4289870b005221c4459886d1142217c44982f903f61d6c13980ab027a01cc0c682068513206414781d912f60434090828903b22abc4bd8d5306fe04e418382c10fca0eac3fa851304960a5c014870b05f22a04474816702ba2e5c64985e103ae223415ac29700521f943ad86cf04e61efc45985730ae22172144c1d9103204344bd81211542354c1bf8139060e0b043f283ab0fea144c309824b052e0a3c08180290e160be465f8a8110be21b44388b9d110a2284459888d03e21d6c144841b172e03bc338428f849600a40ec81391aa61c2c3f283ab05f2254456a897b139604343fa812106a223146d982970a26217c43688e9051e224c450875b03f637c4130428f8fca0eac3fa851304960a5c01481d90e160be41a888c510be21c44748e6b112622cc0f882731be204f2002cc3f0fca0be4385824b00520eac3fa85130f821efc14b887111661a2447481210be600144b486c504e5052e40c810c8243092c14b87e507561fd428980290e16052c090424b85f20eac18980271912076409c8d530e161f944a88ad50fea0d442898167051e25943e2874104950a3e6d581d98272354c38587e507560be44a887f50eb21db4289876503b20a3c30e82b519120c4c013885f10e2)))) (q (q (ReplayFast.packedGroup 6 0x5060d481a50c2237cc05a41218022055c020839d04fe089431886028083003c008815702fa00440ab800f175e00440ab800f00821f7c090806703ca160c70681790b7200540d481a7028105e6706858300221f7c5078a5d05823d640358179016a033c0d38015050a0e7c1e88e0083cb004402087df141e055c007812103ca23c41d087b7079e193413f8dcd016e1d441e880b50a02033c80280150b7231e41604121802204820f2c01100821f7c47881e5024243b20f2c011001e055c0bed007078d0106008844f02ae01041e384fb1eea2a12020c00f0022055c0be85b903ca010405a82a70722103c4284041924e00440ab800f03ca16e456d8957008203d44e78015152e38342dd813883cb2d3488b850103c905f652d8a0d001e00440ab871b145205f45d780b504f7033c700417d854e0e443a7400f924e00440ab87b70c6613ec280874b073e0e7478a84d306720b441d083c7002a003c207816b0c1a05f41e782eb04f602d405b86e30c9b00441878a0e84f7249c008815704f619343ef86ad0f991936493820f02d61edc56f8a5b1bca28a2319c6110022055c84b864d109e18c454286038fbe2a1a2a2c01102ae140c30790970c622a1228fc6050e9a00440ab8603029e18140a687d50022055c301814f0c0a051c2a2851e8c0718140088c8302ad04e609c801102ae180c0a786051699180e0088157175e249c09c86130f6a2b6c2278a5b0c0614045ec8611152e18fc3328ab316b2273c0618be10169030e0618a848c0700440ab83799bce005209cc01102ae04e442586030d56184c1bc862915090de6493801115b62b5c54b87b5156640b4626859714e2122448a84711e3904e63558a970a0600440ab87b5174a18fc09c81a907320de45b3846282732e940088157190204e431946ab8a061aac5d28443120d1aae0088157028e1aac425c14d028e140c84b844300d613cc00a46ab95ae0044281815715be2afc355851f922a147c41fd09700d51aae24484af18d62b22227c01102ae113c706860f09a61aaa227c95d1509112e225844e90171d24152429d907e0a7230ac0110a8d034e06982c884af06dc12b42a5909618542fd4013854a004a215cdef08562fc445f880a80431d94010495d8c5e18c47cf8f9c879f05f41e749599b8200ea478cd3715b920f60fa8bf9061a059414f468d8cde0bf4478450b87622d3c1a480e2813f32c428583888137027c04d43d987b220f43468da0894b129400a495585fa116a18dc65106361ff24a7c1f5055d25162008ff892870d5c3fe418b9ca6062a49bc22f0a9224b62028e9c852f1bec14b49298dce1bac360849885c30a54170492185722012489c61f0b521a72486c77d04c90d4e1f78352921726747098285021523ce3bd90d711e523d61078e3491e71dec5f2849317161bac36183fe8987170c26148f18ae61efa3f6c8c707e91a1e1b286868a832c342a04547954a1fb455042d185a206a42a3801491df0bdc6f446bf8e22334435f88190f1a31ec7158785032a201203dc74d00db0a1413f806d002a13dc623807a8fdb1d943f644d387fa134a204c76b0dbd023e422808f04aa10243cec79d0029015e02b89fe91d3058434e48b98d6e1e343f742a183820a822bdc5dd0af522c6137894a90670ae437545278c16213214bc2970f6230bc293843c8fdb1fb454e42978f620a5c286838c8fdb1f1c53b47458d86116a36cc3eb0efa20ca284c727095203dc07a84731d52118a092c1a70a1100b60288269005a08a400a80c302491ae6421875f1009153614280148627210c18943f980f20fe220cc6b91ae10eee14a838c85331fb430b8745014903c6514801101e2286450a874114360eec513891b0582185c68986950a9a22ac30b87f505321b6440d806311ba029435d84189157185c62648a58d6e30b415d83fe8f873f946a043bb8f86285a1c5c7df19621a543fa838b0a1a0eea1edc21d07b60c721eec3dd015a10a2446c7ad01b2109e2138187085907563b686e707a607547024881876a43a243fc1bd08590ad62e881cb056921ee1ac8d2690ef0cfc1ef868d084921d656387c314f921c63e38a7c90df1e6c085446d8c8211b2436c2f71b69218603c88ba814f3b5410880a690a321443a8485f917e369420e409b81360c7a193c1c301d604aa010c02114a10a96688810a8027004c152881480271e743cf801300290a9615284b1064e16b2010c0210fc61fd46508f2320a9027604e81590275217606785be90b705241cc4857917e12cc21e4227844e047a405c80b03792146280801490170fb444d41b383660a7a3e7c46b0da11e062ad806311c51d0e0d48c12867b18d42c54025804a043a163c2c70679112e3a1844a8daf1db4345c76b0719039e0738aae838f12ac66c40c7818e071a23dcc7d095219e427342b78f9e2b8423d85b3056e11ec2d98aaf0eca1a92006c7bb05f60bf4368800d12e1071e1b881c68cff001451b4639800a20e22f3c3d5117515861d983151b8e0c3405b86d10f6e11947d1447b8f9e2b8454987c71fbd0a860758724825301441b3847b00d63b9c238826b044e255c094426b84d60a84136447b88f6158427645879bde0a7a2bec7810879127620e829e888b0fbc6ce4417901e18e43a643ff88622dec10f412583863cfc09243c5893a0ede46a843080bf) (ReplayFast.packedGroup 6 0x2a9c020879300ce06841648415004601540d390050e9609fc0cf817d0d921ce43cd80b5078e0f3c1538e0b0132249c02a8319001e2a9c02087930d921ce416485470fc603f42f18125150a135c2c540b580aa008c0ba40ab8e121edc801830f1b6e087405d81f7052d00f64938023003e019c0be83a10d92003c2a387e3154e01043c98ac915b61acc38481a1059210543ba803d1f3e0efc5068db7200607ac107811f007e02d4408843f01a60e4c7368148807b249c033817d001e2a9c02087930d921ce425e80230a8e1f8c5648adb0d661c240d082c9082a06043ba87b32102400c37280b51c1600f43448307078e141c0558177152d02ae10e87b3092e125420d841d11a2238c44e855b052a11ac05540b5801e151c3f18aa700821e4c564886f152e12540ce403d924e1edc1d0800f0a8e1f8c55380410f262b2456d86b30e12019c506830f03420b2420a817d0eea400c10e86c90e761ce401181811292382c01e88410b5a2a5a01ec0b71b66273c54281c3007902662e6871680cf249c0078aa700821e4c364873b03420b2420a85470fc6019c5148e95033e05e2033c92700ce2b6a011c927001e2a9c02085470fc61e4c5648adb0d661c243648775091200fa00fc00f154e068402082c9082a007c0118d0310b5008e493801f00aa003c0d085470fc62a9c020879315920b2420a8adb0046030c5148067867e0cec52d83bf1419008e1d0801f001e06845538041059205f401181490726249c0078aa70082151c3f1879315921dd456d87b70f663bbc80189ef041e07a40f581ff061a2832011c055001e068455380410592105488b8099004621bc2d64023924e003c2a387e3154e01043c98ac915b61acc38482c903021dd44a4802280ab249c00781a10a8e1f8c55380410f262b2456d86b30e120b2420a81810eea2524802819f050e0e640bc80991e8205f4011ca97046a210200fc9270d92003c553804103420b2420a80670ea6425c091839302f205f405a81a7003e382c2318bc51cfd007e493800f0a8e1f8c56d87b3154e01043c98ac90eea068416480671dde27bc3cd801f063208f436482551cb605d41e380310046099c134811b00a905d6231800f08ea1c7205ac451001e2a9c0d08041059210543cd8f65033a06ac0ba80b4833b249c00785470fc62a5c55380410f262b2456d82c90eea25243da863f0ce60adc2cb9003092e0d342cc417d801e151c3f18aa700821e4c56481a10592105451480c3124e003c55385470fc628a41d080410f262b2456d86b30e120b240c087990eea25243f88f6f0f6a1ecc0d380eb01ee200c4e78a97102e16ec801820f085e2da452d8bc9083a0fe40d9842882f3249c00785470fc62a9c020879315922b6c359870903421dd4199817914523c4c7664179924e05f456d4123801e2a9c02081a1059210543cd8399033e04fc7b280b5816a01aa061c9270eea2b6c6b48330816b003c2a387e3154e01043c98ac9016a080c2378462816b249c00785470fc61b2455380410f262b2456d86b30e121dd401f4067801e2a9c02081a1059210543a58397124e13e4020874b003e1b2400785470fc62a9c3c98ac915b61acc38482c903021e6c3ba81a10f6e1ecc1d08f9f078e296c8408e5b141a3e4c1a59003041e0c34708803f179242940fa90051eca2a5c101849700460c641ff4041924e02d40078aa7034201043a782850216182c3a6853f03f209fc27c806b082e0b4c1e1884c80831d34493800f154e068405a81e50a8e1f8c6ff810b152e2b6c30582b7165218fc0bc8abf008225243da853f180a14140fc8279099e10540ce82d3040a3fec2448067159206a486285b1092a28a445389cf018627bc02884e50bbe1c72061c34303dd019e4938adb0a8e3fec2448dff0de63bac0618a2916620cac18b80668187249c56d8319114e08dc4e7825904b6030c0914205901e2a9a0f2c00f0082068403dc07b0e9d06a64938331047216fc426417d867e0cec52d8bc5141902d600780b5102a2a9a05ac927001e1d340d0874f050a2a9c20a801509ee13fc2a085470fc6384c5148adb0802296c19f853d07a2010403687b702fa2a5c18f8b37019e02d44e7417d8f6e08120bcc00f0a8e1f8c0d08aa70e9e1d34142817914b605f47098a2903522cec40a87c9002a0f44506853d04f616b20d4c927001e151c3f1817914b62b6c55381a102fa384c514833f0e9e01043a6806d050a1edc0d483d1082a005427f84f70a821f2418f9061019e02d606080b48353003c553881502fb003c55381a10e9e0a14085860b0e9a14fc0fc841502f205045534179801e06843a78285154e05f4085817882fb003c55381a1080220520bcc927001e151c3f18adb03422a9c3a780410e9a01b45e28a0d050a05e4514833b0c1614fc0fc827905a60e847cf84f90f6e21e4187417988020c647098e2506de2cc467782f482af06441ae4141924e203c29388148273249c72185271ff1048620d88fc8083003c5d781a0801f00440ab800f0082053c143874f001e00440ab8041029e05340a3851f1c363874035801509b62eea020c00f0a3e1382007c0410022003c2a287df0a06183c5d281570b92199a020c00f0a06183c5d282d11239003e493801102ae003c0208e5d07320e742c0827f044a127c3188141002a2f6457081210271)) (q (ReplayFast.packedGroup 6 0x13243d58b770dd5037e0678873083a037c3bf82bb05fa028c37587b3041e0acc15c832f071e1ffc516841114b90c9e3dc856f0dca18543bd8a5c805f27dc1a889bb186205ac00883331efa00bc2f18051064e00542658f3108fe2922265c56309da1cd479842e787f206ea09ec13d05cd029641780a480b31f8c02c44c3801e1bc2001c2fb000509963be826481531ef4054437b87f60dea25cc827208d01ee5d7807a896f17b4342449f8bda18ea00dc5ed003500762f6801c88f717b431b44798c1e151a23ac60d0a8d053e0a7854688df13f42a3444f8c5e151a21fc6050a8d051e0a38546829b05342a3443b8cf2151a214c6690a8d107e3328546882f198c2a3440b8c5a151a201c62b0a8d0fe6314854687ef14042a343cf8cea151a1e6c5030a8d0f1e27d8546878720dc1dd43bf801e32fa1ddc3b300810e9e0078b6e83ab00a40ea40a58fc602920c1c81d0305000e00184b884cb1ea413241c5838a25e2054c7b701510e7e19d88ee873b1ea4446437d8fd2215a0aec82b10ed03162ef80c48287050c0ae405b8876016a1bdc3650cf90dce80d90fe86b31fa442f434d88f6342a094c5df02510d0e3f183728197032c2b3433f8fba047a106c20d023d0ce60078f7a866f1c8c43d433586b2130a02ec4d900b90cb63f488be8547211415142cd90560b3218fc82910c90c5e01487e485eb09bc83242f388063cf2175c4050d0d031e2ef80c685c71cbc44142d3866a3a9a096c0290f810206040812c859717641e641c5838a047a161c5cd1ead01b6143806c8287050c05d42c18a9e30020cdc19b10e90afe29b8174847b08f410142978d4a047a109c2131a850a4e7c1811e82db05b4429426da13a02ea135c90319c509a6889887484bb42dc429422ba1da23c20f3c9a1023d052e575817481872bcc06140b383ce05f2017c16b186227dc1a889bb002209ec525822b00a200d41998faf21da0ca41e882c304da00bc5f1854680e300d4059870918a22952023c63f019e312201ac9f706a226ec0088c3102d60ccc12e8a47006a205c023882505963d443ce4047866605ac61889f706a219dc4dd4035866605ac61889f706a226ec33b833302d630c44fb804721da00d452a83a7083e31d201ac33306a226ec48084bd008e08bc01a8a2d197638e45e6814b1a7a2c540ef84ad169a255a01ac37f006a32ea023c22f1d9a01c2008cc3102d60ccc2aa834b06a2293c4dd804714a608bc52b825d148e16f44808a4b057e09a452e80110a8e0a4c766856f1ff62944516848905f212dc7758cf514a909a64808a4b045e3b3c52a8bcd019e03ac7e58b930b3909760288296839f313412886210c3e1db425981890b55011e5c8804681273e443a1825c80e328b40028a5a808f15541a58071148e0d444dd816b14ae024c023863f1a3e29220ddc6090a8d011e0b5855506960d444dd8071148e295c0498a4f0ab216f43878c3104a206b40dd84890992011c60185cb149106ee2aa834b00e2291c5278a570b7a1c3c1288c31047e0d444918c4d02c606ec0c38093137605ac169825c837715640dd88971132219c0258f79099616a41fb877f0775024e527870f14960afc5ad8d9f187a09443bf877d030a16a2038c6dd0aaa0d2c1a889bb186205ac199809300a20adc52582bf00e200bc2a3856f0b32033c52485df039d01c6618816b0aaa0d2c1a889bb012609ac1078269019e0afc52582b7149e01c471084b484d315541a58c3106a226ec028833304d2020c1608d7284d309ac618816b045609a4695407194ae1c2436e855300e109a60b58555069609a400282e3081e28b2171cc1702d509ae2aa834b06a226ec199816b18620144135826d01260afc52582b705e6385c0428cdd019e167452484890bbe13aa14bc72f052d0b4e618816b045603bc2d68fcf120e43b45e1854680e301c41c142d18c22151a160c5df14910a9e207832a852f08bc2e7826b1c2e32ea13dc94b04de08ac12e4269941a047c1a58a5a84bb03bc1b3832c84b71c243734259850a003c629839e84ab003c56b811f07062b220b5c92702d5094e49383368193249c064407d924e01f211ec9270e5908de4938754844b249c129421d924e143a072c92701c9081649384e282e7249c0b94197924e065a048c927012100be493802e8407249c84041ff924e25420fbc927201d07be49390d083d3249c86c41e5924e3ef20d9c92720e506a649390128343249c6d8419f924e259a0cec927127d063e493837c82fb249c4f64179924e17a20bbc92706f505d64938a268263249c56a4125924e2122091c9270f99047e4938ada8237249c4264115924e2a5207ec92715c1034e49385ea8187249c50540bb924e2af205ac9270e7d02ae4938ae4815317dc2fe818f0151026674b82e280cf249c56d8a43157e23fc4f740558216202412e4041801e1fd201ec7371985008e3058130803f045423c400f8816003c2a387e3003e2afc3e3871c803f003c0d08aa700820b2420a801f1a06216c00f800f154e010401181a1059210541cb827f0e96048a00fc927001e2a9c02087930d92008c00f873b047e151c3f18ac915b61acc0d082c9082a06043ba89490fe23dbc3db83a100ce05f401e80cf034e01542288fc32006086c10e831f0132108c7cf83bf07ea141c50688c10156118204cc927001e) (q (ReplayFast.packedGroup 6 0x2c3a082ca0f13ea208c08240718b9a01c2011c2ab00450d86786886b02160d820b8c1710e5e12a421d84e68b93039c019459d94023bb451b45798af20ffa202c40509b112960778deb18da124468f85c8819b03bc2ce80cd1bd612922e4c0ef0b5a12245d4459d8baa2bda2ccc9bf06a227ea2cac7e914122abc51282b7152611c42b7856703b62f9c36e839f024114de2ac829485ff12440bd418b8fd6246476a889105fe0fa40c5417182e2211c0e88dbb1e820f34168417b82f614da1cdc27f073516464e585c1155d160e397834c80e3162403840b3915a02ca2c0c2b9066d15f617989ea8acf28943418a088acb314c74e45638fd20c64211865511f62f8c25983d1100a3a7477645279042303449d83e912fa227c448880d09fa036c2c8852685d323b42e28c7d05d1038623080e0815b191c056869681c3222421e80e110d9154e10d8e928a9f15fc3a287be874b190c1d2402b819e01f2014ce450921009e015802700523a2448b42c18582245a1d1c2f907462b3c5d0454794763bb4502401b8036445a032cf8d144a27ac0328ac48a8b0d7c12d427b93ae09ec4dc4541832a248229ec4170b45063629e818d0f2e09ba1f2c4170b4d063629e818d07c914f62548d610a8114562e686ff015612a428a42db8dfe306c05542ad85b60ab41d880df81be14f21a3c34703ea370c11185b483bb077410f450f883a20f41ff850f1c2114162c785048a8309bc587453f828e01aa29cc7970f2a14e421480148a7b1e043d845398f2e1e5429bc015029a11d2299cab71abe1bf411780b48a5308bc37e412182421e42293c5f10f7d0e1e53f8a811c7e29d20ebc53d1fed04ce17d895481430e8c17c87f10afe1efc5d0830f1a2e0e1c2bb85f5026617cc0eb8b590a66221405043a985f21a4c3a488af07520f4a045c5bd01161dfc2ac8767087e06c434e869b0c320e341d2451f8592168c250885a8a1f0ec414f41b7836e186423644b796da31f42548caf01ee2f445cf84b701ea014c29c428d879a0a32282cdc30d19002600484570dd1140e0b2830c89f307c43494085810a12da24fc56f0caa3a42247c9f90b8626d21a5c40f035500be1a5802e890f0e545398a99091e194c599448595b22f8c54944719cc61ff43228a8a85af11bc16b4385870a169a21fc6b70efa2e0205fc1951d41026e04d80be874b191c21e428d88e20a3215ac3d711cd05ee1fb81ba82571c9c25483a4819b070427c40af8c2a01440e585e3108a1654066812b015e05ec24f86730aca3d1a066c5e30396165406682b480b7177c06382890e5e01440e5805b099903360bd80cc873718041cd40cd8baa01440668486873709fc84b84d3087e0e6a23dc3c708f10f2630a85210f8e11ea133c5d11c8a03ca114c4450ffa14a43ff4201840208a413343c185de0f0413f84848183072c24d84d301820f041e440c18396102c22183c71f3e030403544438886005421481ba89370fdc84b849a8a0301dc330426b84d6047a27fce4502621e542698015038203b40a681aa826339145d7874d07ee0f341e384d3002a3e7c42d411f99c602ee098811f0eca02ea27ec7830af913963ca84e4859713ac34e869b0c2618fc0dd426d8b523aca02dc0af034e0694165806b018a016c1e440f384de03ca135c26b04da0cec7aa42e18ab20b8464344fb87de0fc42d5417f9bba042a060c1470b0205fc06083cd08f113e607684878baa121a0bac175187215642de891b0fbe0d141df876d0ada19443c189130b550d160ba85bd105a246c45581cf0689126e205841f87ee0b5e20f81ba84db126c13642958ca2193c3fc87fb0f620a5473e8861027909b60ba826d05ad13ae3228617062513761e381ba84db3f74136412b8256137435844e587ee1d32271c7c7142d126e3e3826a876f15bc3f485b31cc612cc47d849b1a760eda0bec70d0e1205f2183c307069e02ca270c11506a227444e389cb1386192c1c141d9959a076451e4115822a0d444e044db89a60e6226cd10d09b1102e201840b00d51366723801489af08bc72444cb829a10a423a44b587de10721a0c217068102ee3e380ba88931f1c671428b87f60e5c7cd8d6f0892346c14540d381a6168a248c43b079e00520d8c1b703621b7a23fc7cb1979097e12f89eb0e4629b219fc9c31d8a2702197c33f139d0c9e73d813885bb19b44768b3b1e3e005212bc5590b7a20ec1288681036212720e3c5bd0ab209442f7869c83732bf40e3408b8ab216f441d8dc90f620b6c0458491064e191c218886705ba095c0dc85111c750b7634e8eb30c320b72045c55910761ec416d82951b9216f426484c10a22022c128869d0c8e190c30c8036864f156434d8d1304ad0ace06d8460853320bc2b7876105310686183835102da00144e741938466239206fc50d0f6101c61618014806b197c4438b5a805f27dc1a889bb006a294c0b58011005e291c7be80710912124c70f8a4a80e327dc1a889bb186205ac008807104f6292a038c33313ee00440b58ae7186206841a8803514a600bc52380df0552295c3848071064e3a4462d863f032607f44798a5c81bf295c38489bb1162292c2db83271d22316c159801501be19745ae84b481bf064c4dd80df10c6012c26487ab17161bac3d986c3041e0ffc7f182b90ffe2972159c0cf0326148c06f88630096) (ReplayFast.packedGroup 6 0x3ce40918abf14e2017c808814914b61da418f832d086210f44458207152e082411183df084a175c63c4223952e2524514822f120a16244e784d50b861bf4285848908d20e32103c56f0caa16dc7318be30b2e1dd438d84890a510526005807f14e2404402f8abf072a1a2479c812302522a5c10488ed126e28a40a48a4302ba06343cb86ed03b709bc2d1418d824636344768e4504ce1d3c13782e904fe0cf20aec52b1cf609bc00a85a71e820a1c802414987d212ec6bd41298846252432a85b717c6122c71383d10122033c1bf84d72169017e007807f14e22afc0058225072a1a2479c86dd024602d477689ef214a40843ab8e2915a204a402f8a5b02060b7c3b4831f065a16d421584310ece0f7c5bd8003044504a64a486890846024454b820911da14ac1e584d3017e28a46db83a107320e5c6818149050a3efa05fc58909aa081a048c00f0ade19542db8e6317c6370c05f84b31c4e13f4159880480ff002c09185d901221cbc03f876502520574528893900163ce4546800f0caa24c43b68be50d160df2094c123001601fc3b280910e5e176402889c505c6287c0ae80bd151901fe048872f0246176403f8129152e057647684a9079504a67318be30eea104c38d407f801e048c0058abf02522b44149839501221cbc79c842300a2273c1718a2905ee11144648431083a01fa05ec655098901fe0078949053e254c05e807f1c961b3c34987be82532f5471f863f12b50246007800b1e7202447768395025224c43b6876513ca05743778f0914a24154213861b063e39920aec00f14721db44988395097a1a24661800f12721dac7228389071a23842ad8a89083a060446484d5002a287c780807b09ee1cc2094c00f00160e5479c86dd12922afc4f78129063e0cb4218841d16f620f43de82f7068d04a655f800b01223ce43ab8ad1214a3bb403fc00f129212f434487670ed20ef412287bb0f7a0bdc00686d1145211540c6807f0bed002e56c800f03b604a40058f3915ae250452b83b305ca2abc3fa861307b205741588a3f144a25941e8822f09ca391419882ff04f205ea172cad71e72048c00583f9000a259451f82bf89960ad627286d4855f001451f41ed949e28741ef82b083cf053407b843b081e181c0d541db9576003c094800b1e72048c0648ad712821f644f58a5703ea0ecc3fa89650ee21dbc30981671c8a15846e3830d055e17841e982ff0b5e1b44099878b1b022a4a033c06714b504a655d812900163ce40f68ad7001e076c557894112ca1dc43b78937144a0bdc1318005071228fc42a839f03cd076e0078aaf1282108c07382b7152624240028cb10ee21dbc51f880109660e247278a2503b613ec20e853117d507b656b812307f200140f68a3e825304a455d4211801e23ec5f38e6483db016c4b24129801e002c79c86dd0252032456b89410fb227ac55781f50eb61dc43b783bf055e2b341c488f70636079e20e864f0ffa06f63ba813082d3003c3fe8775214a079c5218949084604c41818ad10da21d746c0800d077904a6091800b07f22b5c3ec875b00b62b3204ec1670bc1016e29c813080172aec0058ad880a3048c1b880c7099a014402d81ed01d604a400a400b95ae002c79c8005013a003c3b88931128228fc52b82b1065a25943b783d107c23e34722838d197610f411783670a46196419880150ffa03dc2988a930a762d0a04ec00f15ae3ce43b88931000a002c091809d128228fc5578e4f0c2e19143ad876f144a1654259838d1192160c21e8a6d0b7a1d7a04ec00502d228fc1128e4f057e0bdc28a800f1526106404e4169801e1dc449880050246009c3ad8a3f159a393c512839f1192027447685c5001e1dbc722838d002a09bc21e85a30b4e19642578dc11e81027636e8123152617b404e8a6d0a760dc402d409d801e15bc32a8e6317ce23ec2598120801300241db400b95762b6479c816915ae0324007876f0ee21b740028931004e0f541c683891176225c447800b07660ac41dd832d04c20f441f08617087a148c32c87fd0a5a02744ea8ebf037a040c6d9818f027613642ff856f13bd027600781f517ee0c3404e87bd0bfd002e00787710ede24c41e988cf07aa22ec45489d900160e7c10842459292059c15a41699e721b7421180c902d2009c56b84e713d60846007877112621dbc1ea88bb05ca0f4c46788a9071a1d6c0fa800b048a36dc46482110fe610f434986590e1505a6007831908463ce436e802715ae24c43b8876f07aa0f4c45488bb119e27ac005c1f5055e0b9412282230016000c35e8bd70f9d059e0b3816906290ad615a86268bdf0c7c196841c8bdb003c2db856f17c6398c47d8df9057a048228cc00f0a3117ae64389288bd3003c03b8e7d01bd178e00788b88bbf003c46f45d5800a3caa2b9c26b05c60c1a2b8c9c31c2a28da263c00f0f1e3a121afc0ef1bd622c2025c00f0e06206466a878d0ee2124c01c85710ae630b43de80350fde1074263835f04c6218c1a8804a806b003c01a45bb8b76000c3e24457801e370c66a88190ee21dbc002865512622f8c1c487ef0dd2110422b859e8b9f15c42b9859a84c7003c131459b80c60e24468844108d6232a01cc00f0e06206466a878d0ee21efc6e188fb05ee0bf433787ef0b36229401c81f5069e38ca273c00f073e253c4ea42ab882e))))) (q (q (q (ReplayFast.packedGroup 6 0xb60ff802c806f01ac13b840c80631adc14886d3001900b6007800915921adc56f90a513de28344a48f991316131c3c68ad7021a090c7908b8d18563bbc3fe8453032a10d42878804801300240d48cc3001207fc3638202804f0bdc2818bc68013003c013800900621e4c30a8abf005a2aa430b85550fea001482a8f011472251472284ef0c7e042c2fb856f151900b60138abf0012155401886c720aa00dc55f86c70f26155436e8123000a28e4780802d05ba39140ef81391dd614cc1e8820f143e3adc18e403794a22aec55f89e5000a28e41aa83d11c8a04e2018c145004f00dc3b28026805b1cbc0e88415064d009e01b8715004e00242aa8123005a0144661800f0f261d0455987150c2a1d9c3b481530e9e13bc1388031183e0bc4009811b14e228a421188070b7a0bdc02d87b90aea071c02f83a914863914085894480bf07c4725800303c204241078f430991016e00782f70b7a370c3df86bb0d9e39a43668bc7077a13040b2880b0e9214bc1c68773071d00c6007815309de1e4c5598615152e0a5c018856f0c823fec36784890f7e3bac5cf82f7045e03c2028c02d006e1c5401380090aaa1d5c5688793214a18540a9874f09de00c42b582c70dea34bc05a4031801e2acc38a8a97052e15bc3208ffb1b8617dc2ff86191a920a7c3a38dfd088100b601b800900a215540918cc302a61b1c3c98a5b0e9e00c4043802d00b6077c16e8bb90026290c0678bc11451016e77590d3041e08bc09c824b145100b62ec872f00be104c5cf84a3094e00b437a820f041901462aa89ef214a1d5c56886c70f26296c03385b5041e3bac37a80b5094e16846f38138806f002456b805b006e089455789410c2a25943b786cb0f260b6c0528a92806f003c02d803715ae00242aa8615000a1dc44988027147e2abc30b83c312ca1dbc52b8e4502a60e244a28e4f09de223c31f810b144a17ec0548a93056e02b4028405b95ae002402d812280bf19b463e405b801e155430a80050eb62b3451f86c70f26295c16e83b3152639a42b78e450f7e182c17b8e2c806f0324007803715ae00242aa8615000a1dc44988027147e2abc3ad876f0c2e2b341c487f507861e4c44783a114ae054c7228baf00f625142778c250c7e042c27a85fb15260adc0c080519a9204ea01bcad700121554091800512ca1b1c3c989eb147e295c6ee874f03ea01ec6258139072230943e1400b8bf22a5a004c00b00123f62014c19107e900260058f3902460024014803719860144554805b0dfe065c1a68a8d0f4e242202dc00f155200143b683bf14723b2c02d8a670ab2017c042c00f1d5501fe1fc82be806f0144661812300120fe40148f39000a00da02fc76b00bd016e0078aa9051a016c25988011b820f440a7839907421fd430f805f9cca060415a405b8c7e31f480e405180161d940144037857e28e2014c00f024600240058f3912922afc14990110e8201445598ecb005200dc538880700b62a5c02f8a5b063e0b3403c841d116601fc042871b0b0e1eb43ff4085845e079c2a486d480bf003c11f8ecb126e28a417b8445127601e41f688a91176224c0c58a43001e108c3b48131027a263202dc00f1d9625243258c3d04a212cc0424037801e2acc2c18a97205a308c3fe877508261c6c09890b48053003c0058abf00a22acc76582931292048c79c81ef13de4294810802914e202d440385bd1512016c54b805f0b960eb42448469099202fc52d82df0ed20b340d8842d076200da05fc9490846385451482f70779017e53889ef065e10e40e2405b801e3b2c4a4864b187a021412840298016408400490110246016c54b802918f9016e007800b00122afc8088123051a12f481090a513de01440f78ab31e7216cc3258c231b8205a409383d114b6079410785b480a3003c005800920223ce4091805f00a212f405f8be500b502fe1fc8689152e082420b83e5037611d41e38d8f091a032c089405b801e0fe48088741017e003c1fc8689157e40444a4818d14520bdc293805b14850636808814989ca24b2028c00f00be048c00483f900163ce453882ab152e2f94808874100a202fe52d831f10d201e445982bf00ff003c52d8a43214e0e8a028c1230e5e0aac1fc82e300a2418402d90b480bf048c00483f900162afc810875709960ad4568400980163ce402f8009001e24c43b68765001e1dac49c8aa9071a185c322832509fa1eac64b4009801e017c0058f390246252455f829315660c941ca86450eea1de43c18ad100fe00245388c4d04a21864042c1890939002636e84bd08263ab45148a971696002203fc00f156619144a486dd03de27bc8108dc100fe29c4626880704a2095c30c81890b5202441e2407f95661b7425e8009152e31f45b684b7034e021427a4009801e2f0c322856f00123fea02fc00f00163ce403f839500be0014498876d0ed602fc111893914ce28e41c6838919860524546818d0bde29420c6c00f0246171445b823f044a108c727818d027a287c3ba82290f61088e005876500bd08465198e4f1431081e51e8e4f144502fe02f800b0eca003c005807f016a017c3b58f390eda24c41ca81231272299c661838902922a3447685c5079602fc50f8eb7088a24ec20e4149801e15bc32a85b709660842048c6550b6e122c048405f801e002c03f83950d12) (ReplayFast.packedGroup 6 0x1cf43ac8d29157218fc0058aa9005a2944784831f0c261dac02d82e70bc205ec23a83cd1102059c0a786ef03d60202016c00f156e2aec0558ac10e7a002c5548abf105a34a431f875915722e341e88005147200b45468017004d00b60078ab7157602ac560873d00162aa45c68abf105a34a40ca863f0eb22ae41e8800514721db42e280270ed624c41ca8e65057231bc375402787f20b9c0bd83c712e9002e0078b8d157e20b469481950eda24e47648909077e1dac73283d31cfa0ae446a85ea80070024268800f005a155430a800b0012048c38186b703522e6403c8ab315ae1da466180030236296c0458a71004e3f840db8ffb0ade12543df82fd0ece166a013c6150c92171c1c2886f0392290c28b80a08007003c03c8ad700162acc381800903522e6435b802d0aaa18540018fe11d8a3fec2d8856f019e12543df82f905ee1d9c5218a29001a16fc8524003801e185466187410e062b5c3b48b990d6e021c030802714860be44a987bf0afe000c1d44027801e185430c80610ed21adc3a0803914520bdc11a80270f7e15fc0f885770d26118446d83a501320c3c0ad8161054a149434c4099801e1864030815f02b21a646b382a4810f1c0c56b8b990c2a330c3a080870ece003c38182f90afe1adc3df876907a60e341d488cf03e2086400186d108d610fc0e381af0879021e0078a430ed21adc30a8741007228a417b82350f7e1d9c17b86b707a60f5434988b303e2154a01cc36108021adc3818039085e083c12d817f19fd01e63818009001606a45cc802d12ca2bfc00787410aaa185438189310d6e1dc400286170ede1d9487087f507a60f5405283a111662a4c01c8079144a1ef434981f10436341c18e81e1057a09d201cc90b0eea0b2447a8eb0805b0024268800f001202ac005882717323ce42e986a702461adc3c684c7005a3cc4166841d08622dec01c87a115ae1ff43ff825b053e18fc816871b07be143c1d88d1f03ba0a7473c40398ee20efc3f7402d801e002c35380090156209c26386b70f1a3ce42e9842300721e8456b87fd0ffe00fc328841d083622d446b802d06fe201417b8eef0f7e0b8422c402d801e002c413800901561a9c35b878d098e174c79c80390f421ff432883ed0c9640b41928ad704b61ffc25c9083047e00b41f485788073003c35380ab104e131c35b878d1732174c3b780050ee20efc3b290830bc6232424180871fc20adc01c80350b9d021e00780ab0ca200ec4008b991c2a35fc2c888350aba26643098617009215f417f40679c2a274202cccdb002901462de804c805b003c56486b71e5a1efc52182f714520d8c1fd86db1c723e6c614820f01ee400c00a87750372416a00fc00f08460c6435c861308f61cc2005c00f0012048c01686150aaa1344381800b04062e6400f89310eca021c3b88a5700b222a43b783d300a2026454985c50fc2158427c807880a30ecc38181f51316158418685d90266119c536401f801e048c004802d0aaa1344381800b17321adc30a8ad7003e014433685c51772168c06784890fae30bc15d82370efa0f440d28c7914521f840fe905f14860ce40e98137198d0146007823f0e06080c52d8ad70ed22e6435b86150d122a5c2b78cc70f7e00f46e18a4305ee28a420880670c16050467f82c90e0a096c01f8181092e0ab40284067882203ec6ff401f95ae296c2aa812313de429403385b50442330c107821708ca28a441884111d9a007c198818f023a03ac2c582c90d3e2052043c0052095002e005802d010e02244b24087801600b442280090c2a330c41880790ade3bea03cc00f0eca159a005c02d024600242688555108a012c30a800b0061012e17b8a29106200f2018c00f1865002e2b7800a805b0024091802d047e00c40ff80ab1e722e64772876515b201e47998ee50eb600148418765159a017c1fc8087001e07fc055800521061a245cc875b0eca2b3435b8fe100960ee418082630fea120c3de8167007207ac2d7853b0b6e089c0e585a50e4a255c1e682d70885012e00787650ede1adc3b885e307120f4c02585bb0f7e167c24a813280bf003c05581ff0d6e1e3400290830ee22e6402f89310fb6178c0c0865b11922564241893305e9026600787030d6e15bc6e187bf05ee04cc24a8b510576087a03cc00f0e06131c3b7877100f206241f18ab50bce026203cc00f0e061adc3c684c70bc601e41da88bb1d021fd203dc5c505e6076a018c1ff00122834018812280a3003c38186b70d1a2d4445282f701621efa018c00f15922b7c01885c515ae090c63588130ff900c60078ac90e061adc56f84c712922a5c56b824318d62e343fe81950a0900b60ff802d1bae00b479c80090ee23e645cc86891dca1d94263876f13d607d40188f331bc6016c04e4031824600247cc802d00a23ce4772876513d6001484180311fc201ec1fc8087882e0bfc0dd828507fa0f1c891407b801e048c2e2876513d607d44c58465000a420c3b88f99173224c42f181811192196c24189591c2a082c17a8259206a18d42464031801e07d43b786b70f1a1d9400290830ee22e64344805f07f200c42d78323009500c60fa898b08ca2e642c580b717f22f1c18a803109060e843ba807b1fa9012e35b804b0b9e00e202fc00f0d6e15bc3df82fd08ad016e007881906b238dc1c4405192ca)) (q (ReplayFast.packedGroup 6 0x28244e98909010e058410b86510c9e0fbc218843d11aa1db43b5824512520e342ac8c870c4223a4084405184a60144138877b121209ba138ca2113ce0bdc0b3826303e602840648ff484df05f43bd8161010e194432783bf0eda1dac12282c10b56092603180bf0572235c2f542458c9e19443bd85bd0d1e021414a8431100a085c46a892880a3094c5628941144a27ac38882f7042e2cd40f9826307e20fbc09884310b5210f40468867071a09240288eb2847301641228555047209bc33f423986ca00f470a8ecd0e662c4c11c82c9175d09be1228555080e18541b28273000a28cc763832a848b01640f786a704de0c1c5028a0913ea3854122426f8d4e01640f78319020606a4211826f140224d46598aab155e084c2b889e3010e0584545865f0cba201454482150abe1db436986eb097e10d413185e884df1a9c1378e1504e201bc502811d141109c60d48e15056e01640818423077e09c4540876d04ee29f2138c1a91c2a0adc1df8103084606e4001805904ea1db413b8a8f20562424138803a84ef03240be877b023a24243b58651125e277c2d580631512085446b8559125109d60d4800301ce00ec04382718eea089a137c6a700b206a486584df0ef6058448483d11a0a1f9a133c2551509096632085571d89016612c805884cb185c3628643074a16a4759838c80b301641358237846e000a0e4c38d0df607243d8425982aa016412bc26b04ab1f1c001424b84d6053e0bd8002819b2b240b08ad680b30dc406686150aaa101c761814f049600f471c8dfb1626255c16480588497092c5648a43152e0be42b7809d0d6e36a2125c5d5046f1f1c0f2414f880e0dc467340cd8d4e03340a78a01140a282411b824580de047211bca09122e38540c189f4846b05ec31c414f819a18e40a7817b8f8e0552066c6a7047e108c0bd8a71019a065e816825482f72b2456b870915661a9c0d4880709860a5412a414f8d4e0c6408181a90846174c11a8237000a05a48418e151fc2044c325890f0076065c093817b0eea007c309814d029e0f3457e84630376150c0fc42378d4e174c1218abf15ae0954252902c846b0adc2de80cd0b4908be0d48113010e40ac0ca80e71dd214dc54588f30453124c41941af856e06a40d781691965089e3a7827f044e113c24083c7099e1482113c53f0e6108960aa81f4844709ac183857b005d08860028a32843f1284466421b8c820a62106c8190081082e07b82a684131dd404341fd96e627ba0f0ca3b1466127c51741c388fa11cc7cf873112de051c88c814e83130bdc1a040eb8b72005421481c301d60d2a0b2ca8513ba059453f417f88060e6c2054121800a291201bcf9f006d000630b86450372021c093817f015200040908189071503f607e912d06d205ca086c1e1021907d60028a3083e30d8c1fd81d10e6213cc36d41e785a20fdc26d41e593f6078641c80051509074e1df87630ec2074c1c441698c8a185c5e1812702d104364fb8a01141a27d487d83d90219077e71587850a82260203dc07b07f607442558f2680db0fec7ea8d03072e0534036814f050a13540dd801515fa2dfa0eec3fb1c2a3f541cb88c3053611320edc61305fd074e0508357010e020432784b483a316fc179851a801f003c2b241cf801e153a0e4c00f0451071e00784e0838b003c16541b9801e13aa0dbc00f188506c60078344835f003c23841a7801e24c20d2c00f039d065e0078958813f003c04f418b801e0e7a0c4c00f128505fe007884282f7003c1894169801e1ae20b3c00f0889029e00780a682cb003c35f4161801e2e320afc00f1bd1056e00788c882b3003c3c64145801e23ea0a1c00f059904f600783008277003c18f4137801e15fa098c00f086d049e00784b2823b003c1c1411b801e249201dc00f0075044e0078d84821b003c1b94109801e1eba083c00f0f1103ee0078b6081e3003c38940cb801e22f2064c00f1d9503160078be6817f003c73e40b7801e062205ac00f17c902c60078d388153003c3af40a5801e32c2050c00f10a9027600787be8133003c611408b801e2e9a043c00f0ff9020600787fe80c3003c2fe4021801e17fa005c00f1001000e0078009000624e455f8a03156e2aec055882d0eda002c30a876b12620f4c1eb838d11360084344806114a241541ce8081151a15bc36981330f7e0c342a7812d06920b7c213887e8103003c0048003156e2afc55d882d14061db449c80ab001618543b58931071a01845289055073a00840028a39024617145dc866d0fc2168c0678a1f1d6e12241908c4b0dca085c09640618042002c030807986de00f2030c00f001618540018abf1406002455b8abb105a001451c8401004236f4546856f108a24e43b6876b12620f4c0918a1f1d6e1efc2bf854f0ce2006406d89e514ce1b8406281428043003c0018abf157620b400480ab001618543b5893914062adc3b6893107ae224c0028a3902462aa430b896500421fd420083a100c2299c01c8fe11d8a11b465a8c4280c3003c55f882d0c2e1fd41d083c312721db43b5893107a6233c1c688ab0ab216f432383a504ca332434e8c87035a108408382d505b2111c43689e506c6287a01ccd030b8e0ddc016886f0a3d00b659d854d072d002e0078003157e280c0048ab7157620b40028a390eda02ac49c81231582) (q (ReplayFast.packedGroup 6 0x1442b786a91e560fec04e83090ede259400684510036255a028c01d1412030c1a889cb04d6013402880c304d60fec2d78a0906a2272c00e804d0246088c54985b714da0fe41508059157500ee1fc803b010e107c3ba837880b31d6c566841f213603aa028c5d5141101360a88a8114da15ec2db8a9280730f541e988a300d5007600e8a0d00a200a64e7835104cd007602881a90846007411880590052280449a8aab155e084c50e89e31f16270c17b800503e62cd4131832101aa03441ae8b451a0e1b0440f40298aaa014400e8231000621c42118051003a016404686150c2e00e41188003035205f43b580410eda1d641d083b9075600a4160855100c60f4c1c688dd121a138c17b8d07026e02b4349804d08b500a60d4817d0c2a1fdc21182b70b66170413784010051023601c823103521a9c0f7827101c204740b082c105ee194432783ef04c61b5c21e40398462000c36481a9158a250451289eb055e272c2c8871105ee085c59a800503e6098c1e8818906422a4c06a808d0d4e185430b804115020e8404f87610a2214345668d25007229b204fc81b07aa1e1c3f6408d842e0c8406880d5166a1c4409883ef01e2107404684331b32027a035c1fb0202116a02cc051003a08c4125823680ab1c243bd816101461dac1f781c8804b141c30f8f9f0a1a0f0434a806b0c7e051c0f3401d80a200742aa8407004a02cc0018d4f0166000c30a81a90c2e01540ce800506860efc020906f074201643b58389111e01843e38a7480c306dc7108cb508d9016630a8617055e2a4c612812f036d015630a8617035201041d08055007a340c4858e2f1c6a0b2202ac1a900c1009600e85550c2a01440d48423004a0d444e589c31222185c02a819d022a1904052876d0aae0cfa02ac55500a2034c0d04025847e00742aa861500a206a4211805900aa24d455589c30ed600143b681a7146e0e342df8897019e034c0ce8a8b0ade035c62d81bf0049034e1b18e39007a101c0e8810b1f69015600e85550c2a01440d4861700aa001402083a101a616fc7208c2481a71e940014055803a101c30a8617035201041d080d3007a074432480551f69034e0d4855500c3185430b8041075620e202cc003003a18540d48aaf0c2e05ec870401d80a206a43538125003a245c79c8d33140228145048c6d0eb204740c18a070c7e18f44fa805903ba0e847cf80410c26137200ec6a7063201440d48423003a02cc0f78061021206743b6811320de034c6598aab0426278c4e18a8b010e1974369865f086a2014131813e81a7014405981a908460c640d7800301c2151c547902b01a503863bd890901c1042600e806103de014409286a7063206a42118109126a32cc2ce8aab0426278c4e180870eb2058431f8195155a1db40ee83a11f3e010430984dd072a069c402813f817e0ae419b85e88213163400e806100a202cc00181ef0d4e0c640d4842310e20386059817d0ef6058404386510c9e09143b683bf0ed641bc124880480c3014405980c2803b1a9c028801d038e0d444e58d7f138e270c488877b00c2060c0b64061938631b402c401d847e1a9c18c80510352108c030801d033a00143b6811320de03846598aab04262a2c043822f0cba197c25e8805057217a437387bb04c50386028819d035241bc089876d0846001418c81af00060efc0518a8f205628ec069c90900761dd41138ccc81470324384877b023a1dac48486510a6e0e3440288d3057224a200ec6a700c2000c1b1812500a2028c555875902c22ab41e880051e4e28dc02c81f1041605bc00e40a380c2000c18c80510352108c05189c70b8200140b480591475028e001823f0352108c38487590ef60584192808707a2001402c85371e4e076451783cd043d0186001831900a206a42118aaf0b2200140b48a3f00b2039c04387c7199901661fd81d11e4e0f3c23784ab043e3394069405180a2283402c830704cd014602c81030352108c11c825300a21fdc30a855500c224d45558aaf042628744f18f8b0ed607cc17b8b35000a098c09b83d500c60c8446388d703220d741fa83eb0dd601dc351855f0932025e25f87b080c3108c0818059047201442aa861504a6000c0d486170212018449e8a2113ce0bdc002826300821dac0f98a3b0eb20e845618097056e2a3c056842108d9025e6ee84011a06042c40a8fb505920704076823b10b606ac7b28eaf012e15a41e4813f107d018621180590472040c02885550212185430b87f704a606a4020876b0eda0ee41d58061056e0b041ea8063071a231c46b890d04b215440be8a1913be0bdc10b8b35015a24a41fa86a3190d01860d480590472094c211810300a2155430a8617021205f402083ab07720e843b687590ed61fdc001858d04de100401482c10aa2018c1e9838d11ba243427182f71a0e04dc056869301c20136278843d00c2028c6da40298fee16f413982f716e20f541e988c710ce013413a8217166a157c014832084eb27744f4803913b509ce5118a1700722852137c25302fa326c508891f13ae04dc1ea8063042e2cd446388d7064206441ae83f50dd601dc3518c870931042612980c39b56000a028c253035207bc3538051140224d46598aab155e084c50e89e31f16021c0b082f703e60fbc13186eb0ed619aa028c051122e34cc0618a0513e6) (ReplayFast.packedGroup 6 0x3af200bc00715ae283400689ef1592252400e8a4303660be41518a29166a2c7c1f38ad101122a5c36c811a802b0054568400d800e369c0038ad702460074506800304462a5c006826b157e0dc4564807915be1d5c5688017006d00360038ad7159228344a4801d14860be40068a97004600c456f861500f228a400d8a71026e0062018c0071486008c0068a9715ae2b2400e8031216a0582018c23f063205440198a708047001c0068a9706e200740e58123000609ac011884511f22d8c177805880472b2455f8a0d05f22b5c1218adf00622b24384803f0b1e021a006c01d0396001c56b8ac90ba20d7c1358a290006246456f8845003603fa003c007105a0074006826b0185006e1b887c7015d003603c81fe800f0074003826b0046003403c8aca801b008c00e800704d628141838351138e0d7c5478319001a108c01a815100d629a40028381147600e432a856f17c6049c00d4039809a3e1201ac0231aea0032011c0230aa900ce38480350e0223ca011c00d000e09ac00e830706a200cc0118039007601e44e88a990ade1d94560815114e6217462d403b813e019a01cc00700460c1c0bd800d000e0c1c019802300721dec7318fe08073001c135801d1c2a01ec2cc4023800e09ac00e80390076008c183826b003a00140d08a4502a20dbc0724023803a0034003826b00720c1c0118d8a80770c1c1af83511c62274201cc033000e0d441a7826b003a175401c8307000a06840a881e08073001413d4033800e09ac0198307001a0ccc3ac876502f600740918ab9006f0fe471c803a806718540908007001a1c24135801d0ef600cc2ea8221023a197c32e83070632108c00281a102a215b45178229100900ce135801d082e252c0d04007800e3654001401588460c640198014804f05fc01b401b828a2012003c003000e21c200ac49b221e00541e3814d0e61001e00d808d06fe000c364800d003a1a2421187090eda009c3b581a700a2017c610838907a601d446c80630ade1b4c09981cf01f60274010817b000e19c422f87071445001e0038c2107a604cc1eb888507aa228c1c688c113aa07ec01c80db00ee2f1a031c76d0e121dac0d38c2107a6108c344837f00a2286417b8d070d2603ec0314077813636d41fa4075804e0074046801b08461a2400680030d920dfc02887750eee018c02f81a70ed61db41c680d9014601d451589f101ba09f203ac8450609018e54c87071521017e211868900061b241bf805100c60dd2010c56f00ea195c09a84f1004101460d387090ed61db43ac877b02c2005c1ca8087032a24bc1c6838907aa0f4c460843d111e23644518e9f04320ae402f869304b607ec3dd86c1061a0c4427887f30195009e30a802706ea000a013c0a3001a006c0468003003a1dec0b0802705ee2dc43e389dd07d629d2013c37f0d12108c3e389dd12561dec04381950e12009c1318a750f760bf405886d30a89009e3b6868b0ef6021c0ca88c101560fcc15c90630bd1006e00e800d004e014400d8a21011a027c56582f70ed60e54131876d1d3e056c4bb4051803a023404f8027003616341bf800d0d12108c384876b0eda069c02880a513e209f44a68a2b042e0e3417b831d1182234c0c883f506ba01dc351855f0dd6025c49440a5834e1db43b5877b072a021c32d80a505ee0d4c5b886de814b246c4ea838d1182017a028c09f000601441ba409f880236f2028c23f034e1db4384876b06fe1b2421187590ef605841ca80870c7e196c0288a23100a027c04281cb0ba2152c35783c10c6a0552028c76d00a1027e384891b136e201410c82b900721b0412d4027804e21c40014027803a105c04686150036000c00680a3014a27c4515809f05ee2cd41e88027150d0296384858d0d121dec0b080870f8e06542c28a1702620fbc12340a3829e023204fc61520d1014617b8b7100a1006e0018871011a385400e800300c60c641bf86c9001a1a24211876d013e006c0d3876b06ea1c243bd81611b4a021c32d880504320ae412d87bb0d822dc41c4887d00be00e44d9401b803a0034046809f0006018c3e3801b150d00de20b8475028e0bfc26e841f006d006e20b87091c2a108c3bd8161010e27740518e1506320dfc211816500360292055c195118223ac28083f2814b06544df8a5f0092157c402808b8116164a051c41706fe081400d8164813f01ec0aa408d800618e46ca4071842e2cd41f581571d7901ae13481510335017e384877b02c2021c32d83f3010a08542f4855f097e1baa028c7090ef63a7c0e4403b8996107c00a403386fe0aa46f388050eea020200dcc071fd20b0c03884890942379c14280f50eea2eec20686e503d60e846e3400d9412006c5048ac5003a108c028826b06760d444e5800d02a201145368005147e018c70a8ad9152602c424f81df009a2b32006ca0900a20d444e5826b001a2b1400e812301562aec2ee875b000a2b3451f836f07f62b6402f80330542009c31f803a80c70dbc39b40598c161f42028ca09000a053c51f404d86e20302019ca6d147e108c18c8e1507f600cc549863f0cba1e8c0ef802715990036504800d00370c1c061400d94120074061826b06a2272c026800d06de330a006c01d018609ac5048351139601340918223152616dc53680c70b5e0a842668ac515761adc3e9894115b2)))) (q (q (ReplayFast.packedGroup 6 0x450680070ae6001c007c001001b369c00440018352001c00086150aaa003c012826b00121b2400f819f05820034012826b000e00246a781a9004a09ac00380010aaa001400486150c2e01041d087c7146210046df8a810eb229fc3c9802c803f09ac004861503521f1c0b98005003e1c9c3e38d5509523fb43cf86f90216083c73b802b1d79009600084070aaa001c0198029056e00042aa86150352001c00487c7004900a60008013000d003e00085550c2a06a4003800f005209ac00486c9006e0adc160800d8072003453c803b8f8e002201cc1a9034e0adc5578a6d01ce2a4c1a18d130436206a01bc007005209ac004800f020600042aa81a9084600dc01c8d4f0aaa1db430a81a7000a0b0400384230c2e1d643b5838d00760aa4039810b08421a742ac8d01128a28ba01dc6170aa210f41d286971156155c0c38c79142900e60d4861504d6002401b81a70582040c5578a2514da185c1a182f71502010405685cb04ca0aa402740378f8e44b2014c00700021554203802900673a741834029800e000400982b7001e155430a81a90012001401b800d146e2a2c39b8dfb008e2512006c615000a00243e3800c801f00042aa86150352001c007826b00121f1c1b482b7004b001400fca81001a29e2007c0010aaa18540d4800706b60c1c00487c70e4e32bc15b80051502003451b85db0e6e0bac041836c801b069c30b83430ed624ac1c4888f00c229d2000c1a90d4e0004006826b004a01bc00f80b3001e001a00fc001004a01bc5048a01122e0adc35381a90846040c00f81a513f1007e0818001004a27f40378a01122e003413582b70d4e06a4003842303720e2c487800b024e184c3ba8d3105c607bc082874f003e0e4c0364025801a09ac00383071c9e068433f8007001a09ac1838e4f06a215cc00086a70352108c01b80050051003600380091b2a000415b81a9000e1a9c006906f004a00cc5578a1d13862a2c3b682f71d3e056c05a88c5081100ce15b906f00121f1c01986a6806b001c2b78562804b001c0048d4f001a001c353800100120adc0d48005004a014c18c906f084605a401a825f00721db4064803b0f8e00fc0118127010a1564774403f80e619443118a5e807726f44e0864b034900e60d489cb14da27ac0738a930092002c0938bf31332201201ac7c70e4e07d40bc81c31ad613b477385350a3a06ec23c81a303f1003600081a9000e1a9c0068c21006a2abc50e8a8b0eda3a7c0ad813d016a102201acc2100121f1c019c1a9150200cc50b400d80020adc0028007001204943538365001a28dc5458c291f360bac06782331c4e255c256846f08c611dc7cf84e50515003600386a7024a000400481a9001a00d40818005084600dc01c8029923e00a201cc6a700020adc0d480370846040c0dc8365000e002409283fb18523e6c175910d0466112c4ab81ad08de07143e386a0806f06a42e48a80806b0d943e3872703ea0fec61482eb221a064c4ab844b08e6046408b81e31ad500c605a8263081100a615b90ef034a28ba012c3191c9e0a0c1088a370eea2422006c007046a0022000c00103de0034135830718aa02ca006c007001a00766ca8008801b0034003800900021a9c0d4801d033e097c83780290062353c01280339d3e056c011402581921db44db89d5004a2852018c00d000200a40bb801d033e41bc00380090d92049435381a90dba2abc3ec8a2513d60efc17b815f02b6074c0f98107159a0f4440d8e451d6606b42254029800e00246a7800d003a067c061831920de000412f8007001207bc09286a70352108c0b4802903ba1f1c1d0824f041a39140ed402981921db44dc89d7145e00962ac8a8900461944311401d801a001c0048001024a1a9c0d487c70e4e355425487750df215b404382cf07a218fc00c81770256112c03e819901f100662548727179e14242d6400d800207bc3538103000e00240d48423003230841b4825f001a007450e89d5142a15640d8817515120654011400d83522abc512800d13d60efc17b81f30142057c2d5861f1d6602a42d44019820606a400384231c2a15c486589d7123e1c846578a2f04ba15640d28a890ca2008a000c00700020ccc13589370086330a000c007001236543538001000e002414781a91842005400c801d82b60072011c76d077e006a00ece9f03521db409e8d4f00370324204401983521db40028007051e108c50e8a11136e0efc06485c102d2006450a871f0ab208fc21180850c46194429b843d1bee0e34012820680330a3c0b88e76802b001c6d5800880030004353400d812a2aba000c0070512002414781a908463084000876d001a1c7c5328a1501920efc050818b081100366108289020608fc006815b0316005200bc3950811005609e876d020600546a780c904da16aa00ac7c701f9003650e8a150ab206c414a81748003001c004828f18420014144872903521b742118aaf144a29b451f81d30b7a2b340008e7b092213fa003c007001a09ac133400d801a08f401e400d800e2834014800715ae2b245068949003a108c006830713de005c1bf8015108a01e404f804b145201c454b4015802e0dfc0038ad7141a003418389ef15921c244a4801d0846090c56f8087010218fc0ca8019152e195405a83eb03be005451440198ba238545148217189e) (ReplayFast.packedGroup 6 0x40b582030eda058402083df1236002a00dc2570023004454380010456095200ac45d073a058c1c64011801a2a140068001002200bc4fd4011801a0c644fd8a81000a1a2453e800104061db400883b3074e1a44005c513001500460008a48801b001c7aa400b8766146409d877b0e12016c00585e105be2202005c05b0bc2098c3dd82fb04b605641ff4007800200bc12a4005823e1a9c0008011000e004c00c8005126a07b2002c6a70002004400380130032003450b8015047e0b04002800904c2002c529401980021c6c06640158d4e000400880070026080c032876d18421cac0f683bf0ca2006c74f813b1425004e0008a050cf60584504400980023e341588a56800f001c353800d00262a1411f800906fe29f438889fb0002063c0b98011040641bc18c8a810eda1dec0b0811d0ed60f44194820f04b61bac3dd82630cd604ec0708a4e80271a9c542800906fe29f44fd8173000200448378a8114f2002e0b0811d032a0004101876d077e015409d8022800f1a9c0038013001a002a009c1970d4d0036000801104a9001e003800100221a9c12a8a8501de00345408a790002080c0228ccd00d215b404383d10c7e0cc4007c8590b5900360008203199a021c31f8d92800f000400880030d4e001c3e38197001700340058a79199a243a005c00b152500365008d33121e27f2005c00104061db4545892f14960efc09d81430035001e00086a70406001c1b58f9080130004008810c800f347c5c38543012500060008ce3017600060048001011e001a004c00703fe00245068ad715be002c199826b0ae60c1c00c8a71045a2a5c2db8abf070204a40c6400b8012004c5424009800e0024135800b141e0c1c727812080173d24004826b001a07fc00384230ae60c1c727822d055e002c66181490ade35e42db80c5000a28e448f80908017001c7278fa9055d002601b80070012365400a80a3000e002400681ff00021a24211800b001e1f1c0f48a75036a2a040628035004d003e005800d014600540ff8eed084608740d3906f004a121c3b5876d001e0e3401a89c113be2984024801f003900960ff8a93139612142b7865501ae02f4062802a8017001c0008689001a028c00a8033001207fc211801303d22a043b6802514ea009c4ee8a5f001604f450b4027816a1db40f4906f097a1c9c50b82f702b6059c20e8895137e277457d8bab049a2314390820f0bbe1bdc087824101bd0096540876d03d23bb4003800900021a2453a802713ba297c00583b904c60c8c02089bf06160092005d06f137e02d4024876b00160e3400e40278eda07a48378727038600b4013872113b9009e25e8027005100b60e68322805302d401487830bd100a618c8423100a37dc04081bd14fd009e0c0865f04123ec2012c1630669007627e843d0ada02fc2c0400b8cbe002a00ac0070012365401b801d000e00240ff801500521f1c013400f83fe009448d800e8053028c0ff801d0002072c006800706ca004c0188c2906f62c4c7cf84e9070d007600e8001000e00b454380050052291201bc00706ea0022018c1ff210900b600a802d000e002400681ff0f8e1db46108a1705ee056c0b3803114e900b605181ff1dda001c000802d107100ce0ff8625001100b61b281cb18520bac1bd8f9b1f3e08cc20182d712ad00ae0938804805301fc834401d803a001a007c0250ed628640a5856f0eda069c22f8145071a13f2006c001000e003c199826b00320c1c059800d1e7100660038001051e048c4768404801f07fc00080070012003c00a8019005600a448b8a0f13e626d401b805313a60ebc4fa8f4502ce00e424789f900921db401680170c3a00ca01cc5cd0e4e355409585e509aa0a1c7cf805c806f245c0038009075e27d40aa800700021ca42e288ed02ba3d12014c02b002a003c00380290011009617b82630eda3084012402b800e00243e3802b13f500ce0888040805b02dc75d402b83fe001c000800900321f1c155800f002a2a1c3b682c1044a097c50b815b02ce04f410289bf13ba297c024868b09fa10f404580868033001c0048d95000e002400c8015001e00a60ff83750026009e3b681a71842285c012c16702b6005a00cc0010ba2040c0078007001216340ff853d07ca12bc25880ed01d203cc0128019141e274c4f980a713ea0ad47a240198002001c0078027000a291400c8a2a804f003c0ff8001000e00242e8853d095e0f9407484b101e600943e380ed1dda009c00c9084804f284415a8e76804b0dc439482ed040100662e8853d07ca12bc25880ed01d203cc2698281191a0e5c0f58ed2801f001c00e8007000200240068015051e0c642c681ff0d12108c0078013137e2a1c49589dd00321dac1028a5f00921db40d383d307ae222c44d85df066a043c05c80e3003f196c00540138076001a007c1ff000e002414780010f8e0054842802719bd00361478caf00ad0006003800104d6003a000c001141a004c4e7800706a20032005c999001500666aa80190eea18fc0434013800e000456b8ab3141a25240d484230206007c53885bd004a18542038013152e190471082511a2630f40678185084237ec52184d703f900960008ab315ae007c538871f100e040c0d4800708461a9c0648085004a2a5c8168c3d013209440c385a8804b241470a81b2803f)) (q (ReplayFast.packedGroup 4 0x2a1c208803d0f260062006c00703c90026006800f00120ecc000802f0406010430e876d0d22146409d8016801f001c30a86a703ca0004017820300122a043ac83b300821a4430980050a3204ec0118a7f057e29e2006c0071501002e0a98ddd0f2604e45d781d70b4100260008008800b001467187c703ee00160068a85001a29f4002855500160ecc0068001001e05ac00186c90c2a080c00887090ed6010430e892b142e1db462582d305ee00540098137062e085c38c4013825a0752007c00f0026338a00cc0011bce0502009c0bb001f0034542800d0016003c53e80050c2a155454087f7058a0ecc000802f04061c243b580410c2e187453a892b0eda1d641c6838907a6005444b88d90da604cc04e830d039e04b41a4802105be21fa007c00d14fa0044002855500160ecc0068001005e185410187090ed6010430b81e514f224ac3b68411007a19b400a8815059238d407b800e80230034540400b80021554004c02f1b46000a002c00519c602ec002c001040600440b580030d92001456f8a0f15962b644a68a5d14561c241d982f707ba01046db82630eda0f6c3b5801507a60e3468388a1087a07ec10b86b51b910016000801b14920024008801900260014344800b127a09845104009802200040b5801900262504004400b8766) (q (ReplayFast.packedGroup 1 0x7dc000c001141a28244a38d95000300040038a848003001c540800d000200bc00180050eb200240f2800b14fd002600486a6801b00140038009001a) (ReplayFast.packedGroup 0 0x2800308fe0002002c7c90001000e54287cb0003000c00084488007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432697 : (runProg 6 (evenMask 217) (s2432697,get4 s2432697 0) p2432697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  intro h42 h54 h58 h59 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2432697 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3234 u59 59) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z4055,Z875,Z875⟩,Z1564,Z2304⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,(R (R Z4119 u42 42) u120 120),Z1041,Z1041⟩,Z1736,Z2427⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,(R u57 Z1231 57),Z1892,Z2648⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,Z1430,(R u122 Z2159 122),Z2814⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3269,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4071,Z921,Z921⟩,Z1586,Z2345⟩,⟨⟨(R u1 Z377 1),Z3491,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),(R Z4136 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2465⟩,⟨⟨Z567,Z3912,Z567,Z567⟩,(R (R Z1346 u59 59) u155 155),(R Z1952 u118 118),Z2665⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2214,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3296,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z4087,Z957,Z957⟩,Z1631,Z2383⟩,⟨⟨Z448,Z3608,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1820 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z610,(R Z3931 u120 120),Z610,Z610⟩,Z1383,(R u71 Z2000 71),Z2700⟩,⟨⟨Z771,Z4022,Z771,Z771⟩,Z1509,Z2242,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z4103,Z993,Z993⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z496,Z3690,Z496,Z496⟩,Z1184,Z1844,Z2610⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1405,Z2038,(R u54 Z2761 54)⟩,⟨⟨(R Z814 u145 145),Z4039,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1543,Z2266,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,(R Z4059 u120 120),Z892,Z892⟩,Z1569,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4123,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2435⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,Z1271,(R u6 Z1918 6),Z2652⟩,⟨⟨(R u7 Z695 7),Z3980,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u157 157),(R u122 Z2163 122),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3273,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,(R Z4075 u126 126),Z928,Z928⟩,(R Z1610 u160 160),Z2356⟩,⟨⟨(R u1 Z385 1),Z3505,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,Z1780,Z2477⟩,⟨⟨Z577,Z3916,Z577,Z577⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),Z2677⟩,⟨⟨(R u71 Z732 71),(R Z4008 u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R (R Z2220 u105 105) u123 123),(R u54 Z2861 54)⟩⟩,⟨⟨⟨Z161,(R (R Z3311 u120 120) u126 126),Z161,Z161⟩,⟨(R Z976 u148 148),(R Z4091 u42 42),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1635,Z2387⟩,⟨⟨Z463,Z3613,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4156 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u164 164),Z2541⟩,⟨⟨Z618,(R Z3935 u126 126),Z618,Z618⟩,Z1387,Z2005,Z2713⟩,⟨⟨Z781,Z4027,Z781,Z781⟩,Z1518,Z2252,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4107,Z1000,Z1000⟩,Z1705,Z2412⟩,⟨⟨Z504,Z3749,Z504,Z504⟩,Z1190,Z1849,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),(R Z3957 u42 42),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R Z2061 u120 120),(R u54 Z2766 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4043,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,Z2272,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3260 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z4063,Z900,Z900⟩,Z1573,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,Z2444⟩,⟨⟨(R Z553 u140 140),Z3903,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u54 (R u6 Z1924 6) 54),Z2656⟩,⟨⟨(R u7 Z703 7),Z3986,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,Z2183,Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3277,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z4079 u42 42),Z937,Z937⟩,Z1619,Z2362⟩,⟨⟨(R u65 Z399 65),Z3522,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2484⟩,⟨⟨Z586,Z3920,Z586,Z586⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1977 7),Z2687⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,Z1493,Z2228,(R Z2884 u184 184)⟩⟩,⟨⟨⟨Z187,Z3318,Z187,Z187⟩,⟨Z980,Z4095,Z980,Z980⟩,Z1640,Z2392⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,⟨(R u71 Z1156 71),(R Z4160 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3941,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2019,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z790,Z4031,Z790,Z790⟩,Z1534,Z2256,Z3071⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,(R Z4111 u126 126),Z1004,Z1004⟩,Z1721,Z2416⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,(R Z1212 u120 120),(R Z1875 u5 5),Z2639⟩,⟨⟨(R u70 Z668 70),Z3964,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,(R u57 Z2078 57),(R u54 Z2771 54)⟩,⟨⟨Z854,Z4047,Z854,Z854⟩,Z1553,Z2280,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3265,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4067,Z911,Z911⟩,Z1579,Z2333⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4131,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1768,(R Z2459 u176 176)⟩,⟨⟨Z560,Z3908,Z560,Z560⟩,Z1322,(R u70 Z1940 70),Z2660⟩,⟨⟨(R u71 Z717 71),(R Z3994 u42 42),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2193 u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3281,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z4083,Z947,Z947⟩,Z1624,(R Z2378 u126 126)⟩,⟨⟨Z424,Z3547,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3925,Z599,Z599⟩,Z1378,(R u71 Z1993 71),(R Z2694 u120 120)⟩,⟨⟨Z758,Z4018,Z758,Z758⟩,Z1500,Z2232,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3322,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4099,Z986,Z986⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨Z1170,(R Z4164 u120 120),Z1170,Z1170⟩,Z1838,(R u122 Z2587 122)⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2028,(R u54 Z2755 54)⟩,⟨⟨(R u1 Z802 1),Z4035,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1538,Z2260,Z3095⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,(R Z4115 u42 42),Z1034,Z1034⟩,Z1727,Z2421⟩,⟨⟨Z521,Z3823,Z521,Z521⟩,(R u57 Z1223 57),Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3968,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1424,(R Z2086 u42 42),Z2808⟩,⟨⟨Z866,Z4051,Z866,Z866⟩,Z1560,(R Z2299 u173 173),Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3236 u59 59) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z4056,Z878,Z878⟩,Z1565,Z2306⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,(R Z4120 u42 42),Z1043,Z1043⟩,Z1742,Z2430⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,(R u57 Z1234 57),Z1895,Z2649⟩,⟨⟨(R u7 Z688 7),(R Z3975 u126 126),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R u122 Z2160 122),Z2815⟩⟩,⟨⟨⟨Z35,Z3270,Z35,Z35⟩,⟨Z924,Z4072,Z924,Z924⟩,Z1587,(R Z2351 u42 42)⟩,⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2468⟩,⟨⟨Z574,Z3913,Z574,Z574⟩,(R (R Z1347 u59 59) u155 155),Z1958,Z2667⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R (R Z2217 u105 105) u123 123),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3297,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z972 u148 148),(R Z4088 u126 126),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1632,Z2384⟩,⟨⟨Z451,Z3609,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1821 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z612,(R Z3932 u120 120),Z612,Z612⟩,Z1384,(R u71 Z2002 71),(R u54 Z2704 54)⟩,⟨⟨Z772,Z4024,Z772,Z772⟩,Z1510,Z2243,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z4104,Z996,Z996⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z500,Z3696,Z500,Z500⟩,Z1186,Z1846,Z2613⟩,⟨⟨(R u6 Z648 6),Z3953,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1406,Z2042,(R u54 Z2762 54)⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2267,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3257,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4060,Z895,Z895⟩,Z1570,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4124,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,Z2436⟩,⟨⟨(R Z550 u140 140),Z3899,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1277,(R u6 Z1920 6),Z2653⟩,⟨⟨(R u7 Z697 7),Z3981,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u157 157),(R Z2165 u105 105),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3274,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z4076,Z929,Z929⟩,(R Z1612 u160 160),Z2357⟩,⟨⟨(R u1 Z386 1),Z3517,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2480⟩,⟨⟨Z578,(R Z3917 u42 42),Z578,Z578⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1968 7),Z2681⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,Z1488,(R Z2221 u123 123),(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z162,(R (R Z3312 u120 120) u126 126),Z162,Z162⟩,⟨(R Z977 u148 148),Z4092,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1636,Z2388⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u164 164),(R u54 Z2542 54)⟩,⟨⟨Z619,(R Z3936 u126 126),Z619,Z619⟩,Z1388,Z2011,Z2742⟩,⟨⟨Z784,(R Z4028 u120 120),Z784,Z784⟩,(R Z1529 u126 126),Z2253,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4108,Z1001,Z1001⟩,(R Z1715 u42 42),Z2413⟩,⟨⟨Z506,Z3752,Z506,Z506⟩,Z1191,Z1850,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),(R Z3958 u42 42),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R Z2062 u120 120),(R u54 Z2767 54)⟩,⟨⟨Z845,(R Z4044 u120 120),Z845,Z845⟩,Z1549,Z2275,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4064,Z902,Z902⟩,Z1575,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4128 u120 120),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1754,Z2450⟩,⟨⟨Z554,Z3905,Z554,Z554⟩,(R (R Z1294 u58 58) u154 154),(R u54 (R u6 Z1925 6) 54),Z2657⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2185,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3278,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4080,Z939,Z939⟩,Z1620,Z2366⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),(R Z4145 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,Z2485⟩,⟨⟨Z590,Z3921,Z590,Z590⟩,Z1375,(R u7 Z1978 7),Z2688⟩,⟨⟨Z751,Z4015,Z751,Z751⟩,Z1494,Z2229,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z188,Z3319,Z188,Z188⟩,⟨Z982,Z4096,Z982,Z982⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,Z1833,(R u122 Z2581 122)⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,Z2022,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1535,Z2257,Z3072⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1722,Z2418⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,(R Z1213 u120 120),Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3965,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R u57 Z2080 57),(R u54 Z2776 54)⟩,⟨⟨Z856,Z4048,Z856,Z856⟩,Z1555,Z2283,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z4068,Z913,Z913⟩,Z1581,Z2337⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4132,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1769,(R Z2460 u176 176)⟩,⟨⟨Z561,Z3909,Z561,Z561⟩,Z1339,(R u70 Z1944 70),Z2661⟩,⟨⟨(R u71 Z720 71),Z3995,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R (R Z2194 u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3282,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z4084,Z949,Z949⟩,Z1626,(R Z2380 u126 126)⟩,⟨⟨Z427,Z3550,Z427,Z427⟩,⟨(R u7 Z1129 7),(R Z4149 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3926,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1379,(R u71 Z1994 71),(R Z2695 u120 120)⟩,⟨⟨Z760,Z4019,Z760,Z760⟩,Z1502,Z2233,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3323,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,(R Z4100 u126 126),Z987,Z987⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨Z490,Z3665,Z490,Z490⟩,⟨Z1172,(R Z4165 u126 126),Z1172,Z1172⟩,Z1839,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1402,Z2033,(R u54 Z2758 54)⟩,⟨⟨(R u1 Z804 1),Z4036,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1539,Z2261,Z3096⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4116 u42 42),Z1035,Z1035⟩,Z1730,Z2422⟩,⟨⟨Z522,Z3824,Z522,Z522⟩,(R u57 Z1225 57),Z1886,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z3971 u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1425,Z2154,Z2811⟩,⟨⟨Z868,(R Z4052 u42 42),Z868,Z868⟩,Z1561,(R Z2300 u173 173),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3245,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4057,Z884,Z884⟩,Z1566,Z2311⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,(R (R Z4121 u42 42) u126 126),Z1045,Z1045⟩,Z1744,Z2432⟩,⟨⟨Z528,Z3895,Z528,Z528⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2650⟩,⟨⟨(R u7 Z691 7),(R Z3976 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2161,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3271,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,(R Z4073 u120 120),Z925,Z925⟩,Z1590,(R Z2354 u42 42)⟩,⟨⟨(R u1 Z382 1),Z3500,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),(R Z4138 u126 126),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2471⟩,⟨⟨Z575,Z3914,Z575,Z575⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1962 7),Z2675⟩,⟨⟨(R u71 Z729 71),Z4005,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,(R Z2218 u105 105),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3300,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u148 148),Z4089,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1633,Z2385⟩,⟨⟨Z454,Z3610,Z454,Z454⟩,⟨(R u71 Z1146 71),(R Z4154 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1822 u164 164),(R u57 Z2505 57)⟩,⟨⟨Z613,Z3933,Z613,Z613⟩,Z1385,(R u71 Z2003 71),(R u54 Z2706 54)⟩,⟨⟨Z775,Z4025,Z775,Z775⟩,Z1512,Z2250,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4105,Z998,Z998⟩,Z1693,Z2410⟩,⟨⟨Z501,Z3703,Z501,Z501⟩,Z1187,Z1847,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3954,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,Z2048,(R u54 Z2764 54)⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,Z2268,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3258 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,(R Z4061 u126 126),Z896,Z896⟩,Z1571,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,Z1749,Z2439⟩,⟨⟨(R Z551 u140 140),Z3900,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u54 (R u6 Z1921 6) 54),Z2654⟩,⟨⟨(R u7 Z700 7),Z3983,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u157 157),Z2170,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3275,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z4077,Z931,Z931⟩,(R Z1613 u160 160),Z2359⟩,⟨⟨(R Z391 u137 137),Z3519,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2482⟩,⟨⟨Z579,(R Z3918 u42 42),Z579,Z579⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1974 7),Z2682⟩,⟨⟨Z739,(R Z4011 u126 126),Z739,Z739⟩,Z1490,(R (R Z2222 u105 105) u123 123),(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z163,(R (R Z3316 u120 120) u126 126),Z163,Z163⟩,⟨Z978,Z4093,Z978,Z978⟩,Z1637,Z2389⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨(R u71 Z1153 71),(R Z4158 u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,(R u54 Z2547 54)⟩,⟨⟨Z622,Z3937,Z622,Z622⟩,Z1389,Z2016,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z787,Z4029,Z787,Z787⟩,(R Z1530 u126 126),Z2254,(R (R u122 Z2998 122) u126 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,(R Z4109 u120 120),Z1002,Z1002⟩,(R Z1718 u42 42),Z2414⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,Z1194,Z1851,Z2626⟩,⟨⟨(R u70 Z664 70),Z3959,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R Z2063 u120 120),(R u54 Z2768 54)⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,Z1550,Z2276,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3263 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4065,Z905,Z905⟩,Z1576,Z2331⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4129,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1760,(R Z2456 u176 176)⟩,⟨⟨Z556,Z3906,Z556,Z556⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),Z2658⟩,⟨⟨(R u7 Z706 7),Z3991,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2188,Z2844⟩⟩,⟨⟨⟨Z88,Z3279,Z88,Z88⟩,⟨Z942,Z4081,Z942,Z942⟩,Z1622,Z2368⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3545,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4146,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,Z2486⟩,⟨⟨Z593,Z3923,Z593,Z593⟩,Z1376,(R u71 Z1988 71),Z2689⟩,⟨⟨Z752,Z4016,Z752,Z752⟩,Z1497,Z2230,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z189,Z3320,Z189,Z189⟩,⟨Z984,Z4097,Z984,Z984⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,⟨Z1163,(R Z4162 u120 120),Z1163,Z1163⟩,Z1835,(R u122 Z2582 122)⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,Z1393,Z2023,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1536,Z2258,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),(R Z4113 u42 42),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1724,Z2419⟩,⟨⟨Z516,Z3817,Z516,Z516⟩,(R Z1214 u120 120),Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3966,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R u57 Z2081 57),Z2806⟩,⟨⟨Z860,Z4049,Z860,Z860⟩,Z1558,Z2289,(R (R Z3181 u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3267,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z4069,Z916,Z916⟩,Z1584,Z2339⟩,⟨⟨(R u1 Z373 1),Z3488,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4133,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1772,(R Z2461 u176 176)⟩,⟨⟨Z563,Z3910,Z563,Z563⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1946 70),Z2662⟩,⟨⟨(R u71 Z721 71),Z4000,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3283,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z4085,Z950,Z950⟩,Z1628,(R Z2381 u126 126)⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3927,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1380,(R u71 Z1997 71),(R Z2698 u120 120)⟩,⟨⟨Z761,Z4020,Z761,Z761⟩,Z1505,Z2240,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z4101,Z989,Z989⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z493,Z3670,Z493,Z493⟩,⟨Z1178,Z4166,Z1178,Z1178⟩,Z1841,Z2594⟩,⟨⟨(R u6 Z642 6),Z3950,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1403,Z2034,(R u54 Z2759 54)⟩,⟨⟨(R u1 Z806 1),(R Z4037 u42 42),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,Z2262,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,(R Z4117 u42 42),Z1037,Z1037⟩,Z1731,Z2424⟩,⟨⟨Z524,Z3825,Z524,Z524⟩,(R u57 Z1226 57),Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z3972 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1427,(R u122 Z2155 122),Z2812⟩,⟨⟨Z872,Z4053,Z872,Z872⟩,Z1562,(R Z2301 u173 173),(R (R Z3232 u59 59) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4058,Z886,Z886⟩,Z1567,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,(R Z4122 u42 42),Z1048,Z1048⟩,Z1745,Z2433⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,Z1269,Z1905,Z2651⟩,⟨⟨(R u7 Z694 7),Z3978,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u157 157),(R u122 Z2162 122),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3272,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z4074,Z926,Z926⟩,(R Z1609 u160 160),(R Z2355 u42 42)⟩,⟨⟨(R u1 Z383 1),Z3501,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1105 u118 118),Z4139,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1778,Z2473⟩,⟨⟨Z576,Z3915,Z576,Z576⟩,Z1365,(R u7 Z1965 7),Z2676⟩,⟨⟨(R u71 Z730 71),(R Z4007 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R Z2219 u105 105) u123 123),(R u54 Z2860 54)⟩⟩,⟨⟨⟨Z141,Z3309,Z141,Z141⟩,⟨(R Z975 u148 148),Z4090,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1634,Z2386⟩,⟨⟨Z460,Z3611,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,Z1386,(R u71 Z2004 71),(R u54 Z2707 54)⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,Z1513,Z2251,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4106,Z999,Z999⟩,Z1696,Z2411⟩,⟨⟨Z503,Z3746,Z503,Z503⟩,Z1189,Z1848,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3956,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R Z2060 u120 120),(R u54 Z2765 54)⟩,⟨⟨(R u65 Z830 65),Z4042,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1546,Z2269,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3259 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4062,Z898,Z898⟩,Z1572,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2440⟩,⟨⟨(R Z552 u140 140),Z3901,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1923 6),Z2655⟩,⟨⟨(R u7 Z701 7),Z3984,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u157 157),Z2181,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3276,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z4078,Z933,Z933⟩,Z1617,Z2360⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),(R Z4143 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2483⟩,⟨⟨Z580,Z3919,Z580,Z580⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2683⟩,⟨⟨Z746,(R Z4012 u126 126),Z746,Z746⟩,Z1491,Z2223,(R u54 Z2874 54)⟩⟩,⟨⟨⟨Z164,Z3317,Z164,Z164⟩,⟨Z979,Z4094,Z979,Z979⟩,Z1638,Z2390⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,(R u54 Z2548 54)⟩,⟨⟨Z625,Z3938,Z625,Z625⟩,Z1390,Z2017,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z789,(R Z4030 u126 126),Z789,Z789⟩,(R Z1533 u126 126),Z2255,Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4110,Z1003,Z1003⟩,Z1720,Z2415⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,Z1200,Z1852,Z2630⟩,⟨⟨(R u70 Z667 70),Z3960,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u57 Z2076 57),(R u54 Z2770 54)⟩,⟨⟨Z849,(R Z4046 u126 126),Z849,Z849⟩,Z1552,Z2277,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z4066 u42 42),Z907,Z907⟩,Z1578,Z2332⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4130 u126 126),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1763,(R Z2458 u176 176)⟩,⟨⟨Z558,Z3907,Z558,Z558⟩,(R u122 Z1308 122),(R u70 Z1938 70),Z2659⟩,⟨⟨(R u71 Z714 71),(R Z3993 u42 42),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2191 u59 59) u171 171),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3280,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z4082,Z945,Z945⟩,Z1623,(R Z2376 u126 126)⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1796,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3924,Z596,Z596⟩,Z1377,(R u71 Z1991 71),Z2693⟩,⟨⟨Z755,Z4017,Z755,Z755⟩,Z1499,Z2231,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z190,Z3321,Z190,Z190⟩,⟨Z985,(R Z4098 u120 120),Z985,Z985⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z481,Z3651,Z481,Z481⟩,⟨Z1168,(R (R Z4163 u120 120) u126 126),Z1168,Z1168⟩,Z1837,Z2583⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,Z2025,(R u54 Z2754 54)⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,Z2259,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,(R Z4114 u42 42),Z1032,Z1032⟩,Z1725,Z2420⟩,⟨⟨Z519,Z3818,Z519,Z519⟩,(R u57 Z1220 57),Z1881,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3967,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1423,(R u57 Z2083 57),Z2807⟩,⟨⟨Z863,Z4050,Z863,Z863⟩,Z1559,(R Z2297 u173 173),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3268,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z4070,Z919,Z919⟩,Z1585,Z2343⟩,⟨⟨(R u1 Z376 1),Z3489,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,Z2464⟩,⟨⟨Z565,Z3911,Z565,Z565⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1949 70),Z2664⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3284,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,(R Z4086 u120 120),Z951,Z951⟩,Z1629,Z2382⟩,⟨⟨(R Z443 u42 42),Z3606,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1139 71),(R Z4151 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,(R u57 Z2499 57)⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,Z1382,(R u71 Z1999 71),(R Z2699 u120 120)⟩,⟨⟨Z763,(R Z4021 u42 42),Z763,Z763⟩,Z1508,Z2241,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3327,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z992,(R Z4102 u42 42),Z992,Z992⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z495,Z3689,Z495,Z495⟩,⟨Z1181,(R Z4167 u126 126),Z1181,Z1181⟩,Z1842,Z2604⟩,⟨⟨(R u6 Z644 6),Z3951,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2035,(R u54 Z2760 54)⟩,⟨⟨(R u1 Z808 1),Z4038,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1541,Z2264,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,(R Z4118 u42 42),Z1039,Z1039⟩,Z1733,Z2425⟩,⟨⟨Z525,Z3854,Z525,Z525⟩,(R u57 Z1229 57),Z1890,Z2647⟩,⟨⟨Z682,Z3973,Z682,Z682⟩,Z1428,(R u122 Z2157 122),Z2813⟩,⟨⟨Z873,Z4054,Z873,Z873⟩,Z1563,(R Z2302 u173 173),(R (R Z3233 u59 59) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432697 ok2432697)
