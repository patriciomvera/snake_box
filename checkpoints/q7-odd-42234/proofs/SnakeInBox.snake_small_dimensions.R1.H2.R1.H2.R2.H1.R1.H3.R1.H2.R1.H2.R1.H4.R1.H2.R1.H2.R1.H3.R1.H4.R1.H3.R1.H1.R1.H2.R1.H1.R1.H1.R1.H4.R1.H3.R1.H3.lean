import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 16644882534) (lf 57728185999399) (lf 57728185999399)) (lf 125908377247941) (lf 16040960235)) (node (node (lf 139273) (lf 1089553) (lf 139273) (lf 139273)) (lf 26941189365801) (lf 7449731143) (lf 141303419363505)) (node (node (lf 18143619768329) (lf 2064519) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558553) (lf 12765570287955625001034) (lf 141303956250817)) (node (node (lf 4362346521) (lf 125356405981236) (lf 4362346521) (lf 4362346521)) (lf 9298023808194401632412) (lf 107598382910851810972958756) (lf 3375401))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 1630405) (lf 130307900350669)) (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 16174948559) (lf 974899)) (node (node (lf 87421711769747) (lf 14362484822) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 139103053717661) (lf 3514795)) (node (node (lf 11476967587) (lf 16912924726) (lf 11476967587) (lf 11476967587)) (lf 96111964126363120197550110) (lf 108203214782563297027211302) (lf 3424565))) (node (node (node (lf 6198790635083801870468) (lf 3457387) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 129207314784459) (lf 62129856929895)) (node (node (lf 99516339626131) (lf 139271) (lf 99516339626131) (lf 99516339626131)) (lf 93089501971846011145191444) (lf 12544308438262509879316) (lf 17249018041)) (node (node (lf 10537361557) (lf 98966247473176) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 6376087631) (lf 3326223)) (node (node (lf 125906229469349) (lf 128655746220096) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744829) (lf 15638257893) (lf 3522875))) (node (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 4228259887) (lf 14027432133) (lf 132507192058063)) (node (node (lf 47830836371475) (lf 14228185172) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407855638) (lf 14430036119) (lf 1153060608667254972)) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 7181475939) (lf 3277083)) (node (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 16175145129) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 16913350762) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687883331) (lf 1941613)) (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 35737416605737) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 10330428900450345598984) (lf 11275477032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638497305) (lf 999920078253801626) (lf 141303889133760)) (node (node (lf 725166411895472272) (lf 16644472884) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356244511) (lf 130307766132901) (lf 3506473))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (lf 58827026571307) (lf 1712325) (lf 139104396091621)) (node (node (lf 1220629) (lf 15301640197) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 6107603027) (lf 13651122103079349665842)) (node (node (lf 837756402579759250) (lf 15302008932) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 1826911) (lf 3326217)) (node (node (lf 55528088969251) (lf 119859250413626) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 130857454854310) (lf 3359031))) (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 7315365933) (lf 1053962173398212802) (lf 62129856897103)) (node (node (lf 117110136316053) (lf 10201653272) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025196665124454420) (lf 14832804037) (lf 2072795)) (node (node (lf 12684894365) (lf 116558433779736) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 122610245099727) (lf 3326229)) (node (node (lf 8412526037914533249156) (lf 117661971955796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602264933595545776) (lf 132506789404841) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 14630838362) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 14430150809) (lf 1720445434319323198)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 6913024067) (lf 3211553)) (node (node (lf 100617059377319) (lf 126458467762266) (lf 100617059377319) (lf 100617059377319)) (lf 55531042021443) (lf 61030211084363) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 13893165251) (lf 59930565189709)) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 10805780629) (lf 12215001142) (lf 10805780629) (lf 10805780629)) (lf 101717107974313) (lf 6241869853) (lf 3219847)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (lf 4362592311) (lf 127558718357668) (lf 3309867))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 1663051) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 15704342533) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 5839151171) (lf 1675403389523623988)) (node (node (lf 2214830107) (lf 15704662122) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 6376087583) (lf 3260685)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 1908841) (lf 3506487))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (lf 15906250925) (lf 5436448837) (lf 7449960551)) (node (node (lf 7822230220957885309060) (lf 12080701492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973625493) (lf 120960574849172) (lf 1794235)) (node (node (lf 14832607389) (lf 126454038577176) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 122609909481630) (lf 3375385)) (node (node (lf 30239321546787) (lf 128657088397396) (lf 30239321546787) (lf 30239321546787)) (lf 9445602263833815416992) (lf 136905372803301) (lf 3473729))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 5436465227) (lf 62129454063665)) (node (node (lf 100615985488019) (lf 15436144742) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 2040021) (lf 2105473)) (node (node (lf 14966579351) (lf 16644374568) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 1876069) (lf 3457315)) (node (node (lf 127005875298467) (lf 16913219674) (lf 127005875298467) (lf 127005875298467)) (lf 13758931139) (lf 61030076801099) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 127008023044291) (lf 13429734148748914294828)) (node (node (lf 1812127763) (lf 12885426181) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 7583965263) (lf 958547)) (node (node (lf 50031738740763) (lf 12886089792) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 6241820701) (lf 3350935)) (node (node (lf 3422904355) (lf 126456051843126) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 57731273252903) (lf 3211569))) (node (node (node (lf 1630343) (lf 3211625) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 12175256455500821782594) (lf 9298240007368016167084)) (node (node (lf 83417800140907063963435012) (lf 2031621) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339638579221) (lf 1744981) (lf 7986798679)) (node (node (lf 6241394717) (lf 2031761) (lf 6241394717) (lf 6241394717)) (lf 9150449853405299277976) (lf 778319) (lf 3211535)) (node (node (lf 125905424130211) (lf 117660629778496) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241696) (lf 62129454227497) (lf 3391803))) (node (node (node (lf 1679517) (lf 3391859) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 7315628109) (lf 7449960495)) (node (node (lf 47830433718291) (lf 12483354682) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 12618104419007622332438) (lf 17249050813)) (node (node (lf 6375612447) (lf 16912678936) (lf 6375612447) (lf 6375612447)) (lf 35738222026797) (lf 12987084340327048937504) (lf 3490073)) (node (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (lf 6644342851) (lf 136904835899561) (lf 3342661))) (node (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 5302214727) (lf 111225898279995991998988336)) (node (node (lf 7895918115861830975622) (lf 16107233392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 1794139) (lf 8657969217)) (node (node (lf 2214846489) (lf 105565196386356) (lf 2214846489) (lf 2214846489)) (lf 139101174472877) (lf 59930162274341) (lf 3162407)) (node (node (lf 8486322024707295297670) (lf 16644866148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377182403) (lf 13355938164705535475754) (lf 3473749))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112224777) (lf 16913317990) (lf 57727112224777) (lf 57727112224777)) (lf 1630279) (lf 131407546245291)) (node (node (lf 270353) (lf 1187973) (lf 270353) (lf 270353)) (lf 35737416622121) (lf 7449862223) (lf 141303419347177)) (node (node (lf 31338296188951) (lf 10200743953) (lf 31338296188951) (lf 31338296188951)) (lf 31339772715033) (lf 12765570287955625000986) (lf 141304157634800)) (node (node (lf 87045020344130017658339344) (lf 126455917625396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 107598678058756990325784612) (lf 3408169))) (node (node (node (lf 1122437) (lf 3539297) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 13356277897) (lf 130307900350637)) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 16174948557) (lf 811091)) (node (node (lf 102814874558611) (lf 14630469649) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 1135028616763703500) (lf 3547567)) (node (node (lf 93469629776035) (lf 105565599039546) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405495) (lf 131407277777063) (lf 3473717))) (node (node (node (lf 237585) (lf 3506539) (lf 237585) (lf 237585)) (lf 4094042157) (lf 981897982156300482) (lf 7584211051)) (node (node (lf 117108525670547) (lf 1187847) (lf 117108525670547) (lf 117108525670547)) (lf 93091568025198314593337380) (lf 12544308434414017740820) (lf 16712016057)) (node (node (lf 12684861595) (lf 100065759117336) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 6376087583) (lf 3424531)) (node (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 128108608659625) (lf 3277117))) (node (node (node (lf 647185) (lf 3342709) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14832771277) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 14362001415) (lf 47832446984211) (lf 47832446984211)) (lf 93696104703966975552176150) (lf 122060220711062) (lf 7449862207)) (node (node (lf 6375858207) (lf 116559507521576) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 6778806339) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 16644751446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 16712016041) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 16644964464) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 62129722712165)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 62125695672361) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 10330428900450345582600) (lf 12080021521) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953443865) (lf 1810525) (lf 3162371)) (node (node (lf 864779649745649808) (lf 16912908340) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362592315) (lf 130307497435301) (lf 3162411))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 1613961) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 15301910628) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 5704933443) (lf 7852564565)) (node (node (lf 981886983952629915) (lf 15435874321) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 6376087639) (lf 3178765)) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 127558852591782) (lf 3408183))) (node (node (node (lf 9887797121271134814212) (lf 3408241) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 1679437) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 11274616839) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593222676) (lf 14832803989) (lf 2072763)) (node (node (lf 14832378013) (lf 117657945423896) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 122610245099679) (lf 3162391)) (node (node (lf 8412526040113556504708) (lf 119860995244116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933595545760) (lf 16712016103) (lf 3375425))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 15906611405) (lf 1974385)) (node (node (lf 100615582834835) (lf 15301640199) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 2040023) (lf 1720445433782452286)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 6913024035) (lf 3277089)) (node (node (lf 127005338443943) (lf 128657491050586) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 61030211084331) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 15503777987) (lf 59930565189677)) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 51133398294605) (lf 3227907)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (lf 4362592303) (lf 129757741613220) (lf 3457325))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 58829979623499) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 15704563818) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 5839151123) (lf 974951)) (node (node (lf 1946378261) (lf 16107044881) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 6376054863) (lf 3293453)) (node (node (lf 55528894341157) (lf 16644522042) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260897) (lf 62129454243941) (lf 3522871))) (node (node (node (lf 1286277) (lf 3506545) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 6241787981) (lf 61030076833871)) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 1761367) (lf 138554170359994)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 6376104017) (lf 3408153)) (node (node (lf 56627600613411) (lf 131955623329876) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 16175145189) (lf 3522881))) (node (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 5436465223) (lf 111225898279995991999184976)) (node (node (lf 118208171532435) (lf 15704342535) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 1745049) (lf 1056881)) (node (node (lf 14966841503) (lf 16912810024) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 55531981545509) (lf 3522851)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 15369543875) (lf 61030076801067) (lf 3375445)))) (node (node (node (node (lf 73733) (lf 3440993) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 127008023109831) (lf 132507057873125)) (node (node (lf 3422740499) (lf 12885991488) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 7583965261) (lf 958515)) (node (node (lf 50031738707987) (lf 14227767313) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184567) (lf 139103053766869) (lf 3416479)) (node (node (lf 6644129827) (lf 128655075131446) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 108203214782563847118798918) (lf 3309873))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 12175328513094859710530) (lf 8855504637150434525356)) (node (node (lf 83418980732527781374738436) (lf 2031749) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834789) (lf 51132995624981) (lf 7986798647)) (node (node (lf 4093878293) (lf 2064401) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 778271) (lf 3244303)) (node (node (lf 125906229436579) (lf 119859653066816) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268288176160) (lf 1621353597059760168) (lf 3440955))) (node (node (node (lf 1679533) (lf 3424627) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 14027432139) (lf 7449927759)) (node (node (lf 30238650343447) (lf 12885426183) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 12618104422856248573974) (lf 16980484285)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 1585337443887480864) (lf 3522841)) (node (node (lf 30239724199971) (lf 125358687682646) (lf 30239724199971) (lf 30239724199971)) (lf 5033746499) (lf 15638241449) (lf 3162439))) (node (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 6375989323) (lf 111225898279995991730552880)) (node (node (lf 7896026205551489900678) (lf 2031623) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813353) (lf 51133398278171) (lf 141304224751857)) (node (node (lf 4362346527) (lf 116560312827956) (lf 4362346527) (lf 4362346527)) (lf 139101174472861) (lf 64328208785445) (lf 3211559)) (node (node (lf 1384489) (lf 16913301604) (lf 1384489) (lf 1384489)) (lf 14295867589) (lf 13355938164705535279146) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 131957099724906) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47834057990211) (lf 15906726091)) (node (node (lf 401425) (lf 10200743941) (lf 401425) (lf 401425)) (lf 62125695688745) (lf 100949364644900102929465414) (lf 132507057856689)) (node (node (lf 10330428900450345598996) (lf 10201735192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953542185) (lf 12765570287955624935450) (lf 141304157634752)) (node (node (lf 106113677910169) (lf 128654940913716) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 107598678076771388835266596) (lf 3424553))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 1712327) (lf 139104127639757)) (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 1080978823360118928) (lf 811059)) (node (node (lf 120407060603027) (lf 14630920282) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 995415378645057692) (lf 3383707)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 131407143297191) (lf 3506485))) (node (node (node (lf 368657) (lf 3342701) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1053955576194228418) (lf 62129856929839)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025198314593337364) (lf 102762974726246480931749908) (lf 140754200363192)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 34638576050203) (lf 6376054863) (lf 3178773)) (node (node (lf 6641602578041397330052) (lf 16644571200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 136905372803303) (lf 3309885))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 3154468903) (lf 15906513101) (lf 131407411994831)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407757334) (lf 1761493) (lf 1720445434319454302)) (node (node (lf 86441664369572614550798358) (lf 117659019165736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11658630518499585654812) (lf 6778806307) (lf 3522847)) (node (node (lf 100616656707747) (lf 16913186902) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 1925227) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 16913399920) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027664488512300269574) (lf 62129722712141)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 62126769446957) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 88520954929301) (lf 12080783412) (lf 88520954929301) (lf 88520954929301)) (lf 11511025036863824265240) (lf 6241869909) (lf 3187075)) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 129757943210180) (lf 3195179))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 1908945) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 15435874309) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 5704933395) (lf 7852564533)) (node (node (lf 981886983818403986) (lf 15436226662) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 6376087631) (lf 3195149)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 1071984270166769830) (lf 3424567))) (node (node (node (lf 1286289) (lf 3441009) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 5436448843) (lf 7584211023)) (node (node (lf 6641530511650192507012) (lf 11275395112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447589) (lf 14295802005) (lf 1925339)) (node (node (lf 12684861589) (lf 119856968712216) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 122610177982670) (lf 3211543)) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 9445602264933595480224) (lf 136904835915945) (lf 3408193))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 91277957943850287122169894) (lf 8707854109071898132676) (lf 62129856716849)) (node (node (lf 100615985504407) (lf 15301927012) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168998) (lf 1761433) (lf 14093888997944969642046)) (node (node (lf 14966579355) (lf 128654135607336) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 7181459523) (lf 3391779)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (lf 11953868503918561476612) (lf 59930565173323) (lf 3490127)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 15503843527) (lf 62129722662989)) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (lf 91882494649641645356941328) (lf 16040845519) (lf 974965)) (node (node (lf 1269787) (lf 12483436602) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 51133398294557) (lf 3260675)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 4362592287) (lf 1062977070777794724) (lf 3522861))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 58829979639883) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 16107044869) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 6107586627) (lf 974935)) (node (node (lf 6241361947) (lf 16107315312) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 778327) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 16912957498) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356162593) (lf 57731273498665) (lf 3178809))) (node (node (node (lf 1417349) (lf 3539313) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 7315529805) (lf 61030076833839)) (node (node (lf 17044108140563) (lf 12214919222) (lf 17044108140563) (lf 17044108140563)) (lf 103366442524836) (lf 12618104422856248672326) (lf 17249050861)) (node (node (lf 2214846487) (lf 131951596797976) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 1585337443887579216) (lf 3424537)) (node (node (lf 30239724216359) (lf 16644735060) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 132506789388457) (lf 3547567))) (node (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 6376005711) (lf 111225898279995991999184944)) (node (node (lf 118209782145171) (lf 15704580202) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 16711852185) (lf 8657969217)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 57731139018789) (lf 3195173)) (node (node (lf 6715398561535624495238) (lf 128658162139236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747289283) (lf 58830516477995) (lf 3391829)))) (node (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 139104396091627)) (node (node (lf 3422773267) (lf 14227767301) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 12396716465226540220432) (lf 974947)) (node (node (lf 10404224882845128286226) (lf 14228267092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 139103053766861) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 131953610063926) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309039) (lf 108203214782563847118798886) (lf 3375413))) (node (node (node (lf 9740061023700435124228) (lf 3391851) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703019) (lf 113813212455107) (lf 9298240007368015970476)) (node (node (lf 86321931657363) (lf 2064389) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 12544308438262509879364) (lf 7986667575)) (node (node (lf 6241624093) (lf 2064529) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 52232909938767) (lf 3260687)) (node (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228421268019740704) (lf 132506789404901) (lf 3473723))) (node (node (node (lf 918828892453732484) (lf 3473779) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 14832738507) (lf 7449927727)) (node (node (lf 47830836387863) (lf 12886007872) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 103367511432038389123694614) (lf 16980353213)) (node (node (lf 4228112411) (lf 100066832859176) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 1585337443753263136) (lf 3195163)) (node (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 6644359235) (lf 16712081641) (lf 3211591))) (node (node (node (lf 927837191354318982) (lf 1089543) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 7449731147) (lf 111225898279994892218925104)) (node (node (lf 1253401) (lf 2031751) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 51133398212635) (lf 141304224751809)) (node (node (lf 2214830105) (lf 117659824472116) (lf 2214830105) (lf 2214830105)) (lf 139100905971885) (lf 107598678076773038304280644) (lf 3227943)) (node (node (lf 26940786663461) (lf 128658296356966) (lf 26940786663461) (lf 26940786663461)) (lf 15369609413) (lf 13355929156955920744490) (lf 3539285))))) (node (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 16644915306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151012419) (lf 1071986469458493610)) (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (lf 62126769446959) (lf 14027448523) (lf 141303419347153)) (node (node (lf 10330428896601853558792) (lf 11274616849) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953542169) (lf 12765570287405265141786) (lf 141304157569216)) (node (node (lf 106113677893785) (lf 131953475846196) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244527) (lf 107598678076773038304034852) (lf 3457321))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (lf 32438747504683) (lf 1630345) (lf 139104127639725)) (node (node (lf 84672462880915) (lf 14630821978) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 5839167571) (lf 679987)) (node (node (lf 120409073885339) (lf 15301640209) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 1135028616763703452) (lf 3211529)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372703) (lf 130857454854342) (lf 3522869))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (lf 7315234853) (lf 1053962173398221003) (lf 7584211047)) (node (node (lf 99516339658901) (lf 10200743943) (lf 99516339658901) (lf 99516339658901)) (lf 93091568007182266614972436) (lf 12544308438262509764628) (lf 2072811)) (node (node (lf 10805813397) (lf 105563317338136) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 6376054815) (lf 3277077)) (node (node (lf 8412490009117514285188) (lf 16913006656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7121298999747529801888) (lf 16175145191) (lf 3277119))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 4228243495) (lf 14832738501) (lf 1080995317913600174)) (node (node (lf 84022336846697872777953286) (lf 14630469639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93696104730988573316399126) (lf 16711868629) (lf 1720445434319454270)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 11658630518499183001628) (lf 7181492323) (lf 3178785)) (node (node (lf 127004935774371) (lf 125358956118106) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 61030211084387) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 2064632) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12027736546106338197510) (lf 62129722712109)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 62126769446953) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 10268893333) (lf 12214255633) (lf 10268893333) (lf 10268893333)) (lf 106115288719541) (lf 6241869901) (lf 3195139)) (node (node (lf 2617548835) (lf 105565330604086) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 129757943210148) (lf 3244331))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 1044949476048404616) (lf 139104396091597)) (node (node (lf 46732801122323) (lf 15436128358) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 6107619411) (lf 7852433461)) (node (node (lf 1286173) (lf 15704342545) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 778331) (lf 3244301)) (node (node (lf 55528357437477) (lf 128655343566906) (lf 55528357437477) (lf 55528357437477)) (lf 860289795624386718) (lf 130857387475110) (lf 3473719))) (node (node (node (lf 1417361) (lf 3457393) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 5167996997) (lf 7584210991)) (node (node (lf 7822122132367603810436) (lf 12080021511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447573) (lf 121510330671253) (lf 1925307)) (node (node (lf 14832345237) (lf 125354526933016) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 122610177982622) (lf 3277079)) (node (node (lf 25841275035683) (lf 126458065109076) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933327044768) (lf 15638257833) (lf 3440961))) (node (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1695823) (lf 62129722695729)) (node (node (lf 118209782161559) (lf 15435874311) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 16711868569) (lf 1720439936224313406)) (node (node (lf 12819095703) (lf 131952670539816) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 7181459491) (lf 3424547)) (node (node (lf 127005338427555) (lf 16644784218) (lf 127005338427555) (lf 127005338427555)) (lf 11953940561512599404548) (lf 59930564976683) (lf 3211601)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 15503909063) (lf 62129722662957)) (node (node (lf 3422724115) (lf 12483338298) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 1712209) (lf 958563)) (node (node (lf 50031738724379) (lf 12885426193) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 6241820749) (lf 3326211)) (node (node (lf 3422871587) (lf 125356540198966) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 1892455) (lf 3522863))) (node (node (node (lf 1368199) (lf 3178857) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 58829979607107) (lf 9298240007368016167116)) (node (node (lf 46732801187861) (lf 16107217008) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 6107586579) (lf 974903)) (node (node (lf 2214830101) (lf 2031633) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433495704) (lf 6376054815) (lf 3162383)) (node (node (lf 99517145063587) (lf 116561118134336) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241712) (lf 62129454243881) (lf 3359035))) (node (node (node (lf 1417373) (lf 3359091) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 7315497029) (lf 7449960527)) (node (node (lf 30238247673875) (lf 12482723847) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524820) (lf 12618104422856248672278) (lf 17249050845)) (node (node (lf 4228128799) (lf 16644243480) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 1585337443887579168) (lf 3473689)) (node (node (lf 56628003282983) (lf 16913170516) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 16712016101) (lf 3178821))) (node (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 7449747535) (lf 111225344864161882050265136)) (node (node (lf 118209782210711) (lf 16107044871) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 2039961) (lf 1056833)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 64328745918501) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 131956697071716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840311491) (lf 13355938164705535475786) (lf 3424597)))) (node (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 14027382981) (lf 139104127639781)) (node (node (lf 82814444134824463330082835) (lf 14228168788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 14027448525) (lf 974931)) (node (node (lf 10404368998033204142098) (lf 14362001425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 139103053717709) (lf 3482023)) (node (node (lf 11208532131) (lf 16644489270) (lf 11208532131) (lf 11208532131)) (lf 4228309023) (lf 108203214755541699262988326) (lf 3391797))) (node (node (node (lf 11342651529) (lf 3441003) (lf 11342651529) (lf 11342651529)) (lf 7315234859) (lf 120410282221763) (lf 1957999)) (node (node (lf 99516071190675) (lf 2064517) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 12544200348022960848916) (lf 17249018089)) (node (node (lf 85837127663781805736280084) (lf 92369177608216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399003) (lf 6376087639) (lf 3293455)) (node (node (lf 125905692598437) (lf 126456722931776) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228420168508112928) (lf 136904835916005) (lf 3506491))) (node (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (lf 3288719399) (lf 15906480331) (lf 132507192090855)) (node (node (lf 47832447000599) (lf 14227767303) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855654) (lf 14967038103) (lf 141304224653501)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 6913040483) (lf 3244315)) (node (node (lf 56628540137507) (lf 128657222615126) (lf 56628540137507) (lf 56628540137507)) (lf 6644392003) (lf 136905372803241) (lf 3342663))) (node (node (node (lf 1187857) (lf 1187845) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 6375989319) (lf 141303419363565)) (node (node (lf 18143619768341) (lf 2064391) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 50033349713947) (lf 141304224686273)) (node (node (lf 4362346525) (lf 119858847760436) (lf 4362346525) (lf 4362346525)) (lf 139100905971869) (lf 107598678076773038304280612) (lf 3309863)) (node (node (lf 22542605918217) (lf 131956831289446) (lf 22542605918217) (lf 22542605918217)) (lf 15369674949) (lf 13355938164155175485482) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc03686fb0d261a3c2e28668963724f41b8891516330ab43544b17924a1b2449e441d90b206944988561011a022420e892d1272173410f822503da0cac488890d0d5a0a942758921162e129c4134b178d7a1aa2387c86b0e1d2c560bf87398e7201a22bac0df05c5107649885610aea24d4305841d0d562c4e49c882789e2247220ec5b3104e06942be893907ce165c047808d011201bc03688c509d6178c10f8225085e0c7c20e4575834a2c4c2ba8b150d8224e258ac08d0112089435f89389627023404486ad127224342ef8b11865608922bac7f5011e02342ba8b110c121a4c2ef8938816302c41624575834a023404485b10aea089449c832b09e213ac27b890d123a24844828aad816a2ab2588c827034a24c42b0857d07ce165c047808d011201bc03688c50bc2087c217822512720c7c275841d83f2005420e4b0f8e56012a586c4a7161702d42604b0989aa130c583c40307ce10ba513c70d144d2c163498934960702d41624b01845a08c42818501022e046c21b8433144929ae34e869503622bf4535857e95ff1bd41c586ea95fb1a8434a80b503620c2416347e190d21f8257dc1ed044529e61bd8a7888c31194230858c83df198c0f785a895d3106c5744af98cc61a4257bc6f312692bd63648af38a5e27ba578c16702de0f32577c37705ad2bb620a85a695d70a741e44ae98cc2169a573c52b0aad2b5620185ae95a7073416f4ac7872e2b3255dc1cd0b512ae6392886f0ddd2a5e0e682f0951b0bdc36247fb8ff622e2540c53514c1298e438882494c31adc528c3910dd1293e52c84d49123219c40147fb841613dc44247c7945a13523cfc8710ffd1e1e52288248417082c45c43a180d20e8439e88470f8d1d5e0e085d50b1d1d063a588690ecd11de23a84768e430c8c540471986d20b522c3c0690e321d02105ca9701be2244069820b05ee040c2c38ad301a62a5c06f889104160bdc081858715aa226407e8aab074e0e9443f88bd06ee2ae416b81470311161e3908aab148e29840e682f7061622240f688ad0d720e0c37885870d2e22f437d88b50c8e14d4566886f10ea1c9438e84f10f96205c419889d0ab61674355867111520eec1aa8a648b0f0e0c3788acd10de1c9427887f30b0d1c86446830714c1082e0698a9701be22445468a631132082c4468a5106362b4444a82a7003e007416387a50e421fec527420b952e037c44880d3151a298c44c831b0036007456888950416042c0bb8a85074a2ae445e420b803e00743a987570e361c7c3cf8787041622341538aba94c7060400e801b02161d5c38f878704162234563835714c52a3644886c1151a006c00e810b0ea21c9443782ef0de20e0c5664ac3958612fa572c7f510da2062571c6b30cb61b92570c6b30dd12b7e315805c8f0b219c3c24add94ce209256dc3ff0b192b6631786928c6318bc3184ad78c8e157c2cd4ad3911a0c245694587955e22722c0c5810d2e161a56ac2f706162b4e54e888895a30e8c1774acf83da16a2105ca47062a073410586c4959b14d435a86e89597105c2d34ac994ce205a563c01f003a006c08582c1157e1d4a562c27900f92b0e3fb855d0e3a206a2a0c5410cae1bba560cabf0f9911de23b86e48417007c00d85b10bc6082a55fc86d0f3d2af643688268c6318c402e475990421d622d0c6510b41131e37484830dcd12fe25f8699098d1d76435875c949f2abc5274abb94a20b1a55cc31b0dfa1b1443f801906ee291c16a83d1033e085412782a10ba2071a21ec3f9087a0f9255bc4d509021b9255ac72510de1ba2559c31f05dd2ac616985928417082c4444aaf80420074556c4a709852aae18a82ee95531c7c3c34aa78d521e744388856954b18d402e4aa386360bba550c5cd153f0cc43624a9d8bc61b1254dc41909c52a662df85a6952f13ac4504a9594ce1e72549c31f152307b41784a4b804200745254a8f864e1b12546c18114c3298444c4a8b8c4e1e72544c71b10612a1e29786e8950b0c3c1774a838a96138a540c29d07a129fe31f85a894fb0c7c17847a78e461e9a53dc331053a088a53cc37900b929de18882f094eb1c843fd4a73905621443fc4a71858e29be3fd88210f4929b643687f494d728cc3d14a6983820872533c87110dd29960e082d494c7225436588bc94c31bf445e477d90ca1df252fc6fd05970c6c36242c185821a6c16547b78e4a1eda52ec40b09aa120c2cd4a5b8dde2966401886710e9295e1938a558e021b12529c4170b5529463578a4f89e2227229ec6b9095e14f420584d4949b100c2d54a4b8952130a524c37707a1291e18a82f0948b21c44174a438abe15fa520c25d046528fe2c8858f08d218b402e4a39892628e251ec5610c1617e251dc871107528e613e807c946f15842ff41df81ca038c0ef47af8f5e20d6428883483bf077c0f08a1d943a000a51ac0a9098128ce38f882a9463037c1704a2f83b20b7a516ca2d0ffd1c4638880af0e1e000a516c7250fe5288e00181b314451ce639c8a2b80961cb6388872c945319042ce4a278e16000a512c0031447012c38588690e552886434870a8c4f21c43d446258c4e189402e4a1f8d6e0e5c3734a1d80d21c3c435873894371ce40344a1983da16aa50bc1b705b128560e085909427032c064805d120a24441808918942327e450085b31415) (q (ReplayFast.packedGroup 6 0x2e7e290851f00b92e76299855b08e613525cdc17307592e6616c82d5029a033a5cbc3a701da0bba5cac0290b212e4e17f8b91855a0e1416f4b8f8bbe0b4a42cc8590d512e360dc858e958b00dc5624b8b854e0a944c64b898d5e1ab44e64b8791fa01f25c2c16f09c52e0e2af856113f92c6635e8a8796322a1c3ff4b81886a10cc11787388e6f21a439b4b7f89e227ba3c3c59b0f0e15f25bec6a9150e13523a7c06901ce1cf4423874e96f70a9c1614a73897a29cc2c14b6f8d722dba5bcc7af05bd2dde30b857e96eb0a945184b73851e19f23fbc8670fed20a643388288eab219c3aa47b38faa1eca5b8c32f078d2dbe26a859b164b20d4402461d811e023431f86510d1e187449847d1909e1f423e9c08d01160e0c59287d3079d2c96046808b16492db62d986b315ae2c743744b6b963a1b92427c851109d2da6314808f011a1bec2e8869296cf07042e1859096cb0e2c3734b638c162d7a5b0c0df06021ffc1c88b0705c12926046808b064e29225afc5610afd2d7617081df05bd1cee39d806896b716f42c64b599592155a40fc821103d2d5e305857e96ab06942bf4b5383021ffc5a7855696671af417b833316660b825a8c31b079d2d3e3cf88169443000c5108766969b191c3724b4b8ce621be437887110912d2632085670b352d1e15282c294c71ab40d88a428f53298c3d44b45811e023437d85c50d212d0e0c08556968302d41634b3d83b21672544c1d90d5216745448858966b1bd41c88a61165f0b7c595c8750f5b219c3d64b1d90ea2c5e433883296271b1c4984b09872e1bba583c80710421ec2543c80110da21623e3c7c700a11ffe35e87fe95031abc58647ff81be135a392c7f30d7a037c39287ff09ad200e40182c4905f0a3c33a471f894e12f238ec21f1262158438f871d0bba20ba415c08d01120c7c57d48038f3e1e7238fc5b10e3b13c448e89310d6a14d438e871f126a2bdc395c6430dc91c7e29a86b509e22474253821f1262158404780890e56200c3f987f90e4a1c7c3ff882b09aa2c1c2c2480389e22474028850d162d1c76253808f011221bc43a87250e3a1fcc4018b089427100c217483b8dee2a02417c9350c1615fc412872510de2caa3e9c31b12211cae39587238df624f2026c04d0997241427b8938809b013449e42d386561b12028c4a70981013605484cb0e460134364805112490b3e0f885aa80a301fc046808f10fe230c498821f0a5e1b2c48a8b130ac21aac254850d09821fcc3fc87250e3e202c41d882b160215fc2fc85b10c7e1a42026c723059e15c4028804f009a18ec1694723926202a436586c9122a2494461887f00fe14bc39189350c862c4c35584a90a1a13043f98725101620ec5808a3c899724c4305893d126a132c391c6fb12711c6e36586c9122a2494361c38b150d132e1678609127a014402682d38dc21b242658524859f24e45908931127a0b3c304860b16390b3e07e8355127a134c036806b118a0144027888305a61ab4355890d123a0b3c062837106ee03e448a891903020eb437b838b05de2b3450986c190f60ee435fc7230fa50b4e49e80fd043e24c42b0808d0112013444186c30df61b0435f871b126a21bc39288250afe16e448484f1044a0b4c06846c3843e24c42b08b2f0b6215fc4128725105e1b0a595c93515ee1ad459a46c38d8616c403688c5009a220c2788b2b0bc617742e580cf121224d44968011014219042ce81f703b20bc44884b2f809a220c5974b318ca2166a597c4f101a20b3c362471b8de21bec49a870b8c861ad420ec5350dc9087e4988561034a107438d8753106224e45938b2f043e2cc448481b1121a2cf438582d4967b15840d28b31121206c44868b3d167f13dc4824b3d9232242459e80a909d62484036806b06162cec06980df12220eb41774b3d834a0b6210fcb2f12322c9c49c841d0e361eac17b821f121a0c541968911120a2cf448a8385055a0b8406f8b20967b24e420e871b0f562c9c5978919043e24341968905062a244417b8753034a2ce449080df167602a438582da967706040824b3989d624e210fc6c305ee069404680890362242418f821f122207341528b3787220b7a597c939165e0cc4193890903622432597c931083a1c6c49c8b2710e62cbc36286f1166a1c0449a4b358c861b9429a8b20965f24c40d28561083a1c6c4188939164e2cc448481b1121a023404586bf165e0f42599c0df12092cc60468089043608940e685b10bbe173449a8a2912592cbe1bb893c965b0c5416a4b2b89d6172c49086b912592ca60468089063e0892593c9390d6a2c82592c383072e0f341b58914964719442ce4b1b861e0f423fac2df03fa0eda20ec41d12711c3625584ad144915ee2b0861107d615f220ec41d121206c448688590fea06942bd870d16362c86275892096372c6c4134b1f8b8a1bec3624b1d963a24d258dc6ab094e130c582c0a905b11c3618a891109e213ac48e8921094e1c32395c08f011a18243058b048e1b1af449885610d56130c0548b1b05b51c2e1b8893c8af7107448481b1121a06a40d788590fea06944988561118621fc03f804d110615ec275892109e213dc48e890507d60fa42538b1f09821464025872b0e1a1c2c0018091019e0b6418a89110d7a0ac43544b1f918621fc03f80ad0166289258ec08f011a) (ReplayFast.packedGroup 6 0xfac25e4bf592fe14ac4be4bf3939614ac4e44a6f9762275445c897111f627e44f789b3141e278c4c4850d09521ad41538bf114de21d443988790fee1db43dc881f17ea0142537c9b30d6a2fc44e282a70a1a06c449b88fb127222ec45c88ed17e60bdc18c8957016a0b1c537805097f3231c481847712992fde1ae8a2497eb158c2b285030aae025409980b5144e04643b3818297e71ad45f882a7095214340d886e90dca0e6c1cc8bc5061211dc40d88190fee22443b687b9098213542b185650a0602542408a1c88ef12a428685550aae11dc398876b030604c409b850309821fdc4074bc58dd22fcc40d88190f421ee45e28b7a97e71ba41cc839b054e15542ab847702ee286c1e587d506aa29e45bd844b0f3a1e543b285010ac6158421d4bf18716219454a86e897df1d7450d4bed895e135a5e2c33f0a0521961ab8864976314bc29a89d8972b0ab416f48c991aa2322591c8b911f624dc50589570aae15540be817915af126c24c87389203032c1ba82d691fb037c26d48f982d6022a47ac4010b2523c613b827b034523b64cf88b3136523a62e385a6891b124424683e491cb2514459894291c3159c3598b2291bb0e2c1cb898e91b325b44a989c103020c2c1dc48d58dd222cc5d848d191662674395899a919b19042fb404d809a24a2464c9a314c22632462c5610af922de0138b9491671adc1cb86e88aa301dc2a8454f804e009416c454d8a9e01e42a6417182e203e2457c5b913f1220e441895d060224fa441c30b05fe250a438c94d01be2652436c039006e16ba435c5b312d521a616c82d710cf094c0e34865854e0c140d882c290c70e1417f83b690c3060418583be90bf06bc521471b8dee1c6a42ec5b315ad168635985a0802f22dc00b485b9146217242cc89f10b5215e44d885890a3224c42b4847917e2142410c8bb108d205645988209023223c40a480d910e2042405c8af1019201e455880a8fdb222c40347e9912e1fb23e4c8a70fd101f644187c88067008c01940418046010201dc081007500f6040803c807700ac01d403d805600f2007c00f00f90036006807c8017002c03e401791f2005a42ec8e5002d216e470801690b3237400b485791aa005a428c901002d211e47e8016904323d400b481591a2005a408c8c9002d20364788016901723b400b4807919a005a3f6c8d9002d1fa647480168f93231400b407380e6005a038c071002d00e601c8016806f00dc00b40338066005a03ac075002d00d601a801680971f2402540038f92000a394c7c90e511d263e4874880d3205403447e7902a1fa2398c8470e611c5e42387168e2b211c38a47e3908e1f9a389c8650e251dde43287768fab21ac3f1478d90d61e323bac86b0ee91e2e434878a8ef321a43bc474b90d21d2a3b6c8670ed91cf6433873c813f219c04f47c190da216239fc86d0e7d1ee6436880c8f2f21b43dc476590e21d923cac871101509b63ea826c84971f5412547358faa1cd20b2c7d502c91e4e3ea87c08eb71f543ad44859042121209fc821027d1dce41088108ee32084403474390a21d0a0cec85103391ac643186b08d532184354476f90be1aa23b6c85b0d511d9642b86a88ec7217435444858fda1212136c79704d9092e3ca824a8e871e4c125419d8ee2067239fc76d03391cf63b7819c8e6b1dcc0ce41658eca059209fc763027d027e3a1809e80d31cfc03447318e7a01a2025c73500951cbe397804a8e2f1cc402540038e2e000a38ac71500051c4e389800296bb1aec5ae4b618d7a2d8259ac6b7166929ce3558a728f0f157c3c34a5d8d7229720efc02d03bd2b5e3598ad68b43159c2d04bbd8b662ef25d0c03917412e5e2ec8a9e94c70c645cb4a498b6a298a2bdc6ab0af50a4e0428292852b021414a41838106060a05dc01d01750a460428290836b007c0da40e7805a039a0f1c02f03c51036018840c881f00c420743ef80420fba1f6c02107d900ee00d803a893b021c24e403d803600f205cc01d01711c66193871894830c8c5e2482b8dfa2922252c5cd1055023e04784a4819b009406640cf804a033a150c08d05410a7e046829e808300cc0204189847a2902045c08b031128e601c8a3881f300d407c40fb806a03ea0fac03703e9034601280d085470234151418b8116062a0fcc03703f107de01b81f68397009c0e541c7804e071a0e4c0270391071601381c497d7060418383b897d321bc3734be7830e0f425f2c68b09121a4a5f1c3830dcd2b26564855a908321444204a4d839a29323d0c8670f4120f6436883c97c30ff42ca47378e6e01a25efc26b04d20b7a5eec53b0dd11cce02588150e652f6e29f8bd9895e13525ebc55f13991c3e38780028e5b0a44025872d0f312f5635387fe97a7182c4e84bd1807e044a5e7c63f0806169a5e6c86f0ce92f2e06f8948979329643ff40a5802202941a986cf046d2f1e32886e4978b070438c4bc38bb21b125e0cbbb0d892efe25789ca95bf0ff42c64639839a034c179462d8c5a2b7a31bc63700b618e23edc8690fb52ef62af86b30c8e16725ddc6fd13ad2ee60f682ec976f16e44174bb5855a0e5c1a54bb3943e1b9c5d8c38b131d2ebe35b86b513252eb64c686bd134d2eae35a89dc975307c417a4ba780b2015c31d4ba58a8e1ba25d1cb4b143d20ce419886710ea1b9a5d0c3ab1471))) (q (q (ReplayFast.packedGroup 6 0xfe46094c1b8c52163260cc78b144e15b411a43f98d46303c2b3856d0ade280443a88910f5a0a9c26a84d701a6306c2e08403140216ac0e683f9059e267c17d82de87f3100c50085ab0b4e09ec36388fb11723064333846f091e0fe441080911809306e20186c7126e23ec45c838307360e5c1cc899f175217042d585a703e63064333846f091e1cec389809110420fe61fc83e4983318a456d4c15854e30543e084af13dd30564398c138dca303c39586511416280431485bd15b5040619d8101182613c44fc4c13867604042788a0f13c626245d88c13182a27ba60bc39b07321ce260ac971097206c445c8481854e12bc3e088730dd20e2c3b787730ee21d943ce881709022df2609c561181f1b1c50344818902135a5ffc0ff0aad1d1e45986e50e56264c32889e106362ffc4ee40bb81761c543a34c0391661b9439589950ca227b418d89e917ff17143624343835e0d64144822d06852fde08d8a2497df1b1c4b64a8d8e1e1d34073448182c204c401883990dca120439887370e8e1dac5f785030aae045c5464bef854e14442878b0f06ba0b245bd8093061202ea546c33f03060c245bd4a6f8d8e2702098c0870106156a080c101070604c2525c9db0a56279a492c925001e002c00687c88e83207c26a845188a21552336c3ef00061f62228c3dd08e6130425e80af08a219b2098cbb102621d04374887510e621e43fb8891103e27bc4fc89e3095e135426b89d50f72292c28684c10a0212f42aa8557026e024c1ed844f010e00c45fb8aa312b6083615387c082632ec44d2889511ae26ac4bb89a9134e14343748131095221d453687b911221c7c02885030a020fa405b80af04191d065d88741139a272c4e4897b13ae1ba425782a710ea2a343b6474197621d044ed896513b225f437481b10952300c4394741894e1d044f3897f13e21ba4153887517fe1db23a0c4a714de22a447589810a1a0a9c374887510e61fdc448876d0f7212f402884d507ba140422780af0e8129be2538a6f12b62234467890b0dd2143443a887310f21fdc44887b9103e12f402884d509ae14042ab83eb07d204dc0498bf694df1ba415384a710ea21cc3fb88910eda1ee452584d50a1a140423c8c0c8203040453741578f2a28ec58085f882032ec408089a5112a235c48989ab12ee26a44d3850d09521ad40988a6d0f7212f402885030a020fa405b80af041a1dc43cf8879102e1ba4372855702ae11f41358bef0239083626a84d71546056c3e0811d05521c4c3af4131934a1ad44d484a90a1a244c46b8801103221cc26a84d70aaa155c37486e508e6055413585870e621f7c3f887610262140c40787f7097a08341f58647093904c60aa809902620472106c9a5135212a428684bd07d2103a080c1011816303c608820d0d6a25f2608c6b51391303e35a89d898171ad44ed420d975e1a7c35a89650d6614345d5820d0ffa1e9c57e8bfd89ee252a106c4c1016a08344a543438c261d0a106c5cb06421b12080cbb1020225ec4ad8981111a233c485897f12fa1434254820d14da1ee425e85030a020fac1f48119022e046c5fb84d50ee221e437486e507320d0c23e8a1b0f8215943874bf7957a11e455187c105661c4c60387e50e5e16d421d861310bd2a8e2af8565180d08364bd897d0952200443984d70dd222cc069838b12ea2a8c4bc4101854e2ec408089cd12c627244eb8bf1136e272c257820d0f822a362b085738d8e2742106c9cb095e200443984d71166034c551899082030a9c5d88573115225a4475892713b6279c28684af020229b43dc87c1097a0144281850107b202d40578119089e083426a874188f219b61f787d70fb6289c2b5840e841b1dc43cf8879102e1ba41cc838b08ed0406257850d124e23ac3c18801103221cc26b85570dd222cc069817702aa0e641c58997137a11dc18d83cf0612040436282f304fe16c40e6820c8ae70a9c5d8866d09521d044838889119614345fb8a6d0f8212f42af857312d62ff42e58a8c97ef2594254880110e6135c37488b301a60e2c4ae8aa312c12f1645987e38f8221ca3a0cbb1178a12a4153850d0fc6200440c84d509ae15542ab84730ff605545fb82fb060a0c243a08503101e1fdc606876c8e83055408b811b03061d040734bf7810e11cc01881b10952302c2b18565181a1fcc3fe87950f4e140c2808b7b022e046c2268bf6981b15942b1855f006201440578c049817021c0d884a9054e1db43b786a9101e29d43d385030a0201444328b7b022e113405a835d0306302638b876a8fc7143425482a714da2afc3dc87c1149612f402888650a0614042af85630aca15841f580b7016a02bc08c8c0709aa1e7c40b85550aae11c40c1843b0fc61daa603c03108f2301620780030fbd2f160d884a911462794490891f11c62fc428689b91806206443988b30dd2264c1cd8399063611dc1848bc49807238c48f88a1054e1f045fe855f05ee27742e586c48cdb2ec44b389f113b219b41848c0189ee25325ffc561114f1b1c4f5466d97e226ec25381b1124a229c49188e7114a2ff43c18801103221cc26a84d711661ba437280d3132a0e6c1cc84810636161c36282f30fe216c40e6820704fe0f3c1e4817714f2156c225866d09392ff61538a6d157e1f041638b7b0ac6159405b80af06ba289c5878bfb8a2e) (ReplayFast.packedGroup 6 0x6c105810699230ffc2ca4c8f8f4a1d640834c8d8966026426b4c8b83062e72644c0b70591321e1538c5b058a02bc08f4ab7895a02bc26045458a8a2ada2b9c545149e2b8a080c1010ae61b244c54c858ac22612641c9870c8e260a63cc9850c86261a5e4c5c715952aa62b285630e1d18e629a8c5e8ae70a9c2b98c7912e631f44ac83090c72271c1c58c608e87310c58584ab095a1c3a31cc0b5054e0c245078639058a1e745338c83072e268416584eb0b9617744f28a03141a14d45a646398c7206c44fd8aa90e86268427589e50a6a129c5e48acc95530e5c3a189a08c730c2405a82a7058e1e943ac879d14ce1e8c55483550c72320e5668c8189d6279231cc383072e268418d82cb07920f2c2d8827f02ee081c31c810498ff1c4c0ad875f023d31f627b8a0e98f713bc4f24c798d920402630c35718c131de3b288250afd31d663981f109c6152462a4c7383e2106c62a420f81020214107426984c609a41034c71920a13bc4904c6f8c8e26fa636c9f70c8627d2635c9c10c86270a634c56113bd306645184ef110d12ee28b84bb161e30643b64c6786ba06b45bd4c658cea19cc1428ad698c712ac2b6876c98c302d45f58ac10589317e25384d698bb129c3b64c5b854e0d7c62cc0b7058915ce080857318af1b24507416b82d60f3262ac00f001600da11ac75d0f1a08d41a78095023d314e2de858e98a3185424d86728b0306c42c0457382021b242b94c4f941a191c501457389e2275a080c1010ae613ac4c44c4d83b22cd2625c5c10b21312632f85a69883190c50f4c2b8f2621ea2b9cc2b020215cc6204c438a32145c51545738ae6275c4f88a0f0a5e310c3748a711805310e28684a910ea1fdc5858c0389de25622b9cc490ae614bc27589ee91db069c0d6870c8ae71ba41c5857313de26ec60188a68ae71ba41c58383067615cc4ea88ed138a29c44ab8bf981de0c6417745738dca1ba41c5839907360a9c2b984a90a1a29c42778bf90d8e206c40c89530eda1ee42f8850094e3143425482a7061202d458587f30ffa1e543d38503067e0b123b5c0b514e22c2a2b9c6e50dd20e2c45989b713220b2c2b985e50ca2310c3b54c4990e61ee443a82a709d6275445c88fb126e27bc254850d0a5e1db4623c5030a02045c140c11b0232303c125c3df10e61ee443d8b010ade10cc21a85ed0e1e289c5878a1b06ba06b4140824a988b12ac2568a26944328840c14c438b8a273a620c97312e2259c29789630a1a12a45f788cb1112241c1538c2312d6310443a88730eda1e5c3dc8c390ade2c042818501022e046c08c8433086a1c4c397873b06ba0e641a44c418e561ba4459896f071625742e282cb12c130fe25b8712925724ac4778738987b139c27489569877073c39b4c398ada30d625a87c09863075c0e98a1c985713940804c158b22163412a81c4951b03bc17747db8fb61f5a45bc28f10c11f860ec88e088a312dc25a8119143911363b685010a06308c2b4844d08e2045c21d87e1161d0fe600e801f058d04065d881010ae20fe422889d713e2262c47f88bd13ca143415387410dd222cc1c589a1138e283c3a1c5d705951d06253887510f21fdc44887410ed911463a189e30e8626245d88743116e1b1c4f782a70ae212bc2288a8d1846281a546c33b0dd21b941c5863f140e1cac50088ed138a282c314868b0b52163c14d81f10389236640f8554916f26244f782a70ae212bc22888b71846303a228c4af10ea21e43fb88910eda207c26a84d700621fec4ea850d08a122de37286c7140216f43faca0b0c86281a3b5c9d10e56274a3a3c7bb101e2c041a4474397621fd44e489651142247c47189d912fa12a4153850d0bae1b1c4ef874710ea21cc43b88790fee1db43dc881f098212f42b6856f160214042818557016e02d405783e70e2a289c21985ed023216443b58b0f034a060c1ae82890e851d1e3748747071626e23fac5711762175c36387f5130a25ec4bf84a70a1a22dc43a887310f21fdc44887b9103e130425e84d509ae1404281855701260f54219811701fe0fbc05c87490fb122de37488b3071625d416589788feb1b1c5d888b7054e272c4b389eb094e1b1417b87f5129a02d446c88750fee1e8426182c711cb0f9c0d2859091b31ba4601838b13751fd617b82a706760c8419989951376232446e835710ea21ec3d087ad0d7e1fd45bd48b7854e1b1c5d884af116e308c4b68c2b13360b2c4e084f707160d5c5668c2d11b122de2578bb1067613dc45b88010ee229b443c86e911660e2c60a82cb11ca30d44c848b78ae230c436282f7095e0a9c26a84d70062100c3fd8a990b5618fc13d86e510ea21ec3fb87a10eda1afc1ee88b703ea0b741658c1507160d5c1dc8b7b058a2fac0bd819301262a3260ac947186a26da45bc27b006222dc00a818d033e30542c7870f0c3e18a43ee866708de103a618c4af115a30e45278031054e273c2868c3118731ba4459838b13320b2c4df4c3794b21b9261ac0b5186714342604c3190ea21e43fb876d103e11421fcc4f107f130be5668beb185b1afc43d4c2b91660e5c17d81d916562e52614c28f060a0eda613c39705c130965e488b29847159c3288c218f82307e43986e4983b1ffc4ce4c158122038c06c803703e2250a609c6c714090fe60808a0f1312278c4b88bb1182a)) (q (ReplayFast.packedGroup 6 0x1ffc2578cc98d921f22663c6f70a6a23225afc1b316bd3316311862100b9330e06482d6998310242058a1c997f0df41bf805c99771ecc3544cb984ca06541194cb78382163a657c6f515fe21bc5db43ed889e0fb2609cc130af932a62b282a90ed9288e0d58a2299330c541764163806228ac23f81631435323e170826705c5322e3808c989453159c5144c89801a003c01a4c87853607120d3c3e7034d1a3e254850287f30a6c347413f822e04fa00dc01d00361fec1fc8c8f110931ee3ad880898c31e542804c4794ea1dba581c30716052d8e2dc81b116c530a605484c2982728cc3b14c09810e021433d4c0587322ffe32786e6954b18cc55245f586a217d42834bf18d9227625f7c031005a13625c3c5670f8129c628385010236045c2898a248c2b0a9c1af8c888b030fac30a858094df1b244f64a218c86303a47bc59b0d46135245fc8910fee317c07f8050911321d443c87f71122207c0288bff18bd0406032810113161c4437e86fb130e222445ac52f11331b244bf488992f20e2c374887b0d7e256c147875d09ee25023aec30b03020ef2388c065131119360ec8b948ab3185c33a41d38ad6074c2ce44c7871632a225dc5c115b511de3648bb0846b12a425e41a7815213420afc4b109a902c60438ad680cb019408080b112e61bf44b0838b0e22258c0af853512ca066c277893e83370c1c630415f8dfa25841ab838b1196222448382a70dd221cc3cb87b90692057c4b384a90a1a2c045f7415f92c20e2c374887b0d7e32f449f82a706ae21cc3cb8349069621d4465888909f2057c277896482bf22443d08357054e129c26a8c8d18be1db41ee815b03361c3c389874d0ebe039c17c8c8681630194080871102be275c05889c707160c1463089590eba0c141c58c6112b20d5c45e893b11fe0a9c5f886e910ea21cc43d87a10f2e1afc6338c5b16f60b141a58349076e069c04a828309761d0463d40b1846a02c4140c4f712b1092e25384d4816321d43d087f7117a24ec47f82a7061202d405882c7034a06c42ac89fb07ce175c2c84235846a14d464042358e02283437488b30dca0e0c4d082810c7e191c501893d117e172c2d385a9082610540f881f3108e315407882ee82bf0a9c37e86fb0d9222d4125838b06ae0c1414783b70f9e1f343e587a10f2e299c1628b7b18ce0d2c37486e7098e04cc0d3815f0a5e193c32188e7124608d450d424b854e26dc4dd8899122e236c29784a90a1a11dc43a88730eda1ee43b485010a06046c08c824b14dd11de286852f11b6245c15386e90dca1cac1cd839914e2193450d87d508ed22d615389d313da23dc45a89331386288429784a90a1a0e2c1ab88730f2e1ee41a48b0118252c8e3ca881695e70d5c6144a2193da1b0c4e147eb87161ba23aec53518f51c462788064889b1b34504428186361bf44d040678c361632032ccb90202019c4b88a0f05020bdc17d83050612267c4e286ff15ea282c4ea893711f622e44b88877109e21cc3dc82a700ca28042db86470d9227bc254850d0f82308c2808503089a15ac2b4811b00920a2c001867b0fd6126421d406593aa24dc47d88b912e221cc3dc82a700ca27bc254850d188e1f02032c59712ae271427c871113c6275443a87f700ca146405b80508e2324e45108b87151901964ea893711f622e44b88879103e21cc3cb887511221e8415389e3094e135462f87c107ba01943ae8ca115e60d740d6834f059208ac3884af3988602aa140c0671972275449b88fb1172283c4b888730f7221d43d082a718b6315c57989ef095214343e085010502140a510c0ef063224e445d8a8d09c6298c17883a518e5156625f84c30a2e23b2033ccb71972315c0338a0e889b21e440f88730f7221d43e087690a0611342b5856902360464510855882ab16f4314858e80cf019c0aa47698a2232ea240ca070ac227e20aac4f312ad01963b487dd081e21e440f88751122019464540ab8aae15540aa818309363022033c9ef12e221ec35f8101197a271437f806714020a9c43a87a1061202c46338a0b0c8e139450585b7126e23ec45c8877109e21d4448887313c612bc26b87c101b203742b585690902289c1428b0f093619ea033ca0b12e227bc2cb80ab09ca282c43a87a10612319c05888fb117222443c28873054e278c25784d70f82135406c80dd07ba12040338285180a069c0e782068903282c18480fd126e23ec45c8879103e21d43d08b2315ae143c2ad8b0f01fe32bc51340ab8b2e0c244f788fb117212e443c881f10ea22443d08873054e16c445783ff09ca16342c889e30c3e06942578a0709020b1c26b84d5187215bc05580ff173a301265ec38b17d70d5c5f54cbb822e140a65cc101196e1ba41c58a0f138a1bfc505872b181d2b560e68ad488a7156c2298556996f2bd45074cb58f2e1f32659c5c1159532c628689ee88ef12a423b881b10321fdc3b687b9097a14041ec844f087532be0d382c6995b187c2c940b1854e0d7c0584c61854e3182655c39b0732286a613c2ad184d32a60c083b8994f2434005800f001a2042652c56f144d230621d87eb009623040014ca388fa0f7c50e4ca182b6026408f4c9f8abe16d42c14c9d801a1fb25c3c54b0a920e945c34c9b801a2082259c0930966135a64cc5d10595325e3288a00992b13a44f14c93803a) (ReplayFast.packedGroup 6 0x162c16d485192220034005800f10a131ce37f829d0d2531562d485a7082607c401c4c198d5e02dc5cc8ae500a12036482800d001e002c4064bdf854a0be416f4b9f8936145c0d44b9982fe14642ab464d93ba269c35d864c961b0a3439c415f87aa057a002c005197d2bae0028c88954b00145524a97800a3312544c00518e529e60028c54947f001463a4073800a01ca038c00500e100d6002803480eb001403a4037800a00da01cc005007121b6002886c944700145cf462d800a18b245dc005173118c600286309157001453c48a3800a28fa02ec00500b9189600286249117230c03f887f0e8702d40c08009111e042c3a187270079221e29f86e49043050c094407d80fa1bf4410407d910e222c03e8377000a01cc16a824f0542086436288209117001401b8035110e0bc400288a300e201cc44f43c386ee0f0c44548a386ee221c1e4489f8d960eba44dc14b011501f603e8887864e208203ec00500fa1bfc1bb8071006e00d4039889b053a0a6c44f86e10d962e7c44382d70796053c08880ce913f18a40e382d491371bfc1bb86cb110e0f22445c14705ad221e17883ae91030b5c16d832b038d217e2538b609023151c1ca86ec835314d42aa415987d60fa451140298abe01940148159035109a626c847f09ad00a6521885f005106a66188a1b040e0914515415983ae09a42ce413b81ba135c0ac810480cb06bc014c1a91449008e25384c3036200241f482c705821a94155813b0afe1c4c124872e80330c5c1d18bb8801306ac15482c6800f037c0824005800a001c004882100461bc400c8009000e001401488570596177466540298dee008e00c8009000e001401180291102221a014c019004600240038005102200140048007005201923f6c4f110b1015629f872a8053008c00c8009000e0014014805510ad00a601488ab0d5a0024003800511161fb43fe87a710ca2f7a3f6c0291156222c1d88023056e03f40fd83390d5a0024003800509d6228c3f68b0c912f18fc55d488b804600640048007000a222c18f8820911f0d840d982c080cb019442c416582320e240b2488186422082408c88f062a208202ac31b1041008e0118009000e0014423805519de208202ac023005222ac003800500122a2440886ad003222ec2e585e30dfa202c35984eb09ee040444087e915a2006402a8007000a03e4175807702ce07dc1e785c50541220600c800505da0bc41d380f88fdb143467340238012001c00280231041153e13f83b68317034c54b4023800e0014004854f10220064032889f1136211c27b880d00460bbc1c180050012001c01488ab0d562202011c181016a008c0048007000a034c08287550f9e32f4575406589e23392029c0d307060bba013c53f0dd10096257852b09ad008e0048007000a008c42c84f11041008e003800500120bdc45d854f1022006402980250046009c66c806511360c14183888b110e178c11082eb022605a40c5406599b2001c0028009117600641d18897108e001c002800905ee153c408802911561aac37e86c50bc61fb460c86b500c93366003800500120bdc2a78811003200a445586ab05de33643f68309110e03bc45186b500ca2f7a66cc8bb05ee002400380050bc6336c66c884719df1bf43624cdb85ee336a31cc6b50c71336e0048007000a336c3624ced894e1362675c2710545332e379801699931acc373426784f207da014c029004e16442eb88ba81af099c06b4893832e063c16140d784be0eda00cc009000e00144108009000a001c00c888f004a009c16c832d101a0b6c67580d71136224c1c8884706e2225c15684eb1146332c29f8cc899d7006444782f70a9d00660048007000a208400c8cea99d321d441d41ad86c206b4161477d8efa078a672c009000e0014410438f8d7a0a9417c838f01ca0b8262cc6af06c63162651c6430dcd00660048007000a006441047c387d21c4a00cc009000e001442380050012001c00c885b0f86139c44f86af01ae226c37b888183362baa3e1c0d71136224c0048007000a0e14575401981ae226c44982a50012001c002801910b21f0c3e48163895e14ac5b040199126037c35e80d71136060415282f91102006435780b5094e04143a9875114da2afc313879f161a0b141708c8f18be136428b851906c2058a5efc84715d71b2c3f440d78012001c00280d70d96211a392c4a90d5e2c3429f8724873f195c39b40db8d6e0e7c06d82e08f8700a4012851b09a10d961b287170f8521f637f8aea81af00240038005104200140038009108e225c4498a89102233a467582fd19ca216c06b84e710b1035e17e852f072e0ab435b888110fa0064357850d09522c2c3b587f314ce189c3ca87650dde0b84280819317be036c06b8ca299d713dc4434ce9800a001c0048ce79992211a672c897072e0ab429a8cca95172a2c1624ce387ae10e2670c0e509ad2a26012802706ee0b6a09ec6410ace2a2209cc39b17b904de09d83b9027204dc028413b827a04ec0284cdf83d20e941794cdd8b56198c0fa4cdb8df6211a66cc0550046009c66bc221044a09bc1514c1986123062431c28f10c5200e35784a7016a200c3ff4cd58d7a28c2669c181161a33465728556999f0fac1f48a24945b129c3ff8a2d161533362b38b6e9997002400380050d7a037c17087b10ee2)))) (q (q (ReplayFast.packedGroup 6 0x2c007800d10d901b60148ac480d7003453c404d93ae18e44f24029805224a467b804c80a707142c9404d811201bc036806b00a6329c02683070995013649c8b21009a1ad4046404d927213c448e806f00da01ac0298ca709ee241405a807f0f3a0134160408d811224f4533871a809b0224037806d00d6014c6538357009901fe046806f00da01ac0298ca7005224a40d2858f0b222ce41f383ff126a2474082807f057a0aec49c806f00da01ac0298ca70d5e022437c84f716522414484828f0c9e1f34430410580de01b40358053194e00a4494859107fe247435783e7127a02243ce87a514ce29d449c84f7120a02d4261869f0e3501fe0468029125206942c883ff123a163c5bc8931167224d41f38609127201bc036806b00a6329c0448c590d5e1be40d288c300fe21fc27b8b29120a24240c080b5035a0a3c32787530f9a212c082810b0eba05841018c6516e6191456b408d92722cfc0148929122202340d2859107ce01bc036806b00a6329c278891d0d5e022417c80b5030213ac49084a701be130c082875b0ff9023649e806f00da01ac278891d011a143467a408d811201bc036806b00a6329c278891d0d5e0a9417c84f7120a1dac2538b20811324f4037806d00d6014c65389391232023418d89110e3a0224014892909e224743578b690d9624540298af70201023601489291272175c48c8cef1279022601489291272175c48c8089043e0b2a044c93912320cc4044821f1541022601489290bb60234044806d044634340fc48ed87fe1342327cabf14da01bc036806b00a6329c461807f10fe130c25f86a70a2e146447682c680a7014c48c864f127131c61cb8b9480a724e46388875112213c4029891d122213ac27b8921120a129c29a87fe99ef175c49c4c7198e22444036806b00de24f43648d0b124931c6029893896231c243704053805224a427885d716220c5448e86c5121213ac27b86f1124224140c08c711036208c44886bf127a2da449a828f0c72014c3ae4ce9802206ec45d4c7180da01ac037853519ee155a5a3c2f9168d2c560bd8b1496f300a4494861f12792d16077831305e1033600880cc967300a4494862912792cce2e88a56964f02d417e82c4962300a449485d9011a02245884ae38a722b8a589c0c906520b62588c1c1162124b60e0890d86460b52415c39117bd209e008819f11751f4e15282e28acb15940c7857e8e471f04400471d8d7a2432014c0291271193e415893c805300a441344a5963a1bb210fc6fd127900a649e821f125a00a448c86fd15422424037806d00d620ac65387d3094a18762e58cee894b06c435582f706360ccc4888905054a2d043ce84eb0c4e2ccc490421f8c3a24d42d98af70052246449e86fd0fa612942af86b30d561b9c43a88290d8e087a30ec06f00da01ac0148919127a20ac65386fd0fa61294359861d0bba1b1230ec2f706360cc448889090c9e0a942da8b79111500a649e80290c7e24e458989390052129630e893c8643091412483be809f116422a855c805324e44138ce9005216c459c8921009e129448485b9126a01bc036806b164e329c35687230642241405a893d168a197c38e4b27862a1c8e39186c4809f33a401485b10ae2013c49685b50b66242449a831f1652343468481ca80532c9c014490d964224e2445c55f0b3900a6014838b009b345c48a40298dee0134496855f1272243449085350dda21d443c88290fee1d543c287a111222c5c40f859b0b3a102c20481cd00521aac4134029924224b4413853519d21bdc461807f00da01ac43f806f094e18e40698b99148e13dc653890519a60c1c2a380d90a2e00a4445490d92720134496855f19d2134c6388d1510ea21ec58b86bf0b3a07344868d178d9624f2486c6f7076201b40358915075a32f464c890c9a2b1bdc373404d99d2013448484a512710136026893c9a27067c0e3404d8dee15c467481fb12720ec4036806b0d8e1b2c48a83ad1a260c5417681f1009a21a2689c06d00d601bc6538d118d5a0402419c6b70722157c2da81d910661672687c8751122317a589c92d168a24d43218b128c3b191c49a86fb0c392fa63218be9176d34360468089044a067c1114d0b8dee14bc5304d098e462e3a674c93909d613c448e8911124214d425384f7120a1ffc518c89119d123f635b853514622c1c47e4b0d850e2c32683c0d31555151e06e854709ad341618b8bb88a8b1e7c533854489070f9c2c6447588ea120c3394d03834a290a680c391146128662e18a1899ff0b6405088ba82f305e42ab4b57848a0eda3f7c7ef0939087e498821f16ad33f6334868c99f706045ac4cf98f821eac518464f811a02240e681d912120cc42ef8222873b12bc3f18026850b0e74327828503aa09b267bc50d127a33d6364892499e7160c35282c699e30c3c16b4ce7853a1a2a672c5df19b70c7c3624cd98c1617da665c2f104ce0bba65ac013019d2ffe65a834886df0b6416a814d17fd0db61b6836f00b9331616c82d50b1e16440a6846917ff095c02e426184c22ffa47bca450f3e23da65fc32b065a010261fc77310f12aa613e83af00f2199a398c46b02a2017223ec4b5187d05763dc86ab0a021a3c374847d02ba0254099826b0e621cec50d87610e262aa408e82b30f81322634b860d086617da63ac6e109a2) (q (ReplayFast.packedGroup 6 0x2d944da4c6f98de270a6ddc31105a936e64ef87ff12a536de33d82450ce51dde3bb81b492330ab44cf41e183c2038c48c4db5814200d26d9cdb30c8e267445989b09b6726b445989989b6306f416a4d659aca26226d7c9f90d5a26226d6c9a30722263220ec41d13712c2e5c58b0a9b57277c6cf8acc9b530e5c4c84b1d963a1bba6d3c397133d36964da83971341368e4d5838b137936864da838b138d367e4d7838b138136760d8898a940b2814323864313f928164ff86511409366e19382d698d331a44ed4d9993ca262c4d0885712b1365e0b78aea9b2b1bcc37b89c29b271bcc5054d9193ae129c4f24151829e054416d43af80f20eba6c7c31105b136364d380df1289362e50586f9138936264e986f9136d04f6156813c9b0f0c4c16c4d8586e60b5a6c1c6f7138d0ebe03d83ae86db0db416d4d81963a0fb26adcd5d1ab535fe4eb86af13151c4638889b29afb26b432389b08c9b264c32689649af726cc4c482a7069535e606080a69927324c4424d77854e0d5c1a54d758d66280a6b9c6510ddd2bb657689769ae31ad44f24d6f941226844c589e51406256432888571adb2cac3774d6b93f61ab44c54d6994121944501425986520b5a0e4c1c904b1359e0ec8a289acb267c17c89c49ac71aac4fc4d618d6628026a5c0a31a95357e35a89e29abb1bcc5064d5b820226d21c0c05900b60e026acca0d0dea271a6aacd5513f5355e35b899e9aab28243058a0c9aa725a44f989f5132e0fb43f0cb1d0fc1354637486e71a5a191c6974d4f8d661adc4cc4d4d93f61aac4eb4d1193f634444c54d4b828204a26a4c5670b3934ee69d89e29a8f26c44e18987033625526a2c9d3094e27826a1c9d10ace273a6a0c3731a7f0c3c16a4d3d934e129c4d24d3b8d72280269cc3251985325e64b8a069a6f27d432889f29a6b0cac16a4d338a6a2792698c53513b534be29a89dc9a5b14d44f04d2b985a32fa5d5c6b317552e0e5c189f50ace27ca694c53513c52b7656e857c9a4f0b5416d8329019d349669286bd0d762772692c9930d72266262dc00b18b52ce635b8b389a47174c56d4d2183ae19542ce4d1f853a17241114d1d87920f3418c808a88b70fc4217845b07c9331602e837319892cde0db8b369a3703cc2714d198b8616a25fbc11717ed345e13c81f485e7143438d40ed81da0bca68ac419007134362e185aa99bf03dc1d382f48837106c1d383a519bd16be20c85ae9a130c5c5484d0183da0c5c2e48a791a0933de1d3806d061e0e9457582f099bf003466f4cf58d221a24128829e8eef1ddc3974cf386222ee266fc4190836002c01c485b801e002c006885a99b30c445484a8983e62a242714cd3829e033a668c8bb019e015c0e34ccd8b5207cc0374803849e0a821b2c8c301be219440185190a2e2adc0d98364999327d44fb89e7139a27cc4ed84a90c8e3332663c26f05410e7e32c839e998b031c16b437386ea0dcc02e4ac1876e2b041614cc183e60bb265fc6f9197d2dae0dc859091c319445b588e0997f0a3c3ae4cbd88661ce247acaa511e92d5e1248b568e630bfc15781d110c100a60148730995300a465f436f80520dba64ec029198900160148004954b00a45524a9780522a5a544c029151128fe0148a3e801b00a4006400b8052002a007c029001d288e0148a228c5b00a43164ba180522e82318c0290c6122ae01488aa914700a445140418052010251cc02914710176014805c8c4b00a43124c9b863a2a3262dc029001e326a62cc029144618f2618c029038232dc2c8846906dd308e1c889c286db00a41b64c0d8052172c21784f70081301e014800f193929e601482f10b5629e42d4471987220e5c4e3871913692de613d81f496eb1acc3768b1d111512963598647094a2ef25b9c6f516d30e443764559851a15625b1c5cd0b512d7e2e78a5296bb03d417a48f1837223c25a0c01301f12cfe2e085a8945b17845164b3b85ee2e5259cc397055a0b9a460c13311812cde0f38220966307cc2d44b29872e2c863e088730ddd20ce3288832961725dc156897495ef14ac2aa4aed935606c44af4aeb8052002c5754ad7890e116c0474ac58302334438d4ab7816a0c1c59d4ab5894e2df4354840b08121ecc5ae4a8b95163352551c029001a003c005884694f305bc51c4a71807e0892516c03f044524f613d806b805201aa09ec5b7027924e60fd8100922b0ec448a49358d66308a482c3011209200e15288028e171bcc385485785fa215a3a9c6130ea5149e3568b6289971acc26545238a4601642934931895229c2055c131015524ae34b8c0c827b1aec09e49298d5a33ca490c6bd1569019600f806482b3007c0ac491d8d5e334a48cc0311981245635a8cc692230adc080476b8d5e1daa484c02f186123de35c88f68a8b1ad42a249058d6a3402461c6af1459200e17e8802898f1bdc263419b8d5e066a43fc8ad125521b62b08cd88a8f1ad42a348658d5e2d02430c6b7166d215e35e8b74835b0c140d6480b8d5a32a22c0c5b90b011d4e3568b5e8e3b1bdc65e471b8d5e2c2a327c3db180d0f7e1ef8aa28997159c59843ed8ca23322013c6b5004d0af635a802480131ab400442bb8d5e2ada10fc6af18b5080e3568864820b0c5c66f408d87ae0fb2044c029001a002c007880a80ff00a4006800b001e215a037caed0052) (ReplayFast.packedGroup 6 0x309e35b8c2698ff0ec463f4de9889e37a2671c30f15dd095e2278ce28053095c0144e4b94562c3c50d864b144d29c61978a709c93020c04283be9c8f14dc722c17b0aad192e3258e4383ba167271fc3930cba1bb26a3c535178d026636480989a8b0a4c1dd4099941e1b2404c4d2d9a8e26c2615c38b16ca30ac6bb444d871611325f0c6af04191b7e36f8be1000930766a289e112aa34b460e4e39939226dc4a48715132138ce22f863a9a8f270c1c58d469c631bdc4dc4d078dee25e25e5ce33130d1136718897c82832f2c4e4409989d6341c0a0844d01320c9c71d8bab1c72357450189e51a6638a43728875112201340698e4313420b2c71f8aaa9c87275c720c4a70ffe0a0271fcccb078238f60e08dba9c7706ec64e4e399a0e026452b844c9adf119c2c6444d8132341c6bf8d6f05961bc44da8a0313ae27944c58d33054e129c2264e379c6e254a545c0b505fa2a2a226c935089935be69986cd1b4a349427b8d6e8c9b27744f089650b6e193271bc5351269387e0e0832b1939368605a87f70f422ab447282c098ff089c1808940813326d44eb89e5138e34cc04c8c7f1341026650189e50d72271c6c189b51a661fac43a8891009a034c04c81411a0e0c5427b8aab148e33a4618826698ff129c1568b61050102664eb89e5094e280c35c89c711fe22f44da81410ae213e46bf898b054e360c6998da10fd621d4439874111221db43cb8519009a15a42b58d77013231fa706c3350d89382e4e489b712f6340e4a4838b19431c746168acc980702c42ae4a55862a1b1238ac2ad0602382a113c2f905fa251a0a0ca031aea050411389fb1c52262c2af89d7028235346ae89b509d627946998d02844f05046ae8d4d09d626d44eb89fb13ca34cc5068e290abe129c372887511222c5c3b6804d177a0ab470f41418e2a089c0a08d83136a275c4e38da11316066c601471594062eac11381411b0635344da89d713f6279469989c71316157c25387eb041a21ca113ca0309d6089a1c0c0a305ae0b641c08e0c844f05046c18d4d09f22eac4da88bd11fe24ec4eb89fb13ca34cc4e38da10abe129c3f5887510e621e43fb88910eda1e5c40f8bfb009a135415682b3056a2e640698409081626845558a470e2a1c4c13c87610e5e0eb4650835902a60d34113873a828338dc0a083310636353c71c41419a0e2952051c0a30282033a51ac6a7146a0b5a42fc9b513ae13dc4d089e51a6625644e382ad10bd38e650184eb1a9a275c4f28da5161622f447f893b13f626844b98d331316157c17d8ab49c6f341c52b4e31934e27244dc8e31129538d637c89be9c671be44bc4d479a8e274a718c6f90335341e3648d069c5f311c25e4e2d935626044de8b891ab71bdc4884d498dee26da5f4c60b17d1341e6ad8a028f5f0e0c683464d9a4a35243d7864c9c570bec18489429ab7315c2eb8c570bc6356a714c647141938864da89d712b2271c4c58e1b9b42066a701ce0312b1356e7108d6b1c36356a710cc5709e23882713c1f71931388662b85d71c4138965238aab039a0e0c6c08a289c4338842758c569c4736d44344e219c36315c2d889fb0bc625cc4f286b90abe28346ae8d330c8e1b9443a8891162e01345de8b3d1c3f034c0e68a471341201e0058806960b06945824e1d833e00da70dc5dd18ad36a66d489a49c3319444e84e17849e094c1e64e1585f6262262ecd3b18ba278a709c9b712f221944a34e11891e1112707c18112a5363e0e08d8e9c1b094c0a1805c9c170e1466a4e09932225d438d89429c0f06f46dd4e058926123c1f28074919b159c4664d8586463612701c9d713ca2a044c54807801a003c4034dcd938e26844f289590302001a1e7c32f079d1b0641a884f0c96222c12f86748afb1b041f641598abe290c0ac857c9a07129c60f47298e521f6210dc60b1b9a23845e68875039a09fc4148d030435307e1068c1e9c030e4c0584dc1941a271c6e089b48293051c0a482d69bff1bfc37083d1030e18c26fec383164105ae0b9816a9bf70a9c3b24df98022033a6fbc38307160e5c4e2899f11560c5c43e4df592ee1fac4bc470d897e12f405b870c9be70c2c263465b8cb6102c2cd4df1810602141de4c078016301a6f7c4730b3537b6251846c83af075c32e888a8b3f00c4017859e9bd7310c0bf855c9bd311ec6714de799ee0bba6f2c0c509a1378e420887681d703ac01a45898b1218841b74dcb8ad2166a23ac47508fe213458b84ca98471ba43728c230c8e372a662c83d0bed0c961928cc49bc30c9c4344d4992ca27744ef899303b235226efc96303b226426b8cb8912f61aac4c04d4b92e626d46b889389043358c4ea41298252352c41080571101377635a81009bb712543334dd9975637326ebc9b51aea04022bac9910aea25226decdbd0dc9375637b89c49ba725ec0d889629b9337244cf4dd1938229844cd4dcf894e24d26e6ca050dc92f363958643179936766ce89729847308c4ce4dcb937e0e444cc4dc987222712419c9dd12ca26e44ef88331325371e4e78963136e274441989908aa301ec2a84d5b9aea356a6a9c997072e354a6e2cd1307020b526e1c9bf070a26626e0c64716c92e4e0ec8b9298df1fac63786e49b7b1ba46cf86511b7d23464688dbd135d36fe4d6838b137d36ce6d986e49b7b1cac4d8441d883a))) (q (q (ReplayFast.packedGroup 6 0x4b40ba838316d901b663e832f15de3bf453881bd00ba06dc197803f044631f41bb80bf0222387403681f9093d2b5e1bb8429084a2b5c16b83e5017e01f25b8c3771dfa13cc197829d0bc21b243188dff18e6118c2924ae793ae27944f8850d15cd127e1f8800f0822127a0fcc21116e207e277ec10f065e031c0c38bd096e30e9c5b84edb865e00fc76d82229df706f414c8a7096db364c5058b6d1401148e36886cb0a453be625484a713b1349e0db83771a4d3bde0f5829704453bd610885aa9de7105424fc49f085d3bc64f6802513c13bbe1978aee821f043c27b832f1ddd01b603d8077052e088c03683c69ddf2bbc50740e981d206145e8445b8826116a3bfcbb903da29e21c3c283070e1d723bdc5c10b1909ce299858d04e610a434445338b1a10a4349440583c61dec3bf870f00d212c4299840509a92b762b0860b15ba1caa771c98f137a251c1568ee29ddb0c044ab4eeb8386163a774c5c3196d3b9e1538b02902b003c005800d10292aee55d82de8b2b0f9c2d88594879f06141e74ee58b9a0b4a771c9b913821af466a856119753b862de85a69dbf0f9c25f4edd936e25ec5f589489db729c40cf81f89da71cbc58787131da6038c6474ed983821b7c6dd424d849a08da194c1c106520b5276bc28d0c1e19d204fc0e1013d34660f68d1899db00c40168ced11c53b56307828b0ce93b4e39b8a2701c609a2768cb0d0779338650588af915e25c229bc53719c13b3e6f88b0d14560d641db4ecd86b228aa5bec56116f93b2e2df893c9d9324fc38a895c95ab1af43d6889105be2b541254eb78b9e3ada763c89b0799327e4fd8c9f12e539965018e650b352dae2ed8b6a9d8b17047444ec38376164a760ca090ac227ea75fc41307c93af63048cb69d771a9c1a54eb9865230c25b8c18516e13ade0f585ac87c705fc1dc423987c6169a0e4c23903910c16182893e9d6b07b418f8eb394f22ee2758c48b07c624f2668ccd110d13abe4d38d3d131a1ffc4a24e939d2626da5b4c32b16d107be0f7800c9d5b271c1c889a08923124424a85a684ef09cc13785a884eb09d413b85a89d3f3a7c4e945758aea2722755c5a50d193aa649e806d147216a2753c5f71bc61b9a01bc037007216aa752c41518193a8e37e8aa09d4316ac2d3827b0ccd3a7e32189d0949f14d45274b69884e088a527ca4f16d124f62d5893d0b4d122e247848b0b4d3a762d484930b553a6e2b385f89d3316dc4174e9783b22cba74ac2a50fc53a4e4dc898f128e3a4625387fe9d1f037c4a34e8d828e0f42745ce890b1a117c02e4b27854a2c9a744c59104aa16326a9cd53135524be05a82c8916338644e74739916223cc49787389d0f22a447589270e713a1617e88649d070cc438085df0d892e4e4da89c712e62e4c4d04dc79b8e2732740c6930d1209cc14f4e7f81ee2baa73ec6fb19c939ee05a810a9b0306044ac46718302156c33883bc81a3053c0684bc3863e2f0a265cd81099539e64ff896b1cef182c5db4e75932e266c305899c9c4b06fc2c74e1f806a00dc1784b2f965e1b9a623cc470e35343e38082ca86cb0a9425387ff1002202455f875b06c91f0e6878bc685631fdc3b684bd05620abc3e147c7894e1f1a700c62b15bd37ae02c80570c79372e02b81c3114531ee2ec8e1e96df0aa4336438d871a0a1c1de4b698a6a2da2394c6b90812372a01ec03d0e520fba033c5d100cd0d8637c83070302156c33883bf077a0d841b183951c01160633a87d1077d075e2d985350abe129c5b78409081620a43fb8891162e359c2c08e251c9e18e40eb81d30e5e286c07087128ddb14640bec17d0aad0ed640d884d0cf60a1c1da853b0a72286c6f58b0c876b21d4426881b0ab61bb41da867a97bf2adc63d8c5e8e871fdc3aa87a10e85204614386748ab3157c25385b316de102c40d884d10ea2e7c71f88110e6e156458740998da202620f0c2f90f5a22441c78bdf05c2078426a4e7385fe21825e2c2ad178939c62ed8c309cdf070471d8225044209bc0fc47af8f5e1ba2736c6c7136939ae0698e6990ea224431c4a9d86562a72733c94f132e1c563ff8b070e2939962af89fa9cc7191c3774e61937a2c0c4a74e5f8e0217741654e5d8d922a8a05dc2f9168e0b140d580ba9cb719044e84cdb8bc6336a72cc6c91369395e1ab82a71606080c49f4e0d8df6177c7064e5588ca023a729c299037e29c2593c6af164d39461fe805c95b3128c56c4e4f8d5e02dc28c84c09c4b1abc5fd8d671456310c05b84c09acf185c0d98a428e871abc3a1415d89520572011c6af004510766c1841c8ae71ae42b94a8b854a2a2a5cfc6f3173d075e35981d6955f16dc6b34aad8d5e2ab23a1c3070e85057600e815c80472abc011436585fa0d9255ac6bd15691d06357874098cb3024632470d8d5e1c326d0c6af1b41056635681589b831acc7124d519756354251ac69b146930663598dc0873b1ad41ce4573881615ca545c6af15151b062d986c091c31acc47049398a323062325c2b7127115ae2b5864a9c7f1acc71f4d478d6a351a581c6af1605196e35a865a967b1aec59e41d78b6a075a5fdc6ab17f5359e35d8d669a43159c6904af78a1a2bda5b9c6b716e5204635a8810922b0cec48a4a3f83e628fa30ac6af0c292f1e3598bc697271aec5c94e4d89520bca62cc46b18b1) (ReplayFast.packedGroup 6 0x37c518863880fb2a5458140398952143425e8a530fe500ce035800f001a002c01982df0072329c03e8aa285bf177c53d4039807213c43688925001a003c0058859108e214427b880d0a1a1c94275885a8073211c428800d001e002c3f483970072139c27a885b101a215c06f87b10ee20af472e87c880730034007800b0fd200e4006800f00162164357884710a20e5c60382fb054a0adc35b8701011202640ec892505be12a43d5820d0abe159c40388150ba2186c2c78c870a65211e007800d0016211c18d8e1e908f002c006800f15d601ac4238b6d05e900e6006800f001600e403585c50b552d4e19580128b4b360c2d2417193ca360c0b84adf8a5e2b1256ac32719322a14528c1f10aa105760ae86e4883b004c18a841c947f2a64478cb790b55236650c841903da170c74e8d1916ba00dc5d488f11cfd054623382db02a2133c2924867855a219c4b289dd189a2782433c2ad16c23b244a88c4d12a9194e21a86530bed137e46c8878802713ac009448b86b63b32009cb1f1a66004a1c0c52f13e1004e0098b1f1901004e27b80a5163e13c42e286c50de2004c52b838109a635344ac89c71342275c0c086b50aae206c3fb889100a2013412580a901a6100c16c82d719b20b3c433438189a62b7a0b8c959138e2b544d0401389e213dc5288315163e21bc36885c5014a295c3bf801302e2137c2a58a3f05e1004e2e2850b14a20c5458f886f0da2295c1c0877f014a1424366848b16a60bc40f88cd100260f3c02d8dc496a70c5405285c50aa207bc0f8816f1931154643480a119a105c618a85511736326455581f11c46004c0b84af98da221ba56fc959138e2b5669988dd14c1294e5338d0a91bb21d43d6889111b92946278841c924321d43d68c2691bb2f5448245a590de25644e389a113e206042978b591a151076275841d0d960a0420e86d10d9621bc2e28a57059a2ec44e38d83175e06042ab881714ce169452889928b4b360c5a989a0883b02942e28a57083a13dc2d286c90cbf2c7c17b86078c0e2ec40a187190cbe217c36989bd0d5626da42fc9db0d56272238cc9a7134a26344d189a90dee14345a9465f8cbe263c4dc8ee3055a312420188fc8cbf2ec432f86d38e2a19fc4c8465f975e264c71882ad178a298463488750cbe1eb455d467f83021c544ca86f7122a18b62868b588c0f2ec40a18943128a251c4a4894f1296253415686f710761aac1ce88750ac22b5432f89528b4b171452b885e883b0b343648d9086db14d45668a5904950b3620e8ef91391050e46e8dac81f726541c889ba814b03ec77085c5014a38ec18a81bb18a613ac314863f0c560cb417b8c7b14ae360c5d781430152360c4d087191a6627946e689210ea1050e16d836d17d60d540a140fb8b8a02940dd84210b2102962e280a500260b3462a80fb014a19fc66442cd8b8a0b34052441d9df22efa166c3f308262d9c221412189a200a416b40fb814a171452a82d30826110a079c94b168626e2052c5c518f603ec52a84430842306c2e2803718f603ec52a84430d8a0bdc0798dcb14ae380402e8421082a10942c882cd0b4a002c67a863f175e0484069816f014a268420e88750f5a309c4da45a584ee2be2221ccdd1dc1050e43d86bf12b225cc4e38df31369049643a889109aa279207dc5c5006e31ec07d8077024a048407881f50b5216ac33f84210b1904962e28dcb088503ee2e280371b9604940a180fb088718b456f805c828716a474e86630015049677086611d9503ee2e280370182016437d80f318f616940a18315065a07d407d807b04ea029c091812508861b4c30d86068287169406085c505ae050c05384f700de03ec13c8cc081e7171401b8ae914a603cc20b893c81e731ec03b80f31965294e2e28a52824304846bc40f381e616940fa8cb11a3533262e283f30b1932c60b98aaa98fb38a43724beb976636b43734b7592ea250c4c7871d13192dc66d8805c96db1b2c1d642c58d5a0b12582c8e11b3e2dd23bbcc2d17d5159606f86bd004912ce0e1805c88e707b45af43d58c52348a0bec51102f909061ea840c813f11cc44885110a1e28f44668195047a0f6c27e8a2b0e5e02c43ee8713081a12cc04f41fd948619d42b2824103fa1dda56bccb113a929c64e6850d13cd21be4f8850d13ad1d3e2b787c08d0f02a4434454d8b9a3ad224fc6cb1361111658284c287e320bc4378bb2879f122c22240018b0e1f7c2538c5f09aa1d3c000840e8533394c728421b8d8e283a0fccacf14320e9c51c41cb825a283a0bac41307e610ba096c05d154a2b7a087c9d519623be426040e9807e0cbc77b84f7053a347c538806b030a03a412983d10dfe283a074c03f00da0a741978d1f14e2079c087818500ba072c0748e1d08260fcc217812d079e0f440b7814d022504b6343877a81d30cbc05e80e8821f016402d84a303960ff43168eab085d01b627b8a0f1dfa043c02e806d065e00fc2e78b3716e22b5c77780bf00fa104c1f8842e821f01b42e78efa80db13b427984f7007e31f45b8806d0bb60cbc577811106ee0cbc16a8c57176216c410c83d10de21b1c4108d3b140e282c500821b13f101b663e8b711dfa13b427984f7021e0cbc01f806d05320a5c02e8eef017e0444693807d15ae0fc424f842f0806285450886c90d8e1b2c2a68bb11992)) (q (ReplayFast.packedGroup 6 0x364725409f9836275a044c0330132272c4e78b8513a21a6c04486f10df61c046bf8d4d1c3226dc43785d10a5e2f1c43a88790f5a207c04f83151c76155c665818101a6252403584ef1391027e4b189911bbe39ca044c0330132272c4e784f709d617740448a55059626dc6bf86f71c16306a044c9490aea258a019c1631a9a35c401985df0df60b4a019c08902c635c46a68e7d153a273c4e689d30b662e1401987e91a9a1b2c4d280991396274444e891b11be1a6c34c86950de21bf429789b718de2c145e6838b169621d4439828709961ee441e8a3d013e2c020b1c16317862eec4db8b85139e30943f489d302c62f0c37880991396274434a852f0e5621e443d881f0d7e30d41b088e1039a13ac4e4806b01a629f21b0c97b113a237c1b084f7129130d618f85d9186130960b18bc3063e176437d8c311afd058e0448e8309ee13ac4c88099139626dc4a489c90d36058a60dc6cb134902264e989cf013213ac27b89c90de60222603c6fd172d2fae25982d48aeb377c4c883031322252434d8695139215d45838564811f05d4209808f09122a625eac5d91cde2f4e215859085430f2c1e8827105412efe2958714972b26dc4d2838b09ee252465f8963065616b42758e38971726dc1c58b6510f61afc27b8edc96972d2c5b24b898bae04b25c2c6c713ad2de63b987be911f1a5434b8ea68b4707b42e48eb281db0c7407642c7802a004470e85a30b1d0026355888f058e002416082ab06c6333a249c011059e3154249866696eb1c1c36246498b6619246f786728f5325544ce89e101be28c217dc2fb054a29243d48a2e96e30ab465d8b9496d33a5453044d989aa136429588708f1f0c5c5684617851e16e410343ad80f201ec1d645ad802613dc2f18cd919e607b467f816f037a0eb4675827d16d216b221dc55f07d20fac0108b1709521acc5de864710ba1db42cf86e5032e21cc43b87b9107a213c34785011812027423c87130f1e1f9421d860b179a28f4580818883fb16cc6b3861703f92db65a1894096c72b144a54b5d8c8e221a581c4a915892bbe4bf89bb158a2532302c6ef0d8e2812061c0c300e113861528e8488bf31f450141f78b1a182418a8e3b03822bbc6658a550de203e403884e709c202641f286d50862181422f844700f607dc176838314061acc6b48a090ace3a9a577c315199601dc0b78e2695d7052404545698ad230d255ac3ff16d52a9e2c7858d0386100402e4a958c86254a486c9b311d31b2c507425584aa071a31dc4911279189629789e6875f12a44f7421984323bd2086c3af0c4a1b1c086462586ee0c8c14e86ff0c621c840a58dfe821b1b5408644699a2a169c7028ea0852f278c03589ee821b0c8c1d78377052e07b466c8cf319c636ec0868a7904320f4214bc07308d60a5c2e188211aae0c8c1d7837715de0b5405480bf04aa06dc038863b1c6611a436483e5080634545d88ad713c61f1c4ea4297852e0ddc486429786ee0c8c3658296875f0ddc19186d511d22bbc16a80c1014218943188d090d96173c14bca95075e0f2414b8211154716a474e8666875f05a41d78ea8952b0f441e58211155216a2474c37706460b5c36a837700e6033c0a386c711d21c842e18ba691d30ddc19186c705ae30c40678ba702921c8231bc50d1329180e20b84e282e705cc5c2446b8b9a068a039c32300ea11a422f846b1bca01cc1bb82d5036e23a20d1c6fd151d01ce03a846908d637945b3832300e6079c0db81a314f618dc3018b63141d29ee2e4829d043923a675f807080e723a4038c07100e523a603a846908be3afa03ac32312020dcc5b8407380ea01cc005485192ae27bc4cf89b313c614fc2578c248cc7198c330800a8cbf14fc4f84607882a23a200dcb89059a050c5c58bb10c0e1f242d28e311a92197c00d86f7131d006e113801b0dee236c48b89bf0abe2ad232fc2cd0b8a197a303c2cd17621f245c48b8b056e232443a887b11221db435f8e931d5e157c5ba803718fe2144303476793ce16e44b345fb93f616e44b94183862a0c9c3e440ab8d6a015443c881f0a7e04c425788730f721da441e87970c860ab41cb80e501c60d44055850f09fa17fc2fd856d0ade183c5fb40ab8a02155c05584370306183c3b38ca50bf1294e4d382ad132528e61898a8c8eaf18a43ab41f5833e07d2518c02714b20af2492cd1911b207b450c8a3902de0bc242dc31f0bb21dfa42cc02d005e1f4c469426b8dca09ac37448518b9a2442423c5db15b52056481880d89ee24da3f6c2b71ae20d5c16187ed1cae374a403c2b71ae226f44db81b1094e2a9c70947ed9cc227323f4ce5b13a51f264ed89bd1cce26aa3d5cae50981197618a82d68b3b2fa465f894e8113272c4e989910282191c035403792a227744e782df133100ce5e989cc802f1a9415482ab0e26242439d865d0b39003e3208e98801b1434254876a8017316c007800d001600cc00b86f3006d01fe3b884d680d71ad415e853f186d00de006800b001e00cc00b80370112191c275800b001a003c01b885b0d6a14d437288750fee224427b806b00fe20343ff8850806f172c01b407f89d6216c006800f0016129c3f6406b95d601ac5238ca7001a003c00584f7101a13c442c80991c9a2492019c4eb09e2211c428885b001a003c005803300fe216427b880d05bf) (ReplayFast.packedGroup 6 0x5dc29f889889b339a438541f380661abc055897d09ee25046bf82730cd61a5437886fd12f2060416f853512ea216c04c8c8312fe18b437240ab89ee13ac05585d704e619ac0f9817108df1c1c52a41f3815625641938ce901562794139866b1aba34cc0558327076200cc63d897311fe24ec45e82730d5e1a6434a84d9134207cc43a887310f222443cb883d103e135462f85470dda2e7c20180d319962aac5688a9919ee26d431f846f0cca28242ef85c483e7175c05582730d2a2b3437283830c7e191c64c8aab140607cc62a80f100dd1366139869b0d321a5406f87ff0606202444887b310ea0b8c3728647039a18fc59f8a02844b0cac0e08ee9044a09440e08cd6815713ac055442b8aae206c40c8b170f7220f43b484ca86cf30fc28142a38d321a54286852f1b7a30fc28040ab8bae02ac18a84f719d209cc3358a551db2327402081c3171201641bf82d7054603042c58071011e07da151c58d17120fcc04f40ab89ee1b2c139866b00661a6c34c86950c0a02ac6ca81430a6a2b3443a887910f6224440f86bf19da18e474984d5173e2e6409887fb08060d9c2df8a990b5602240e6827b054610ac59a89430a8e06045ce8ed0885716fc17b888303822d9c215822486cf181413986cb015614d434c866b1b2a050c566887511223abc74980990da6250c2d2832b03822f52055c6050d960c9c1bb86fd0d921b1c055417794b61ffa055cbb1076209cc33580330d5e1a6434a86f311a221d4439887911221e5c3dc883d103e33b431c84d91d5e2e7c09887fb10e2100c286876915ee155c24c817707962aa454c8a050156266c2ef836681571bcc34c87ff1b722c0405546058d9609cc01986af0d321a54471891f1142269c4c986f30c0a0ec436486c717e22ec44ef850d0e56190c342c8730f2e1ee441e87690a02177c644843506cd181636589a7072e09cc379894b0cd600cc4dc8605013235445d889d910f2143440f80f28c0b1b2c4d383970b7e181436389de8c0b0c040c086f30d361a543218ca3165e21ec0e686bf197e0ef44b2827f065629a22d2c88310cd0b1e37a8b6484e709cc50682c70d9214bc4f642c784e600cc50586ab13ee175c0198273058e255450686af130e282c36589b10d2a169414384430a1a29ba2d2c2730066282c3578987141a0b1c4aa86cb13621a5404c89ed0a1a169422188910dfa21d452a8605072e26722d2c9550d9626c422186fd09d6295460e44439b2a270c67d87ea858f09cc27b8a0a84e700cc355827313f235346b886c90bba13ac42f8a4b058e10a627b894e858f1aac4fc86fb14aa265c36589ab0d92279c34c869501fa15940c188910d8e004c43a8d3716110a7e1bb86310d0a3a3416b427384e635fc50785d114ae0a7c6bf8a0f014a026427b85a4853f35fc50780a5013227c42e886951916295427b89c709d61bc44ac89e51a660604573881b102e224453387af057909ce01986af0c52110c4c486fb0ba20b1c2c786c51c1a14cc1398333053d0b1e01986af13121b242e886fb09d60b1c73e897500661abc4a0897d13121a6c34c8bf5153e2d844bc42c78c5200cc3578989128217442c680330d5e262427586c90ba218a45fa858f0ba218a437d84290d261b1417b895b0432260c275897d0d361a6434a824f1d021b2c165897712ea0e5c3ff8b07145d08662e88c530ef610a421085330d1216ac10c824f058e071244ec0570a491fa6139829f849e0a7a221c5d300661b2c3e289b30d9227bc3638a070eae25c447d88b9126e18a434d86990d2e1a542c781a508861bc437f8af515ae27143f5838b10e61e5c3dc85010d1e2c043b48433086e10d408c834906b21cfe5fb8b0f18761cfa221c6290b1e06ec2c68dcb0d961f144d986c7140e1d5c4b8869b0d2a1fa41bb86e115ea119c192805d12ae053c67182d7133e0bdc1cb8443140219446b68a2e8887267c221840311fa105c4f147e98d9626cc3648695138a3a041c58af51baa2b5c24b84df0dd11f163ab862916661bec2e88dcb0a6609cc14f4367945632ac39987c50d360d9c1a581190b89177e34b860f045a17e22e2c69b161e1ccc60b87370f8a08bc1b383488997322434a86970b361a6428185011602046408d8479086e132a2bac0c706260b5a265c5f90c1e392a1b0c0c105b5027e0608070811318d4775403393aa00cc04489d3013e35fc0528d4c813f2754019808913a6171437d809f1d06295c1658d710c5216342c7827303ea10842d5409f806602244e989d5163e1bec2e2809f1ae218a429982730b1e093c10b829e813f27540198089083a274a044c361011226dc4ea8695170a274432186f51716027a1b0c9d706c221ec35f88750f5a02244ea80330d962e521b0c089136e1bd45c289d10c861a545b2872b134a1b4429789ca81132e144e8808913921c2c4ea803306c216fc26583331781132e43a889113aa00cc1b085bf011227242658d7f0dfa1b2416589cb1322050415e44cb93aa00cc1b085bf064e2f021b0c9d5006635346b88287864e18720b1c38315aa36a2044c4eb13a900ce4ea84eb170a273c04487e913a200cc4b189d30de616dc34a8099139614bc3958877109e3b544e48b8513a21a54379852f0e5621d458b86970cb61ca4439883d191221e440f8891113a246c46f869909ee2524035817d0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x251c18289408c0b1814184830712c118164bc830b12b517164ac871b13ad089e63f822712f116762978bc685e725444f482f3130516060f38b5e8abb006c6ca44c9935226944a28e4d12ed0efe21a8cbc86c31ad44dc401b8bba006a151c6ad054e1dba139c32706ee0b5210fc9e90952273a10bc6c71705060e0a189a7129638c44be89b913261ddc530401b89e213dc00d4037872e335200dc00f0df61b1417b86c70d961b2410b84eb059a2ec400d8315171e0c9c20e8183028609cc1df80370dee087c419894512860ab471b421f859a1bdc38c867f1065006e37d84eb0d8a1b1c36586c9042e087c2758a9f19ca006a10fcbb1059a003c17b836106362c2c5d782a30ede29d43b88eaf0992087c4be89c913b239344a5421f801e2c2c3b7875919261d943ce87c110e61dc453a83c509ae2fbc438855d128225244a1893f1206319c10f8537072e2fec587839f0ddd15760078b1912ea39344c844c99302273426489da85470b3463482a3078a15844e684c9932e253c53888c2878b266c4d7896d03e6254a1b0c00f06c20f1434e84c8878b0f144dc86b50ab90f161b0800f0b020f144be8d071bb90f161c582cd001e0a9c3f6879d14ce1d941e28c110d6a06c44ec800d129516065d88977134a269c4d489450dee143448e455d92f225844dc89a3054e201a277c07900ee19a226fc1b10019132615185611382356c4d7447b93760e2c4d443c592ca258437b8acc814f029c03843bf9dc6268a151cc851301006e1668baf00360a8a078ce3101e500d6078803486c3302c71642739a92371a10cc3971ae5085e13985d10c52163c0d2858d07ce1bec36486c70d961f1436282f7042e08cc18d8333078a2c2c370850b0992003c275821917622ebc1668361071238bc3b589850ace260a1c4c00f134a27244c88d43150d0d86007894912a625442b38e2e854725044bc897f12ee25f45df897484e718a437d85d10a6508ce29987e90b1d08ae23d82330f221f9c03485431bd102ae2e98e00801f02ac50786c70d9609cc0558a07001e190c1d882a302ef315c4f740c78c862e8a019c8f10b4d003e05580331042283c357898902ee003c1bf8aa504560012007c0330d5e02ac4c480c704e619ac4108a0f0d922b5c4e28d8b02ee23ec45c8dbb05b60b544b880a905ee0c4c147895703021b2c4d9800f197e0efc1c3838906b20d6c0588ac30aba0f9c40e8361109e182433e85b10b21003e01980ab1042283c357898902ee0b6c36589b301521b2456b87cf0fee12fc1f3800f18962802215c38b0d860546616875c801f02ac410817700661abc4c48a0f06c22a942c885b1025e18246568a07138a031c16a831312ae06041398dbb12e20a3c17b866b0d922b5c4f78d8b11f622e434a8641001e05442c0884d10a614c41ac8b17103e34846014361815620840bb859282a309cc32080ab138a255c0c0866b141e1b2456b89ef1b1623ec45c89370d3210aa063c2730cd602ac4108a0f00661abc4c486c902ee031c55283610b26054458843618156283c01986af1312001441080c7154a05dc115c3fd0b25031e0558a0f0d9600cc05589b3018e20843578989141e267c13986c915ae27bc4e288fb117224dc34c86971a1614bc3638873140e1ee441e86431602176c75e85f8818f02ac01986af131205dc507837f06c2031c19b88ba818f0dfc06382da80770bfc1c2828f102e1e043e58af71c8e126424d8ecf0e4e286c01d81d5040905de0558a0f04e628840558a0f181e09cc05580330de608ac4d986af131220840e08971034a23ec45c8937141e1a6c34c86970d2a1b2457a89ef15ae1b9443987b9107a1da42808b010a06177c6448437086a05da265c3031d2d0a8e13980ab00661bcc4d988fb117224dc35786990d2a143429786850dc908ae05588e883bb1dcc421417782321cfa055c0ab1a9a1b1c05580330d5605dc4de8d711a9a1b2c4d582730cd61a6434a89f518da1bd46d182c710f61afc0ee84f70b3a25a419584eb0b5a34c43e441dd815600cc35582730cd631b46a686cb135627d434a8177137a0b1c439883d0bbe1ee443a8b1710f6368c37a892711d622a434c89f30132279c3128a7119120a8c3b48b010a062c3c21b843509963a6c08c8bf70e6e19bc0ee826c82ef02ac6a686c7015600cc3558d711a9a0a1c4f986fd0d9609cc4fa8a9d034616c4275885f0de613646a980d31b81047e34d869506960d24646811f0ebe1d84389822b0e2d03fe26f87ea815703fc05580330d5e17140bb84ef1281171601986af015635fc139866b0b8a1b1c63c45c584e600cc35780ab0de621ec6bf8695116a1b920bbc2730de600cc35780ab1afe22d401986af015635fc44c80330a1a1e4c01986af015635fc139866b0d321a540bb83b10d8e261463c872b10e61ee441e85010a0610d42e286cb12ed17161398c8900661abc446890b119e177c08c81170b8905de05580330d5e25e46bf86950302155c40b8a670d9637d207fc0ab1afe1b1c01986af015616942eb898509ee05dc020897d128235fc13986990d2a1bcc38584d910ea21e43fb8891103e135420186c912fe143457b8557092e03fc76f842e8b4b14d44be41f381be0c0c3ff8b07184d05de01986af015625f427b89411afe09cc33586990d2a07cc5e186c712ea1b2c4bb8c79072e) (q (ReplayFast.packedGroup 6 0x7e468241d5803626d20dcc9b513661bd40b9c01b1361052654b8aa680fb0fcc75f406f8b62243450583cf001e275403789f9142222bc0a489e31abe05cc4cf8acf0efe1d7431f831d062227144ab898916ca0d5c153807c82e70ab41cb8177073a15843b04149882e2b2c2398b5f0c7e267c0e682ad072e287c37d887510f21eb440f8b3901a613b427189570a5218ec0818a8315ae155a037c3cf13aa003c2d8890d141606e44b885b71402078c0378a0f0d8e1b240448a0713de04b432184a900b204bc0a4899f055a0e5c50f887510e61eb43b68c630f2e1ee42b7854302e6278c20b80330b5638ec0e68b3a82e7190c50f887b0d7e21cc3dc887511221eb445c88fb126e14fc7488957064a271443182ff17220d640ea83bf12610526044812d06fe1b244f78a0b00de25c4486857512ae05244e2816d851e10aa0a4c089025a0dfc02c830f1a82338c71d8149013e09c41f986d50ef501be6af8d57082e2b2c27685ab059e09ec020806f1bb63a84271848902ea03d2037c4170b562b2c13d82cf00de180407b81730b1e163427182ef05a20fcc0b680a683c7003c486833b0e22357c6ab8417159616ac167827b182a0fcc07a84e30436376a0dcc3cf13aa003c0dc821b141628043238d61121a281c2b381e31ce20c8c188899f17660ab443a8a0f0eda1b241d741e39402281c2b38a0b0c8e35844868989141e1b244f784a915ea307a0dcc1fb0ae20f3c4ea800f0b62243445c88fb0b2e06e42d585a7143207340f5863f133e355c50f82ad072e21d43d68b3901a6086c5038ddb141e318c27186c913c627bc1ce80e30ade289c41b85ba8373086c2cb81fb0ae20f3c4ea800f0b62243445c88fb1416281c32184170b76278c6af8837094e06e44cf877f0eba0bdc18e8311138a255c4c48b6506ae368443a41b98ef2104c20a81fb055a0e5c50f88750f5a318c3b6856f144e078c04882f716d606e40f384230441150e2a181190be9078e2cb8abb0df6199c12d81e2879f0f3c3b0c21b140d1d7618b877e879f13944f185351416190c2f285b10d6a1cac43a887311221d744cf876107fe2b6c2798e890b22255c62c84d10ed607040dd80cb05a20104038805d079e116c500476b8c1220f4269890d067622e447d8a0b126e262450782a70d922a944f78297025e12bc06e84d508061dac34b85df0bf22e042fb476b8e222e1c50c8a008ec316c44868a0b13f2284445785610efe0c4418b8989141e271435682a70d920e2c1ce89ee8ebb24340bb82dd09a60cec27c84f310a100ee37c803a8b3f1af476943b58dee0ed22acc59f1c9508e637b855883af1aac0eb41fd803a08e20f0c6bb03c102ee35680ba809301240fe40178d42005a158c6ab05610e26692838887e31bd41f846718df219c20dec6ad037916b627885ac8eb30ec43f6473f8dee293a393c6af188d1c6630d892a88571bdc21546498abe192207fc6f701fd1c5e6a78db28df71adc59746d38d661f0a361c6b717891a2600d8df68d0b1bd45f4467f8d662d7201bc2ad006d0bee35d82fa8ca7159c32940558d6a015232fc6f70d8514de35e85368c471abc49741238b66359a062c6b5110d01c6062807081f3048c03840f581ea01c205ec0bd00e102fe05f8070812302440384011802203e230dc01d094e12e40078021098518164aa8947127e2bcc4a2458b8a1a391222fcd750702117a2c4c6e518de35f2060c4f10c3e186c6ae800f0c3e03043678dd68a1313dc4aa407f859a27c44d08d9912b227943d880df0a7e01fa265c2f3139d12466c089c6887f220c4a389610606263a1b7c65f13c9030636780c083ef27fc4d689e912d625444df828f0855030630f8623152e188430d8c7b087e16241b786c50b161bc42488373064a0b5c06081f71a9e26d4501897312b236944d082ad1c52132a248cc7b16ea10fe1938315087d11a64da89a113ca25cc0f9895884e30f4413883ca887f35645018b93165618121ebc7a913d90f3e2db8e7112e10f0604f82d680df002c332806e84e309c440142eb8b86043465b42d38192361a11cc5030a0204cc1eb8a24844f0dfc16b41bd854a06c463b418988360e9c2d5863b05d62a22094ca0b0d6a13ac4f040cf8fae1f643c58737144e012c0c48531096e1da2051c227128625d4183898e814314d44c9407989ee028474186c91b0601e436486d11c41028605080990da21b242a686888143026436486f11542356203cc0990b9a2d4c19580a100f21244750842708262cdc03840798142028c364809916a6173416987070de20cac36880790a12334c09480150efe361423384690d09028e04c8b530b9a08e40de8059019e04a203cc0a1014601e4094c3cf00e101e605080990b9a0b4c378832b16a61b4436480150efe04a403c86851a2a3a820dec43f0471028604c81bd00220f0444080a119b21b4436486d30cfe26d2369c6c9134119fe364800f0d6e13ac76089591a6619fa1e0c6c901322d4c2e682d30e0e1bc436883c119e61a262758685975e34cc00788d110ea22447578ec112b2268433fcd91150e27920dec0990b9a0b4c5a986c900b606f469a83730e0d19f66ca8d2c8cdf0f441e48169113518b62df8088891f328c6d543cf8656285a11cc48f04720f3a247c48f0cce384403b8eb08c4b156c5a787fe8c0b306450143058c0a) (ReplayFast.packedGroup 6 0x268429f8e91164a2aba04fc3d707e20c9c27583fd059a175c71d803b018204a404f8d5d17622ebc51f86e5080604921fec3f107ae13ac01d80c109ee026404f8a09134228344eb895913ca037c26c409f8bae0c9c64e81c3013e1dec0f584650c790fc601d800f07e21b442758d5d1a950fc61f8803b018213dc275861a87e300ec6ae40c1807635741eb80c10076003c27583f08183175c1938e3b087e03042c7858d03860ff41f983730d0e017221fc5d7064e38ec21f8a3f08261084310877a887f175c1938c9d0386027c3bd81eb084a39543328a98813f175c1938e3b07fa0fcc1b9805d013e19721ebc4eb09ee0f5c01d8d59001e10fc22686d10c3727c450689e51412015443a87f7091f21bc701444d9ab2352a21fc3d70076356400783f18d9e352a1ebc5d7007611bc27b84eb02e100ee365803a827b21e440f887511221fdc38f861b173e057c15d8b6f0e81023e5b1897c80771b2401d85d7001e002427b808f0dfa0b2c09e810109d60b345d886f303ef25bc4aa899d03e6278209ec4eb175d023e007803b001213dc2ae867d02021ad4275800f089a0b4201dc6c90bae1b2c363800909ee003c0448b8906fe00ec596859107ce0b6c16a80a9064e050c2ae84eb059a2ebc1eb848f10ea1fdc3d684c31c7100ee2eb80891712016401d83f30b1a18242eb86cb0d8e04a400484f70082003c36a81a314aa023c2ae843f028613ac6a781f70c9a0f5c1668bb1027a3b242db83f080771b2c2eb80890d8e06ec5c4837f09ee027c6cd82d70cba0bdc0a181a5025e00242ae84eb07ae0b345d88baf091e21d443c8a670eaa1eb4448881f192638e47498ced007614344b389d9132a07cc4a6403b976204c42ab80f103023b244a1803b12991cee41385508d47357422f4011864e0e9c3518b4100211a8e19382f1199613c441340118022388a2aec55d1b0518863108a9706e61a1e04f8d9a8cd306041858108875714fc4dd43a987560ea400544df8c9e140206cc0dd01b2287224fc6fd064e0ddc1e483d102d20f0c0454443866233ba0f5c31b181a3a94209818f19820bb417781eb00150f16125880114da1c7a199c0d3022a029a094c669066614240948a0d0d921a1c1e2899d0886278406f853f095e135c40487b3075e31ac67782f7184e127a221ca050cd218fc56543c589e219a41998a0d14be1b2434381290a123a7c36580090a1a14bc22143338c860ccc50441e78d6a079c52c8546866713c427b86c90d0e3a7c1998c6b0dea190c5028a951c1e14bc2868557102e208c53386bf0d9637446cf854d197e25b2199c6c90d0e190c50286690c7e1bf467781a305962a8417b833318f2266c4b68a95054a1a8c74f83c513be137c6598c6c878b12a429f83c48d4719a437e82cb140a33bc1998aa10d921a1c2738bb113be12bc1e2c6cb07891a1e4f6864313d5111655e8a6d088a160a33fc6cb001119a62e58a048c5b2c1c66a45458c8621b2295c5cf15f509c61bb827105a9133e511837d1446070c16d8a230386148455284cf0b25014e02d863300a513264f685091c9a261a244c27d1b2d108e25783ce827b25844dd898f13722704257813c882b006c4fd43cf8d7a33e21e0c94d016a272a1d0c01b13410d866b58d4a85a325e41b08910855f0e545ee42698626330a10dc6b517b507fe3458be50cd107565958ac683730abc3a7418f874a0e9c005417399ee28e20b0c5550aae115458a413b94f20bb2083c9b3001326d410d817309e22694083898d09ee251425484f902c226ac09d81d51362122444a891311ae0bdc18a831b063e25dc57684c91346257c05a87fd0b721e9c0048a7282e713c44d284a909f205cc27b89450b9633bc27589a3176205840dc81730b96041c4c684f1134a003c24480fd03022b142ab897710360c5427586670fee3ad434384c082c306e4083898d03aa13c44d2848902e613dc4a289b502c21bf40c789a312ee39644d484a915bd05864da8107131a13dc4a281730b9613ac16589a713461b240b089a8837305cc2e58107131a1bc416583cf13450586083898d09e226942448a5512ee0f3c295891c827705cc0b089ab0d46041c4c681d5136213c44d284890b2e244c46b84f7128a1bcc4da818f12ee1c6c09d8422831f13dc2df862d062a30c45c48e3b008201641bf808f078105862b08414827714d4351869d0fe629b4533879f0a8a206431c8acd02c209ac2ab800103020e82083c1730b9606e408382d1151d041e27889a509ee251427589a71b1a0b745d68d3d091205cc2cb891311ae25dc58580b505fa2a043f987fd0c4e1e7c3ad87a70fa6323c1348107027613840c7873b03fe1df2168c2d1037326d44d184f709d6269c6c681b90d8e07544d889af0d92190c03589a883531c7c53688190351199e18a81f105da291c2fac16f0021122624484f11349150e0cf81c48913143410d89b482e713c44d28099135214340b941f98a5e2d640fc417389e2269427b894502e602644d4800f135a13ac4d38bb117561bcc444867e884713ac4d344159cda26ba0c5c6b9178e21d44488b1709b6062c2d043cf8df205ca1d7c83b0a6a2372192c52f0a1a12a42d986f30cfe21d43fb843b097905ce0b989b485a31bf44da421b8d9226a20fcc52f0d6616220f5c1f10069079e1ca8ba482f314ec0bc41e38b86))) (q (q (ReplayFast.packedGroup 6 0xac387464b802600ac3a344518056004c228463d80561c4a312c02b144d188601580131435186e009802b0e6d161e01580130b0d01a6015801300d117d600987328097004c025458b80261cba26ec0131455136e0098b0e893f00ac3a0447f80262422232c02b00262c020efc01303bd117e1d78940889f14d44dc43fd85e217d417643758a122efc4f042a18aba3752128c98f0df20e844ce4109923226ca041c0bf05ad00c61e88251054100ae01588fa805f0c5c492402d94c6198c666402b80561e7c27588e30d6a00b2015c02b11b600bc47785cb0062233c0418a8e806313ac47185350d6a00ac46d802f11de172c01884f111be092c40487b311fe33bc52f82f710b1020e01588db0dfa23fa015c75106ea234c0158082805b00b4018853509b500ae015802d03020c04084437589e20ec43a8802f11de00ac0168375119e13dc18a88c70cd2232c22786cb0b590dd627888df0ea200b455b8082805f00bc47d4303864629942ea81c106ea228a017c02f09d6238a043cc91037e288a017c031005e021c47384af0d7200b429f84dd100a20d42d088f30d8e23fa043c6c911fd021637986e4810713dc4634081802613543e388010a262af45368abf0045018e28689c880c32bbc4e5405f83da33cc1888a78808f1784673404593da006c4f74043943e028437240139276127c40a89370086245c37e808101320c0c166891f010a004c4838083010e14d43128cdb121d010e49b86cb0762020404c89231236006c042805f00c201140318043008e21fc041850d03f10c0e2758936810b24dc49d801b0de624ca040c93b01021bc449b8013120e006c55086211265020649d8013120e24dc2e6808119de245c365891307160214275891e810b020c043853515922b32040c013120e24dc042808101060bdc195833506620c7c4858903122e243c1c882a5077a1f3c3aa87ad120a247c2738e7b12350b6e26784d10802001416d4273853a0cbc516420f83820822009c013126d08261bb8d3e840b1b1c09440139276006c49981fb0de6004c493813189e2027a009c05f00c201140318043008e004c43f893b003624cc32385b718122124533884d162e1acc0fd855f177a2cf40e6890f0262242c356891108c904c65f18c98802724dc22f8045008e017c0308063008611fc7438273034a004c09885b90c3504c60228063008e0184021805f0e720214043820f0f0a213449d801b126604a430586768027172c17b86c50de2004c3c4881f026224ec364852f1245004e17b8045008e017c0308063008611fc74382090b72080449982050026242a104c273034a02140408209039a11fc0fd8e9d09e213dc481830906060c2c485890f07fa245a262ce17038911fe0fd847f093e027c49b449f89e224da23fc58b126d09ce49b893b003624cc379893b003624cc22f827312160114031804700c2010c02f8739098a21344148527124e16fc2c8801b03f60ffc04f4273901a240c49d89370c7a117c00d86cb04e624cc4898917098a0c2c42a86bf1be2127c23f463d8b1624cc49d82730c431bd448b461b9266162e00d893a898b0114031804700c2010c02f87390cd604a404280870cf23024304860b0b62163c493449f86aa0ddc7248916840b06c40428081040a0c2440a447f870a2cb448744658d96244a22fc6c712750a461308290889f10743838ee4889b355c6b0831703da29ea21fc0f5014d10ee47d88b9143910962ea8ce6881f26ec645899487df0bf449088b287bf172467343d987b21404125844f07be11e41f787db081d099e5a282671519108624c852d0aa90fc626780c909a10eae3708c7501962a921b4c5310b150c9e206827188f211fc28041af92ce25fc32589a8829b094c0a6805c818313ac008809f035e11bc2e580c0835f00444e389e513420ebc14041a393720eac7494011813e003c00885b10b9602640b18d5d13ae21bc1c081a30bca22f44b989fb141a27c46ba8a03189e117c254855f10ea21cc43b88290fee2c5c3b6843b0f72213c64f8e6503a61314281850118a206bc1ed8479012e23020d1c09f0022172c04c8163070221bc4eb8d5d0b62003c4fd8a0d141227c46ba8a0308be2b7421d887482c70c9c37e84f7093e0ddc13882d515d601dc40141259762357450181eb1699004604f81a3064e13ac1f884f7024a02644ac82cd02c6004464c873b1555058e5d889e51aba26843ff889110ea1b3c38b412589ee13ac1f8809f0346357409288750fee22440b1866507fa34cc366836887fb063c56a4369859a07ac0548d9b06d211a20f5c86f059a21d43fb800f0982275a0b1c32709ee13ac0d1800f0b4e16a42018421084a209c0f58de10d9a2ebc05482cd176221bc26a84c11391049619384f7034613ac00781250c7e169c2d484030842109441381eb1bc21b345d780a9176221bc36786e90012058c1cb87c71325049609286cd17610fc604f81a309ee34cc0608d5502523574092887510ee21e4448884f103e22f447f897313f628344eb8a0913ca36444ac85b90a8e1bb476a8c64824b1b943758baf07062b52060c099001e275c4f289fb141a27c41928a02813f175c01d83d7018213dc1f8832709d638ec1fe82cd013e2eac6ae8bb11bb221d444881251996034c26b89e4824b25cc50689d7141225644f889e51406) (ReplayFast.packedGroup 6 0x27bc09e8437086614bc32f887510e621ec58b87970f721afc3b4817706b20d5c2c5898900be08bc11883bf0c7a05ec0b28283052d017e32488b90866136c21b869b06a2046408f8679077e0e7c500826d03b6172402f899e827b192406a83b11baa22e400784b90d361a6434b869513de10d421b84330a5e197c439887b0f2e1ee441e876902ee0d641ab848b00961e64358829304c6097c117813d0bf215dc39a41778c9222e434d8699051503863248c5681ab19240bb86490762375445c869b0d321a5421a8437086614bc32f887310f61e5c3dc86bf0ed203544ab80e105060a24116835906910a2626d861b073e08bc13681cf02790a0e32483b11baa003c0bd8119077a0eec6bb82f706aa330c4c440e18d3214bc34a865f10e61ee43b4879710f610cc21b84350c9222e4007828305120efc0bd811902ca038464a40d58d32192429786950cbe21cc3dc876910f61afc3cb8433086e0ec46ea88b90d3610ac0c0838705120efc26d811902ca0d4406a834384621892199c16705dd00de43a87ad006d047e2198437023e1a5c34a81190cf2045c1df86551c85021e2ed8521154a021a12cc25912f10a5e06a8956823f192408f865b066618a414b4333823e16c456d800e852f364c037425992ea117c4be41e780120e2c38e8604823f003c08f84f11b5d047e32d800f0c92047c4fc8971052e271439d89e311721a6434a86c90d9627bc6ea8d290d8e26cc32f84f3140e21cc43b887b12ae079c3dc83430d7e1da41c383be826b147c31783fb1bd9047e32d8649052e1cec12c835506e200144d9844b0666255c4e2838b13c622e434d86990d2a37546948181159a079c43a887310f222443cb881f09aa0d2c2ab83db09fa04d408f4333801e03244e2838b0a3e278c34d86990d2a13446ea8d2907ea2b3443a8873162622443cb81b709ae0ccc1a542598c920a5c4e2873b001e1d3c12c89e30cb6255c218800f075e267c1888db105ae288c06584cd0c6237b402e474f8c92362c03742598192096214bc65b0c921cec36489ef0d8e003c324837713c613e429f829712e222bc5058d390e8f255c00786cb13661bfc1bb89e30d3207cc4cf8ce3061e032c3a1c6310dc2288c14d866e852f19244f185b100da255c3a186f10dfe28440fe805f052e037c4cf4743864601b41bb8649001e01cc508872110fa05a4575407386ee01d4039851f0dc11d0624586208e77139400747298e5216e4435472992de16d44ff46cf9a162cac430465b941e1926278800e8b3717541888c30896712cc6a044bb95d2198c598800a88eb10cc34c85df08ca13f4070432782f61b3a06cc22f04620362070c69b09b619741a8822f0462186c070862485170d2c1a484fd08c908d62b386470d6611d4372887510e62c5c41e859b08f223320fec1290fe9020635982f105de07340404197893e1ba2001c9ef107a28f44fc879714da19ac03788b90d962bd44d980031402065c24c849b03fa182455285f9025e1a74352856d0ade04f45e6828b051a090c4b889c50692078c6d3413d8cf204f20fec9ef09761dec00789d515ae0f9c11a419795ea000c50086cb136627bc41e8a3d13f219ac03788b9032e07f443b8879109e207c339860909762b5c2aa41fd907a1ee437286eb0d3a1a7c1cd83990bfe074e3b483be832f183c6db884b109220f453385f90d3a1b9209ec4db0cba189437582b510e61e5c1a8410f8a0e141423e85110b15000e359866b0de601bc5e38875162e2d2447080030cd6043c50786cb13661bcc03788e1178e21cc41e864313f228f40ca89ef0a8a10dc30586b310ea2c5c43b884f0c921b043dc88b913c6065c257846509e62b5a087c6b30cd61bcc0378bc710ea2c5c5a4887b0d7e224447081cd0c8627bc00189e3021e25c409e89570aca0a5c4cf80d305e229dc18b89890e76271209ec5db0ae21bcc75c898909e6003c4ea8ad70279043e3798bc710ea2c5c321866b00de278c39485670cb627bc2578879103e21dc42788730f7222443fb86b303a6348476a819709e6003c4ea8ad7021e1c7c5cf868f191a07f20cbc9e31172255c06c82968007134c2728bc710e61ee44f788b9001e275456b868f0952140449a8437013a065c19380030fbd1cee38e890c8e7325c470a899e8e6f0ebc4de406780ce282238cc8750fee1c6424f473393b227244be8e4d17f90f8e1b183e28e5f2f5c4e7472d8de604f2040c38301011c5e31284da882b10544fb443b8c36136a040cb1d111500ae01580808027004c21d413d805604f206cc02b002603620b0c02b00260582067c02b0026033a1dfc01300560efa0fec02b002607f2115c02b002608aa024c0130091122e009848a823f00ac009811e82bb00ac009815c802f004c0158016800300ac00980008e2700ac0098cce880b00ac00984048b3f00ac009859e86cb004c1b241e18026078205dc02b0175156600985588cdb00ac336470f80261cb21dac01300560ed211cc02b002608e2386c02b00261d0a0ebc02b0026075a158c02b05611b3e015801316190566009802b02b11a1e009802b0e1919e6015801317ed0e7e0158013073d055e015801302ad11f6015847c804700ac009802280cb00ac00980648cef00ac00989308cd300ac62246658026310a32ec0130056305a058c02b0161000e01580028c9b)) (q (ReplayFast.packedGroup 6 0x26443789d7000e12a403089fb1406157c6ba80c11b0613dc4ac85c50e4a1c9c3f989a1054e1e7c4da804d01a61e3a060c4f113ae13ac4f28099070221bc00384a900c227ec03c800f024604940268acd01a603047418eac81830e0c559407989d613c407d80611aba1b4403c80c106c1049643c881f10ea1ad427889d7001e155c27b88bf12b103ee4f284f11b2228344eb800f00c227ec003836f01f621bc6ae8325140615344d08e4102471ad4400889114da21d438f84c107d2057207dc9e50d6a283427889d70182262c27b8959016a049427880c11316275c27b8959016a25cc03089fb000e27946c88a0d0bf6003c1b786b5061200ac20185cb01d635744f284f106de1ad40f586e481d718fc2d340a590e61ee443a87f70a2a1304099850280f31b3403c407f83aa309a033c9c701f6275a030c4eb00ce0184052898b09e236444eb80eb13422794699807f09ee25642348af9118501fe03080eb09ee3a0c0b8406189e203ac4d0806713ca027c27b895901be01846ae804d100222445368875159a369452086d1091d01864ac89d71342279435a89c71d5a01844c5807f15161b441ab800881d713c4091831513160c7c03380eb138e13dc4ac89e50d6a003c4eb8d331b062474080886f0da226d2091c06701d6271c27b895913ca175c27886c513ae1bc43838d33014a262c48e886f01f71b4470d800881d7322c0f1813080cf279435a85d701f613dc4ac80670596322c37884f1189e34cc007809913ae1b94075887510f222fc40f8ae680cf271c07d84f712b2280c4f285d71a66360c24884f1001e02644eb82cd15ce03ac562881b102e262c3fb8a6708de1c7c6a383e700cd03ee27b89a113ca256406f81711a6613c404c89d7009a03ac4618891131621d459986a281d713c443740b38c5635ba057c05d06e6053c16b4061838217345e98224809302bc05b8716808b0154447403d863a03ac17840378c82233474d8c510cea033c04640238442093c1114007800e2dfc4e5400793e2008c4ca86b7007a1b2c00483970d8e011400d800712ce00dc4f389eb0d0a058c4dd403d93e201143798037000e008c4ca86b713ce1aac0bd402389d62ec44ec802313e21ad401b89e70d56001c022801b0de600f40b1817a807b27a402286470de6006c0038967006e279c2da86b5114a26ec01e897f0d960c542c48e6b010100f632386f30d6a24e40eb8238804727645d884b9059a00dc4f3800712ce172c27b894d01660bdc18d8315137615744bf8061007a0f040d8851710de034c022876700920e0c17a81cd0c2e1e0c55e8a6d157e008a024c00712ce32fc02487ca816713dc4a685cb13b21ad45d884b90d8a1bc401e80d30166011452f86cb1376001c4b3800908f634ac3f540b38de22ec41668007006e21bc0598707083a0182059c6f10e022b440088360807b27c44ec804509b2229a003c0070a9a13dc4a680b3137613c44e5899505be00f2024c6b514ce1e7c3758bcf0495001e4f489f1016626ec02286f90d66191c003882514ce2d9433f400793e2011432386b309e2272c27b894d016626ec37c80070a3200dc4f385b30abe003c0fd88a501f625fc19586cb09d6002423d82cd17620b1c2528b2110e621dc15982b5109e1114024871281f7191c35986f90a2e14642d9870d024621d41da84db0932154c5708e3f072a186a059c9f1015b0cc42f18cee800f001c27889ca800f3004003897f13e21b2c19580ad08d626ec27585ad13b20ebc4ca40ad807a02b42698bb0815b27a4003897f13e21b2c004801b015a21d427589d90d722a7437886fd18dd02b64f88045006e279c003897f065600f458b88910fee20a42d9855f0d56229425386b90e3e014462f8bfb14ba0fa405480ad0166037416c8559034a2dda003c5e313e2110c15b80fd097226ec07d87f30ffa189c3ad87a709d627641668007132a336c5d886f115dd001e18380b5000e215c1d98b2681f72a0401ec4eb13b100de01b803d13761bf44f8403d93e200dc01e80fb0bb20cac0e086df14c903ee01b86f107621b2c23d84eb13b22b3443d86bf008a259c65f8c00807b13ac00d8205007a27a45d889d912fe01140af817709ea0b3442d86b50762265407d82a505f22dcc39f887508061eb45698d0c82ef16fc4a683af1d6a26520afc01b0762042a01ec97f00360ec401e810b89e20f5a01ec0450c8e276435a803717621bc42b881fb09ee00f443a8084807b253418381810fee1d544488b7f13960f0448e8aad0216145c0af803c806f27c40be84f7129a05dc4dd84eb13b20c041c886b7008a1b1c36586f513d6002401b8ca282fb26545e189f1003604c20bdc6cb035d05de1d8817b13da01142e88a57081e05dc4bf417b972e19ac098417789e213dc27589cb10de25344ec8bb1118505965008e35003627fa09ec14f044d015632480550ec1047e06684d080bf1da4591817c80ab1924507805f0c921bcc39d8d2913c622e434c86c90d9627bc4d98435086e10cc321805510e61e5c3dc883d00061da42ef865d08ea28c202fc00f09ca017a070c7e10431017e32489e300be27145058431001e03845078daf0d92011409a837700ea34e429f874712e103863248a0b001e0f54507405f8c9224341c5805e81ab08bc11683be80bf192450588b90d321a5406a897101c2) (ReplayFast.packedGroup 6 0x5c00d89e100c20024450832b09ee16b44a5802b14a611dc18081810df2298443a887910f61eb440f86bf01b6156c229838d098e12643a04039802e1574278801b007216fc044812d06fe04dc53281308073134c27884f70036076c1668007001e14d403080090072270c4e983750a1a00ac04a83150cce206c3fb8051015216b4434403989a613c427b81db059a001c29a8061001200e44a489b70e2a00ac18a8c110b5a05b44b1403989e2172c26984f700c200240ed8007059a003c29a85970a1a05040628ca90082109c07585ad0d6a048c15e80850056068c3fd80e310e61b0c01c87b907b105060ed80070a1a13dc29a89bd129e04cc5a140c583b6001c26984f109ee0b34007850d0b9614d426986b5024604cc0628bcf09a904de35a855d001e14d4269806100120bdc195832d062a00ac0a188d5055a01fc43a887910f61fec0a080df01ca1fdc3d68891103e1afc253824b128e142449f81370d862e7c398886307ba0d642cf422788ee005a112c4a904471b24003422180c200241c58cbe83f304641a641a183420932088c11115d5064e49f856512c9028e0fd800700c600ac16686bd03be298443a88910f5a135c07180e50ff621ec35f87a1001e14344bd82a5168e0be45b4882b0146064c06b840483bf14344db40a380561aec2cb8007001e028c2b488731845028e5d882cd00561adc27b8c23014621d43fb87550f5a22442658c930e6607e426b857303bd07e643082e31d1e26e20f9c4af0e46135a0f5c01b002d078e363801683b71b2400b41d7802e006c394841513e616dc4b4416782ce022a0eac69900aa14020e5c87510f2224440f802501e50316062850d01e504ce35a881b102e2244533821b179e1b92013c133004d047626489d281e31acc286852f09ee13ac2ab80f1117e0c944a740c58a1a12e400786b5018a21d443c87f71122207c38f83e70239007e00e801f058106be21b84330e2d05d6322881082e7090c0a8416385e2209c665415189ba1fba0a6c45309b5024e04b809282970c4c002857517d502fe0f88869153602fa092c125087105261878a39150a0f1c07b8aea828f0c3c1764007800e27ba08fc29d06460f2207cc0f9023d0486208843c8227099c07781731472106c24684e2817b0cbc05e81128187005c50740298b822b6c014861f02a100a60148ab507fe17042788ec515b606bc62c88ed0242030c0e5411f823e0d4a090c5c107fe00a40d78591082605d41098d0c8053170456d81630051047e13a823680531704279804109e20ffc762859115b605d401486330c3e2a9451184d10196030c0a68147023e048424983390daa09dc1d283cc823f1394278802909e6364c36586c910a100a62e084f3008205d427883ff1d8a164456d811f037607540a486010e06032c26880290296051416b80a70b520ba468b8cc7079a0cda0bac3ff0b822b6c0ba8ebf090e39520eac5c107fe16440dd8ec515b631646f584d11d163afc038411f8b8213cc1ff8ec50b222b6c2a18c1503aa31646f5811e83ab170456d86010b5106be2e08adb02c718a40a8c4f1141d04862e0813b07fe3b142e0859115b607b40f8854309e6010409080cb00e2116c02e40fb8b82105c07b80f507e63ac41f240ad85b613342c940a1853a0f243908ce702d2198a01dc99f005713c405689a10036027c4c889a1003626740158099132a12a427580a101f6263c128803a81f700ac4cc89971322268400d84f7013226542758d250abe18dc25480ad02c61b2c4ba8e09131a29d4151403b932a02b44ae84f7128618dc5a1881910461b2c3dc86bf131a140c65f833f116d00ae01583a10de62672015c4eb13420544015828712e900ae4c984f11322028427b894313421b2431b8995001e0e844ce80ad12ba38ac54087f90ffa29b451987a710322bdc24b802b0076265a015c0b5095216e40d8892915fa00ac1f380fa82a30e844ce80ad12ba263c14784f7128626840d7899109ce264c365898d0286054448a41af835e26844c783a10d8e2674056895d132e16e427b89430d9204a473a8637105e214c275881f01422d0a0d7c3a1021602b627884f7128602b44d08ea3131e13ac4c980a103aa2644365898d122a21e440f81af1685075605686f115420942056c4f1132202644ca8637015a263c27b8943030209444d0801b13321b2c0fc40ad815a26820d7c6c90c6d05f620083f082f717942b384811dc228020bbc00f13aa12a45c341718d2e01542fb406980d21e6a0afc4330a2614020aec32f17cd04ce52c821a824b18f43f2409381260b8208ec55501e6125c509824a81f7100c60640c1890612f204ac5091686270a03cca670dd5019e04a8133023901863658016809b10dc219822d0e2d005e140804d1b06271c03c84f1002e10744c589d700ce001c43783811605013603c84f1002e10744c585dd13ae01844fd88bd09ee256427589e51b2234cc02689730182343c4d040c183e60d92026ce8300f1005e27889d70132001c25480790bba003c03089fb10de0e0427589e5002e262c52b8d83024604940268acd01a60e0c5558eac802f13c44eb84eb13ca02641c0886f000e12a403089fb1406157c6ba82b7018225cc6ce85b514e60fa427b89d7001e22f44ac85c5016a1c9c3f987c7148a1e7c2058547002d030627589e509e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc5e38de3147900260048c9682f700240bd4177801205da0bfc0091ac905b6004873882cf00246d74165801233820abc0091a51000e004800282870024226410980120422009c00900250506004848080df0024037413780123172099c0091b9104c60048d56825300246b0411d8012357a087c0091af5042e0048d9281ff00246b140f380121c42078c00915e903ae004897081cb002445c40dd8012271206bc0090e1103560048a068177002450540a380121c1204fc00913c5026600489d4812700244c4408f8012255a03fc00913f1018e0048a1080c32fb4257809b191a1dbc3b985028073002450040318012267c77689c48057002425789e2804f1b1c061401f801222e44d98a070236045c0d7401b86ee005e26783aa802319bc370400989e2002400881eb013d004600f8c07002d0026278801b00c6007c01c84eb00562eac008802701320b34007801f00c200242ee801709ee2ec4080807f00620de41bd8cc7011e0e0c04986c7170604a4590409380c2002415386f3130d023e00f831b05de059c5a84031803e0c6c04786c70dc200c45d3808b074e0cca047c66f198e016c44e407f81320b3400f831b05da0bc41c180d300fe023c3798ef0811f0264400889114da21d41798e63023901fe04c8007001e018400489c90e5e25ec15381f28023007c0318e5f0021018e00f85e30073297c00b402b803e0c6c30e8016803713c4275802b002e2ebc278800f003e0184004801b0d9213dc7518287059a2ec40fb86f3020100ae27581eb002e13dc10b809917620b34030800900560ab45d7800f0d861f0440086f31839009e00f806100121bc437e8d10803f157400f84eb137213dc4a380270056037c01c844f12f201841f78008803f009c015806100121adc00f88750cbe018a00fc4eb044e13ac00f80270072018427b8182803f03c403f802700560be4356806100120d5c3d08b7b03560e143d686b700722c2c162809310c2007c0f58d9501aa07ec275853501ba2b1c439887b0d7e0f8c051808f097202ec25885630419028e013802b01e20be40308009070a07ac6ca8357158e21ec35f83b704fe1e8400f807f0d5a2dec0d987ad071e00e4585886101ae037428483e3016214d40e681a50d6e03542758335043a13d42e680ff0132028a03fc07f004e00ac27589db0e6e10a203fc1eb1b2a009c015806100120394459807f10e90396275822680ff009c01580f105f200e40308b0b0f5a21840e687a100fe07ac6ca800906ae0e1406a84eb1166060c43d80f30d7e153a03fc02700561adc0f58d9501e20be4030800906ae0e1406a81fb00722c2c29a80dd158e01fc284887510e621ec3fd80e501c62cd43cb86bf01ae0d2400b81950d92001c257889101d5023e563887b0d7e0be41ab80d710ea224403f80e301ca1adc1c2808f094e03aa079c5d900c2002419a84f5043a003c0d28b7a81e3009c01c84eb09ee096206ac64901a903ae0f0840481ab1574013802b0072018400486b70201009e27584f70aba13c40308009004e026400382cd01d60a9c00781eb17562ec40478c6f01aa143443a887903961db440f87fb0abe127c0794027804e018e0ed8006804f018400480eb09e207ac27b80270a1a077c0318d891a05009e27884f701d607ac0308009004e3624047c9b71a062722013c4f709e213e416680610012172c07582a7001e07ac01c80f10de22ec433e810b011e2b141c586b5026622143748027073a108438c410b89e2018400485cb001e00e475a82d081e313dc27885cb01d6336c2ae80610012003c01c84f9059a0b44030800900720c140f580f10f9e079a078c357054e003c3fb87a1097a1d6447282c281d700e42d2897d09e225ec0f58bcb12f2003c03080090d6a1fac080887510f2224440f863901a62a4c04c800709ee14345b640dd871630ba06ac061001226fc4ee89511b7e328204ac679010901ae0ab8824807313dc01c4043895e07cc3b680dd107e010201cc04318f600e2021c1eb021600e60f1803900c200245c18043137e2544035802b1b860c040308009055a13c4275800f0132087c1e789dc80d700e40f1804313fa25444f988ad137e2e0c030800900d613c466d84eb0132273c10f86f11a5e001c00b850d1686006c40b812913fe182c0ab406b807227cc00b803912d6078c4fe89bf0036059409489ff01d639e2021c03903b6001c03584b900860c5404a81630aa2209c27583fc812b005c00d84b9001e001c286803900c2336c27586f117622eac2c4887510f2207c07880948087078c0ed800700d6005c00d81290972003c254803917060184004802b055a1aec3b6887501aa2a7427586f1008503560ed800700d612a425c800f03c600ac35d80391706018400482ad0ede1dc43b18835002e0354275819280d701ac27881e313a226dc4a489cd12c6005c00d812913a636243058bb701d71f44110406b81d60c5427c81e30072018400484f119b613ac4e889b7139a005c37889c917e6006c458806b0316274c1c584a501a616646e040eb89f2078c01c806109e213ac4a482cd17e60e2206acb83003604a40eb8b3c818b05fc1934085821e143c282403989d600e2020c5f901aa17da01cc039008225944dc8017003627840308009071613dc4a586c9197e2ec43e58a67040a2bfa020c0391372) (ReplayFast.packedGroup 6 0x1b8428580990d96041c11180f10c26184407280e106be136c00f86570bd609e41cf865d102604643c98350803f1ab437f86e10a3e1b2c083822301e203542b0801f1a021a24098802a803f0394365810706be162c26d86ad056e1bfc3708a230536142c11180f101aa158407581b1031a045c3dd87bd0f7e1e5c420877310e617fc21a865d0dde1a7c2818119003e186c0e7873c831b088c118833d08fa0a545904117820e035408b8435146e210c420877310ee1404282869f067e1bba08bc0e50b16136c08380d50ae219741a8811b0232186c12d81c9031a11f40d78a3703ba1402070c6ad0dfe18243708a230536147c28586cb020e088c07886130c22158407281f9040203ac0d880e105861e8c3ce88410f6e1e5414584350bde045a070c2f7079219bc1c180e109d20472100c0e51a021a2409880e083f3195c2f5827916f2045a0d3c0990d96041c11180f10dfe184c308857101ca18241aa86dd06ee024c0b382a7052618fc32b85eb022e1efc3b981a707be03aa08bc34f0692045c32e41a7836217a42f586590cae0a9c30986110ac209e428884dd09b6197431081f902321eec04287a1034e1cf410088928527026414880990c2618440728293052b139408e41a790521e842c181a705910a4e153856101c20a8c3b6839907360a4a045c5710186099c04c81350d96041c11180f101aa184c308856101ca1824094800901160d541bb809302ce0a9c070839907360a44151876d05271dcc41f8769077e17fc1a28506852312bc141c4e5013d0386377887316420a0c3cb8c39096e136c1a183488117002409486ff01aa1b84511829b011601dc27781ff085a0fe2045c6ff0dc2288c14d852100721b2c083822301e215842b8829100f62f942d880e10526022c1e68b1b0706024c0b382a7005713940158b20852734e427483190126059c04f83c9054e12bc6fe40e18d96041c078803b113e03841e683c901d60cbc04542918dfe1b84511829b0a42142c01c86cb020e088c078856109ca027c2578291007604240f1839710e62c843dc81d48523063c68e41358186088c0618099026a0a263658106850f0dc413441358a5e0a8406e80d50c261844072838b026a21cc32f86eb0d3e1a8432b86590bd617a4144827586920d442458286826b03741c580d50c261844072813502c31ee43cb852f0cae19642f585e904f2144426e86210232141c3538350826b20f43dc80dd071614bc15080d50c261844305856101ca1bac43d86bf026a17fc145822f0462144404285f506821e6c279808f098e06041858d44826b030c09a86d90f721e5c06e838b0a5e0354309856101ca17bc147876902c213f41a882b5056606ba0b0c055054214bc06e838b0f2e0a3c361803b0dd621e440f87b90676140c13a834906ae024c1348b43011d04d615080dd01aa15c413380c30c2618442b080e50c121b2c0788223020e0e2c09a86e10a16288c0b087970f7220f40ea82790dd621ec35f828b0bde0a3c36185030ed200ec08c8275077e0d241ab80931c0e09a40758387011d0a3e35384ff06a10a2e2ff8501046212d404a42798cae19642f485050232045c21d416181ba041c1c582a10c26039440c88730dd6195c32c8160826b037436581070716088c07882a10c261844072835504f2001409a88730cbe1bac34f86a10cae19642f585e906920a263df87730ed2141c26e82878232188209ac38b0c26184407287970506136c0fc81350dd507e62f581f9073d04d643d86bf0c260394308838b050617d43cd883d0c1615842798135011e10c426381810bfe0c2c1dd822f05250a0e3dc87970ed2045c75d4281868e141a13cc0dd020e0e2c15086130c22182c2b0857101ca024c0b382a7073a027c13b85110bea1e6c13c8abf0f2e080c1a48d7701d608bc2f584fb05261bac590887b025204c435f85a305ee0eda13cc0dd020e1f3438e8c3c84ef0a9c1c5827710e6197c375869f0bd617a41a48b790a0109de15387970f720d246bb8465046212d433c4275820e0acc00f426d8f7209b421b850084db1ee43e0868f056619e2133c0d50176182c03f426395ca2d0a12fc5c305ee1dfc0bf425981a6180a067c40d0fba1f7c326856b0b0d02365a4878710622c5c55e87b9107a21342bf85f7147a194c6288675086e02340c880ce84a300ec17f80ea849f2ebc04f803b020e05042578b7082f70264007809f095e14fc286871f078a38bc3f9840314ce05ec31f86ee827707c409d424d968a09e451c42438d5e1cb2067c25d019d048e29f812282270a4414a4015802a044a001c6f3000502862e480a0847313e4292423789f2111a095c4f90891049e27c812a800f049c00342278a36001a110c51d000d087e2a58006843b152400342198882001a10bc6cb0185033e11e80ce824712bc09141138626044a001c6c90005082e341829e81430c8c05040a58952029206cc20b01b1038635d80e0805b171c01642058d6a0db20fbc6ab064907ce09888d082bf04c446440498952057a00ec01d009107ae189826683cf1bdc15741e38d7608620f0c5db053103a62e780e88043008438941df804219b20edc5cf0eb9075e1888e7083971adc63841b3861e379a0d1c27b1bb5064e330860683170c740778a90804700fc2e781ed0a56008c6758bb88307281405d803901aa)) (q (ReplayFast.packedGroup 6 0x3892055c4af0155013e02780ad89e6023a055c4e9013d013e06182a1003e01fc02880d50c12056c04986cb099e038408380d702c201fc05580dd071606042be83ed06b621e4056881f009d056e061828901aa030c06e82a100a21c741c583570f9a1f2c3cb8a67069217ac07886ea815b19ac07280ad0492012a070c017000a100455884d0815b03741c5807f01ca19ac055804b098e08fc5ff40ab81fa0374018830b0b3603aa028c01f00a202ac04780ad01d6037407080dd054203fc0c086a101ca030c0b1887910f6207c35f804f02b50586014803882b70c2c0c08321197e0ee41ad804a827b098c25e40e1871603fa056c01f00fe182406180e10d96041c1538093038202b2070c0c301c2043c04940e18156026400f80c300a20374047818105421a84352869b00fe03543048ee903820024365810702120e2c5b28dbb10f60d5400286bf0776112c12280e081ff085c08340ab81fe02ac04c801f00fe030c3658107054e024c077c17d029502ae06181f9003e030c055805105420374350807f01aa18240ad813d04760914123823f0c1e02ec07781610fe6299c0b1c0f10dd1058630780bb0d4e1a6c30484bd07ce2d6c34d86a7097a0f9c26080a90c1200e41f6887b0d7e2d5c17b82b901263b0c51a82d906e207040f5810881df037435386a50d3603541c1813307260e545468c9b01de28e417b80eb05ea024c0e6854305520aac0aa8039001205843f98781097a1654103416194ce291451d8ae30b4217fc1ed801282b7014415086a70d36115422b84bd14da20640788554827b030c352869b0d960384083413587160a22055c1350126007c02880ab01a903d63f582888157030c365869b0542027c07a80c30d4a01fc0838109029602ac30780e0815701fc05580ba826b030c087c2a7051103d622a845908ae06a2025c04b108a1862028c01f00fe03d408782170186042408382a701260c6415982ad056a026407e80e506ee338c104814b065202a40dd808307a60fdc32680150e9a027c0ab82230d421a9c34d850d00a21fcc3cf879518be140c0ad80e6821f03d400f807f021e085c0838109054e0c640498cc301920dcc20084d0821f007c03f8217020e0a9c04984cf018503d607a80ff842e042207ac0c30d421a9c00f807f01aa18243658107054e024c1bb80f10446022c37086f10dfe02ec0fe872b10e61ee400185ef0501022e10481c3038206ec671830f06ee1b5c267813d015e004465a84671b6a16340b182f10b7a331a03cc6a10d4e14bc1b386e4803f030c14480c301e2182406a86110c2615c40618267003e022c19d80ff097215840c681a7021e024c09a80a100f233cc66c85c903da0eb407b848903de16bc07a407981ba12e415081cf0676039405f808f044614345a18819102e058403c41dd843e087400541c7895214343d58b42817f0c4c51c824d168a03bc5cd80be81431bfc1bb820919c6088c05086e1029e08e402d81c71a262d146fc41cf87060e2c6798a3901ba0c3c5428a51028d04d604f811d094e1dbc3b88c5f01a604d41c1838b150a037209ac76d101e039459082230a1a09e2087c57101fe184c308856101ca043c09a86570cb2073c04f811d094e1db415187bb14ea1dc47278c5f09ba1974310815b06a1073e31f8bc8826b043c0d386130c2204d4111857101fe1584072811709da023c72687fd0f4e2bf423980ea82870bdc1848a8d011d04d62b880ff0ac2039404f811d094e2df43b682a3164220fc53a8a371c9e11e432e410f8ae203fc309856101ca17ac09a810f0716037419e8383034e1a7c08e814317f2023c1008622821f08c42f581a70c2618442b08609039e1a7c08e810f06aa0d5c06e86ff02861b8428581dd09da023c57e886501d60bdc14e866e821f047415b833b03e2045408787bb0f42080c0a1862303a507c608e869f0ae203fc100820302862dec31182c905ee023c054801d01de0f4c17881f1014d080e15080dd0336080c047818b01d508060ee81f98a1a088a0eec7a514ea1c6c0e9c4ed011d050e0d281b1028603aa0e7c57101fe039459086ef0cd221d426d87f70f42146430a85790d0d069e098857101fe184c2b081a70bd208943b6880f044607262868500834f039409a418d8c12035430886130ae2030c133801f011603fc2b080e50252002409ac223022f12a4286876d1642203c1cc839b03a61402045c33b0ae203fc25c80d50ac2039435386a102120a9c049808b0012045c37f837719e20c3c10486e101e2088c285814f047209b402d88730dde0e0c0a3887d1a25045e2b880ff01aa1584070402b81a603bc015408b8ae203fc2b0808b01c3037415086a10d4e039407882230fd61434136887281170cec08482a701261a8435380ff0972039437f837719e20c3c10486e1014203c4111850b029e09b411c880100b6344c0e382f11bf2034c5a2802b8c72027a00fc57104ce030c06a8609013204d437f86cb020e022c0d386e114460a6c00f8109054e024c69c830f0021007e2b88267026a026406186ff0c12035404581a70dc2288c14d850b0d96041c11180f10c2618442b080e5003e024c69c8011061e04c401d839700561bbc43a88730f2e1ee441e81d505161db42f7828e80570a6c37f86090c7e171c345401f8ae2099c06181350dfe182406a808b034e) (ReplayFast.packedGroup 6 0x5fc01384970dc20dac08380bb0de600ec36380d5003e01bc06341898d8e007a074c0e9008d009e0bf816d00ee009c0ad80c282c70afc2c2415b853a18c437f815a80ef00ec03b809282271b1c0a04027826202ec049811300fe059c304803b0216058c01380d503fa05040d38188831b12bc0c641a7832e066e2798098832f129c0c6c4ed013d062615287c10eca1d8c609884b10e6209442086750e56287c2bf87530bf2151413081ab045505de2af86471841058e085806e82bb31041444113822615c401d816d02fe0bdc09880bb01260a9417e808f09e6003c04c80c30c3e2a9406a818709da027c0ab870b094e1364121887510e606e406980e30a2e1fdc6318bd103be30a20adc37b02b9044e31480c280d314ec29c86e30cf636dc1308069022503a613985e1053a09ec76d866101d1033e067885c828721cc02a8cc4825f00a427284f30186176c1ff8a15108e182406a80390176024c04f85670c821b2c08581071a8e21cc41e85f700aa088c1538bab0072039406a801f0176023c04f81570c8212bc02f85670085045e08380bb0c82159c08b8c1f041e024a08bc0bb01d616dc07988e1039a051a082c2c7051103fe1448095812a3b9a076c4a907161bbc43987b9009209b205ec4a901ca09b414440ab88320f92051c5bd097501ee5f0809280a315b4028407785fa023a028c56f0039013e0bb8222809703741508b42806b16dc075402f8a022c8c2ab402b975638ba00fc01f00fe18240158035012600bc0dd804a805f007c01580350126182403f802f0386012e2e0858e805f007c06a804f013200ac10b810700f601fc072802f0176042c0fe80c30c1e183407882230952012c40c887308421bac32e85c1025e04b2025c22301ca1ee42328002805f007c02880d5009e026401580350126085c083807b0c1201fc017800f0b7a16341f3804b0146055c03b40a38b7a2ba40518417006624f407b81b2814716f40518232809701fc30485bd0b1a0f9c335807b01ca03c403b8ae9044612a425e87f30fee1e542808769009217b40258e2f049204c425d80f7036603741c5864a80ef027c08e84a70e3e38bc3f985ed0f2a1404055403581fe00bc075801f00fe00ac0278099001e0354028860900ee042c06182a1015616f40aa84a90a5e14342c681a507ce00d404f811d0e3e38bc3f985ed18c100d6286852f095200d4098803b097a38bc1cb87f30bce2ae203bc04f013201dc03dc50d015501de05580d5003e01fc028804f001e00ac0178911023a04c403d80990a5e01dc024880f0fee39340e9407b856e08ec12282470492183c06180bb02aa16f425d81c50a8603dc09d8ba919be0bdc1c18ac101b901de015801f00fe170407280d50a5e01dc06e802f009e003c4888131023a03ac00f807f0056026402886090b1e069401ac18917f2050c006808e805f007c03f802b009e026406a80e50c123ba404980350176042c061860f0c1a00bc06e86cb01e2088c083850d00ef0d5c13b402f8056007c03f8077023a00bc098407781aa00d408580bb0c12007c027802b018603b465188750f421fdc03f85c30b1e06942c683e702b62e3477480930132014405e807b00ee041455684e1013e00ec75488d8820b170c047832f007e3bda05ec10b0132069406a80bb194621d43d0807f0b8603e401d84e1011e1eb455181cd04260b9c06983f3025a061c05e40f983da2a8a076c07f02b6170c2c68b8d007b0e0c2e181db07e604b401d837b072e03e40834035803e00ac01a860900790386072809f02ae065a01ec29d00fe170c06186ff0a6500d6015801f00fe18242e1804f006a00f42d4821102aa030a01ec27f0542037403f8ee90126026431f86630cc21a0401e8131026605fc373887b0d7e0edc061835506ae1b842918106807b0a8406e81ed1432100c01e81070752236407682f5013e055c08e808f01a62f7a01ec38b03360814047818b013d00d615080dd0c12007c03f804f00563ba404985c30132003c02880e10c7e198c0828693014605545c6858d034a045c0f68a1907c200d401e82f5011e0e0c5d0819b020d045e03f860901ba3ba40498131026605fc37388750f420b0c1ab8288820b01fc31f82a11dd2170c2c6841f04be286401d81330df6073468640e18b861a342c6841f1dc102561aa83571c7a024a015c609003e01fc028804f012a02ac06a80390ace00240948099001e12a4297850d02ee24d459088010de2042c06182a106060a742ea86cb012607fc0838727072e023c01d802b0209033604f81571b9d025607f80d500a2013c0078099007204a400480eb012a02ae11180c2812b159c07284a90a5e14343b686a91642045c407839b0732091c11f868f0a02046c21b843508fe1cd4009405381e2088c2548934809f030c365801f00fe0584111809502c6013c00f807f00a2035430480ab031a1bc408580e10dc222ac1bd840109a2163406685d500a506362978291126902ae297818d015624d204ac0d5020e007c03f80e50c12088c0c6809510e6167204ac52f00aa1a6432885670d661ee441e81d50a0e1da42ff8459023208bc11f8231068a012c26e80b1012a1bbc3108879080e12120b1c107003e01fc06a8609005200e40948163031b348c0854163844e14bc03f84cf0a162f1c43987b903aa021c080415b8b86))) (q (q (ReplayFast.packedGroup 6 0x27c0ab84a709b22e643e0809b0041016605d81fd01ba1b2c02f8106809b12a406a85670716007c072805b16421bbc28a82b3056a21cc41e804c80a312a45368abf0f722f842618b7b00920d740284035803e191c0eb80eb006a20bc4248a670209013e01c8133026202ec6ca800501aa328c43980c9009d011608e8d95000a003c06e80bb0132027c00f80d503fa041c2538b6510ea21cc43b87a1109e011400b80930072159c5f0404583ae03ac185882f011e16c4044814b00b204b200bc10701ba365404980f3012a005a020c13108e604a2011c5c31a32236413e80f8800b0a843638023005200e409480050126037400f80d50012159c3658107054e0e2c6158b65008a3a9c43a876d09fe088a00bc017011d008e272800502ce1b2c36380dd0126027c0838141054e0e2c1ce8222802f0c74011400585421b1c279805d01ba023c0208081008202ec00f80d5000a037406b81fd002e01fc0a086cb01e201bc0838aff195e0e2c43a80eb008a20a45aa8dba81030dc40838355017607f426387cb14ce017e0788afe808319ac06e808f0302039402e86cb020e088c078838b09ca027c08e8acd095e21d443c887b00be224440f86bf08a62e742ad84c702e60ef2002c6c700760374002809f075e02b2002c0d5007603741c880050282007c072805d09d2023c0c086cb044603c4084810702be21d4439887910f61eb441e881f0d7e036c1dc835906b601041cf814c800b1b1c06a8081017600ec06e81310722328c43d86bf000903263658108800b037402e86cb01ae041c00b8355000a131c0be808e810300ec06e805d0d96042411187570d9e03ac0ec816080bb0a8407080dd01de0bdc07680d300ba0b4c13482530102344c178408180ba0324070826905a6094c511837f000a0a1c07e80ed01a60b7415b81fb036e0c3426887b507ea1d2c04880a701ce054c093822280bb037407082f7011e0c2c07581130102001402e80cb05ad020617b80e101ba023c18580eb0226288c09a82f701c20374047830b01d6044c51180ef01da034c66c80d905aa1b1c272815701021b2c37082ef05e2035c1d681e9042a08442518cfc8103016436380d5007201fc31880630176190404040d98db613341b8810705ee038406e808f061603ac077807f01da034c66c80390abe044c51181030716139404f8157159a21d44398879112220f440f855b092e11b4218809f01a6336401c808f025601c4363822307a6035400f853d01b217f2077c0ef011e0c2c0758d8f038238f406588f5000903b606e84e501da027a09ac2d709a20fec002412b83ca0ff2089c37d1c0d03b611181351461038617b803109d203b415080dd0076027c08380e1070a28c411140e181a60a8417b803101da038427480c901ba00ec0ab8a6110e61e5c08382d706aa00145da851f022a13441fa82d9036e029a076c3711985038612880dc818f14c4310404d8bca007c07285f7009a17e2060c0990952003c2f2801f01ca1d8c3b68b211082203c1cd85f9008214542324077807604c408381091651016e1c586ef01da21cc116883d1d3500fe085859c8033179405d810b03fa1c2c60f8875020e20a43b68527054a03ac00c803a80671b2c07940278b82105c01940078b82105c2d5819f196609ec31f80d5003e06840618025103620fc43a8027007604c40fa8a1f0dca1b9c0df81070a5e0e0c099812d06d6001c1a9402789da023c2e084170b5632cc13d863f01ca03ec36584e3020e14a40ee863b0dda1b940a9869d008100962e084170b56067c276808f196609ec25c800f0fee1e8401280fb09c6376c0ee8629095214340604025834a00ec0fa84e10382024a00ec16d02fe0074013807701861bfc074401d81861b1c02d809902fe009c00e88ab004a1b8409886f1007e059c03b80bb032e04ac276815680b713cc03b4025807e044c03b8025044e14bc085803f02ce00ec276809f095e1b0c14440258216026401f807f02ce05fc00e816d00ee0bdc09882230a1608e40c3814f17a213b4069809f0246009201fc077012600ec27980990262042c2b882a50d96041c11183970a1a13b4070401d80ee0074279800e803b016c02c816d007e173c096807709da027c0638157003a04c437880bb0d8e04ae01d8093054a03540a087e30e5500fe0788039003a04c4378816d017600ec04982a5007e176c03f822302ee12a425782830131031e253819a807f088c01c801d02621bc402d805900ee02ec01d8093054a04b403f818d02ed00760bf816d00ee00fc01d82f7018e142c28f846308ce003c04c801d0b9e13b477b842f1de6027c5d781570806002c3e3818501522f440b783cb06d6042c08383970409007606380bb0d8e00e46a7851f01320884254800f0a16112c01d8093054a035400f86410ace1db43b2883f119a1b2c21b801f0bf21fcc2548107046208b400e84c0818f01dc279817f004e1b841b5805902da01dc06383e703c201fc04c800f020e01dc01d8093054a13b404f8baf094e1b1c00f814105461d9453a882502c6130a063c099018e009c0b68077007e11b421881370b9e13b42178ef3013e2ebc0ab84030826129c12588010f7204ac0e48218825704ac1114137804e031c23684310132003c03b80bb0076024c15280390d8e035400f8567119a20fc2768136818f) (ReplayFast.packedGroup 6 0x1b1c0048007013e088c29f84af0d96041c14e86ff16421a242f08ad880330064003809f0046003c04c84a70d8e03540fe8035007600dc01c804b0b8600743658223020e14fc1cb86ef008a21d201bc007013e159c36582230a7e01da01ac01900020c5c01a80390b861dfa01ac0010032083c04986c703fa03540118007013e159c111853f0d96041c15380c08047016c00cc07f000e027c05d86c701aa006402a8545108221dc38540198d8e008c25c8019000e027c111853f01aa007c05d80390c8e01fc2af806301ca042c01f88e10306023456e8235179a21cc43b819504ca08f420487b9107a213c01b40238176006401c864700fe157c003809f001e026425386c7003e035408581f70069006600081db00fe1b1c06a8141003200ec003809f01761c2c43a889109e6001c04f808f0aca088a00cc03b000e055c04f80010132129c00780bb09b2006406f809300da023a005c6cb00ed001e0208007008e008c31486c709da002c01e404780021bfc1bb8323023e1c840b4811105ad008e27284ed0046088a01ec001053a178437f8ad91156011c0ff86e109de09f4763402380161b1c5c180930132023c08780668017001c2e48001053a1bfc20b8ad91156008c33186911d6e1284005402395e205ac3014007800e013427286c70002001c08581fb0762003c04c806d011e008c078807a80471b1c0a0810b017602643658107001e0354239803b0212310443a82250ed9001e363805d000e04c40118128800f01743638093000e017c007809901aa008c01c810b0d96041c1538052800f017436380d50126007402f800709da00e42b3809900760a940344007813200ec15281fd021600042e1858116be073400386fb0b22163c31a803c80bf016c02ec041017601fc363810b09ca02640b381fb003e134c04980e500020ec403c847309da00e4031808f0d96041c153805d095a12ac02f88250fe6205c3ce806102b101ee031807f01aa007c05d80e503061cac56e8bcd04ba08f443c83eb103e1bb438740798d8e13940a0809300760a9404c84ed00d3023c1118067895214343934061816a146430a86ed097e05e40d585390af2004c60286c110ed017e5338a4515c604e4067405d8abe191c0bb876d0e4e154c426887500d21b9a02dc6c7025d013e085804e80b309bc401404f8a5e07ca026c00106ee24b2025c2eb000101163d688910396293410d40318be217cc33b835d069100be09d8254803718b43ff401780360002002c52d018d0006363800504460a8406e801700020264297800f005e04a401c8009009a0a22017c0990952143429780d501ca18a40078b5b0d960f9c08384bd07161fcc53387b70f2a197c375804908ca1a8432c865704e90006002809904461434254852f01aa01fc0a08017003e037433582a1001e01140188001023a00bc0498ac503a500be297801705420014017808f03161b2c05f402f8132143425480dd001e06040e3804b027a00bc054881907ce10c43dc80ab0b8e105c34782cf022a10fa018c50d095214bc06a80e5007200242ce893500f221d44398879014a02743fb883d103e2fec25e86531d360da42aa83e902a2066411480128003001400782a1013201fc02282dd0a1a12a429780dd01ca165c0188093158a023c276809f0246092c030800110ea21cc40587b909bd000629781e70dca09ac32b80008063001404c850d095214bc03f80dd002e19ac150800f056e03d443a887310f202943fb876d0f72207c5fd84c10a02012c01840458a1a12a429780dd01ca04c4099803b0dd21b0c43a887310f21fdc15887b9103e13043af868f06d2019a01ac0e5013e055c06686d31a8e15cc04d887510e61fdc448883d17f6092c74d85f70812066409240318aaa025c21a849d01721d243f840178d8e005a000c0990a1a003c04f84a7158a048c00040178542001400780dd0176026400f81fd002e04a401c803100b2011443a88770f42213c74c80eb009e00d4276809301fe023a027c017009d016606a8567013e03346a384a70d9621cc0838109006a01ea018c0d5002e00e42b3812903fa007c00280990176037407282a1001e01fc03182350062134c02c887510e621dc43c8829162e20f442788c50af615fc5a48a291d36233473b86751dae064412080c50fba1dd43c687d509ba19940da8cb904ae02dc1b1813e808b2d94144403180c601fc06a80390ace04a400f80bb001e027c0ab8d4711c2060c5e68add10e621e40ca828d103e016a00bc1fd0542017402c887510ee1eb4427801700de007c05d80dd105e03ac0118b5f09da32cc0988133007607340d1803104b20b9200bc05910f61afc43c881f10ee213c43a88910f421fdc439805d0ae2165c06a81fd003e001404c80bb01ba0a84007811d013e055c25384d9173e2e6426a80d30806017c2d8808100763a843658107008a005c1d6838b0ce20bbc189808e8103129c41e80e5075e038c0dc864f0bee1a942b6864d0c7a077c31288390b16130c3a285bb035a02e202fc0e5105e3b5c0ba867301d602c450c85370075017606a81fd003e001405d80dd0542050403f805910ea21cc43b88791052213c40f806f1cee03ac41e85f7086217e404c800f118a15fc76b81750ce60f9c1f4819108e2016c05585810122004c010853b1731016e04c800f023a)) (q (ReplayFast.packedGroup 6 0x3c43638005000e0594001807f001200040988209034a02ec34e801f01aa07f400886ea8013000c094800900171b1c001811d0262001465984170b823a84167849501f6180a004c0030012002c0474009800600240018093000e03ac03f800502ca062453540058006000437f8131001a00141bb8209061e003c31485bd03861b8405980ae801f000c0008131000a0c3c006811d004a0062006c129000500160018005001713b408e4005811e001403f83d50006023c002822300fe024c00380eb06121a8404c800d034a0554094400580060014004c295013100160018093000e03ac0d883090d42003411140038d8e00140048003000e000400580170de21bfc36580bb020e00ec07580d5002a3102005c22301aa0504001803b0012000400283770a5e002c05d810b0e5634e443a808f11221594141400b800200141bb8009000600ec3658109020e34e401282f700161a6404783970a5e006c141400b811e0e5c211828280131b1c111809909521434365810701aa001c075800300760394007852f001202ec085804f003a1b0c439887b023604642b6856f0f7214042328435050a004a004c0030d960424083852f001600ec1cb80d500120014003862902aa2d6c0dd83e7004e05ea00ec50d0a5e1a3c61f872a80131b1c0a080d500fe026400380eb000600ec072800f04461b2c28684a90a5e042408380770eda1d8c32c8657101e01243b484650a02140c21b811b0232004c03281d10339001636380050012001c0758003007603541ea80bb0216057400ac875162e2abc0b040058d8e024c0b380090006007406a8141003e01fc01d82a5000e03ac07282230a5e1b2c083839705f600e400285b109ca027c12784af039a29fc5904005872e14bc0d882a50afe06f4412882d14ce189c3ca87a70a821bbc0e58c67058619640e8835f0009002636380090132003c049800300760a94072801d000e0354365810702020e5c085862904461434254852f001605545ad81a507ce38bc25e80510ada15bc3f988730f6e1e5401886ee8017008c06a40098d8e01fc04c800f0126000c01d800701d6039400e80d502821b2c0838223072e0a9428684a90a5e38bc3b7876d16e2192c53a81d106be0d7415d80208007001c00080030dfe002c11183770d8e338c104830f0152009400786cb013203c4083850d095200a431481bb03861b8404580af0106117423380b309820f945ad80150b621fcc2018039001223dc04f40298002088c254850d0d8e035400f800701d6039410481a5028200a403f818f032600e400485b500d6290a014c001061e08241bb86ff000e051c1e4829b1a25009600083770dfe34e44808742803300041878209000e0284105802e8017000c00583d50006002c1118019013e12bc0ab80930c521b2c08382a70d8e035400780990a1a00945ad83e702f638bc38f83c507360e642b6856f0fe61e5434782710236004a012c0030016088c04c850d001e006404f84af012618a43658107054e1b1c06a80390ace00ac2e984828033000c00583d50006002c111852f01261b2c08382a70d8e035400c8023807200242b380c0800b12d425b864d08a206bc00280848033000437f8007014605541d380f7175207142628a6300ae23e4301400b82ce1b1c049807f0282088c0058289054e139404c806703a5002e1448223013e12bc297800300021b1c06a800701d606c400f82a7041a37ec1518801104a1dcc524857f0ed200e42d8809f01ca00b40478bd9179e010a001c0010176002c00c820902161b1c0fe801f01aa088c297872b10ea21cc43b883d109e05c401186cb000601bc083822d0ce6126c2728099004a00e428685670179008e00c86c701aa02ec00f810b044614bc39581fd10e620f40b888750fee002c00082090376338c054830f013e12bc011890100e200a425986cb024200e40c781168047027c2578c330131006600380bb02161b1c0fe801f01aa088c297872b10e620f40b88032801701fc003816501760004085800b06ee08240d286c703fa007c06a814100221c2c373809f0706052402c8146802321d44398829107a15fc02a85448017059c0858033000f001c08e80350002006400586290baa2e3437f86c7053a2f94212822300222b6401188ab046e1b8401e808704720344331807d028a2bc405340358002006400586290baa31cc37f829d17ca0c5c0c783c908c222aa011c0010dfe056c074401180021bfc1bb83230e42047c1e1863100020a7437f85e115b203a4455801080171b1c03f8141004600d401b80390076001c04f8099094e003c00c800101ca1bfc0ab800b0c7e0f7c0ad810d011e024c58c83648017001c0ab809f0132129c007800a806f001c04f8099094e003c36380d50ca2055c005403580460264007801900021b1c0a080351a0200e201ac001062e001c04f84a700321b1c06a829d0dfe19440ab85e115b222ac43e83d107060e8c0c78b21020e2f9415386310786024a011c01900021b1c0a08007013e1bfc3658223020e12bc29f8035007604241cb8023007217240398167003a01dc44b824e8047001c04f82230a7e1b2c08386c701aa007c2cb865103c6050c01140358002006436581070d8e050418b8d01006a024c0b382a7004500d6000829d0dfe0ddc69c80750c5e0042011c0190002) (ReplayFast.packedGroup 1 0x186000c094800b000604742728003000a002409886cb020e047409481cf0216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h60 h62 h63 h100 h108 h112 h122 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z960,(R Z4155 u60 60),Z960,Z960⟩,Z1736,(R u125 Z2728 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3901,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1164,(R u7 Z1977 7),Z2894⟩,⟨⟨Z532,(R Z3976 u62 62),Z532,Z532⟩,Z1381,(R Z2297 u61 61),Z3308⟩,⟨⟨(R u48 Z758 48),Z4056,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1531,Z2564,Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,(R u108 (R u100 Z1827 100) 108),Z2785⟩,⟨⟨(R u65 Z396 65),Z3919,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u100 Z2043 100),(R u57 Z2922 57)⟩,⟨⟨Z607,Z3996,Z607,Z607⟩,Z1411,Z2374,Z3337⟩,⟨⟨(R u65 Z824 65),(R Z4075 u62 62),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1555,Z2620,Z3566⟩⟩,⟨⟨⟨Z188,Z3806,Z188,Z188⟩,(R u6 Z1069 6),Z1886,Z2807⟩,⟨⟨Z453,Z3939,Z453,Z453⟩,Z1290,(R Z2140 u44 44),(R u108 Z3097 108)⟩,⟨⟨(R u70 Z664 70),Z4016,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,(R u63 Z2396 63),Z3390⟩,⟨⟨Z886,Z4097,Z886,Z886⟩,Z1617,(R u100 Z2676 100),Z3596⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3841,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2838⟩,⟨⟨Z487,Z3958,Z487,Z487⟩,Z1345,(R u108 Z2205 108),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z703 7),Z4035,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,(R u57 Z2493 57),Z3446⟩,⟨⟨Z916,Z4128,Z916,Z916⟩,(R u65 Z1670 65),(R u100 Z2692 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R Z4160 u62 62),Z974,Z974⟩,Z1760,Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1174,(R u71 Z1994 71),Z2906⟩,⟨⟨(R Z552 u44 44),Z3982,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1389,(R Z2324 u105 105),(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R Z787 u112 112),(R Z4060 u60 60),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1537,Z2580,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3778,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1008,(R u108 (R u100 Z1836 100) 108),Z2790⟩,⟨⟨Z421,Z3925,Z421,Z421⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4002,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2382,Z3359⟩,⟨⟨Z849,Z4081,Z849,Z849⟩,Z1571,(R (R Z2642 u113 113) u123 123),Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R Z1904 u69 69),Z2812⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,Z1294,(R u108 Z2154 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4021,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2419,Z3420⟩,⟨⟨Z895,Z4113,Z895,Z895⟩,Z1635,Z2680,Z3613⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u70 Z1950 70),(R Z2858 u127 127)⟩,⟨⟨Z501,Z3962,Z501,Z501⟩,Z1356,(R u108 Z2253 108),(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,(R u57 Z2502 57),Z3470⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1701,Z2703,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,Z978,(R u100 Z1773 100),Z2759⟩,⟨⟨Z368,Z3909,Z368,Z368⟩,Z1184,(R u71 Z2002 71),Z2910⟩,⟨⟨(R u108 Z566 108),Z3986,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1403,(R u48 Z2333 48),Z3320⟩,⟨⟨(R u1 Z798 1),Z4066,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1541 63),(R (R Z2591 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,Z1852,Z2794⟩,⟨⟨Z433,Z3929,Z433,Z433⟩,(R u57 Z1232 57),(R u57 Z2078 57),(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u6 Z635 6),Z4006,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,(R u48 Z2386 48),Z3376⟩,⟨⟨Z860,Z4086,Z860,Z860⟩,Z1587,Z2647,Z3578⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3830,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1099 70),(R u6 Z1918 6),(R u63 Z2817 63)⟩,⟨⟨Z473,Z3948,Z473,Z473⟩,Z1309,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z679 70),Z4026,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R (R Z2433 u112 112) u127 127),Z3432⟩,⟨⟨Z900,Z4118,Z900,Z900⟩,Z1639,Z2684,Z3617⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3881,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z2878⟩,⟨⟨Z512,Z3968,Z512,Z512⟩,(R (R Z1372 u89 89) u123 123),(R u108 (R u100 Z2263 100) 108),Z3264⟩,⟨⟨(R u71 Z730 71),(R Z4045 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2541,Z3483⟩,⟨⟨Z939,(R Z4138 u62 62),Z939,Z939⟩,(R u100 Z1720 100),Z2712,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z990,Z1786,(R Z2779 u62 62)⟩,⟨⟨(R u1 Z379 1),Z3913,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R u48 Z2019 48),(R u57 Z2917 57)⟩,⟨⟨Z596,Z3990,Z596,Z596⟩,Z1407,(R u48 Z2342 48),Z3328⟩,⟨⟨(R u1 Z809 1),Z4071,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1549 63),Z2604,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3794,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1056 u69 69),(R Z1874 u5 5),Z2801⟩,⟨⟨Z442,(R Z3933 u60 60),Z442,Z442⟩,Z1272,Z2117,(R u57 Z3013 57)⟩,⟨⟨(R u6 Z648 6),(R Z4010 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1427,(R u63 (R u48 Z2390 48) 63),Z3384⟩,⟨⟨Z875,Z4092,Z875,Z875⟩,Z1610,Z2660,Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3835,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u6 Z1925 6),(R u63 Z2821 63)⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),(R Z2194 u44 44),(R u125 Z3188 125)⟩,⟨⟨(R u7 Z695 7),(R Z4030 u62 62),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1483,(R u48 Z2459 48),Z3437⟩,⟨⟨Z907,Z4123,Z907,Z907⟩,(R u1 Z1650 1),Z2688,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3885,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2883⟩,⟨⟨Z522,Z3972,Z522,Z522⟩,Z1376,Z2276,(R u48 Z3284 48)⟩,⟨⟨(R u48 Z746 48),Z4050,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1522,Z2560,Z3498⟩,⟨⟨Z950,(R Z4150 u60 60),Z950,Z950⟩,Z1727,(R Z2722 u61 61),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z967,(R Z4156 u62 62),Z967,Z967⟩,Z1746,Z2730⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3902,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1168,(R u7 Z1978 7),Z2896⟩,⟨⟨Z533,Z3979,Z533,Z533⟩,Z1383,(R Z2299 u61 61),(R (R Z3311 u112 112) u127 127)⟩,⟨⟨Z760,Z4057,Z760,Z760⟩,Z1534,Z2565,Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3764,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,(R u100 Z1829 100),Z2786⟩,⟨⟨(R u65 Z399 65),Z3920,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R u100 Z2049 100),(R u57 Z2926 57)⟩,⟨⟨Z612,Z3997,Z612,Z612⟩,Z1412,(R Z2376 u112 112),Z3339⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4077,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1561,Z2627,Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3808,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R u63 Z2808 63)⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,Z1291,(R Z2141 u44 44),(R u108 Z3098 108)⟩,⟨⟨(R u70 Z667 70),Z4017,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R u63 Z2398 63),Z3405⟩,⟨⟨Z889,Z4098,Z889,Z889⟩,Z1619,Z2677,Z3602⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3849,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z2839⟩,⟨⟨Z490,Z3959,Z490,Z490⟩,Z1346,(R (R Z2222 u105 105) u123 123),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z706 7),Z4037,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,(R u57 Z2496 57),Z3456⟩,⟨⟨Z921,(R Z4129 u60 60),Z921,Z921⟩,(R u65 Z1679 65),(R u100 Z2693 100),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,(R Z4162 u60 60),Z975,Z975⟩,Z1763,Z2754⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1176,(R u71 Z1997 71),Z2907⟩,⟨⟨(R Z553 u44 44),Z3983,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1392,Z2329,Z3317⟩,⟨⟨(R Z789 u112 112),(R Z4061 u62 62),(R Z789 u112 112),(R Z789 u112 112)⟩,(R u63 Z1538 63),Z2586,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1009,(R u108 (R u100 Z1840 100) 108),Z2791⟩,⟨⟨Z424,Z3926,Z424,Z424⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R u57 Z2954 57)⟩,⟨⟨(R Z630 u69 69),Z4003,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1416,(R u48 Z2383 48),Z3372⟩,⟨⟨Z854,Z4083,Z854,Z854⟩,Z1572,(R (R Z2644 u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3827,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,Z1905,Z2813⟩,⟨⟨Z466,Z3945,Z466,Z466⟩,Z1295,(R u108 Z2156 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z674 70),Z4022,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2421,Z3422⟩,⟨⟨Z896,Z4114,Z896,Z896⟩,Z1636,(R u100 Z2681 100),Z3614⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3868,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2859⟩,⟨⟨Z503,Z3965,Z503,Z503⟩,Z1365,(R u108 (R u100 Z2257 100) 108),(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,(R u57 Z2503 57),Z3472⟩,⟨⟨Z931,Z4135,Z931,Z931⟩,Z1710,Z2704,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u100 Z1775 100),Z2760⟩,⟨⟨(R u1 Z370 1),Z3910,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,(R u71 Z2003 71),Z2911⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,Z1404,Z2334,Z3321⟩,⟨⟨(R u1 Z802 1),Z4067,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1543 63),(R (R Z2592 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),Z1860,Z2796⟩,⟨⟨Z434,Z3930,Z434,Z434⟩,(R u57 Z1234 57),(R u57 Z2080 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u6 Z638 6),Z4007,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,(R u48 Z2387 48),Z3378⟩,⟨⟨Z863,(R Z4087 u60 60),Z863,Z863⟩,Z1590,Z2648,Z3579⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3831,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2818⟩,⟨⟨Z474,Z3949,Z474,Z474⟩,Z1312,Z2170,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,(R Z1475 u89 89),(R u48 Z2437 48),Z3433⟩,⟨⟨Z902,Z4119,Z902,Z902⟩,Z1640,(R u100 Z2685 100),Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3882,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z2880⟩,⟨⟨Z513,Z3969,Z513,Z513⟩,(R Z1373 u123 123),(R u108 (R u100 Z2264 100) 108),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u71 Z732 71),(R Z4046 u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2551,Z3486⟩,⟨⟨Z942,Z4147,Z942,Z942⟩,(R u100 Z1722 100),Z2713,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3760,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1789,Z2780⟩,⟨⟨(R u1 Z382 1),Z3914,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1204,(R u48 Z2025 48),(R u57 Z2918 57)⟩,⟨⟨Z599,Z3993,Z599,Z599⟩,Z1408,Z2361,Z3331⟩,⟨⟨(R u1 Z811 1),Z4072,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1550 63),Z2615,Z3550⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3801,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1057,(R Z1875 u5 5),Z2802⟩,⟨⟨Z443,(R Z3934 u60 60),Z443,Z443⟩,Z1274,Z2124,(R u57 Z3014 57)⟩,⟨⟨(R u6 Z650 6),(R Z4011 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u63 (R u48 Z2392 48) 63),Z3385⟩,⟨⟨Z880,Z4093,Z880,Z880⟩,Z1611,(R (R Z2671 u36 36) u60 60),Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3837,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u70 Z1935 70),(R u63 Z2823 63)⟩,⟨⟨Z480,Z3953,Z480,Z480⟩,(R (R Z1320 u89 89) u122 122),(R Z2195 u44 44),(R u125 Z3193 125)⟩,⟨⟨(R u7 Z697 7),Z4032,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1484,(R u48 (R Z2460 u44 44) 48),Z3439⟩,⟨⟨Z909,Z4125,Z909,Z909⟩,(R u1 Z1653 1),(R u100 Z2689 100),Z3642⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3886,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u7 Z1973 7),Z2884⟩,⟨⟨Z525,(R Z3973 u60 60),Z525,Z525⟩,Z1377,Z2283,Z3301⟩,⟨⟨(R u48 Z749 48),Z4052,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1523,Z2561,Z3500⟩,⟨⟨Z951,(R Z4151 u62 62),Z951,Z951⟩,(R u100 Z1730 100),(R Z2724 u61 61),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4158,Z972,Z972⟩,Z1757,(R u125 Z2734 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3903,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1170,Z1979,Z2898⟩,⟨⟨(R Z550 u44 44),Z3980,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1386,(R Z2300 u61 61),(R (R Z3313 u112 112) u127 127)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,Z1535,Z2566,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3775,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,(R u108 (R u100 Z1830 100) 108),Z2787⟩,⟨⟨(R u65 Z405 65),Z3921,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R Z2061 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z613,Z3998,Z613,Z613⟩,Z1413,(R Z2377 u112 112),Z3341⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1565,Z2639,Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3817,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),(R Z1901 u69 69),Z2810⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,Z1292,Z2142,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1442,(R u63 Z2399 63),Z3412⟩,⟨⟨Z892,(R Z4099 u60 60),Z892,Z892⟩,Z1624,Z2678,Z3603⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2844⟩,⟨⟨Z493,Z3960,Z493,Z493⟩,Z1347,(R u108 (R u100 Z2251 100) 108),(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨Z709,Z4038,Z709,Z709⟩,(R Z1505 u62 62),(R u57 Z2497 57),Z3467⟩,⟨⟨Z926,(R Z4130 u62 62),Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),Z2700,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z4163 u62 62),Z976,Z976⟩,(R Z1768 u36 36),Z2756⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1178,(R u71 Z1999 71),Z2908⟩,⟨⟨Z554,Z3984,Z554,Z554⟩,(R Z1399 u60 60),(R u48 Z2330 48),Z3318⟩,⟨⟨Z792,Z4063,Z792,Z792⟩,Z1539,(R (R Z2588 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,(R u108 (R u100 Z1842 100) 108),Z2792⟩,⟨⟨Z425,Z3927,Z425,Z425⟩,(R u57 Z1229 57),(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨⟨(R Z631 u69 69),Z4004,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,(R u48 Z2384 48),Z3373⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,(R Z1584 u127 127),(R Z2645 u123 123),Z3575⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3828,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u6 Z1909 6),(R u63 Z2814 63)⟩,⟨⟨Z468,Z3946,Z468,Z468⟩,Z1306,(R u108 Z2158 108),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4023,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),(R (R Z2429 u112 112) u127 127),Z3424⟩,⟨⟨Z898,Z4116,Z898,Z898⟩,Z1637,Z2682,Z3615⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3875,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1132,Z1952,Z2869⟩,⟨⟨Z506,Z3966,Z506,Z506⟩,(R (R Z1370 u89 89) u123 123),(R u108 (R u100 Z2258 100) 108),(R u63 Z3236 63)⟩,⟨⟨(R u71 Z727 71),Z4043,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R u57 Z2505 57),Z3479⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,(R Z1715 u36 36),Z2706,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R u100 Z1778 100),Z2765⟩,⟨⟨(R u1 Z373 1),Z3911,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1189,(R u71 Z2004 71),(R u57 Z2914 57)⟩,⟨⟨Z580,Z3988,Z580,Z580⟩,Z1405,Z2336,Z3323⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1544 63),(R Z2593 u122 122),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),Z1866,Z2797⟩,⟨⟨Z437,Z3931,Z437,Z437⟩,(R u57 Z1235 57),(R u57 Z2081 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u6 Z642 6),Z4008,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,(R u63 (R u48 Z2388 48) 63),Z3380⟩,⟨⟨Z866,(R Z4088 u62 62),Z866,Z866⟩,Z1595,Z2651,Z3581⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3832,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R u6 Z1921 6),Z2819⟩,⟨⟨Z475,Z3950,Z475,Z475⟩,(R (R Z1317 u89 89) u122 122),(R Z2191 u44 44),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z691 7),Z4028,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u48 (R Z2456 u44 44) 48),Z3434⟩,⟨⟨Z903,(R Z4120 u60 60),Z903,Z903⟩,(R u1 Z1644 1),Z2686,Z3620⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3883,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z2881⟩,⟨⟨Z516,Z3970,Z516,Z516⟩,(R (R Z1374 u89 89) u123 123),(R u108 Z2265 108),(R u63 Z3273 63)⟩,⟨⟨Z735,Z4048,Z735,Z735⟩,Z1519,Z2557,Z3489⟩,⟨⟨Z945,Z4148,Z945,Z945⟩,Z1724,Z2719,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3761,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1798,Z2781⟩,⟨⟨(R u1 Z385 1),Z3917,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1207,(R Z2034 u36 36),(R u57 Z2920 57)⟩,⟨⟨(R Z601 u5 5),Z3994,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,Z2363,Z3333⟩,⟨⟨Z814,Z4073,Z814,Z814⟩,(R u63 Z1552 63),Z2616,Z3563⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3803,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1060 6),Z1879,Z2803⟩,⟨⟨Z448,(R Z3935 u62 62),Z448,Z448⟩,Z1277,(R Z2138 u44 44),(R u57 Z3015 57)⟩,⟨⟨(R u6 Z653 6),(R Z4012 u62 62),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,Z2393,Z3386⟩,⟨⟨Z882,Z4095,Z882,Z882⟩,Z1612,Z2674,Z3594⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u70 Z1940 70),(R u63 Z2824 63)⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,Z1322,Z2196,(R u125 Z3194 125)⟩,⟨⟨(R u7 Z700 7),Z4033,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R u48 (R Z2461 u44 44) 48),Z3443⟩,⟨⟨Z911,Z4126,Z911,Z911⟩,(R u1 Z1656 1),(R u100 Z2690 100),Z3644⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3897,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),(R u7 Z1974 7),Z2885⟩,⟨⟨Z527,(R Z3974 u60 60),Z527,Z527⟩,Z1378,Z2285,Z3303⟩,⟨⟨(R u48 Z752 48),Z4053,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1525,Z2562,Z3501⟩,⟨⟨Z952,Z4153,Z952,Z952⟩,(R u100 Z1731 100),(R Z2725 u61 61),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z4159 u60 60),Z973,Z973⟩,Z1758,(R Z2749 u113 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1172,(R u71 Z1988 71),Z2899⟩,⟨⟨(R Z551 u44 44),Z3981,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1387,(R Z2302 u61 61),(R (R Z3314 u112 112) u127 127)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1536,Z2567,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1006,(R u108 (R u100 Z1834 100) 108),Z2788⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3922,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z616,Z4001,Z616,Z616⟩,Z1414,(R Z2378 u112 112),Z3352⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,Z1566,(R (R Z2641 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R Z1902 u69 69),(R u63 Z2811 63)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,Z1293,(R Z2143 u44 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z670 70),Z4019,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,(R u63 Z2401 63),Z3417⟩,⟨⟨Z894,(R Z4100 u62 62),Z894,Z894⟩,Z1634,(R u100 Z2679 100),Z3610⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R Z2856 u127 127)⟩,⟨⟨Z495,Z3961,Z495,Z495⟩,Z1348,(R u108 Z2252 108),(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1507 u62 62),(R u57 Z2499 57),Z3469⟩,⟨⟨Z928,Z4133,Z928,Z928⟩,Z1693,Z2701,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z977,(R (R Z4165 u60 60) u62 62),Z977,Z977⟩,(R Z1769 u36 36),Z2757⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1181,(R u71 Z2000 71),Z2909⟩,⟨⟨(R u108 Z557 108),Z3985,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1402,(R u48 Z2331 48),Z3319⟩,⟨⟨(R u1 Z795 1),Z4064,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1540,(R (R Z2589 u113 113) u122 122),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u100 Z1848 100),Z2793⟩,⟨⟨Z431,Z3928,Z431,Z431⟩,(R u57 Z1231 57),(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨⟨Z633,Z4005,Z633,Z633⟩,Z1418,(R u63 (R u48 Z2385 48) 63),Z3375⟩,⟨⟨Z858,Z4085,Z858,Z858⟩,(R Z1586 u127 127),(R (R Z2646 u113 113) u123 123),Z3577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3829,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R u63 Z2815 63)⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1307,Z2161,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z677 70),Z4025,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R (R Z2431 u112 112) u127 127),Z3427⟩,⟨⟨Z899,Z4117,Z899,Z899⟩,Z1638,(R u100 Z2683 100),Z3616⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3880,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),Z1958,Z2872⟩,⟨⟨Z510,Z3967,Z510,Z510⟩,(R (R Z1371 u89 89) u123 123),(R u108 Z2259 108),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u71 Z729 71),Z4044,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u57 Z2506 57),Z3481⟩,⟨⟨Z937,(R Z4137 u60 60),Z937,Z937⟩,(R Z1716 u36 36),Z2710,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,(R u100 Z1780 100),Z2766⟩,⟨⟨(R u1 Z376 1),Z3912,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,Z2011,(R u57 Z2916 57)⟩,⟨⟨Z590,Z3989,Z590,Z590⟩,Z1406,(R u48 Z2340 48),Z3327⟩,⟨⟨(R u1 Z806 1),Z4070,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1547 63),Z2594,Z3543⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1869,Z2800⟩,⟨⟨Z440,Z3932,Z440,Z440⟩,Z1269,(R u57 Z2083 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u6 Z644 6),(R Z4009 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1426,(R u48 Z2389 48),Z3382⟩,⟨⟨Z873,Z4091,Z873,Z873⟩,Z1609,Z2654,Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3833,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u6 Z1924 6),(R u63 Z2820 63)⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R (R Z1318 u89 89) u122 122),(R Z2193 u44 44),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z694 7),(R Z4029 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,(R u48 (R Z2458 u44 44) 48),Z3436⟩,⟨⟨Z905,(R Z4121 u62 62),Z905,Z905⟩,(R u1 Z1647 1),(R u100 Z2687 100),Z3632⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3884,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z2882⟩,⟨⟨Z519,Z3971,Z519,Z519⟩,Z1375,(R u108 (R u100 Z2269 100) 108),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z739,Z4049,Z739,Z739⟩,Z1520,Z2559,Z3491⟩,⟨⟨Z947,Z4149,Z947,Z947⟩,Z1725,(R Z2721 u61 61),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3762,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,(R u100 Z1826 100),Z2784⟩,⟨⟨Z391,Z3918,Z391,Z391⟩,Z1210,(R u100 Z2038 100),(R u57 Z2921 57)⟩,⟨⟨(R Z602 u5 5),Z3995,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,Z2372,Z3335⟩,⟨⟨(R u65 Z821 65),(R Z4074 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1553 63),Z2618,Z3564⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3805,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1067 6),Z1883,Z2806⟩,⟨⟨Z450,(R Z3936 u62 62),Z450,Z450⟩,Z1283,(R Z2139 u44 44),(R u108 Z3095 108)⟩,⟨⟨Z656,Z4015,Z656,Z656⟩,Z1431,(R u63 Z2394 63),Z3388⟩,⟨⟨Z884,Z4096,Z884,Z884⟩,Z1613,Z2675,Z3595⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3840,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2833⟩,⟨⟨Z484,Z3957,Z484,Z484⟩,Z1344,(R u108 Z2203 108),Z3199⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,(R u57 Z2490 57),Z3445⟩,⟨⟨Z913,Z4127,Z913,Z913⟩,(R u1 Z1659 1),Z2691,Z3651⟩⟩,⟨⟨⟨Z315,Z3900,Z315,Z315⟩,Z1163,(R u7 Z1976 7),Z2887⟩,⟨⟨Z528,(R Z3975 u62 62),Z528,Z528⟩,Z1380,Z2294,Z3305⟩,⟨⟨(R u48 Z755 48),Z4054,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1526,Z2563,Z3505⟩,⟨⟨Z954,Z4154,Z954,Z954⟩,(R u100 Z1733 100),(R Z2726 u61 61),Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
