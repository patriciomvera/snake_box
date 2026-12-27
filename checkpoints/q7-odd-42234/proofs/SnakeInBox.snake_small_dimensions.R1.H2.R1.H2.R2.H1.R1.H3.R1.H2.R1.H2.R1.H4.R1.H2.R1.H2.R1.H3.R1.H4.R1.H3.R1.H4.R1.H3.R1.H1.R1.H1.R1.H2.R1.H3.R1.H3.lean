import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363537) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 6510288983)) (node (node (lf 647175) (lf 141304224686305) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 12080021511) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751483038) (lf 69825498701903)) (node (node (lf 100615582834835) (lf 3391779) (lf 100615582834835) (lf 100615582834835)) (node (lf 91880723694654925561987088) (lf 102264782405656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98530627489893313900199942) (lf 7315693605)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136281) (lf 136351925076026) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 68726792478765))) (node (node (node (lf 1597587) (lf 2040037) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 66526963769417)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15301640199) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 123710025162911)) (node (node (lf 48932092846103) (lf 3260715) (lf 48932092846103) (lf 48932092846103)) (node (lf 3557187603) (lf 105564391079976) (lf 3557187603) (lf 3557187603)) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 6375596055) (lf 3211615) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 132507057823917))) (node (node (node (lf 581639) (lf 17249050861) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 12483338298) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 69823350956091) (lf 1794139)) (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 6510338137)) (node (node (lf 7969822190145161576596) (lf 3473719) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608667668) (lf 117659824472116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 8120999977)) (node (node (lf 53330676293663) (lf 3424615) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084382990303170461848) (lf 139652339056726) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 712787) (lf 69826438324327))) (node (node (node (lf 237573) (lf 140754602934462) (lf 237573) (lf 237573)) (node (lf 97318121808009) (lf 15704563818) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117051) (lf 8389353549)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (lf 630853) (lf 13355929156955920744490)) (node (node (lf 8265006124671624773776) (lf 3482023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11584834533905444192282) (lf 15301656676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761367) (lf 1144046262788374702)))) (node (node (node (node (lf 286727) (lf 132507057660081) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 139654889193596) (lf 68723839311925) (lf 68723839311925)) (lf 53332287348809)) (node (node (lf 9961593105864873607174) (lf 141303956250817) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260897) (lf 69825364451407)) (node (node (lf 118209782161559) (lf 3227941) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 119856968712216) (lf 106114751783081) (lf 106114751783081)) (lf 118211393167559) (lf 15906676933)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 68726792429645))) (node (node (node (lf 73733) (lf 1876149) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 1187845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 136904298930391)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 15704342535) (lf 4094042157) (lf 4094042157)) (lf 106115557171377) (lf 140202699612375)) (node (node (lf 84628054252196339615170568) (lf 3211569) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840803) (lf 123156577386536) (lf 3959840803) (lf 3959840803)) (lf 972888033719779464) (lf 6913040457)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297257) (lf 131954818023496) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573325) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 13422862408) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956079) (lf 12765570287405265141786)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 12215001142) (lf 3288719403) (lf 3288719403)) (lf 6644359235) (lf 6510288929)) (node (node (lf 1269787) (lf 3277113) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 12080431156) (lf 34638441930775) (lf 34638441930775)) (lf 129206375243971) (lf 7583899689)) (node (node (lf 87046200935750735069642768) (lf 3359083) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405299277976) (lf 128657491050586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6107619411) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 141304359002353) (lf 1286277) (lf 1286277)) (node (lf 792726454291169416) (lf 16644087928) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200686117039) (lf 794653)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 15704342545) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 131407411765419)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (node (lf 104466222637226) (lf 138553766936676) (lf 104466222637226) (lf 104466222637226)) (lf 12617996333166656897046) (lf 1974385)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 48934106505241)) (node (node (lf 1302663) (lf 9482770506747171700928) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779568176) (lf 105784551419033653416149022)) (node (node (lf 6715326495144419672198) (lf 3227943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 128653061865496) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 129757741613220)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 12885737536) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 139104396091627))) (node (node (node (lf 1122437) (lf 206716306915384) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 10201636888) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401697964) (lf 136903762043033)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834773) (lf 131952670539816) (lf 33538661834773) (lf 33538661834773)) (lf 58829979623499) (lf 7584145449)) (node (node (lf 14966579355) (lf 3162467) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884026638398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 14630821978) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 14899962010)) (node (node (lf 1677893651) (lf 3260687) (lf 1677893651) (lf 1677893651)) (node (lf 3154468903) (lf 13422362641) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 50031738707987) (lf 3522875) (lf 50031738707987) (lf 50031738707987)) (node (lf 30239992635415) (lf 138550545711156) (lf 30239992635415) (lf 30239992635415)) (lf 129207314800843) (lf 61030211084387)) (node (node (lf 123705863954585) (lf 3539307) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064487979) (lf 139652607492186) (lf 33539064487979) (lf 33539064487979)) (lf 6107586579) (lf 140203907735787))) (node (node (node (lf 1679517) (lf 141304358969569) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 12839492374438240419868)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 1026932878649892996) (lf 6913024035)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813353) (lf 109963645616186) (lf 31339772813353) (lf 31339772813353)) (lf 1062963875027697860) (lf 130857655943338)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (node (lf 104466155389082) (lf 16643981414) (lf 104466155389082) (lf 104466155389082)) (lf 122610110881943) (lf 62129856716849)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 6510288921)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208974138999439392) (lf 140202833862875)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 139648178307096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125765) (lf 7449927719)) (node (node (lf 2080595991) (lf 3391835) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 140754200232120) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 12080685108) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 136903761928345)) (node (node (lf 5570207763) (lf 3211529) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 17046683655) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595480224) (lf 9371954918371161194654)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782372) (lf 100067638165556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 8121098341)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288604825) (lf 128657222615126) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353737) (lf 69826572574827))) (node (node (node (lf 7379454313395251101828) (lf 141304358756543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670245) (lf 15301910628) (lf 3288670245) (lf 3288670245)) (lf 96111964126363120197550110) (lf 8389402715)) (node (node (lf 3557007381) (lf 3522835) (lf 3557007381) (lf 3557007381)) (node (lf 7449468967) (lf 14630469649) (lf 7449468967) (lf 7449468967)) (lf 6778560579) (lf 1153045214564909264)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 109963377180726) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5167996997) (lf 13355938164705535475786)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455804051498) (lf 131956428636256) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 729157) (lf 140203907735727))) (node (node (node (lf 385041) (lf 141304358772929) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 10200743943) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 69825498701915)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416605737) (lf 17046839422) (lf 35737416605737) (lf 35737416605737)) (lf 56630687899719) (lf 1876069)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 125356808634426) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 68726792478821)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 118761685827734) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286725) (lf 132507191877809) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 5973401673)) (node (node (lf 385055) (lf 141304224686273) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588483047582) (lf 69825498701855)) (node (node (lf 118207768879251) (lf 3522851) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 105563317338136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98531217785703672605851654) (lf 6778560549)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542185) (lf 138550948364346) (lf 35737953542185) (lf 35737953542185)) (lf 7449862223) (lf 68727060930661))) (node (node (node (lf 1597603) (lf 2039989) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1089543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021037) (lf 66526963769369)) (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 15301927012) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 140202833862863)) (node (node (lf 48930482233365) (lf 3309867) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959873587) (lf 109962437656616) (lf 3959873587) (lf 3959873587)) (lf 972891882211819716) (lf 13208364209366475784230)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 125357748158536) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 16980484285) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 6376087579)) (node (node (lf 82814444134824463330082835) (lf 3244301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 6510338129)) (node (node (lf 7969822186296669536392) (lf 3506487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148056213) (lf 119858847760436) (lf 12148056213) (lf 12148056213)) (lf 120410416455883) (lf 6778593321)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433594024) (lf 123159932829786) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 745555) (lf 61030076833871))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 16107044869) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 8389353501)) (node (node (lf 702645114753925252) (lf 3277079) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 1153045214162190496)) (node (node (lf 120407194820755) (lf 3391811) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168998) (lf 12214648886) (lf 104465954168998) (lf 104465954168998)) (lf 893005) (lf 13355938164155175485482)) (node (node (lf 8265006124671624741008) (lf 3359091) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399583387) (lf 128658162139236) (lf 103916399583387) (lf 103916399583387)) (lf 52232775720983) (lf 1080995317913600174)))) (node (node (node (node (lf 286739) (lf 1153054011731837136) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311917) (lf 66526963769431)) (node (node (lf 1302673) (lf 141303956119745) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 35738356162593) (lf 69825364451359)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 123155503644696) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151171) (lf 15906676901)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 68726792429613))) (node (node (node (lf 172037) (lf 138555109966004) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 123709622509721)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 15704580202) (lf 7315267629) (lf 7315267629)) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 84628054252200188107210760) (lf 3260721) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959840787) (lf 125355600674856) (lf 3959840787) (lf 3959840787)) (lf 972891882211819656) (lf 6913040425)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 136352864600136) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595533) (lf 9298240007368016167116))) (node (node (node (lf 1122313) (lf 210015244632158) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 14362001413) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823350956063) (lf 122610245001371)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 12986944728738332016672)) (node (node (lf 32437673631771) (lf 3359035) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 128654940913716) (lf 31339772698647) (lf 31339772698647)) (lf 129207314784459) (lf 8120770601)) (node (node (lf 87046201075363972919820304) (lf 3391851) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (lf 5839151171) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 141304359002337) (lf 1417349) (lf 1417349)) (node (lf 828755251310133384) (lf 16912449541) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200686117023) (lf 8389402653)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 918844288368394372) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465886920854) (lf 138550679928886) (lf 104465886920854) (lf 104465886920854)) (lf 14027432133) (lf 130857723322570)) (node (node (lf 3422855203) (lf 3506547) (lf 3422855203) (lf 3422855203)) (node (lf 104466222637210) (lf 139653278580836) (lf 104466222637210) (lf 104466222637210)) (lf 12617969311018801217558) (lf 7584211053)))) (node (node (node (node (lf 1204357) (lf 1153054011731607728) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 66526426882073)) (node (node (lf 1433735) (lf 9482770506747171569856) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568160) (lf 105785658228184424664121374)) (node (node (lf 7895918115861830975622) (lf 3260711) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 4899528773) (lf 7449927779)) (node (node (lf 2214846487) (lf 3473751) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 128655746220096) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 132507057873101))) (node (node (node (lf 1220741) (lf 17249018073) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 11274616837) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697948) (lf 136904298930377)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 140202699579551)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (lf 50033081278531) (lf 8121016393)) (node (node (lf 12819095703) (lf 3228003) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 123159664394326) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556937) (lf 9298240007367613317292))) (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782949) (lf 15033171973) (lf 2751782949) (lf 2751782949)) (lf 69823216705567) (lf 14698496154)) (node (node (lf 3556941843) (lf 3293455) (lf 3556941843) (lf 3556941843)) (node (lf 4228243499) (lf 13422960712) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 123710025113761)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307581975) (lf 139650057355316) (lf 34638307581975) (lf 34638307581975)) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 123708011454623) (lf 3195245) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064487963) (lf 125359358771296) (lf 33539064487963) (lf 33539064487963)) (lf 5973368901) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 141304358969537) (lf 1679533) (lf 1679533)) (node (lf 32438747504683) (lf 139271) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866543) (lf 1826911)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 7181459523)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813337) (lf 117660227125306) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 1941613)) (node (node (lf 3422904355) (lf 3408249) (lf 3422904355) (lf 3422904355)) (node (lf 1548349) (lf 16912449638) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 7584194641)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 8120901705)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 14630838362) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421873) (lf 123710025195679)) (node (node (lf 31337759301653) (lf 3162411) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691421747) (lf 98967321215016) (lf 3691421747) (lf 3691421747)) (lf 110514274869385) (lf 61029808365639)) (node (node (lf 4228112411) (lf 3490139) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974313) (lf 139650862661696) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 130307900350637))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 12214255621) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 1117015867454570696)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 17046757502) (lf 11879686309) (lf 11879686309)) (lf 9445602264933327044768) (lf 9371954918370892693662)) (node (node (lf 101715631349897) (lf 3359031) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782356) (lf 102266661453876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 7584129097)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (node (lf 136902151184553) (lf 131955757547606) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 69826572574823))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 3825541157) (lf 835589) (lf 3825541157) (lf 3825541157)) (lf 106115691405495) (lf 745549)) (node (node (lf 83417800140907063963435012) (lf 3195157) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 14630920282) (lf 7449600047) (lf 7449600047)) (lf 5167980613) (lf 1013431976446263456)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 117659958689846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 630859) (lf 13355938164705535475754)) (node (node (lf 123708011454617) (lf 3309935) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584834534455804051482) (lf 136354475212896) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 729109) (lf 140203773485263))) (node (node (node (lf 647185) (lf 141304224751857) (lf 647185) (lf 647185)) (node (lf 32438747488291) (lf 10201653272) (lf 32438747488291) (lf 32438747488291)) (lf 7084410014100092207262) (lf 53332690001999)) (node (node (lf 84022336846697872777953286) (lf 3244321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 47834057990211) (lf 59930162520133)) (node (node (lf 270365) (lf 3457359) (lf 270365) (lf 270365)) (node (lf 66524816023607) (lf 12483084346) (lf 66524816023607) (lf 66524816023607)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504365) (lf 138554169589866) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962077846) (lf 141303419363565))))) (node (node (node (node (node (lf 548869) (lf 141303419347153) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 3391869) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738221977645) (lf 138555109113976) (lf 35738221977645) (lf 35738221977645)) (lf 8120901719)) (node (node (lf 647199) (lf 141304224555201) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 12214255623) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371806279240076607646) (lf 52232909938767)) (node (node (lf 100615985504407) (lf 3178789) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 59930162274341)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542169) (lf 139650460008506) (lf 35737953542169) (lf 35737953542169)) (lf 100949364644900102929465414) (lf 68727060930637))) (node (node (node (lf 873787397950718084) (lf 2072805) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 1106053) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021021) (lf 66526426767385)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 835591) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 140202833862815)) (node (node (lf 84628054144109948558278664) (lf 3359023) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3691405347) (lf 117659019165736) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 7584145509)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 13422608456) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 140754468831420) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 12885991488) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 6107586587)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644342851) (lf 6510338081)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 123157382692916) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 8121098313)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405433594008) (lf 125358956118106) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 680003) (lf 61030076833839))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 16107217008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 794701)) (node (node (lf 810733704834072708) (lf 3375385) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040468655) (lf 835601) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954168982) (lf 128655075131446) (lf 104465954168982) (lf 104465954168982)) (lf 14027432139) (lf 131407546245323)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 131956697071716) (lf 105015911211163) (lf 105015911211163)) (lf 52232641470487) (lf 1144046262788145326)))) (node (node (node (node (lf 548883) (lf 1153054011731837104) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311901) (lf 53332287348761)) (node (node (lf 1433745) (lf 141303419248833) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 12885426183) (lf 129205167038635) (lf 129205167038635)) (lf 35738221944865) (lf 69825364418639)) (node (node (lf 118209782145171) (lf 3162407) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 125354526933016) (lf 132504104607919) (lf 132504104607919)) (lf 927851487757353094) (lf 130307497435301)) (node (node (lf 846764701413228692) (lf 3359063) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 110016382146554406048989228))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 1187973) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 136903762043081)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 16107044871) (lf 4094009381) (lf 4094009381)) (lf 141300197728441) (lf 140202699612367)) (node (node (lf 84628054252200188107194376) (lf 3309873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1482805) (lf 11275124776) (lf 1482805) (lf 1482805)) (lf 972891882211803272) (lf 8121098343)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 138551887888456) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573321) (lf 9298240007368016167084))) (node (node (node (lf 40134926082057) (lf 210015244632126) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 14362386518) (lf 819750800901554310) (lf 819750800901554310)) (lf 34638576148527) (lf 14899962058)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 141302345490649)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 131953475846196) (lf 34638307680295) (lf 34638307680295)) (lf 120410416439491) (lf 13282196226605524254760)) (node (node (lf 88521357631641) (lf 3441003) (lf 88521357631641) (lf 88521357631641)) (node (lf 34638710399019) (lf 136354072559706) (lf 34638710399019) (lf 34638710399019)) (lf 5839151123) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 141304359002305) (lf 1679493) (lf 1679493)) (node (lf 828759099802173576) (lf 16912523388) (lf 828759099802173576) (lf 828759099802173576)) (lf 105015911309487) (lf 1024077)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 1026930679425286276) (lf 7181492323)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 130857723322538)) (node (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844155546) (lf 15704342630) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656798742) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 1153054011597390000) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 6510288969)) (node (node (lf 1695879) (lf 9482761497348356702400) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 14362001415) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779502624) (lf 123710025195735)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 6913024071)) (node (node (lf 4228128799) (lf 3490135) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 131954281152576) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 16711884985) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 11275378728) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 123709622395033)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 16912449543) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545776) (lf 9371954918371161194702)) (node (node (lf 119307817394327) (lf 3473717) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (lf 58829174300739) (lf 8121016361)) (node (node (lf 14966579351) (lf 3309923) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 125358687682646) (lf 136901614280873) (lf 136901614280873)) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 141304358887647) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670247) (lf 15033475168) (lf 3288670247) (lf 3288670247)) (lf 69823216672815) (lf 122060489179290)) (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 141302345490593)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053955576194228418) (lf 59930565173291)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576115739) (lf 15033221216) (lf 34638576115739) (lf 34638576115739)) (lf 5973368853) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 141304358904033) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 1187847) (lf 58827026571307) (lf 58827026571307)) (lf 140200551866527) (lf 53332690034775)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 237595) (lf 3195211) (lf 237595) (lf 237595)) (node (lf 66524279136309) (lf 119859250413626) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 62129722712165)) (node (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (node (lf 35738222026805) (lf 17046683750) (lf 35738222026805) (lf 35738222026805)) (lf 122060287959238) (lf 7584194609)))) (node (node (node (node (lf 1597575) (lf 203416228479026) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 5973286937)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 15033171975) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 31338296188951) (lf 3195179) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 100066832859176) (lf 3959857203) (lf 3959857203)) (lf 119311039013063) (lf 61029808365607)) (node (node (lf 6375596059) (lf 3342685) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974297) (lf 117661166649416) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 139104396091621))) (node (node (node (lf 188423) (lf 8389500989) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 12214902838) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244527) (lf 1117012018962432152)) (node (node (lf 3422740499) (lf 3326217) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 10200743953) (lf 12685025453) (lf 12685025453)) (lf 9445602263833815416992) (lf 9371950412022486253726)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 105565196386356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 7584129065)) (node (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184537) (lf 136353804124246) (lf 136902151184537) (lf 136902151184537)) (lf 8855378520966094717072) (lf 69826572574799))) (node (node (node (lf 368657) (lf 140754603065566) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 1089638) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405487) (lf 1024091)) (node (node (lf 86321931657363) (lf 3162391) (lf 86321931657363) (lf 86321931657363)) (node (lf 91277957943850287122169894) (lf 15033171985) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6778593349) (lf 1153045214564909216)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 119858981978166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497035) (lf 109411845445267746617638954)) (node (node (lf 7084274890716363292816) (lf 3408241) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 138553498501216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 565269) (lf 140203773485231))) (node (node (node (lf 253959) (lf 141304224751841) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 11274616839) (lf 58827026554915) (lf 58827026554915)) (lf 9371810785588751548590) (lf 69825498701911)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 98966247473176) (lf 62126769446957) (lf 62126769446957)) (lf 56630687883331) (lf 59930162520101)) (node (node (lf 237589) (lf 3490127) (lf 237589) (lf 237589)) (node (lf 31339772715033) (lf 128655343566906) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 139653681234026) (lf 33539064504349) (lf 33539064504349)) (lf 122060220711062) (lf 132507192107217))))) (node (node (node (node (node (lf 155655) (lf 141303419347121) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 3416479) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977629) (lf 139654620758136) (lf 35738221977629) (lf 35738221977629)) (lf 5973401625)) (node (node (lf 647215) (lf 141303956250849) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 12214919222) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 69825364451415)) (node (node (lf 118208171548823) (lf 3195173) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 117657945423896) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 109964048269376) (lf 66524816023605) (lf 66524816023605)) (lf 14027448523) (lf 68727060930605))) (node (node (node (lf 1089541) (lf 2072757) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 139269) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 123709622509769)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 1106022) (lf 3288703013) (lf 3288703013)) (lf 141300197744817) (lf 122610245099727)) (node (node (lf 84628054252200188107210772) (lf 3178801) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3691405331) (lf 119858042454056) (lf 3691405331) (lf 3691405331)) (lf 936859236700815496) (lf 8121016421)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 128656283091016) (lf 101717107875993) (lf 101717107875993)) (lf 114912858317001) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 13422362629) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 6107521051)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 5033746499) (lf 53332690018337)) (node (node (lf 7969822190145161560200) (lf 3227961) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 125356405981236) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 8121098281)) (node (node (lf 87045020344130017658339344) (lf 3228009) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150418326558640242840) (lf 14630568026) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 679955) (lf 69826438324303))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 16643981317) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117047) (lf 1024097)) (node (node (lf 810733705035423876) (lf 3408153) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11745452199) (lf 1187942) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167352037526) (lf 131953610063926) (lf 101167352037526) (lf 101167352037526)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897094) (lf 1144045712696787118)))) (node (node (node (node (lf 548899) (lf 1085498367919390896) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 66526426882121)) (node (node (lf 1695889) (lf 9482770506747171700960) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 96716463925156082222497824) (lf 69825364418591)) (node (node (lf 118209782210711) (lf 3211559) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 10201382936) (lf 106114751766697) (lf 106114751766697)) (lf 963883583311200390) (lf 15369543845)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 125357211287616) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 132507057873125))) (node (node (node (lf 565253) (lf 8120901689) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 10200743941) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 119311441666201)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 16107233392) (lf 7315234853) (lf 7315234853)) (lf 106115557105825) (lf 140202699612319)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579221) (lf 128654135607336) (lf 31339638579221) (lf 31339638579221)) (lf 1663051) (lf 7584145481)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 139651399532616) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595529) (lf 9298240007368015970476))) (node (node (node (lf 79791760533807327459983364) (lf 210015244501054) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 123710025179297)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680279) (lf 136351522422836) (lf 34638307680279) (lf 34638307680279)) (lf 129206509461699) (lf 1925227)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399003) (lf 138553095848026) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 110620845065368920025317422))) (node (node (node (lf 1417373) (lf 141304358969585) (lf 1417373) (lf 1417373)) (node (lf 828759099802157192) (lf 17046683653) (lf 828759099802157192) (lf 828759099802157192)) (lf 105015911309471) (lf 1024029)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 129758144315562)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (node (lf 103366643761306) (lf 16107044966) (lf 103366643761306) (lf 103366643761306)) (lf 12617996332616565440534) (lf 7584210993)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 8120967257)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238511067168) (lf 123710025195727)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436416009) (lf 7449927751)) (node (node (lf 6375612447) (lf 3539287) (lf 6375612447) (lf 6375612447)) (node (lf 94300641436780481776779288) (lf 136352327729216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040714439) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 30239724199971) (lf 12080021509) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808193998979228) (lf 136904298930329)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 16912539772) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545760) (lf 8265145767599913156766)) (node (node (lf 119307280507017) (lf 3506485) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661720085) (lf 139649252048936) (lf 33538661720085) (lf 33538661720085)) (lf 58829979639883) (lf 6912811049)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 14362132566) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 62129856929895))) (node (node (node (lf 7379382255801213173892) (lf 141304358887615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 15301640197) (lf 3825541159) (lf 3825541159)) (lf 69823216672799) (lf 794715)) (node (node (lf 3556974613) (lf 3490067) (lf 3556974613) (lf 3556974613)) (node (lf 4228243495) (lf 14362484822) (lf 4228243495) (lf 4228243495)) (lf 4899512387) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 105565330604086) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1679437) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (node (lf 94902964506261946789871642) (lf 128657893703776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 679957) (lf 140203907735759))) (node (node (node (lf 253969) (lf 141304358904001) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 1105937) (lf 58826892337187) (lf 58826892337187)) (lf 140200551833775) (lf 53332690034767)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 17046683665) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 106993846205060452603936802)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558569) (lf 123157785346106) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 68727060930667)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738222026797) (lf 131957099724906) (lf 35738222026797) (lf 35738222026797)) (lf 122060287959190) (lf 62129722499121)))) (node (node (node (node (lf 1335443) (lf 2072825) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 57349) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 8120901657)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 15033491552) (lf 3288703019) (lf 3288703019)) (lf 141300197744829) (lf 140202833862871)) (node (node (lf 48930482233367) (lf 3244331) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187619) (lf 102265856147496) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 56631493189671)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 119860189937736) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 132507057823949))) (node (node (node (lf 319495) (lf 208915598770236) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 12482723845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244511) (lf 1117015867454455960)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 1843297)) (node (node (lf 7969714099905612644488) (lf 3424567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 109963242962996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175328519692063703115) (lf 8121000009)) (node (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614182553) (lf 138552827412566) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 69826572574767))) (node (node (node (lf 630801) (lf 140754603065534) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 15704342533) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405471) (lf 745501)) (node (node (lf 99516071190675) (lf 3211543) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 15033573472) (lf 11879702699) (lf 11879702699)) (lf 6778626117) (lf 1153045214564843680)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (lf 663629) (lf 13355938164705535279146)) (node (node (lf 8264866511433774596240) (lf 3457393) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11584825526706189451290) (lf 139653010145376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531272257321074708) (lf 1144046262788374734))) (node (node (node (lf 385031) (lf 141304224751809) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 11275395112) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548574) (lf 53332690001951)) (node (node (lf 84023517546408279781031942) (lf 3326241) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446953) (lf 100065759117336) (lf 62126769446953) (lf 62126769446953)) (lf 56630687948871) (lf 55531981545509)) (node (node (lf 499741) (lf 3178833) (lf 499741) (lf 499741)) (node (lf 66524279136297) (lf 131953878499386) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 1777753) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3414537844f08aa054c47788f11132227447b88cd039602243e58681104628dc19e8d09925e22dc508884a9a0b00b40158d11149e208c6828a369a0f292c07481c514a631246518a6e989306640308001143e1104223815301fe23c450088de986b24e45258a5b14ce10e4001811f023a06640748c3514861cd45198c49147633961d083649893047408f800314ce1cd451980e9033230d41a78a67005a00ac6728a4314ce10e40a483ad1a0e3424537844f1891342621c81491a2234245274c49989228fa688c6a90ca134261d681bb1a1212ec687c3151a1b1cb45314d0b940e2812684c86d0cb229aa683ca43087206ec0a48a29144201845138001143e294c0e588f71132232c4778153089e113453780890d3e21e42b981b909760c2404e4c35887206ec016802b0052122c0e2848914a620c44f989f9115a22c449889190682097451b8a33186a28ec667c39b06c930d60a48061144e000450f84470876110c5378a3f02a6333c4788573186924e649c8a670006047c08e819900c2000450f8cfd01fe237c44e88f102a60554016802b104628dc18e8d05867a24dc45989891949244e3e58912994b00bc0158ca49a07221c42687bb14c53406016802b06360cf41aa8cff989e24ba67eccfd063633e267ec02d00560d5449d88b7125e33ee19e8cf9904628da651c62919d124e6001811f023a06640008a1f127228ec07f88e11142233c6518a5a99ef19e44274cf58ce617da679c39906c933c631385b90dc133a634f85f69947292c65187351465328e0dd8ca314860e846748a6f08ce1cb4531831510ee12ea651c1bb038a294c396873314c6291c31385b919d229bc43a8ca2997732ec5194cef8d5617f2674ca27143e20c44f888b71422213c4268583122524e649c831b198728dc52d87271052295a657c02f005627cc45689850bbd24e61aa83d5998624ea120c6b10d660272001c11f023a06640748caf048203cc49c8a3b146608ac03080030002287c21c82d7047a243c44e88f102a60f541e783690752299c0168cd9146e339e6708338927303a4657824101e628ec519822b1272299c65ac3a906cd24e60748199023a047c657824101e628ec5198939045601845138001143e33641b58a37063a28fc0a98cb508e223c42b98a6f113a2334418808913e20b6466dc8b71422213249cc11d023e32bc12080f31271330e45b89f1106124e651d8a33045603a4016802b19b23392489c7cd0111229645a8938848332bc519822b023e04740cc80e900c2000c0008a1f1496339c51d80ff11be238c66c889d114a28dc478891302a608f4120831d05ae0b4466d8a67196624bc45b894b19860f641fa8a4299cf292c657811f023a03a41a8835319ce299c6748a5a99db0eec675c31504d933a6016802b0e322084411881f14ae28dc5358729067a291c497862d116e17dc508867310a6199c537869f14a5339e5198a5b19b708ac016802b0e321cb4393873314c6295c5238cdb14860c546668ce5946e338e19e8ce1926222b466ec9f3106110b6216807499b706ec0e28a530c4e16e466e86e10d3e336a66fccc91061337643a8cdb9062332c5374cd987360d9a66bc5df19ab22cc4c44cd3935e24da668ca071309333e5148a210d3e321c1f881b910ca0bac04e4ccd875a08841334ccb909a33264f88cc7942628424dec9bd13e1331635485fc99870e941b34cc188720daa488c9ef122132fe3958cbd9042295a65dc73514b532e61ec8cb7916e252a65ac36b14522884237846d013932ce18e8cb1805a00ac19e4caf94b61cac39a8a571042299a656c853195726444fb8a169953233c4b7c9ef12dd329e376881c8d0b172434284ff0bcd32962e185de99471a7c3704c7f98fe24c2650c23514b5327e47a892193b2248264ec31d07fe0ce24deca131379326e18d8a11142e22dc457892f12b224fc19d849302320d5a4b9c2c90505259626185590a7613844b989ff12c932462cb8c9099330a543b84c978dce1de43ac4c958dce1de462187591927280c50989c899230bc404e4c8f90de2172646c6e70ec5322e39c8bd89913164c3264c8788ea11cc04e4c858fae320e434885c9903209440f8c1098ff281c4f94c7d81f203dc61c4c7b9616035c5a249c393c2270a63cc4750d66219263bc1670ca131ce6398bd8987730ec5ea4c7581e60d5a639cbd30e4a2f52638c4f9174131be4568931067531b64348c6b8fa2217a629c011041a314a634c47307e1319e3b68771058615a403a4c6585da07fa631c81f17b931863ee87db0139317e4668c5d80ce230644e88c098b71edc5ea4c59912e004262bc5530edd31560088c5380ce225c4ff88be98a327c4627ca13127531362a88c4b8d5a1932624c41507d5311e227884c988b1e0c621c409107d31063938bd4987f141461ec54d09a530ee3938bd2987308e411d8c378022022444d8a01119930d644e8c33919a0222618c8af141130be418872d06f62e52616c3a7028930ae08485f898532f643968bd4984f302c4184c259722308e3968b9498430dec4184c1f8e5a2d8a60ecb4918371cb45a64c19870e2d5a60bcc1516ae0e1c59c4c1586ea0dec59e4c119822304e5f38bf10e4a2ffa608cc1117c21cb45f24c118e4e1ce45f74c0f976a182c5e94c0b9816303630b86051765302e5de860117b5) (q (ReplayFast.packedGroup 6 0x1eec53185b9062a204a67ec92f1a1e00b4015833d0e4e28dc6668a568fef17fc41c83bb0fed16860018cfd0b4126e650389b899fb048467e47a58f4a01d2489c003033200ac01489130696246409688e511d622dc4598a1113f634d45298d3f14de21cc08e4d3f80c2289c0008a1f109e2134340867905b224e269ac88b0239244e00189130b413446418812d130b27ec49dc9af11d516862d0837307021fbe3f78a368b4300bc0158029025a239447388b7115a24ec4c285a0922706640748121122629bc4398c498c3e299a489c5ff1225246630f86191891244e03080010bee17e433984f3109e296c50b88af127e27041aa88190646244c48c81529893294c4458a669227289c50f89130e45090651d8a4b033205245148a2100c2289c0008a1f0482344469a84391892110c21d8a6f147e054c478889d119a02242b98d3f10be2184359809d1a870bac1f84d3f8c3e299c69ec8711a7318645294d359a6a28ea674cce914dd34d61bc8cfd8c3e33f45334d338f821c8a698c93b14262562688ca4b048217fc51d837901d20d4c30f8a67103e29ac6748a6f104617dc51b8c9b8ce6102464d884e99d317fc30c8ce914a5341645789f4990f1c644264c61924e23be4ff88ee939327d44fb895c8fef296c11a8a328fdf208c533442190d6219c529862314cd090651d8379000600bc0158029025a239447388b7115a24ec4c28241087210842d04677836e120a210c8e9115e257447288b7142206646308a6b087228a45108061144e000450f8493092e0fe41658a3f02a623c444e88cd011215cc6438a6f07db213c2c1884c848323ac45989fb11d222bc4d5895d11ce22b44c2893111ca22dc50889c9127606640a4802f005634cc1f68a6b084219dc47488af12ba28a45108d05092610ec51f885f10c20fc41758240884300bc01584210cef29bc22385a186aa122e40d85de884306640a48061144e000450f8d050926110c21d815311e2227446680891062299c437887114c6294c2d08d110d9619dc52743ed8292122c1f68a6f088e0d5418d8323146e34c451f43ed829228a4510802d00561fdc42f886108761acc3588a3f013a0bac1f683f308420d0451b448b891629bc223884d092e0b3c3f74d3386a6318453588e9115e25740a484931a0b0fcc1fc8d2898c323ac45989fb1062207c53349398112055448cc8cd1163280447847f79452288442f88610f6a19cc34f86b30d621aa45298c61013a293c52f87d914b6298c37684970d961fdc32387588fdf01845138001143e213c42685830112233444e88f102aa19e452988810fde298a245c867023b20c45334003833203a408e811f000624e4079848b148628ec0dd8d0514a622c421c846714de246468b8a669a5f34e449749198cfa34fa458ca43147622c468c8a669163290c51d802d005600a441889f313f222b44588931123234bc6798a3706820fcc25b84b907420bd46994d2f9476290c5298d2f029234d451f8365095a0faa69acd3d14d534be0a48d2f1a6a28dc6a1831d186a28fa6a1c02d0056338a697c86d110620c45378a6313e219f445b8a1110961eec52d4d05948628ec0dd8061144e000435f81cb11ee2264477815302aa34bc2338a6f0d0e350c5338d0514d600b46958823193a28da682c02d0056209c51b831d1a09350e2338a6f087234fe4188d379992213a697ca43147600b40158d3714ce0e944458d25096e28dc1f98d2e9a6f34dc69f8a6a9a83179c2c0884a9a7f290c51d8d3d805a33cc51b8ce1193934ee3de884a9a7322dc508884e9a6f290c51d802d0056221469a8a37063a338a69ac42b073212da68dc31509753416695833c999f1a5c6824cbb99760d92245c93901e628ec001811f023a03a468d848b0912333a699c25d146534c621083ea999f10e4016802b199e20c45338d25146e34be6958340999f10e4016802b005227cc4fc88ad116224c448c834104ba333c51b4d1b9272047c08e802d0056346c533881f14d6208c51b8d2d9a5610241a04d2b926e22cc4c48d229a4300b40158409068224bc4988d211265348e017802b1a4d348645b88ad115e28444ad8a09109a12443f6883e9a37346c0e28a53127203cc51d811f023a28a45108d2314de11c423b8479147e02746908a6b07f220c44f989f5115a22bc502895d107e12443b982f50fea298c43a87d70b622042690c6a3190a343268dc93901d2052408e811f01e628ec0e28a531a3629bc017802d0056348c5338d25146e207c5358409068224bc49b88b7116628444c48d209a530fac51f4d278b82177a692c39f06c9348e49c811f023a00bc015883113e227cc45b88ad14222614690c84f0bca177a68fc8b11231346e68d8a6710e228a4510886110be1a8c352809d05de0daa68ec81d125e284c4f14d1b9a36347265dc39b197534765148a2110c2217c35186a5013a1f64686cd0d14b5346e016802b10ea21ac4188a6314d627cc4fa88ad115e24c44ae8d1b147e0d941f583f30682124451b82ff073628ca68dc02d07f232742488a3705fe333e6678a329a0f1a9c682c5510ca930d620d83ea8f531ea403a4939927210e452580e9186a341c5218d05147634661d283649a0b047c08e8199069e341452d4d17903e34563338a6a9a27222442587bd14c534160a48061144e00b40158001143e) (ReplayFast.packedGroup 6 0x292469cc73714b934b61c4804d025934ae6948ba50e862cb2694c7290e562c8a28ec5f70a3a17f2692c1a7036612e2690c5930b0e204a68cc7d70b5e204a68bc46710c134561dc81db0289344e31a86e09a1f0c5425a4d03870e20c2680c6051a4533e640a82e5101533a610a8ce3848609aa65dc24506cd32be34e85090bf5328e22782409943297c3bc8a5694230b3c24b47ef888e21321a9ca6706a61fbc508498d84560d9a45bc8b7131a179a508c36d0006284451747ef86a6299c3f78cbb06da03a41b78a3b1042207c1b28a5714d610e452d866714a6221c4388a6314de31146818917998e280a44ec7bb19b50d4e5338353000628bc4118a37122e292c44e8a119072345c31b8a52913b0eac51d831b005a00ac19e892f116e278c44e49318fa2323a48bc003145e18c441c8003145e18c44118a3701d200b401583ab077a28ec521831b067a24bc45b8a110bee345c3398a531946267c537435394ce208c51b80e906a6345c529888b10fa221c4388a4314d6298c5378d21087233a2456c8b7142209021a9c823146e000c517802d00560eac1de83bf1476290c519831b067a24c4456891712b60d4c5378447194234021a9c02d005221bc53182ff04ba0d4c4338caf0921330e33e899f888e213a4aaccab0bcd22ae4fb899088b3284c4c641218112116446889d912a9000e090800314ce267c4554caf881229aa4cfc38d005a00ac41889f3115a24c419e881b195d252e016802b0636338a2bcc5770af123561d68d1a916727fc4cf48ab8006330c53347f1934e0f4e04488ab11a904763f886ca800704740798a3b0242000c07488b306da344c52188a107a628fc45b894b104628dc18e881f19f133ee21c824099f30d94535843911d70ffc1ed48b3823a03cc09080e91476208c51b88b314860e944508a3f063a34ac67d48b3904628dc016802b103e34b4535411d949603a445988eb06da351408e8a3a9167292c45988eb8c523452457c93307b622bc4a748b394960484074802d005633e4521882311d628dc51d831b067a24dc45989891a1e345668b8a5299f303a40908a4b005a00ac68b8a531046207c6878a3714d6262420488b3126e0d02674c44706ca28ea65dca43111621fc68a8a52993713cc2fe41218c0e0482624c16707e124663cf8074919b212c3da8812824331240908a4312322332475c3a51a89048652580e9024223ac51d44218f96212a090ca4b0842048421c844714de218434f8d38824303a467481210bfe03a4411881f0bee28dc64d8a6a8843048408f8421088e34f45374421805a00ac65d8a6f084229ac4118a370812124c2d083409977208c51b861914a621f44438a6b1a42298a08ec37319f1018634088508007000c08e860700c232ec5334d118f46205265fc79f10291e963d187a4997734441c68cc2879f119c67940618006047430380f3147603a403084391a4a28dc1e78d19148523c66188932879f10e40a483851a920fcc1e78d2880c303a40cc8003023a03cc51d860700c20db46898a43114228fc1e988b713c6208c51b831d113b208452b85c114b61b9440e43d39306348a030c149005600a409688e7115a24c44118a371a920fcc030889d14dd0186014802b025a208c51b8d4911ce22b4498802d00c2290c1d288a1147e0f4c19e48a188b60d9244ec89d147e0f4c67d489d88e20faa030c029005604b447288b7142223a4457895d00c2125a120c67d109d01860308a270002287c427884d0d1a1a1c1678938823b000c0cc80e900c2000450f811d068e03fc46f88e1113a228447888cf02aa090465f8cbb145228845138a1f1a220e541c68393146628dc5218cd9048e33cc52d846708ca29bc04e857301121f344268a11116e260c6524cbb8872353400080610332287c1a380ff11be22744788153079e10e400180e91a9232ec51b4d11805600a46884cbf8c3e090603081990002287c08e834701fe237c44e88f102a6000c0748a67048210e41e78d25146e32fc6a48d4d86da0d926a5ccc713513526016802b005204b41a08d478fee239a65fc0e9023a299c52588eb8bfe35141d48a33197e296a120ca6700c206640008a1f023a0d1c07f88df113a23c40aa81531496000c07488eb04820db46a286290cae294a6a2ca29144217dc2fc836706ca06dc2ca8d3f85da0272689c38519f109060158029025a239c4568931048123ae53380610332000450f811d068e03fc46f889d11e2054c525800301d228a451085ff024223ac1d285f70bf20d9c1b2859505da119404e48eb94ce290c4118a3719660fd449888ad12b6124a2d0c7f712b509066598cf8823b292c0018199005600a451d8241148604741a4834f0b4223ac533861f1a21343634089138d9615e62bc884a91d700ac01488eb025a239c456893119f523ae52188cd8bfe20e441083bb14ae28cc3958a5a8b4300ac01485a114ce34443118a53111a34323fbca07126116860308a27005600a40008a1f111621cc5298a6f08aa113c0a988f1113a233404486811a26284445b88e5123204b208ec00301d200ac01489130b420d2c1a887f7025a239c47588ad116624c44fd811c9a6b189c2fb411d99f60472687cca5149e33f634a85f699f700b40158cfa8fef33a411587f714ce188c3128a53148e296c11a8a331a1e336c67e4d0f8f6a))) (q (q (ReplayFast.packedGroup 6 0x30e46c80c29193235c061408991a60222462c8d10111019e46480669187230c03348a9918a019a008c8a90021229e45380109147228c008489f913e004263ec03d18f930e601f8c38984f309c5ed4897805a225a699c6ed1a6538ce1df8e329c530efc7144dff874637fa73cc7471aa5252e1ba894a9cef182c68140fd807a03f2181c0a50605071e05181c68397028c0e541c981460722107c02d041d0846016821081ff00f407f40fb807a03ea11fc03f047d08f601f823c8a03010428045038082140a270c02f09c1259601789648b47029c2d1404f8052013a2d2c0a70b490146014805081b700ac06d4e2f856a38ba739c0ad1ce537ee0578dfa9b6f18c46db450f8092143a286c0490a1913b601b84ec80b3010c02c45bb815e16ea2dfc0af0b7d16f605785bc81c700cc07140e58066039218bc0ad062d077605581dc83c702ac0f140558086015202bc04300ad25ce14f897283bf02ac0ef4c9180923242088c0450221044e0228112822b011408a44eb806e13aa073c03301cd0c660568318845300d411441e181560782126c0470499092e023824a89df00dc27744f1806e13c2113c035044d089601a8224844700d41114e1b8156386a718c0331c6137862b38de0886700dc2194e75842a087414c48978dca1bbc37880110422225c4ff89049ce70acc18c4e71838a0e142494e6f80e610da736c053028939ae2a8864c994f1b7c36c81db0c79279650389e5194d39a62a8876a9ccf075425e4e658b32162c4094e63901a163440a4e6180a614aa72fc37318e9273e4f089ce940b28144184e5d80a6051a72dc21f04dd24ce4fb89329397281c4e54e59830212da72bc4e509a5281650289f29cab06c41f54e538b6e1b7a728c0cf024d393e3c9879500e9232e46580889c9b0ae414c4e4b8d3e2182724c2db05b20d52723c4571c8b1a0c42740d581aa104419d4e4382fa0cea463c067134a231a720c6871c7f17242f34e3d8eee20fa36bc6d7102938ee406856d102538e60d584ba9183076425c489b91360042180c30100ce2304494496993de25a271bc2cd05960d5271ac29307d138961008e2492cf28044b3499193ee26442f44e338c7220e2718c0c703060392717c1fb044d38b6029813c9c5707f41f44e2980a618e40a24e2780a614b2502ca07140a20fa712c7730e21388e31688389c431f044254e1f8a0e17e270ec6a910c9386e0d2818103bd38664c2812a9c2f06041f54e15911620e2709c78f0f2220aa708c88d1c1f16e440949f593ea27dc706ca171095319e28284e50a5124661f883e9030a319a3d6c7a112311eae3d580730f59382e191844f07b53826623884d1b8f11045ab447f9b8e184223ec47f012e11f2703c4571c0b1a3c427461181e618442f54e0396522f645ef8b7705fe11042484e0185d60a622bac67b0d9615d42f3449f895a127c1b14dff88ca04141b24dfd96fa0fe45c94dfb8ada16ea6fcc3771bef0c8c6fac43b06a937ce4f2881c9be334ac5f08def97461cdc5954d3f808e34fa6f6c7d908e6217a6f5c30b0fb2204a6f4c47910c1379e18e831b16a9375e6eb8ae69bcb2acc04e4de38e522e726cfc6e50dce2fb26becd7d1b3e365a465c9ff1195378626785549bbf20746cf85e69bbb022407d88d113b2238a6edc31d06713766238836a9bab3754573498793ee261a4ddc9f71375375e3948ae29bab1cbc57648e993ee23a26e9c4931a620d5a6e8ca09127e0d5a4a2c9611289373e1dc84b29b1b221c6c64dcd8f6a21326c7cdc915cd277e4f089de99a71e7405780ad1b1d26264c48cd30675372e220884c9b931eec27c89551095371e6d083569b3b2b9c6ce872d15d937161ab8c7d06a9233e46780889b3b02bc0568d9c9b871d145764dc190da345a4d6c9af1359324e649875a9b7f1da42aa4dbd8ee6203a6d8cdb115d936ee238885e9b7307f414c4db7815602a408483ab028936d618d83389b672bc46d8c72d15cd32a665480889b5f035c19e4dad86aa36ae50b893f93ee24fa6d4ca17138327dc4e04da782120e8c0a24da5821205126d1c61f072620c26d0c995135e250a6cfc98f140e27926cec8150f3a359a6cdc439109d366622c89f09b2f03cc2f44d95867611644974d938f72212a6c6cd8d15d906fe0df86ca9b2313cc2934d8f90f620524afca1d092622d645a895e9b1b1c945734d8b8cfa212a6c4c32306ad30c661889ba9b0f172c44c4d8581e6360e21d83569b0317142e38c549aff1de441f4d7d8646207228ac5eb0a2a04a26bdc011121e226e500889a98bf317c0444d7981e617aa6bbc2ad054e12626bac31b06ad35ce3b1875b0aba14ea3f7c7c10fdd35c60e08445092d35be06a833a9a4f035c6934d6d87ea124a6b5c387063a0fd419c48bf917e019a6b4c6730dbd35966b28af09acf2b8c6b2c72715cd358e1c688309ab713542934c598c6a356c5694899913231626b0c43907e612e26afcae71abb13e42f34d5b8e662b9a4edc0d706751f3e04487cf11a626944ed4433899e159c2774431886601bc2184d598dca2fc26abc33d067e0db41f984bc997f16dc65f442d885e10b26aac3a106c5354e3988bf09aa32f4c3148bb49a9f353c5d086291739353e3168633176535365da8725176d35166a28b3116461cbc5964d459a8a1d2439b8bee9a8b2ea43988ba49a7b) (ReplayFast.packedGroup 6 0xfd47848831109a213c4f986830d021fdc4a68f3906760f6c1ec80d3127136de5648abf1b6e2b5a7a3cb950f762e4264fc155193e0a127a2c3bd074a2bfa7a1c5c50de6249279ec0d71ce2168419d428b85161db2784ca1d116a285c49983f5088228cc56086411bb63cfc7848f3c9e8317042f44f3f87ea07042494f09841a3c2279eca1712663ce450a894d063a11041fa83db067602d40aa88f50cca22a279dc5c112493ce618e83fd1c853a3e50e88b5142a253450b8933063a11041fa83db07b20cec24880b502aa0b247474f37835612e279ac01d0032011a2aec75b0aba1d8a799c8b1123a0a141ef80b502a93cc62108bf29e5f1f045f9493985aa24e2788cf2b07b53b9e58d8b51103e3b9a631cf1118c63bca761cec31651318e7888c629e5b1ee46234f2b92a22872794c4d50bbd3c864128bea9d2b082c74a4f119e423c42793c82517893c96334866518b93c8e1c58edb863a3b6a790cf0b0cae1d045e28f1f904a2f3a788cf111e3b195c5e74f1b90422fa278cc7bb188d360610182091b013c5e67f8a769e2b207c5e64f1382120e8c1b24f11903e3c3e32b8bcc9e1b17142e388989e17195c5934f09904a2caa2e8c5d1113d3c1e5728aa518bd3c1639a8be09e071d043a58ba29e0304242fb4eff979a3bf639a8bc69df71bcc77cc5cf13293bde6038b371deb1cd45fa4ef396523bc67618bda9ddf2cd4776cc051dd71cd45f94ee996363b9e5a78ee58e6a2d22771c49104b2376a770c73717553b7e17f84909dbb04241b24edb87f63b6610483389daf2f3c76ac65717b93b4e1c58830916f22dc4f84ed18c02180c5d04ecf9956212a766c8b514393b2e22783569d931bb43e089951d8f28544254ec58dda2fc2761c73517a93b065f186ed17c13afe5f187c117c13af6229845118bd3aee3938b2c9d731f045f848ad915a27c275bc241142e249475ac6e517e53ace3958bf49d6303a41b24eaf8f822d22654c15118a9160644d88df01f5140e02084511096160465485029d5b029c05186ca95b72b6c00e8019003626ba755c7411659289617f8a249d531384008896a9d4f1b945a44ea5903e2cd2751c31d1329054e74781529d43227c4794e9f88a2377274ec8e1119d3a6e40f8bbe9d332acc74bc995142915ee020857b0a0600444b84e95863a1fdc4ca833d1bb61ba437580d901a60fec44c8665117d3a4e3958bf09d232d0c33a8b409a5f11046978a769d1f22c46194d0d9a1a199462f4e8d9d1a0e441c38b1a9d1b2c841c58b3c9d173a2c1bf838b16713a2e58d8375163929de1fa8a769d130c8c1aa4e8797b619645e64e858b1616542954e8388760fe42484e81852a246273fcb650ef22d8273ec1b102d539ee17582ef03fd39ce14a8e4f0ed938be727876a9be7012402285f89b8f16542874c5b97ae19645e44ab798b62ada698c441089e2d5a62dc84f1566371a61acbfd0ef22faa55dc7b70eb12ade5b7899f16a92a7e54f8bf70ef22f92559c44f109d1ae604b86ba8d6b1ae404c86b4955f06d40894aab836a0452553cc5b17ad2a8e0548058953f1ddc3c18be295372f4c3118b0c952f2c240798b5c952704341b24a8f935e19644f54a8b968a2d043058b4e950f0ffc3c18a7f11e220fa541c76b05721eca111c1fb044529fe1058c9c94f72d841d58b0c94ef0c741c1820b0671294621d837709210ae63b582b90ee1088e15a8222944b0c8c21d8377046a0d54510cd3109210096532802493ff29344ff49f7948a27da4f7ca3d13dd27b653689ec93d729544f549e994d227a24f3ca7113cd278e53089e293c329244f049d9947227624e9ca3113a5271e52e89c6936b29644da49b3946a26ca4d8ca41136126be52889ae9427116c61a409d945a02724d2ca2b1349010e01880428073288c01c4957804e255a503c0351c5d280616f8e7280b300c402c40558062015202bc03100ad013e050804e80a30284028404f8076013a028c03b00a10276512809c803b007404e401b8036027200cc01901390096557802493ff2a5c01249f7951e00924f7ca87004927b655b802493d72a7c01249e9956600924f3cabb0049278e555802493c32a4c01249d9950600924e9ca7b0049271e5538024936b2a8c01249b394fe00924d8ca8b004926be54d8024934b29dc012409381260092048c091004901260248024808f011c01240438086009201cc0390049255e5108024812b02540124045808a0092033c95700cd00464ab801091ff255c47f48bd92ae22f2044c9a50111229e4d288a6918b276446248a993b222a2451c9d9114524ae4ec892a91b327bc46c489f93de227a4cdc9ef138d251e4f78946921327bc48448e193de238245dc9ef1175266650089d292eb28044ba491d94022472483ca01120d236e50088da8def27fc37b491b93fe246a486c9ff121923764ff88dc924b27dc4924995940e37ca265ca07099507de50381f692c3281c4cc494d940e2532481ca1312050b7650982dc91a3258446840c392c2030a4a8c96112a123b64b088ec91a726bc46948c9935e23224bec9af133525ee4d789948b0b27842c2481d93da20724b1c9eb103924964f3881c9207278c40e490193d2207237bc9b10ded23664d986f691af26d437b458592f61612469c97d0b09132e4b184ca85bb249416e41f7920207da468c90303ed)) (q (ReplayFast.packedGroup 6 0x248c1424f93953a294c56e83ff109a0fb44628089119623d44918f91107e19b433788bf0f163e0a7c8c31d1412280c4998925196e0f6c1ec81f50eae0a1403182091f1f05547c6c0d3067d3e2e18e83ff1f0e0fb47bdca17142a24cc4a68f391db60f6c3368f7b11de22fa7c3c31d07fe231446588f51f0e20fc336866f117e3e2676d82a5197332e44974f87863a28245018933196e3dec1ed4f858eae0a127c0c0d9067d3dfe3188f009ef70c7479c833b1de3034c0aa46fb922610e4229844f08a21104778866715be2ca45af8b8d074a1bec1c48b0b1eea3dec5d985c116be2b745298a9d063a0ffc4108bd3041619b43378f7f141224cc4558925067e1bac37480d31136237c61980fb0d1a17a27bfcb0b171a0e9456f8a5515ba294c54e883f1afe1e2c5eb88bf119615cc1b283631bfe040435d864d0aa60114124801a8df72e341d28f7b171a2ca418e83ff1efe2c2c06b833b125e24dc4528cd5141e20fc336866f1f02170448185df0df63e0e4108bd29f030ffc18e833b126e24ec5c683a515ba294c4108bd30f16317447c81cb1a5a353c41c4f7f96522b7c56e8a53153a0ffc4108bd314fe24bc4528459198e283c41f866d0cde1e2c45f88cb1eea2ecc2e08d418d1a35024aac68d12aa10827bec82116553dee2ff88389ee320845c74f4590422c326dbcf451b6e20845da8f7116c13bc6778866716513de6339867d164a04242fb862f16461ccc5964ef18cce3bc27bbc38b063a0ffc4f989f11a161fdc4a6883f1e46376c79c833b0ac6080c06985d7117e230c44f890311de246c3798155050a0f7a773c73717e1244e4898ee69ee72d347a7c7bb16913c2615283de9d3f1bac374889a9a1b19f47a0491392262f7440f8ef298c71f045eb42f987060fd4220831d125e24dc3fb8cb7198e33544ad83db07b2213442784930922067416a858302de0be44658c3307a623dc45f88b1134e07240aa869101ae181c2e685610bbd244e6318d0d166a30244898e9f162d3ad62e285c711353a7e74f8eb518093ade05d80fe9d6b20845f4872b17e53a7e06b83890c3229ac5798ab5063a358c4f989f10fee331c76d833d066e3d3c229845110923cc47aa4e9583fa0a5a489cb3515ea29ac55a831d0c823a541b6837107160e0c5b58c051732244c4108f7517d22efc105867d0c02170474f8241142e285449988ab124a253419f85e90dd61ba41ed80d901a6227c0cc88f302a93a7e2e0831d08720d9407485e91d6a263a4d4c4531d3d244e59a8e95071630141b88b6b07062e641b68af514d62bcc55a831d07e60fec4108f7517d22efc2e08eb70b82180433e843908a6114425b8365037603a42f4897b08b2286c4d489131ea93a5659a831d0c823c246028e95173211047b78a771e353dbe49787f7198e09044278bbf0ce618c42fb8cf502122daa74ac641166a3c2460283bd15ea29ac5798ab5063a20845f48f731ede3a545df86311eea2dac67a8eb59d6a265267ac93d142a0d5c42780e919e93a561208e9514293dd61de86311ee13dbe5358af3156a10e42278f6f16d62efc1b2867d0c0203a474a898f0bd13dce3208b351e1230141de85c1177e18c441c4f719bfe04242fb836506ce1a9c231801b04953dbe21c844f1dba2daa784caf3156a185c41889f30fee3c245cc84411ec70cdc6b54f0994d62bcc30b883113e61fdc76d8487156a045c16c804f08a2114c4f88cc713f626b479c825c85b3185c41889f30fee3b6c79c89fb135a27c466382d9066d34366318d0d1e113d6e1fa8f3c9ea317045e04f09966e3bd440f8c069a3f2e6c21d8b6c9a1b207c7ad8d0d103e0e2c7494d0d903e0c743208f09090e3d6c7b18e930c2e20c44f989f113f61fdc66389ad19623ce476d833d01ae1d047af8f61009e0b66229845104bb185c7a881c71a19013e18e8617106227cc3fb833d01ae034c76d8f39196227c466389f91a3e2534426884f0d061a047aa82cf05aa0b6412e83e102aa1d2c47988bb009d3db62108bf09ed72fc43dd8bfe9ed30f6c7b3c1490ca13d963a18baa9d273a4c7ae4f63890e0c74016820b040608247ae8617106227cc4f889fb19a21fdc66389ad1e723d7c7b08f4f066e212422984511a1a3d440e380d71eaa10843e386651b02231c46bc9950bbe131446b4f61904a2a8219bc617106227c4663884f0d021a0c42689f30fee3ce44a68cd10412080c105802d063a19947928d81118e30cc4ca87c90f9a0b5446b84c507b20cdc2ef4f5f904a2b827aec82517cd3d6e59988251d773aec5954f5787e605241ed4f4f8c2e20c44f88cc71096213434186811ead3c2640f8f091e9e2e5c3a08f4c9eb3185c41889f30fee3b6c5218a8d159a21347abc4511eab3c946194f4f903e3c247a78673063a11041fa8f550e823a4a7aac8250ca22f9c0a4861707b620c4682894e9ea70c745588aef1ea624bc6278cb706ae3a7405d83da9ea70c7479c833b01a62ac45778e9d1ea624f274ec3571c923a7407e4f53929a0f6c49c83d89e9f3b8c18e884f08a611442208b97159a2a345218617106227cc4fd87f7135a3ce476d8d0d1ea23d3c0e34f519e4a23e27a7c0d7067a082c7a6c825171d3b8e50b8d051dc62e5c7a5c61710613b8e50b8933143a22d422083f51dc53d267a182849e130c743208ac114fa2ccc59086170882) (ReplayFast.packedGroup 6 0x34be0278ea5009e0c74139881f156a2bcc7eb8b9908820fd41c18337162e34bc33c86830d0219f45df8f6f1f3a18c479c8b6b1d1e311c67a894d05b134be6978f1a9fbf17042f34fdb9d6a26527ebc88918021cc45f94fd5871235bc76d8c5c9fa311044274f9d8ce619f47ce4eb7863a0fec75b4f9d9efe2efa7bdc58f0aa93c2e785864c9de7199c5ed4ee39136244a027cef30cce3bcc02782731ef62ccc6028ee307063e745cb4ee384e6013c7bd8c0516663b8c7cec8831aa53dee50b8d051f3a3dec59a4f9d942e34147bd861710623f6c7464f7b8c2e3b4a7bcc91b05093dae5fc86e717cd3d661fa8e709aa72ffc6a98b329ea708d45ea4f0b8362194a775c7351721071e0e38d81918a23f26a4c55f0d9528ce1248362930b1cd45f7407f80fe20c249cceeb1669235e38c8354809f013c77942fb889e3c045af42d9863a0cec1ed83d901a6067449c425d8f762f52027c25d009e3c2c16c8657179a19a433282fa85b3213c32b86690cca293c54c8ad9179a0e2c30b8ed31a0a3dea03fc9fb135a3ab2027c6790d02293c54c8ad9164e2f3430b807f1e46013c792891284bb09cc16c884f0882097459a8b2111062cc47ea884a84bb09744278441109619a43328f6b05f7035c30c8389109e1144229884b063a358c79189f313f633443fb89ad19660cf4756820b04063f5c463808108421f1c6c088d684bb212c42784410cd23dac427844108a2114c425838b0c2e3c8c76989f313f61fdc4d68cb31d5a097455a8a8d11062ab43dd8aa485b30c7433986830d021b0416c8ac1146629f4599864d0ca2052417d8afb071a358c06b89f30fee253419d83fb1e4a244c457884c85f719f45928a7d14662b0436086810d0619cc17d884d115e253c68288311ea63a2a457c3e107b60a8c16a8f5485f7113c7bc8b1c85b30bec16c46c38ac6317217dc3890d821b1406b82fb01422bbc09689851da50bee1c486810d0619cc320831d00fe30145338ab10ca2052417d884d066e2e5c4418bff0f7e30cc79283fb115e3b6a17dc07f1562299c332866907121b0436186811092244c7ac8f2511060fec76d8bff126a24bc49b82fb13be32dc49d8d490ff13d8e48e82849ea704247e842d98d82190416c8f5315de2b1c1c58ed3089e27c46278e89046a2b927a9c67d0d021a0c7b18c0514ce2ac45b4844f06e2311c7a983f507f62e5c792888318661efc5ff4f638d821a0418e838b1e463b4c4f989f10fee313c6598f251ec6113c542891285b319f43398fdf05b22af456a81090bee18bc7ce4fdf962a2ef40848fd10c993f76268858f0a190b6633286690d8219f434086830ce6190418e838b1e463b4c4f987f7129a32cc79288bf11de3f74027800714f22a540aa810907b617dc1fa862f05b13f7621c844112262a3453c8f13152901fe34086831fae114403f4f63809e00f401f835d1509013e1c586171da627cc3fb8cb31ec6013a7edc8831fb32cc47adc72d165935be18e83fd1add0cde18e8f5a80ff035c30c83890d021a0c18e8d631fae27cc03f87f7066e0cf27ebc0d70c320e246b18f2313e627ec3fb893b19663d5401e803b02513f563dd8b2c9ed730145cb88831ed53f4e138876c9fa317dc2fe84d10b1e18bc28642d987163b4c4f987f71966013c3a58a90809f0e2c16c804e9f9f0e2c4188c7f1e713c8e1c58f229eb3212422086810d063d645cb4fcd880220fc15283d89227114c2288c3284e709cc7e289129d970c8c7654fcb87b20f7419581549f932cfc7e3c73316913f163338b449dcb3b9458d4fc38aca16ea7dfcac50032007400d89d89f7b199c7df427384e6244c7de8fbe9f8327cc4f8894d198e0f6c321884e9f7f19745e140b9929a02e27dec66712253eee48b884e9f7320845504fb790422f127dac199017605527d9c1a30cf630ca759ceb317d53ec60cd8f92817302d405c83df132a0b4c7284faf916205527d6c933129d3eae00d89b29f531c041084fa7803627a27d2c6231ac5252e4a58a3a9f130c747c44fa38bda179c05f80fa9f433b745924c31986220fa75cceb917f13ade104833e8b3f167c365425b84b60cfa728c7550509000e0158029000604a26a4c451089e114c18e86810cfa1b144628c331a9223d44718c5d054a0f7c0aa8eb71ca13e7e08481429f3b1d2c5684f9b926e24ec0944f7b888211442298f7a9f33376c76d8f97840631527cac5cd017617a27bdc83113e61fdc76d8c5d18661a047bd4f93863a3b6c19d88a9016a23d40aa4f7b942e26ac47c8f7b18653c8e6708f229ef715e40e386ca84e7244c1398c578cce2f7a37dc82117d509ce18e891307fe1bec3338a5315ba2b7c5948ef304e6020c62b837107060e245af8b8d16163dd45d985c10d1e3e544274c579ef6213c62b8a169ef70c741ff819d07b6253c62bc93314fe3e0a139cef316522b7c56e8a530c820c741ff8f93058e3dec1b8838307122d7c5c68b0b1eea2ecc2e08f97109a285c50a89251a16253441f83db07b219b433787730eaa09c413988a917ae315c47a876d02aa1dbc058859313d637fc00d4f7b95ba294c18e83ff1f2e3dec4264f978f9a2f527c9cef316522b7c56e8a53153a190418e83ff1f160dc41c1838916be2e345858f75176617047c98f95942e28544928d0b129a20fc1ec866d0cde1d540fa82a5118e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e62299c94f142e4072289caeb155a02e41ff831d0d7e114c228844111b217fc31b86290c662c4c5dd8ba91f62035c3468937119624ec47b8d2d0cde072a05cc3ff063a02e42ff86370c5218cc28985850a66213c50b8a15126622ac685894d1fc220fc7d183d907b61e143bb8175115223d437b8389160e197475b46f7863a0ffc7f08175118e248c64e8203050a020c32e8f928a670c741ff85850a660e2453c8a2f160e26a45824533863a0ffc2c2882d0d7e0d4c2998a09140624cc6638fb114f22644583458581462af48108ad086a700ac014835319623e6c51745338cba0ffc41f8fa30fd61e142298fed1152385447e803d007629e454a81cb1e8204ac47689968a270ffc18e8b1317762ea47d880d70b8224bc49b845919aa179c28985de81730ffc18e8cdb0172213c50b8a151266342c4a68fe1107e3e8c1ec83db0f0a1e0c3bb8175099222a446388bf11ea248c7dc865d03ea0a147868083124a140e0aa800d0e621bda0fac933040607d419f85d7124902e666d80b904b71cf426440b999b6197405c873d1f7102e639e825b1406331c18e83ff141224cc7f080b907120db42278fed10422e3c5718b0d178a076c2818db684b719747f6844f07fe20fc3c184c9197a3ee43c28fa301720e24229831d0cde405c7b188a90f7a238c4258a17115620845c78bc5161a096c6db40b988a2114c1ff831d150e3ee465e84c9017228245018933196e331c64e833b1db6212c6c982030f7a30cc48e828507be05c462e86611e6513264108ae081730ffc41f87770f0a3e8c5438cbd1f72114418e87eb1d7a230c46387bd1246212c50b8a15143224cc4a68c9d06763e7410180b9113e173c299892509921fcc2c24e1587fe20fc7d187770fd61e1422890171ec61ef47ce8f2b10951fae79c892f198e1fac4254cdb87fe0c745568a6315d62bb446c884f142e285449988ab1a16253441f8fcd07b605d42b188a911ea336c1c1838906e22e545898b67104219745f28bcb1f6a082c7ba833f1776176c7a04cdb82ea158c46389d5118624cc1ff831d14fe327419d878d040602d47a1889e91b3113c2208b67172a0e9470a427b84f6280c7c88cda84f717041ff831d107e3e8c337866d0f061ddc45488c318ba23d46198ffb142e28544558925129a0f641ed827b02aa3ed400685eb09f22362810c0d71f62351c696501f8d161a241ff831d1f46190c330866307b631744a88c33143a3fea788c3ff063a3e2c7c98f111ff53e1e1ff831d196e331c1ed8ffb07da06747c3501d87b21d4c4264eb79f6a3d024d4c5c11322285c50a88ab1a16179c27b901893233d8c2e0844f10961ef475b901901a628244d48990a03711442298ed30cba3dda12dc25b1fcb170406985db1fc9140e2e0831d10961eec3de8eb7019a034c0a389a900b2144480c8a09115624942f784c90a0540667d190169d6f3adc80bc66f0cda3af280ac8ef1f69400e4a88a0e9d4b3ffc8018ea4a0271b9c492501183b61b72807c38513b53b7e2208edea01b222c805c3bd107140263a48d4e8fe31fc434850079d2e2132802c04d0b82035c1c4831d130e23a449989250bbe04a419e8d6f1db6136c26280ed1f2d3fb61c18feca0073ffc40f900110421cf45f45001903e30027ffc9851eb72cc47ad8b329ffb1a8434e8f349ff711443d4c7bf10991e9e3d387a89ff3076c1d184b69fef02ac05786e29feb076c3158da69fe735644814ff1808200f42f54f81863a0ff47c04fef9e022d5a7f6c4411dbe3fae766884e9cf30e2c1c18b96930b39e44c24edf87ea3b7a7f4ca77178926164c28bfe9fcf07bc1424d8181ae177a139cd811f8a09ca7d1c4011dd31e1c41f487b855e20fa139cd8104e62d44774887b1f462d327f2c0fb0bd13e8e58d873116913e0e0e28496915f0c8c1ab8e9d017622ba7a7cf4f10993bd63178f009dd33ba46c0c04f1b013ace3978bf49b032cdc7598b371dea20846034d2f9176230a43fc6f3113d0be627a8fe284bb237444c84f51f45013e139804f1a5e2ca443f8bdd04ba222417c8b8c85f736040e442f994a62b7454e865d05f229dc7c1425d9a5e09cc027887f17ba2f6417d8fe504ba21327f2c3ff142a342c7f24e5183ea3942701c93306750bee139804f1a5e21fc5ec8bdd1652113c5af8e030ce63f9c5858feb14123fa417d89331fda2eca17dc63105f53fb654e8a5315ba244c1ff831d0b8224947c68f829fd319cc7f44feb8ce6113c5af83ff15ba294c54e883f0cda19bc3c38ebd1fd33dfc3468bb29fcf0e245438f829c0734bc027827310fe2f747f38a03198e380a7c6c20b1f1a3a7a7f3c3ff1fcb20fc3c18f829f3b231c49183ff063a3e727b1c3ff125e22946638a0f109620fc3de866d0cde1e1c75e4e0384ba212a43fcb2915ba2a7418e83cb10fe21ec5c68bd908820fd41c18e0312ba256c4ac8933129a331c76d8ddb07b60f6442783ed109a080c0ce82d518661ee47b14d2f8cce34ba7c8c31d140632dc1ec82d507b628244998fe101122314619892311ea3e442e38eb502aa080c7c04fb18712276a478c8f106753e7664e8fb11f393f8e2e585e69fc300ac016833e9faf22ac2f74503909e114c5598503135217ba7cec3df04060a12783ca5b1e0d0cde1c283369d1f3a3c5984f6f828605140c381e09d1f208459687251655) (ReplayFast.packedGroup 6 0x331c2208b97111a2bbc55886f90bfe14442dc8627177a202c2e087b50bbe240c42584c509c21a344b3891291b30974220844f08720d4c1398cdb0fd623643a08cbc91b32e3c44688d88fd70ffc220831d0712144c7d88a6715622bbc5cb8be7125e22943f5888d198e283c2dc883f0cda19bc3c586d91d7a19cc7b64cdb8882113c21c835304e636dc66d8cbd972e223465e4cdb8882113c21c835304e6336c536c74b170e22345364cdb88823bac227843906a609cc446873519b63fe45b14cdb911a3fdc66d4e1584e60d4c4468ff70b721b8c0ed8cdb9462015466d4db784ba0ffc2208353063a09cc08b83890a263ec45348af1172e015466d8bab0c3a1d22684cb150e822c3266dc88d1fee16e4296870909d22054189807503b21b8a3f5cf030fd62eaa65ecb691ff22c52536cb591ff22c123a4c8a513fa3b4c773425d8882113c1a9831d04e6097440f8b6b17321d241f98a6d0bfe18dc3148633162e2efc5d680d71f62170449b8cd50bbe137478d4a6d910e1a423a4c81f110e113c5b5844117320e9457a8a6b14da2bcc55a84390e9212dc25a81bb03b20c4c03a855701ae1a442ff86290c662efc5d690051a5a285c47387f71faa244c3468f308d230e9441c43cd8dca297212ec441089e0d4c18e82730d2217fc1e683f304ba2ad45798a6b16d62e64602838b1da627cc4f887f708b20ce419d8203019a144c0698b170c6a18ac0ed83a315462eb45df813d0b8203a47a085eb0d1a13d4771425d84ba3a4a4d1cfb1125e3fcc2e08743177a189c5d549858c6a3d9212ec88107e617fc220844f08a60c741c58ed31e461d044f989f10fee116465883390676080c7e780d701a620945c78aa114b22b845718b0d085a18d431581db0aae16dc5d18bb50dbe22fc339825c879b3bb41e68e928fd71d0c5f343cd910217fc220844f08720c741c58ed31e4627cc4f88cd10fee272c6638cb11f9e1d044128aa115c2236406b8513067a0f341018985108a1dcc3c88be30f8e212c2be875e8d23110421c8353063a09cc3f58a6915e230145cb88810d220fcc21685b70f461b643718673095e076c4088b150f6a34247d8469194d21a423f5c441089e10e418e83cb07161fac1f9851313462bd45b58b99162e223402cc1db074612ec15e843503161b8c0a385b900b1268e18e838b07e6144c3a08441089e20944408ff7171e2c344d181db135316dc37149a3885a00c40198a3d1462076c1d181468fd70e2c220844f08720c743f587410a261d24440882511b32e3c5b08ff916191fae1c58441089e10e418e83fd07f61fac55a8af314d62e643a4888d0c3e035c76989f313e227ec66887f7198e24ec19e8203130a236479849859d7a244c2b08eb50bbd236633986d90dba16e40dd8d2d17591fae2208741087220945c78a590d2322047fb88450f4a0764348474996d62e6458b888d1ff11a4625c88090dc50d4e04083528c8713241ec4585867614ce2ed88308a27187c06b8d6318fe0cea281c6051e8113260f482a105090d4e7478f5a84f70cfc77883de84b707b410840b98c0a17042f48d9910610206752831d04e61afc4c2882d0172144c26480810bfe18dc314863304b628bc1c4835284b70c741ff85ff0b0a096c1c48a79160e2c14299868f0d0e09ea12dc31d07fe17fc2c2853304b628245018933196e331c7d883db109a29e4583819d0d0e3e4212dc3ff063a268c32e866d0cde24bc7d88a79160e1a3c788408187fe0c74281825b0101140e7f08cbd114a1e0c507883e81031cf404041f59f1a30ca040c3ff063a3ee40408a03196e331c1ed884d07da06743218f90810302041c183711f720e2433983ff063a20fc7d1901f0cda19bc3bb88a918ba22fc47a86910d1e1a342e08c331ff6285c50a8925129a0f641ed81f50a051a467a287eb1fde2e22040c8d9150e32f41ff831d01021d245438cbd134625644978edf0d21268e3378fa30cda231c49183ff107e1ddc32e831d196e331c7c383d91ff6002414246918cde3e8c5438cbd0cda22a44d183ff0cba020418e86bf1f620cec2eb85db13523e4c788869107b6010401e894f115617aa4d4c19d0d1e06841ed894f127e0d5c3f58f708103021404080870d123e2a46cc73115c91d265048a03126632dc6638c9d1db60f641ed8ffb109a080c0ce87b9050a248c7dc80888993144c05c86bf099218dc31988d907121d2458248d9863a0ffc2ff8585105a0d4c29988d9126e229449d8a0f203200f401d8a791323035c09448d987fe0c747d88edb14f2405a299c68d2011132605c85130e7a13241c485331e891fae7a28db71f6d14ce33985330fd51bde069889e899311445438cbd1f72132437b8a09140632dc18e83ff12660cec0698edb1e7219743368f9d1e863e6237bc44f09923ee465e84390ce60f2c80c865d0d1a1bdc3f5c4411ee11bde44586dd03a607644108b61178a2ed41d28651152605a2299c88b2021144e05c8aad14c62bac28986f70c6e2c4c1c485328def2bac5318aad0a660e0c1c48b95201a2c4a299c3ff063a14cc5048a03126632dc6638c9d06763b6c1ec83db109a0fb410180d3033a0b544678089113e248c7a4453387fe0c7441f866d0cde3e244638c5d13aa14cc3c68a7f125e32dc66383d907b621341f6819d05aa30ca299c31d0a6624cc7a1833b01a6)) (q (ReplayFast.packedGroup 6 0x2622201ca41151e28f47e790231472100c832c82314d1100e51e8a8f204628e4538840306da0e045188829197a18d452c8fe78e7e2922201c44f064628ac511802720ca20c44f989f11a1625346638c4f1f9a213455983ed06ae0d5472481a10112232c491882914b23f9c201906f8cda22fa7f3c3d91afe3f9a832c5ff006600c44148a590c3e1d045188a3520a3076c1dc8146a04729c422783231456288c00b8015004e004c1ff9051204627a483285db067624bc4998cc7189e32dc504884d15660fb41ab8e4907b63f3441f81a11196158c0ba88bea0cb0ffc22783231456288c41889f313e21fdc4a68cc7109a2acc1f68fc11e720b62811d05107fe29c42278323002e005400990230c5218dc52689d31d4b03cc06b8ea4a047222c538844f1072005c00a8013077626cc82883231042296453f892f189e408a65ec033006232f2828c03300620db41b98375146229a431b8cbc951f005c00a801320ca41bc4f6905108d211ac04e86ad0d462a3a83ac7b110154146837905110be21e483a8a54a0ef130c29d50758026005400b9062a0e734147a5507185260272837d05120ca21b400b80150026217c234846b013a1ab4351906d935e195c52a5065a0a241927c9cf93128541ae25086dca0d335744e3506781f217a2832c0150026005c42e887910da2954831c66713d941864f88c4f06b1417e414873914b1416e81a8024a0b3059482d8654a0a3005c00a801320a241644f48097006200d481a8a65138e093439a8a35062a09a282ec1650ca1416e3b483f0a0b311ac00b8015002621cc43086a50d5e207c54789eca0af1ccc4e35051a0a21f6417282ef002e004c00a89c7004a00c401a82690e6226ca82ac037006a1c42829c90313e1414604e87d70b2e163400b8015002600944e38f89806e00c400b801500261cbc7c4504f8e5a27a2826c72514b13cfe21f8f3ea097114c7225049871a144a823c7bd00c14116019803103b618d409f4179892e05e4248504390d621720bfc17f208305ec249503f8c5e17da81ec23b14b940ee21885eaa0731a64430503787fe281281ac72d14b940ce123846306d1408681089b2a06310ec520502f841a101419c502d84722972815c4551c922132814c2930ed9047e0dd80e9006600c42ff811f027e28c2813c44706a9406e80d8a58a04b408451e502386aa408611a8a5ca00b00c401a9004a03f295480ec5b90a59406e3938a5ca0331a8c6425017806600c40e881b302793c8e78d8f2303c140367cf89fea01303a40dd813c9ba700cc0188147028606ec0748dd2a00b0c541374ff98fb21f5c04e4ff39e1a24141074fef8dd21bac44c4fed80d600c401a826b04de0b8418c4f9f806600c47cf4f919f2200927f0c72b13653f5634a86510e9233f27e7c66714a93e367c68a5894a30bfc5284f9d8cda31527cdc9631f2725ec3084f918e4a271a6cac5c10c0e035c6ca8d969f1b1cac52e43cd879a26527c5c72500493e2629389e09f0f11847bbc87310c13dd639489c69ee31e0c0124f6d804a1c9452e4f6589be136462a4f639206280a7adc0330062073c082813c9e9304fc09e8639077e3d1669e89b29e6706bc23d4f318a1a17f2791c1a910c13c6e0d581e09e231e6c3cc80749e1301c403787b09e0713f427f8c369de33b6c1ab4d818b82181c6c04eed82be194a775ca09107d26262e0860701ae26242ef4ee78b7214aa771c4cd0a1d3b7e2dc86e29db7265449e4ed38e562cda75bc7b510193a961ab8c6f98de24f2749c3eb056e0fc2747c72517e928961fc8a249c2b0b440f782829ba3111c18d8dd1188536de1ab825d088a232a684c8190671336e0d581dc98a711c41f44a6d95be006c00c89ea941f081c62949a3881e1e2c41f49858dd60c7c4ca44318082317421847eb90f2392a3a4c1ad022110c62bf81a3186509761ab82d706b1033e0678321067501660298528809b09741a982730e920164026843117ce1fac4c28d088fd710c45f383ff063a268a218c5ff0e82295c5508ae1203501361e5883b0862223422784390fd629a45788b69009a2c5431a862b03b60e8c55184bb057a0c3421a818b027a0414080865d179a13142d88697194d131600d801d008901365778a670bfe0ffc2208453063a1afc1c480d71f6224bc49b88a5196e335449d8a0f107e1974336866f0ee613145d5804d1a5a04a40e588f711f223bc62e8fb51e111fae2ff83ff08a2114c18e8ed313e61fdc7f087eb19b6197431a874b15a22a447bb47eb87fe0c741c5851280b30d4c13983cb04ba20ec3a48431111a113c21c8ff714da1fac3a0805916d11fae536835304e60f2c12e883b0e9210c44468ff7089e10e45b080598fd6016468447eb94da09741a987eb04e529b61a982730796097441d8749086222347fb844f087236dc5368b6900b22c52536cdb706a609cc1e5825d10761d24218888d089e10e470a8aa30e962d645368b049c2b0f2c41d8e15086132f60ed814694db0e8c0ed84bb028e0af40c5843491b31a24210474984ba0ffc1a9831d04e6236453683890a261d244d18be694db11042278439197a17fc2208451089e114c21c8ed319b618d45364cdb93e6197418e83ff0fee3f8453c8abd1eed1d262ff83ff063a0e2428980d71f6224bc49b88a519aa283c41f866d0ee613143a48baa898b) (ReplayFast.packedGroup 6 0x28f418d836f006600c42018493037604fc55586dc880710244ae89330672082c20141f5a142005c00a8013091228c47ed85e10c6e18341df89b30b8228f418d82dd148a0dbc22390a313da429442683ed1c0e07d4812835483eb28ac5118c3313321024013893d127e342c3fb899512ba310c19c875103ea40c43f682af0cda1e32812c017002a004c2448a310bc218341df902513654296204844706360dbc50b8a1d126624fc45a833906aa094481850a3903e3f6a850c017002a004c2448a311fb6178431b860d077e26cc51e831b05ba29141b7844305ee08c41aa893f12ba41f4818c40909213f6e2448a31002e005400989e9206218d47ed503d888640f41aa4f9786360dbc22280f906ad08261048f969c87101c7214fdb9fb6292284fc2f5045600c401a825504d228d24e4c8311392124a27bc68d09ee179a6b6c36f087635b284ec2eb013a1f6c14c509b8f72213284cca3d0bc20c6c16e8a4506de005c00a801301d204540d68357036610ec84ac3eb136140c600b8015002627a43028a3d0bc21224518831b05ba29141b7832d00d601a40198031212a296441289ed086e102461089f113fa313c45a9099027e03a408a81ad06ae06cc1f59030a133122451882dd148a28f41b7806b00d2005c00a80130376074424984390876111c4d88a7107d60fa40b5869910ca0bac14c8e6b0139425600b8015002627a400b8015002640d439f8fd594ca2784457c03700624072306c0330062004c0a18147034e0452244ca3d0026005c00a82dd148a0dbc18d8fd513d2122484789ec89130b745228a3d06de005c00a80131faa27a43068a55212a035c30f8da313f624ec4578439088e1224538812710d603cc72589fe915f209452c8a3d0636035c16e8a4506de005c00a80131faa27a46d189f30fee0cf41058a3513e2313c1968117078a00c401a88af06a9425e42783ed0fe1425618d8512a127271c848c72d0049423e2048512a0431bb44b14dbf8b1a0272306c017002a004c7ea89e9147a0cb416e8117078a0c6c522836f006200d431181c51ac627c44fe8c4f116a18341aa849704560bd4810460d8026005400b8a3d05ba291421d89b1088e29c4222844308723f544f4831b06de28ac511802700da183428986570cca19a44ff83f3080a26bc62e86a907d230cc32688650ae636fa7eac017002a004c7ea8a55211b207c831508b85ba291451e8069002e005400984390876111c4d88a7110ce217c43086a90d621acc472ce7d1a860272306ca3d01e6183416e8a45038a0c6c1b78a2b004e035c2e0812711ce23943fb8c4f08b20cec1ab825d1e8217ac3328669080a10c2844c127126f06ec36e45158b82181c06b8989067624bc49b8459127614527eaca3d1faa2934079831b05ba29141b78017002a004c40f882113da296420480d70c0e408c6ca833b0ce624bc49b8c4f12760d5c0938447037629c443886dc9fab045c00b8015002618a440f89ed0cba3f544d75087a0ae2992201c82114b10b762018a5905ba20845345079a00a3db2838c63720f141561de8017002a004c31c8f6d1fff222441c440385ba29a42018a5c91e323c441f44038e4a29943958a350776401216ec4030066005c00a8013006a0b7451c8415068a20a41d68a59151f1d044d942dd802e005400982dd151e26ca7a2c7c711952a3e39a8a5c8ec3115c1ab81a1109d0b767a28fcf147a2a3c5388f450806415484383750bfe20c44f88c4f13e6272c3fb8fff049e0c6c4168a2b002e005401380130cda197433789af2112274c31e90830a26035c34a83f3081e20f419e864d0ca222fc461852f02ca242410881e703da07a41aa89030ec210e416e89e307d215cc8385089880600cc01880130772076c315813d022a2aac82e50879ffe3f9a840c25d186541567ff8a49002e0054009908113a618943a28a65062a4154842c73f14b141561ba883113e2313c18d806b0062005401a90550f1e09a43b9822b140a0d541f9843907d20b9c14c4ee9881e3ba2841c45701de0d5a7ffc017002a004c7ff905aa1030ee465e507f906236642f54fff86ea0c6c0188017002a004c01a8315200a09a41dc822b13a63ffc4f88c4f06b203cc4ff8fcf20af00dc01885b90c4e14b280fc2ef04993ffe01b803110623e942ff901e9fb7005c00a801320ad3d1600b8015002627b4412901a92a7258c40e8cd5114a177c381833c85bb313c5158a23004e3c3446581e703d2115471b8e4905b9104e20988a912a51bfe37f89949a1f220c68748af845609aa201ca3d151e2904201907f115d34f63a089e8915f3f6c5188a71002e005400989e913da209c4ec8375115e29540ed803300623d144a289fd208a27fc3158147077226cc7ff80370062407469e50458c0a20c27a2c1db002a004c00b882713b20dd42278323006600c41ab80e9027a41141dc8f4489eb13d461b48af889e28ac51180270c2e20c44f989f1129a331c6278241209621341f688ae9fb7005c00a801313d227b453880150026005c41389d9104a296406b861f0702113c1918a2b1446009c6b189f313e21fdc6638c4f067a2acc42683ed06ae0d540f381a11c9203ac6198e9f1fb541fe0098015002e100c83ec81f13d941ee3728ddea04309948105079877a32f2811c017002a004c31486370c6629344e98a4909ba))) (q (q (ReplayFast.packedGroup 6 0x182c41889f30fee3b644f88c4f1f2e28ac51180271ea915d62e0860b006600c433d85752012140a76cc4051db113ee08f81f5147a293452a8017002a004c4f4860b05ba29141b7883113e2313c18d903d05ba291451e836f0636047c52681f514aa005c00a801313d2182c41889f30fee27c46278f9713fa22d47d9835706aa03dc153902d09f535ee23983e889f71704305883113e211645158a23004e3d5433d85e71e0613ec6bd823e854f101419c82a709213ece08f81f505ba291451e836f0636293452a8017002a004c4f4860b106217044f88c4f1f2e11645158a23004e41b407b8fb30bce271c7818a55002e005400989e90c1620c44f985c10de226527d9c60b106227f445a89f30fee28ac5118fb2a0db0b745228a3d06de0c6c08f8a4d03ea2954305883113e61fdc4f889fd116a11645158a231e823ece7d98a2b004e1b1479284051aee0ce2061c0d30185413e0dd81e10352381e0d28f1a8b0b047c52682dd148a07d452a85851cee29a44ccc017002a004c846458585ba291451e836f07ea27cc3fb8ddb023e293421d89f1189e3e5c18d89fd116a11640fa8a550c0217045158a23002e0054013801309220a9c71b8f550cf6179c27f89c6823f07d452a848914620b745228a3d06de005c00a8013133217fc31889e9106227f445a811f148210ec1fa8d6d0cce06ec70389ec823f005c00a801303ea29542c2811f02ca195c4d74f898fa2225208fc2dd148a28f41b784891462161400b80150026266431889e90bfe20c408f847520da29c208fc585065a0b745228a3d00d601a41f583f3086e047c2238a710d663e24430411f85ba12245188a45147a0dbc18d8017002a004c4cc863113d217fc41889fd116a27c46278f1b06ae06ec08f4f89891228c40fa8585002e00540098999013201b431785bb10d200944e3850d1f11219e0358069002e005400983f107d60a6421b87d110ce009482789c69e370b745228a3d06de005c00a8013092635b41f9909493330b742448a3103ea16140838069006200cc09f8f1b0bed161616e8a45147a1614538844703ea295403481e1091228c418d836f006600c400b8015002626644f48617106227c4627835701d204fc3178a490cce27b44129084a0db27c466382dd148a28f422381f514aa1784723884d07da41b24ccc2dd148a28f42c28a71088e07d403481e1091228c418d836f006600c400b8015002618c440f813f13da03a44cc8356a0db0b745228a3d06de27c4627831b1c9227cc3fb844703ea29542448a2b1446009c74e8c3301a63c94202833a8b0b07d42c28013002e0054354906ca0b70fac812c867086d405e18d836f1de310ec7784dd385260fc22c2c58505ba07d403481e1202e0fcc7fc8dd3103e29a26e9c2dd148a101c20281f514aa28f418d836f0c2e374c41685e103ea29542448a31147a0c6c16e8a4506de0cb451580330062009c30b883113e627c44fe8cd10fee313c45a8357092e03a40e0813f027a18bc1e18a49049e409400585c701a6177c19e866509ba230c4848210a04b28ac01380fd1e4a237a80bc58505ba07d403481e1002e00540098e070872422c43089e910d2416a703c1f5091228c451e831b05ba29141b780330062005c00a80131c0e0d5c074813f0bfe18c44f4883113fa22d408f4e0794aa005c00a8013128a27f440f8f4b13d1047e16e8a45147a0dbc2498491091228c418d80330062005c00a801301d2047c09f863113d2374e41889f1189e427c1aa4585802e0054009858513d91d464a289fd1e9516167e781f580d601a419682dd0ea210dc7038a710026005c00a81f513fe1a7c2448a311ba616147fcc2dd148a28f40358017002a004c21c843b13620fa484e88649ba718ac019803103a2041c09f4585947a0c6c16e8a4506de004c00a80170ea227b42048489146207d44ff862b1ba6381c538869f1ff203a40998357127a25143fb89fd0dba21c42c289e89ff318ac00b801500263f6e67e8e7d8cba26ba703c2dd148a004c00a80170ea227b42048489146207d44ff862b147a0c6c1b78a2b144600cc018844713320d5c074813f0376124c4ae89591266331c19d884d07da1d840598e9c933310245158a23004e24f449f8d0b0fee257450b8c43067240c4249884f109a0fb4157856302f60b3c0cb8c5e8ea31d445388013002e00540fa89ff133219cc16e8a45147a111c2448a310c560c6c1b780330062267c50b8a1d127e22d41ab835501d204fc0dd8dbfa13e125a4ccc2dd148a28f43a88a71088e004c00b801503ea27fc18d836f133203a41ab894513fa271c40f89e918d21cb484389e098d3186c4184a2d85ce1db24ccc4891462004c00b801503ea27fc31585f691cb0a4c3b847ed85e2120a3a8c4891462004c00b801503ea27fc315869f10d6217443082f1103e27a43a887ed0266041c6df86e08fdb18ac5168033006204fc2fd81d119211d462448a310026005c00a90171ff2424a0facfdb103e07d2306c2dd148a28f40348017002a004c21c843b10c2217c4d886a30d4a1a644724403852631a20facfdb03ea29c4438832d05ba01ac0348017002a004c4f6843708060b745228a3d00d2005c00a8013087210ec4d8886107d61a6473e440385ba29142048fdb03ea29c44388017002a004c2448a310bc218dc30683bf1366) (ReplayFast.packedGroup 6 0x20a44ec8027006e00c40368035111a3fd434a89d301ae1c4482b878f149234b40dd864d0dbe16c42aa460d802e004c00a89c7006e00d430689f31a1618ee31d8710906f04243158cfc8e4311c4432463b8026005400b882513da20a44ec8773188513ee00b80150026208427d89e88c1b005c00a8013104227a401388311b461cd42ff8a31146a0e9c7cf458590e63fb22bacd0b12b513ee30d861713c2415c52a43cd90ee0f32244c027074240121e6c46710bd01ae16b806a878707c40f3833880d70b2c248402780d628e4013863a823f0c9c2e38994804f004c00a801700d628e441389ed023e27a43338a551fce004c00a801709f6299451e811f13d2009c2ff8489006e00c431386350b7229344e985c101e6364483f42dd81663152118c773140907d60dd8d68804f15d416e8a45147a08c453884470026005400b806b147207d42448823105227a452c83c313e627c4663884f0ce613ec53283cd0026005400b806b147228f441389ed064a0c9c40d881905ba2914206840b1456288c01b8031002e005401380130e7e197433689e1135e230c2dc85250c9a227c279852f09b2132a27dc017002a004c0358a391046417c4f443cd8026005400b806b147228f441389ed0cda19bc16e8a45046229c422384891456288c01383c313e627c44fe8d0b198e22d441f884d07da213c2498491059e065c1558c5e8463004c00a801700d628e441389ed0912199c32e8a55079a26bc11883f3104627a41e189fd116a161427d8a6510ea183227dc013002a005c0358a39104e27b43338a55079a19744d7823107e6122441189e9078627f445a84fb0b0b01ac51c86990b0a18ee4148a588463004c00a801700d628e451e81f5064626c441389ed0cce295432e89af0d320f34336866f064a0c9c40c848905ba29145158a23004e208c414865113d229640b282311ff227cc4fe89b9116a1614205883d1186242444f84d90e0e1d0410745858026005400b806b1472209c4f6848905ba291441f84930f0606ec53288750db90f36244806b1472282468283cc83eb07d42baca550026005c00a806b1472209c83141f585ba291451e81f5088e29c40098017002a15d443a802509f7005c00a801309f640d44f4457583ea28f416e8a45088e183453844fb947a0b74522844714e221c430641f5891207d227ac6071b2d12260358a3905ba291451e837b20c907d60358a3903ea25144fe83cda0ca0f0e0358a390463005c00a8013105220c452c86170c361ce47ea8a5483eb01ac51c8a3d002e0054009835701d208c44ae895b1a0a047c4f488291062296430b8605078629540fa89fe846301ac51c8017002a004c41389ed1f9e01ac51c8013002a005c41389ed147a0d5c1aa82dd148a08c46df43c38b860f32118c0e9006600c400b8015002606ec09f89d301e63f6c4ff41f599fa26ba08fc06b104628e2035c2dd148a28f40358a71088e08c4244811f143a22d41e1411f947a047c52682dd148a01ac53881f519862952244c23109f6047c52681f514aa01ac538867d05ba291451e8447091228c403480330062250c49f897b12ba18047a080e90aea04fa118c11f149a07d452a806b14e219f416e8a45147a111c2448a3106360dbc5158a23006600c401385ff0462161473b8a690c7229242e084f5127a250c49f87f712f6257450b817f1e8213dc33282a710a203a407c8c5d027a30cc0dd8a1089eb28f418d81f5091228c416e8a45046201ac53884fb088e0dbc034803300620d5c074813d037607840d284f5143a22d478d44f585ba07d40348231006612245188031147a0c6c08f8a4d148a0dbc0358a71088e0d5c074813d03c206940dd80f706aa3e5c52a85851cee29a42e08639149217fc27d867d1456288c00b8015004e004c6518851136239241f58f1b07e6257449988ab067213dc2f381e709e9161627d82dd148a28f40358a71088e07d42448a3106360dbc0348033006227c44fe8c4f116a0d5c074813d0aeb06ec70381e089f715d40d48489146200c401981b309f515d616e81f5023e12245188069006600c400981e1022a13ee09f813d046313ec1188a4889f717fc08f8a4d03ea29540358a710cfa0b745228a3d088e1224518831b06de005c00a80130c7227a441885c113e2331c6278459138e21441aa87210bcd08c608f81f5091228c42888d39146a0efc31d406b823e07d42448a31065a0b740198031002e00540098585136208c427d806b08ea04547a4406b85ba0cb40fa8013002e00542c289b1046213ec2448a31006600c4035813f106a04f2035c06b012e004c00b80150b0a26c408f82dd065a2aac0d6886110ce2192035c06b128625ec16e832d03ea004c00b80150b0a26c411884fb023e29342448a31006600c408a813f027a17fc31c8837149221842e0867320d101ae16e832d03ea004c00b80150b0a26c411884fb0066122451880311e9208c4009811f149a0cb416e806b00d2045455581b32132409443044fb80d601a40f081a9034a416c79143c3947a07d42448a3106360b74522836f00d200cc018835701d2413c09f4231947a047c52681f514aa005c00a801313d2182c16e8a4506de20c44fd89ad13e21164627848914620c6c19684fb049e0f0c2ba8fb3088608c41aa4fb385ba291451e836f0636047c52681f514aa)) (q (ReplayFast.packedGroup 6 0x1b1436089c89e3721341f68197059e30ca788c5b9111a1b8a740c11f064a227a73ec06713ae1e32739c6fd1a11274e55f801b003a00644e94e4f863641ea717c31b06de0d526f9cb3f0e5e2d326dfc7b71695366e2608fe28027004c7fe44c5802613123d3c0130f4d35a60098f109a7b004c79a4cbd802639ca547c0131d01024e009809294e3004c717409180260242022c013008902560098094808f004c0234a5d802637ca024c01300911eb600987ac9233004c48c4a598026393a3d2c0130f4910b6009842c80eb004c03a4a5581ae07142c2812d1e4a22e40284a4d936a1ca44f04a498d0e212a520c18502d128d615a8296946307bc11f4a0f8d1e112c42844df89be13645074a2b8bd615fc2f448af8bd207d4093406d83761b7a034c013008e011418d831d13de37644d84031840e0c7c19e402787420da200bc0f3024d00560878364802701b452c8017002a004c03489e90062187c51880270bfe18144ff8f9f074e2a3a034c0310bfe009c00b8015002601a452a8dbf146a0ea44e38a4113c222bc5154069804e005c00a80130c32180451889ff075601a2520c5ff004e005c00a80130c3a180c8068a30806300c452e4a2d90d2217a511c1ad022527663438d928dff1ff436f4585880a08341a0403180da296400b80150026009c0188585075232f22c2c06d14b2005c00a80131fc11496087836a813b1a3421040318b0a02740368a59002e00540098f6d002e00540098031136500ce516824a806300c4524858500da296400b8015002600cc69e403583a612ea019cfff0c663f3a018c585006601b452c8017002a004c4f6882713b2207c4f4883113e627c43fb8cc708b200d44e9803114820c7404e89b3041636ba04ec06d14b2005c00a801320f100c600b80150026161440f89e900da2964019809d14e220c44f88cc708b200d44fd893b13e6009c22d88a11426106c0d680311c3612dc4418f90813b009c2338dc11ad206d41b24031802e004c00a89d30fee33440368a590b0a209c4ec8a490066009c0188627149a044c2e080d71142177c520831d0dfe0cf2018c585110a005c009801513a6209c4ec8a490066009c018809d06ca03a406b9088813b22140138463013a00de2d686d8806319cc6cd8027006e00c4009836506c6044c2f9869d0a4a027436982e1097500d65248585004e3d6c6b48a23006935a601384671b8221b41b1885f05de35a201aca550b0a009c538803506ca03a40848d0d149928b61778a2c947b172451e4a49949201b452c8017002a004c7ba4e078f8221326dfc06d1f19364617a880e999f0bd4248498d81d2263265ec72713d128f634385e89333071409345858026005400b85851479262e3da876c8b0b005c00a801320fa266452a80150026005c4c588870b09262e4cc8a55002e0054009898b13c229163198838931700cc522899914aa0054009801710462764204806d14b2137441c90230c6e206c4e980d70bbe262c4c388a514120d043808c429947112c62f4a698d0e213a532c86910c129862e486750bd128f651e89e88b0b28ac4e34033999e282450188ab198e29945348a610b0a00cc8388d908b0b328c65e858514e136461b68035006501a6034802694c30054009801706da2994534882313b201b452c89d307120e1451a907913ed01a63188f9e806b298452a4033802a004c00b836d104627640138069006600c45228383146a364401a4ca3802a004c00b836d004e0d940748109149a328c4e34035806200d413545858b0a28d26b4c5990139333e00a8013002e0db45328a69104627640138069006600c401a8d69199e29141c18385146a28c41358d9186c204f40a181a90c6e0782667cd69002a004c00b8a6514d2208c4ec806d14b2009c034845b08c611945208169013a207c4f683ff1afe199c32e89e314aa333c4d74d69802a004c00b8a6514d2208c4ec8d6913660e0c1c489f7146201b452c90550e8629226b4c02714ca29a41b6836306ca01b452c8017002a004c12389c71f160054009801706da208c4ec806d14b2009c8028a45070a28c440f810513da027462187730ef219744f189af1a7315443e9876a9947170401b8031002e00540098d0d0bd6295427984f913c218cc294458586da009c1b280e91a722934651886f0b0934e6013836d06c6091c1b280150026005c41189d90212043c4e9809d070a1ac47bb89f6997b0db4013836501d200540098017104627641c1838913ee28c4838810914aa29346868a7110e6328e7a08aab8ce62182515ca2b004928f60368a3d14b129860138f5b00d2005c00a80130872119c22d846314e205a404e884f0482213433c89ff135e341c53087c1138d2996036901a947b1c9c4e34a398b8217aa515c06d2099288e31a8cbc94231bbc378889e90cf19342cc876a8c771f6c356886489130d0418f824f0421065e0ca8197109d01b600b8015002620844f49093002e0054009882113d200dc01a886700da2934302883113e6342c244863b1489122600b8013002a271c41089e909121cd44d9406d80da219e00b8015002620844f4882913b20e1c1c589f7091228d2036c017002a004c41289ed10ce29540368e7c90cf005c00a8013104a418a306c3a309f70424450406d802e0054009860d13ee12244d9882113d213ec41889fb1276) (ReplayFast.packedGroup 6 0x62c21b4af5903e3a945ee8bf3210e2bd442f88610b321f6483486af1e392bd6411881f16a220b44108be917ba425457a84392126217417887d720d211ac0d981af173242745df85f70c5a41f284ec36f06361b945798ab514d6426433a8651179d424e37281b7213a424c834509d8ce60c6c21c8af3156a29ac2348b9906de42645df86a91e3942662e086011bbe207427f84fd128a371284ac81f08f211dc83487d710ba424e3568f1ca11f11dc844508d8d62422e3ed885ca1131f7442f50879042207c842cbe920da2fca838c2f10fc5405e28485f49d4b207c5f9882117d221c4838901710ba0bc475290690fae41b283dc6330a4522be18d85c101e6035c303837318ea250c49d897b115d3a9643890170872207c82a8bbf10462d444108be9105a11ac23c81a908ea2e6457a8b831bce0dbc1fa907b1d4a2c5a637cc6f18e941ee31b86e120f641f63948baca0f716e483650799a3a29da80bc81f20aa2efc2e0887110422fa43728af314d6208c5a8882d0ce61a8c0db9069058e11a423b847317322bd45c18de706de405c1fa881d132a03cc07c80f7114a263c58b8a771bb62cd41038e331e062eb430185e6a0e3207c4388bf310422fa442f88610d461a9483487d920db1c9460050698116006c00e801913d941963958b34a0c7143c82fc5290a5615ac277505590e24154725505b974a1cec5f7505785c609b282ac08b0c521a7c2fb885d0bea413e0d98c90a09b022c23c847715c6006c00e801914ba131441a8366a07b1cac592503580a609ba819c05304d940b61778adea04b043c2fb4adf81162b7a804c73d16590136196804c8103093c0404353908e0d4a027c32d009d36561bc90088fc30c6c6ca47df8fbe026c3f04e8190323a027f2c0d71fc90136127804c8917187c2454081908e020226fc02d09bd3c0e0208f0286a70cb41a9404f908e013a7d9c5411f65408e1c9908e9ba30dbc6e84d9586e636520e3c0a3038d3e363738f8c9db30e0c76c457b898e15ea74ac3a1206539461528e50946b0b9c74a41fb83f628d23a4c0c90e9134fe29485890a5934f6045801b003200744e349f78116006c00c801d13ed288e0648a2295eb2dac40f8b6895c7022c69f4adf803634f2057cc090a262efa045c08b15be02bc57188250cce2bd280dc2011fef13543884ff586460d627f3c4391099397e2278e889b8710246dac36f1b6936ce23883629b1f18bc2964d8987fe23c26b2c0d706e60cea528c3f914a1357e34084209ab70ffc41f4d0d888e38ba112c1fb0449316608483ce95f30a543b64af1848a0d8a576c01f01c92b9e21d8d8895a7124c24c82cd06052b1618d8358815f02bc6b24abf8f12317a466c31b1cbd02be057808b0cce2b7a43ec2ab05621262154c2a90605167e340859e8a27180468641eb942e22ac7a0411b84de09b40fc8226815f207c57a40ad9156285c66140a988120c6c19d409f803e05a2047c84f011b067c2f4408b813e02a40568af110fa2bd4046808b011e144c80640ad813e18dc7fb888715da2b1457340ab86f60d6a054c63718b22bc204fc09f015e02ac36f80a915f221f47fa8af48153027c05780ad01562b4c57686df0ce623340f580af0156027c36f86731fee170455f8607142e261c4558d050bd2179c27980a90c66357a054c5c1157e181c2f080af01522bc431e88310236356c2ef4d8d88723732569cdb303d6027c7fb85c1157e181c05780ab0c661b7c56986731b1d35060fe83f0959f0de406b8409063631bc804409f95ce027c578888715da2b163928ac4813f2afc04f83931b1a2b3a53ac7bf14531154426409f9a8207ac55f86071062363456789f108b2331c2e08af91ace29d40f58abf0c0e21f457a88311b1a2b3c4f987f70cda19bc04f808d011628a40478c5d081628143c582af15c620a47df8db181ae0d0205bc4e1113e02dc2ef4d8d911a36c26b3c0f10d1e17a26a0c8751b61334e22c8cc71a8129d65738a75013e02746198ad78892136e3e6884c83d72b5c0f58af109b62b164108ae289b736347f341eb9ace2b5c43e8af5015e02ac046808b011e07ac313901b0db507ae8118ad303d622346e141eb957e334c43e8af5159e2b1430f883113e61fdc6858cd114ea027c51484090916310c26d866f03d5408e56b887d15ea02bc055808d0116023c36f901b8d2a403632e8adaa00b0fe441f4cd3957e0e34562c829158921f6669887d200a2bc2804c44718e9375e2a9864c9bab01440964d9d85fe1262669ccd31b3a2bc2669cff70c662b4c6eb8ad319a637526afcd5f15a540164408db09fab23dc0e44513815e02ac36d86951faa2b5a245c38d0a26035c2454ffd85561242738c4391ce13fe60b383ee937b26f44184ff5811a022c04786670cba2b7c34c8ada9fdb059c3294fe78c523fda7f1c995127a31d27f0c4550f7e21427edc147028a031408a4fd595ce178405780a9011e1ccc7718ad29f9f16943654ee38a563b8c2964fb38f32139c3b5859709a53e7e18a880c9f1b1dd43ac4f77852a1dba7bac41d083e01d2632c7650582319448c47a9859a1ea27b6c41902be06320f5c4d70bba0d0419d82af03d60c8462a45d18d56058c32845cf8b9e17420a9c649033605d40a94f5b88d621827a4c46910bd2b26564801b003200744f74f3591063c8e18a88148d83))))) (q (q (q (ReplayFast.packedGroup 6 0x215c5a984391f7e06dc0d985fd0a3a14645a48dcd1f05444e41291249f07215c5a9870913e2331c21c8e0716960c1c5a79113168a3e0c412910b0e221db40fd872d08be2d34449880a9f07215c5a9870913e2331c21c8e07169627f445a8307168e20ac3928b4d0f22202c407888305ea3e0c59e512da2563efc0db912ca2571c244f88cc7060e2d3c42b8b5308720bc41748b491c0e2d2c3b6910b224b1c9c5a3510b90ae2d4c38489f1198e10e47038b4b0f1e2d34827c7bb10991c261838b4f209e1c2430f8afc8e130c1c5a78fc9224a0c1c5a7904f0bfe44ac5a48c1d0e6a1c9c58d8b4700a6185c5a285b90a5a1c2488582f105c6203a885cfbf221644b60d985f6a2570c1c5a7912b209d44961838b4f209e17fc7e38b3f224a405c895c605168144961838b4f209e3f1c59f85ff1d0a014c772511387260e0459e84651671413e8279103968a438e8928b48a09f2d241838b4f1062438c5a0904f22062d3439387330e6a2d1c59f8b1b0b72189c88987090a5a014c57e8393167a44a618a8e10a09f022c1838b4f05e2442c5a48733167e189c2fa904f0bed449e1c08b38a1c7438c5a45123835e1942871d123060e2d3c3938b47104a2d443338b45104a2d44178865d16864334871864ca19b06dc866512381160c1c5a7885716a610e488b91230ee62d243938b47104a1e3c3d68b511696170470387c10dda285c50a89251a16272c41f87590eb6197429783d116863bb459d5125860e44945a75123860e2d3c88b911322462d145a491258e4e2d1c41290eaa24716e47e45121911a3e7a889c08b060e2d3c42b883106da202c40784a7167a3054746839316720c4457e8b490e4e1ccc5a38b3f104a014c44986350a5a13a4387807504d6075c1b08144a1e30c54732485790ae43c43568b430d46443e32b8b44a1e3215c42d81b7060e2d3c7df82e921e22d2c3b6910f168e1e3c60e50f1a1e244468888b50a1e3440c5a68857036e3efc2398b3b22362ce419182e322262cf442c885b101a2d243b986ed200a2824878892490af0c1c5a78857223f2094886d10d168d44764868904a23711e423b8fbea233102c17e8490a22f2d34881cb49060e1cb45a7501583b61b8242bc307169e215c60e4f798e5a2d22545c9fd116a27c462789f3129a342c1fc8323200a3e8c74483db07b2158c0ba8777117e01ac0f78f7890af2d4421c8307169e2b0c51b911705e21f443eb885716962d247df846b08ea06a423c8b3d16762ce41fc8323182a2a2c5a2910313e627c4685894d13ca313c8028fcd07b60d5c2b18175117e191480a5103984217fc39986e10b722cfa545c323060e2d3c35f910319ba2d141838b4f0bfe188c54586210bee2bf42fa8b3f020e14247df510387f225341ed86590292440a88bcb5110ba21d47e251158fae2172889c46b08d23efa888c825168e443e1838b4f221b1c9c5a4510b8d3a1a847df51098116202c2db842d1089441e0e886e0a20b022c1318054a20719445a1510182b2194287fc5871f8543f650a8c46a1f7113c191835ca1f30e9487a50f784e62cea87ac1b5036e0d92879c08b0da6076452c88109aab091c6aa50f18b82170c5a086a9168520d641a826ca1df18b47ee50ed910e432a875c66716a1433e6e5891720090c1e411881f16a23f144118821168e2d2418390cea16318a42fa4307904642c45a68887060e432a874c5b90db1439e22790e5932a285442943079046207c5a88667060d438e2c990e18ca206bc7df50df8c5a08a2183cb450cba0c1c5a18695168143762ca8ae2a1b707cc14250d99d5e2d4a86bc68f109e067c2f750d38116154c2a5815f02ce01d463280929d5f3abc5a550d18cba2d42183c823103e2d441838b530d32434a866c6971f7d0c1e33990cd10462d2440f8b5110422d1c3928b4d110e4344409830721b2435c7df50d98d2e434a86bc823103e2d4434d90d38cba2d0a183c823103e2d444108b470e4a2d3418682e305be0c1c59e880b0ee6434c78e8b3b21ab401448b8fd0a1a71dcc4118b3d103e2d444108b4b1e121f0421b884b07d2285459d8d0b200943462dc90cf8e522cfa866c82310422d1c5a486730b821ca4392872b167e2d3458d8633110e38cc41c8afd07520eec3038b39167a365c4558a17219a267c5a950cd8b321a943ec8fbea19716e431986d8a16742cc5a350c996760c8c59c50c18e7a2c6a858c821104642c45a350bb86de360a85cc667171941365bf8b790e4a2dea114c821104617d42fb90bb212a4274326858f1fba134429690c110ca06cc571904d215e0ba4863810300a629740ff822900e60b0485c8554a18f17dc862c7490ca1430640f85f50bee42f485d864d09a2163c439882310ae4304861c1ad0ca1430685787dd05d615540388073086e19441f490bf819205a285ec08b10c2413c42e50bb9f7a2bd285cc8650eda06cc17490aea16f1ca43928ba8a16b2d345a4872f167d42ce5a690b18e4a2d22857c08b00321312856c2e90ee142ae3338bd49b7f2d346df8b48a1532084853d0a117c242965f290a38e5e2e8a850d0a117de1ca45d450a18e4a427e39d8ba495eb208440f8be917e62bd4437906ca13b19342c385650b7d4256219864ca127041c2fb5087848e0d8a4ccc0d7070a26620f1c1e103c6061c02981429e3b022c14989189d4b) (q (ReplayFast.packedGroup 6 0x2efc33e8bdca3a7474c5da51db97aa19f45db4e8f9d1e2faa8ecc72f17e5475e5f784f917513ace5d78eb318053b066cf8ec0a3ab2ef433e8bda981f303c5f351d38cfa2f4a8e8c66717a5473e8e786010c0e2c2a8e7cbb30c322c1a8e6cc43217135e60af818b07dd036e6bc80daa39730e41aa4f8b9f1626d28e4c0750a9629c28e3cf75225947161768482a3872fcc32e8bc6a38301c40398434a02b223480a49e78036279a4d4c88d135146fe18491bd88c612ea8ddc7d30faa42ba2b2c4e30a4e159426951b9812e02643f14d138b72344a8dbc32b120532a610e8344829b053465451b590ee217a8d9c4790d4a219215bc1b107e2395415b8298a3630ffc6ad91afa0060f6a8d6c1090c5617ec725885d08f23242516c7d9145946ae123836aa35311dc23c801ca34f091c1b4519d861209928c9d1930d6646728d2c2450a49468e0828368a343035c478519f8cba2e628ced1930d6200628cdc61f0c362c12292c4790a49466622d83eaa32f10b4422519585c620424f3c019003a279a8c9c10d0bf946462328ae30732118c8c7d0af06cd463648488c2a3171eb440751898aa644e28c3c18903b927fe00e8019003627fa2a0c5410b3615ac26944298852077a18cc74716590aee136826b05760c628c2c071030e16f436d5183912a21728c0caa30289433634d90cca2ff1f54185880ea2fb03cc6d787e10cce19a43328999041a104a8bdc5c11bbd3d163e48f44a23b37b442f87d7215d1c7630f8d62884f10a421380748d871944326815f0a9601d211fc40900d6124419c82a704a208fc88e821085bb111c38e86ef05b905ee204895d1412285c818849318860aac78d817b0d8545e6204895d126f24dc24945a18922168419c517787560ea402a517590d6392a8b9d17316060dec57f517387260e045ab4cdb8dc6336c36c42dd88120dbc18d884d142e285450e8933127e342c45a835506ae310c153833b078605f42b182dca2e3074423c8105037145be53b86e51a3919861fc8441200a124c24886610cc60ac462e8f1a9f830ffc18e8fc085230a4400d516d977645ae3968bb6a2d3381c5db51678fc621928b2c419082e01d2211c425084601d28b1c73f17393ff62388db310ca0dac1d38aae9e1f1b9c6bf877919251f3e22d836286ef21341f687ce85630ac47fe422d86ee0c9411690269e0b1f4c3ea80189d573aac7828b2a9d571c9c7554c659e1e2f6a045c08b18c9004e0458012898b022c26247a781161e9a6b4c08b1ad132f60458cbc951f022c5474a71811629c200dc08b003500660458018803b022c00e47ad81161eb248cc08b123129660458a588f4b022c3d2442d811610b202ac08b00a9015e04580569923022c6484075811601d28b0d15f17d2207c5f3515f904a2084602515d860e2d3c8adc82917cd414e2e09053208945662e285c71871455e04583e907d60a340af80749b4b0e9c6d2414b9186052c4675155857e089a8a9c3a71db9033e1c280cea2a321d47254fa7811600747d34de581161ab43578de4a29f217c816836aa29b1cb45fa514b9806111c5ca4f539ea62d7a7bac08b1ee945262ba90049517308421d8a8aa28f17d42fe862f02211bfe3fd86fe9f57022c00e8faaa28b17fc39687e9105a2e444189143870e450660e913f9052304289ec72d16cd39560db8e548c1318246ae513b888e214289cc76f0ed60bac14b51378e4a2de289ac735163d44ce045801b003200744d851318e5a2f1a897c43b06f63712880c3bb1ffd4386011854f05314336045854b220201d285fc10d06d533ee10b8e7a90af1b7436f86270b7921060d690be900b1b7440286da8e130c1c5a7843910ae2d4c38489f1198e21048978825168e33ec2c8858f219a2d042fa90e1169615445a1884f0cf244c2866c84119f61c244f88cc710ae2d4c21c8a69168615448664cfba25e20945a3870913e2331c1838b4f10ae2d4c21c913319f62d0c534884f168219cc33c85f522632d14313913099f71c244f88cc710ae2d4c21c8cfb0c9944ce8978825168e210438489f1198e215c5a98439060e2d3c2ca864d168629a45a0850922631cfc59f512f8e1227c4663885716a610e4866870910ae2d4c4f88cc70872213c339884121a239ac5a150e190ae2d4c38489f1198e10e48974f838eee2d2a6c6c1b3035e44c42fe4841860e21044158f831b19210642090e1167d442e0db91229b1b215c5a9870913e2331c21c884f0ce6442c5a1912310ae2d4c21c870913e2331c42687b51f7e0ba46c651319fba1952870c30721c22d3a885c307169e210459f865d16a24386412873f168d36363b690cc99f719cc427484190821c244f88cc710ae36345a94841860e21044158cfb1f07442c5a44cfb90ae2d4c38489f1198e10e442786731f062d0467d90cda25e2d2a67dc70913e2331c42b8b53087229a45a1876d05d24382420cf83168233ec5a2870913e2331c42b8b53087229a45a18841225e2d2c3b682e91f7e4334891512f9c0e2d227a7c88110152106045870913e2331c42b8b5308723e0c5a08a69168633ec5a288411e9e2d2c426884f0f7219cc5a686510b721e940c086de9e9f1e445a6870913e2331c42b8b5308723d3a896c15f07dd33ee38489f1198e215c67d8b52a2570a343b64f83a25a44ac3178afd225a189c38489f1198e) (ReplayFast.packedGroup 6 0x2dc45918ba516b237e45c353578c362e929a8d35118014d5635386ab00394d4e3338b5ea6a32eb439d8be8a69f199c5eb534d87d20b7c25a534b861a12e29a4c6030c0e2c1299cc84b0f824ce29a3c315074212ca9a2c5c1177949f693e8b78a5074a0c4255209a4122e9a974c417050e4ba29a1cb69088e2e5a9a0cb8f133e2d8299fc61b174148265f68bb924124cf62e08d5ca677162c2cc8810a6732e4c4cf8b6490cf3c2c43392b900394cd61849334a66f21bc6f643e38ca60f8c3b7533584860bca999cb2d0f822cba998c5c11d914cbe93d884aa5031f6443b9280a65b2d942238b92a6570114023836d06ea0da44f74289851207fa769ced317d5324e3bb8c931c79452e8a58b66a653223465353279722111c5b15325974a2e1c3f78b58a6472e445f79321881238f298fc1c5161d4c761448074a6370a541f85319971e1de45c95317803609248fe531582ca1a6c32751fda3fa006a989cba50c1e2eda8f0c69923c14c467bb8095261f1dac95c87e4a61b144c5db46b981361ae2985c353168d4c26864904d260f0d4c5a68b4916362bf459c82350f760df42278dad188d4c165f08b2d172229dc5a44a2596562e3c5128b60a4331f7400d4ed19da248645ce5303a3ce2efa980cc010cce2f6297fd0ab17e540e643890389bf308d46fc52cfa4ae4b3c59d52fd8d2a19327a3cfd11e8e212a97dcdcb16794bde0798ecaa50b2f545bb928517194a0e42792f725054be656f90af06d14bde3e092b2a5eb0db41b452f396fe0d4c5a652f1819201127c1cf8316994bbe1398b769a3f347c5c252ed97064bae3338b76a5672dec2208b90a3ab47546035269a566212a6c5cd8b1b9649a45bb48678aa2219a974c3050589009e0228047004d4b9e5a9838717354b964fb91331fa2279a971c9c70f760092970c2bd08694aa604c92a90d56194296fc5510d2e193296ed0b917314b6e1ec92d98336055296bcbb71b2e2c3a96acba916262d9c8eb8610a5a72ecc5a28d271615496e92d8bbd0c0e2c526cecb911b3a2cb2968c3df07b60b4c14252cf88122dba966c73316c54b2e3e88862a59332c451b4e59830a3962963cb591aba2d8a962c24906d50a5e037815d01260a5a961cead15b94b0625a84b90772386a8fbd1f716754afe5ca843b16cd4af61918b68a57703dc78140c5818a011295cc76b05d61dba95bc375071a2bfa95acb79188e2d82959d2b10f762d9c5598b7ea5632dec5598b629f17006469e801b1f154abe5b38b4d06ea0cea956c0191a7a006c39389b4a5572efc5a88d27162d4aa604b92a78fca0a2a952c16301214a8e5f4872717e51316262921f848e0d8c1b583a7243d4a6e432929b0c994a865b0872516cd4a7e3928b94a53b0c2425a529b8b26378294ccb6f088e2d5294bc1d31e214a5679583d8a5270ffc1ef429185221db2145c15902c60a2c03a4d8b97362e246c58b8c85170a2c0485291977e2fcc6ae8baca193379c864528f86ca0d8c0228249215d131600c84c515be0daa946cbdb0c322c5260acc1518322ce2945cb83089e2daa944cb7908822e3a943cb8308822e62942c7c11b954a0e5be844117254a061868810a4ff00640b4527d88762e3a93dd27b0f761ee45f6527b97de1f045fb52798d2e166a93bc2e905c60b1293acb6106ea2d1a939c6a924de324442e5271977e2d445b588cd162d49be35485f4a4db47d4146876d0ede15443f2526b836642ba934cd8b16e5499e59b8b531f622c62932c5c1177d498e59c8eaf188d498618e9048a4ab026492a525f96e603cc580525d85e22172250c4a109461b8292dc61f0c0a2c1a92ccbbf16d62d444578b16a4af0ffc1fc8b3ca32b0bc48ca525581361212929cbdd0c162efa747ce8f180549465b083811619493e178876a9b5336a4703524d9c0e34f2925c0190b223fb211fc3c3047d47fe5c08bf9180a2ffc8ff8b4ea4932ebc3998bf4a48f300c59b873117e946c618e91b0a48b17f42fa86310e9147ce5c08c0723e62cca835c4a320d5133e2b384cf09d5490e60292418e5a30026e4cb81169e0c741ed4a2f8c063722001c003145d48fe39b8b1ea47b2e1c5c8872f172948ee18e83f507b548e65c08bf9177a2fc45a7831d0b8248de3768e971c0d48d61c392338dda414a918c273170932ce6598a3ea45f2e4c7038b90a45b2e145cd8b531632301c18e9022a457026c23d52298f82214a6d5cbfb16d62d445df8bf3162e1f044668dab10a5489e5b6837516a54896353801d00322972911d0af021a48862858048a43f03240894f2f9e5e2fea90ec0190049486e50a884ea43318545d94f919f2226d260ccc1916d20dbc5cb4c19982a306290bcbeb175e1cec601521589f245ea909c185108147b606391eca4233bcc602520f81921d248f68146a41b2a7c41f520b97d62ebc3948bf4a413186c5d35207971e10245a3520597fe2fc4901c72f175548065d6873317e547fe3bb8d5aa3f32a7c8fc8be8a3fb0a3c0ff51fb88e611d400d51f997f61dd460051f79702412458051f585e20ba43b651f381022d3a8f8c88d102147be23c8477003547b60c18168a3d709cc5c148eb863a23aa0c3c143028a061c07251e98b82479e3338bb2a3cb17045dd4f539ea62ca28c1c4672305478e2e08b72a3c321d436c51d9975a476460051df97d241945f951dd9812))) (q (q (ReplayFast.packedGroup 6 0x2f7458b8b9916a24a1c19b4a25944a2de295ad2b517d5531e93d87b717f9531600d921ca987152c32654c18e4a5302a24c019289153065988b6728de2e5449e8df8a97f21cc68b5137a26e2dfaa5ec389131152ee3a18b249f370c8c7cd54b992f6258aa5bc1f9008d52d62e08b24a96718a4a58c5f51fba1932a57cbc10f822ee2a56cba70f822ebaa55cebf17d552a62a1864c949b34f400d8019003a2932a4ad49510b950fe6428fa6a84b5194a12943ea94f11e44fb54a58b6e329aa51c371169d0df6079837d06b10b1610f82c4a943253c1ed545388d211ac7d351af86460fe4802843b235d46ce8c191b328a6219279dcf3b177951ee5f791e517ee51ec5a6549f969635ac5c95441965a2cbc3768b2528822c6aa4ecb3d1b5e2c0aa4dc5930aa952665ca8b671bf22cc2a4bd04310d65256326859320e22182a49cb9306f62d92915c099245552467df89f71ad644ca64fc49109260b240c88c9e9d4f3a9c5a3548f93ee10ec564548d873a044aa45c7771575522643c8d16a90f085c0ff54858c560442a41cb7b29031ccc5b8547f90f23d6a734c7db1cd151f6866864ca8f71bb49fa54798dde1382064c0c90ca151de2978abaa8eb14249374abb8dda2aea8c1d18310c951ce178846b226634f400e801b13fe006456489b5064617043728902a87321841789438a25f0c8c8975471835206cc0a24f718032006c7b889b4a8df4794a288b66a8db11a42359068a8d70c3c259546997062efc5b585c10646240aa33d45710bd5166a2c8bf0a8cb1f642348862a4ff31dc04841a5834a060493f543f994e19342db85b1287d50f65c88b7b16c60fe4a1e54639f7e0ffc89954618f2247d2a2fc8692851517652c8d38a8b70fe421c945716d20c8c492894f1ed151666fc8b68a8af11e423b93831f4d51561fc8d0b129a40141ec87731fa5514e23b8fa6a8a30c8c4ca544f8872218aa26c38b14fd512e3028bbea23b11c488e914ea893006c00e89b4a88b51145d15447a69e2feaa22cbe1267a2ed2a21cb9d167e51062e093f4a87f4d9c2aa543d86460f6aa1dc47710bd50e623c9068a86f2e3c8028b78a86b4bb48e8934f0ef250ce80290b8a863076436f542f877212eaa16c473151e024aa15d257107d31860aa8c61060550a63e8885c90cf154c43354278d522172a12c46b0d5e218aa11c9eb13d950860818044a83f064c0e4495f92be381aa0ec5c11d8d22f645e896a9b8b0dec2228dc4a8071a54a01541b972a2d34a068b7ea8332d143118afca82f2cec1c68b00a82b0b9c0fe824c9d8f3a8c763541382ce0252a08c84f07da0b62a07cb91070e2d22a06c44107ea0c749ca540b843a01d2a04cbd50c162eda8cec61f16192676121919c8ce3019c4ce8670a80f0dd46ba5405870e2bf2a01c6270be950062d986d8a583106c22e92c107d54ffe1d0845b06d146de78691b711314ff6005832903d20f641ef843f02a94fee339869503b22ef425c85c10872439279bc1b71e6d4fe6896815f27ef0ba41f553f5863a240a879c30d0faa43ca9f9c28707d10f8e3c88d3927e621143298f0b07c64ae4217927ea7e71e442a5919694db007453653f1a2ca117425c53ef923638529f6ce151ae54fae2118844a7c310e4220844f172e4f845b453e9829248ea9f3c3a115e22a4c01353e587ea0e1c24853e396ee0c745a253e1885a0e8468753df96763f4459e53dda2ca455a199c3330bbd4f6e18a83ad111a109c25a441d8f2a10729ecc78b080220fa9ebc0950aa94f5669c93d3a7a6006a8c4c02323114f4e3ea8290a7a319b473e53cf8772076c25e42b98aa60ae29e6c19d0fe13dde2a58f7693d7199c4f553cb82be19528e3d1c700e9107620e8311051a08741624d0782ce31dc68383f10d560a4c00c4ca382f616962248ca2837f019c62e8981186616940df53c988de11b47d350db87ba436c1ed53c78146029424b53c584e62de27d5c0191f554f0e2108ebd109d4f064bf85a4a5874b0c30b8adca77f1e2c9dec40b107d4dde0748126a3230e64284850723222a4c9475041a6ee2d5a15ac9fd116a10348204225856a0892651c66f19454eee2be9076a77322349dbc1db1a254ed620d8844a76718d49d8c1a503bb06040ee53af8b72189c36c53ad863626529d5ce150ec54ea608693a78a0e01229d2cb7b0f822df263fcc7f1ad54bee97d8b3aa7472dfc6238b66a7431a6c328539f939e2862942d2831b964a1433e8b88a73b3d9c475506f8cde41ba9cdc101008944d689a8b7aa7331dcc9ca5397967e0dd45ac5395929e285c1ec884d131709c44c5539387fe0c741ec539187160e5457e538f8d1e214a9c6d16523314e2e427884b22961eec9935389a4f621329a1d343180d4da69b48baca70f15547f6538582be10da9b4c6671741312e9b48c4aa7071ab488a53818fae20429bfc46f08da006a9bec3f105e6059400d537b9eee0a540ff85510eda0bbc3f25379a6e61d629bbc83716054dd6328864d02be151c03a53738a5e1932144c4171c560a2261fcc3f01293e9e00c8fa69c6b47d471a5371a3ea4db29b7cfdd0bf94db63ea8f1c9e6300748578f30a69711749a5536b8f0231529b4c54d01294d9e2a6801ca67f185c99f5365857e10da9b1c01d02ca19529b0d1d326814d7e5cb8409169d4d766988d1ea6b7012402285faa6b3) (ReplayFast.packedGroup 6 0x18cc80e4a3b88fe26241cf925707520d1c51d8a5715422b845c78a7b176a2d1c59585c1063a3ec449789031d8224c45f592891c0528ee23f8989073e0eac025836d14760c1c7cd90de947711fc4c483a9009618cc6954989809611fc4c48b7923c62d5451d8637077e3e6c58f874316e128ee5b98b7b160228ec647d0ed16e128ee30384dd09f21cdc3088b1f131e0ed46688d2716752626025847f06da28ec5f08b9116c62edc1fc843b064617044c48c8f18ea2c3c1df8f9b1a55323e1fc893d127e342c4ca8d9f12622fd49cc883e93132edc1b686330c6e2e9458784dd13122d241da8d2a9477012c23f836d14762e3c5b08bb508760c8c2e08c8f1a520efc7cd8dee9a530db45da85c1191e2c3430380f318ea250c4bd85eb09f23e6c5d14c8f8c6618dc5d18b0d09f23e4c63a4a3b809611fc6948a3b1f36378a51dc6e50b8228ec1db83bf2192265449e8f9b0e524d6251dc6e506da323c7cd8a3b29d93e6e44390e8991f221c81c8c8f0fb2353e23d8d3183521b72694c04b08fe1afc6a786330c6e53b4372836d1a5228ee7cd8d31147534a61b69039087228ee51d90c9076a34a251dc5c10dca265449e8c750e522d6223fc04b110e20e431994730096221c41c862908fe18dc319805710460c1c18e83ff0dae53945968be1161e2edc5d284dd29791b5e18a826d04de07e48aa8227097a0b0436b447f809628ec23f4f9b9ea22ebc5e08b1916da13e47cd4a3b910e20e431b86290c66208c1839257063a28eca7c944314b62a945728b91161e2fd49598e02a9f30c1c18e882324ae295c5508ae1171e2c345f584411c05510e86f94ed070a53ba86fd2570dca0c74a214a3b910e40e44988c8f270611dc23c907488ff012c44388390c6e18cc35f8a3b17c22e3c6a88b61161a2e8c21d83790b8203cc19184f908fd28ee320804b110e20e431986290c6e17fc51d8b91161e2d8c5db8ba507f210ec1bc83230b8231d426e893d127e3344685894d132a257433785df1afe50f47e683d90dd6034464f4a3b90461b9444388390c6e18a431990c921be28ec5a98b3d16722bf45a0949b8b82365251dd257293653745b68aff16ae28ec5638a851a62380aa6ec36f06e62c0aa4dd2570dca510ea7680d7067624bc3949442a1bf40e464787d9224611ea025d49b210a437c02583bb29ab4bfca5fd1d10cce5372a39d4d516f5012e975804b21be0c1ca4d83ff28e6280c41f93010f064742a39c873060e20e4430846908722174a5f8cb711d6052432a85931b1a51ca86fd49b210a208c86f51a18e4a479286fd4f90096526c86f94b10c62199c5e98b7717b22e349f18b451616495c3c18385234153e6a4d866717a62f545ec8b8d27c62ecc5a286e50b823cc67b18c449bf30c8c76d8df89b1b18b46c68f30a9ef11e44ff549b8096323c3ec893110de4e0c430912320eb006400e864d293601c40b486508097012c83a8c72a9eb199c6395075a5fe012c3339074a83b30245df91dd2839427631c8053212a42742965075a0da2fa255fc92502f5012e025907517ba294c54e8add16ee2f7c5c683f908822afc4118b4527c6380c5858f7f0c622d7c2fb836f01d253ce0bd893f2175380e1c280d71b17380c0bd4d4f8e52353a55fd07517aa2f7c5e986e500962e345ee8b7715ba2a745298bb30b82208c5a293e31d46249450a8a091b1602747e891cd0cde4efc3e6868f157d36561918995127a3652a73c72917414fa61b78cf4a0eb41d4411804b0cce2e0c6048b99250e2d4418e8337162e3dfc3188b6b06de33d4328894d27d141d697f88230096199c5c18be918122efc8ee8b9916a21b947a9c5c11aaf3f4467fcea314290dc64a68f68824b41f45f4404b9046012c1b683bb074a0ef4a71812517ba2f4c5bb8bdf168a2ca45af8f5314fe113c67f8e88824b0494863862d29cd049633383708097208c4448487107217fc83a8d5717ba294c54e8add17a62ddc5ea8bdf168a2ecc9f183ff0dca1704751890311ce263c4c1892f0cde19b439493690c722c2c96980d71ace3ec419f8b290402083426f831504de3174076804b11f2072c0924d57a0ea355c97f5075911220e431686510c9a534c7ee85fd021e2104038806f1cb2118c85785510b26161c83a54f186e642626abc889107217fc41683070ca24bb4981831d29e218e470d8667156a2bcc8b08b170dca19a42e080d71d46240c4c78983125e02bc69380ed09be36bc6ab8389062a2cd2a78d30326d213e4a78916123ba1b948bd54f1a6d21ca48e8418388720f6a071c2e50fcd031e063818301c553be3948b86a9db1ca458254eba9c609cca7054d5a9aa2de2a74d3c51a52538aa73c2731a522de21b8cc09177e4a2c8648a6b156a2bcc5f48b6b166a47745a886e506e24262a72cd2b1bdd52665988b7f17de2f945a68b951e2e5262860d0c1168d538e1398b7a8e7b1cf459b54e196f21cac58f54df97a653763958b289443288471754dba15e00640c35307a1922cec9838b52a9b3081c64f50798dca2dfc8f28b31169a2e5418e9078a9af00644da54d58e522dc2543ca87226d534e328864d1fba4912543d30917d62cdc5b68b5306e22a1a769d2f3226e4c2c76952f3a5e6300a985c7252615429685b90a4a9a30bb412654cf98021eec60454cd97ca1eec5f554cb911612d2a64cb831812)) (q (ReplayFast.packedGroup 6 0x1bbc3788dc90cd23ed47ca8ea0802322b402580111e9b2dec5c08c278e4e20945bc4c158cfa3882008c8ad0096437c025801117222e5c1e8c7271e9900463f4804b181619046138f99169228dc5408b4b16821bb42e08c15068e43bc5a9827321b2110433e824f1b963b2450b8a15143a0ca419588ab1a0a272c45a85130bce368c27f84fd1136004446f892912f203ec6b98083038209e41e88303092943be64290ee982b432460a50efa23629927cccc27070e3e64874cbb70e4e20945da4f99863a3e6286dcbed0e4e20945f14f99a0a620947604c278096302c5f88bbd169e2fe42e0831d0dda265450a8c27180e1f049424c2780962d3c7ae8c19184d3d76434945714c9309e5f88bf90dda2d3c18e8bbd0b8226544c793f5125e25645778ab114ce1fa47ae8665063a0fd419d80d31c86376c2e08a77041a081c79288bf1252226456984fd0d8a179a456c04b25da436c7cc8847112622b45ed8bdd171a2d141c38c271a0a28ea456d0a30882199c6028bbf16a222b473b4f998096302c8748bdb17ba294c54e8add17aa2ecc5c68b4527c60e1c1fc8c27206e414c4f986ef0fee19bc6b5833b0cda0abc0698f99112d43a687490a29a731e3c69c50e9a1d60c741fa90b7070e20c433389f317e630244a687d10e4e2fa43c7876d04e2219421c865102920f5a86dd2ed0096436c86fcbdb17aa2ecc5c68bd7168a4f8c91a50dba14643ac18e90b7070e199c5f98bbf24662fea85bc6671809428e3338b98a1430c7433383f52092301260acb4f16823054829404b903e012a795c4411b963cac91d50799d822652835c5f721de17f282dd2d716c541363928b8ea03b18b42fb93a90be935362e08d4ca017537c5ea4f93902a398c2dd4f7f8e4a2c327b8c33b27ea24ba769cb911d6f53bc5c74def91de0552025c8210095378e42e886127061f646c64c5798ae30226c3d02d04d936162e68d869a574aac2b08670948b0eec5224c6f81ae0dcc6374a258f76113c4268a15129a342c50b83ff0cde19b45124d298c6e1602543c4fd1a650dc61fc8370947711041fc895d1412285c2489005109a0bd43b98eb6944b3ba46ad88bf11de246c51243719b960dc450a4581877e20e223fc4411a550edea6e837915f90ec64f28a1483f713e42e089331156249419f933d0bd61bbc37880d3034216020eed2b903f61dba025c1dd17e62fa4025906d17d22fcc876907c83bb012c1d886290bee07744458c8f10720e9486241dd80960ec41cf847f209a077452b8be117ca2b845c783f917d6533494490cf1b9619bc3368773153e1ddc3c38a151bae4b7ca6188c7129a4aa47b8865112460b1c0a490da873f18a42fb90b110e242f20eec47f21420ec402586290bee03a42f0847f0d7e19040ee8bef17221e0c8028a09140624cc49f8cc7196e0e7c4388bf525660edc7bf8b0f15ca2a9452d8d84876f2fd49598bef15ca2a949c5943d1ff60fb49e6439f972218a46948823060e2d8c86490ba83bb0ec402590b10a0e142431485f701d211fc1db887114763dfc1cf810d021e4d6c7c5928f104609241718ed304da147c36d81dd0ca128ee3928c0314c62ab45758b9516ce4afc183832306de53ca28ac72b16610ede1d8804b0c5217dc23f8839104641541cf8ed31c6643121d8c47f00960edc51d8be117ca2de48518be5111618cc28a883917d60ec41dd930a947711fc8268a3b009611fc1db8a8720b5323e445863720152a1e44586330a2a20e45fa83a507620eec1de93089477012c1db888b08fe28ec1d2883914ff18cc85b4a3b88fe42dc372804b076e222c23f863310720db41d883bb077a432428a91a1260e207454388a514fe2cc228ac88b0c6620e48359038876f11fc02583b717c22f945da85150c66428a28acbe116f211fc025851510e22faca669289109a28544a6939d060d289649f83231c1624941ec8fb51ca208ec87d451596f22e3c1fc847f17ca2f84025883906da14541a3882307520e7c53d8b47165640e418e8fb1087224cc8bc451586da2e3c5bc8b61144a0c8c93e83bf076a2c345a38c75127e45e21dbc47f209a11fc1db905b076e11fc85b43b788fe012c31983b717de2e443c183f9200a28245018933196e14546948871060e2fd418e92b31ed114563c18b631ece46ba1dbc04b0c6611fc3728a3b0dca012c23f8c8f0a2a012c319847f10720efc1db872529311456025863308fe145452d8aa515ca2fbc5c88bb7161e1e0c1fc883f141224cc49f8d2716c634a44388bf5256636161838d2b87f20c747014d299072208c1d493049a4f0c8c1bc8d848a2b012c319847f0dca145451dca3b191f21c48d08c8e873f0ea41cf8ed2991f208c1839257063a2494504920d28561dcc3c1941b180528ee23f883910460ea439290788a2b11fc28a89899a9a2eea28ac6e513121b9423f804b0a2a0ed4a6045158b82495c8648925129e145481c84391ed12626025863308fe20e443888230a2b17048648925141250ac3c18c03172a2c4c5b38acf169911fe025888708fe0db44c483a521960ec41dd83bd296643246958b7916c22ed45a38b0d174603cc1ff85149313012c44389890c5243a4a594989809611fc4c483a914762de458f8743191d28ee23f898922ee0eac1d4839f0096495c51d8be1176e2d245968b0f063a1d0ca5e8ba509aa) (ReplayFast.packedGroup 6 0x2ef42e08925142e240c5018bf115622bbc5338bf91006301c1ff883f0cde381c04e87810efe3af2401c011052e22340258b81063a2ef42e08903125e0ffc5f8923916d2359458a81db111a478436f8bab284a1634401945309761cdc1dc8b32887b0a5c008804b17020c745de8bf10df210f444e8c10921f273c480489d910a170491a83e3124a1ca46038bf90c9a27345d587c10a5e16e43ac86df0ee62114381c4af102910f637c831d17e230141ff8c13177a1704481892f130622343948bab276e2c5406b8d810e060cfa14bc04b17e20a5c41d843d0dca458221ec29710764584008829700962e045cb8bbd17e21be421e8c108f0b18d40e886dc887b0fd418e85c111021ca44818bab125e16e480786d90c6a2c5214bc04b17e2243c37686e50de21bbc5c08c05172e00445de843d0bfe180c92d8bab052e2ffc44e866f0f0922763728be7063a0a743c382fd1f462824505893313be3b645998053113a167436d852d03ae13a403a489d8e261fe23c2cbff180a0fd418e8ab115de299c44e8c070f76433c6e58785142e24cc9e6489d980a19b45fc8c0507ea0c745588aef14ce19049e688a9117e24bc49988f5123622646278cb714124b44058883f02923ed43b990bb1cd2375c5b489e9236645c490c429780962fc448786ed17f21b945f386f10dde30145c08297172d10f60258bf10dda2fe437886ef0dca2e0400886bf177a2ac45778a670c8246245ff866f0de21bbc37686e50b8222743c382fd1f4628245058a031156277c65b87150bd6179c2bb843d0f76433a2bbc5830aee1fe221ec1a10d2626844d388b107a63ed421e923a913b0fd418e866d279a3e54497844111393e561fa831d0b824f3445488bf125e24cc47a891b113232dc22c8a0925a23ed47ca8a2b25e946260258be717020a5e0088ab115de299c3c78fa9180e503449982970cde0fd418e83718cda4f3214bc78f00962e040088fa9180e110418e829d23120dc4a61865128fa1ed403a93d5052e1db2730c6350b7239829e6c8bf1186226448480d306760cfc1c182109f5321d4a14490f80962e046028b9707ea0c745de85c115de299c3208903103a280c4978951107e19bc48785630bb60cec19f8383055e22a446188f512124ff47d45239a8ae2182487c04b1702301418e8bbd0b8226544c78901138620744a88903140624941fa80110d7e2fc45588aef14ce0cb4320883f0cde1dcc2b1890f0fd24c846228ee923fe317445488bf1186237c47a891b12d2503491c92f509fe160c51587231f6a4a4c0f792d0a4730c742e08995131e357491c52f587ea20fc2b1831d2836067421f923aa4730c742e08995131e20744a889031306377c7a084fd1f6a138491d85df087e10ec7f2490f80962e041fa8bbd0b820c744818a03107e158c3b9866f124a285c0088bf1065a2ffc9e6890f180e11049ca9238921f2ffc1fa85c1063a240c501883f0ac619bc497900f162a26544c78901138620744a889590d7e2ac45778a670c82211c8f08bab09f24cf42f581a101d21cdca0d80870b061c8c115890f055e3f346da8ddb08724bd45b4490f98ba22a403388f9121e23d44eb81c91f6a1e346b69293050208f2a0dc6931342269c62e83d3087a3f328f0c5b90c6a47829e6cab115de299c3bc878b17f231749e68c071b963f443e6868f12aa30ca9e6c7d110ea516c431401180962fc400893998dca2f6c33391608023012c6058b8127320042688c5b51a214eee0e784baa7332f6c5f88667180a4e649d4c7e924654e763dd8ec6a7332f6c5de85c10cce301418e8bff246a301c8ea8ec70e2e45ea008c32d002107ee30181faa2fb18048be4e038812380a637c31b18dd48963559224856f06dc15b40c38642030a8e5c7e9298d3ab61ab80f901ee472a52ac38514a90b662c182d8837f3ab40df517d86e645f2956c01d25591b5e44686d685bb00fc16e4f1b814a3c6a79ec3851e7928861b78a20a5830c2496052d3a39e4b4a545c37b15150136423804c92ab13fc4aa4ff3805a3fca9a6c45d2699483e0d6920ea43f025c90f4f8b803a3e2a15bc097056d434e3b390d2a19722248654229a0aa08a2045c295011502061968080a1e71b5487949998c3226629aec6a90c99442644691089b130c746c450bb863642ea061c5c701850f8e44183e2a67b180c99e530b8fba50b2984c6a528fd4c1e2398a2c852f057c14b5293863a4a4a925d24b18ed45c63529170a37f0e848df51ad8d3e46b283dc5b920f54c161e5935c876f121c1db439f8d2a0e7a96bc87728c94aa634c9042a50b15649dd4c19865a3062870c09b21c141de2ac9076a46b220c9c1945314c940d61dc9034a23f028c05284988023004491a911ea4af1cc45995235809648ce4128c10a3432e048bcc72d16fd447e0259211223730a487dc667115b49045f94011809622b40088f4c9e4311243e688508023012c456801128be1e4460586411d4243ec7908b4517be0e1c4188d05281943ee1e88b90a1bf1c9c5c74f21a23e19041c38f4b13e627c44fe8d050fee253466388b51e42209486f8f999f322fd286fc3871e720fd418e84411fa2372c82983ed278e2a5416c4f998e4e2faa790d40d17ea1b947904ea19816299c5588bf117b62ef45a78b97180e47542e0831d07ea11047e88a17142a22ac492894d0a26)))) (q (q (q (ReplayFast.packedGroup 6 0x20841b686e510322fa45c78ae11542295c23f8a3b14f624fc226c2dd204d0a464f38beb17fa1e3c67c427b80220a2c34c86970ce609ec5db8b7b17ea17047518a15089a0a445db85c116f60c744b18cd50a7e323c3678b0f174a360426e869190422f8229fcb7b17ea0c744818a031d4628545728a5b154a2fbc6ad8ec70cde3ba442785630f7a3af2226cfd1172109ee008828b0d321a5c34d867304f62dcc8f191330a7e44cc5b9832d089a2dc427c860322f643241d2846306c6091c91f444d8d9e113229fcb850c82207c5b782c7159628fc5448b830d222dc427c8603267a45ec4aa898f11560c7c1908a170cda213c710844b07a630cc4bc889b0a7e135c2654691889a18cc5b78b83065a221c67c87731072310c5048a03124a331c864928307521e3ca70427b903e09ea275c6331dbd09ee18e801105161a6434b869b0ce613ac445827b177e30242e08963132a25ec50a933d175a18cc36794cf10a61a4494546cf991e3d4a13dc69b0d2e1a6433984eb04f6222c3398c8f1a9a0eec41c85ff0d9e18cc02b8f9513fe0c2425d8ae304d93e5618e85c11bbe13e48eb939d175d35361ff831d065a0d4c7a88d1d24cd09ee275831d191e09ec6a68f530b824d244b1897b104251127a9c6330b724404523c0551dc509ee37c832d04f6291c5ce80570dae52ea523c633220240f213dc31d0b821ca44818995140628543378d5b134619b43b9827b175e2b445238a91278509ee44586330b723c4413d8ffe8daf0eec36b910089d70c742758ad51782292c54a8b89177e11041fa866d0cde3f4450b8a1512662494685894d0b8e17142eb8fcd07b20cfc46181e9113d200e68e900e89d7170418e832d09d6258c481899512f6280c50a933d28564b943b98f5319f2200c60187830df533e644385b919f13d4e5c38fd1175d3a6e5c7900f161933fe185880c85170a2c40f8cff25fd37ee44483bb062a399435d81b71c7135364108bb499ff207c372882123a22fa2638c8131bf620324dac019003a006c41089b494ef29b4333906885170a2c5ea86670523207c5f9428b80220a2c1488873a3ce3a6a148c291089a21cc1488673103e170453b866717b24e745ef4a77a99e5072439c873103e4bb2439c2910d5a1abc4398bbb10421c945da4873903e170418e887314ee2f645ee8a6d07fe11a4481885f14061f7471e8bd694ef199c57a49e188d24222148c81f25da207c33989e1077a3b44981831d052248545d643bd877a18e47ff49e1903e19cc4f08a77260620848e7831d0ce617046388a9d15ba2c2c5ee8bd301ae3a8c1ff881d1206263c45289831e820cfc6c080ed0cde137a638c5c11042473c18e832d1112199c5798ab5162e2fa4751881d1206263c4528983015e4aac33480ed09be36bc87c83890d7643c459a4a77a60629dc5858bdd16be0ffc3f04a77863a199c5358af3156a302458b928b29e22daa4f4cb191b2e2db24f0d1cf0ce61ab435789a113fe274c4f08ac9074a119c97c49e18b8235f24d0c46910de1f6442f480399fe3d1a3f2c5d7067512c600c801d00362782145c011051612c440f8b828e3f1e3c8fa44b180220a2c33984b1103e13ae5cc8bbf1ea63022258c01105162bd221ec3f5063a403c53b8afa85170a2c21e844d904244da21ec28b104242e421e8d4d23c910f618e866712062f645e98a0318890a2e41d828b25d90a5e4108b78851719cc18e828b23ce17044928667142e2e347e88bde85230c742e0866718e2377a145c28b0d5a1abc43787d110be47a418e89030cce280c53691cd05c61dcc406428b90420c7441d9435141224942e0930283f72b1438f85ea8023012c5f88011052e10f40fd8bff170219043728be70dda209460283ff17f21bc43778487063a2ef42e08ab115de299c196844d180e47cc3dd8081144a2da4145811705221dcc6ad8a09140624cc663809d1ff621342298913119e226c4a380d3072e0cea148c6410b822bbc5338a2516d2480c6eb81db074218d402986db1cba34542d68105018a42bc67d829085170cb48f994c31bae4b7c3288a231d2a1f947d3828b02b235a2226cbff170221e4a448b69089a076c36e8635240511361ff831d177a17045778a67162a496c06b8d6501e60dcc3f08c6f125e19b433788f1089a11643c3903a84f712c440a41fb8dca2f9c3768bf91f52301c3c7888d1702209460283ff063a2ac45778a67177a07ec4978933198e4e5404e866f0872113c02689130cda2da45998c5d07420c5414e84b5197e12ec0c4807483f71b945f386ed17f23ea4603878f111a2e044128c0507fe1bc4377831d177a17045588aef14ce09ec44e8b15276e2eaca52860312aa375c32884eb02921c44100833f01a6226c48988eb272a25340fd8a150e26311a13dc983130e32dc504827a887b012c21e8be7104a012c14b801117020c745de85c117e230141ff8903103a2494501892f12a2200c4d089e9180e20fc3b9827a93d32e0418e85c11206280c1ff89e89db30c3c10f903493d321e441f87731cd2514c43049a1865a47fa401c04b17020c745de85c1103a2544481892f1406249421e8be700222fc4401878f1f5209ec603489d81ae360480d833e84f7285c5c083ff063a2ac45778a670c8220fc337809d272a19b475e891308a60abc15288b104f5200e0258b81063a) (ReplayFast.packedGroup 6 0x1ae46dc45bb8cce32548be882d0522116c1d28365103e20845f487290e562eb459a83bd1bf6288c3284033905a0a4464a917d1042207c97f85bb29be20b41488c9522fa208440f803325fe0f2c3c9c6670f2516ee4448315077637ec7a086c30ca201cc0378795082e05949b88815097a2b7c2dd903303bd1e4e5a88be914d6477447683bd20f900ce64a882d0522116c1d2836306ca4f7403880730f263ddc8e48033237637ec82c48ed95e62dac4768b16a2fb208440f8c730cce4216410908491db0c6c2e084f5131e265c3fb88ed22f944de2a8865283d707ac71050099a7a51247f2c72b1f55145628a8fe520122f827f2cfe50a2b2f9428a8bee9fcb1c947f28be0a1f311c4578473d97d61cf460150f397c23f945f250f18806006c8fd8f94992b208c64a4ff78ee63fda85dc2e704cd4266038806f0f5d42263978b9ca0db100c31d8f951a7940f69c190689bb32b7c8578dd9159140ee7498298917b014445e84e0a04f057c1f8444d86360dbc2268abea0371abc23a88609a930c6c4924c95904232520dfc1c51a9206fa7f2c7311655325640f8c949f7723a44998a548ee311d47ca44038ee2059c2014f9582ca4c6c7ca4fa988e647ec23a801d29ad3e5604b86af1ce249fa776c47308ea27da738c55326c51dc63ee82932616154c3b84c95992a20b47388e9997e641b48b04e71992a53d26abd29f17212afe18d844706de2afa64ac81f2606207c1838d57192a3a6462b85910ce615cc41682910c8239c4776945c9dbf3eec8e64e719d8239c45ee8bf314d62ad457991611e5e2fec30086690b82212c7648a17142a0c7c19088ab139619942f384fd113e25dc461853b0efa1d62738d2ff23a242e4204866717ae388448b8d7e992b207c981881f060e355c74c882d052242547a08c571dbe32545ee8bf3173229ac55a8af323ba2fec30085c11c423b243348a17143a0c7c19088ab116a199494880af0bce16bc07484f309fa149c291889f22ee18e44618365162e10147384c95903e4bfc85c830723a24d3c32687c10a5e32527a0c5512796517276fce99103e355c183882d052219440af945d1d823d0462b4e999aae207c41682911dbe1aec35c8e55036206d40db83f11d26194c21b80710316032c74c4edf903e20b4148905d1dbe29dc2368651098a3d4ea6a8bf320ca458276fc82d0522207c82e8d57060e3b7c53b8f471d823d067a08bbf17ba2fcc5cc8b6b14d62ad457991dd088e0dbc18d90989e834c0c2e08f4106364d4a7a3d3710f2a1b0a7a0cec1120626545018a15239a4d843bc94469dc3199c5364edf903e355c62b4ea18cce30220f0c1e103124fe274ccda10aaa008c14c4da18aa60a540484d57903e20b4148933710de2bd49c18d570d5e29da6abc86f266e21848fd8475003200744f54d4d81f24aea4bcc3231d310a46148801112f13396137826b05c2093253dcee1166525e65ed8b4f104e42da148c011060d094e6cb8da11a4d004632080110ce609ec5de8a6715de2fc45c085c1063a0a4434d86970d323e9c603897904a61b943768be717f2209460283ff14762ffc3dd8a2506a6212c5b483091d2a0e8450b824701d2099c49988ab0bd208042ed833e94772234186878f0faa2032129c31d177a17045f886731d463cec4c789cd267a2eac12988251822221434c8c070d361a5c7d3830d0b72384440a87b50f4a210c9fd42538d32301c34d86971f4e17043398c0504a64e745ff425387fe1704751898f267a2eac18e8903125e28544df82c715622bbc533888d061a16e470888150f6a1f543b9885317f21d6c22784530cda19bc13c8281118e230c75e891511c213fc7f28723067e094c11e497984f60044148869917022ef42e08bf10ce625e437286ef0de22f9c4128c07172e11041fa831d15622bbc5338c0521aa3f442b1866f142e28544998d0b129a3f349e64979980e355c5cb47bd8fba21dc186878f10190a4613d8bf1273209ec6058bdb17020c745de85c117e2004433982910f7a301c751917b131e28542899211107603a48b087170e56214c5998439089e33945b447bd8d5a3794a2990b7104a28b4608429184f62f6c333915f052114fe62784591f2e38bc2f382391e050a5e1d391a6852309ec5ed8bbd170200445f88641065a3a843338c05182237945cb831d15622bbc53386730fb221a4a338b69183210ec84c428ba8c228b213dc011051609ec1488b7b0dca0a5a148c6990d2e1a6c3398291103e14fc5db8d3d17ea2fcc1ff87bd174a180c4bc8bef06a628ec41f87830d2128ee5048a031156331c7a092b101d23a524bccd3d176e222c3398c8f061a2c3c3f08b63074a20842318ec121e612ea3dec7bd17e914fe40f88190dca14fc3de8979104228be3728817176a2f945178ba292f3323c4108057065a2fa45da8ba3161a0ffc99e898f0fee3ec436b8b2a8f7b222c31986cf06a61bee1dd88388a7f1b9437d4291903e206434c86970d3619cc1488a5b15ca34f45fa8b9117e60b1c95990d5109e19b43378a151a1625347e69393118e248c72842918ce61a6437282910df620849448bb51746213c1b8ccab26790a4637286730d321a5c34d82910df63d1c50b8a151266342c4a688210de21bbc372881917d24a245c78ae11542295c1ff866f1f9a0dc2148c6330dda1b9444388390522)) (q (ReplayFast.packedGroup 6 0x24945178b9117c231145f74cb5875232d457183649b0f24bc6da486fa65e2854685886e8427015c3ef8d8722ca01d49a6830f26ce09bc1098f909b0f01cc2a188ed1f16117414793349acb17045ad4c798636359215fcb0f1efe2c4a045cc770c9a4b7c3618c790036022c71a82bf26f521be437923c9a0f4c9c8a58447209931e66eb8f90911349ec4268a151a1648f48ec886f988642d2419c197092518c69508b62837f06fc0b28c77263602420dfc097013239c2085c165274100ce019810b0d52012c0df905d10de378c93988608453118443041bf8d5208a43188833284e21842398471192206fc6c64631813231e423a8f95237106fe2c99218821700cc08581bf10462084318862d22fa4404a7546319042208c01981bf00961aac353810b215253a444483bb22020c543188c7100ae361a639cadf231d317e06b833e8ab30c3423185588e8712c47d58743289106fe41681bf103e20847a94a3394be2aa45748c5e8b77295c5508ae118bd0c5e02480450bf906fe411803302160eec2dd88211d421a9c355831718e618b47ff87df1f1611741848a33037e0a3c121937c837f06fc0b38e9307e2089c85d4a3380a640d41368a0703f228ca639c3bb214e440418a863100ae09b41378ae315be0b9c1218a33a2aa0fa218bc0331042042c40f83bb105a0c5c3168fff18e6199c74c431780663a8435586a71042042c40f83bb1466440418a83170c62015c136826f15c6341ca5b4ea1806616eca6988210066042c1dd85bb0c5a3ffc2fb909d218939d65a88b6b06362d445b58b17192b0dcc6d74a3398e6199c9a845bb8216116c01983a51142043c54983631dba20842dd86a70be64be494782e105ce0fa41f891650c96386c26984bb09c6222485345bb8b76042c22d8821074a00cc450810f1be218b480e90171466006a2ddc03302160e94450810f08b62a4c1b18e751bf62bc456f80270a9a1932085c0330216207c1838823104216ec64a86311d4247ac13993c529c648c45b78b550dca33d2750c0330216012c3398823103e16ec64a90c910420c1c35586a722fa20b41df8ea11e0a50d476f92fe9e0b2824501893f198e3c8276fcc09250e2e647978b6b20d241ac1b7822506163c12750d0c90c821d3c76f8ea117e53b7e64a8edf127a2854790cab725ca347c5cd8b6d24160c2c7178f05845640ca76fcd0b129a47343b992ed27aa219c9829393284609c4782876c9d4330248b0928717062e645b58ab70dca0fd41b78979142e285450e85c71266253445a8f391bb60a9c52ed23b29b20f622ddc81f1046042c2dd91eb0cce4bba2ddc81f1042208c18380330216012c35586a70ce60ea4750824706c616ec1b3810918ae532452e94348b7710e475085bb18ae532476f91f49d43120497c4e298616387e123826c8b7704242dd8edc9c072fcc3948be8992b315ca6486671c0529765018cc7215638849a748e5a7ee0fba18bc55326aa1f54472410b8216207c41091df297e42aa0f0c46d26d9049640a880b05ca0c5a085c10b17be207c750410b806645f409288230a22093c416810b103e0c1c4d58a5d0ce61a9c35581e11c06199c5f98a6b22c22c5c5cc8af3234e4ce20f0c62d10460efc02994db061607848198e29028e0b9c0818d7901c929763168c95202e17d42fb83bf20ba141c08190af14ba0c2c12190329b731de45a5410b806645f4092862d10461444410824f103e0c1c4d58db91c06387c3558667162e2e645b5810b088e0c6c14a93d51e7a29641f9912c9c3f3d1c80b85f720ba42ba6dcc62d10460efc0298db91e8e405c82e94da9b73014c35386ab29b64db41858ae3206526ae31683a91cea3ddc6fd901705d3043c85741bf94ba044470f410b8fd22fcc5358b1716a22fa45cc8b6b15e62ad430c831b088e3eec79e89ab142e0fcc2028407021619cc79088510f9606fa085c5f71b724d6c0858d0724960ba47fc5221998e47a290cd2450ca933d618d8409088e0dbc67a92158fee41f63f289949dbf1dcc76f506ba0fa4582476c22719c9049640f92ff103e208409288ec9eef39d41d48cb50bfa41ac1b282450caa11bc5718167244139d61d48dfb1cea0ea46fd8f76824b199c09251e9a6724c9c42751d781ae04b28e7c22b040209a2701ca53153a2b745c68bdd16be2c2c5a284470636380a2dfc52b0a5215ac2df51c996ee2e345858b4507ea403a8ddc5d5067546ce56f82baa34f285c8c4c6191f7532562fb80c91929402e1d48e229eef1a9c35585f115be32d252ac61914a939d635386ab003648926fdc46d210d35d61b78d749a971b2c6a58e209a8f351c4cc4db98bea17dc2688dad8e92195265dc46d08de3e2a64ac5f720ba04424d0c2e504d921ce1f48793858610da35cc109197516ee57183668ab312ec25a818903bd00ce0198872844b36b44264033904600ca06ace75044900ce64a917d103e22244168291006626849c1901b14ed00ce40f92ff006632548be881f104220b414883cb0b763b042e08793168a294c56e8bd317be2f5c5ee900b16be1f04880831b0e5217fc4f28901103a240c5d0893d131e273c4528983077a325c9698b0b0ab20dcc0798d971aca31d406a825d0bd6103c21845bb905a0a4464a917d00661ae441085bb11db539c5e946b988b60e941b28363077a288c32883f11d26) (ReplayFast.packedGroup 6 0xcc34c804b207221c47c3839f042618cc01b847508e642bc00c810b030e0782109c08b104200cc34c887110ba012c81c8c8908ea11cc52641e188ea11cc21c8fbf1dda376483489ff18de274a085c47508e610e47df91fb1dda376400e80191a7a41a47d58a210049022e019882d060e022c13d86950095022e4108823103e00cc04586950c5217dc82e810b1116078480b90cb280242bc22e821283c31a54a58410b8066022c34a862902163e6c04580330c521a5408590170bee417485781e12162141c4108823060e207c1318439238a1fb41718289218e41ac1df9032851321cc361926d150601bc3c98a0684c718c434a85f720ba42bc63b8889062e1f7c760828f057a090c87991df248e33d46ab41e19046207c80e89ab021e4dfc98b82231ff20fa2085c08b00661a54a59408b904200cc085888b03c2022c33986970d36098c36783051f15098e410830704c61174a2489ff1a7a2b242588c8f0b824d2427c8e4e84c7208441183071f2a222c3188f8b191e262415f87e107e636346f8408b821600cc44588211046207c045863321965004109845f08ba12847c54213a2ca194463b821307d205940af87df0f560a22109c87327b9022e4108df1021607844108823060e00cc36b86310636084c21c845f01163b0490b89890b82249451742138066042c41088230dae0eec0f0888b0ca231dc0b2815f191e084c8b28075061e532a109c873042619320f0c0331116116c1d288a106c6098c0f086970d364be2131c2e705c20fc425d81db144507861d2845b0066323c3a1410b9042208c40f803309e2221c08586970d36078420386330b7220e47718263078204ec27542639d4242ec1314407904237c40f0803302161a6c34b867309e2221c4108823103e1afc39e8057159e0c2c20385411d4247143f685b704d233fc16087b08a830c2c4108823103e3c145238f0919fd101e320936d26e20a4c21c877314b2101c6958f7f22590786019810b0d2e13c444381e10c6616e441c91771dc50786019810b0d2e1a6c0f088211be107863d98540821713c4410803321da37c4085803309e243b40f0873d00ae32d439e88870ca205949d88483238a1b741858834996b1cf444388211046207c328816502be291c56785b11ea5291e1858f05101a38ec79087b0821700cc41084f121da042c6f8486fa95a2e92085c033021613c444387b30e7a15042d88e708e87194451183648a8342bc65a41e189e22084411881f00663d0443981e10d861e549b885410e7a4174804473d910e34a22a0cf4120ba2b3a0f0c82100660784085801d215e143c2778cb520f61d0a278c82110460c1c40f803309e219cc34b869b1f16150439e87b30c620c6c5238e8e8e7b47e48ef873d265e2854685920d1886355c90347b3875237ea2a0c8210d36207c34b8f8b10461504149886f215a3b7c3f687b290df0fa41f8815f0c961e4c7f644f1903e2084183886f1d8213c4318831b148e3d446018b9b17d63cc46044a478c623b044c485c1124a341c517ca17271113c643787df09e228bc01988211976291c557c58f0c9928be019810b104221bc3ef84f10ca231dc5178514948f16b4319882124f210cc291451590421452517c3a9098a487c578904d1f2121be4108823103e00cc43788731112427476f82f10f671ecc1618a83140f434c472488990e6194463b815f22ae375c3c9936526f63e42439c0730d85061e02983bf030d21be019882110de4b7c65d486f8066207c08588211046194443792df1f160a4c78e83e9205a3ffa437d2df098913c640f8821104600cc9a884f10ce61a5c34d8eb31f1628bc2a091f910dd15062368f1d052640b4624836b06c60eac55744f1903e20849a88823060e21cc3ef92171d8247e44c4927b111217047698439088e310c3288c770c6228240b288ab138235141d484f106ca0d8c27980e9045617ac3918603174913c641083a9098a2bc47c8854d0a8213c4269487380662084085808a857b4df41f483f1057a4e12250c5ad094220e2182c305111618cc37d8c8f148d0c162d986d322ca0c149fc80748513281c03a828925d23e448268f8a84c738cc1318acf102620541758f0910e53a863f68ea1090542ee7198263159e1f5440950ad8a964c543f690ad09053fb67f68867262142a65f78bf7214f1bb43ad509d8216120a76fd1f524da120c34d86c29443102417f8235144134ae5e08b9b16da2d4c58c8c6f881231ba203cbbf14d630245798b9916d62d4458b8edf119a181c2038405127a3344695506b9d1e47e493d91df109a2854685883f240e355c20490c116993a5e18d8e969dbf2e642238edea09b16b4282936724f113d65c48b571606170427a502796924c8c5f64c3f987e139404a4fff98ee026c6eb809323fa3fe6111902726c93eee3dd822485e709c41794f958dae37c2460c8c10f591b5e44386d71a52015a7bfc3f3122f213c48b883e9eef288c1f84f539ce218dc36c4f47857a0fa279ec2c1044d3c863c993f29e0b025c04d82eb205a0fc41f4826902be4d9276fcbbf16a231bc58b4ea185c6204a74cc78f26e139c636f93b10ca138d663b828f050e4dd40494acf93ee41a44ff89e71592274c5678fbe9bc712c469e87371f550c1618293f09b1b0eec94e4a2f8c624e2c4c48a17142a170468590b50636))) (q (q (ReplayFast.packedGroup 6 0x1ccc39a837b26d24d4c85646319816225472d872d26010a2e897821283ef03c4145923281e3012c07886a90c620a440fb92108c6303c423486310fb246d20c4c4b50976459421382c3031210d20e3c5c117e62f745b584ff0d96365c07c8669038d18c6919911a8a7f1cb497f4205a8de2dfa0fbc86d08d2106c1f482eb10bd03c602582050d52302c63881f7052203c49818b7317122edc3ec8869104e50ec5a08c1716b643241fa8831087641244f989f10e6a2c1c3fb8c4f2882014c6b58e2f0616473a078c6a903ee0a446388205181619cc29f863101e241141b68f530e4e1cd47e78b8f16420c2c110826f04ce014c12387b29f9f41146d1837b1f9e199c85650bb9a1620a4a1a50ad966a2c5c80e8b6a9f9f2ca4585901d16bd3d4e5c88da306f60e445878b63203a2cb2078c9f313e227ec6be8459135a4bfc28192c3288e13f46688d230082342c2e086ed132a02f47a98667017a03a41638b8328d20ca423b8f0306ca03c41ce8b169ea72ddc5ee9433065219bc336936a8c6314fc35481f70522081460587d90b8231f481d904506da305c318943a98fb27c497f94470dda3d4c3338c7c8a7f1aa40fb8291040a302c3ec82c70ce621a441385c12876305c41889f11f9e116452f8ae917262fb45be8b4b16ca140c21d80f70a7d3f3e33982050d52302c0fb829110d2209c2e086af0d5a27cc4f889fb135a4b0c62a86ed215a20947e750ad96de4fd459e4fcf88b23f7c27e84ff0a0603a42e08ff119a2348c6278fcf167644bc59c8477229d3f3e37693f5213931f65a293f516ed31564f98b4916f60c74412907883ef08149839211040a4c1c35481f726050afe3938bb483ef081498381f71052098e95192ff0e4e47420fbc2050d52302c35786ad03ee40ec822836d182e18c488e41f78ce608143548c0b260e17044f989f113f6334422c89ad1a463f7c7f892c318aa199c3548205260e19cc3f48c0b13e6334469189f108b23f7c2e08ff113f626b49618c550a0603a42798c4f18e214441638bfb16a22e645f986ed09fe13f43938be91f9e098c5b580f701f231f40fb42638d5a11cc81c826306d6024c17384e5057e0fc27e7c4fd09fe0c8418f8f03113207044bf86651f9d315668585c117aa2f5c5a28b8d17ba13f462189e50cde1e043bf8321063e31525d0cbd50e662e827fec9f108b24da497f8609215931c66388827242231c47cbc82918dd31c63548c0b0ce63e5c1488c71240242ec9b4944725fe199c2e084f90dda4f8c6ef4c71840a1f64356886918e20b8c5164f97840a4c1c90882050d521ab485d8263040a1aa460587d91ffa40ec8228f97182d3ff610293070ce61aa460589f108b23ff485650bb976e1ccc5ce4ffd8d5219cc2e0866725213e5e1238ffc9afb27c422c8fdf2605098e010847302ce28b413188e485ff35f458a42058096081213bc2ff166908166088829040a2f6c333915f1821081660890bb040907de0fb8f03186609dc7924205904a4c020fbc4ff1f2e03dc7818c3303ee081479250bb8d52304460e872d176e2f545c88e7713e6342c813882517e50bce17a82f2a1634fd44f850ad97aa2e8499e8bb2981f303c418509d8e4e2de216fc80705be1db2843c12b157941ee418940f224a1c9c6b18b0ca0d70a64629505788ea2192607cc0f0e4e5022826c05304d140ee7468830a07311dc962501d874e014c714500980a63b8a7ffc3c504cd3fe660c8c17169d3fb65f98b49206e2dea7f2c47723553e6e95b912715f93e5600c8f909cdb1cb469e4e35877239b26bdce351af53e468488d3c9f1b30045a683ff16fd281e5038b7a9f0f0dd45b14f5397064fd45a8428996c249f41444f4180aa149a798cb4b169a38f45a84f2188d21f744314eed8ee23e9a76fc72d17e53b4e6eb86510a1a06b46624a2197de2dec5108b629d674b641ef4e8f9052323a738c82917c139be5c88bf316f646bc5b145759f4615d488c4e5b97de2dec69e8a21211e2d8a727c39d06c9222639688889be32fb46e7c72d17ed36368dc81af10c9355e1878e5a843b0c4410e826e9a571ca45f14d2990ee21823d5c7ab16a1341e3998b3e991f1c9c6474cff90e6262265dc727289131be6378c96996b1c9c5f64c9797c2323e3998ba298df1c9c39f8ba4959f2eac3948bf095071ca45f34a4d8e662eb2523c31104de0b044074a2f8e4e2fa2510ca5b15ca2e445458bf2940f2d241ff8bf2935712dc97084ba93431cb45f6498997de22263998ba890e71cb441ac74517491fb669e873309611f863a485fc8f6745cc41847b1a3f2342c4e587b1241a37f464b94368f6330045fd8f8d17d11eae5c1923b17311e560e78dce8f272fe45f3877918091d0e32685550ca201c442046d7838a2c32367c47710c9192e1c18afa8c631ab43578859210e4be22a0c6ad0d5e0072278c019003a010a250d1b3205a2682203d22b08f62b8c82b43c18ee646521dfcb7f1d122d9a131c263270d0eee04b82bc873f2e642238b6a860b2eec8f285e6857f192c26942bda0760fc210cc219238d0a265da8b61119a2c3213dc28d0f2a1db2131c0711cdd084e9a98b6a83c31d649cf884c830f007400d831681172d1c18d8b60809700cc045839f10e21a6481c804b1f0e11cc23a881f104620840859383289234f40f0873d1fc9042e0458823103e) (ReplayFast.packedGroup 6 0x1d765fd8bf316d62e0c376832320a60dd4393875c8a7f315406d90cb0a7e199c23080f11a522f62865c46101e22fcc3968d291801431e5b38375169942ee3738fc386ea3f0a6a6c8c3117e227c6a680f704b93fc60aa83de81b7036c7d4cc552421036e62a93031f52315460580db1fe24bfc393882923a13fc64188667171a0e1c5a24c7d972234f46d184791c9e2c3a06dc5c11f52036c62a89f3217631f27d4cc55177e2f745cc8bf31f521c9c73b875d8eba2fa27d4cc55177e036c2e08c7d10524a8a06dc0db068e315406480f10e4211c443088950fae41746ec40db98aa036ca23930325fe236c9a986672195236e5c18bfb1732431c5b540db98aa4c0c62a82131816315429f92dd04c64c041bd80db0cce2f5c4148ff081b70dec82289f1189e0f2c078864117f62fcc8698fa9087231dc62581e501b608ec717875d90522d4206dc37b208a27c422c8a3915e62f7437685c10cfe31c44f98cd11a4627f445a8c4f139630cc06d891d12ea3c942ef9077056243bc414875d16a21c6471740db86f641144fe88b502fe27c422c85c10cfe31c461988db01b543be4b982a30921036e82289f319a2348c4f884590b82414c08f832506363c0c06d50d3819203c482e9068a1631c9c5b04fa98fae219229fcc550a7d3d765298add17ba2ddc5af8a8b1719315606480f118aa21b44128f5d18222174430846b190a41d27aec86d0451315641d80f11f5231545f88f5d21a62ffa62acfa9019203c49d490b121de31545dd8a65190a53da877cb9514ca3214a5350b197ee2994642847923de46a400c89e298ab4ea47d480f118aa32149194c5598aa1bb407880c90b8243b487d9119104e43bc5328479226642c473b51199ed2459a87dcbd914da11e453250ed8e4211c4856ca650fc5315606480f117aa2fbc5c890ad0b82209c8778c551ced3ea606480f11f520a449d48bff21d321a480d943ea1b7209c5a750d38e4a4582860c7e320ae3e9a7d4d0db21d23ea486990c116c5434e86990c1a1821bb441390c920a5434e2e08b91104e0dec62a9044a1972f545bb8b8d218f1bb4191837b20a543064138c169f5303c406493a9215a1c9c919882514ca32147d450b98e460d5427e8e80a15b2fbc434901b190a34f2638c4ff18e142865ea86ed0d59419e3968b909fe32f545af8b450dda3f0e18d90529ed311e48f791a92439393e0828e4e9473010401e8a3915293d4e19491b69a9b232c44c80f7145531c633d8fde8d5b2ecc5bb8b5f0b825142064c04b01921ab490842ed80423d4a064cc710d5a0bb43ee8d4d2606387438f80c91bbb185c61d47bd86461482064c2ed1a9a1f7463886ad01e21b3c96b93031c3a1c7c97f8ddd13e6342c07887bd0d5a0bb43ee8d4d25ae31c49818e1d25fe0b8c04b809b1ed228bca19877327aa493c4078ff11f86032428e4f69a13a4bfa1e2c94d0a410bb635687bd18e2026c07893031f9e35343ec92d70d9e419c72d87bd0d5a03c463893031a9a4b5c3ec86cf1c3a10e483382e305da27c462792ed078a4d4c6a687bd01e21f6463886ad2606387417192d70d9e10e497689f305da419c4f88c4f078a253419190b90a430fe47b443c581362dac5cc8eef06460dec1ab80e9198a17dc0fb850d0a4218bc136826904420f12833c0f101363f3c97f8ddd25fe27cc6859435145d40e604d87432072024a7fec73516613fc66eb8092997730441c38cba981f303c6084fcf8bfe4cfc93785f70a0e1d0a7a9c507228d31c635692110bc21ab460580f10c821ef46a687d925ae1b3c97f8c710cce379272dc8311052305a6f2c5c116ee2d7c5c68323184210ec4f989e528aa2f5a638c5c10bc20b1c5798a6b156a2f745c18b6b17320c8c1bd843b208a27cc4f889fd129a313c22c88b51bea0d5c33f817f047203dc7818c710cf60f5e46588c50cca23d445f8fb507ad3776393883116c20dec5c747bd81e211cc3de8d4d8d5a446a65dc8291699303e414940e8f7b1f64432467f8cfe419a356c0f107ee48ca354cbf717de1bb404b809b13e627c4a37947b0d9e11dc81685418a0603241b5450386c652341b543f78fb2320a1ebc3f709220a7c1eb41f789a21932078c04b0d5e1ab4078801b0a8200640fb89eb20d107de07886ad0d5e34f40fb8de485173efc66c8faa83ef1ab43578825197503c602580f0838f00f46ee40f183ee03c40e384030d520a44281866701e21aa40fb828b08060a440e387dd079a22b2281c7dd079a30a20e3c0f108061aa414881f7038e2edc3968bbb0f7a0afa0e3c0f108061aa414881f7051611a42438c0b0fba0b1c33985c11a9a43ec43b830d0f7a38ec4068813031216741b68c0f13e227ec22c89ad1fbe140c7f88667038d365e5bf8d7d8e5a2dea6a6c0f108061aa414881f717aa1cb43938bd90f7a2f4a318c5c113e627c44ca84590de23f7c6a68502851721b44f041f783ee4b7435481f726061aa460581f70d5a1abc0788403052218c497f828b10621ccc39a83871f9e3a3c59f428b8ce61aa4078840318160a440fb86ad0d5e18c414592ff25da17044f88ffd08b2140c07487270e6a35f4333834717d242b441490a116a135f67f28b2885174c0c96e92ed25fe31c402084ff09fa0a2c4188735182e3f3c747428b93e627c44fd8cd1189e26b469192c3051531c66be88311b46)) (q (ReplayFast.packedGroup 6 0x21d443c886b018611cc45687771c3a0bbc1728b63227e2e441bd8b49204e102418d90491412281458789330c3636d43a38ba504024134596426181921a6466294850be9030e064886b10f221d413080c305360d14251c011169d0d164568345056626821a2c0c90d322eec5bf8b95169a18143548d0285671ddc3968bb70c0a05fa14dc0c90d321b3c1778477012e1502061c0c90d32098436782ef05d611dc435887910ea025c63b8c531b660dac1f8850307e60db4074814902be487c21b829d1aa622b48b686050b82411483f89f313fa01046688d0b1a023cc481380c309fa373c685816313ca19bc575831f1f390986064886b10f221d41308bf9177a2da45f88c0517fe2e5c2e086ed0eee0a6c5c083231ec6401214dc26117e22fe4064887517fe1edc4358c050eee1bb434c81631416273c9bc4261819221ac43c887504c20a468b68605115a288489e8605185e27cc6688d0105222ba45fb8b7d15162e4a148cc2f13e61bb4396820484c3032443a916d019221ac43c88750c0a30444148c17106227cc685826116722dac5b28b5726422d9a130c0c910ea21e43028c111052305c41889f31a1605a48138dcf0c0a305c41889f31a16409c2e089e502720c6c7c14169819221ac43a88ac810b170430290530dde1bc46a680851b8904e60648699027228120b1c0c90d3238f409cc3f31af504460e7942e81e31abc6f440db8fb250ea064c04b019103564bd85ea819303545ed90b7019203c4412853e819303540888b8117b6036c07880c91912387442e843910da2e5c33f8139198a042458a833721b504e66428bff02632fc428492028193035406d80c901e23e9c8918290822303545ed80c901e2044485b872120b23224876411181aa484406a80db019203c4874882517ce2ffc088905d0e7614645d5411197fe4164860873b0a122eaa06ac0db019203c40b185d101aa322470e8131230639ac09c8111198a4d748c9810906c2150c2c3854d27ae348c0b481ff05360acc10cc7a1101d05a638782171e8104e606a80f101b6058c6448e1d0262119c2e891831cd610e404c80c9212a2abc66285f526ba464c084835f0bfe161c69185270ca201540a491ed148205a4784880f04c20d1483d89f31a162534a1a87aa8263058c62680f101b604c466285f5027218bc862413981e2036c0b180d51912217433f887702624d742a685430bea331409c8e1d094e128c691813702064f5c6a2821704dd04e607880db02c60354644885d14ee19fa06ac16301e20354644872081ab04c406d8163013203c42e880d508c231dc8a38e1d0fae222497f40d581b603c406a81310bea17fc66280e90ba2058c09c8e1d10c21f5c44a4139887220a43848c17106227c46279407042504c60b1811181e22aba06ac163189a036c0788ed30bea33142e8909502c60264064882b187a33bc00f8111027204c4a548f75068a035410c4ed38ba2058c06d85091f5133be0788c770129174641285d098ab527c5be467f991248ac70e45d182c603c46428c108a3331dc8a3416381e2036c064818719de036c07880c9030e058c33f8c5508d638747698d230a0e17443288f0b009206b40ac854b0eca17dc03a851904361c42769c7fb1da53b8630f8617161519fe06d816301e203240c38c5508d619fa691c63f2961315606d80f10192061c0b18c552246348a62ac82501e214fc0b147fb820e40fa292c3b304cd058e07880c901b6061c8918e1d10c21f8c3fd8ee102c6043c66291230ba24a6c785871109a252dc292416381b603c406481871dc2043c662912318aa3ea4283865102c601248d28eaa9f53323c97f4ee181b603c406481871dc233be8618cee9dc303c406d80c9030e448c62a88611c3a1f8c43b8ee11f9e1fec1318fa90a0e1d0c32885f702c6146431780490e221ecc414821713e6432477787f70cce47227d4d2ff0e664da20c3c019030d3b8606d80c901e231dc82e818698ab036c06480f1052342b470e40db9f52036c148417fa81e3fb206dc0f101b639ac0bf4a7790ee30420bfcc5501b603c40bf8a7708ce0f5c88d4de582aa07a41ef4a7781e2032406d817f18aa348c23c8a7682ff032406d8c5502fe3794837846b1dc141be06d8c5502fe379407883d71f13199c6144f5d9f4641ba6f2c0f128da0f5c92092fe82ff036c62a8fa91816190498192ff02fe199c6f2417f97ba2e645c18b6b06f605fa6f2cf5d1bca1f445ec4d2390ca3e24430467f98220f5e43b92ca82ff170441889f313e227f4668894d189e116445a8d23042628e4638867f064610ec6fa93c702fe0d5c11d83d6a0db51544f94c7f97222deca078b4918fe20c27c8c01b1f213ea606d80c91f5231347765059989a3e9c23a905920ad06fe1a384710c7606fc6ec4fa981b631347d4847518aa032453b4fa981e231dc06d81bf019241b431d8865003a006c3e8909098ab209407880db0a7f517c60840db9f52036c06480f10a7e119c68b886510ee32243f1453f98aa14fc98146ad8e6a2c9229fc53f18aa036c60580c922361d74356934f214220c4855873326a620a41c0837506da3a2c9cb8afd062a432e819903503f20932850c9f30cce4282694c829140d1ab676092ff1a521ab44f94d2990ee20c41b68eab062a1c9c6478b611a320e04a248b0d08d64eea356c6670d59) (ReplayFast.packedGroup 6 0x2dc06180c90d3205a47259123030d05a60b482bb016e030c1828bb9040a2df407883c5040a4c2406443c596ca0c8c3028ae91552297c5c994930876308415a89f313e2342c4a68c4f08b23f34336808517d90c1606180c9060a0f1415d80c3016e0c1406486990a7e21743f188610eba4c248998adf003634f4564832309e21bb4829873506da33ac7d5475d93ee2dbc5c88b5703520c8c376905322e6344c357c733170d14fe0648699291203c44fb43c593fe4c245c44305857602dc06180c90d320c14078907510b90d46064869907890c16064869910c2121c79981f6857702dc06180c90d32406c2a082bb1c9621740c38c9124e6164c662862b1b590aee15d80b70186406c10293831be10aee18280c3016e0aec064869906a24e0c1148b9486a302dc0648699060a030c80d822913ed0c160618169016e0aec06486990a82406c35f88470c8214fc2b9938317762d9c3028c2113e627e44f889c3189e11645758aad14c62eec8f28bef16ce18144f286ed06f61abc74084fd060a41fc4d380f9069e0f4c3e283508a7f032469e89ff1bb2007400c801b0a7e1bb42e0860506f626944ab80391842414c4f986af1d0213f483f80f313a61ccc8f084b08d5f19bc3498a05081619b446146938efe1e0446143518c0a170474090b909fa0d4483f45d181921a649bc42bba0360aec736454188e221821afd04522d50aee0648699056721740648699191102de05b80c3056607dc064887910ea1a646c68187191219fc70e88370a82189c02b92fd0b1e33141af8361057635122a0c0c90d3251d4a5842b3816e032434c80c303ee05940c38167053609842c792fc8537032434c829a816f032443a80b71be1081600e80190036278a05bc0c910ea45b4064887910ea30940b480b7019221d406182b31976032443a860516fe0fe48f28a63155a2bac43c86bf108e19048228a0513e627c43bf878108b219bc45f88b3040a15042b9830517de1bb44f284fd1ea515060648699223108164a68b7f16ce081495f83230eaa0f62159c0b7019221e443a8169107644fc15940b7819221d46f880c910ea02dc302916c816f032443a916d019221e443a8c25019221d42e88cbb019221d42e88bef0dda298c5568aeb0d7e05a42a085730b8202640618699108e1904418905313e627c466889cb08b219bc9258c4b0d5e07945b3866d0e421c9c3da875d0f02230c45f896911660c1427c84fd016d0c16182907f03421a4a3aeca0521520fcc1388c528d5f032443a8bef0dda414c18d86a9a27e2d322e8c0c910ea450c0b48777140a1024064887522811506064887501861a643f190570a7f006400e8f908a4318145dc41698186032434c81690a42392c42e91231912061a290c0c302d2148429f854101e240f445645418eba2efa29fc0c302d21484456901b207914861fb80c301921a64a4b9019104a4ab2244c6350db10fde06486992216218214dc7210b264bf2118c91f12ee4fb20b1c3f51e724f3209cc0c90d324aa417888608187032434c80c305360a440b1813904622fe45de8bf100222da45c085c10dda2d3c1918903124a280c4a783f717fe1f6496b8863172e10e429043f78eee1cc471e900516660fcc5cb8309075a11a425a429b88ee2182148d25d1c9508c60b1813901921a64061829b05222fdc5dc87d925ae181443194931bfa0b8c118429181921a64061816302720a6c1fb829108d24b5c4318b7f16ce2eec17282ef0d523044822873506ea2cc46668b4c852320ec14887d910c60b8c40688130ee616e424485198c3618145ce448989122e245ad8b7306f6129e1fc8a048913129c4f984891a162d5c8028b54894f396c64744898b8227cc4f2832329010fde5db8b7b17de2d8c30287d925ae218c5c882e306f60fe4118c23110190a6e06180c90d32058c41d81390fd20a44234886082c7032434c80c30272058c6028bf3053622b43ec92d7284e236c5df429b813650e4367416381921a641fb94968273030c064869908e62182061c0c90d3221d443c886b02722fe46028bff172e1ddc0618b81200a282c4e78bf126e62aea061c0c3019221ac09c8c0510ea2ffc5fc877708e6058c70e8bf114161ed437689cf0eb214bc97e41f781921a64328413981860324435887910ea026c34c829b106e11dc36787b505de42fc09c90390c9a07dc2978de1198a19444209099115a12245bf8b95162630441fc882924c22d32244c8ad01921a642fa914513e6342c3fb89cb0f6220a438890270402522c62a41398536030c06486990d9e0bbc175883710d621e443a8c531b660fcc1b688ad094e2bac5fb8b9514c62c4c6d1861f027227cc60887790efe1e043fb866f1052230c5a683c912121222253c0c910ea21ac061829b0d3211dc36782ef1b660db445690bf106e129c4d04489a092035c2444503863e08441a044a78eee04e42ff919b24de141c39687470092304467d8b2c8537030c064886b10f221d414d88ad068a129c4d0434581922dfc5ca8b6706460dec1a2893d13e6360c61080e90bfe33f21a2cb7f257e25341a244a78eee1cb406486991ece39ba1a2c0c90d322dfc5ca87bd16cd0a6e06488751be2032443a887910d6030c456829b17de2d9c608873511122cc44148b9508e638741728b4d08120c6c8248b1300a63c1214dc72d0192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d40e780e105660aea17dc215133a006a15dc0531052417a159c023003a3a546728565281504be35b80850d7503861dc80e103aa3972062c5c30b822ec2022c04500a6031404c8107105204bc0119062825f01141dc80c5039e39740828053022b0d0c67240c5808a0ee402980c506a220a44118115215e142428282bb003e0404126840304d9045602283510772014c184903504da085412382b30206141c2f98316818b01141dc805301be038409783f7018a0bec29485050a0e42bc08a83091c3d0fde01182151052338c00d82bb0a12417a17dc0c509c6109c03a830f07ed04d62d38526808b20a431c8c11026a0ee40298315206640d40fc83f7084e08541108639080e01142718c1100a616d417d8526880f088431c83b900a6040460885b505f6085411085270ade304418a880f203e09b2201c31518210fde1bc826d09660d8412643798136025c184826d15c612ca1a8c3b900a63974295852903aa15ac182c427195201d217dc3b900a60bec08185090a0e041c0228ce9215d0bee1dc805305f609b481a81f9056637fc0808247215e141415d42b3849a026c04b82b285f7208c18a913e8577011408a82b9842a091413542b38a1e008408a42618bee041c0c341f78e5a301a0dfc4df0bbd064e49f817a82d32e046c48b4e8273472c5fa4137832a064c1ab411d9052128a078c6051711032650b8d052089030e50b837b20e502de0e0811d1ae1021602580c90d3202dc04280c30fb615440df885d10ea4d7409b40c3810a030c0648699016e0acc42e88610fba1f447d38475026d030e04280c9018621d405b80f107ee04da078c085019221ac60280c3170221e45cb80b716d210ec19180f11f4e04e4130835101d2041c49e8d8302c70de458a4139819221d404280c3026f004417d40f1810a032443580c317022da41918879172e10ec602887517fe02dc34c80970fba21941a88ae305c624f44ad8a51166603c413080e91b060db41bc8407162a014c09b94b081e32da45c08b97177a00446938b4f162a14941108c108187021405b84031dd9021605b80c90d32058c84580b702c605a40648699010a50a406486991e424c242784085816e058c0b480c3010a04e2061c0c90d32423c078885d0fa213c2042c0c90d32030c159942915d62ab45318b9517762fbc5bf8b67257e1814191837b010a30ba09cc0c90d3202dc0b1813902d250a460040c381921a64a1480c282d302dc0b18641019205a409c82b305720aec0fb89e1261239b215dd08f0a7d0ace06486991c960a440c381b3035e0aca15cc13902d2121c32081f7211e03c473642b399fa331432a86271fb905a63f480c28273032434c945f0272218488584f101921a6409c8861221639b20b1c0b7019221d443c886b02c615440df935d02d22dfc6008b9517760acc5048d05197641120b4c0b702c61544064935d10f205a483342b3a00a1dcc734429b8b5a389a0b4c72d016e058c0df82bb16f62edc14d831d02d22d2214dc0b702c606fc5bd80c910f21f6c31d843910ea303c8369044837f15443ed80c90d32326436186550572504a0b1c0c910d621e443a80b70d320a6c0df82b307ee0c145dd8b7f18022fbc5ca8f6909e215d40b1831d0d5115d61c38393169a393c589416387f218145318aad15d64114502905313e61b9437786f10fee2f94414866d169a0ce4157816289e30074a624305816e0a6c1fb80c910f20c1483343f781921a641598261021e061a182c0c9016e0a6c0df88791afa0aec3968304851742bc56f828a878b20a4561434582aa4b42182c0c90d320acc35f8d3d176e1704302834513e60c14685831d200a2d243c18e70868b411463e940e860b063c5728a5b07f227cc4fe8d0b132a22d48028fa30cda19bc3c18c5d11862f8447c890910522d2463f940f204607b410881c9049e367215dc0c910d63b7a159c7dd0d9d06fe0648699080606fa14dc0c910d621e443a80b701860a6c5bf8c0115d62ab45318bef16ce2e5495f832306f60d145dd9045010b27cc4f882b51a16253462784591f9a19b4042429b983e032443c90670c82032443a887910d6030c0fb826101d20dec76f829b064610ec6c1835112790a6e0648875018635f2130c0c90d3233f466286271bae14320fbc74f1dbe307c83381f7064635f20fbc37b06be27f445a89f1189e27cc4a68d7d07f210ec2ba8df51b060ad41ec83db03de02ec64f413193e64112061c40321e21dc400e8f94816f02dc061813117fe4e0c15941318186032434c87e92929030e15980b717f2032443a887910d62ffc5cb8c050eee030c098829b170240145f88a0b139e51dc97e4131818607dc05b80c910ea2ffc43c82b301321a6433f816702620982061c0b7019221d45ff8bf124ae02dc064887517fe2fc40618011169e1c948ad40c3816e2fe415980c910ea2ffc4358c0517e21ddc3db82bb16d2030c50589cf214e09c43978bab0d3231dc3928be7187e0914a4340c3816e03244358c0517f221d45ff877710f22e5c159809901864c848028b4f17020e6c92590f918950aee05b8bf9019221d45ff886b180a2ef45f882bb06360bee89f8b4e85771edc37685c10eee24944e685d082df06440b782fa856702dc0618fa707ee030c05b8fa701921a6443a8d8d03ed05a639c8e70816f032434c80b70566) (q (ReplayFast.packedGroup 6 0x3efa0fdc02513ce006c00e8019004e27dc18b89b11bb2110c2228d3d004a279c6ec801d00360064034802713ee02b47d38387010a2b6c2e487b1134a255c01c883113e627c44ca8c4f08b21bbc37886851866226c07b81fa862f009c21c90af15be0daca474285912e34f210ec02513ce02148064025804e27dc00e801b003242bc56f821d004908862b188bf055e36c20c3c5c90d0e054c2f384c70a79009600d801d0032010c971801d0036006401c8957134a02b47d3802713ee0884682802520d20814423824f030e0a2c2414205870e05ea0c3c0ad1f4e009c4fb802520d2010c69e87cd044227c466383ed109e27f445a8c4f13e6253468581870f62007400d8019134a255c01c83e315920dec10289b106460fe4330876109260f6c3f8832502dd08160568fa7004e27dc1108d05003a006c00c89a512ae00e4012906907c62b241bd817b1f7e27c4663884f0ce60a14102841d062e29a436189ae864b11646278c7501e6206c19383251e0617aa18bc221062e27c21f1c02520d20884682802713ee007400d8019134a255c01c90af15be0da41b6839b02f63efa142c22113e2331c926802713ee007400d8019215e2b7c10e4025a15e007400d8adf00320fdc4f78cc10036006400e8285004a08844f88cc7209e34f2142c3f7044227c466390af003a006c56f8019050a37340c38a6d044227f445a89f1198e02b47d3802713ee34f470382050f22209c7df838707c50fde11089f1189e331c01389f7088e34f44138fbf190e38ba1f1c881108a20341f98cce844302b47d387b10441061e0568fa70f6208844f88cc7004e27dc0c3801d003600648578adf133e213c142ccc113dd087621c844706d627ba021c0ad1f4e1ec46658220804f007400d8019004e20a41d6804315be33ac7c54027815a3e9c3d58fbf015a3e9c3d8883113e627c43fb8cc7004e2b2410e828507e631e2142cfbf043a0a143678a6d0fda279c0568fa70f6220c44f88cc71096061e339867d030e27fa142c7ed13ce0a143b88204850b1b3c53680ad1f4e1fb44f387b1106227c46278cc7004e2b2418d8e49003a006400d886d050a26c44f989af21061fdc4d2804312ae00e456f88b308720fdc278831507c634f483487cb04d219ac46582010672103c45f855722ad0fde3f683f713cd22ce0568fa70f6220c44f88c4f18ea0c5e4ff8cc7109e19cc0c34285815a3e9c3d8883113e2313c18d9083198e27cc4a687f7003a006c00c89a50072311c765844f1ade3a2472483ed186622c448e8d3d1f6a381c11c83e11c160a8c14240278d9e29b43f689e7003a006c00c8317004d087600d801d003222cc4f689d30772010c56f882504390c5e21c83169167006c00e80190d9e27aa436c6cf13391fb6367875d934229b2024c0ad1f4e006c00e80190092010c3138d3d1dce4242387c0ad0eb91b3e0568fa70fda006c00e80190092010c56f86cf062a22342dc82690a4e2054387886c8d9f34f400e801b0032009405686ce90db15bc27747c392f617a23dec84d1d9a40c231cc31d22dd144e51e86871d9d02b600c801b003a02b44368d3c815b144c46d8ac913fe006c00e80190092010c3de84b1111622cc4fb8a6d0f8618e44e980ad13ce2686042865715b51f0e00d801d0032012402187bd0f8612c2289c7bd0962006c00e80190092010c4d040ad81e602b428949a78cba41a24d0c62d0f8522ce56f801d003600640218ced1165267632b8a6c92d3170c48148db98e60ea4459c04b15b6006c00e80190092010c32b8a6d1bc6222e3198ee68f8b111c1b7831b04c51ec62ff801b003a006402480431a7a1f147d387330e5a1ec2436c0250e4a26d23e2c7bd096217fc00d801d0032012402187c39042417a3decd3d0e5226d23d8c4f1096214ac2dc861714d9088600e801b0032010c56f883106da1eac4fb8391070e34f44d98fbf0e4e09ac11094488f570db400e801b0032010c56f8d3d0e5a1cd42788ceb13651e863cd912a8ee31f0469e45cb8b961bcc4ca475d9a7a1b3e3968fa6862f007400d8019109e0904339831713fd0fde3dd8d3c820718bc02983b3020e040c1fb80488d770dec7a546b7a2923a0a354c409070a187c50242538c0e094a34ccee31d0a1b6233fc5970a5514de29b87c30eb118ee4458a448ba32b640428af68b7f17045d945a78cfa09046558fde8aeb3d4404280c48ad7347c98292988acb39fc5b5453f986a3022294cbc5179e1de45e44525952e2ec2287c5b70249138e5ae84471715107e9828e8887cf107c1f344a38d4218a42fb44079d263a941f5440397362d4c5b680a918110d46704929910990d0e7de8ed685f73c041b383650d421a7457142bb9fde1bcc3c642b3930a0c7c3c686f51329098e2048d8a844f06d4097421d84da09ac1878226826b13942934045904e0112070c4e3003a141409a4045808a18d431c882901c1045615f8bb681c3098c90840478772432a022c0450772014c0a18d1501c238d406f81cf0566011c17d82bb022a3b8c29485bf0ad6087403a4115808a38d402983b90286037c02381cf05f6012400e8e9502290aee2fd850726b5011e1968307008a014c1dc814301be44fc1dc8053062a16bc13690350a5607e428280468567014c74280451c6a073c02983b90286037c68a812f05f64e9c02983b9008a) (ReplayFast.packedGroup 6 0x331c4f987f7088e0c6c7f0904709260a9c0e08f549a3f35a40af86509a3717043028cd29a2b19b420489fd116a27cc3fb8d051946232c43e88f704420722681c63526011aa61c686a91c4a29da679c1db0c6a1b6a657c627195d33be0ea8f6c99db20843948be485f7042417d4ceb9fae285a674c65d1795042e674810b179533a632e90008327064c7174ce59b6611c4438886110be1a94351902c99b30c6c10589031b0d318e6a48b6695ff2f546318bde876f0edc57f8b39070a2d5a667cb3d088e2d4a0fdc1fb16b1333623a801c998b1a7c42e45a18636111c2d0464b998a2c0c3258afc998b33141c483851641331659e838f1635330635891149977467c5c54ca98e5e2e7a1dbc3b729ba2cf264fc6791c41325632b8bd499230c744b14ac988762b22644c5c3164d321e5da8b7316822e245928639176d094e59e8b2117122dbc18e825298ff026404b87e69893406445980db05212ca65c5844116e92a8e5348b40945b032c04848b3945a30bc53246b590be06dc42e428b968e2de418e828a8b372e1418e8b528ab3113c914454f83b6223425e4513812e15621e6c0db187d088e1868469097504064598b1b071a2bec7468e8b06da3f641118b2702022c7c13984671f42119c59485e10cb22cd41e68dc08203088c59388b316523a34745845b020227fc32c8b3482030db47458b1b071a2bec746845b020222cc5948edd164a182c1118b27165a166c2a7829503fa144a2a7ce8d1d16116c1118fd911662c6c1c68afb06da153c995459b85ce0a4c289c3691b662cbc0748b370f82144a2a7cb2d16522c9c76e8b250c16092c1b48db301d2041459b86b50e66007459185af0a0a144c3da87c10b36153c5974101803e0404551422391662c6c1c68afb1d1a3a2c1b6808504e62c7c22d8223003e04046248aa395460da2111c8b3010a3a2c7468273163e116c1b68fd918fe46641f4815f0446321c5968eab0e661c4459184e506c638ac0484c878f5a3aea63fc8b3165202147468273163e106c3338b3498fb30d442f48b396363a341b68e8b071a22cc4468fd895470b9c12548b39fb22bec0ed8c73163622cc63e801d08ca041425b836918fe18d4551813d0316039400f824a98ff076c788918098fb2cd40ed85b10dbe1a5c63bc65d164d22ce0ed8c7318ee00742d886e30dbe18ac33986a30b221664a5a8b3718fa12dc459841b0f462c7c3b5831d165e3b245964c7d8ce610e422d8c7d109e2c7c3ce8791142e0c745959013165d31f6422849b267531de0ed8465116616dc87a86de98e70c348de4c3f9a2e4c2461f43cd879a1f5c113836498ab076c626c6350dc5312e4428844987f1a8c00e4c3d96823a4433e808516a504be0db812e985f1a8c6174c358b3204ba617c6a50039035606a8962982f0e9c8d14c0f8fa61f5400e4b71a19a3c2a56dc1a9034e0daa54bca97171637445ae4ac986463b6c7444abb980e2abe3938bf495371db42c9876e951706dc00e4a77881236c2536c3a1114129462368dd2948b11d4239801c8d671acc00e4a4196ce2fbc5fb831b204128863948d5093ff106c1f449ef86363252203ce31080d27b614a83ee93d734e43c78e990ed61db400e8c771b41279e3e684511099278e446943093a71bbc77c49b588d611a402446478eee191c55d449d893a461a4d9c61f162526c6770928c935f466c58a861d17551ee622f801c812b2a6c928883081271ee45ff409181220254049801c934f056432949a5a2ca117c25c49a183b618d471a499d8cba2f324abc6df0dba16e431e48db92264e3c61948b3910a10b425b486d96f62e445b18d27161d1fb625b84bb1cb24b823d5c5b91bd51dc68268ffe8ebb008c039856f22711c3e66f8ab28d0b0e7476e466190ea1a7c431453d971e1c9c5c844b193ca2e42081c5070205120e3998b9083c72e6c0428b8a8357014c78081091b4a06ac0f1443d807a00fc5628a84883b212c16d884e87ef0ee468d43e3a61221c44f08327803a1a8c845432596da29245ad43178c2620c2148c47900390a2e2ba8903125e0a2c5c4825316410a2e1fa843d1d350a165c58fe9164d094e1968b8f0416170468e949c843b48ac42f859910c107ee39d8b60815b2dc45ce8b0504a62d62021c6791fa100e634f8290804b1e04207883e803b012469e4019815a3e9c4f98fbf0cde00947d5838b13e2331c4a687f7003a006c00c89a5007226c4a31804d1f825044021406999e609ca024c0251f5602b439a8fa6804b00944f3801b003a00640428adb0cba27b418b80ad1f4e1ec401389f7043a0dec41889fd116a27c462789f30fee334401289e7010a2b6c32b8a6d0cbe196c2e181fb049e007400d8019134a255c01c80691c5e501c15388c312120a1419e85df03ce084426f84dd01ee12c402489fe850b00944f3808515b6197c00e801b0032255c4d2865b03f6009c4fb80ad1f4e08741bd87b1106227cc3fb89fd116a01a41538c5d125223e44f88c4f280e195c12780d7283e125c71b870f0605087601289e7010a2b6c2e180ad1f4e07ec01389f7049e1ec400e801b003200e48578adf13de37644d8828b19b20e1c03483f5106227cc4fe87f7132a22d4a48833b054e034c14241fb804a279c0428adb134e00944f381fb13fe10e48ba875c83f7007400d8019043a27b40fd8317904e))) (q (q (ReplayFast.packedGroup 6 0x420200ccd3d170218142e0801912aa2dea00cc19f170630fc2438acb151204843378018833f34f45c08c3f033e1a3c05c8d1f06da063c21c8b8319de2d5459d94170716076c58f865d0fda46fc3678b750d2e194200cc4391a7a2e0461f8cef083a0b3416982db0ce61a1c5ba801906da0694414941703b61fb432841a598e22e0200ccd3d170210743438b750ce60b1c6388d3d17022e0c336904513f2277c4f98d0b19de1afc51f8acb10522cec0d28b7f1dd2019c4c086f70ee61ddc5be94c3108e194496f8867254e006237bc7f90e8a168a0d2cb5510522cec37c8d3d17022e0c336904513e6272c2e08c3f0bc233bc51f8acb15121fa46b788c300ce275c32686510a5e1bdc3af8b7d1a7200640d28dff12ad1bde4e587f7107a0acc3c6876310321bcc37b833a9adf2cec4f98d0b053a00945be8d3916e200626a9c66f0cda22fc2d28f45109930fe61f8b7a9a4734a459d88251aa530fe69e8b8116de30fc6918d29167633bc35f8c271aa741144f88cc713e6342c68286050b822e1451f8acb15122e0c1028c430cde25546a484491a29348e1c38d229a93112c7024d458f7e11244264c3f9a7a2e046cb8cef16aa036c617886110ba11e43eb9132874b21c41d28c3f08ce50ec17783629a7b207c5c1865d00962dd2694c8292139348e59d8d1f905231c2677d2eb199f2e0c40f8f4c98e32a4c5bc4c2d874e18bc0d54a938e4e2dea53bc32101a60cf24e3cc2f10c1250e6ad90032725192e499900e8c6318ac78042d98c0a18c215dcf3905b10a2e325828a84a7192c129419386de064a002c005057509de2f082768b4f18042d3441f868e107a48cc81f27c114de1c28a7687771bb429b42df8c0231c20b3c2e505bd056e0b083ba8123056c048416182c20242086c10d0121037606e809081bf037c04840e582ce0242058c0b10121008601080e482d700840b5401f803e05aa089c01f02251d2e3a58ba4916f2c2432e8b1686331cb418c48578e5a2c4a3e1c21704cd1e5e0dd86da8ecf1cb47fe47658b5a1424291470b90f2423c61f45e980a630b22d0d089176d147e0628bcf16d649c458b8bbf128603cc30386870f850e7e1cf8c08877f333c59c43538b862e2a193c157263509de82d92c70bd235740798b0483ef423c23c832682ff21c4430885f0fba30ba08ec447171102de5ea8fa5161d01665498af10121006e00d8821010a1e5c3c780b71ad21dcc0fb805918022ffc5f78b7f17764794302882925e62d346ad8387071a0c745048b95162622ac49281d90e2a22242f5863501d238d202cc01b104202dc08e81f706da006c3cb878f016e35a43b9872d16f62fcc5db85c10c0a1d143a38ba5165a20a460e817f1ab60e340ec8a09161e261c45586351c6a397407480cd0bd6177c27984d500b107de00d8821010a1e5c3c780b71ad205b43b981f7007e09dc1a9916b17790d4e3b9878f0f2e35a40b68085016e208400d81f7007e09dc37c8767229a41144f98cd11a0227c46638d0b0c0a170401f8cd30e5a2dec5f98ae51ff619b47d18f071d7a381213bca6315d630046018bff17de2dfc5dd91e5208a18144aa89f1140a331c20089e70cda0d4c45f41f790421e5c3c780b70ee607dc6008bff04ee20fc4148f8c86a73af470288ca803735a497e8695003619442a9815d82ba024213bc08518062824501893f1a0a331c418904513662eec41b9269077e21249d141f7904235a40fb8bf104ee28246829045176e4bf434a801b0ca2154c0ae89c684ef1e5c5f980b70ee634a441f41f7904202dc1a98085104207dc3b987971042147c37c87bb04ee213450a8d0b0e5a168213bc821010a1dcc3cb8641016e1afc28f87bb219e09dc37c843908a611443968ab115de2e5c3858a03198e212c3b287f10bc21d9e008915c8ecb1eec410884b0ce6375c04e8731177a2ccc00d83a115260242385c6f90b43356c8ae451f8e5a301213bc35303ee1cb45b48323089e09da1a9c72d170109de3968fbb180d006e410879b016e02146b487990f2e1e3c97e869525be43343b386510036060442b889104ee1a543288023010a20a420987490c5652c42fa86db0a3e483c1dc91f325e645341a98747163d0d4e1a98ee4882717dc2fe86270a1909de124870b03fd032e2e08605116e411205bc8211a3e19cc4148d6902be02143c780b70d2a1a6c34b801d0526194c2a98765123229446bc8ae304ee300c6038bc1244e104c0488cef0195104e8fe82170e8e2cda13bcd1f016e1a6c34b8d6902be0074329855305261d9448c8ae30f3223948b283f31af2294434a88290f2e1e3c339841318022d446028b6b1732306469180cb012247f4100821704ee1682691cbbf19df03a405c40b7816e3bcc3c78f89016d269e8a68c0288271dcc3b383f107de10e47bf40b790521e5c3c78d1f1ad230045ee8c0515e62ad40428c0916a229ac33986171a46269c5b58375106227cc4f889fb13fa1fdc66389ad116a3f843328413088e101489d90471e4a02dc619441395e629ac1e5816d173233bc156841299df2d445b58375063639d4677833c934f057c4d34d238ce6057c6918b6b134f44dc4d34d238c2e2bcc55a8085181229ac18d83751a4641244188b99162e27cc3fb833b19df033467749a782be294400e846f07e21d9c4d34d23870e3d2c4fe88b513e2) (ReplayFast.packedGroup 6 0x51421d2cbef16ce0e9437283232971094e129887102fe11cc617885d08ea00742c68471087218a431b881f104649621d2d2d51775094e0bf847508e600744388c2f10ba1f5c2c68471087218cc31b862904a62eec5898b67115e208c85a42538c6618a42d0808504a618cc0bf847508e600744388c2f10ba163423884390c6e2c145ac88af10462cfa129c83b0e5e470a0bfc6290c6618dc2ff887102fe2064129885f0f6221848dc8c2f0d460bac348882310c219cc57a88470aea09dc4bd8085074a37cc520865d19511a467bb914e874b20ec04291c284a718cc042825315ea19745cf873b0e5e1a42129c25317de18cc6768ba884a705fc319825317da2e9c4108d2a84a7094c145c085178e207c32e8bf284a7206437688710c5218dc319886711da093c69e88470c5215d431b882310420c1c1d282530c720a2a476c81f0c6618dc02b8871010a23ec4768e29138d23b640f88ec91f70ea4476cc771669219e37688470aea17fc43388232191219e4b1897b155609da40cc6290c661afc5ce8bb7104228823d8c871266e271a3bccccd10c11b5633f87e68d3316e43198815107215968828698820720ec0818d1e8a530bd440841039076040c294453f88963912081c77919fa4c6408189f1198e2b5c4fc89c313e6272c7608ca11ae21c9c5f18ae11d7e1e047038e211b96112c33788bf146610c448d857d275634ca081ceab1b1a33f498c8da310321de47608ca110761c9c5508ae102060e9c1d9856510ce2afc2ea87c4820714fc47d8a9f1b1a185c61f85b90bfe33f498c8da31032014c2968605131a398428384ef00e601c43b988471b12037c43381030286051457686d50c6223b2081cd8d0c0a26342ff8cfd2632368c40c8ec11076042467a856481bf141c28480530bfe040c0a1814501be074410a8ce30f61363667e93191b46206429f88fb153e20ec4188c211d560db41c3856510ce0ae43338c3e8573014c15c85b90c6a398429684cd01be4e6c0a14d8b874e06aa6c4c5ff101620542958c7f0b2e0b943d84d87863e0842636c6a1204914fe41d85110a7e31b43c94833889620ca6c1c0710b6e336a67ec83b1a3e1de43938cfd23a11ace3178053203a369c0e78f011d0a00721a6c34d13291ac635886b29afb223418a8d298b72205267eca9f111a1dcc67e8a9f0b7234a269dc5b11a75347618d8d1d18f135ee43a8ded1af330bc42e4d718f121dfc5f14d6f862e33245244d3b90ee4e02694cc6d11f5348e4068e630fcd1de65f0877917d933f67918eaa8a7f20ec67e45298a7e02142944d1f8f2633f602585298cba14a264bc51118db1cfc64b4c3f987e2f4a519cc6d17c61e2c5194c6d8f021de42dd4c3f8ef22f5a613c6351e21023e347808e931b2ee43bc8bb491f72e9c3bc8ba291ab118c232801c90cf36e45a3481996221de4586475f911a109c25b84b503b20c4c03a4743985e218a0b5c16b035a007a0b5d2f1035a05aa2eed015250230ba2c8c1970395005e69e8b81002e520a1e7c37506361d82166c447040909266648a6880331a2c225884e802f2dec69e8b81002e34a459d401796f634f45c08017184e2e0a00bcb7b1a7a2e0484e8b7b04922dcc67786bf079e1d7c5b78d3d17020cb400b89f1208a505c31a8742802f33bc5bd82490d7e0f3c2c88b730ebe2dbc44691e3170a34f45c0860512aa20ec5658a89198e177400c86730d1e4edc6198735002e2c7c1668b54803311646638d3d17021814427884b0bce006438d8fc28ebf34f45c083871a4517763e6884d08aa0064224888d16dd164669e91a0879f02145ba82dd8b222dec69e8727170109266778b7b0ebe34f45c0862704920f3c84e8b8516de0d1c51f8acb1052209459d8b830bba0b7467a43cf8c4e2dec1e787439a7a2e04396873516fe2c7c44685b9062a20543d681d91e211aa60ed888d07ed0f3e5bd8d3d213a2e02124cb5516f634f45c0909d0c4e09245bd8d3d170220945c1865d16ea500c34a8cfd0a12141c0878743226628ec8bc42cd8b7222341d08315225232fc40a87b51fce0622124c62716f634f45c08b6f059a2dfc1248735163e368c58082fb874e0bea124cb7b1a7a2dbc5c082490d2a2dd41e7909c8a3720ac7098f4e849327cc3fb862716f634f45c090170bea17dc7808507021e2c04086913304921c9c39a8b79163e20a4412821706162cec5c182690a361aa2166cd3d05991d7e69e8b810ebe33bc34f85f50bee42f443a91788ebf189c677459196f20f3e41283ce825f164409746f78366044a367c68d1a751ad60fb817e8bbb2e145aa8a3f15962a245b7856b032510a67108a17115627042f6898d1a650f3e32e8b8285b7076c1d184ba859b35f45c0425d98921f443c88c6d23ea1ad423d41a58b060b3c465419f862a21dc23383cf033e23540d38428833f119c068c3a10969009e18a85b9225220543d289e303b2166479b84b905e2009a00bc5e124be2e045808a3f15962a2400b819f16f1005e30283810cde19b462e904513f624ec4f88c4f13e6342c4dc80b90d1a1a3c33e878b277e2814156801701a2177474f8706802f33441c086050b82177c00b84d9039623dc47d88cb1d0209720cfcb8116020e042f0925f068e181451f8acb151220944148b8316764324418866d23ee02e44f8840f08221a3c3468c4f18ba)) (q (ReplayFast.packedGroup 6 0x45c4617801d0e86163436f414d810a00d41ff8d0b1c7a2f2c5568a630fee32743488d0b1ab6198c0a68692806b13d404286910fee342c1ff831d0fd2356c3b9856303da22243c084b1006a32c419d8f390d26019c4eb82b30fca21fe32e8a988fcb0c742eb80d310fe2652159c7810ac6175c159403590ea0cb41b6838b02020c5469d880d0fb200742358034829b158c348894d07fe0c740a685cf132912c6042810b133907b6042810b133a12c43f28d0b07fe356c2b187e90d2225343fb831d070e35ac4ca8cb106763ce41458e7303da230c73e89e50de61d541ef80b5154a227a258c7e51a160ffc6ad85630ee613d443a80850d22253418e8a43151a2e2c4ca84b1029a2e4c3b682711262513c1ec4931863a253427a88751a16356c3f284b1132a30bc498885e829b1bd43c0814c92631dcc21c939323ea1d545c944b18fa212c45c947e5810a20ec65d83ff010a042c3fb831d133a0e1c3f248fb896a47040c448ed8dca2ed2457cab114ce30da445c88b10bd0e0e1c18bcc911711a46bc488989ea21d404287bd0add0e0e5de838317e121ee18a83a104dd21c63f4886791122f1a0a6c94d1df61d540a645cf8c8a173c0f4929290332f1c3968bca89eb02147de414d829a0f7a1c1c5c913c90d4e157918d04b5042e025810b09ea012c41d803706850a1604181548217012c085865d1f6d042e41d91c302160c7439286e5132a03141a985c317961cac64480332201042e08583830df2121c3fb83ff063a199c807865d00961fdc41d828517861cf445b438382161fa4685894d088223ac0ba8c430ac60c747e686910fee0ffc41d838319620cec46389d50f1a175c025923723850e0e08584870fee0ffc41d831d070620644108e9a90331cf42d0c04b06850e0e1c18f7c8217342c4a6844111d605d4621856327260c747e686910fee0ffc085802b016a231c45f892311de19742eb8155010639444ca410b86760cfc1c1802d03d2042c4638c450b411f7639f8ad08f7b4c2460789e11af11ec62dd807b00f201dc02f805b00ba1c9c783473b95a201ec03c807700be016c02e87331e0d1ad63a28ad08d23197456c869100962bba348c65d15b2199c56e87f707fe0c748248abd0d2217042eb8ad5067620dc1ba8ac68d230c741ff865d20922af46858d5b0ee62b643338add0fee33444ca869101a60cec19f837504021bf45638ae1106e2b5438886051e511a4618e89951a16356c03c807700b6253434888f3123e055472892928d230c744ca8a73144e1a4444f86f115c91a463778ae484b71bf412d4637874e288a314c733175d184639a8b3681cf039c010939b06c9168648582108b0318ac636456f8cba2f222a0c5b309d214b228ac81f1812012c27ac65d17a113c60e989a489d7049428a413b87d211bc236801c824b221c2dc84f5027601cc2b78124827713d42788633110e20e42dc84eb0db204ec0e881d71d0a222c00e84cd19f21eb427744f5910e16e4319883909e214b409d86e289e316e4443863300aa222c29684cd1b0620842774139821649ec09c8af5021649ec09c8037010a2a9c62d86590f6e2f1a23acd491956359a1f1c3ff18f100ce31480331f790bde04d824323f90a2e207887b1a1109de1c182f708921f243de41e38cea19f40f1425399c20d020fdcc2f0ef105fe3f4817f0e4a43ca0bfc72d0e62208459940ad8cc6230a01bc821015a0c1c57a817f185e216c3ee87d905d63b0408182531dd6211c82a8575006e249418e831b1a7a09dc0fd8c6282ff02b40bf887110c20bc4698828b003900de0568037185e1f7476082eb0fb2216c82a8085108e207c1838af50aea47e4129883f1412249418e831b1a7a09dc32e8b5c84a70fcc1ff83e91a7900de056825310e205fc430930905e200da129c0ad02fe21c41f182f104a611d401bc0370039094e27a83071a7a0c7442390550aea207c05683e305e2094c0bf8871010a2bd47608903140632ec36e86d9188a06a42d685b909e113d605683e305e205fc43886b51a9d0f8e438886087570bc493540ad904621c41f18253010a0eac2a0881f060e415457a885f10ba19cc6178469015a13d437291c289eb11a40428d3d108e15d412989251922240c504897b125e13d432e828489eb21c471984f5188a1eac08540ad810a34f41ff88470aea094c0bf887123861b944928995141224f405685a116b6321c68e8581160d02b69ac8b87015a311439e810a8b4334f43728c9112f64cf22a0c87107490eae43883e3075643221f1c85f10ba11cc61743ab84ee34f418e8306874b2174a1d8c2e8517163436c427790e211c4672854110be392c1d586a5185e1a8c175869084a7207c5f480850cba2f120bfc2531a7a211c31485750c6618dc2ff86bf02fe2e745838bb710462d0406b82771042354213bc6e509ba335c648417f903e05fc13b847708f2007461788710c66208488a8085214a470a13bc8210c52094c69e88470aea18cc31b827717462f845b08b0d09f20c8c308898f132e41e44a28d2707c62e3a13bc085103e09dc5ae865d16d509de2ff86290c6e18cc0bf843904a634f41d2828b0e761b9442385750646168413b90788e7724f43948b0516b223341834277926219cc13b43a58c52094c69e88470aea18cc31b83a514fe427a2d0c98f04a634f442386290aea) (ReplayFast.packedGroup 6 0x1104546809f0012002c6f2408382fa25349c988eb03d2191400440819a16042c0088d5b0ac605f4157802d050a1a444a6831d15622e5c220939311d607a40ba88c7117e275404182af0dfa1d543c6407d8c564d12027c6a1003900460858285000e2ac4008817d005a1a444a68d0b1ab60abc2b1804f00fa4e4c0f48081041639f43aa817d005a342c6ad8563055e1a4445f831d01073c344ca40819a16356c2b1817d055e00b434888c302162ac418e8353030600244ca407d82fa00b46858d5b07fe158c15786910022001c02788a91292042c08b84870fee0c74227804d06a60e5c83e404f82160a145ff894d0fee0ffc41d831d065a0f2c0b6866b02ea3ce45ed83db06da22340ed84391355001e008848702fa08044a687f707fe0c741968081000e19ac0ba8f39015a0f6c0808439062a15bc22890351741001e6858d5b07fe158c0be82af005a1a444a6831d1152230c46388f51212248c152804f049e0d4c4ca8007013e002400581e907b20f7c2298154801305f46858d5b055e0ffc2b18691005a231c49188c3121222a447a894d063a08446bf92d101820554041819b09e9001e003807d00122a7410886591afe0d12152c17d005a342c6ad8563055e1a4445488f5117e0204008894d063a0cb444681db015a0d4c159899502020fdc21c939311d607a4060864502aa01f478640819a16356c1ff8563002205f401682850d221fdc18e832d155a020404f8bcb0cce2f6433782b306a60cd44ca92af106e4792008c28502160ffc18e801117fe4124589401180220a9468583ff1ab61dcc0be820119a2173c38884d50705173e1528d0b07fe00446ad817d19a2474438283838cce122c58542a582163bcc008c10b07fe0c741c18011162a1fdc7d8401182160e0c58a801110760cb41e58b33054a2da41b985ce854b22341d082a48b9f0e0c0858b150fee0ffc18e89da870700443fb883b079602b41c1843f9e720aca1c1c88d065a0db495b82a502010ace18e869102fa00b468583ff1ab6158c1a99214815b05f46858d5b055e0ffc2b1802d050a1a443fb831d289a0e2c19d8f391cfa175c159409f82fa342c6ad82af0ac600b43488183015900462d88099111a05f4100810b1a160f2c0088d5b0ee6398c40583130fa616642c985970206278c388807509ce13a465383830c9e027c97885fc87070ffc41d831d209222da008c5b1111a05f4100810b0fee0ffc41d831d065a0f2c58a80d71f620f8c19d8b3316d20db418a826f04ce205402b88fb06c226746578010867f076c0f642a5862a235425d88fb03a635f400e80571c5107b62d88e631026399437f417d8fee0c741ff833f00560a14348894d1a16356c2b1817d03da1be41c182a5115239f447a89950eaa0f641ef819b016a19740aa42b39a16356c085894d063a2654026875527250a963fb831d07fe0cfc685817d1ab6376c01a810b129a0a947e683df033602d432e8c5f02aa23cc4a382b3180e113c220843e85671fdc18e83ff067e342c0be894d1ab60a941ef80b51f9a066c32e81551162176c62f866708721e0414e838303da0acc6ed80350d2220ec196838b1ad60dd4080856f0b9e2c2c58888b7160634e451d8b710039173e21c883b0796173c2588b9b19762a3482089131712255495945cf8cce10e441d8bdf153a244c97f915312aa479a2b7c32d071604041ba8b5f16ae1aa495b44b1862a114644682da887f01341cb43838fee0c741ff85d7067d07b63fb831d07fe0cfc2eb81ec84b7303c3b641ed863a26546858d5b02061d3c3fb83ff067e05f42b1802b050a00d4348894d03da2a845f58e7d054a3f341ef8be1016a1bc437788a3114e23d4491865d04b507b668583ff02fa356c2b1802b0d22253418e89a3130a22a446388f512464b4432e81ec85670a141ff87f71bb6042c5ff838d162635ac5ca831d067e00d441d83cb065a4bcc066836d2602076c4c48d031cb90a16685869102160a1453380350fd23d7448d88ef0cde301c32e83ff1ab625343fb831d01020acc19f85d701a607b44ca825b07b50a1632e8284856700b46858d5b0f060ffc2b18ee91c7a1a444a6831d1152231c1a988f51216248c4ca8211070603041594285850a00b46858d5b0f060ffc2b18ee91c7a1a444a687f7063a19bc7ae88c711de246c485838303da0cec1c5821100160ace0f492da83db342c3378d5b129a0c742eb80d3132a05540cd81ec850b342c1ff80351ab6158c7748691129a1fdc18e833f005605f445488c7118623d449185d701a626540f6825b157228445fa425b88a2114c7288ff083db4e4c47582851ca1060e68586631ab6158c348894d063a173c0f640358d2225343fb8d0b07fe20ec18e8085006a060c6ad856309620acc6588c9d06763ce415788a9118e23d44858923197633a471e8383016a10fc0aa864504b510fe041843f09eb13249c9425b84b626521c1c3ff063a0f6c94982d30991096e3a3825a856720ec1c38cba83db0d4c4ca4183806a13d4042810b139625341ff831d03da2f345ff8bf105662fe41c1864703061faa159c87913c215ba0f6c4f503da0acc2b7c87911164c243ed801c85670534042856e83db0534042856f09ea21e44f0414d89ea21e401a8d0b07fe20ec19683cb1c7a05341b6838b06ea0e345988b671626119c0ed87ed237e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab4443882115421ca43958a9114fa18cc2dc873d10721594409401b80962ac400d8a9d0c16021455c8041007a19f42f6897b13f61c9c550803f1326270c6998aa91156285c03b8aad1a721ccc39a8a9114fa20a454088311f4a39dc1b6837514f22a345428053062a060c46a887b203a07e400e81cf020a1e54716818b01cd01e63998a908037012c55880851572178401f803d008201e45568733152218142e08a3920fe1cd4393899314fa2a844e18d331552006c6be8829151a0e1c540407980961cb455840778f76212a02fcc3d1689016e14a828d02c2055c2a4807480531e44441805d00b600a4422405d9076458202dc81f159d00a62168791103e16d44128be717e21cac79a8b328027001c0148d2f00a1001e0098af3000e2bbc025865d15b1004e003881f15dd001e03d807900ee017c02d805d0f622b940038012814327cc4f88d0b198e20fc6b0884c81071ed43fe86ff0dc619cc2ff8cdf1095001e19a817d1582082c003808300f601e403b805f00b6017405088310c36187c5688abd1e0e0a14052c3152252028e177804681430cd40be8ac1041608ac0038ac70106028405189f113f6313c49d80a5159a0c544468cbf068a397c565882922ca2b0c9e78abd01ae187c09643458ba2209432e8af2814b27f445a89f1189e082c1158007158e020c6fb80a5159607ec57b433595ba20943338af28417082c39d40a5800e2b1c04180a50146111c24b420b84162b9214bc1d10dc5082e1058acd050a2b7414b86570ba10a5e0038ac70106111c9e3907312b90a160098acd0b720a141cb8af2850b020c0be8ac1050a25744ac893f1a0a331c41885ff052e2bdc43a8deb054b30bc36c42978e4e2b840038ac7088e213438c8e2f078907ee43a8d7b1bda1f5c0fd4285800e2b1c04180a50146125c7418439088e2b2c57b88751bda271a105c01302fa2b040c18abd0106082c30f8830841727ec49d82a5158605f45608183157a187c55e80830142028c8eb4183862a060a013cd7d004e080e3d1842c83070ee48194091812201d2009c72d15d5001e03b807900ba01ec02d805f1e0e001c56683351586020c009883113fa22d40c18af3104a080a053c5b90a3501fe1b1863706d5004e05380130c3e2af2009c013000e2b34041817d158204242c086310ce61a7c34e8af7003a0a5c21c8feb278d004e003817d15822b7400985ff0c4618843058abd15a2362c56a4013800e2b3419a8ac3010605f456080a50142028c418807f13f627f41e0893b116a2b5424b843922a6475c55e400780262b54142800715ba0f0403fc08300fd001e03b807900ba01ec02d805f02fa2b041a2873b1e0e0e84105838315d62bcc18a888d197e35f40038188875f076c1d086351342014c72e8ed9020a150403a818b06f200742d68e8519e50a1600980a78c0a2b52009c01315ba185c0be8ac107420cd456180830142028c0538af3075e20c456589fb114213ec49d80e9210d029e0098add010620c44fd80a705090ebe041869119b9004e03b807900ba01ec02d805f02fa2b041d08f0707b62bcc003817d15822bc41b28363021a043c1238013003a142c1d785f4800f0d1419a8ac302fa2b0421c845b08ce23545658af7000e1cb450a8aeb1c0e0c544468e630f1e2ba21edc07700f2017403d805b00be3c1c1c1c34502fa2b04105873315d62b443ce8d7c868b017402f807700f201ec02d87b0814f26b405180a707b62af41c183450d950f6e49d83351586020c05080a30c46475a1e0c6750cfa17421d7c6270e662b42041c08315e601ec03c807700be016c02e8f07072f1c9c7af438380f601e403b805f00b601743398dc115ee19f456a8f01104a18bc3ee85ba8107020c3338adc868b05f4560860b0c422b543598ad084071c9c2dd408386da05f45608203158e0dd41c0837b15862af456681db068a0c5444686a9010610e41f98427085610542db8af304462bdc36f8673036e245c1e08484844716dc4468223185e1b7a1a2caeb02fa2b0402286b48407080c55e838d15860cd603d807900ee017c02d805d1e0e0a9639382a484070a141b6820315860e1c566817d15820ace18a888d01810a964148ae0850b2bac105c72d15c9080e0be8ac100f601e403b805f00b6017441485bb0fba1ce415c8aea82fb01dc03c805d00f6016c02f8f0702fa1cd4577419b81ae187469641838812447a0bec07700f2017403d805b00be3c1c410872b0b7505d654c8a491529042e1c68316813f20a47cc4083875e153a040cbeb006b145455d4009806a0044004810b1ded001601688c713aa22fc1018f0d01a626540028208801300d40858011180e0cb412780810012027c97382b2801302041278035002205f40168691129a342c1ff831d17be19646ad82af0ac622a41a988f5132a020c004800b03d23aca04fc035050a004460183150216301c196888d013e0e349138b19018312c419f88d4813f00d400887f707fe0c7419d8285180605f4100810b180e027c92440ad8e7e2eba04fc315206a035c58c4081806a0a140088c030216301c4a687f707fe0c74196866b02ea3ce45ef83db071a4b9c913843909622c62008c011049e19bc04f4011810200443fb832d1d1a02b421f409f9a1600446ad83ff0ac605f4157802d0d22253418e88a906a623d44ca808308a6) (ReplayFast.packedGroup 6 0x159600d8ea88603001c1804549800e462228dc0071449113600d8007089911fe00d800708fd144e003867089f7001c52a44f58036001c65144eb80363fca26fc00700361fc2258c01b000e16921bbc00700360dda0bdc007003605ea242c01b000e3d120a5c0070036052a228c00722b1054e00d800702a510fe00d8f1a887b006c00384de8863001c00d8db687ef001c78143df800e10c21edc01b1d690f5e00d8f0c87ab001c79242bb800e006c15d43d38036001c48943c5800e006c75e43c18036001c74e43bd8036228a1dbc01b11350ed600d889e872f006c44c43958036001c61943918036001c4674383800e006c465437f8036001c1e9435b8036001c46240898036001c0444359800e22a21a2c007118d019e0038066866b001c46142fb800e317214ac007117d0a1600d88968453001c61c41e3971a078c5c441f98e7a0ef427541f78b321af20d5c6351e8105d60ba8bf0833f0d9c37b836282fb1f4484781f70e8505d65c08b97166637e45b44173a57a2e020abd2b117e905366038b8117e22f9c5b486e512f102fe0e78107028100ee43b8cc1007502ee003801b129a0c8c6238ab3089e3b2c81587610b063a7404480bf0176248c4ca8e0b07c20a8c7c2412b8c0a2eea055c599101501ee1ec83e102e63ed203ccb6100ef1c9c5b1404f8d3a013a020c829008a3aaa01fc1db184d00ee96b801c80372a9401d807700362a540258a990b8600fc0208aa10e521cac5488a7d201638cc31686fb1c460ed41838a85076e10f418d8eda8083208401d403f80761b947dc403d90be21748fa86b080772ac403b801b152a00fc020807b157207e401d8a7900f2053455486ed015604ac39a8a7d07720c5401e894113861c8c3da87330e4e3e7c4098e3b15222a843ce85af136a062201eca8500ee006c54a803f007a10f41ac8a81064605d4544412b8746119c76e40ab80362a540558a7d06fe0e2c5428c59150102ae00d8a9500ee02ac5428375052a2a02055c109050a345a03cc03b14f22ac403d8ab900362a5403b8a8d01560dec1c88a8514fa46b403c40ab807629e455880ab153a1c9c5508f4b02562a140be801b152a01e66168078825727c4627803f007a055a055ca8d007629e455881f900362a5403d8ab900ee00fc01e80410d3e46b40fd8a85151210ec055819f12822ad44e181aa80772ac40fc807b157201dc17d812b151a00ec1148a9c807700ec01e8623038a3864418422980362a54558807b157207e48a88ab100f62ae40fc80851532006c54a843904522a1423c84770d620074642865d156908a6558812b00ee01ec55c81f905f6045c01f803d068e0d6c4a289fd04522a7431187b2845300f4558807700f62ae40fc82fb007e0d6c4a089c30256006c54a80410d3e07ec544819f156a06ae821825d0f6a2aa43768722833f00f4558803f06b625144fe893f12ba2a3461083f90bfe24da095c07700f62ae40fc82fb00362a54095819f198226d20cfc01b152a07ec5448077029a2aa4376803f007a010433087b50e4627144a283cd1fea2a12095c01b152a01dc03d8ab903f2053455486ed05f600fc01e8a9d0c461cd453e812b150a067c0d586b11bda2a241919061106106ae03d8ab900ee00fc02088630f6a26f4391419f807e00f421c83d506b505363e881aa825701ec55c8467153a188c03b81f905f6045c00d8a95007600f40cf83a1062a2a0428984bb0d6206ec1eb8dc1045204ac5548ab51512053447342fb822e0e041c68393072a2a145408a8d14fa0f340cf42859d2a1ac20d5d08d136a217a0bac41504524d34358407b83f201ec0ba8a8503562a74142837506f60dfc5408a8d14fa0a560228e8e850b00fc3938aa102ea2a1401e875102af2b140ab41ab82ea2a1403b803f007a01040d587350e4e29f45508285052a0d6c4a0893f1386285c6998aa90f1e373440542958872111c3548a8c850b2a141ba8156835716e403c417580f2006c54a807b021218bc0d58caf0e6a29f42f481d102ea0072105c3a70d7106ae03d801b152a18bc61585090e6a29f41d3915311aa06aa0bac72d0e6a2ab480e8a7c80f729e403d8a810c3e0e3401d803d1ac627ec49d899080f71c9c4148aa080ef01dc55887271542055c03b8ab102ea2ae40428a990e5a2ab443a886900f62a720bac175138627e44e28945108e01dc558801b152a1cb439987350e4e2ab45488a7d1542209438e820b14f222343138a8d070e0bec21e4175908e01dc558801b152a00fc50f80411a661cb45548aad050a342c3fb87271542209455a8009151205d45468893052a19743918a990f6a1a544f54175956a2ab44468174852b001c337838718860a2c9e8428593e624f403b8ab10e5a2ab4020803f1a662aa4423801b152a1ccc39a8727152229f4550878f104a1c7453c862f0416223473085b9151a14248bf8387003a31b421e420b95621c7453c8a9d11263d2c3598375150907e63968aac82fb1cd453e407790422a8403b881f110e2ad40bac667153901de3928aac8037006c03b8ab9006e2a7440f86671569006e00d8ab082af20a4540401b82ae2ad400d887e82af1c9c7b0407780362a6403b8ab10e4e2a8432e8825156901de00d8a9900ee2a7440f807b8cb22ad203bc04100362a642e4803d0d0e17bc4558a170bc205d42f087b50f76)) (q (ReplayFast.packedGroup 6 0x147c5ae45cb80662f341c380f71cee20c45e185ff0c1e184c43a8b9f161216e468c88130fb230bc883801c877b00cc3e240f796ea27cc0048bcf13fa22d44f88c4f0fee0fd40198bcd070e0c743f480f70ce6172c28f83bd16ba2f1c5e1843b1136227c39a867b054e1d1c24845e5924e0c0a2e5c033179a0e1c5ba831d07ea27cc3fb833b13fa22d44f88cc7129a121c5e88b290d1e1244249923b02ee10fc05a8fae877b2dd44f98009179e220433989f1189e00cc5e68387090e147c12e8b5d178e2f2457386ed0bca4fd207bcb7513e600245e78033179a0e1c18e83f50fee0cec6b589fd116a27c46278cc7090e293c2c08fd117862f44440825d10b62f245ae85cb1bee2b9c6b68d2703ce03dc0bb941f077a23f22c0cb7500662f344828bb10b0239dc4f989f10012331c5e78fd110b62f42482c033179a0e1c2f089051e9522de45b8bc4920b00cc5e68b7507ea0e1c18e87e913e627c44fe87f70012331c62788b51ad60cec5e78fd11e7e2f4442d8b5d087637dc57382a709223d64128806b016623ee07e83031256238a2c0c033179a1afc1fa832d16ba10ec191837b090e1fa45278bb1181a39dc4f989f113fa1fdc6278459116a35ac6fb82a70922080411581e704a201ac17a8b2706061dc449385810cd5216e5ba886900662f3406d851f0d622ec442d885f178e1f445e486ed104e2d0c18e838720a5216e42d88f3904e2d0a42dc51f0522162c42d843900662f344348c491786036c3588bb116ea0e1c1fa8e7713fa22d424882f51025147e5328c850521089e23887d7186a089c0d8851e91b700cc5e68b8b1612368c4f98d0b19a2080431d840918863fdc24540a580662f3452788310c362e7c5e3872d179616e4730850911b62f44479801d203a2d742268b8b014a060a226c2cd126624fc05485d5089923ce31588ed8d42074436d48db8b7221d434f8deb1a26074400e48cf9052232e3938bc4918f00cc77f48c58e662e7a461c8bf17891cf645f873c91833bf459348bf80662f3445bc727178d22be5fa8085178d22a65e2808517d5229e41889f119a619b400d413d8772037409e481f903e4b345b44125903e1c9c5b4404b8096049240fc04b103e2daa451cc7d1a2d228678b94588a3f0adc6a0836a801b170c4f24001801a000428f489f8476110c1aa489b93fa22d44f88c4f088a04dc24941958922065424c43538cde19b46858a4f132a0d4c41f48998f3a225e39f8bc491172964607880a8d93285c50e8d05116a20c436484928c7b35f4354863c91130ee47334887873216dc2d888d50ebd218e18a93ce900f12cc40384b69073223418a88c11f3d208e5968e21165d06f60de844b12bd208622381928f1b0ed44bb450f80e6143a3bcc1d1020a05121d4c0212841012e02583a88c670c6c22393e88b4337b466086b10ef1147e3c684e08947218487a8c7c87531974019415582aa22c41ca4125903e0492183c5390a6209e432341f9876a247a092c863210a20845f48bf30b4218cc092910120c904962d0908510c6221c18388230c6620e40fc8b170b722bd402580330b8620845f48bf30dca30245cc812507522dac1cf831b1a3a147c4ca83f5127a2e0c6ba80e9195e17dc2518673003a3a84872936d1e5d21fe34e901682c305841f5487d90fa07222bcc57907064f0243ec35b11f921ee2d18067130121b60db8ae290c72eb44108e028f6f30145fc8bff17e21bb43db8c92905b24741ca47f1830a05aa3f6c39712091fae06980d90c8d1f9623581108b0727cc4f889d3189e160a3eec7271745093612694150faa1db23edc8e107211cf64148bc48d33102c43e8a048c4741144f88cc71a9227cc685866f0b8218146698d05040a310c22486228c7720a45a144f1a3e216c42db84f1003900ce0198b2710422f1401bc72b178d00ce4168f15178e0d0c01b8515179e20845e28a4f0e4a2f2c443873d10462c245a180d70c762ec4019910110722e2c1d487da8c770d0c01b8515179e20845e287251796221c4118b430e7a17843ee8b9f0c6618ec34c88390ee60ea454b47dd90421ca45e247db8bd22d72097c85f025e1daa3e2d13117991ece1c887b1922208f23cac42d18951e36033896a8f0706dc86e4755a95e2eda3a8d27727e51d1e044892d06050a4623b82908e7733246234139a7be2d4a049c13901251bee37d801c8dff2c3c3098bb68dfb3dd447240958e4e025237dc46f05791bde5fc8b4b06ea2d92049c09317f11ae695b8ce68d6b05cc48146938f021dfc14a469197b62ef48ea8675010a2f3233fce8b1666528c5b44671838607046f782948b1b163433f466b978e35745cf466390da2eda330c8ed176d0dbe1b7817b127e1132323c3970529006e1c18294800f459425a40058036001c0024645800e22ba1a9c00706a518de0038e7c859b006c00382cc8c5b006c00390968c47001c00d8d14834b001c00d81a48243006c00381208327006c00381928c43006c0038d528c3b001c00d88da8413001c00d8208840b001c00d8204830f001c00d81868c17006c0038f64837f001c00d81be8bd3006c00387c484c7006c00382628443001c110416f8036001c0b742d9800e0b622e8c01b000e35322e7c01b000e3d522ddc0071eb9169600386928b07001c75641c7800e071a2c0c01b1b0915be00d80072799) (ReplayFast.packedGroup 6 0x2f440528bb10d7e293c3114083806e2e2c0198bcd179e020c1c388f2810711dc5e780a5176219cc23989f1198e1164062866b118a00cc1f38bd10ce6209c4128083178e38840538bc888ef00cc5e680a50c0a2ec2239c03310622f321f3c033179a1f140198bcd118a21d41f38c2e85e727f445a89f1189e27cc4a6843b05e502964628545179e111434f8bd1006e2e2c0418673014a2d74271899f142a287468588b508e610240bb4473907e12443b982f508d32034368880e85e70c8c1fc8df71d060f6411582f2814b15145e7844500662f3401b8b8b0d3e2f44052867308d22dd47e880b3142e2d0c68286851062187c5844469809e02942348033179a46ac46044698d3a013c0528033179a17cc2f8823f117e0a3c5e28bc7021a1ccc5cf85b90c2508fe09d81918fe20fc2052c8c5014a00cc5e6819110b208fc5cf83e78b7237ac460423f80662f3404180a50322216434f8bb1112e00cc5e68037171611dc5ae837b08e62dd41718e0f173e183c40687730f3a129c5e741f7816618ea0c8c033179a1f1421c8bd1006e2e2c33980a50a8a213c50a8d0b179e0b8c04185b9101e1dcc62181778e7a2d0a052c4390ce630bc0278bd1118600dc5c58d3702ed020e2cc846900662f340418bd1185e1f6440c4083832200dc5c58033179a02943da867301062dd44258b29142e287468288b503ee2f3c22283f9219e12443b982f50fea2f2c6348d29173d07de01b8b8b01062dd405988f2810700dc0fb84e3010619cc3da8851142e34142e64083814a07dc5ae86730f6a00dc2718851142a342c2cc8082832710240c9831b047d020e0198bcd006e2e2c1bd8847178e1f7c3f382e505d600dc5c58033179a1c9c3998bc5173e20946948bcf0ee61eb46218b43010606041f341f780662f3442385990f6a19cc2a28bcf088a212c50b8d05106217fc2e687df178e31fc3f387270e6607dc5e28b9f235633ec2dc85f3021a184e27285228b9b2f1c0198bcd006e2e2c396872717962f143ea804f02ed151601987471799029642a8bd10f6a19cc0198bcd1096285c68288c5116e00cc5e68881179e11144188037171605dc5e38735164e187c584873d014a2d0a234c2f1151502462e68994806f231401b888d01221ff42a284690dbd151601b854517a21f646174545806e02442a28bcf088a22340198bcd08d2020a2a2c7fd0ffe22343d187a5085a076425c86df05e206dc2cc801c88d302440198bcd03b2184a048c033179a02445cf8d7d11810ef64468e530f29094618a8cbe84533b2c84180eb0451080e18d902a806f080c1de8bcb006e094441c8190856716e44054251978a0ef45e58033179a1cfc3a08b9f22522c9a01bc3bd179600dc2dc82b2812300cc3638bcc806f0fcc3dc8bcf088a0ef45e5888d00662f3439e8b4301221dcc01b8bc50f5a076420c86e316ea17fc81b4037877a2f2c3dc8bcf088a080c0198bcd006e2c9c354912916122e7c3128a0481230ef45e5888d1015016e149828d00b600742a290e10121080e0198bcd0e7a2d0c234825106ea0e2c1c68bcf16ba2c9c584888511aa080c5e5867b0b5a21c233dc033179a31544384203910a0c542d891f10406218a234c4390e7a2d0c35f8033179a11a45e887b9179e19ec1de8bcb0b6216e446a846b173e2d745ba8de7001224f44f98a15079e40ac418860f0c5919ee4338033179a19ec40c486780662f3444688188cf719ec40947b98cf6221446383bd179600cc5e685b9173e2264884446b88ba1ee2234c67b08d611a400e887910ce231e40988c490cf00cc5e685b10b5a219a462c3bd179519ee0198bcd0cf6206242dc009243519ee18a81908c271eb445b45cb862a0eb425a45bb8f120bea09bc137039516067fd83830b75126639f8b9e888b1cf412842c99c364d1a128c25116850ace5e38033118a2f3212cc2d70f6509467de8033179a0e1c5c5838b164e0dd45ae838d16120acc40c4197862a153a0c8c8c7164d05de0bb8033179a0e1c31d417780662f348228bb082e32f4443a85a082ab11141ca4119985e2252059c3bd07ea0f2c0198bcd070e121c0598bd1165203dc6e58fd1023227cc091c7f7129a0aea08cc033179a02cc5e883cb090e2ca407b8dcb07ea0e1c7e883ed016a124c4188efd023102d61fa831d12ba256c499894d06760f6491d82d5033a02d40b88154823300cc5e680b317a20f2c2438b2901ee0fb47e88dcb17960fd41c381970cf604644ad8491034a0b3c47b89270c5a0c0c3098063039104661fa831d0fee253419d83d92476048c16a816e81ef0fd418e8387142e285450e8933129a22d46b5833b07b248ec24982a7092209640bb82c9032202d463040b397960f2c0198bcd016619cc2c08bc30d3e30bc5d885cb06162302059cbcb07ea0c741e58033179a0e1c24c890516ba10ec42d89f313e227f407b889b0fee313c45a8d6b067637dc57382a7092201ac12880b3023223ea42dc1bb00662f341c3885a920b12640dd83cb00662f341c3851f179e00244f9885b906217fc33d8bc310ea1b842dc87c5973e1b1e3998bc68cf71b1c2c0449987ea0c741e58033179a0e1c33d87c50a3e2f3c004895b09320bd42e58bb120923d2c5848bc310ea46b23e2c033179a2d746b6895b00122f3c3a3cbc70e4e3c9a33dc9f313fa002445a8bcf1ada))) (q (q (ReplayFast.packedGroup 6 0x12c448463f80962cca31dc04b17b518960258a668c47012c5cb461380962fe21e3c04b078d183e0258b688be7012c5ff45d18096223a2e6c04b1125169e0258c048b17012c5d5458380962ef22a2c04b0c7d14e60258b4e895b012c58a449f80962fc2246c04b17cd11e60258c1080d33a5423180688687012c90842f396a219645a242b790621c9c1c38b4684bb1aec5b1412f9bba04ba125c04b136230b499f41b1809620aa0becb0f02eb1c9c586412f984201e201ec03d02fa05d40ad403d8f2221a40ba87d1190600f4097417d836205d461d81b12546021432c800482eb11e402587d1036205f443a8cc5049609741a181fb05e61d0c0428005177a2f9c2e486e5056e1eac0ba44798fa206c40be8875198a092c12e834303f60bcc43a87431d560c2c7078c8e85e7012c43a874317e22fcc5b18b9116f60dec1798eab18421eac989425d849621d40fd825c868707ec1a1824b1722012c042800506861f4443a8cc5049605f49158bb70b922dec5b1832317e206c45f08bf314b610e41fc837b08f230bc00e818f035212346108a0513e627c415a878b0f12313c22c89950dd21bac2e8448d80962fc437f8d13262511e6025834302fa2fc45b1837b16f62fcc1fc804b06861f4443a8cc517e22fcc8fa8773140a1bfc23c93128687012c12587d110ea33140be81b1010a00141a18a45056e16e42468b6902e62ef45cb8b8117ce1724372899502ea24f46938471162912363e881b102fa21d41258343148a097415b85b90e4e202c4098be916f22d845c7877305ea0dec35b44798b7221d431a86e30db2075c6178a59232911c602986351dc5058e025917316d2058c5cb42ff80962da45de82ff17010d0e3e888750d46217215bcc8f047d0a3e4f9831b0b0619844ca424b90ea1ef211fc04b15062eaa0d8c1b110ea1f4411f871f1af108fe0d8887518d506c60428825068506b6025808518c905f643a817c8323012c00f8c11010a07ec1a1416b809630145fc8f0f17cd056e02580851d0e301200fc01f0233021432e80048093012c605401f809611c40428005180a01240ad87210232007c14781fd185e1ac41b58db317ba494c5df811301d20e8c1ce83a714c2366481d411988e205ac1b58119057a0b9c1f84119809605ac60281191fca24e208cc47102d60d940ad8dbb0e42012400e8c2f0b1606441f48185095a04643d684788323056c3908c2f009200742c5847102d636ec726847882d711c4042848d009603a40ad87210ce630142388085013608fc1738db306da05ac04280050d3e3b520b5c0b9177d056e024847102b606440b58d43057905ae042816b00de06147008c528323012c602847106d640b43eb88ac82b70124238808502b6007e1f4801f07e1056e0248bf305d600743eb804b2485012623880850132025c0ad81b5035a041439094390df60fac0c88db3093e46e4025804910520f220adc47106d6056c39082b7036235020adc04b08e20dac602824b02b6091449c424b8132008c238836b012e1f8c024824a80b71db402d876a88f3012c1b2836b049629b412f880f11290d8606e8a2c8233012c42f811910c9012604280051daa012c602834710ea2fcc52685b908f20d846f587d7009111e643a84790d4a2182298c7d900390a962dc863505490d861d28b6a839b18d45c68825214505163178b890b8218d45c681e3172220a459e8099028a10e4148846f17362dbc2d387170e2a3b1a0a2c3a706c9039e029901d10520d8429c82450a623dbc0a28143039a039a298c1050a6114e6029826b06d2305c10b853193ee319c9cd4361a03a014ca3889f71ede16bc69f83610a5613341358217273514961918ef08947119c25188610a4a0d8c17786b08a4b2174a1d86b08a2b13e42e48dde89c7021400244db8dae2e3a0bcc95d142e05e424b83ed003221f2253c82d050512669f78d32891b0af40b5806f030a41aa0c8c1fd032238aa23bd30d17a9053e18e814f124a5282239c1c10896124a230c02b005a0d02226c52f09aa15c2222cd3d17010f9e28a8c0687ab14e4298864686a70e1c817409187ee0c8404842ed93320f5407f8405019d0b5e220843f091a22c417d829f1f9502ee1f683230176002c1e041f788821b243608fd082ef142400e41718f1a14ea062c321076900160028bc68067220c20d846114ca217c72a8c34800b00cc5e688cb000a3c7a059c2d7024102a63b590ff101d029e1769420800b00143338bc28107115426d403b8f021004502403790ee00dc35887d91e9100de43b8f5b0075007e0c2801e800b00cc5e69131179600dc0028b8b17a207ec5ba88bf03ee2f12002c8bf178a029c222803700662e2c35f8bcd149e00145d886230c75001645f8bc5014e00dc019800516ba020c5c58bcd0c622c246d189f311b61fdc41485371685029e2a28bce814b1cac3d9400582ee00cc5e68bcb000a2f3c4128bc5093200dc5c580b316ea07ec5e88447110200cc5e6837b068e020c2dc80a5106227c46278d7501d234d42448524814b16e444080830bfe1b62002c037171602cc5ba8033179a0dec5e58a4f000a18145d88171089a2f1a002c0371716102418d8033179a0dec4188a0513e619bc33687f7015236d42eb82af000a0d4a041cbc701062d0c01988cf1799020e0418445006e2e2c0198bcd07ce) (ReplayFast.packedGroup 6 0xb7e3738281040e08e4468414b8df21d1c30986e70efa06b41f3877b0fd620bc025849f104e14e40a583e1192243944bd82df03be1fc2338c38909590b7e31d86250b060b7c33483c487c3189431d877d0cae1dec2e0858307c2167e1eb866905290f8637387f10502077c4298a15129a272c3b1852f07c1077e1d08315110610e448c84bb00e2454c1b2810f03bd0f861f081490009052e29c86250c2618ec1f3804b0cae0f2c311928304e63b1c22083f51e56285c50a8a1b0b8e171419b86710e3e25344d684ad185a0f642c5827f050218542cf83b5029520be18e882d904e14e2415c17321cd2066394858a8fff162c0e1c729093d006e0e181c100350f761f983dc8fe31cac31f474390ea1d0a3f5c6130be61dd424647778c261ddc2f94765977e032c2d346b18a722d243b2912481b721a428f80db0d611d9641290d109c51d7632b84e28dff3e6c354867e87a30cb41c683d100122c5a0a0c3b9097a062c0a046bd863a3dc2282c64f0039120e59e80430f7a3a341c68b91160630942418b8908064074357448380863a345c88b3d071a2c0c612836d0bc2120c5c380531cc218d42dc8ee30b2e14146e38a470c6a014c296865300ea13a486f465383ae1b6a201c04f0c6105160a2840280b72be402d4033806e00ca320c6410d79001632980048c9b193400246518ca20012355d2a500090396072800482bb0574002454d8a9a00120acc1590009057e0af800482cb059400245478a8e0012353c6ab00091a6e34d80048d2f1a5c00246958d2a00122a8c5510009182e35380048a87150c00245538aa600122a5c54b00090ece3f4847884431184110436f888e0dba06fc3b301bd080e1ba8202873b119c451433f911a0cfa15cd2090c25092e1258048805700ac3f541ab8356148a104c39d057100b60168208805f00bc305429b8c6a0a6a2b2c02f0ac91b0e2318d54806707ec01942f7812e0bda32ac6270ec9009e44280268acf159c3ae43cd90ee0f32182c3ad0609193e313887e8b5f252c31245958dfe127a2c7c869189116364d985f289df2e8431d449d985218ea078c0f10c451256a07849e87a3505c2224369a896169a152d3970b1509ae93a848c83c7489c1f341cda626127a0a2d2e707cd050e0d4849c8203040431f40e79a021892021c043070e2e44021838701ce1aba09ad15310da1fc2073ce8d0f7a010c1c3838d160604d4123824501ce0414857939b0a0a014c61185af0a4e139486f40e781ce010c7468387071a2c0c1b6809900a63dbc39381cd171d039e09a8e8d0f7a091c56f8043070e308c74687bd00860e1c1c68b0306da1c9c5c7814501cd04d602183871d1a1ef41c68b03185a078c1b68c23203a04d41b4843904d60a4400e92e7028611bc3fe885b16dd09ae1b687bd1d1a010c1c3838d160604d402980991ede0734021838721bd04d6611901d00a609ac08290af0b5e437c02982172736141409a4043a81e341c59e839315fa010c60e41818caa00120a1c38717220e1c1e8405f848a0da2021c0432226503a021c7fd008618d47e240438286060401e92e7167a1ef41528b3b00be04e422080050ce629a40218b410c622d120a1c7fd0f7a3a3480e8142854b1ff47e28181007a4b9c3de8e8d203a014c1b682f30ef216e473082a516823efc52385050b2a163421c8a69010b1b0c002405f830202143de8e8d203a014c1b68495027219cc780805f0ef216e47308fbf0a5a1414a548d3909dd12563fe81439f8a0a943de8e8d167a0e4c57e8181281e0db450b8a15143a261c68588b50e662cfc02986350ef23efc0a1803d1839050e2d68b3d07262bf431a8e8d00a61ef40c082f316821ff41b692e71d0a0a6c29584d50a0a163c24a8c992736050c06685c10c0a177a2c6c7bd06da2a3c9cd84070285125659e8b3b259e1104a1587730db21b6c32381bb101e0bd424a42a58f7a3a3459e839315fa503c1b68733167e014c31a87790b1a3efa0c0cb3d07262bf474687bd03020a94179c631009e091c3f8418183020bcc00242a58302503c59e839315fa3a343de864f21b236fc1528d068303503c0c08c1a8c9f2d0459e940f1d1a1ef4002839315fa193c5a98733167e3074152d01d10ea0a92327ca49142e1ccc4558b3f00a618d432784f31dce306a327c687105e38fa0c0cb3d0ffa0e4c57e940f1d1a1ef41b687ff1f8a341c0298e610b7218d4771852d0d2e163c2cb8a470c9e1b6c0c0807509d244923ffc837185a341a3fecb510b4e0e1c5cc47f182120e9c1b347e38e5e162a3efcc011dbe169a2e6c80f10160c342e64361a8420d8205bc8310e4e02dca0c47d987ea4a52008cab300222852025c04b1d711f4602588a08c7b012c31e47c580963b1237bc04b0ded1ef60258ff88cff012c33f469180961a4235ac04b0d691ede02587b68f73012c53d4173809605ca322c04b0c8901f6025807c829b012c0a647ab80963daa3d1c04b12ad1e4e02589ae8f1b012c4d8477180961dc20b4c04b02d11d1e02587928e7b012c9e447218096516238fc04b1e751c5602594528df7012c9a146eb80964d7a374c04b26511b5e0258c188da3012c60946c980963722363c04b23fd1ade0258eee8d47012c902469d8096496a342c04b245919ee02591f28cd7012c73c404d80960132330c04b1ab10f2602583c88c8f)) (q (ReplayFast.packedGroup 6 0x1afc312829505f623e4494806d07ae24944ca890312ba24f4497835505960d5a036c31b09c60f9c1038db5125e1fdc627890312b60d5411685c1046e160c181869500da123a1e1c60f0b3e1ef42ee84e30df6184c1f386f922be14e418d86230c4a1e043bf86eb02f620842f489331e860f0c06c856e8bbb19742ee915f0fd517762ee862307c619742d385c30c26183c00786bf0c4a1fa441281fb104e12343d583e70df614e43de877b0efa0c6c4ca8903127a256c4978d0d1aea390c17d88f912521f841f982cb98f2507c16547e191021dcc42242cb99b2123c16583028bbb0f8c32e85a7001e1dcc20d8c4a89a3223418a81d3197e26921f1c5dd0b4e04642ee85a70cba0f8a21dc5ff21261e4a1f1c3e3088a183c1f3844f0c2605cc91b849e87c7003c1f385dd0b4e1d1c380843b0b82160c34a86510b82160c34a888d0c1e0f8c03881d90dba193431584d10fc10f8e222844f07c609f23cac373095913462688f7a87c711140a4884111d617dc4a7862b12660f8c25647538d2a19343288185108234d49b745dd8876003c380888d02e6111430786130ee6216c24687ab10aa177427183e7108a1e541f9842f0ea617042c186950c9a19442a385431082104a3a9c81d12a20f6470587530292439442ec6730ca1177642a85c30bb9215621c844f11660f9a2eec81d12a21dcc2ee83d907e6223442245dd903a25143b9885507ce209c01b85390b06127c39488cd0b1612b42dc86350bb9216e41d915e90ab249450b8753188d1c8637a802a8e031fac3bb915e8877167c3de85390c1e1114311843b0c261c043a385a70df200244ad8a1510b6138c2e18009127a1e0437c83f50c1e10ec3128e2f093e1c84376823927ea1af449780d910aa370a42dc5a70c46183c31283e702f6381c49981928e031114311859f0a720fd43de860f087605cc007861310761c0441291610f561dec3be885b10ba081c1408cb91b69216e29c844506761af449785c1196e160c364869510b52176222853907ea10ec31280d900560a547a185c511de253c2928fb50d911c0641d84450c46167c29c83f50c1e184c2e1849f0dda1ad44978db50e0245822cfc8290b3d216e0a4865090b33d5c3284855842224242d248518dda13e406a48398e6e3e7c31f45158d22162c2c18ed10a2920de08c83e6827b075409e482f87c21942416cd23101a0bc43fdc2eb07d1086618882188fb70e0c33786928fb320940a547058b061a4499845f98c7e127c307823500960894414867e8abb1cdc31f437d846a0df2253c2d3094d11ce2ab84730ab9131e2588e06814f3c042fb87fb014d11ce138842307d10cc6417844484fb20a429c42278e6e162a0d6c8690a3e089c6dd414b8cce169a052c6570c75003e007834280d7199c31d405d8ec6006e297864c801f01743b986f90e8e1fac0a5844503be003c40d814b0c2606b41f386f90e8e1df43bd86e70c76189431180a50bf20c6c18f83210c1e09f450b8a15143a261c4e089cb116a1c14198832f01b200ac239849109260d1414a8485124625cc3b18535098e006c24f806b1a651c1631d8669005e177c024878d0c2a162c61682308bf31be441687468b3f209c3a3453b8a7e0fb41ca427d9c0e127a052c3e70c2620b4311863b0c4a0c7c19080a4846318fc395849e814b112c22485cf0f8e1a044258a15139619a41a2829512460e5c14185351919003e37c87470296111430981ad07ce1fac3be877b0c7618943b9849f001e171c2e08583014a10e40ef86230df6111c224844b046212b43c6882d038a1c141c280d711ce28540938d5f0fb603fa118d1530fe102963b986f90e8e052c22287eb03be02943078613035a0f9c24f8e07142e261c49987f10c46003c2e08583093e08c4139cc2d103108c637c87470c261df43bd8625095a1e34139882c814b003c0d683e70096127c0a584450c261be43f587470efa1dec31d8773068e02943408853142e24fc11883550e5618fc07788270f7908c631d849f0c4a08e42cf40ef91060c549608d22814b17042c185c50b8e1b9c3ec877d0c761894052868310a628544e580ef04720ed411840ef8c761a0c4298a17138224fc1ae8d330e5203a407784f30b1612b431785f8814b1f6431284511b5217042e2877b0dce34cc39487010a0225b44b8897507b60dfc29d827d191a23444e8400f835a0f9c24f86f90e8e052c30987eb0efa1b9c3b98925142e381c1f3863b0c26111424f804b1d921a04341867d0dce26544df8925139a1f640ef8623088e11241ca8391123a25bc052828303de003c69987290a0102961ca89750dce32346b9800f098e029469947d98c7619e42e18ec88e0b33443fb827381ae0e147218daf00620a5438283d70bbd077e44193b482971be430981ad0fd61d1c3be877b0ee620bc0a588270a721a4431d83e70d021a0c30986e7093e012c3ec8883106e285c703844f0c1e077c13948378c261b9c1f3804b0fb2127c49989251e86171c41b82c70e5618fc18a8d22906f18941ca864505f6081c7c047d98c46372c22083f5142e28544928f43129a171c1ec827f050219121f0c6a70c16007216fc60f089e0f2c31187d9156d052e30986f90e8e06b441783e7093e012c0a588270c1e1b9c2ac8a171266113c8728a1d0efa1dec312853905be0f5c14a87011f01) (ReplayFast.packedGroup 6 0x16940f283b5064245720f2c1e50cba0e8a117c625093e169c3c0877f0b060f9c1f186ed1a6608cc117825702261c7c10b844b074a0f2212bc3e70c4a169c3c0877f07c634cc11785c10d1a095c76480bd0792085a1f1c9c31382286404e811287930f9c22584490b82169c376862507921a4c1c18397013a255429a8a150bb2132a1e4c66f0b4d0e962e080bd0fb6095e04e868d19d5085e7038a17143a270445a8d3304aa095c41e849083ff160c24f86ed0c4a0fe42208dcb142e28744e088b50e3e19bc19583290d260e5c27e8d3304aa095c248407f87ce169c311807f06e2111203fc65d0ca20594326807f0746153439e84c480ff091410b81ff07ca01fa1b8c6f906e10b963b9800f00da034417088250b4e0b9422283a505220f9a1d2c6f90c46012c1b8cdcb142a00248ae42e58b0620942d3849f03220f9c02582e50b160e94343837114910e96328815f0c9a162c26787370e2218fc10f821700ea151c1d142e58b720acc36f86d9102a31fc31a82e5276200742c9865d03010e8e0728650852321841d287d705210c4e3188c6d230e1b72170c49f01a2003c3b98747091a220442282e1015616c404c88810dbe1b648c3863510310b86246849f0ee6003c3a3888105c201b42c787e705662062170c00f0e8e123424f877311020c4a118c231091904ce4408d29110216e48ca830b05c216e4440882706d60d8c1e4813318990c4e39587290c7e162c1858d2885d720648b0422d8b1620ec103c72922c107e61f4844483bf1a1c99e41b58c621e4a089ca17098d03460da800f111a01b43b981df108a169c06886df0b6e16c446a84b9096e0c4c18683a300ea00743d1810f0cba05640dc40d183be1dcc007888d108a1d1c0da806d03b6044c22280d108ce118c2528d2281a31be48ae8613093e1bb40ed84ad03b206ec44688450b4e00241ff88e701a21b640fc863f0336162c11685830b82081a0fcc1f90c7903460ed84ad03b206ec44685b90b6e162c03a819b0626034431f42db8a56165c771422d911a16e440a830d1afa4ee402a82b3079a189c36a41f98c620e846be825100ae355c03a41df83be06d4007888d00da1dcc1e6822d03f218c41d08315050f35f402b8e291a4508b6231849b1a4507e603681df001e22343b981f9101620342d8830d0952005400e41f98ee6003c036863f079a127c4468c7f03f20c3440a85b9044d07e60fc81df036a01b40078773003a3c4c0898445095a184c24f86ed0c7e0fcc44685b113c61b7c0a184ab095e0d948f888410b2606042e1827d040f035c1c486bc83f306d4007888d0ee61d1c21683bd0b6e1c0a0efc1b5001e1dcc0ef85b1040d077e30987c50b061704036800f079a01b4007877303be14e42158887084e07e43a34207911a1c0c36f41f9911a32fc405830d0fcd077e0da800f03be11148b2841b0e8e094431f8113111a076c68981f883bf0cb42c183f300da23540da800f111a1dcc1e5831d27ea260c49781df0e8e227425681db07460b6c6398313003a10d40828e590371077e1f9888d085a16dc36f86d903b618f42568fb10c7d06d60368773001e2234055849f036a007418688150b721b4c2c591bf0ab902ae2d880aa836b127c44686a518fe3e7c15987b88227003c446806d0ee6116c1f18113046e46641f4815f036a01d4189828709e200742cc822c836b116c08983e9046e22342db82eb003a1a5c0cfc5430c99044e0ef819108b622348b285b702260fc40b2819f14461a540da864d040e150c00e419f8b6e22341b2836b095212ac103819f0dbd0946446825087c71dcc0ef83c78cba169a103c30d05de20420dad1650b6e116c44687cf06d612ac4d485f10dbd067e2db881126761f9a089d1650b6e105c22d888d05d60a6410381fd033e0dac2558113036a1b7a175c30d05d62042103c4170532013c0fe86df09561f3a036c207105201b2116c5930c9907e6113849e83cf11ac25b406d8c1e14e42ee84e307ce01b400783e3040e20942d3804b0c261e043bb83cb0c4a079c21c822d078e12b463c89351386273c24f86ed1a3a17042c186950ca207e43a48c9b1a65123e0b2869b0ca10f1e44681db07860f1c00e869b046e1b7c2db9164878f076c446830d197e4fc21e1c5b10d2e1b7a116c5dd09c60f9c30781e708ae115421c853900da003c1f18207104a169c3bb888d0c2618943b983f308221a4c1c18573045a076c9a5801d046f05941f5422d911a08b400e84d103a60f1c25b422d89c60c3441641e78ee6003c1f1806d040e177441285a70eee0b2c30785390636138c1f3804b0c261e04312822d046e0fcc208884d044a1a4c50b893f1e860d5c1e184ad13de03ac0f383968787223427183e710c617e2165c539111a183c33f8373062a12b4731846b0d5108de18d888d104a169c3bf878109c60f9c1168c79067612b40ed82370596170403e85830d2a1b72165c31b200d08de3798720845b138c1f383cb0c4a24d449789cf198e313c42983550ce607e43e2890283f3205c2e385c50c9a14bc3b18e1503de07e2103c06d07c61dcc3a381df0fd501b630985dd09c60f8c307800f0ee6188c37d859f0a721ef418d83c30e8e12343d587eb0eea1dec3be8881108a0fcc21185b700da390c4978c4f12060d5c2e080e90b061a542fb86510dbe01f49d8406d8636))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc256831b00de1dcc33f87bd06da17cc41285a700fa18ec2e88097039e075400e8d6906121bdc32c81591406331c7238d93030a19cc0c485690c9905662d3883f0d8e0fcc23584b4812f20940a5807d0ba2169c29c806f0ee61ef41b68097142a342c004883f088a0fcc0f34097904a052c03e85d10c76169c2f981e3024a14e418d806f0cfe1ef41b68e47012e0c2400e8185096e05642278445083245946b485690dee364c32c82378ce619320acc63b2136213c30986730cf235a40ac8650830b1dcc21c846b2136213c42683ed088a184c33c87bf06b60e541ff8d5b2362250c6b488f5123a2824264816d12663e3a04bc63b097a12ec161843908d6213c21a86730cf20614328407d904a169c0a585f303c6049429c8373095a01bc3b9867f0f7a0db40ed8097003a0c241ae8a1500fa12cc21c823680fb0db43de87730a7220940a585a7024a0dcc25681db00de025c00e867f06120d7450a85f303c601f41c7844480fb052c41281e30ee6169c1f9883f141a280c504836d0f7a14e40928373095a076c0378097003a19fc184835d142a0b1c2f9831b083245946b4856d0ad21bdc84d8d930692115c33986db0bfe18ac03e858319a624947a1865d0dea0604322814901a623221aecd0b001220fc22283f308ba12ca11bc3a51099025e092853906e612b43de81db104a169c0a585f303c60c6c03787730cfe093c0c78397012e0fcc41f8a09140624fc66382370f3235a48b28185088a113c4a1884f1ff63c641f68673072206e448880e914620d7211bc14b104a078c3b985a7012e0fcc41f8a03198e0b0c092853906e612b43de81db0be60c6c37b87af2136364c2b683490ce633cc36d858b0bfe18ac03e858310a2127a04bc7bd0cfe0494037853906e612b40a581e30be620942d3839703b60db4a3580971ad201d437b856d046e285468583a90d8d08de7968d93088a19cc11b86db13b218ac2c140978f7a0db4092853906e612b40ed867f00de052c0f185f3104a169c1cb8097077a28541e4862b009e0e2c8c280be8793160c1d28c4714920f1e11b8444877b14e400484450753197411b43a58f76127a1cbc46b088a002450a838f9e32127a1c5c10706e318bc71a414b904a1ef403787150cfe0db40a583150f3e21dc0c4415b80a6363a0a5c36d0f7a19fc03781250a720dcc256871502b6076c43c84bb0612007461787850dbe15b42de406f824a01bc27186b106ea20941e3406f80de052c3ec42e580a6026c284862f093e011c72e852b1d0a0bd4718859d0b0e1fe40c0800d13b9052e0a581bc80df052c092806f06ea0b867bc90c680e7014c2d686351d0a1b6a037c1e30296049433f87bd06da17cc29c863b06e612b40ed806f0f4e35a42d386f70126127c170807300ea16a467987e280e71bb43b98073061e09f40f0865d00350b8632e869680df052c038806f104a1ebc31d88250b4e197412a4291885e22220a5c1250cfe1ef418a879d02960a4429c863b06e60cfc25642918cfe1ef418a81251f360dd419f8b44829719fc3de8315013604940a58f9b06ea011c141cfc7054909f621c844f09664594222425790ee0c547cf8e630a610496092881f054909562a8822f8d2e1932109c88d085a10bc20d87a50b6e49548ca8a8b077907fe57683a8824b183c0ff860f1f3608bc33f81250f7a09543ce821284ab028c7cf888304250496092826a8147060c18a80a2824b04945b14233862a026c023422f8c1e07fc10bcf9b0cfe1ef437f93b91cc21e0c0c141ff983e431a0f2c15f000906f6863872d1f0e2d220d5c32d07160402071d1171ac62c3c1c6885681572dac0c88b8280ff11ac1f5406d89fa0e5a015c02b0e01017621183ea805b3ac451e402b80da003c170802b005a017443a829080bb0f9c025800f00da034417088250056184c2d38781005a18c4256877f0df2127c3118625078e01fc49989c10156017469984f30bea189c41e866f0b16169439b8909105214e429b8d87201d017631280e3139e0d1c1b8805c81c72864258884c80bb193429786ed0c4a01743b18923123e0b440f783451222022411e840d071e06f2055c61300da0344311849f05c21dcc00788250b4e00ac0168631095a0f9c02583c700fe24cc055405d9c2a0172043c0870dda15fc2be8d330ec638540f783f9088208f41c78255092102ae2b986f90c9a378438882010a6e457203fc77f0f021bb431289cd142e044c3378dcb109a212c2b980870afa1a4c22283df0ec6246c1388e15050604ec69981f307e626fc3fb900f04f900b641285a70cba1a52015c02d00560f9a016c2e1104a04642d3402b8b061dcc007806d01a20b8441285a700fe19cc30986f9093e18944238e21142e22ac99e866f0b1616942dc802d00561b3415988150156038a016c99b0fd21d32015c583093e388450b88ab267a162c2dc8623068e189401584f31fbe181c0d5402b849e388450b88ab267a162c311866f12661704764877f0f020d1c312852b00aa045c0d584fd105214e4375866b063e00ac190802d068106ae710866f0d26237450b88ab0b823b242f78217017a112c07d407f8c26003c03680d105c2209431182e510ea0f9c025807f0c7e127c11385a707ce18fc0ff84450b061dfc3c086f9093e1bb431285b9045e13cc27e84ff0356044c272871f0cde) (q (ReplayFast.packedGroup 6 0xa266b384ac849b24f41268288818b0c7c06242e3807a11e2170ca93251108ce1198b8c8597152c00280218042059460742c598de0752161c24704d10b063d286410b320aca152d16317690a0e41889f1198e4a0c3438b8916e62edca578dca82732d04343813884d7120c1c9940484cb11bc0dc4257870e120a126c7270cc5090e1df8aa284672f7c2208b76845f292442586791765088e33a8679178108562a6822e842733dc5348bb283f302b45f541e385ce39320d9c215048a2bc41b3826503660b8c24041d58ffe1232046c1a3011905562218154839f1f745d241598e9e00ac3128759060e1d6a0a5c60f105611120a0c881047e1564092c673275d044641d849f05d6127c013863f104a1cac246407d8aa21932037c02301363ecc14c406b8a961dba010c15f040e32f4072401180420504024807d00420504348863b0022138c0f1867f0f7a01ac18a853900de052c092836d0222014c0518183008e070c4078243110616742da85a702b2093402541599096062c50d8445135a459436581bb06f1044603e849f0022138c0f1807d02221ed42c581cf00420504348858302b20492088c07d0b16073c01081410d22004427181e30b060494088849f0096056627c8e0d115627040ac85ec8223050400884e300fa1ef403581e300de052c09281110cfd073e03e802102821a4400884e303c601ac0928539063601bc0a5867f0f7a073c40b80a30306127ca0a8ec90eda184a0e7c1cf02820044271807d0b16205c01086910c76078c2c187b51096285c4558609093d073e03e806b0f7a01bc33f8141062a203c87f876b0f8a1bda0a0c7bd00d619fc037912100fa1ef4035836d0cfe052c0cb81db0022138c35482130b4e14e40a09165088a002450a92550872078c3da82f110a6007433981af0ca105661a58722828322348e083c308d5004633f87bd00d601f4037814b06da00442d38883038605040ed81970d5210b41118212828301f401087bd00d600442d380290dee1f14092853906360562008c07d002211143de806f00d60b2c052401180fa00842c187bd0cfe052c03781250a7201ac05f81e30d0e004205fc315017d008633f87bd00d60c54037814b004202fe43b87e504ad00860ea867f0f7a01ac03e806f02960db40fc849f039e008440c826a804318ac354888d03b60c547cf8a3b067e303c1d5804f017e17ec0a080210a19073e03e87bd0cfe052c037806b03aa07e40f18539024a073c08842078aa61daa088c3150222203a0e7c0290c76169c3da8c0f0fa6062c0e78107088a11ac10381b90cb20592103c63b0b4e196435341118052169c18a853921fe081c03885ab022211140c587b514e1044618a846b14e2303c4008110840f43fc7c988010ed507e60f1807d03aa049429c804b03f211140c5807d05d6127a0fcc07d093e07542c5820700fa01ac3de806f0cce0b2c31d41d58cfe1ef4035831500fa14e4037814b024a0db405181831f3e011c81a880f282a090ca688877110608cc2da81e30b4e025c8aa876d009607e40c5c00921f9025e76c807503aa025a035c07d054a169c03588368127073c1c5406b80fa1b4403e806b012600ac37b82a50b4e17cc0a5867f0506014c092853906361ef41b6818b1b26199c50a863b1a16076c31a854105821b1c7ed916508be0ef20c5ced900a614e431282c30b061a4432e85c103b618d42a08e5d1fb601d424f94710316146c1e342c38a720c6c333863b0583076c172809680d701f415285a7029619fc141805300de1ef41b6806b0ce6199c32e863b04c2076c31a89a1241e1942035c07d054a169c2f9853900de052c33f87bd06da127c3dd884b142a002403584450cba0982152c07d0be620941d942918c56079a141c07d0d4509f61878417051a0b12130c1db04aa11ac130841728d509860ed82170a96459406e8074842f4ae400e869b0c9907fe3b5827b0a9601d20f3c04f04c1070e0518f9e833b076c08dc073012d01f60928375222e19fc092837502961ef41b6831500fa153c5a290eb0e12343a03ec12506ea1ef403e8b51085a1ef4441867f024a0dd418a8d11050501f609283751f8a04941ba8217050501be0a5867f0f7a0db4037826b00fa0c5408d819d0e7e0a920dec65d078506761b687bd0cfe052c037807d062a046c2c581c304d5063618a87a511060a420acc515093d046e029811b058209ba0a5c1251f361e5429c407d80de01f436840dd82be27b40c680dd0aa6001203ec12506ea42cc037c12500de0dd43588b5300fa052c3c78f72829701f4092806f06ea1ac486c407d80fa05640a582a482b301bc09283750d622d4c1b687bd1f3610e42278b3b02b206163d681d50832201a0acc745218d052e092806f06ea19fc3588b53089e2cec7cd87bd06da0b8402983150f5a011c0ea841906f101f633f812500de0dd47cd87bd06da01f40de40978c5e014c1b8838b028e00740ff818b06f101f63588b530ee60c543ce8b51109a28543338d0b168a20fc1f9854e80df01bc092867f0f7a0db429c831b06e612b40a581e300fa0c543ce87ad0f3e1e3c2d381d504fa1bdc25686250ee6025c235844500120ffc6ad91b11286285448b8a09033a0a0413f884d07da0e543ab83db1249025e0ea83150ee612cc1f9883f1406331c025884c80fb052c0f181250a72) (ReplayFast.packedGroup 6 0x2d0432d8995147a29a405e8186812307e4413882502a200b43c8937111020c9442284231d5616dc2ab83f302a227c46638ad7003223641ca8975070627cc6688ca513fa22d422c896107961d3c892865f052a1c9c0678bb51c8229240c3871b00160242067c04f05e61b7c58681bb01ae35dc129402d904e20940a889f108b227cc3fb8cd103f2170c3c8888117c212545a483250cbe10e442283f30846033c016850e819f035c06781bf04a500b6127834b161e2edc1d3802c82a71944422814907b904ce4228423084a16dc66d86e30db207440278c0f05661462011c825004503263fb91bb1329008e7cc88250a7a032401180a71902209c755910d18de04cc302861f02a61c9c5da814f1619054e5db8b0f029f407420141338b863b040a889f31d4631c2064c53d014e32040648c6f023b189c63688810b72193c00e846d0dc604cc3d288431c2d03266408827014e008c63780c906da09ac12b84951d1a39845a58b4109e6181434384288193008c4138c6f0a220f2c0fa910d0b863b040a889f313e233444b08995198e1164652831f064204743938bed176e03243438e411a3611242bd8152823b2ed4a558a48819309248b44023814e32044408827023a1a541738651275e18c47ee8057276217f41e186df021e00742db8555004603243a988451e7a20241618eaa8193220406493ea823b14f408e8827029e05440fac6050229054641882b70929053e41389f313e2253466392830ce6194400b81490882372c91d90d8823b320441380a71102032424788450846143c29e83f30239050644080c9108a108c2db848f05761a5c099801c823b16dc0a0811d04ae443208ec5b7048627c44fe8cc708b222d408e41419a520aec405830b0d2e1f9a08ecec10a32047421c844b0892053c33982b9109638845db8a5b16920504829414f8ca219342a184c482831f1c42487c110de0e445db82f90189047642781f50925032624787a51086057c472833f0ca1029e64080a707ce1bec06488250c1e209c29c831b00221e443a786231102123424f86e5028211141fa811d0b863244492881d1592149468e814f12f6253c50b88a504761b241ec81251bb6054407e84c91242238a08ec4450c1e209c29c831b0f22047438f894f07b209ec13881cf8d36096a0a0c48d0dca209c29c831b0f2222040fc93710b86249440e8995142e25144c7835701d204942c1804f1a6a2062092c68703be214c2c587b50565032641280a70c26183c1f3862319021eac24f804b019211140b981250b0604740068a1502810496222860f110217046ca814b047e12b433985b909110326053849f07ce320430786fb1102209c29c831b0192160c08e85c3047e049487240c9814e183c1f3848d104e14e4395863f06361bec2e0823f21ca1a1c1d440a7904a3e6429e8c8101920474147882700221e443a788810fd2029c2b590c9039e0bac5b08b630dca25a20e7c01112b227c4634910d18e24f9417a8d29039d0bae6638c4f05d6235c1a840a780f21e449b8804f023a209c0088447064a20c46348da30b8644342ff831b0c6617dc4ca80e906ae24fc50b884d0f6a1c4c57c8ba5014e2c3a192c791110227c44fe8cc7116a21343da83a485d7331c6278019054b40ac1bb428f904a3e646408827104a032408e853d00f23b040088447051e20c42ff85c3221a0c6c4ca8632851f27cc4f88cc7109a170c9d690d8823b220434a82e70ca24ebc7ee835d0bfa18ac3a440c9904a3204064882700221e444408243023a0204640882713e61fdc00890c9259215ac4f88cc7129a0fb4427867304f604e45348b5b176e170c147427b8f2222044228859002d047608e808083f31e4444082cb27d5047664080c90f2222044138011048627c422c8cc703f24c9c4228423059609ec15987b5064a292408e427b84f6111c75b427b96b2077c5ad424390623aac2ff869d0a3216e402982db101507e664080c90f222204427884d0ce61ed413d82eb14d20acc15240c9904a3e6464081f90b7222044138011072e03244f88243198e0eac941867305750eae41383970022032412181f907523aaa064c0c9208a1d52121c01113e2331c8f482430d0e1a245258b5b176e170c223828e875332042dc8881091e3a8415d8697003a0c2c688881308461fea15dc6d90dbe4ecc3284283910217fc14b869c8193411415f80c883f307e441380110a3220c44f88cc713e625343fb839723d20eac42683a921b24e9414183f505750eae6479326875332044138011072e146441889fd116a27c4663884d109e1ed433983a914d20a921d4c8810ca2057c3d283a5908a0fcc21184910b6e14a21cbcb93171e2e245ab90bb16790e3e34a863087172d248248b0e870f454c236840286f3095c88b43758abe21ea1a4c5b309d20d22064cbb7264e032442643738c460e1433584ad05e618fa1b8c26b05e63a321a5c34b161d0d7634a85f486970bcc59642a9892e0aa424942898b06170434e828881db160c50b88ab1266261c34e84ad147a197c06b8d8101da161401740b38b8221340478fc301650d262a5857083e307c411e42498492411219fc69700390c3e15d8dca8613294400e43078d36007207ccb2305e62d6205cc68f01f202e2175c64d0a96154c21180750746057c4f642e78d2a1932172c4d70189))) (q (q (ReplayFast.packedGroup 6 0x184c011863b0c46024440d85c50b82171c3828135068e209c29c8139095a1cac139863e827318940e2838501ae054409c8e211a96285c47489330e5604b428b84fa82731a04341813882a311243958e07142e1ca42a4413981ae0e141ad864511c600c407f8d46826b171c2e0881b07ce008c31d86230c4a32043f486fb0c1e00bc3958a17143a24fc45a8135022e209c29c80111aea38bc44f823907b6237c49480fd03820aa209ac60f1036188c31284ad02c60714112889f055208e41ed8928812304741f3804b093e12343d586130046003c31d8623017a17844138539025e0d1c04884ad0272182c09a87f082733c043178818812318940ac81391c42285c50a88e912660244395815082b3035c4ca890311ce260c497872b0bbe054626e84fa82731a0c34086730272112400d81e082730c7c19083910c8a238426c80ff0122239c4cc412f87ce183c74b802e817b18ec31285830d221c140f58c1512aa02f450b8a151156272c3328fdf214e1d6427e81f302e104767cc853d0046047461d8617104e054208ec11d13e2331c0978be31c422f82097c023023a27c4663814319021fa40978ec1027232d209dc53f132a15e405e86cb038a071a09cc9fb135a27c466389f3068e3884427884b083a14fc52d84390f8e0d6c1ca88e3027217844138b4902763aac8a98b0e8273331c42587c71c4214fc20e861708b22edc23b85c10271050e5eb8e2117a904be097922113e1030e9a080c316c104ee4fd893b13e61fdc1764139932a199405e81c70e7e07142bc86ca823b047429e412588a20d3208ec12501da1a0c3408c810fd2008c41380430c2e3d2c4f889fb198e24ec09c811d29562f845a3884d15ae10e41c888bb1d56325c39a915300a22c3426d91d6823b008c64087e901da209c02186810d060494760813b196a3d2c4f88cc7109a1c9c224839108723d2c4f989cb0fee185c52d92b3169219a4239811d1e0d04ee02181390d06212465a87c10f92121409d41399e9627c4663813917c62f843f78b60827304e40a18727264d052622390b1264d050e0a18b61018621320a1cccb02831c9c12e413b924e3d2c4fe88b51d5631bc3a08c2d263e0aa209cccb510921a0c3e087c9090a2d8c493837b0d7627f445a874102671b14154412581da19f40118bb50e4e476a08ec3530efa206c06284d9012103b60118c3a81cf16bc51b40a781ce292a017c6fb109900b630b8b8c8047320444080a70046188c1f3802f0f222094413848d0a72127c37280ed088a0c741fa811d005a170c31c881d0c7e2294179900f095900b601682e70d2a21143138fdd0ca2484c2fe411d904e14e422283f5063a110424f86e50f2222042c1871f0b82253c50b8ea307b2263c1388125039e09ea076cc8100460f9c0178791014e22049b88845084616dc08e858301da180c14181870b1504764408845084616dc02786310a1e1b7c8c3814315b6069c1b2825f102903b63c881f9093e209c29c8825091a188c440884507e6108c2db823f05661ed4607818f01da18d414b40ed8b861b942568803095a035c1c285830d0e170c3128321063e03b4429844907ee39044c7865f19a21fdc0df8340805f008c1f38623014e3204440802f0bfe127c0258133023a111409d86730d0e1b642c185b903690476011849f014e320441d9161023a3204053802307ce04cc01785ff1102160c34e86030b1616e436c86e30506075c16041338c4604e40998444805f008c1f38c810c46029c440802f088a127c0258139027619cc3438583275e08b209dc5c30c261bb422090e510a6197c194832b142a272c0ac41398c26127c376804b0056209c29c831d07ea04e417386950a5e18c43ac84ad0c96273209cc31d093e1bb422085830e3e17044a789cd21ca48ec3ac8673029214bc0c0402f80460f9c64080a71076458424f804b026600bc08ec11d103100be2e188270a7220943d5883b22c2184c01588810b061ca42c585b9005e21142118139142a292209cc9cb012211343ac402f8b061a1c4138539104a1eac41d91610f4a210c0b6802f131e285451e885301d210e41b583e903fa078a017c02b0b061ca42c586870b86184c31289cb001a2614048872b214e0eec19084d509b200bc31f827104ea0edc09d83e9072a0a6c21c8cad051104ce24f883b22c2050440c4091937233444ca83330e0d008e01188250101008e41280230a7900b634a83131089008e64080a7004600b430f8825104e1e4444080911d564434127825704860d2c1798174812332040538023005a17fc30d81330122187c41288270f221d3c44087e913e627c44fe8d050fee253466388b50032033c56b88d9072a247409c909d0882054a09cc6bf167604e459f92fb08820dc42dc87b50a5205e2048c825104e1e4444088450122443412b82430d2a0c4a048c9f313e22534663809082673204011879126e217fc4408132830f303c159402d904a14f464080a7004600b441288270e9e1fa40a889f313e227f43fb894d198e22d40488019019e2b5c46c8395123a005c220910d02a70c741fa86431ad5033e9598b7b16920ddc42682cf27c902463c88881002e11047e88dcb0ce61ed47e98152805b209429e81f90b860f2c41288270e9e05444f989f112c2331c22c8019005a236456b839512ea024412b83711d4e) (ReplayFast.packedGroup 6 0x341d083151106398c79a88d5096a10b42da8c6e80c3009c6374031857e3b0442380310e4e52aa018c6870b921c9c5a38ec716f100a60068c81005212343d58061093e00dc2c185c119020034014861301a2211c3e081110d22052c0778827031a00c2030cc81001a00a43d5848d093e00341d080370b06170464080290c260c5444187c10e5204442c586911a2210b4687843908b60cc487240318c1e14e40088583095a03cc18d869d01ae17044ca881d1fc6003c4c788a5011a113c515803106760a8c2534037904e20940068c81110600dc0c6806118de00dc0068c81110606340ea80618126070a01bcc81006e02046408141058a05240a987a502da003418a88831a2210b4288878d014a0564075801700c202dc5f08b611d7e1cec04a40b7a19200443d2816d1d82310407380b713e627c44ca8cc724c61c9c5b18155161d0186760878d091a018425640eb87421b0c25e83e11c361942030c539063a012c24f863b0c4a093c008860f01d617140aa806082b300340af92c1105d055618d80d70fee31e419e8031055a0f5c332829480c3113c49e8a1506aa01841144153801a0c5444181339a22465a052cc81058a052428881410f1a029476081410b86054c099865717a62d149f18b0b18f60e344a941538b863b041278011221a03d40a8c72717aa2d8c0758b0e814b05040524149801a0c544418d11085a1e447cf8f35181e349479b851c806f00dc006411f823e2d2a0a0cc81001a04e60138c6f02230444006412983a6119425d40eb81ae0c6c4b1881d19aa24ec45286650cd2177c4f7820d087a004c0758128826b11ac25c40db8c4e036a099c00d0742106c22d8a131bf62bc44ff8e1b28d60a62097c38d1321024e084812f01263a540bb412f8c5e30aa08fc38d1621047660691d30e1d03b61f0807d80fa19440b2801c81c7186c5d440db98da141203bd391020100e63a2872d10622e941d780e2805b0e5432d82fa804717045a0400d904a0032007c90f0eb5003600784e3001a02940068023025e003c271800d01ea00344138043106227cc0118479001e209c27185c3007a036c6cf81ad132a195c9f14023801e0b8c00784e30b86003c41386b1001a008c08e831b005a3b044ca89f301d9008e00784e3108e209c358800d00ee170c021883113e63b044ca80390046432203bc575008620c44f98ec1132a022c18d8076807300e407ac65717a500e632b8c8a801b003c08f800f05c6003c27180390c261eac01588270d62183c18d80110b8612343118625093e00344818963120224f4497897d139e227c32f865b077604cc14a82fb08620e0c0aa819901ea06841aa864904720f52099c20d080a36d201cc00f0072047e2c784788073003c171800f10d6047c34f9175198a00e4099821d08f641c40d48cf118dd04ce007811f004611e208fcec1104e003c358886b108e15d423c81fb219226541268eab18de014c31a85b91bd60b6c8048743013211ea011c8690b41003e011800f023e0292097c24b1d55047e011800f104a195c61d40fd86f601e2076c6bb1875003e412800e80bb1aec4fe88b5025d003e0078c81004603b4311863b07ce123402e8133088a11044138539063a0cdc25680fd023e19ac31f849f109e1b9450b82730e3d047e099844507ea0c741f384410c761d3c24f884f0dca285c50a8a1d126624944a688b50cd20a9c19c85c714b903f607680230c760f9c3118c81001e017409984450882209c29c8337095a123433986911e0218bc3ff405d81da12341f38623001e1d3c37d860f104e14e4008831b01fa017422283f5109e0b7c50b8a15143a24cc4a688b50cc236d472182a71c16047ca6c405d9902003c3c882cb001e32043c88021026a01748fa867681fb03b430788270a720c6c00886fb091a0f9c011863b0c4618940078c810fd219cc3408683093e1b9409a84450fa20fd407e894f12ba285c1ec84911b960b5414f81a50bc904d63c880210ca103f649f892508a2107a076c53d0102320400780fd026603b422082e081db320400780fd02661d3c0768617026a209c15b89f313e21fdc4a68cc7213a279c29d891d02a6449209ac0ed0c2e320400780fd0266008c4138043106227cc4f887f7129a331c5a48b7b07ea0c3c7e841338f2200841658a5108460fac1f7846f051a007403a855103c9047630b8b5e81fb008c6ee8081001e1d3c64087e90046209c02180e7106227c46638c4f023a15ac86480fd171a2e3c5ab8b3d16de2e44372835527ea412c6af845081fb010c61d90c9106227c46278cc713e625343fb80e706a214fc1f680fd0f9a0e5484e891d0e26054c4ca8b3908a20d5208ec11d0a7904be3408683011224b4099411d801e32040118827008620c44f88cc702921e44426884f0f6a19cc1038af9074503f65f08b6316f605041bd83230e1e27c43418091998e313c152402f906227f445a89f1198e27cc3fb84470fde21345a487c906360a9c2e7400f904a008c08e863b0cae04741f38613091a1eac011800f0c76188c312849f0096024430c8601026a1bec307802f025e1cac50b8a15143a17142e385d3137624fc4e588b50e0e429c0f482a107b60ed427588df123e1b5c6ba8e2f01fa3cfc70a41358c7618542c580490f1a30b43f8412f904e04bc29c4091823a0f9c025849f091a)) (q (ReplayFast.packedGroup 6 0x14ca00ac24f03ee195c3338062801700cc243800b07960054024883113e627e44f88cd11a16270c6638459014e011c5ea8b4502a22ecc2df866f0cda346c32e809716be01ec57f8bd70dda00944f280b3066a2a1c062407b8f1e01ea04bc83113e21164663808f13e6342c33787f701063f0c14588a680f7116c010806f07e21ed43b4811d1095011e00a8047009220c44f98cd1014e27c422c8cc70cce054c0a081a9015e05b4120841d069e0b62023c00b002a012441889f1198e00cc02386670439011e22d89f1198e1e3c32b806f00421ed49c6884b0a96047200ac00b07960c54019807b168a005450b8d0510621c74277878d012e02dc22e8046802b002c03d801517ae2bfc5298151168a2f542438033028621340d18439012e20c44f989f913f6342c4e1893b0cde19b40128359052a23f40e5809b16be0c6c04189e507be028e1eb82391a65026e1e5860d14da02dc63d9376812f0f2c18a861f267e1e3405b83b9008e028c0c2809b03aa16d404b401580f605445a28bd500661e3c056883113e2331c627801516be020c1e7865d0bc218b421c806f0faa03b2037c02126361db43b581ff040e0a4c2a8841901e900563c7827d08b607a400a93e7153601bc8b240ad87960c5430f933f0f1a02dc02380a3205101ee2f080330c2e20c44f989f913e2270c6638c4f0cce05e488881531abe01ec0b886ed1c42327c7038683087202a40b6831b205604944ca837f1a6617144b887330a0102a60f4801527ce45942a6850b09ce134a03dc9f1198e1e3c32b802110ba212c3da80ef0ed9005622d860d017d002e00a800b00f6438c024883113e21164663831d0cce054c0a081a91fbe212c38d905280f7199c667401597aa2d140a88b77001227cc41884ef03d602b45af400b80661be400a90e319de199c0a981710c2e20c44f989f113f61fdc663893b1abe412c4f38e0701120d6c1c881990e66242c47188bb0016052200ad0e300661e3c18a86f9002e0c7433381530c2e20c44f989f113f6195c3fb894d198e313c49d8d5f2096279c044835b0722242c47a88e3117601ec1d0800b01521f4c60788d50029002e127851100a2002a03dc16d03323b2c623898b00f5002e18e85e1049e0d1c3598159209204bc6d783fb01fe002c1084235846a208211fcb4b265a08145c942318e6a2c6a116c15304471cd409a421d82a606a4710817083ef2cf45a2911116764b3c0fb420d82a607f6399814883f7123c0108255061107e622d83e883eb1a2c42741f3890a28a41c141eb801224f40c587191cbd07a653686c305d10036006876483cb00341e841e3801a1ff20f0c00d0fbd075600685cc839f00345174191801a06420b5c00d02d5007e006801e838b00343db41c3801a315a0e0c00d073d06fe0068406828b00340a241b5801a49920d8c00d140d06260068188835b00341b441a9801a47720d3c00d1e5d069600686b6833300349454193801a4bfa0c6c00d1b55061e0069286815f00340574179801a29aa0bbc00d0c8d05c60068bfa82db00345b54163801a169a0b0c00d173105660068b1682ab00346004153801a2fca0a8c00d17b9052e0068c08829300345d64141801a2efa09cc00d086d04d60068b3482671e2c2dd411d8ce60602075c88d181e202c40685b101d502ae00689f313e226549fa831b015502d65c68b5f088e05ea032ccc7088e267c42683ed0342178c1e04063801a2e645358b83250e0c741fa80f71b963f441f680b527ca20cc24982cf034a249c181806300ca0a9c7d682d68223111c0c940f582c20072077c29301d903ae186801c81cf00341a140bf8592466205bcb0b0c1a2dda056c78d0d660122052c88d03b631cc2014095801a169c618870681270c54894888d074204a41338247205a013c80b408d8cba022e34a80819dea00d2030c1091d2a100a010c15f14b2008201bc5d50bd100d634a86270b724ebc36d8651111a4ec2019c00d036100c641889f108b2331c04788a680531a542fb4027883204d2006c825004e00347554027846200364128c81001a04e40138037104e00a45e0875d176500a60198c6f1902009c0148031006a018435880370066303400885c9049e144404080f51d820542040c00d110606340e14061806e00cc60680291902009c01880350b9200344418beb17be2db45fe8b5304460c6c373896312f627a40c681c3015900ce6408027005200c401a85c9006e00341f386910f5600cc02482ff031a02fa01ac03d0cae2f7a018c02709c600d44544029804e00dc640800d062a0e84040800d1106147c2338e390739009e6408031001a009c63780288063209c0308037176e00a4018808d104e01847608b631f862d2203fc11d16c10186030808d1d8200a401b8c0d0062004441889f30b862654393808a80c302347608029006e303401888471902209c008883113e627c46638061001a106c18a888301de1e940f2815f1a4201fa030c011108e432400b89951aca0184a578c46811b320400680290f220c54441813318dd018660685bf1aca19f43874031805200346408061190202340148095192a00a40468c81012a02346408093005200dc4138030812b211c637800d0d860e8418a88831a22348c216818d1a1e12f446a8e1b1cca34840c04093801a0e8420d845b1a1d02360148c810f22) (ReplayFast.packedGroup 6 0x342c4e58cc708b2346c3378025011e0a5403388a7090a25ac42682d30e96144401f8b0f1b02259427086f30ec5018e050874a802b00cc005805d0246009c04d805d0066002c0918027044600cc005805d0246009c01f80f70d3a14441e584870df2018c66889cb002a1cd441889f1198e029c4119333164a52d4597868f0d1a213404b85df0dda04844b282d30ec5048e3c7825508d601bc2478c0e81ef01740058033014202bc013809a815f1a54010865080bb002c019805d17ea052c1f38b53170a166c004893d13e61ccc5d785b9015e1a145cd90450e6a18d45e08b370d2a3bd4029865316da150403a8df7017f087c188822b209902be1f3814b0e662ebc1ff80a1017e15d45fe86ed12061af439a892f01ae2cdc64e8b19062a080481a405d80161afc019805d02c6189429c849f088a0c74004898f137e285407a80af0b1603dc2c185c10c0613e427b866f0246184c068804b0dda34cc00782d104f2187433682fa823b223418a811c824700cc3c78539015e162c44681630012285424f8123109a1ed441c4123911a113c026860f0c7e0c541d0811d825200ba07fc57d09bd03de34a85e1006614e422280af02c61afc07b860f0c6212b406b81690ee602d406840f78012285449e831d089e062c3b08e490c5903d60b18009142a256c1ff86250c4619bc23f84411b9620cc24983ed0f9a21f2057c16307fe127c05080bf0b06184c2e086ed0d7a035c01f84ac80bb0174057807a81df20c44fe88b513e2331c4f992cf140a03ac51b8b49167a2cec5a080230cde2b5c22080ee81d7002406d407b841a3f2428c807a815f017400587e90b7202bc075911102c205046678187208a0fd407b89f31fa2048c6e540eba59e03ac51b8b49167a2cec5a080230882181482282b5140a27c44fe8cc7116a279c077c2b1006103ae96786bf0066036c004895b13e6285441885ff0d3a03c42208fd11b96124433987b505ea194c8c540dba59e2dbc8f18b7b147e2dcc3368605208a255450289f313e227f4682866f09ea0abc15587f7198e22d434c8537032a2b5c43e40af8d7e00cc05781792222054c0da8ccf063a02fc0d381710dda4fd4480892f139e3ce439a81351afa1dcc3ad875904f2156c28940bf911a16e405f40af911a00cc2dc8063015e28dc5a48b3b1682008c82286050cde27c46638459011e279c453803b169602fe01781d30d361b7a057c009002d018e4f98831007e1a7202ec7e900ba018c0578fc90fd2002c02e8063015e4b3c34a85e10d7e02fca41800913e6285441892830f2618c407740bf8fd2002c02e8063015e4b3c34a80330f1e02fc06d800913e603d46348ba481b72dbc5bd8a3f163e08d405a8b54817f178435f8017001227cc50a88310f260bcc2b580eb01de055a031d11100c6093c0d240af8016189c2dc805d0d2a4b3c0578b49167a2cec22080bf1696033e3cb895e817f002c11880330f1e2cec31385b90bc21afc8bf80bf21922ce405b8da315fa398428481e6816f11044f8889b198e279c31640af80ba4b3c00586950bc21afc05780cf016e44d400480f512b628545f68b2d17224acc13b80da819f02bc02e92cf0016178435f80170012285494180cf01df002450a893d063a15ac0758b6307da40ac1e784de819f053c01a40af80ba4b3c00586950fd21d3c05780ef226a00244ad8a1501ea2e4441980ce81eb07ac39a8b1d0c621c7457d40ef80ba00cc3a792cf0016178435f87e9002e002449e895b142a02fc2b580eb16c62e441e780ce81d7002450a895b03d6279c5ab80db906618b205fc5b90f1e45fc06d40af801627cc68287f7001232cc0468b6f059a2d5202ec00b01423f2400580a1041a002c05080af111a1a5402e80b7106217fc8088792816f27cc004913480bb002c4468033062a02dc3b987ad03b220142ff805d106102de18a800b111a3e7c69182f105de1aa43c98057106209b413489f3074208043fb8009219236bc58040af801602840578fc8816b1a5412a864d1fba154c2fe810f27a60432057c00b01420834019800b01421a540178017087602b60048cdc8143223434a93ae81371cd43998b2280f701ec4184027862a09444469165105a1eb40ec83c3004d01ee4f980092905017681b93a50141011e44683c311aa12ea017c78f01d5002e073800b1d86002c333822c802b035c39a8afa8017039c0e1824f0fd2002c00a802f17aa2d140a88a53171a102402e8831140a27cc4fc89f113fa3414336866f1a16272c4e18cc7116a02d410282cd15ae20cc0238aff17ae050c37680250d2618841ef890d0afa34cc3b181ef0479011e0a88b45171a197441889f108b227cc3fb8d0b0cde19b42048a0514a600cc37c87e90e9e008431b8a51008e0a2c157807d176616fc8298a770ce6179c18f83f680bb2e34529815104962d7c01bc03706dd00be3f4800b002a185c41889f313e227ec3fb8cc708b224ec4d6866702f244440a981611abe2b5c29f839506b6238c03d85e100ba05c4703802f087207048a982ed02b101763f4883113e627c4663845913f626b40b08ad700f6195c127802100b901ee6af8141035206d40578cc31fbe4cf442586650e3604ea02ec83113e2331c0b08ad70cae011c0e0816d00ba213a023ca5101d9005600a8b4502a2294c1198b7727c62e34131800913e6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc00a802f007e02bc5a98b4121b235bc57e40af81461a742e180af063a02b40bc8153028205640d381710d0e035c376917b0d7a439427f83fd07f6196c1e240af96022dcc9d28d6e8113005404480a78cba4442044c0330016017431380150112029c342814a814f00cc16e865d0139022600a8089014719740a540898066002c02e8627002a022404b809d863a16e40a98161030e0fd42e1809d27ca124c17a81bb0db619cc76481710f1e303c234409d92ba25644928cc70e26372a04bc65d002902266678b7b147e2dbc2e1836f0e6a2d540a78b1e80bb189c2dc888d1e221b640ec804f0f5a0c346944055911a09448b28862804711045a09111146e19b43029045140a27c44fe82b5116a008c158863680471164663911100762d0451b80230cda346c337808f114e0f143e4884c806f00dc004895b13e6285441880f10a4211049f284931b961f241f682f502de1ed46de91b0806f28fc5b98b6f01122df2013cd1b09e90056005803300ba0f2c00a81630a720f9c24f80270c4600dc2c1809b0c2600ac02586ed188628245058a030e3e273c663831f214e352404e884d094e09c421c829d07d20fc40af8138806f00540b180270dd6188c24f83e70a72017400586bf0bc21a5405786130056012c3768c430036282c4ad8a15139e20cc426884b0eb2112407f4027802a127c1f3853900ba002c01981230096009c31f82270c7e00dc2c185c10246184c37680d10df214442dc803f095a0154040893d131e26fc04b860f014e149c27980a2814f13a42729165271a07e40af931d01c9028e22d803f0d3a17ac39180e904560daa04bc31b06f902062e086ed19a2272c4f28d810eb20c7c19085610986159201bc0a1044d006e4e5801b0eb1005602e800b00661be400a8bf5029629bc5a98037173610240408bc10aea19b43029045140a27cc4fe866f0fee22d404b8bfd0dda1e042d289e51f862384484831f0642031427e80cb20fe068407d85370e6a084204bc7730df21fa43a78255042e4dc431b854b0aa6007414e82b10d3601d421c8327074502065a9800b00661a5404089f30e6620c438e8735175e17fc58c8b370b723bd43298e6100a61eb4284854100ea0c4410f880f0ee20bbc14840818d2a052c328802117fa0204046862881031fdc5a98b6d028a0c6c2eb89e4806f2fd409180270c21005602e800b0066005451b9111169200dc5a080230c0a41144f889fd198e116445a866f011e020459e8ad7114e102c502878105622d2c0fd83be81032d240918027046100de00a8b4900ba002c0198695006e2cf40578eaf1696020439988311b461cd459f85ff15fa2c6c2dc8ef50ca63984029815b077e1eb428485411bc2033c03a818107e6087c0b28751003902063768b3d0bc2444451b86bf13e627e44f889cb1386331c3378ad7109a212c3f7844b09be1cd42be857f0eb21d8c69985a503de1ec201bcb4900160284683401580ba0f2c0058033002a03dc01b808114b6054c5f68b91176e1024044c66d0c0a411450289f11a0a1e0468d84b104090206040817902c205040da81ad02e241144aa86ed13f227c47e190531386331c18f832115ae35241fb80890e6a34cc48a81f081031afc37c87e90146029c41880970bfe1a740408518814f10244f989f913e227f46828cd11a161fdc4e589c3198e22d4053866f18862b5c41982cd0ac602cc3e080251c4216943498113068a0d6439a8911123624b447e808703922b4a059c521177218dc0828d1b0d32045c43e40a394862e240788b930b8219b482286ed0f8225544f989f913e2414c68589c3198e116418f83210cde0094059829500da34ca040c5b900c6398402986970b2e1504329821900e900de07b801500161a5401b8a5b02a62fb45c8840901022e94634861b13e634145028cd1059a19bc2d28b630c622c3c1c582e5091502065c8815314b61a5404088310e3a2c3c77a8b630bb617a2040c15314b63414166808d16c500de07b8015006e069c0b881fd00161a5401985b90c4e020438e873502b204d477a865300a607040b68541063601d405f82248103058434a89f1198e1fbc040816c806f002c34a80f7002a01741e580330df21fa401b80a30e6620c45c38ba70f2610243768631264a2d6450a831b0191028e34a85e10d7e27cc4fc89f113f634140518d0b0fee272c4e18cc7127618c4337879300061abc6218ad7040a19b4326852f020a1bb43e080251c421a4c3b183df093104165888637055e14da01bc0330016017400a80f7020a20c438e8735025e00d420486270b721a5477a8653006e033c2238125163900de52f803716c904be31385b90d2a2c0c5908653024b3984029815b0a12141c2a08de100ea060410f816501ca0bdc00e41058016017400a80f70bc20f2c35f808d014727cc685866f13fa22d44f88cc713f2270c4e587f71a0a47a4051840918862b5c41984610c5a137c11f88490afa15fc37680250d2612643b140a393e2331c8f489f31a1619bc62789f91386290c5ab8b93245e0c6c101866d004a27941ef80a3052903de005803300ba026e3c7937100cf09540334097a08a1ab203eca51003a1a6c0e8810504c9019e00e869b00f9018e2dc8470802b017400580330df2048c013801514b6054c5f68b2d00c62edc2e0866d0c0a41144f989f119a2) (ReplayFast.packedGroup 6 0x540f18257092a188c309802b088a0e1437684ad235a160c2e493f51406310a00ac00d000e002c1e68010801b002c00384e3001a19740f1400d800e002c008836d10ee128a003c00b00220db400a80070a7200342568389070a18fc3118315111a00cc08e8251050e22343d6818903b2005a006c00d000e160c24f83e70a72058c00a800b00220d1c1b68117004619ac311863f006600642c584f90c0617044aa80250c2600ac3768c431412280c45589c10e3e331c86b8d33063e096470340258b82162c301895509f20d1c3c78025131e285486b81df0bd6026c07484451b961ed43e68367040e071c12280b0804b058c004865d01361112011c007001600540118025093e089c0804025807e0052003c015000e2d24012802d00160db4008826b00ee0c54446825122221ccc59f8d7d0f5a06240ec81bd11a90096003800d169200540058011004a3a3401680191a0d00b6003910c804b001c5a480150016008c39a8100800f0054005838d0356095c0118b0f1632002c1c681ab04ae008c446831500220db4012811d04a2047c00381e5142a1ccc7038b05087206246be400788b6001a012c00b071a06ac12b81750047223418a800b0182004200bc1ed11a90056073910300160e3400a8b0b00160e343338158802b00542778667041900560e1800b002200340218033002e06ac0c1822b0a221be46068015035205040a88153043a069c0b881b5142e1bb4764898713821c8c18f832f0642199427e85650bbd005600581ab002240740218183048a00cc76c800d002e0a64029801508b619741f482bd22ca059407080e4802b00340c98c0d002a28543338a5317662ddc5eb85bf12aa1bb470393f5140619bc012866d0789005e0e1878f03560c5481a805303063b6400b81510046195c0164023848a28d432b8022802f42ac00b865d005b116c3c7806f1bfe303a00bc78f0356060c1228315206a014c76c8c0d146a005c18e8009142a008c117865904261c4c38b8bb3109245ea011c06b03ba01d42a9939b027900560048cee801b002c008800d002a14e41b98539001600441b6888d014a12b41c4863f062a04a40198251005a015c7148d57009e007403a85b113c50056006800b00220db400a80a500ee008c5a49125005a341a011c00b06da003400a8011014a01dc1c68b0f004600dc016c5b90c4e35f402680930e1a148a011c00b001a0054008836d014a008a00ac37100210036073800d221e0034005802d071a2c2c32c8158801b002c1b68011006600b403b8043062a017400680570a8a38a41f085f50bee043c911400d80160044021807700aa0db418a805d009a0054087810d001a1534361801c80bb09143e14015802a0f842fe405588b602a2026c5070a1223549f3402d8016010c008860d005a2d2487b86b31a0d00b6005801100861834084801500660db40d586b3005a13bc32c820c805b082c18a810907c217f476e88d50b2e142c2c4880f0f5a05741b04023871a05f200ac04300223a5403481ab1675002e00580150232058a00ac02300161ac401e8015005a06b441840238016005401188750d3e054c39993af029100b6271814102e2054c2e486ed0155008e00586b1007a138c00a817102a2054c37685c301563d2a00ac119001500362838e56801702240058023002a029c05185c30cba05e40a98161028206b4343824912aa00340178449089613f438d8391018a414a00cc5b90c6a018c7308053074e165c2a08a4700ea075c039400b802a028c00a805d009a005402e800b0b7200640118015012e44440b081790c4e063c02a8c6d02b205b438e831b13e2197c8248cc7080a236456b802c80ab189c47640198032025c0a54019802a017400c804d802a19740fe40378e662c1200cc015014e002c0198023002a013402e80190cba069200cc037049e144437c865d02c205640b88da30b86187c06b86ed13e627e44f8890319a2270c663865b063e0c8418d85df15ae236400c85650f661304699404d8066002c00a8023009a025c0d2404d8b72053c7308509003a013402a805d8cba054a02ac65d038205b40b885c31c0e0c6c1d8404d8f1e45fa011c0150146008c04b820c8047002c01180150066025c0a980ad006601740a0868702a6088c44682511afa015418a91650f5a076425e84b9074210e40c6402f93ea4112011c089002a028c04b815303fa025c88880af005e05841fa831d02a6008c04c80150016412402681590d42189c0e881070e6a04d4318805308fa04fc71881b8815f0b7400a402f802a028c00a80a70046002c00a803305ba00bc0a981fd005e22340e985b90166054c01f8f110dbe02bc0db878f0c7a088a056c78f1afa088a026c1410b720c74824824902b2013431a9009026900be05680bf0f2600bc28c40bf8bfe4a5a059c6a10c4e1b82011c0230113005403dc65d02c500de2dc878f181e0acc407864f02ce0072011c02300f6008c7e480232492008c10680230016520c0568793005f4d5c399873503d603e2011c0330df21fa4044802f006e2d4c8888b3b167a4b3c0114037805e022400580150d7e02cc01b869d01de05040c382488167052c5c28bc1013b002409840378c6a045c01985b90d7e00dc04e8cce806f00cc07780eb01b64b3c078895b006e1104818878f181e3642017c0890016)) (q (ReplayFast.packedGroup 6 0x296c5b1932706360b342f49023126624fc68280d3022235d4418806512b1009600090668017004c00087bd002a008c0038bef14c62e545b3800b06de17a468285d51061004e0038013134d007e34a803d01da0e8c3d0821b1cf5004e003800d000e00041bc801f002600941af801f004a00044f989f11a0a342c774872d14b62e445db866d004d009600b86bf000e00045f78a63172a47945dd812b08122554822866d140a27cc4f889fd1a0a19bc3fb8cc7116a13d46a48ad70d320abc1c185371fa9007e00391168027004c18c8013002e000400f872d17220bcc6d18b0e803f093c00980330df2005c00089f31a161fdc0048ee90e5a296c5c88b7b081219b4337838707160cd4587831f1212084429b4013802e001c5f780131062163417987668027001c0008b950812298c5f780330df20d1c00b89f313f227c44fe8d051a161fdc4e580091386331c45a817b0cde19746218b7f15ae20cc21c838f0cda2c4c01485370442212c157890d12360e0c04386368023183c1b785d70bd1002e0008007229605ec5ca40018002058c08c8001093e001c2f987e3000200fc2568539003e00bc005863f00261a7400385f307ce00e437c8011068e14440268445008601ec012404d893e160c2e089550f7618940b1831d0012263c50a866d011e21342c083d31412259c4c3871f28f23602009c001005e00fc005863f093e001c2f987e3005e0044000801f02c61974009403f800e000424f85f30fc6007c000849f000e17cc01c802f00220ebc0bf40398002001c368402f805e138c000807a805f00040b1865d0002001c2f9849f0fc6000429c80070be60f9c0178039093e1b4400f803f0c260134021817e809b127c37685830b8218940b1831b0cde279438f8ec9142a2824336868f0d1a07cc774829480870004309800702c61ddc28885830b8217cc24f87bb0df21afc29c8625090e183c1d784ad0d3a02044aa898f13ba2854144884d02421ea416987f9038a10442078374807f000429c80070be60f9c0178039088a127c368801f02fe0096012803f22ca01d40af88e500cd00fe3cc83488073160c24f862502c60c7400483ff142a00dc7fd86cf0b022824499871f06761bbc37880d30c8900be00080070be6127c0bf802f0002001c2f9849f0da2007c29c8163007212b402687770c261f8c37680d7049e17841f387bb0d7e18940b18487007e01ec30786950636006c337804311e224f44ee8a15081e420c42584df0aee19b4180404d804a01ec01e404384761154112403f83d2116c32a84e527cd00f634a80848073000400385f3093e007c02187e2805f00041f380070be6127c3dd801f0a72058c33d84450012062c50a860f1096213403083a10ce610e4256805901ae05a432e8777005b154c32640258f3609f200fc00101cd006622981f48003001c006802d003200040088b4903560e3458780070049004e313804d06b9000600391170cba000418c8019000200cc016801316c60c6c33788af003e2edc01e8007007200bc347868d007e19b47838787081e281447885ff039a1654066805320a100fe53a8455142e24fc68294070bc620c201cc31b115e2edc93d804f161e042c4f88c4f18ea10e4014401380020c640038019006600f401688af08b600a400f8bb7000200bc347866d007e00e44f98d0b1dd219bc1278bb714b61afc243835911fa072c4398745075e004c5878595021627ec49d91d680531ed493d8f1d00cd007e32e80010632007c0168b630636138c5fa8a5b0002006435f8487049e00a4587838b0c3e035c208871d13e627c44fd8d0b198e24ec03488b911f21644096874500a100a601680010032010c41a401f807a00cc0008019005a19743068b0f003e2fd452d86bf090e1c7430f80d713e627c44fd8d0b198e24ec02a866f00d22cb447c85910336049c5d280e90c4e00a2034cee900bb19b433782fa807b001c88b803d00021cb45bd809d176d00fe0e683af0b2900f600083190002006401e90c90e5a06c44398043071500f6019800100321cb45bd81b1063a21cc1d7838a805b1cb4000c00717de1d9c0038b4d00320004008838d1626009601e80328003093c0168007169a2fbc00c86bf090e00cc41886f913e627c44fd8cd10012331c22c893b16fe00fc58980d70cba19bc2718c03000201545dd91e50cda3604012873309c222f44b5812d11fe1642012c4bf09fa366c83f867301d20e8c12293fe8003001c5a68a63106227cc32e84e31806342c58980330df22d9c18d80250e6620c44f987f713de27c46638c4f079e020c18d866f01ae27ec49d89f91386017421087cb0afe000440b85c70b8a1c8c11c87ed0421000641889f30cde035c66885df132a19b4000828480bb0d6c1c888fd117604dc6ea40558742116c02c821503d1007e385801e807f001c5a6802d106227cc0048b7f00662fbc00c865d007e2d9c18d804f17ee27948f280070032010c67f404f8772076c1308d6908320372021c3b9033900fe0038033003200f61d78cfe805b001c5f7802d0ecd00de3478453109d00b6003812b0032001c2c683b903b6046c0714025881e20fc15786b88047001c60e4017802e001c0f04019802a005e333800709390056003800d82a61cb40aa400ba72219c429c40078016004400384e3007a1ac40c8800d10ea) (ReplayFast.packedGroup 6 0x43943ac89b704f20a0413f868d0c3a241c4ba800720ee1c1a00ac0030022127c24680a11031004e001800502e6183c008849f091a1b9400985830b820054256869d004a03cc60780d5225213e42c54015800600ec40c4013804e00dc34a82e704aa19442a98749082500160018011093e12343f88003006600bc24680130e52162c6be80190ad2005474a8a23000900564468033062a04a4017802900620072009c003091a005440c40118006039a005c0030c4900260b18003801a002408c801f008600e40048c6f08f200447cc883113e227ec66384591276000c009800b020619745028035022a170468d808f00421c9c5f18b8f08161882010c01f0012010c01c883113e2331c7cc801308f227cc685800b18de004432e8035022a170422c808f13f624ec00180211721002e005865d002d007e0208727003d010e7558479062a002c016800918de004c4468e11007e11ac2cc85930cba193201cc0110071007e008801e80834674008c011001a11e2000c1b3000100fe2e58000807b0824000403b808a0002019c3990001001e003820e805b10540004027875a0002011c39b000100866638bb717da170466986210f024ef2008c00d0021005e0008021002d004675580090cba00240088c6e802f0014033854b0df9004600880530c6a16e4730852d099a10cc1738dc70c99002e000882900120464000882908f2000400b80231052002c07e853c8047009c0008017001600b40008023041200ca016c8290071008e000802d004500e629e839302f9005e0008023002e009a017c001110e22340ed8c730dbe00a634b8306802f0004005882900521974000802d013e0004005836d10520c5400b8c6f000244a43da8d7d0072223400c8569005e172c46a8697006100be1f9883f1406331c11b884a8033000400c93db005e1a5c46a4039862a076c0234037800218ac0ed81971352109a019cf97000100c600c819f005f000418280c70ca100b60008829002100a6014817d070201e2014c001105201046374027801a3aaa012c88d03a61a6c3d1400b80160004011c8290011002e08c800a803f187c5874019800222341cc807103b21d7c1e188d48017002c006c8290001002e0048f99001a002c00f8be1176a1cb4822928914ae2de45c789f313e227f400c8d0b198e22d48028e070562158c31b401f801a002c3938a5b16f62e449598bb707f2181482289c9140a27c44fe80190266331c45a843f0921006622082b4801b0024000800b001a007c5f08beb16f22ed45b0807f0e6a1cb45958be5062a223400c8b0d00824f3c28c84270e1e16dc33986e8803f2abc006800b0e4e2dec5b18025176e02e4191844f1062414c39c89f10dce024200cc31718a24bda006c00100160e640068be117d62de45da8a57208a199c32e86050b8227cc4f88bd312aa342c663866f13ce00dc0188581053a100401d8be5107e2f8c443877300321d7c03a88d50d2e278a00cc88d0a961dac2b88c0f0ace13b434d81d30f0a1e8a006c00100162a4c3938a5b17ea2edc822866d0cce18142e089f313e22f546858cc719a64f643378037078a00c42c0884f109a1f245f7867317da223444386df13c6074c445400b80321784004800b0ad600345f08beb171e2de45b0872d07f20c8c5f28eab18de007c5e980230cba02da011c0011062368c0118b0c803f2e3c36080c2801b2abc00c8009001615ac549872716c611e4637800d0c4e16e432e801e8047037c730401f8d7e2e441fc85e10d2a007c4ac87970925002e00c85e100221afc0118be117d62de452b8b61004e27cc4f88cc7189e002c00f4027800220c430f8c6f00822c3200fc44f0646331c627801f1565008e55780110d7e00642f08727004a20c44f8865d0045009600093570c3e0104587402396f62d8c2278323198e313c0ab801fa0560fb43b084de803300240098479011a31ba00bc001110e22341cc81290ee6040c6078810802b00043138c6d23220d72009c00900234744006c7272155002e00c872711b22d8495a8323089e397c05d89d3045100260e78152800f0cb4000c0070002058a003c007001a000608c80010016058c31285390c46127c1f3801100160f9c00385f3093e1eec36880010c4614e400b801306da19ac1c2863f095a007c2c1872f0b16014c31a85410ef200245018cc71b9621342228439037e051c0eb8075043e09bc5008f468013058c00086230dd6197400385f30a72189441f80690ee61ddc00a8a150012111412a807d0942016a00fc00b0a7200040098373002d004e00583e7000e17cc24f87bb02c61c9436880010dd6188c29c8625002e1afc0bb80f5088a004c2c1872f0e62007c5048a0b140624cc4ef8cc71a8a283c3678015070625fc33685a300461e1c17e87f88047241c17d8e4301b2140a00fc00b07ce005c24f85390002001c2f987bb02c6188c375865d0c4a20fc774866d00d21dcc3bb87f50fe6005412a930f1436287429788b5206212c427f868d11a500566a28a0f0d9e0e52009c0070be61eec0b180010c4614e40098a09140624cc663884b109a19cc21c872f02fe162c8a98627095a31b429b86d9040216b400e91ab0bea141c98b810c8027058c00086eb000e20fc32e87770d2a00b400f400b800e269c00580250016004c00087bd002a008c01986f90e5a))) (q (q (ReplayFast.packedGroup 4 0x4435f85e100020014311849f091a1b941f38695002e004c309802b009610e437d844b0892006c4df8a151c42137c2bf8d330e5608ac31f802306c5004e001849f0d2a005c309802b0096001e703801b14290006001849f091a1fc40018445000a188c24f848d0dca0f9c00984ad0002183c003949b0b05001e0018013093e123400a8011006a2062000c003091a001400980150022188c222800700021a7400c86730046095432686510aa6288c00f801d048e0d9a00fc023035e017c35540198012000c0058583093e1b941f38fd121aa285c3c587890cde22ac38f82951fbe0cac194806c8003000c0118013000a00540088623088a001c04580570002022c34a82e7016a19442a9815d14b1005632e80088027000c004800b00220f9c0028623088a11041fc849f091a1b9400985830b8200540b986b5029a1c7c501868f0d1a253c50b90050cde0f641a8813305aa0e5200ac003091a00f440c401380060024008849f091a18ac32e86951032003e2dc80530a5a10cc3264007800600241f3802b0096433a002c0090cba000c24f848d002200143f8802d111a009c18a803f269a11ac0148d210c990016001849f091a1fc400183e7088a0014307844f02e6127c24686e5049e004c309802b009600542c1871f0b82273450b86b5001e) (ReplayFast.packedGroup 2 0xe52005c975002e0024005805c802f0024001802b0c26188c24686e5277e102c5058a0302d6273c66382a10eb238849428094800f0b1c2248029000d003e001849f0002004c0158011091a0f9c02587290b16184c00a80630c6a1a5c00740158006160c2e086e5009202f2009c003002e039a008c0150006)) (q (ReplayFast.packedGroup 1 0x2408c800d00121974001849f091a1fc4001849f07ce123400280110c46000400986130056012c00a85830b821b9400784ad0d3a11d44aa800b000e) (ReplayFast.packedGroup 0 0x6000400686d08003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h42 h46 h52 h58 h59 h61 h64 h115 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2893,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3868,Z845,Z845⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,(R u42 Z2224 42)⟩,⟨⟨(R u7 Z294 7),Z3304,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z3947,Z1022,Z1022⟩,Z1584,Z2390⟩,⟨⟨Z503,Z3479,Z503,Z503⟩,⟨Z1184,Z4018,Z1184,Z1184⟩,Z1768,(R u52 Z2554 52)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1385,Z4087,Z1385,Z1385⟩,(R u7 Z1977 7),Z2762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3896,Z886,Z886⟩,Z1514,Z2240⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3322,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z3965,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2415⟩,⟨⟨Z537,Z3522,Z537,Z537⟩,⟨(R u57 Z1226 57),Z4035,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1834,Z2613⟩,⟨⟨(R u7 Z704 7),Z3752,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4105,Z1406,Z1406⟩,Z2019,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3195 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,Z3912,Z922,Z922⟩,Z1538,Z2276⟩,⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),(R u46 Z2436 46)⟩,⟨⟨Z576,Z3577,Z576,Z576⟩,⟨(R Z1295 u58 58),Z4053,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1879,(R u52 Z2662 52)⟩,⟨⟨Z749,Z3787,Z749,Z749⟩,⟨Z1422,Z4131,Z1422,Z1422⟩,(R u57 (R u42 Z2067 42) 57),Z2817⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3260 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z989,Z3930,Z989,Z989⟩,Z1564,(R u46 Z2337 46)⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,Z2486⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨Z1365,Z4070,Z1365,Z1365⟩,(R u46 (R u6 Z1923 6) 46),(R Z2725 u61 61)⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,⟨(R Z1454 u61 61),(R Z4147 u115 115),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2170,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2901,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3876,Z856,Z856⟩,⟨Z1494,Z4167,Z1494,Z1494⟩,Z2228⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3308,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1590,Z2396⟩,⟨⟨Z510,Z3491,Z510,Z510⟩,⟨Z1194,Z4023,Z1194,Z1194⟩,Z1777,(R u122 Z2584 122)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,(R u71 Z1991 71),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2981 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3900,Z897,Z897⟩,Z1519,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z3969,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1624,Z2420⟩,⟨⟨Z551,Z3546,Z551,Z551⟩,⟨(R u57 Z1234 57),Z4040,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1849 u116 116),(R u52 Z2650 52)⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1410,Z4109,Z1410,Z1410⟩,Z2039,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3916,Z935,Z935⟩,Z1543,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z3986,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1656 1),(R u46 Z2448 46)⟩,⟨⟨Z580,Z3585,Z580,Z580⟩,⟨Z1328,(R Z4057 u115 115),Z1328,Z1328⟩,Z1884,(R u52 Z2666 52)⟩,⟨⟨Z761,Z3801,Z761,Z761⟩,⟨Z1427,Z4135,Z1427,Z1427⟩,(R u57 Z2076 57),Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3292,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1000 u116 116),Z3934,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1569,(R u46 (R u42 Z2342 42) 46)⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4005,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1941 70),Z2742⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4151,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2193 u59 59),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3880,Z868,Z868⟩,Z1500,Z2232⟩,⟨⟨(R u71 Z308 71),Z3312,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,(R Z1609 u64 64),Z2404⟩,⟨⟨Z521,Z3501,Z521,Z521⟩,⟨Z1202,Z4027,Z1202,Z1202⟩,Z1799,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,(R Z4096 u115 115),Z1393,Z1393⟩,(R u71 Z1999 71),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3904,Z903,Z903⟩,Z1529,Z2259⟩,⟨⟨Z368,Z3335,Z368,Z368⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,Z2425⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨Z1275,Z4044,Z1275,Z1275⟩,Z1860,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z727 71),Z3765,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1414,Z4123,Z1414,Z1414⟩,Z2045,Z2804⟩⟩,⟨⟨⟨Z164,(R (R Z3236 u59 59) u64 64),Z164,Z164⟩,⟨Z952,Z3922,Z952,Z952⟩,Z1549,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u42 Z425 42),Z3386,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1122 7),Z3991,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,⟨Z1336,Z4061,Z1336,Z1336⟩,Z1892,Z2701⟩,⟨⟨Z772,Z3809,Z772,Z772⟩,⟨Z1433,Z4139,Z1433,Z1433⟩,(R u57 Z2083 57),Z2834⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3296,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3938,Z1004,Z1004⟩,Z1573,(R u46 Z2353 46)⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1745 u106 106),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1377,Z4078,Z1377,Z1377⟩,(R Z1952 u110 110),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4155 u115 115),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2203,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3884,Z876,Z876⟩,Z1510,(R u42 Z2236 42)⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1613 u64 64),Z2411⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1213,Z4031,Z1213,Z1213⟩,Z1827,(R u52 Z2601 52)⟩,⟨⟨(R u7 Z697 7),Z3735,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1402,Z4100,Z1402,Z1402⟩,(R u71 Z2004 71),Z2785⟩⟩,⟨⟨⟨Z88,(R (R Z3103 u116 116) u123 123),Z88,Z88⟩,⟨Z913,Z3908,Z913,Z913⟩,Z1534,Z2269⟩,⟨⟨(R u1 Z377 1),Z3352,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z3977,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1637,Z2431⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,⟨(R Z1291 u58 58),Z4048,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,(R u52 Z2658 52)⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,⟨Z1418,Z4127,Z1418,Z1418⟩,Z2054,Z2808⟩⟩,⟨⟨⟨Z190,Z3247,Z190,Z190⟩,⟨(R u52 Z964 52),Z3926,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1555,(R u46 Z2332 46)⟩,⟨⟨(R u42 Z440 42),Z3410,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1129 7),Z3997,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u42 Z1701 42),(R Z2482 u110 110)⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4065,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1912 6),(R Z2721 u61 61)⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,⟨(R Z1450 u61 61),Z4143,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u46 (R u42 Z2128 42) 46),Z2841⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3300,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3943,Z1013,Z1013⟩,Z1579,Z2385⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨Z1174,Z4014,Z1174,Z1174⟩,Z1754,Z2541⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z4083,Z1381,Z1381⟩,(R u7 Z1968 7),Z2758⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,(R (R Z2220 u105 105) u123 123),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3873,Z847,Z847⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,(R u42 Z2225 42)⟩,⟨⟨(R u7 Z295 7),Z3305,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1585,Z2392⟩,⟨⟨Z504,Z3486,Z504,Z504⟩,⟨Z1186,Z4019,Z1186,Z1186⟩,Z1769,(R u52 Z2557 52)⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1386,Z4088,Z1386,Z1386⟩,(R u7 Z1978 7),Z2764⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3897,Z892,Z892⟩,Z1516,Z2242⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z3966,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,Z2416⟩,⟨⟨Z540,Z3524,Z540,Z540⟩,⟨(R u57 Z1229 57),Z4036,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1846 u116 116),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1407,Z4106,Z1407,Z1407⟩,Z2033,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3202 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3913,Z925,Z925⟩,Z1539,(R u46 Z2280 46)⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),(R u46 Z2437 46)⟩,⟨⟨Z577,Z3578,Z577,Z577⟩,⟨(R u122 Z1315 122),Z4054,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1880,(R u52 Z2663 52)⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1423,Z4132,Z1423,Z1423⟩,(R u57 (R u42 Z2070 42) 57),Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3261 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z3931,Z994,Z994⟩,Z1565,(R u46 Z2339 46)⟩,⟨⟨(R Z469 u106 106),Z3427,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,(R Z2487 u110 110)⟩,⟨⟨Z619,Z3623,Z619,Z619⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4071 u115 115),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u46 (R u6 Z1925 6) 46),(R Z2726 u61 61)⟩,⟨⟨Z790,Z3833,Z790,Z790⟩,⟨Z1462,Z4148,Z1462,Z1462⟩,Z2177,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2906 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3877,Z860,Z860⟩,Z1496,Z2229⟩,⟨⟨(R u71 Z301 71),Z3309,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1595,Z2398⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,⟨Z1196,Z4024,Z1196,Z1196⟩,Z1783,(R u122 Z2585 122)⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,(R u71 Z1993 71),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R Z2998 u106 106) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3901,Z898,Z898⟩,Z1520,Z2256⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3970,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1625,Z2421⟩,⟨⟨Z552,Z3548,Z552,Z552⟩,⟨(R u57 Z1235 57),Z4041,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1850 u116 116),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,Z4110,Z1411,Z1411⟩,Z2040,Z2800⟩⟩,⟨⟨⟨Z141,(R (R (R Z3232 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨(R Z947 u115 115),Z3919,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1544,Z2317⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R Z2460 u64 64)⟩,⟨⟨Z583,Z3589,Z583,Z583⟩,⟨Z1330,Z4058,Z1330,Z1330⟩,Z1886,(R u52 Z2667 52)⟩,⟨⟨Z763,Z3803,Z763,Z763⟩,⟨Z1428,Z4136,Z1428,Z1428⟩,(R u57 Z2078 57),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3293,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1001 u116 116),Z3935,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1570,(R u46 Z2345 46)⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u106 106),(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4075,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3840,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4152,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2194 u59 59),(R u52 Z2860 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2910 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3881,Z872,Z872⟩,Z1505,Z2233⟩,⟨⟨(R u71 Z309 71),Z3313,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,(R Z1610 u64 64),Z2406⟩,⟨⟨Z522,Z3503,Z522,Z522⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,(R u52 Z1802 52),(R u52 Z2595 52)⟩,⟨⟨(R u7 Z691 7),Z3721,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4097,Z1394,Z1394⟩,(R u71 Z2000 71),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3090 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3905,Z905,Z905⟩,Z1530,Z2266⟩,⟨⟨(R u1 Z370 1),Z3337,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,Z2427⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨Z1277,Z4045,Z1277,Z1277⟩,Z1863,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z729 71),Z3769,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4124,Z1415,Z1415⟩,Z2048,Z2805⟩⟩,⟨⟨⟨Z187,(R (R Z3237 u59 59) u61 61),Z187,Z187⟩,⟨(R u52 Z955 52),Z3923,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1550,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u42 Z431 42),Z3388,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1124 7),Z3992,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),Z2470⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1339,Z4062,Z1339,Z1339⟩,Z1895,Z2704⟩,⟨⟨Z775,Z3811,Z775,Z775⟩,⟨Z1434,Z4140,Z1434,Z1434⟩,(R u42 Z2119 42),Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3297,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1006,Z3939,Z1006,Z1006⟩,Z1575,Z2382⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1378,Z4080,Z1378,Z1378⟩,Z1958,Z2753⟩,⟨⟨(R u1 Z809 1),Z3859,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1481,(R Z4156 u115 115),Z1481,Z1481⟩,Z2214,(R u52 Z2871 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3885,Z878,Z878⟩,Z1511,(R u42 Z2237 42)⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3962,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1615,Z2412⟩,⟨⟨Z530,Z3517,Z530,Z530⟩,⟨(R u57 Z1220 57),Z4032,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1829,Z2606⟩,⟨⟨(R u7 Z700 7),Z3739,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1403,Z4101,Z1403,Z1403⟩,Z2005,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3909,Z916,Z916⟩,Z1535,(R Z2270 u106 106)⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z3978,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1638,Z2433⟩,⟨⟨Z570,Z3572,Z570,Z570⟩,⟨(R Z1292 u58 58),Z4049,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),(R u52 Z2659 52)⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,⟨Z1419,Z4128,Z1419,Z1419⟩,Z2059,Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z966 52),(R Z3927 u115 115),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1561,(R u46 (R u42 Z2334 42) 46)⟩,⟨⟨Z442,Z3413,Z442,Z442⟩,⟨(R u7 Z1130 7),Z3998,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u42 Z1704 42),(R Z2483 u110 110)⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4067,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u46 (R u6 Z1914 6) 46),(R Z2722 u61 61)⟩,⟨⟨Z784,Z3824,Z784,Z784⟩,⟨(R Z1451 u61 61),Z4144,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u46 (R u42 Z2130 42) 46),Z2846⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3301,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1015,Z3944,Z1015,Z1015⟩,Z1581,Z2387⟩,⟨⟨Z495,Z3471,Z495,Z495⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1757,Z2547⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3684,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1382,(R Z4084 u115 115),Z1382,Z1382⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1486,Z4160,Z1486,Z1486⟩,(R Z2221 u123 123),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2899,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z850,Z3874,Z850,Z850⟩,⟨Z1492,Z4165,Z1492,Z1492⟩,(R u42 Z2226 42)⟩,⟨⟨(R u7 Z296 7),Z3306,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3949,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1586,Z2393⟩,⟨⟨Z506,Z3488,Z506,Z506⟩,⟨Z1191,Z4020,Z1191,Z1191⟩,Z1773,Z2560⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1387,Z4089,Z1387,Z1387⟩,Z1979,Z2767⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2977 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3898,Z894,Z894⟩,Z1517,Z2243⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3967 u115 115),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,Z2418⟩,⟨⟨Z549,Z3536,Z549,Z549⟩,⟨(R u57 Z1231 57),Z4038,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,(R u52 Z2648 52)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1408,(R Z4107 u115 115),Z1408,Z1408⟩,Z2034,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3208 u110 110) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3914,Z926,Z926⟩,Z1540,(R u46 Z2283 46)⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,(R u1 Z1650 1),(R u46 Z2439 46)⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,⟨(R Z1316 u89 89),Z4055,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1881,(R u52 Z2664 52)⟩,⟨⟨Z758,Z3792,Z758,Z758⟩,⟨Z1424,Z4133,Z1424,Z1424⟩,(R u57 (R u42 Z2072 42) 57),Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3932,Z998,Z998⟩,Z1566,(R u46 (R u42 Z2340 42) 46)⟩,⟨⟨(R Z472 u106 106),Z3432,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1146 71),(R Z4003 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨(R (R Z1371 u89 89) u123 123),Z4072,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2729⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,⟨Z1468,Z4149,Z1468,Z1468⟩,Z2183,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2907 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3878,Z863,Z863⟩,Z1497,Z2230⟩,⟨⟨(R u71 Z302 71),Z3310,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3953,Z1039,Z1039⟩,Z1601,Z2399⟩,⟨⟨Z516,Z3498,Z516,Z516⟩,⟨Z1198,Z4025,Z1198,Z1198⟩,(R Z1795 u115 115),Z2586⟩,⟨⟨(R Z682 u110 110),Z3716,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1391,Z4094,Z1391,Z1391⟩,(R u71 Z1994 71),Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3902,Z900,Z900⟩,Z1522,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3331,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3971,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1626,Z2422⟩,⟨⟨Z553,Z3550,Z553,Z553⟩,⟨Z1269,(R Z4042 u115 115),Z1269,Z1269⟩,(R Z1851 u116 116),(R u52 Z2652 52)⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,Z4111,Z1412,Z1412⟩,Z2042,Z2801⟩⟩,⟨⟨⟨Z161,(R (R (R Z3233 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨(R Z950 u115 115),Z3920,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1545,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),Z2467⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,⟨Z1333,Z4059,Z1333,Z1333⟩,Z1889,(R u52 Z2673 52)⟩,⟨⟨Z766,Z3805,Z766,Z766⟩,⟨Z1430,Z4137,Z1430,Z1430⟩,(R u57 Z2080 57),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3294,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1002 u116 116),Z3936,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1571,(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1743 u106 106),(R u57 Z2499 57)⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,⟨Z1375,Z4076,Z1375,Z1375⟩,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1478 u125 125),(R Z4153 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2195 u59 59),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2911 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3882,Z873,Z873⟩,Z1508,(R u42 Z2234 42)⟩,⟨⟨(R u71 Z310 71),Z3316,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3959,Z1048,Z1048⟩,(R Z1611 u64 64),Z2409⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,Z1803,(R u52 Z2597 52)⟩,⟨⟨(R u7 Z694 7),Z3722,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4098,Z1395,Z1395⟩,(R u71 Z2002 71),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3094 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3906,Z907,Z907⟩,Z1532,Z2267⟩,⟨⟨(R u1 Z373 1),Z3339,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3975,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1635,Z2429⟩,⟨⟨Z560,Z3568,Z560,Z560⟩,⟨Z1283,Z4046,Z1283,Z1283⟩,Z1864,(R u52 Z2656 52)⟩,⟨⟨(R u71 Z730 71),Z3773,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4125,Z1416,Z1416⟩,Z2049,Z2806⟩⟩,⟨⟨⟨Z188,Z3245,Z188,Z188⟩,⟨(R u52 Z958 52),Z3924,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1552,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z433,Z3390,Z433,Z433⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2471⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1901 u69 69),Z2707⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,⟨Z1440,(R Z4141 u115 115),Z1440,Z1440⟩,(R u42 Z2121 42),Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3298,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z3940,Z1008,Z1008⟩,Z1576,Z2383⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3663,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1379,Z4081,Z1379,Z1379⟩,(R u7 Z1965 7),Z2754⟩,⟨⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1482,(R Z4157 u115 115),Z1482,Z1482⟩,(R (R Z2217 u105 105) u123 123),(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3886,Z882,Z882⟩,Z1512,(R u42 Z2238 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3963,Z1057,Z1057⟩,Z1616,Z2413⟩,⟨⟨Z533,Z3519,Z533,Z533⟩,⟨(R u57 Z1223 57),Z4033,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1830,Z2607⟩,⟨⟨(R u7 Z701 7),Z3749,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1404,Z4103,Z1404,Z1404⟩,Z2011,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u46 Z3178 46),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3910,Z919,Z919⟩,Z1536,(R Z2273 u106 106)⟩,⟨⟨(R u1 Z382 1),Z3359,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z3979,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1639,Z2434⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4050,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),(R u52 Z2660 52)⟩,⟨⟨Z745,Z3784,Z745,Z745⟩,⟨Z1420,Z4129,Z1420,Z1420⟩,Z2060,Z2814⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3258 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,(R Z3928 u115 115),Z972,Z972⟩,Z1562,(R u46 (R u42 Z2335 42) 46)⟩,⟨⟨Z448,Z3422,Z448,Z448⟩,⟨Z1132,Z3999,Z1132,Z1132⟩,(R u42 Z1707 42),(R Z2484 u110 110)⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4068,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1915 6),Z2723⟩,⟨⟨Z786,Z3827,Z786,Z786⟩,⟨(R Z1452 u61 61),Z4145,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u46 (R u42 Z2135 42) 46),Z2847⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3302,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z3945,Z1017,Z1017⟩,Z1582,Z2388⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨Z1178,Z4016,Z1178,Z1178⟩,Z1760,Z2548⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3686,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨Z1383,Z4085,Z1383,Z1383⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,Z4161,Z1487,Z1487⟩,(R (R Z2222 u105 105) u123 123),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2900,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3875,Z854,Z854⟩,⟨Z1493,Z4166,Z1493,Z1493⟩,(R u42 Z2227 42)⟩,⟨⟨(R u7 Z297 7),Z3307,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3950,Z1032,Z1032⟩,Z1587,Z2394⟩,⟨⟨Z507,Z3489,Z507,Z507⟩,⟨Z1193,Z4022,Z1193,Z1193⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4090,Z1388,Z1388⟩,(R u71 Z1988 71),Z2768⟩⟩,⟨⟨⟨Z35,(R u122 (R u121 Z2979 121) 122),Z35,Z35⟩,⟨Z896,Z3899,Z896,Z896⟩,Z1518,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),(R Z3968 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1622,Z2419⟩,⟨⟨Z550,Z3545,Z550,Z550⟩,⟨(R u57 Z1232 57),Z4039,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1848 u116 116),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,Z4108,Z1409,Z1409⟩,Z2038,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3915,Z929,Z929⟩,Z1541,(R u46 Z2285 46)⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,(R u1 Z1653 1),Z2442⟩,⟨⟨Z579,Z3583,Z579,Z579⟩,⟨Z1322,Z4056,Z1322,Z1322⟩,Z1883,(R u52 Z2665 52)⟩,⟨⟨Z760,Z3795,Z760,Z760⟩,⟨Z1425,(R Z4134 u115 115),Z1425,Z1425⟩,(R u57 (R u42 Z2074 42) 57),Z2820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),Z3933,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1567,(R u46 (R u42 Z2341 42) 46)⟩,⟨⟨(R Z473 u106 106),Z3433,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1148 71),(R Z4004 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R (R Z1372 u89 89) u123 123),Z4073,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1475 u89 89),Z4150,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2191 u59 59),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2908 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3879,Z866,Z866⟩,Z1499,Z2231⟩,⟨⟨(R u71 Z303 71),Z3311,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3954,Z1041,Z1041⟩,Z1608,Z2401⟩,⟨⟨Z519,Z3500,Z519,Z519⟩,⟨Z1200,(R Z4026 u115 115),Z1200,Z1200⟩,(R Z1798 u115 115),(R u122 Z2587 122)⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨Z1392,Z4095,Z1392,Z1392⟩,(R u71 Z1997 71),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u52 Z3072 52),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3903,Z902,Z902⟩,Z1523,Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3333,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3972,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1627,Z2424⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨Z1272,Z4043,Z1272,Z1272⟩,Z1852,(R u52 Z2653 52)⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4112,Z1413,Z1413⟩,Z2043,Z2803⟩⟩,⟨⟨⟨Z163,(R (R (R Z3234 u59 59) u61 61) u64 64),Z163,Z163⟩,⟨Z951,Z3921,Z951,Z951⟩,Z1547,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2468⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨Z1334,Z4060,Z1334,Z1334⟩,Z1890,Z2700⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,⟨Z1431,Z4138,Z1431,Z1431⟩,(R u57 Z2081 57),Z2829⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3295,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1003 u116 116),Z3937,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1572,(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1744 u106 106),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1376,Z4077,Z1376,Z1376⟩,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4154 u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2196 u59 59),(R u52 Z2866 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3883,Z875,Z875⟩,Z1509,(R u42 Z2235 42)⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1612 u64 64),Z2410⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,(R u52 Z1818 52),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z695 7),Z3724,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1400,Z4099,Z1400,Z1400⟩,(R u71 Z2003 71),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z909,Z3907,Z909,Z909⟩,Z1533,Z2268⟩,⟨⟨(R u1 Z376 1),Z3341,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z3976,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1636,Z2430⟩,⟨⟨Z562,Z3569,Z562,Z562⟩,⟨Z1286,Z4047,Z1286,Z1286⟩,Z1866,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,(R Z4126 u115 115),Z1417,Z1417⟩,Z2051,Z2807⟩⟩,⟨⟨⟨Z189,Z3246,Z189,Z189⟩,⟨(R u52 Z960 52),Z3925,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1553,(R u46 (R u42 Z2330 42) 46)⟩,⟨⟨(R u42 Z437 42),Z3408,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1127 7),Z3996,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1695 42),Z2479⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4064,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1905,Z2713⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,⟨Z1449,Z4142,Z1449,Z1449⟩,(R u46 (R u42 Z2124 42) 46),Z2840⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3299,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1011,Z3941,Z1011,Z1011⟩,Z1578,Z2384⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨Z1168,Z4013,Z1168,Z1168⟩,Z1751,Z2511⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1380,Z4082,Z1380,Z1380⟩,(R u7 Z1967 7),Z2755⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,⟨Z1483,Z4158,Z1483,Z1483⟩,(R (R Z2219 u105 105) u123 123),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3895,Z884,Z884⟩,Z1513,(R u42 Z2239 42)⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨(R u6 Z1060 6),Z3964,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1617,Z2414⟩,⟨⟨Z534,Z3521,Z534,Z534⟩,⟨(R u57 Z1225 57),Z4034,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,Z2610⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,Z4104,Z1405,Z1405⟩,Z2016,Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3911,Z921,Z921⟩,Z1537,(R Z2275 u106 106)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,Z2435⟩,⟨⟨Z575,Z3575,Z575,Z575⟩,⟨(R Z1294 u58 58),Z4051,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1876 u5 5),(R u52 Z2661 52)⟩,⟨⟨Z746,Z3786,Z746,Z746⟩,⟨Z1421,Z4130,Z1421,Z1421⟩,Z2061,Z2815⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3259 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z3929,Z982,Z982⟩,Z1563,(R u46 (R u42 Z2336 42) 46)⟩,⟨⟨Z450,Z3424,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4000,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1710 42),(R Z2485 u110 110)⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,⟨Z1354,Z4069,Z1354,Z1354⟩,(R u46 (R u6 Z1920 6) 46),(R Z2724 u61 61)⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,⟨(R Z1453 u61 61),Z4146,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R u42 Z2141 42) u58 58),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3303,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,Z3946,Z1019,Z1019⟩,Z1583,Z2389⟩,⟨⟨Z500,Z3475,Z500,Z500⟩,⟨Z1181,Z4017,Z1181,Z1181⟩,Z1763,Z2551⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3689,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨Z1384,Z4086,Z1384,Z1384⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,Z2223,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
