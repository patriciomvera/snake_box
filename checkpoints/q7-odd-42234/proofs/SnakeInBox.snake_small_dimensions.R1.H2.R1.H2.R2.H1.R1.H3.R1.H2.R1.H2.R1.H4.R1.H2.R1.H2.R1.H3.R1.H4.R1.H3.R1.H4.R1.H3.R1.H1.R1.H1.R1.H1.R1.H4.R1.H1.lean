import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773386943) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 11274616849) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3424537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 3391829) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 68726792429613)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 53332287348809) (lf 141303419314385))) (node (node (node (lf 172037) (lf 141304358772929) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 195719848296484)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184567) (lf 136353804124246) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 9298240007368016167084)) (node (node (lf 7084274890716363292816) (lf 15704563818) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 123709622509781) (lf 1876181))) (node (node (node (lf 1122313) (lf 9482761497348356702400) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405299277976) (lf 138553498501216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531274456747122756) (lf 140203907735787)) (node (node (lf 55528894308389) (lf 12214255623) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 123709622395033) (lf 141303956185273))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3457347) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 12885737536) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 130857723322570)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755513507910) (lf 62129722499121)) (node (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 122060556427466) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 12214255633) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 123709622460577)) (node (node (lf 119309428007063) (lf 3539285) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 132507057873101)) (node (node (lf 53330676293663) (lf 12080685108) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 48934106505241) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 15302008932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 119858981978166) (lf 106114751783081) (lf 106114751783081)) (lf 50032947060803) (lf 15638241445)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288703145) (lf 125358956118106) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353743) (lf 1957999)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 123709622509769) (lf 2039929))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064430763) (lf 105563317338136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 30238650327059) (lf 3277119) (lf 30238650327059) (lf 30238650327059)) (node (lf 1387141674136010772) (lf 12483084346) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 6241361941) (lf 3506539) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 99517413499043) (lf 12885426183) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 8265118743802991411352) (lf 1040509))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 1843297)) (node (node (lf 7895918115861830975622) (lf 3408201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096552431766) (lf 138551351017536) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 130857655943338)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 122610110881943) (lf 1657386792527724592)) (node (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568176) (lf 122060489179290) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 12885426193) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 123709890928845)) (node (node (lf 1712273) (lf 3391779) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 7969714099905612644488) (lf 3473751) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 130307900350637)) (node (node (lf 87045020344130017658339344) (lf 12885991488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401697964) (lf 53332287332377) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 141303956250817) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 16107044881) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 12175328519692063703115) (lf 1612349146650951718)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353737) (lf 62129856897103)) (node (node (lf 1306066984232058915) (lf 1105937) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216672815) (lf 119311441666201) (lf 8120893496))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 140202833862815)) (node (node (lf 84022336846697872777953286) (lf 3440961) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163456660) (lf 138550948364346) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 1117020815994978472)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (node (lf 104466222637226) (lf 16107044966) (lf 104466222637226) (lf 104466222637226)) (lf 14832804037) (lf 1144046262788374702)) (node (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 9150593986187708924056) (lf 1040491))) (node (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583378350214) (lf 12986944728738600517664)) (node (node (lf 1253401) (lf 3539273) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 119860189937736) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899919622172) (lf 118761685827734) (lf 141303419363561)) (node (node (lf 100617059377319) (lf 16643981319) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 51133398294605) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 141304358969569) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 14227767313) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 136351522422836) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 106113677893785) (lf 14630821978) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808193998979228) (lf 66526963769417) (lf 2039989))) (node (node (node (lf 1122439) (lf 9482770506747171700928) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855234388183685070992) (lf 139650191573046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184537) (lf 15033221216) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906933904) (lf 69826438324327)) (node (node (lf 93469629776035) (lf 11274616839) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 123709622493337) (lf 17249018041))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 128653061865496) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396149973103861782) (lf 117660629778496) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315628109) (lf 131407546245323)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (node (lf 104466155389082) (lf 131957099724906) (lf 104466155389082) (lf 104466155389082)) (lf 990910679573102740) (lf 1974385)) (node (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588483047582) (lf 122610379350219) (lf 876603))) (node (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (lf 48933703852101) (lf 123710025212121)) (node (node (lf 84628054252200188107210760) (lf 3440973) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558553) (lf 128656283091016) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 53332287348821) (lf 141303419347177)) (node (node (lf 819750800901554310) (lf 17046683655) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197744829) (lf 68725987057749) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548883) (lf 140754603065566) (lf 548883) (lf 548883)) (node (lf 10920724719606218145800) (lf 11275477032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744817) (lf 139103322218715)) (node (node (lf 139273) (lf 3473689) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 101715631349911) (lf 3424597) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953542169) (lf 117661971955796) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 66526963769431) (lf 141303419314353))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 84672462880915) (lf 3195179) (lf 84672462880915) (lf 84672462880915)) (node (lf 97318524526761) (lf 109963377180726) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769480) (lf 15906709733)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107875993) (lf 138552827412566) (lf 101717107875993) (lf 101717107875993)) (lf 114912858317001) (lf 8855504637150434525356)) (node (node (lf 8264866511433774596240) (lf 16107217008) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 119311441764553) (lf 1876149))) (node (node (node (lf 40134926082057) (lf 3162371) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 98966247473176) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3473723) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674337476644) (lf 119859250413626) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 4093911069) (lf 3506535) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 1531274456747122708) (lf 132507192090831)) (node (node (lf 55528894341157) (lf 12214919222) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 136904298930329) (lf 141303956054201))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 118209782145171) (lf 3490115) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168998) (lf 128655746220096) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 130857723322538)) (node (node (lf 8117414157133615939732) (lf 3277179) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755513507862) (lf 1657386792662171728)) (node (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 35738356228145) (lf 122060556427418) (lf 17249050861)))) (node (node (node (node (lf 1335429) (lf 1153061708313116862) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 12215001142) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (lf 114912455614601) (lf 141302345375905)) (node (node (lf 101715094446217) (lf 3359063) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119897) (lf 14227914836) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 132507057873069)) (node (node (lf 35736342732825) (lf 12214902838) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 66526426882073) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1187942) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 123157516910646) (lf 132503030849705) (lf 132503030849705)) (lf 50033081278531) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288703129) (lf 14630568026) (lf 106115288703129) (lf 106115288703129)) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 136904298930391) (lf 991320))) (node (node (node (lf 110512261243017) (lf 3227907) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670170696942895236) (lf 140202833862871)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398212802) (lf 1117024664621449416)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 125905692565667) (lf 12886007872) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 9150593986187843240088) (lf 1024107))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 7896026202252887867526) (lf 3424585) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104465886920854) (lf 139650862661696) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 1941613)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311917) (lf 139654889193596) (lf 68723839311917) (lf 68723839311917)) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568160) (lf 1810525) (lf 141304224522429)))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 12886089792) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 12080431156) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 106113677910169) (lf 13422862408) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 66526426865737) (lf 2072825))) (node (node (node (lf 188423) (lf 141303956119745) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 16107315312) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 131953610063926) (lf 132504104607917) (lf 132504104607917)) (lf 113813212455107) (lf 196819494158374)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (lf 8265082710607389065360) (lf 62129856897071)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608856825886) (lf 136903762043033) (lf 8120893496))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 123155503644696) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 84023517438318590189256710) (lf 3473729) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 1117024664621220008)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (node (lf 104466222637210) (lf 16643981414) (lf 104466222637210) (lf 104466222637210)) (lf 121510330671253) (lf 1080995317913600174)) (node (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 1794139) (lf 1040475))) (node (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 963883583311200390) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813337) (lf 123158724870216) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 62129722712109)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 999917878962077846) (lf 132507192074449)) (node (node (lf 100617059360931) (lf 16644104312) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 68725718605909) (lf 1153060608667254972)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521225897) (lf 14228267092) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 1234000593027235859) (lf 3424553) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62125695672361) (lf 138550545711156) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 125358687682646) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 15033475168) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 53332287234073) (lf 2072805))) (node (node (node (lf 1237127) (lf 9482770506747171569856) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 105565599039546) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243971) (lf 132506789388457)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614182553) (lf 128657893703776) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 61030076833839)) (node (node (lf 1351717) (lf 11275395112) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 119311307448473) (lf 16712016057))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 131951596797976) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3359043) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396146674501730326) (lf 119859653066816) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 100344827939109294114947140) (lf 131407546245291)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 136355146301546) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 62129856946257)) (node (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 122610379350171) (lf 745531))) (node (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 136350717116456) (lf 4228243495) (lf 4228243495)) (lf 12101460473106039095364) (lf 141302345490653)) (node (node (lf 84628054252200188107194376) (lf 3178833) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524816023607) (lf 131954818023496) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 48934106603593) (lf 132507057856721)) (node (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 53332555767837) (lf 141304358887647))))) (node (node (node (node (node (lf 548899) (lf 140754603065534) (lf 548899) (lf 548899)) (node (lf 10920724719606218129416) (lf 12080021521) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197744801) (lf 123709890977949)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 141302345474265)) (node (node (lf 119307817394327) (lf 3473749) (lf 119307817394327) (lf 119307817394327)) (node (lf 66524816023605) (lf 119860995244116) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 132507057873125)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 53332287348761) (lf 132506789224625))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 15033171985) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1450199766641705027) (lf 9298167940976408625308)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 10404369013426501156891) (lf 3440993) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 136901614297257) (lf 139652339056726) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 9298226494919463764140)) (node (node (lf 8265006124671624773776) (lf 16643981317) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 136903762043093) (lf 1745077))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837765199746654370) (lf 100065759117336) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 47830836387863) (lf 3178813) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674337476628) (lf 123157785346106) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 6241394717) (lf 3539303) (lf 6241394717) (lf 6241394717)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531272257522401300) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 136903761928345) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 118209782210711) (lf 3211591) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168982) (lf 131954281152576) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 139654083887216) (lf 35738221977645) (lf 35738221977645)) (lf 1540279456911376406) (lf 1657386792662171696)) (node (node (lf 56628003266595) (lf 835591) (lf 56628003266595) (lf 56628003266595)) (lf 35738356162593) (lf 999920078253801626) (lf 17249050845)))) (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 12482723857) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 1319057) (lf 3490077) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 9445746397716005191888)) (node (node (lf 101715631349897) (lf 3408215) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953443865) (lf 128657088397396) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 139104127639781)) (node (node (lf 53330676293661) (lf 12482723845) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 53332287332425) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 69825498701915)) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 125356540198966) (lf 132504104607919) (lf 132504104607919)) (lf 12175256455500821782594) (lf 196819964190790)) (node (node (lf 120407060603027) (lf 3539297) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 128657491050586) (lf 136902151184565) (lf 136902151184565)) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 2885984291) (lf 17046683653) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 123709622509721) (lf 991288))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 1117024664621449384)) (node (node (lf 85837127663781805736280084) (lf 3285391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (lf 14832836821) (lf 140203773485231)) (node (node (lf 99517413531813) (lf 13422362631) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 9150562459341049888920) (lf 1024091))) (node (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 7896026205551489900678) (lf 3457353) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 62129722712165)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 122060287959238) (lf 132507192107217)) (node (node (lf 96218610196643) (lf 16107044871) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 53332555817045) (lf 16980484317)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 13422362641) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 7969822186296669536392) (lf 3539287) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 139104127639725)) (node (node (lf 123705863954585) (lf 14228168788) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401632412) (lf 48933972287513) (lf 2040037))) (node (node (node (lf 319495) (lf 141303419248833) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 117108525670547) (lf 3359031) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 136351656640566) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288604825) (lf 139652607492186) (lf 106115288604825) (lf 106115288604825)) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 11476967587) (lf 10200743943) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 123709622493385) (lf 17249018089))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 125354526933016) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3506497) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930775) (lf 109964048269376) (lf 34638441930775) (lf 34638441930775)) (lf 6241755205) (lf 1925227)) (node (node (lf 14832345243) (lf 3457393) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 16912449638) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832803989) (lf 1144046262788145326)) (node (node (lf 8412526037914533249156) (lf 14362001415) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084410014100092207262) (lf 6376087579) (lf 1040443))) (node (node (node (lf 1302663) (lf 3391763) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 12986944728738332016672)) (node (node (lf 84628054252200188107210772) (lf 3195211) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136309) (lf 125357748158536) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 68726792478821)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 122060220711062) (lf 132507192074417)) (node (node (lf 783718705347707014) (lf 16912449543) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421873) (lf 51133398294557) (lf 2089087)))) (node (node (node (node (lf 1089541) (lf 141304358904033) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 14362001425) (lf 128104984289417) (lf 128104984289417)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 139650057355316) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 195720318328900)) (node (node (lf 50029725442067) (lf 3342685) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719529) (lf 128657222615126) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 15301910628) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 66526963769369) (lf 2072789))) (node (node (node (lf 1368199) (lf 9482770506746634698944) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497287824) (lf 109963645616186) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314784459) (lf 136904835899593)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 7084382990303170461848) (lf 131956428636256) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 48933972254741) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 136903762026649) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 56630151012419) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3391811) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835849238) (lf 123158187999296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 130307900137643)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 138554169589866) (lf 35738222026805) (lf 35738222026805)) (lf 52232775721031) (lf 62129856946225)) (node (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 121510733373595) (lf 13946306041454304903226))) (node (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 12101460469257547055112) (lf 141302345490649)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 66526426882133) (lf 141303419347153)) (node (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389089) (lf 105181121531399715726917660) (lf 141304358887615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754602934462) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 141302345474209)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 139104396091627)) (node (node (lf 53328528793625) (lf 12080021509) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 66526426882121) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 15033573472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1826911)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 15638241477)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614297241) (lf 123159932829786) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 9298240007367613317292)) (node (node (lf 8265006124671624741008) (lf 16644087928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 119311441764505) (lf 1135043460841767092))) (node (node (node (lf 79791760533807327459983364) (lf 3195139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 102264782405656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387139475112755220) (lf 125356808634426) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 4093878293) (lf 3391851) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545656852) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 12483354682) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 9150593986187843240136) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 6715326495144419672198) (lf 3375433) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167352037526) (lf 136352327729216) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 129758144315562)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (node (lf 35738221977629) (lf 138555109113976) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755446259734) (lf 1657386792661942320)) (node (node (lf 56628540137507) (lf 1106022) (lf 56628540137507) (lf 56628540137507)) (lf 35738221944865) (lf 120960977551514) (lf 17249050813)))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 12483436602) (lf 128104447402121) (lf 128104447402121)) (lf 141300197695649) (lf 139103053766813)) (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 130307900350669)) (node (node (lf 53330676293657) (lf 12483338298) (lf 53330676293657) (lf 53330676293657)) (lf 7084401006900703232156) (lf 66526963769429) (lf 9445818464106941382832))) (node (node (node (lf 1105927) (lf 141303956250849) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 15704662122) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 53332690034719)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751766697) (lf 12214648886) (lf 106114751766697) (lf 106114751766697)) (lf 12175328513094859710530) (lf 196819964190758)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973658265) (lf 131956025983066) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 136903762043081) (lf 8120893496))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148056213) (lf 136351925076026) (lf 12148056213) (lf 12148056213)) (lf 5436448837) (lf 1080992018976014504)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844155546) (lf 15704342630) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564368581) (lf 1144046262788374734)) (node (node (lf 125905692598437) (lf 13422878792) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 9150593986187843141784) (lf 1024059))) (node (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 963880284776317062) (lf 12986944728738600517712)) (node (node (lf 7896026205551422750854) (lf 3490121) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 68727060930667)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 122060287959190) (lf 132507192107185)) (node (node (lf 100616656707747) (lf 16107233392) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238511067168) (lf 68725987057755) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 13422960712) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 139103322218701)) (node (node (lf 1812111379) (lf 3375401) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974313) (lf 119861129461846) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 123708011454623) (lf 14362386518) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 66526426865689) (lf 2040021))) (node (node (node (lf 581639) (lf 9482770506747171700960) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 138550679928886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091) (lf 136905372803301)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184553) (lf 125359358771296) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 136904298930389) (lf 17249018073))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 10201382936) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3522881) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396149973103861798) (lf 116561118134336) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 103366643761306) (lf 17046683750) (lf 103366643761306) (lf 103366643761306)) (lf 14295802005) (lf 1144045712696787118)) (node (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588751483038) (lf 12765570287955624935450) (lf 876635))) (node (node (node (lf 1433735) (lf 3522835) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 12986944727638820388896)) (node (node (lf 84628054252196339615170568) (lf 3342667) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558569) (lf 13422608456) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 1777753) (lf 141303419363537)) (node (node (lf 819750800968704134) (lf 16912539772) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691421857) (lf 53332555767885) (lf 8523604031)))) (node (node (node (node (lf 73733) (lf 141304358904001) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 102266795671606) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 195720318328868)) (node (node (lf 50029859659795) (lf 3318163) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719513) (lf 131955757547606) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 9298240007368016167116)) (node (node (lf 123708011454617) (lf 1089638) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 66526426767385) (lf 2072757))) (node (node (node (lf 1630343) (lf 9482770504547611443392) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405433594024) (lf 136354475212896) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 136904298930377) (lf 141303956185305))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3424579) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 125357211287616) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311931) (lf 139653681234026) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 62129856716849)) (node (node (lf 30239724216359) (lf 15033491552) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260913) (lf 122610245001371) (lf 2072701))) (node (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 12101460473106039078920) (lf 141302345490641)) (node (node (lf 101715094462613) (lf 3375445) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 48934106603545) (lf 141303419347121)) (node (node (lf 10920724719606218145828) (lf 10201735192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 123709890978005) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1072610c4c50bd1307e2ff85e2916721544594c1d871601aa60dc96711560b1a429c853120d30662a28935926a255c4824c17858e30564838c13925622c2608c8e9181f259c4804c0d8d42302e5f488ae981319542ba489392b6224a460c857118123be42988ee89fb11842b084fd0d59301e18a8c00980b168c2b84c03904216a4325869498030e2420e4bff86c60b0a5fec8a917f325c449d4bdf886a1a825cac50f17292e5e12186e8972b0a4c0404b8d902e200a1a3c34716761f2c3e88b4116862e345cb8b9510052e5e1a38b3b0fae2c9c3e88b430caa1f2c5a0879d0f262e5a5ecc4e30bcd2f5e177829f03c6070435781ff127625c444b4b8d868e2cec3e58b410fa22d0c5c6880113be289c3eb8b2717b20a345eb8350971b2e341a38b3b0fa22d0c3eb8b27144e277c5fc8bfb17bd2fe65c6834716761f5c5938bf917f7142c2f04bf9868e2cec3e88b430f962d0440387e7068e2cec3eb8b27144e277c1a88353051a04d40404bf784660d525efc3cf079a02025c6c34716761f2c5a087d7164e1834513899b0c1e01ac1c089df17be0d441a98233026a2e340404bdf868e2cec3e88b4307760f2c56e8bdf15552fd63a38bef9022200a5efc7cb17be2d025f3c0cf019a2e225e3c8bb177b255c4a04b7b869a17a21a3cb7b068e2d0a5dcc3cf0cbe20325bdcbef16822f1c5dc8241048608ec51389df13361f4c5de8b27098a130c25e801b010201ac09b860f17e10d1e5138bb9178e08ec4cd8bef16822f9c1c1806b09c20de456e8b7b068d2f9e5f78b4117722f1c36e8be717de2d045dc8bc70dbe090451389df17ea0eec1e78add010214244018b7b901e2dec59f4bf597722f1c11d8a2713361384035815506a52fbe5e38bb90482090c11d8a2713be266c3e487cd16862c9c26284c3097a006c040806b17de04dc1e78bf382c20d4a5f8c3530306178a5f7cbc7177209041218a2713be266c3e487cd16862c9c2628bd900362fb609b85e297d70ee41a9434797722f1c36f86dd04822fac5a087f3068e2ef44028b4297d7289c4ef87c90f9a2d0c5938bd910052fa6428893497cb031c16c4bd383c60b5a5e7cbd312152f1e5dc82410476289c4ef899b178e2f3c5a187c90fa62d045938135025e02045cf806b0dc2183428885e0979f2f1c5dc82410476289c4ef899b179e2d043e68b27026a04bc5ec8bbb00d617845eec4ef0dc12f3e5dc8bc7069a2f3c5ee8804979f2f945dc8bcf0db62f9e5ca87f297cb2ee45e3834d144e277c5f28bbb02fa2e3a5f2ca27133605545cf86e097c31f944014bc793be289c5e78bc70bd22c9c3e98b430f9a2f845a04be38aee15b45b64be186a60f3c5dd880317bb1f8c3704bc79772090411d8bc7164e1f4c3e68b4316822f741e583bb15562b745efc79f0f262a3c59f82ef0f592f765e7835297b720041a94bc7944e277c4cd85e717b22d0c3e48b41178e183c0354bcf9772090451389df06962f3c5a18bd716821f3459385e917b3196c32c808097af0de41bf8add151e1e4c5db8b3e97ab213445582c49743116c21a857b174215045e9c85711fd2f4642b8ba0975f001c0e18bae979f2ee41a5823b144e266c3e487d316822c9c1c1806b178f18342f34bc38c1a01aa5dccbb906ae277c5138bc316862f1c5dd86e90dc62ee44cd8bc516821f3459384c301022f361e68358978f2f0c5a18bb9079e0d625e2c383173d2f0e5dc8a2713361f245a08bc306ae2ef63e48b4107062ef25e1c6e7173e0e0c1ab4bb9944e277c4cd8bc302a62ee409a8bc117762d0c3e48bbd16822e7c3734bc18dc61ba413784e300d52ee65e18153144e266c5938bc10f9a2ee25e1ca2713362f1409b812b164e0d443e68bc316822e7c3714bc5944e277c4cd8bc7026a04bc1a88bc30dc61ba45cf84c3168202043e48bc4978f2f1c59f8b270fa62d0c1a883cb07762f265558ba915b92f1e4cd89df144e0d440bd8bc30dc61ba42718bc700362f2409784c300d602041368bcb851e06e25e4cb270f9a1e4c5a04bc7944e277c26284c1164e02043e98bc5879a2d0a5e1c17b144e277c4cd829301021d2c2858b430dce1f243e98b41164e04bc5cf4bc1964e1f345a087d316861b9c513899b0692054c1bc838106fe2b740358a8f096e2f040be8bb7167e203c4034bc1964e1f4c5a18a2713be02045dfc74d0dc52ef6513899b0f921f4c5a08b27070212f40354bbb8e9a1d2c040486d90da218602b8849909221825dccb9f16812ede18287ac976b1cac35748439086001a5d9c4c50dcd2ec60038baf80ae210c4af885e975b25c445a4bab901e200a5d4c2fb0f592e9e1318350974b15f43d54ba390ae116c5d0c93b0d592e7e38a871300d52e762618b9b8cb217825ccc37306a52e5e5be8b3e972b1e7c5478793167e20543d6830515b92e4e3568b389723119425f842c971b1f443eb8b43164e19645c6850b0bd217841a68b8f8fca201a5c6c803101a1f945c5c34d0bc52e260f381e9170f001c036884712c221b25c2c86d00d92e0e4278968970310a43704b7f81be15c25becb6d0f552dee3d683050f3e2a3a5bcc2fb0f5d2dde1828aa096eb2dd458c859915dd2dd62c1858715e52dce5518587154d2dc65b78aa1060a2a025b7c2f505f62a125b6cb6d16de2c0c2c18b0696df163c2be8b1896db2c445908579167d) (ReplayFast.packedGroup 6 0x32e637d8cb89827198c609856f01be27fc6898a070f4a286c699c5970f55344e68987ac9827282c6098a3b0f9228fc3d686630122023402c805d1a660bec3128a1310421a5269bc0a106a5304e4d98603144e182463e8a1a9367198c048808d00b201745118d43136618743118c131a6d35565de8910945f024404787290e721e343838a2e93671e744d94d538e521b826a8cd331a26282a6a7c95712a9353622d8d4b8a3a11ea6a4c5930f55304e4098694920f241c60982c49a8f031c17c8cf50752240416c4c01811e02341968c009a87350c02e805918fe28dc2db87930c45351616c8be705ad21be437806c980f0c4417f830b1426282c6038a06996732cc50949b39366288a6a1c05900ba153430e4d3f88b625062b0891112ae25043564d378fa628fa698c815192524a649589289a03005c09b8ce098631bb434f49b38f9a28ea46bc43b0d9519ee37d869c8cc734043318d3e8cf330c448846639a0234c450f86791426198c3d5808d011615dc2c589ff01760cac08c4663940e34c450f86630f5a0bb4666867b190a289a33cc679176e281a33ccd31143e198c68086790c8a289c2c18d2111ae1ebc50b89ff0b7626ca33ccd371a62340402e80590c4219e43d689b385f60c446818a0b13fe035c05d89b29a831e845144d3f8f2e28da69ec3cb1009248663389209a771f3c5074d39945e1d043c64d379a623404039806f0c12184c3304d3592e2253a699c08d01160bb417a82ff140e27fc2d380bb023134c66988663947e33f4680807300de182430986629a633404325805900ba19543ce86209a5f1cac3564d218b321eaa686c7650e522012646c0df1919235e2ce88d698d7070434f48519282214445d82d6916b31ac45a4d0180ba01646808d0d0c96195430e4d0d9a1a34845138a1b0f2634b663e8a369a571d543704d298dd61a72693c0ab058d34960f186ae9a47163428e866e9a4328fc68086410fa6288a45cc95d1171347e35789731a3b257449f4d1b83820b0c6058bde9a330b1c29e86a09a2f037c18f81169a2b165c3d74d13811a022c176830b13fe344606f81169a1f165c46b4c07811e02346034d0d9a02017402c86250c82188a685c7ab146d34260f386ae9203244c49588bc909b21344804d0788b610d4682c561179e1502681c08d01160bb4188811713fd340650d8d01146e2e9450f4cb3811e023417682ff1965340602e80590f2628ec31286230c8a33fe3e48a3e99fb1f2451d4c658382319267dc42f19f30704350490b8f32281a42bc90b10ae24843384cf78f2628da4d9c08d011601bc4d980e901de0c6408c4cf5818e158a679c57d0f5d339e06380ab0ac6339c1624cf1853e1d92677c5770122023440c85bf0d26285c2f58cea99db19143494ceb886a1502674c6290cdd339e63388a899cb1ca44014ce3864a0b9a0c3c1870ce9338626485e891af0c443d8485590aa235a66fc969109f213c499869e99bb14743b44cdb873a0b6266cc1e30d651bde37b8cd7886e1a7266ac2d901f221f645a897110f911de376869c8317159423b80f68153062c05480f4908f2584423486d90da01b212bc25704a20fc2669cc5d08f533461d380cf05b1333e0c483a707dd3336047808d060a0bd46598a12999702ac2a24cc986ba0faa660c6ed197132c66608793146e1e7c5038cb1142615dc6434cb1998228bc65883790fb2283a42fc85f00ad331e17687b0996328bc6588cc0998b189c3494cc383822f7a658ccc30fa21f646588a3e9987023c0468419102a1f4451f4cc1945e1f2c51d4cbf8776106265eccb9142d32ee0558542997310d434e4cb786161eba422cc190d39210e4228842996b116c2b04cb394160f0420d4cb18776283a657c0ab058932b621a8cab8d3a24d42a04ca998161a7a479c95f11e50e4e21484df08990e461c98065072130761c68c1c994f0c741714ca5833a18643484ca39006201c1e28b94994313bc03586190e49327e275844c993b02340488a1f144e16ac34a405b80b6017404887250f21326e183804301f532662b784870ae9325e0b9817f08312f0e3078bc2992b0f0c405c7491015324e1e0880699230cd40cf8116991f170434a4c8d8b4e15c2645c5870f55322615a8414990f0c143d74c858b061eaa641c2f50f61320617687ac98ff15dc3d5484d909a248c3384c7d8b1e1eaa63dc4690ae131e60f6822498ef07bc17348ed92ae23b263ac64918e711a42b94c718aee1eba637c27707dd31b63a08b8c98d725c44974c6992ba243a633c9711215319614f820498c72fe449748c990e225344644c6188b61ab2611c3291845317e154841298bb24ec4b888e6988b31142a44c5b9202259c4914c598cda11fa62bc13706b1227e42a889e9137257444d4c558e361e4261fc71b187d2e0e5c188ac98a72e0c4814c518e5e1ab2627c72f0d5d31361da82e498970f2c1a94c49915621fa623c28f010131164818677109e2492621c8ab119d231646283709157259c4554c418c8215ba498c967126130fe38e806a987b24ac44248cd916a25c4466488992be222261dc18307b130e61bc8352986f1bec34f4c35856a106a619c37f06a530c65de86b2985f2ef4357489d90a22272616c653098617a24b2c96712c930ae01280210a8930a65d688a8984f0eec5cc4c258b42192c2b74c23856a)) (q (ReplayFast.packedGroup 6 0x8ec1a84bbb8d7e2c446d68aa51bae378458386bf16222eec1b98417033e3722435c86b00d9378635f8b1101d634845764dcd8ca2201a6dec64b100d36de31385150ce9366e3a0880484ff09fc13e82d699df167c65b4cb1866a29342cf8329196e2a225ddc6bf162203ac5768cb1162620b45dd486780ae247c4334cb19b2e1afc58880eb15da20845ddcd21160d25562f78b048d131a243c8493b8f1213a43c746bf8d7e367a453c95512ae249a35fc6bf1b36229c581833701d62bb44e98805100e1e543e38511161224ec58782b51962253e0bb841a927724ec58546bf9b361e4c58988a7160603ac57686bf0d8a2c245858b0f1b2e24ee22d879316261bec40288070e52318c356893b12e2253c3b1862708b611e44a048a78f262c4c6cb8d9b13a6286c5dd48498c8215b2423c847000d03ae07582ed066e1eb458842a18542015c42488a6906f09041a840eb9b5a2a9407587a3151233bc52682f3106e36c43ca8b10921f0d6c1a848858332105a075cb09106e33bc526888501d62934588858b1bdd03ae15a8b0f052e36b45528837018e03ac6db879316261bec3e48b15100a201c39486270eca243c4a948859b5a2a9441b8cef149a03ac20a837315120bcc4428b111b63162c3d848859b5a2a94526841506e62a24179841b030a0dd41ad80c7143626543648de10f8e36f42df80411b8a03e41ac88851bd224ac11088bd1b9933be07588370ab637b46d88cee9bdf1eac5884db181d637b40258837132a37942e0819f023236c420b4ded8d9217143e34deb813e054405f4de9836a075a6efc04b021d37760db83509b83012c2e281169b7b08a411381bb03b60b0c61482da9b430b6c0dd81db044103ae07588370ab6366c677cb111b821eaa075cda10816274c41b855b1b5a34dc07584111b7a012c2e28ddd19dd36866ef8da1162936c604e8db09bc326546db8799149a012c11482270366075c135825f06a1368641b8de1162237946d08a4d0b161eaa6d0cdad154a067c6d087ac9bc3209c6d24ddf906e206c6f08b109b7b36f458a8ddf1621379e394880c9b7b36f46f2cb111bc7156c5be4de18ab6377e4108b7c9bb30a241ac4dcd83b60b6a41bcddf106d372e3e88b0c919314ac34743b38e621ccc03688c9076520de58188371b9a372c6e8c6c90b5e1f1a6e6c8371b36372e5888dc99b5a37445524dc384860d426dcc3730f4d20de6dc8b030b62012c08b8193106e37345898b030f92372458a48378b62012c08b8dad13a6104420688370d8e089c11481b303f20a241a84837932a16c40258115022e055c2068de11622370c6d68aa51b96376441b4dcb822e064c6e54de18f3202fc04f83529bbf36b455287a315121e546ea8b109bbb05e41a94dcd809616c44e98a1b132a0de420a841705520abc0cc808100d611a4291849d0872327c27687f29b7337346d68aa51b722c446cb8ddb962637663cf8dd79512375617a87ac9b9b2c0c4e98a1b1b9a2eee40288070cbe19545dd8b051ba71f5c5864dcd9b5a2a946dc8b11160637346e8ca4d1b9f0bfc3d64dcd81ba372e40a8b131b93274c50d87cb0f9a2c345828bbb1b8f19544064db996061b242d78db89b5f11446d74dc582e2053c0d14dc38096067c2e081169b832c44581857716da162c526804b192136fe58687cb162536f64168da49b5f145424e4dad863a31341718daf1622286c4e981f11b5a367a487c95d121e158a6ddc7631a6b34d449d4db99b361f1a6dbc5770b0a16245838aed1b6b20cc6d9c6c90f8d36b640d8dac9b5f0c7417181ef03e231344e98a1b132a1ea43d585771b5e2c0c5b685870b162bb452680d70096362c0cf801b0232020423285250946082c2098db186e60ddc05f4daf8aee274c50d899501be03940718a4d0102006c2ce846b160e19242b64dad900a201c2888181010136ae31385629b5320d4298878e9b4f18cc2b14da58f922c4a6d1c35906a2054c5e04da185da0bd4544872186e6104a38fc71f00d21c826cfcb150f9236763c98b129b37209c40d8d999626365e3e48b14927f257449f86ae9b2b031c2c485649b27185c30c806a9b2318c433a84f50ac10fe620383f905c50e3e0338069071d363e28e872b0dde1d8a6c6c5790a81362e1df80db05c93626274853299631d043a48cb10101361e17b8d85873a0b5a655c4350b1a32aa6c1c7db165936063ec8a82988f00f46234d7f8e920f344024d7d85561d243c74d7b8b1a33aa6bcc1c11aef10d46ad4d7587a6201a6b9c7d714ed35c61e9865f100d35be3ec8b1c9adb07046b38c6a9ad727cc0404d698fb22b0a435c95f10d5359e60582c29acb116c6314d6388521322631c6ad18c61a726b0c6291281357e4068803077621026aec9b30c120174609855b0c062df451b4d5b8a8224d43504d5787960baa677c11702320274077485190a21ad25d1c43508f630442a040f381e6150a02ecc131456198c02c805d0f261e5c51d862519fe1e5451487971436024404688190d2a200c2df8cef0e52285c5d188fe920725744814c9d926a1a72499c95d1265304e64e8c1319ed22064ae8880993b28ec6098a370cc6355c3348c9d1ab3206467f4d57982628dc02c805d0f2e1892475c95d11d5304e6098a1e9a871f5450748bf91b222fa670c01701423382689c9ff01be282a609cc7f1825) (q (ReplayFast.packedGroup 6 0x1502741c58f0f5d3a062bc85429cff10d42a44e7d8156381c62182c49cf708e43714e7986ba06241f5436186c239de05682c49ceb1f545b58e738f3a2c52738c177083139be009800f007939b637e851b0ec539ae2848d629cd317ec2fb8860985330a44dd4c178156305c4a54e618bee39824a5c59119751c0e38180571295399e72087ac9ccb169c731c0df0add07760f081dd170d398628c866e9cbf1c5c3c34e5d853e0fa272dc0df05c939660df82c29caf2d6428e8af89cab0c243d74e5398b61502728ce51160e15ec5794e518af216045764e4f875e0b62726c6f310c1392e18487ac9c93022404286749447288c009800f002223724ccc29f1331391e3ed8b349c8b212c4474e438bee10dc2a04e419c820c3c1828a629c8329a41848a849c7f1eb471ece3d05fa0c245404e3d94c60bd453249bb86ba26ea71dc7d50fa62b0a71cc2350dc938de32e865f002538d6281850d094538ce1218da29c63146c28b886c9c5f1f2c58e4e2d8f962462715c28d052206e2714c2430d7e1b8a713c6bf0dc1389603f85090dd226c41224e238f9e1f2c5654e218a1a14242164e1f807e00ec2b840ed830203b270ec50d08e5386e3e687cb165938665af86f51699385e0be8138968f1a7447149e793ce2d6437a8b469c2b14443aa8e0980f619926f4c07900ea1992683c7710ef21b8261cc7cf13f71f2456949f7830203a2480c56312020b6a4f9c9f313ee16642cf8a5293ef2bcc2ce8a4a93e72cfc52e859b15f927be221849c8b0b278c2c249eb830203ba028c08b00a1279e37786fb1689278e4e98b190b16294a4dfc6630c0e26fa4efc0e305c9276e3e689d78f9e2b0a4e9c5830b3a293a4e7c94d0b0625822f7c8dd0bde25322c2cb3f1642161452e49cb951e2a2c2c18a98938f019c09c49c38dc226c439341d1836a07424dfc5d90c1626c403549bb8602070416149b7898a10b24d8c6e104c61ba24d5c18f061a0fc20e8c25f03a126661ce82f703c60b5c4bec8cd07d125c62bd8d068037268c00d4961932e25824afc99512bd25764c8895c92b7262c4ad49579356255a4a6c99b129924ae4d3892a923f26bc48f49199342246248bc993122d244e4c4891291f3260c47c48f5933e23d2471c99d11c523864c288e091bf263c46f48dd933223724b3c3b5187102064c08080919725fc4654039804e00e2017c97b005d258e0158de881070a047044051804e0142026c0270099013e013804e808f020c023404581060112024c0830091011e0188046808b00c4022404980620122040c97d0101004e009808080230044040400f801e020200dc9ef003525864eb801a92bf274c00d495d9396006a4adc9c30035255e4fb801a929b277c00d492b93e6006a48fc9fb003524664f5801a922f273c00d4913937e006a47cc9b7003523d64f3801a91c7278c00d48e19376006a46fc9c7003523764ed801a919726c400d407780ee006a03ac075003500fe01f801a807b00f400d40398072006a017c02f003501e603c801a807700ec00d40579196015a036c91f00d921964a6886490972534425400792b6001a43dc95b10f521764ad885c91b7258447a48a392c2228a450c95f114121d64ae887490ef259c43b41b192ce06c204dc967013523664b3891890e325c4438489192e2245a434c8d910d1221e46c888690e724ac439414d92560532446c92b122510964ab84248fbb258c3ee44db91f2136a212c8e1084921de46e842490eb237c212487391c61092438c8db084906c644881b0829b22340a6409b90ea026a434c877013501b6439806c90cb21c4036405790d2015a431c86300ad212e4328056800f212c00343b38e5e0eca5f3c03317cd2e2601a8b889c270c2c68a4ca3807e328a054c3030151016e047805a9c231cac6304ded867637b26e0c33b1b81383e18f8d8a992b207c64a4ca5905a3292666c2ed199938362c18c8681a700cc0694191810a0642068c03301a107ae01a81ea88c700dc231451f8112147a023c01f008d011600f80448a4302242904049803e01226f4c25f1bd138260478e089803209c6004d898122362264fc02d193d14e6048853888e700fc239446f807e11ba238c03f08e111b601f846c889700b4225405180720142299c0910a6514de04885368a6b024429a40bd805202f205fc029017d0ae604782b8856f023c15b42bd811e0af20d0c08d0341069e04681a6809b00e4026404f8072013a0d1c08d03452e5601f8b9481cf00ec07340e9807603a2076c03b01d907de01e81f681df00ec0774447805a111a15dc08f0575076601581d8834b02340d241f9807a07e20fac03d03e91136016844c889300b4224444f805a113a0ebc02b03ad074e01581d283ab00ac0ea41d1805607426e2c08d1b8937ae0148dea9ac7137c6b14393805a0e4a705c5ab0ad9382612e82ba9c0f063c18183ea9c0b05843128e0380d20e62700c04b022d37fe26185e09bfb130c3734dfb8a4612726fcc4c30dc137ce0cc841c9bb71444281878e9b3b1e24282879081d7367458880eb076a2a946f98dda9b3b37cc6ce4df78096128a6fac4c30a2537ce07583bb1b2d37c61798be49bc3012c08c4dd78dba179a456c95d1159251e4b389469b93053c20b4cb182fa0d4a5ddc52f0d251afe384870b00d503ae35f8b1101d62bb46588bba9b5b) (ReplayFast.packedGroup 6 0x3d444ab8f730012002c0068f5112ae37342f78f990cb6196404089a10f96246412083590bbe1ba2210c42109592686004800b001a26827a8c5ef1b9a2054006800b001220141dd83c3078a263c7a880809b9b17bc6e64fb987fa1a427dbccb511e93ed623086ac9f57033c2b14f7387763d0a6e6c00b001200344068803077620544d0cf67131d17be4c58f73078a26846e6800d001600242f78fab12553ece4e787aa9f57266c4c487a518fa26524d0c00d001600247b983c51f56258432f8807102a255c4d08f97001a002c00487cf11be3eb609a8fad0bd126863e589a09f63196c2f04faf826a178a7d6c6df06b13eae4c58fab1ee537364108dcc9f57156c006800b001217bc49582f5078a3eb440386511f553eb62ad82f5001a002c00488211f57273c3d745ef878a003400580091036201c31386510cb6197c0c081771336265c7d588f90f261e643cb8957122626542f78f409f5700a40138339021d3dce7b9828d0e9a2684006800b00121f2c3ec89571f4e237a7d4c2fd0f593e9e1dd8fa586f20d427b9c0810e9626842888f73100e00340058009102a1f2c4ab4f7381021d2c4d083bb1ee539e614382b88e6b0e8473c44d1902a328a267c7350c7a1fe20a1c3ef02860fa20a5c8131005051626784d10a8105060a583eb028a05042a1414b8296051c2a14fa38b6215ba7d0c2a905293e7e32288069f3b07c41de82e89f371f344ab4f998012002c00689571f2f1f3446e4f9587520b5a7c9c7ad12553e460cf841a9f1f0b5c0f1899e9f07009c0158f829f1b14c42524f8b830605f41aa4f898c9e2fd27c3c65101013cce3808f3303493e167b789609f070ad41144f818e921d1c0404f7f9e7a26ba7bec9af1ef71f244ab4f799872255a7bbc05f0052009c08c811501ba0692476c1c111da0b1a7bac061004e00ac112822905060aea7b9c7d9131d3dc6006800b00121b1467c88e09edf00a40138e989edb19042f18efb18813dae1b48d1a9ed320647a24f678f9e255a7b2c7d5135d339e2bf8ce69a8f15fc6a3484f83820a7c42788d107d13d8e3758d6c9ec31f4c4d74f5f8fb6263a7aec119022a05cc0d24f5b996a24846914f598e0e1b827abccb5133d3d562bc8f53831e213465d4f518cb21f6c46e4f4f87763d3640d88069e97189c4034f498df6006a7a3c43708662ec27a2c7c9135d3d0e3e7898e9e8315e467a8bcf12953cfe0bc85e29e7b1f544c74f3b9a7e23d279cc5090bcd3cde01480270326036c0874f3588da15d2799c175100d1c060bb81a486d71c041b587e09e63070c34f4f2f8e221c3c0354f2d80ce019439242dd8cf21592101c1e3018e116c0218d951222245444e8887117e080c07c83e505b93cae36184a49e53117c2308b869e4f1f5c5af4f258156303c2a24f23825e179a790c7cb16bd3c7e2bf80ab120e151278ec53109453c6e21384729e3314c434b4f178afe32ea78ac2d917ab2f5445b4f1386b209841cc4f1186a609841ac43b398d635b40f1892f06d22fe45d686af05b60b5c0b683b29e1f0d7c4cc427982e21a3a0d7c279035e08b2786c1c1109d3c2e6788f0992622542783c17703413c161e583509e071f3c780c34715893bfe5138011001e253277ec5e30bd20584270806a975f06f45d74efb82f2039a77cc6c10096128277bc7ad16cd3bd6008801300753bce0cf811888af115c2b04ee58a5e1a5a759c2b30f19093e3208ee4845f1e7475941ad835a093c1174ef1910e245204cc88901313bbe0cf8690995f0c0c6574eed8906109c2244c31838230c2775c64d0c9239ba774c75d03fd3b1e018803513c20704100408981123b1a771c08d0122304c34946639dc6023404886630d2d3b9e0cf85ad1a2d3b9665286031dba178c0cb813901423102771c08d01221a52770c0370066159276fc86b10b2011a76ec6030c821a4276dc05711f917c62f885409db30c241808ae69daf0d7472e40f398d2240c07985629dab15e42b0430d861a063c1f74ea9877e3aa2769c5b11cc53b4637f87649d9f10a426f84489d9b116c23d4ecb90ba218a762cec508f5135e28d84d70ec53b260c681490ce1034e3ec8b5e812b02540694b8397060b12763c0870ecd38c60448e309d8b319c4734e8786063a1a472c8af177a3142231c8e508c53b0e28e87669d831b843f485e09d7f141c264488f911e178275ec5fb1c8b02b42a141918ce219bc0b381910a363912703c35d1c0d3aee021847c911f05f42f34865832221944474eb98cea13443384eb783e60b8a75ac151013e02f2759c7a116953ac67348b849d5f10ac283846c9d5b15dc2c78b6d1cc62972755c5b108d93aa61de8a069d4f02d40b14ea589ba14ca503ca07001e004c008891292ab160c59241238bf2255204cc1690132048a751c01111c13a86008892a9d3f167465b4e9d85661e4274dc79713a13a6606f81149d2f02642b14e759cea0d0c61c4e958b66398a749c0a70a8539d673a8e918faa2a7273ace751d1f1f545a14e759cea3a363ea8b6a98b339a44a548ed916230f442988af11da02ac2c88043086a33ac62c8c9a9d1721ac5c2886f000e217c73484309d1306dc1224e759cea1f54744879316d13a263ea8a7f06123a0a743c35d1cf93a16575839d157109f6483854284ef09dc13e81fe8a9321ac5c2885f1cd210dc2a444318862)))) (q (q (ReplayFast.packedGroup 6 0x266c31982ef12fe25ec006800b003a002442889931fc216f419d87c3132a238403187290ff225cc4bb88ad117231a44948e591cee0b5c22b8e6103be21b2799c4ad130218844f58dcd1306017c01480270012069407783d91fa60444087807f050a3f843e1806390a2018c4c948518aee12b44c8898b1b9a260c177800d001600242e28e5c80c726046e6898300c611d42998851130a0cec7f04851895a26444c589eb135e0ea4310899705de0afc006800b001207ec19f87c50f1e23d400d845b03c61cbc42849eb8c42265c4c0899b1b9a260c15f84ad132200a4013800d001600247bb88df1fc23ccc79d88bb117a353c4468f7b132a27ac2bc83cf01de044408785c506761f0c4c988e11f6e200c3138f569f6f003400580090e523e0400d829f1d853dee3cb8fe093d712b415f8981001200340058f7711be3f847998dcd130600a401389eb02221ef408749eb9f6e0024006800b1eee237c31084ad1322262c17782bf13d605e47bd88069f6f3cec45e888d095a0afc4c08009001a002c7bb88df1fc23ccc31089971b9a260c014802701de044408785770b8a1f0c4c988070c4e3eda79dc4ad057e2604004800d00163ddc46f8fe11e6600a46e68983004e3f3408781110b8a0cec47089930f8615dc4c589910c42265c1778f3b07363e3a79dc00d0016002440288070e52189c79d4fcd9fc200243108997057e12b4030805f01de27ac0bf8fcd1fba201a799c06100be06940ba81711fbe3cca7f3c98b130237344c184ad13220bbc02f8029004e0b640608fe7022139661b28e589fd70f341a8425186ca0b0c12883e890d3029c4344fe986b60d4a7f0c98b0c42265c4c0899b001a002c004892b0b0612b47f089909fcf06140d281751fcb05c47414fe38f3a255a7f0c2ef0f5d3dde3108997095a26444c0899b1c1a269c006800b00121e4c7b346219b9a260c256899113160bbc006800b00123ddc3104fcb8e8221027bdc06100be0034005800906a60e644078f929d0712b44c8898b05de0034005800907d633241ad8fca8c4312b46e689831302188406e805f004e00a47414f7380be00a401385a71d070444380856e8c43003400580090c4226bc741895f0f3a3dea741c4ad1322262c4c0899b05de003400580091ee63a0c4954f738c4226bc5bcc00d001600243c98f7a8c4337344c1898116f20024006800b0caa237431089951ee6269c3c98f9a8c43017c016802900c6169c3ce86210ab13f7e1a98fdd901e0e627edc24106b13f3e2b5849c9f933b2c0224f739302266c4c584ad13220bbc7414b799ee62de27bbc5770b6639763d7892a96f312b44c0805f034a37344c1898b13220afc030800d001600244ab83991f9239742bb85b316f224aa72ec4ad132226046e6898313160bbc0148027001a002c0048f77022203047c984ad13220da46e6898313160bbc006800b00120cec47087cb05b2246445c8c6d11a2397400d4fc9895a26444c58061001a002c004839b073a237c1a88fcf10192606004800d00163f244b08fdb135e192c25689911ee6255c6e689830b5a262c17789810f9a2374620856d01ba3f744018b951b793f76006800b001220647c94fdb8012002c0068f731ef53f662c987ae9faf0a243714fd584821ba27e9c29307b13dce004800d00161e4c7b9892a9f933f243c98fd2979b09045e64fd39f923f4c4d78819001a002c00489570f9e1f2c3e688df123223743228803100e1d2c3a683cf01013f4e006800b00123dec3c98fc99f9226544c584ad13220bbc006800b001233cc4954cd185de334273bc3671ced3f4640e880288af18f422b4cc985de0e746644fcf851a02043a582469f9b262c2ad84ad13220bbc006800b00120304077817905b205fc1ce8fcb86a6237a7c6c02d004e1b1c7c64fc99b9a260c006800b001214ec2dc8f5112ae3f147cbc5ff1f2d3f1e01480270012045408c817301dd3f1601680290ab13736004800b001a12b44c8898b05de37344958fc51a2a26527e2cfc51336003400580091b9a24ac01680291f8e23742ff85590aee32da7e3c00d001600243ce8f9a9f8b003400580091b9a3a7c4954f6d981e252a6e6c98b095a2644177800d001600246e6899b0f26255c65d8f1f86d202ac2fc859104f932ee3cb895e831715fc0558f1f058a22a44588c67187a062a483c0ab0afe241c65d4dcd93163db44cb80c7095a2644177800d001600243c987950f2e255c4ce899506d202ac2bf8dcd19ce0b1431388a911622eb44298c3d05b232ec07a83a90bd606144d788190d213db6078800d001600242d58797132a3f142f5879312ae17cc7b688dc9f8b12b44c88009001600343c9895706d2262c17780ab058a22c4456885312d23f143ca899c9f8b003400580091cfe245c7de89a3118f1b0c4634fbd8df61f8273fc5951cfd12b6006800b00123ef44d384ad1f871e4c4ab48ed815623b2256c4ad1e893f0607b887d05b53bce2e18ef29f7f20c436187c69f071b147c14fbd895a26bc006800b00123dcc4c48fbb8f3e3dea7ccc3350bdd231e01680270a6216a4252437186e2212c4634f739baa262a644c82b1911114e2298b869ea30024006800b0f3a257a779c3390bdd3736006800b001216ac2e185bf132e23e44c984351e3d268606380ab1e2917be01480271de512b6006800b0012) (q (ReplayFast.packedGroup 6 0x240158f830452006c14b8f370f261e5c4ab89950df61f2465c89af12620f044a88d0c9e9b169c7b74f4580c60f241e380809d9b3dfc4ce85150a62264c21a8ecc9d07018c006800b0012030406f8e8311f13d0e0c780f496f3003400580090aca2de472e4d3d9efe330c4ce4b79801a002c0048fc316f2266c7a288191e86115e03183cb100a0b8c403829108ad2de60058009001a1e6448980631efe26747f98995132200a4013866916f226bc7fe89831cc23d742e28f4d132e264c087843501b61e4c4ab83690bf2363448189691f7a1f3c4d188df102e3e0469e4ffd80160024006879912263fcc4ca89910aca3c7c7e14ff993ee201a7fac06307360f2c743898e9ebb017c01480271eb93fce3cb800d0012002c7f6c92b1fcf15943d74fc79022201a7bec6290ac53d36031805f020a06940ba82e48acb003400580090aca257c3cb8f3d8f5624aa79bc00d00160024413881b1ef939867e380628acb0bb4031800d001600243d589a70f32244c79b893d1cc226bc2b288f9060e0c0c4c2895d1f0623d400d8c4f03b60b8c3ea83b511bd159673089af1e6e24f448687ab134e018c2b28f3d1e993f1e2d98f6e9e7b0ed479e4f4d8016002400682ed0f32244c031805f0052009c4c88301130a3fd47e345658016002400682ed0f32244c03182e505c6030406f81db132e369c4cd8ef313220c044c288f50aca313c36289a29cc33cdc486800b0012003417687ab134e1e644898fe713220c041818985130623d47f68f4d1cc21b2448b4fed80c6017c014802707a63f1c170810f1fe604527e3c061004e00ac10f82250d8a3f1a730c06305ca0b8c06080df03b639827f3cf37121a0bb43d589a700c60f0440d82e501823f9c06f8fed132d3f9e03182ed07820b8c172881b0016002400687991226017c47c8307130a07c47a6820b083605cc07481a301021974705850f10113cde0058009001a0bb43d589a70f32244c0318ff1135e3f9c4ae83c110360b9479b88f9060e26147fc8181100d3cde03182ed001600340048fe712ba0f04171881b1e6e3fe44028ffb801637327fcc06305da002c00680091fce25741e082e3103607c440388050a2202027f3cc0f0016002400682ed0f32244c7bf899d06020c0c4c289831fce33ac3e38ded0f26170c4c98957133610d47fbc5f90a813fd6170810f022a05d47f9c5c303493fc63d58b79134d3fbe26187430dc115960168027001a002c0048da70aca266c228845b122e16fc2504f4d85da018c17280c11e9a265c7f68ceb902e33aa7a6c06305da0b8c0f882e50016002400687991226037c07288f901020c0c32e8f4d12b93fb67a585629fcf3dfc4ce800d0012002c49886c50d92006c4c98fe599723f0a7e6c0df0b5a15c27bfc063001a002c00487a30f2a244c4958f7f1f9a0bb4182830906160b944ae89851306037c46a87aa9fc317847efc5110dc13f763a5865910193f36006800b00121e547c94fc7850a0aea7bfc00d001600240318fc712ba0f041da8f7e9f8f003400580090f2a24ac3d18bb712253ede1e58f99901a1dc44034f8f863e3e1e06f8c4c9ef7037c2d68c409eef0f2c4064f5783421a5279dc3e910aa2422799c28f03e93a0e0c780ab01e939864cb845b05b9373614881f499d7206c7ba4cc583b60baa637c1f505d527ae03182e305d6037c1a0498b903e0f0440248d58aee00340058009132e273c2c58f99130509ee13d88d4930306ac16148d584ea0fa2428cc0f19d51f0e3cf89568c431e944af44ad8ec20fc20efc1851989018e03181de88af193c7c344538afe33d2031c063131212b44c8898b05f61e644d341df8f5a077c4d3427f8be6150a0efc0630f322622031c4ad1322262c4f589af0752077c031827f12f221547f3427f83be37344c180270052262c3108997095a264417789eb135e0ea403182d9018204440c28cd11f8e26044cd863312fe25ec006800b003a00243fc87c904fe3f9c4ab88d111aa1e744568c69125226547068579134e3644338833b170a238472c8e6880c7077c0318621132e26044cd89eb135e18cc256899113160ea46e6898300be00a4013800d0016002445e88b90f92223446889570f3a26542bc856301821f0c08841df8c42265c4c0899b13d626bc31984ad1322262c1d48dcd13060bbc4bf897b0052009c00e857703be38344d385bd0b8a26544c98453116e22f445c8c0f1156223449488d112e605042b184571cc209443fc80c1019e21840878b85030a31ba229c98b130237344c184ad1322077c4f589af00c60ea4177805f0052009c16c80c1021e06140d2817108a625e442a8e8288a712b44c0805f03be00a46e68983004e262c310899713220bbc4f589af07520b64060810f034a05c40c280cd05ae33444cd8e0d134e17144c9857700c618cc4bf897b001a002c00e80090faa1fe446f827f06a63a0c1ad88d1115a31a416184570ac206ac22947c3830a3f940d241df9fc215dc31089971302266c4f589af0c6612b44c8898b075237344c182ef001a002c00485c50676264c4708f8f117a22347ab40639e6605d46e68983004e00a40bf81110aee043c03d84ad1322262c1778061001a002c0048063056e0cec72e40639e6605d46e68983004e00a40bf81110aee043c0b2807d095a26444c08621132e262c4f589af0752) (ReplayFast.packedGroup 6 0x1e9449589950b2e15f44c18e9912c103de00e8577001a002c00480f705da0b2c4d3856513061e5c4ca855f08ae245c4cd85ef13220c044c28f8d0d923dd22b2c565132e0b2c4d3800d001600242bf8cba8acb0b2c4d382ed0aee003400580090f2e39844ca88f90abe115c1838303122e266c4c28db512b90b2e176857700c600a4013800d001600241828309061625744c289831d32235207bc00d001600247c982cb003a15dc031800d0016002422b899b01ee2614192855f122e3e343648f751e6e1f1a22bc063001a002c00485910af2260c4b083271cc103de006800b001203dc3c989571ed21f244d787cf08ae237a2afc57700c6003400580090b2a15ec7c2898281ef0b2c031800d00160024193832111f203dc4c842cb803a15dc006800b0012257c7e2879d12ae3e5c031800d001600244cd87971256273c2ce89831a1a037c18f8f72803b00744cf427f90222012030c17901d1017e21a8c19198500b61b281c3059500ae32b8f34803b0034005800900c600ac00e83251e790076006800b00123cf4030899704fe017c4cd800d001600244708ceb132200ac2b2806306360c9c48988f90156063c469887f121a248c64d8917003a00b42fc863312ae26bc7fa880f1e9500b6015802d004e158433a84510a2a12743e2849e803b01844cb800d0012002c031802b064e23e413f831b122602ac2b2805f133633ac4c8818f11c2234c43f80f5018603147bf899d127a243427e81c112fe25ec00e8f551ab6157c21981dd0d6509fe006800b00123fcc4af405f801a002c004805f11ba09fc7a88f9a84ff0034005800911c233ac4c8802b0aca018c3d989a706360c9c48988f901ef02ac13f405f801a002c0048ceb0056018c07b89951836003400580090056018c4f5805e8f8719147e8405f801a002400588f900c2265c4708ceb005615947bf899d12260d0405588d311d21f0c48b85bf00bd1f0e22d84351d75017e2b28ceb13220034005800911c2244c47c80ab11a62544474802b068201844cb8f7f133a1f0c00d829f00be14543b387690e521cbc37d89af12ae19145d5405f80be00b4013800d094a12743e084731c3a01f47ab47c3805a009c7668f2a84ff3dfc4ce81c1005a009c006800b00121e4c3de895706d20b2c4578be918d62f7c37d8917134614c479540f78bfe3f142db85b90f4a0d02030c00d0016002401580630aca33ac13f8061135e1f0c4cd86411ef63eec0068009001623e4470891306821e5c2d589950ade15b405580c108a2234c43f893d01ee314402189a3118e245a3e1c061135e018c006800b0012238467589910056159401680270f861cbc4d1898f12261eac4d383270f2e23e44ca818f0156234c43f89231d06326c48b85af0ade36dc795498f801a002c0048fba8f8701844d7800d001600247dd87c304fe264c3298f4519d60034005800900561594031898f18370c9c79e49938f86018c7bf899d001a002c00488e10056159460d8f4505be15d423489930f66269c18d83270f2e244c47c88ed1329306e03089af00c60034005800919d600ac2b28c1b00fe07d417580df18dd306e03089af001a002c0048ceb0056159460d8c6f9f76263a60dc063001a037c7318eab0ae9263e0058009001a244c03188e1132223e41a08797132a02ac469887f127a3a0c66286ae91a73dfc4ce80818382306a030c27f0f86018c006800b0012238467589910aca01841e5865518de201c40687291f023fec00d82eb01be23e46e6899b11a6263c1ad8f05051a02047ee824691a715947bf899d001a002c00488d31a9e1ecc67889a70df6203c4ab4dcd801a002c00488191e791f0e006800b001200ac03188e104fe1f0c4c489eb86363cf24c7c00d00160024470818f13560fac14f839b134631bc7c0880c8f87263c2b28f7f133a33ac4c889bb0f66269c006800900161f0c3cb89951a36245c2d7802b115e2ef47b280630caa15b42b7845105be379c35647c386ba1f0c4c4427f801a002c00488dd04fe3d7a3e1c00d001600241af87c284ff0024006800b11ba018c13f83cb1ec109fe004805f18de04ec006800b11ba00ac2b280631b9a244c4f588b110a61ecc4d383270f2e23e44ca80ab04fe3f0a6e6c009001a002c46e879f1f3527ae006800b0012238401585651efe267403182bf038227ac193879711f226540558fe9059527ae675800b13d637640fa4ceb8056018c006800b00120c8479e4c6f80c6002c03d80e518dd2de607282ea80572de4006800b00123fc44d7802b1fda002c03183c105c6206c0fa8291100900ae0318b791fe226bc1e082e5005600243d589a70d9233ac6f68dd11ff134f669e81f480571594006800b001200ac72e4d3d85223f5a686cf4d00c500ae015899316f2003400580091a1a32ec4cd8f7f133a002c004800d0f32244c21a8dcd11c234f449b88530a8217e47e14dcd9efe26744cd800b001200347c188f5003614747f28f7f133a10d40058009001a1e64489893710a623bc23d845b12c2398466588f89a1b3dfc4ce800b001200343cc891313263bcc47c8797132a10d40558c19001a0024005879912261e5c4ca8f7f133a10d47b88fe5003500ae4c98fe7134e2de4015800d001600240318f370f26255c3e787c911be26bc1da88051b9a0b8a015cf7f133a018c013800d0016))) (q (ReplayFast.packedGroup 6 0x30063318a3f00e601c40378a0f940e33343d6490b802a02fa411c32f0b7602ec6f0408d865e0174513808d0aee163c6f080bb14350246022885b1cd2150202dc05b06b602446008a3b0cc628fc02e8a27143e28dc3e78a0f197e284c1b4890a80b702446008a3b180e0174513805b17d2287c51b896b0fc217e44114c078cc628fc37d8d3914650ece37d83b28123198c51f805d144e301c4078090980f198c51f805d144e01c403780731476287c51b881b14261e6450383031e3e208a515cd3b06e632fa02dca2b00b5024650f8a36811f1d0440f808b8776201202dc05d144e286c2c8808b1466198c51f805b10221e4c51b8c070f61016e50d808b1466198c51f8a3b19ee205c69c805b0d8632f202dc663147e1a64048808f0f1e1d0402d4cf79436017451385911a15022e0458a2b8f2e28aa045cc01147630dc0dd86fb00ba289c047808b00e201bc0398a1b1956285c67e8a2b0f321ef467b8a07045231ac5014a2b945628da67ec05d144e300451d86fb1956285c34e842f186e024404584a51a5a33de038806f00e61b243cc8d131405300667b8a2b80ba289c50fc59d0f55209e1e08ca68cc701cc038806f104e281c3318a0b946e017451387ab18fa1eb42bb85831436354450f48278f3e33f2331c66310471e5c50d46639456198c509807100de01cc41187c914763004503882705da0c8419b83391416280c4ff81e30382369a413c66314261f2451d8827011e023420e83791a85369e6938bfd0d5d208e3318a1300ba289c048808f0e521cbc4118a33147620c43c6878f0dd61b0c6558a169abb03a400e4d599e563c6c2514d0f996628da681c1d9037133fe1818f1e8cc732cc3318a369967017451387ad0f5615dc2c18d02982715e46d34a2f861e1eb24d9c6ff10bd234e17b81e30d5e251445f8f9490471cbc5198823145d209611482270366075a331c7c90b6f1e4c51d405d9bd2209451d808d1366024402e8a1b0b6e285c2da8ecd0d1d16de2db8d5d147e206451b8c8b00ba286c50f85a1182516de02e8a1b0cc616dc46949b380ba286c2ff89b280bb209451d805d19fd0166046808b00b2046408b809d017d2e7e14c8b9e80bb017440c8a3719662e94609c091011a287c609864b0d1d32ce02e881911a731fc51b405d80ba198c2e185c1146e352450b47378dd61b8202ecd5d147e35644ff87370afe017451b8d0f19661eba02ecd5d147e35644128a3b00e201bc039805d11a63aaa44dc2f901560da45ea8efc8c7f226c10240c5818a18fc2b14d5993fe209451d87c9147e208440c8a131a1e28da39bc8251476287c39b8a371ab238ca39bc9ff1a2a0c4450987371bd3357451f473790421cda6aeccfd104b37a44128a3710263572784cc7f0d1d3bf61d48be49c4f13142f04de999ee31fc3314d5d947e31fc6ae8091011a01c403780730d1e37a450f86411c4d344e0e08a069a070bec68183111a26287a256c4ad0ce93bd612a83e8841b0bac10682e49de71bb46314eeb826e0d5a771c6f50d3d3b6e37d8a329d9b01c403780730c8a3aaa75dcedb0a413aae3e68a229d331bd46554e83826e179a737c51d086a1d8c784869c995717e46554d398122023c37586f51a7132fe047808d197d39861788d6c9cbb24c44864e338b56198a39bca1f0c963b8a1d8c3b10e6e1fe2714c119022e02740774e278fa6288a6f4cde90f5615f450d4e1f89463c6c2524de9811a022c038806f00e61eb43d582ed0b06289c33187c90b1628ec4ff882d0232284c05d8305140d1c86047808d0e41379e38784410dc2143c2164dd9876a37640a88b989bb31e8c03283b5062a0b44171835106a606dc0a781d3040e104a6e6c2b50f1136de1c6897a9953070465489ba803b00741734db584861b9a6d1c37b06fa01aa5e5c6d904da2f2c4c84d93879a1d344064d8586ee04bc0b145c98b92013424f4d0d8b1234fa676c74d19d71f2455c4cd389de05840354cc5829e04ea661c5310b6a1a3265dc65f19430f144034c9b87862012637ca0b0022003c009895a98b320ac15a8790987f2ba45688d85156d307629888350d2d306e79c85e2983315e40568bc118b6150a5e2c9ff0022004c00788f897870bbc16b42778a3617dc13b4bc1831a17ec3384baf82ba02f25d5ca6315262a0454b8a8513322a0a5cfc29d10d900260048efc93d7002477549bf80123bd24d7c0091e5d269e0048e6e93470024714499f801238ca03bc00900ed26760048de8933700247134997801226fa03ac00900e900ee004803a80f3002403c403d801200f24cac0091c3d00fe004803e932700246c949918012368a35fc0090d7d263e0048ca09313002461f4985801230724c1c009178501ae004806a92ff00245e0497b80122e7a46ec00917892356055818f005a03ec62c885b0091234e048808d19d9231e0b0815506a90ece17883b28f8b116c6698d2e8c4316ec08845ef82a604e212fc25f048915960ab84188abf056c0d144578fa22462165c63f075a1fe213bc6330cdd07861b487e083bf10dc2198bae81ef078413b86ae80c7158c0ef80f480bf07041634029837a0b1a013c31d05d1007679982e4801b02ac02f400b8d8a1f1a004c063001a002c004801d01ee2624013831b063224ac47c85970c41009e07b8989003a15dc0318029004e003400580090f32) (q (ReplayFast.packedGroup 6 0x16f677e8d39100a1d3469642d58f2a1e4c5a5879915361e5c58982d516463b6c2de8a7d03c60bc40e08d6d058622bc44e8bbd03fe1d743574edb9dfa1e643c98a9b1db634b47128f2f878a0f3c794cae906ba2b4276dc74d1db6201456883c31e3f0d7457445bd8f261e545a5879716261e6454d82d516463bf478f874d1db6201456883c30b7a2ba278fc7990f262a6c3cb8b130f2a2d2c6968e25078a0f3c57485bd15a13bf632e8ee98e96200a696c793100e34b432f8e249db70f34762c74d100916f6177839d1d0e297c2d98ded15fe163421a851d0b7a11442b689a18caa23c63ed8b328b7b11ec47488e711e224c45fc88550d3a1ab43ae83e885ab15e416a880710060e6c39482930e9638941e283cf15d22b4443e835d14be266453e8ded15fe116c21a851d0b790b562bc86271cb22bfc762846108be3b6c45788bb1222268467a856307360b5452f88051bda1ca43a6874b14fa38940e08bd702ee0b0c574835b0672105a76dc6271cb22bfc2bc8a3913522fa444e8bbd1db633d42b18a5f17ce37b43578a7d05e207047748c6a9db715e451c89a9121a245460788bf13420e6c40287290e9a1d2c3578e2502ca196c5c48b330bda3a4a4d0ca3913ea26a46a28df105e22682762c9410ac21ca44888915100a2ef445f839b19b237c44d0c9a114f939662bc845b086a14747628cb497cb1e543c98b4b16aa2d8c0318b410f322a6c3cb8b130f522d7439586ed17ca201440386270a221d4c14682911cb22c8c68685791466250476d845b1df7398457f4edb8f260d6c1a88cc09cc3333452f8ded1cc229f272ccedb100d2f963ca879316962d8c5ae86ed16aa1cac0318b410f322a6c3cb8b130f5239645198be5164639bc57f85af1d5a3ac44018edb8caa3b363eb8b329d630a4c3a94ead8cba3aae234856c97cb0e6c5f28ae9077633025f2c6ed0e5639bc57f887d14be37b4756487d85de15e406380ab031e2f9443e80f49cb30e6c376872b07820f2c5748ad1195239bc7438a7d15fe26866f68a5e80c71e4c5aa879516961e6454d8797162620646a18b231cb20e6c75588030e520a4c4d08e2509e61d2c3a3850516ba2d8c0318ab7079633063ec8ad080c728e44fa89a900c6297c2e18695033e2ba41778cc1125e2fe45d686ad08be3512660cc31198229f45d0cded15fd018e06380ab0afe0bcc5f288b7117a303c61e888d0a8617ac03149a190323aac401872907361e4c6a18b230f322a6c3cb8b130f2a2d2c3d483c507a605fc0ba83cf15d228cc56882ef06ba2e844d08a5e97ab2f545f24ba18b861a4434a85eb1d622e8457f4eb18a6237045b18ead97ae29f2755c7930c9e060c3228e2516660f34744c7db15a139663c98819100a201c32786510c8a2ccc712874d1c671f5c5ae4e2580b20044009800f12ad37a61778a3913ea031c055857f199a1f6c67a835b06ce2b44486891506a6303c455811b0a8a349c434c8690045343602c86270f2e1e4c5918b550f2a0b8c17583250f7a1eec193804d14be27dc686801715fe379e2398dbb8942128c272844c9a8720646a18dbc9b4f1f2c5a24d518dd61b844f34d4380b216ac325856f100615b46a0c17f172934ee40c88029a7301641e983d114560044009800f132a26fc3de82e69a5b1974403880d0f6e143c2b64d13809608a2687c04b044d342e14889a699fb03942b74ce799ce15bc07280dd15022aac5528aa119fe2912673caa716062a2c58c8ad905ca036c67f8a4e934f01644d348ed80b2197c71b8011001e31bc01e803b05d5213e52b8cff15c1162618388ec8407162410147518a76339a37cc6f91e611d3e02c815100d5187e3a7807f0ea1186e30d80670c3d0646724819083bf0c0442740238046077a101c2f7040533de01b8f2881e715fc0794ce78b223ab20eec03503b91f162c387c4896712cc6f34ccd85e6339a432c08510c932ce1808e58988f14447124c07863a3e7212fc2891d1106d60da825e9803028477d4bd1894214042524a3f80b20044007801311e928ee3e78abe946f0164008800f00262572030c0a100c128ce55b8793156928ae02c8c46934f00444d34a29949a1e7452f4a2796262dac6098b229437163c6434a17910e2422509c8ab0585282e7258a06940717e46c649ff86d2198e17782c28b7b11ec5e888e68b6f394c691408d8a3a1cac6dd8e1080e70f2c17140718b0232d2037c0df06320b9a02ec7331d61016e00b813880b30164514879500b6286c02e8d2d144d016e6a08059811a1e5c3318a3b011a16f4039807100de282c50385b700b627fc02e8a27143601642fc83390676284c50187b383c2070466f45bd8b6e023402d89ff00ba289c2bb85bd0b8a1ecc50d4a0b8f3202323d9c5f9195a285a331c793011916de0468663180e16da331c08d0cc628fc40788171db628ea390c1b503a5023651b8663147e0234390881519651c86039807100de1c845058a068e43023402e87b30eb2210451d805b13fe198c51f832b1a760eec39047b38cc628fc04687b31465283e12186e28f67207c6878a12811b28dc3318a3f141e28ec6008a2b199a284c0468a03061e1eca666c05d144e163c3d28a1a811b016c4ff87ab00ba289c2cc808d142d32ce6598a12941f283c51b4cbf981e1502507c663147e01cc038806f0f3e283a65ec1ef05c5) (ReplayFast.packedGroup 6 0x2ce45708af703c2163428e843512d223ac23d405f8df6017c0318a89160e2b5c0f0896912d624cc68e8f0d1a9e30dc3598a6d19ba06ec0ed82970441018e37d8cab1e05017e5438ad503c225a468e8d2f0d5a354c57c40298f2e1e543c9879916962d545898a9b135227d451c806316820b5440d88170f6a1edc5748b630052017c59981dd15fe163421a851d04a22c8c2b684511d5e11ec2f088e90bd632fa0eec7930f2e018c16a881716aa00a45a087b50f6e206c5748b6300be2ccc3ad879501262d2c3cc849b094a0774283842b08e615bc46385e302f202847128039083e019c03481390732225a20fc1791c4a0284264874d101a107c1e6872700ca04e2463c7b70ade1e4c40d8ae9102e2d043cc8a9b0f2e2c4c3ca87a909c2189426480650e4e107c3fe874d0dbe231c7128ad101ca03741ae8a3314be0bbc1ce8e7c883f2034371817f051638920eec45116aa2ba45a08a9b162617a42f085eb1c0a055431284ef083e143c75686e116462d7439586ed1a5e318c49e8433181e077220fc41f0ade119c0bc80a11c4a04e445dc039112f0f34438c23d06a1107e2288b55164611cc20f81dd11fe2fe469786ad1aa62d720eec579008228e44fa89a91296150c6c68e9314be02b4011804b14fa0a7c1808205112e2fe463386b30ac213f431a81dc8eb712b42f485e102aa18fe2738624895b13fc26e853684a315e422d84350a3a11ec5d188e911ce17ac2fd85f71262303c2f086a10a8a129c0de81c3014e21c45d84093872617a42f0815509d6189202fc7950f262d2c3cc8a9b0f2e2c4c2f6805f0ada2c8c2bc862912e23d5457f8a5f012623fc4828c0f18ce2fa44918f7d0ce219bc06081850a2a370424d8cfb14f9024e7aa8a5f183215e451c89f51b1a3a4c21780230942126c020804b0a2a29f4337829f060218fc492405f8bda28e44fa845100be2adc0498b230af218a460c89410ac224346348931181e24946c68e930cde008c3ad869e812717b42b78e630182024a02fc4510bda27d44d482ef0fae2d7402f880d073612b45f286290c5e2c8c2b780c10fb60b6456888b7117622e41e688ab177a23447128e770d5a094475687331c622bfc2c68ba297cb12b41cd82ef0bda28e44fa89a917ca2c8c2b780c10fb60b6456888bd079a24a47128d231d5a2bfa5f2c5ed0af225042b08731121a245460788bf1b1a10cc6a244ad879e3a2202fc4510bda1ca4287874d0d5a389449e8943181e22344a58a5f00be18a459180dd0add017e02f856f1daa2c8a02fc0c101ba159c59140298f26205c40d87b70f721ed43ff87fb0052197432a865f1c4a017c59940f58b223d4a049ca5f0b22252c50b89a080bf1f6c5688a131c6500a631387950f262d2c5b18ae916821e6454d879716262c8c2bc8e5915fe03d406081810ac62434488891518d224c460788ab113a221c42a89251782268452f80930052017c0c281a502b219c40a783530a7e2b4434e835d0959024e1778301156e29f4171804b03e238d4712405f805202946f0811914fa0104632402983022c8c2bc8a3913ea26a42a18545005200b42f685f708662ccc02f885f0cb229f44218e25012603bc5ebc1f105c5268605583031e8503d63c9879516961e5c5898b4116c6189c72c8aff0af22ba43cc8a9b0f520b9451982ef13422d7439587d717ae2ccc53e865b1742370452f80c70156063c67a8ef101e92e860d281a702ae012c08a49a18f2a1e4c5a5879716261e6454d8b4115d22d8c31387a905ca28cc72c8aff0b7a26847128a1315a20d741ce8e871332297c53e8dc1009606940ab8114942701641208990934301643138ae9153605dc32d817d166637a43ed8a5f15a2044c4c88353047605741cc45bd8a1a140c284849b138613b437042d58f26018c5aa82d50b7a201440385110e821d245ae8e250cb63b3243ec32506b206dc0fa45bd8f262d043ca8b4b0f322a6c3cb8b130f52284c51989a11e5e21f457483bb078616f243ecf2f07360f741ae8ad1079a38943a388030c4e197432c850916462ccc43e85ed14be1f5c4b88b5d15fe26c43618ded056e376a4d0c79313422d745d0880305261d1c71283cf19812e860c18ba11c4a19647664ba19afe33024d0c7a90f2a1e4c5a58b41142628cc3cc8a9b0f2e2c4c636874103062e847128d7f078626845744ba18c4e1e643c98a9b0f2e2c4c3ca8b4b1dfa19642848b2316661b842f686eb12e23bea4d0cad118da060c313874107ba0bbc1ea807f05161b8c3758d6d14fa1b146be8d891cc226845914a138f260f4c1e883cb0b7b389456887471006196447842d58f26018c5a0879915362d545b18be505aa2adc5d08a130b7a0f041e58f288b7b1e4c5aa806316822d8c5f282d5156e2e84509835b1a5a16f43cc8a9b100a201c394874b1a1a38940fa81811bba0b9456883211e3d2e861928ba1100a201c17182e50e9606046854ba19a5a1e4c2de8b230f322a6c3cb8b130f2a2d2c1cd83d307820f2c7128ae915a21d2c4018e870c4e297c72c8ba094271e4c5aa806316822d8c5f282d5156e1e6454d8795169629f4509839b07820f2c5748ad1060226ec6218ed694271e543c98b4b0f322a6c53e81c117ca2d540318b4116c60b5455b8d2d0b7a201440387290e96343471281db03021abc172893d05da284a696c3d11d89))))) (q (q (q (ReplayFast.packedGroup 6 0x13f46a24d8180c62a646c08ea515023bc65e08edb96de1eb276bc0630f5a2a626c0c063153236343ce8a891b02200c4098c7d151d360676b8a8500c62a643a58a9517522a041e58d809daf363440a83bb10062a0c3a58ed58fb22a52752c3d307a2281a6c6cd8d079639845414d8d9b1a2a02730c7cf15353636730880300c62a643d687ab16de20841e18d8c9d13067c34a4e6195360a4c3e78a83079e281c3a58bb09b1b2a3c0318a990aee16744e585990ade290c2b68a8701ba11a45034d898e8e200a6acc6c70f213436025849c99f70a9c3c64bc1878a0f0c5034987856610724b2c6490c9a281a2dbc17f0145018e3cc87931536363454a80630b6e2a5c6368d50909f356402c82190099172619d8de08b7b13fc75245b78eb21e646c68a950f262a6c3ca87cf0f921f345418a9d151a16dc1e783cd140e1d2c5ce84c30dc213bc4e145b78f321e4c54d87cd151a1f2454e87cf1506018c6c68a95101a3eb47ee84c7140d035606a807480c71e643c98a9b1b1a2a5403184c70a22281c3e48e611539131e3a68d5087f706040c182e486d70164340819d0d7e1e32031c7990f262a6c0318d5081e707c465340638f32363454a87931536018c40b8805030616dc54385bd0dd61c2c384836b15160fec0798a071afe131a079c79919f62a3c3c98a9b0f2e2a242bc86c3102e3624313807f0cb2376c42782b712d225b46f68929148603cc33843fb80b21b0c0c1881719f61e646c68a950f2e1e541dd83c3140e14342818ddb188e0fec15a80190f8e11342e285c88b7b060c3cc8d8d152a1b8437185090516281a2dbc79900c6205c4028a93030633ec5478d890c4e363454a879715121e54548858d12e22a2c32e8a0705161b8c3758cac80c71e6467d8a8f1b12189c3cb8a890f2a2a4454b8063150e10d42c685b680c71e643c98a9b00c6060c2de86591a1916f63cc87931536281c1e684c686d71e643c9836b1535018e3cc8793153633ec402881b0f6a1edc542806306d7195468640638f2a1e645488a9715261e4c6c68a950b7a2a3c6c486271536261c3cb8a89137a2a2c03185790dc2270c27484ed093611444a085610e6624346348965124a0dac3378671178206247184e618cb63432719c5af1d5d37a60708133014536866a88a9a9b131e643c98a9b0f2e2a242fc8d889b1b1e643c987cb1535362667d8a8e9afb14345154d5383663e840ec4d518f922a726a5c059098a12f4097813700d62f2c03b4d418faa2a0a69cc73911a533ee3cc8793153633ec54e86451a1b1f345464cfb8f321e4c674c7c91535339e02c86c30a6216fc7df868d06720cdc0268f2b0946109c64f4cdb886a3592660c57b1959319636185bf09352ec63e58a94975713842644b938af233a257dc2ef19b529965668ac714ce2b245068a9f138a0eca3dccac70382299a36dc2ef060229921afca8515060d7c5d541dd82fe0f5207cc5e90bc2055409c4063872612b424d842b08e5017e3cb87950f261e642b6856f083e1ed402f80930eb6018c2838eaf0856129407c880d02fe28ac69c894b05160a140ee80d9009626540dc81d900d209b436d84c883bb01642b6842b0a0e15bc20f87b90f6a1e5c3ca87930f3207740268c01002a08842f181d709c22bde0328624898f1f3c54140f980b21e4c3ca87970ada15bc20f805f01261ed43ad80631d5e1294020842b0a0e1ee440d80c108a2156c01487990e521ff4263807b01ca03740bc8753009a178c25e86df0bd618941ac8065057603e43ca88c78f9e132e56686fb158d03e607c89690f9e2a0c0f08aba81f3220468e8b9309962a145448a81148616440c782f901f1132e67384cb112f1f3c55d44cb917222b41b482ef1b42198a263c94b0e9a0a34264806700d213841cc85e306a212160508138883f01644038d411005017e3cb8029024615b422887950f261e6440d848512d2131c02f8d510a1e107a263c56f0ada141c21584cb098e019c03484e307321b6c3fe86df06a2276a36dc80d0dc605fc145894a890b213c36d86fb09091b6e3e68b2e883f15bc014879513ce231c4a580dd0dd61e5c44b86fb083e2c3a02fc7970052018c091856f0f721ed440d84510f2a1e4c3cc884f12d224cc4758d1d00be1c7c44b88c70db6252c2878ead0dd2258c0418afb17622c2c59c8b5115ee2f9621a858d1a952ec6635869d0d66076c1108a6b086a29b257dca97151232e454346db8ade05fc0bc880d0db60d644ed494b80b2003c4df48c78e9a203445dc28b0dd1225e3ca848480bf00a4031879500be12163e68b2880bf1e64014881b00c61e5c091884f12d234743dc87b508a2017c234848516162c3c3568d2f0e521b84586484f8f9a2a340f08ada890b0164014856f083e037406c8485137d107e68e802910361e6420f86ad0e521b8470d44859c36364c4ed441f9526213c59c412382462c1c2f98b2683bb01644df899503ba039a16ac0d9017e0462128c485091613c20eecd391d6d018e02c856f0f6a206c01487970f2a1e4c3cc80930eb617a42f08179014205542f58e050c4a04e4277806303ba12942348467117626fa0eec0590f721ed440d845100521e5c3ca879900be1f2c5a286e11b6a364c287801311c5017e02f8b3d161e32ac57d406380b2279c6a88db51b26143c009899480bf1bec02f8a931616) (q (ReplayFast.packedGroup 6 0x3b6c540508b96b642263e58b66a10f12d400c90850f6a20e2842c79d21071a9c2265081870601aa83fc2ed05ea0b9c637507d825e05741ab507b801e237e3e788dea0f32e2416b50778f9240b283ad02d20e71f24712507180d612f44cd506f8dc61c2435f906d9b463602835c17f02f20d62834c28f07b1419e0bc80a101dd41960338069072d08060e083010401418e41a8e88a0c3163c2be8b430c822c92816c01120593b9641a8ee4a0bf13942758696a0bb0aa482dc3bd083521463f980690f262da4580879b169a10d43cf8a9d168616342f585150a66140c280885111d211ec5ab87b11906116c1858ab9164a298406f8574a0b3260c1c5860f0c06259c1da8135082a106418f81a2a0af306c6b185e6a0ab1d0c3a2894aa0a710e424f905189ba10b2827c07b00fa1d4a647c531191d41360e682d0a09703744a54fc9831a063c7e4504987a619444064c3198621bb4785504781be0c7c17450458e9209fa821c5a31d5541060f882eaa07f07c4174503d8c9e052a81dc2a9043d40e626286e0a06f165c2c98a4a96f30f4c5bc43eb86d20faa817d02b205d40d61da8352a06726143f95031850a1e32817c1830a220a4c816c00f0026247a815c51103060a4c0085029877e28ac18a83bd12960b9a813c4c51ebd40960ac81a0a047004c007801112c1408643588590091407e4208806a03b1d243a389be8577089c11282650575406e3a5880ca0330c5c5eb50178f962be280ac2650571404e1e882e2a0232104401500f80a2045a71bce370ae93d2e3238f4a86e33d040638d27199a17e42fd85f71342070c1b8500d9afe20143a3894aa01701fc03e806b0276130c1c382bd0e3e09c21c3c7830ef209c21c2c387070a01aa804c5e30bc204bc25e806a98870fa462182c2a00f16942b64dad870236b2802c8131b79400e8018a4905f62912801c31105fe2a82783c6971e0e1a32800c7d90fae2b0a729c5ed086a394c5c9430d853e0c327ffc04d093908fe11f80109ffb0fdc40086929ff71e043484ff98f9a2c8a7fac37706ea01aa7f9c383070201aa7f8c7d716393bd61da82e284b7096c77a4fed846e0d4279bcf3715293fa63a18745001d3f9e2e989da9b6f2cfc2f68b3080b301646db4bcb80b22f2a669c05919a5134602c84d08013016400449eb80b227aa4dfc059137d26be02c89ae934701644d1499f80b2267a4cdc0591335004602c8010801f0164007401380b2004a71bc0591c6d264e02c8992932301644c846bf80b21afa4c7c059131d262602c898899470164651498580b226124c1c0591305013602c804c809f01640274b9580b22e52035c05900d525fe02c897e92f701644bd48dd80b223727f2cfd716961e4c5a44fd78f361e545b34fc580b20d441a9823b025e01aa7e1c059102a0eec40287f306a20d4c403828d0a22051c2ed800f027534461918d109f770164305860700d53e86171810305d53e7613581d69f370c8c72d4ea180b2004c7504d6b80b2196432d8d6a9f2f1bd46564f8d900a342c1754f8596ca0ea45724ec98d221a5427385349b4701646d14ebb8cde3b2475d4f8380b225ec3714f818ada15d42d880e69d4701641c18381069201ac4c184bd0bc932c602c80131d45231628584fb8bd230242f0825382aa12120b6caab18fa2ad20a3c183196103de17881e303821a84497893917f22eb444f88b30d5e1acc16b82db01ee07fc16182c709f605b412983df028e21ac4624f7f802e0054226806903ad185602c86110c2a01aa39bc18307362d8c5b587d515a21f445ae8a7d0c4e0ed41e38ae91c4a0a7c2848b550e5e1fe44ba8d4f0e6e1d9268fcd1f0ff13dd61d487f89ee7255c7b8c7c9123d3dbe7b48b6b0f9a2cd27b4c7c90fa62cca7b2cb630f922d927b0cb310fa62da27afc6e70dc20a341224ed1853a3b427aec0590022003c00988de9eaf0a2c1224f53928622342c086331969002e19b883100153d4630285e29e9b006426082469e97016425e806b0c0a04a42f14f4581c60baa7a1c01701d13ce634886930b5214d2242c17909093cde3e88a9c9d53060c7544f338fa62a7278fc54d0bc53aa60bd85e29b0304bc1ab4c7b84761b8a4b2c06315323bc43d68d8100c62a64754807d00fe3cdc521896507b23d0c754807d00fe36044b283d900c62a6479b8a430aee2a7463d8f3299d31f4454a496580c62a647548f37148601fc03e82ed0aee360454e8f391c7a3c7c7a28a8708d215b44b28a8f0b1e33a27a2c0631532164c6744f3980c62a647548f3714863ce47a1ca870b32164c2c38a8f15122a2c3248e649e730ed4541806315323aa479b8a430aee31ec545857d15121e747304c7b81be31ea79bc5770b3a162c2cf8a8f15162a1c797c6491d553aa60318a991d520bb42bb806315323cbc0c1817f02ea15bc08b8a8b0b0e2a1c0258e411c1e38f2797c2ed1b022a740318a99140e28ac79782e701be3cce545857d19d32a243ce8ce89e5f018c54c8d81153a2a045b783b71a813ca63638d0e9e3f15dc54c8a8b1396161c0cf8a871df7012c7144ef180c61eac54c4ea994860c4417f8a851d522a02752c2ff150136066c08ea50cb22a347788a8107963bea778cd811d4a197432c8a8d00c62a6432789cb1de22dbc1dd8efb8fb62a0a778c0630f5e2a62752cea51502018c7788a989a8b) (ReplayFast.packedGroup 6 0xb6455a50ff962a2d0c63e8b68a1f72e942c98aee80b7016c87d90f4a1fb0ffc1f987f2a1f70e4c25a8b9b138f179c009800f138e113287cc82b0f19016e1c985e7219e178402d90f4a1ef2c945d28b68a1eb034c871c7d50fa22b2a069c0d315a5016e03d83c30ffe1fcc3cf838f02a6016c226458196d2438c54e409f813e1602879c7cf16d538665a68b1516022dac70c8cab168543c65898c7d168143be5898ba5164543b6225844f002e271a875c49109ca113a869cba5161909262418427089507260e48ea90022418412443d7969a2a7455c8a7f15d6386417883691ad9092612483d70f3a072475490d2a1d30714138424983923aa4008828b1456092435581b8a1432bfc6458b22849341841eb82490f3a4282871cdd51571340e4f390e31695092683081c904920a2c147807b07ae006400a839b085e358c82b85e1027216040a786450caa019c0778449092a125c08887a50f2e25942c281b9212a06ec49886a11c4608ba1ebc1c900320f5c68186ab21aa439c0088135030617946b184bd0486111c37186b90ea9439e14790e5847a06e286ac3cd079e0042681c3d70392006422683930896019c0348db5092a125c2f08183002228ac11e83cd21aa1b24851879f1a05438e5ae86ed16c543560c18011078e0f341db823d1456189c6da801521ae1e7c05f81b903b2085436390dd01de045484f90d521be2b9c5908ab521c3351c52e50dfa0061eb286ec6410bce20fc86dc3490fe5435686a8b68a1b30d242f350d79b6a428a86acaeb17522ae2869c011079a428e79090a2a1a329bc5178ad8a18f29fc5178aea87af1a9c1eb506185260a2c3714d1f8f5a2da21ebc019089a0e4c03383d69837418458a4737a17a2da21ebc3d7096b060c0bd85e487af005439b424987a60f4400841c98392347c12484b5092a120c24883d709861b8481585e087af01f403f83db07ae005460d81390b02053c3d2879712ca43443298643218d434600a856d0d1e431e86390bd21a207bc18e8de101d20b9a868c7d51b1b392c533458182a204e225ac6a7096913fe5ba8afd1642160459f44b580fa072400c80150892019c09c8c1a8493347c0e4807f00fa00541cd842f0cb22e742f08c1b096a141c28584ff027201940a8814f0f3a434424a8497088a15b434787a50f2e363440182492186210436683ff1bc2161484a89311c462d2c8698b6284930924363881f03b20f540dc82e10c42161471190b8a1a711dc5ae50d180321a9c22447c58a3a1f126c7ce111a6a363a68fc6a71a3d433e7118ad10fb22d726b7cd6f1581433656790cb8fb22d6a0abc115022e055c05f4b3d959a2b9454b8b3d1d0e296a861c3c12021430661c87d515a142ae24a84830ad9428661c90a29a3f072403e8393002a006422680670e6f04e42f341c98d4e347c3cb8d1f0f3a1cdc86181c90ca614243218db52155402e3e490a083931cdc68f8c1b06921e74861812f069a006400a85e1096a141c26184ff089201ac24a86c721961a3441a900b0392430484350cb8ada1e7485550c98f9229f2863cb6912aa1eaa861cc1b025e01fc03e8019079619645cd84b50a0e13fc2248495092e1b1c2b681f72186431640e868ca18700541e580ef003211241dd834d073610bc0d287a50aae36340dc86210376161484a89310d4238fc5a44d1f8e6e006468f86c30d6e112a68fc6a71a3d430679090a09a3f1cdc00c844d0726112c03486c71a3d42fe3d590bd8fa22d6a85dc7c916a9347e6da85e70bc20d3431386530c8619645b68d1f037207643cf8f2121731eac5b34d1f8736076c85a90b71a3e1ce43d58b5aa16f1eac5a950b58f562da241dc2b710761e32843cb6914fe392c54e4737a10e1e5c39b50b3969627d451c8b5514fa2adc07b8a9aa15b2dac59186331681424651e89f914fe2d345ab8a9d07662ae239bd0870f2a1cda847c45b16391cde843908f003211341c9844b00d2139424186c90e6e4242854c7d116891cde6da85e7069a1cdc3cc81d88e6f01fc39b509b96862c542bc8b248e6f187c0dc81f70f261cdc790c7c91e41421e3539086a12336d430f8512a10f423c00c8c1b215a12d42ef84ff08921254848868d0d1e10148435091a11e426c60d834d069242b428385df003212d4224812f00d612542b684c30f3a1b3484881c504e20abc84590a9211b423454d50b1964218cc59f50af855e09c2856d09b0f3a423c6da85e10ca6190c855d0a3211642a63d587c912ab2d0c4aa8b68a137423c00c842f089a0e4c2258067092a125c6da8015073617842f386530c860d245b6909f21521e7c3f980bf12ca20fc20283ff076a0464792d09b1e4a4252854d0a316da1eac85250a78f922d32852c7c916d1428e5b590a18fa22d7284fcdcb16292c7e58d8b1f08ee2c7284dca590fa22982847c0190cb2426c84787950032196484d908f0f2e19641c985e0a13b1f2c5a7509b8bc212d4842508f8d4e423a5c5cb8b037142665d88a9aa12f1f2c5ad508fa11e0d2460d508fa11e19642f0850b1005424e4f39092a12b22dc3d58ab514ba37c4590509392621f2c34e8b449db73b6c54c50918f4a024a847c65907760f2c03e8019002a21042f084b50a0e13fc1c98449183616d42b687a50aae125c1a6812f0d1e03bc03581a1022a0cfc10d821504e142365db8ae89db7))) (q (ReplayFast.packedGroup 6 0x45dc8becb0916362e945a451778d3a24c44a8876516c61f2c5ac51319a06232c34e89d29abb428c16fc3cd0cb2004a10bd16b0852266401782df1f7634e410b454b955a0bd45484217805e0b7c7dd916b087610bc4cc8429084e17fc30585530a96182489c90a3002e0e6c1e683cb077645b48be8013034a13fc07787850a0617a4368834d069209c40dd8217039a04443d5913085bf45ac2148999005e45fc4c182df1a7308ec37342dfa2fe266401789830702183c30184eb089e1b1c24b849521d645ac2138429003244e416f83b72242004c3cf851103aa17a41a6918085bf45f469c917707b2006400b83c9034a1e7c05f82df0682357269cc3c7230e2da45ad8a7b16a62ad469c8ae6a30f46143d5909f222228bc2c78a72a30b2d0c8c1cc7d162945fe4cc916b0852109c875917d22fe17a41a68bb3214546061c3827120621dd42898012a2ff26648b58429084e43ac8be8183214641845c08743002545f61e683cf002619643a385128cf72d345b2867b16d545ee35d86c7089145e6329894aa273060c89c5177a2ea0f640bf81830ae545d61e4856d0ca645ce0088b46a2d700bc2a8916aa2e319548b68b95100545be32c874b1be945b632a856ca2d700bc8b4c6a7193d459e830823b22cb1b8c37384c30ea9458e59291618f922c8a8afc17f129526663538998a2bb176437085110ea9456e3d5912aa2b31f3c7465157925623847d4895a8393005c26281c881eb2d0c58a8a9d15d603d453051558c0a01aa8a4c07d229138465ae8aff16462d547088b6287fb0ff41ff8694a2a706e403b512f957e42563ea8b14949f165c2be8a4e9d1320847444c478a22004a4ccd095005e26642ec912f0306154464f8019188e004a8a7cb41190a2c8a6fec2391bfa00424ccc02f0aa2453a1afc35f15a22ba454d835d13310d7e1af87cf14c945463a59140a29f0e4c64f8017039145363e78acea2971f3c5635031852640c28a4c07f07b5451e2b984850bd1425601790950c12433a4cccad1156e2ba45aa8b63133229f28a2cd6b0026450e008913ca27f2d042c18b22839307242f4513980fa05ec6b185e8a12b00bc2178393193e005c0e490cf0bd2425487a5121856643e284ac1830c06260c2f586550cb2004c14582850fe209c40dd879316da232c35089d38f562d22465c93710a61eac2a08b10896b2c4c5918ba516cd07260aa817b027100be353802e80b72fb47b9402fa2421e7401791211d5212d44e99139225a016c0e488cb08763dca465cea91d9e1b842889073205d00be8908ea9096a274c89c912d0686016c0e483cb1002195432c864518de2e043708ecf147e1e74471802f1196389489f892b0d861b2400d88e1076644ea848c7c91ee342445b249d3a2423aa425a805b0392389c5f685e100ee238c03c8ecf0f3a38947b881c900b612d45f68e2700ee01e4754879d1c4a12542489009047601941e583bb1c4e01dc7548079007e00ec2b98039073610bc37187fd0e821a3400d8eff034a1bec3d287970aae2594310869d1d42274c84a5121896a016c1c986e7069a179a25ac6a709693d9e0078f671eb93de63e78f5c9bff37fc00744b580b6072425a879d2272072402d8ea9228644847bc8c47001d44862f084c322413de60e4805b096a3aa48a1914508763de28a2cecf0bce04e40328f5ea28744e402d8ea9173a45067ae87cf1c4944fe009913d801e3eca89dc7a5140d44e6830805aa26f2da489ac7c916cd44ce86090f3a1e62b4a898cb4915321a8484ac931212912d61c984b5225e44c462385e0a2630e4c4e3512f85261b8202dc6a700b544265f691090bc144b600785091d0544ae56791298f9e2d9a893c7cf159144962ba856d0b663002891c57d12bd448681687d51eb9447e567911d8faa2da288dd0fb15da161c5814fb987fe3ee288cce8d15a1445e3ea8ac0a22b2c042bd8b248ddf2d7c3778b64a22738b44ab42df82220b7c08c51118fa22b8a87ec07f07a9016e02d90fd0392415c09b91090f3a3aa485183cd1736443e009910d9c5a3892884cd63085201e287ec05b21bb1e7486747b98f722a0a792cab905ea2a725a3c6530026003c4ca499d88d600fa341c0a101d1077e1b481de8b8f1eb4567445789221394299405b8726016c5a390d90f6a016c1c98b470bc243643ff879f0d0612d40e4839b085e442484f8457076a43f4416840512ca179c09b8deb133a004c329906716da3c9408984950b8d2676225899d092a265222bc5e121b21ffc25a883f21ba190c22b90f6a213016c1c98b470bc243643ff86270f3e1a0c25a81c90f0620a488480130bce194c1a68349025e42dc21c86c700d6442e0ea8270a16f2db488587ab216e2d6c57e8b210e7234fa885cb69164a322c58051098726112c24a85e7026e441e4ca899ca1b343643f94b478d06016c0e48b472145440e2c68b1888af004c0078456968f0e4c25a8249085e0f2c5cd8c6f0026003c4a58e250896257c48c88e318121bd48118b47125e2fe45d28ea10d861b2400d8cb1147e351e0f18bb48d07016c1c983b7079a0f1c2f385e10692189c851879f0fe637ac3c991030b0220fc86e909f0d9619f43419067092e1f440888b1d15c62ac46a38a58a20720a4881510596ee2ad41778ae696ef2dbc5bb5103a1fe0d1c3e88b0d18fa2d6a880c8b90f5a) (q (ReplayFast.packedGroup 6 0x39467288aef22062c0a8fbc7cf162547d63e78b409f3f20647cf40ed8d4e03b2380c7ab0f5a27cc176918f01be398c3808112a3e71f3c8f8cabf174a2b026c3c1e31b0d35365aa8b2316c62d046a68afea3df1f3c5338fa9153d29be5378ba514d947b632085e08f0b1e1420d51eb85c603fc17551e9934e252c17451e7814200ea8f2c8ef12b13a167428ad2a3c72b4456285f9157d0e8e56483a315c1476e0c091daa3c30ea455d51dfa1622da28eec7d5157d476e0bc85e4a3b31f543e48ad09fc3130c7f051d7854a09c28eac23f1cad474e11f81b8804f00ec01e80269fbf130c7ef51d1953a0c1457551b780fa46dc32b85e2a2a7423c32391b70bc5423e26186430bc1395e3718d0b22a61d5223dcb4f15f2395c847847aa393178c2f386591ac546561a288c111cd24fe49f88d084ab1d9c12a8762949f293c5908b110afe2972527ca4f1606162c5264c118a3a116c7fb8c1108f54606007812d238d43863a088089b93054c6e44f7f8416104a2b2c15d0ac933b6032812d00ee091246fc8df12ad26fe3e78ac484bf105420c83351b8903b6076918104be01f44478d63097a421213cd0df16d22c845888ab521c22b9a12fc27901da1e7412f44c7813a00ea12fd1810726097c2f0427981da46048ca82790c8a43d213cc0ed230246544df802f0d961b3424b879d089a0e4c03385e721ea04e43ce86270cb21954623879f23263dfc3cf87df04f2205415487f3100a0d6c148821f05da0cd43d68a3316422c4454c840f999a297213ccb6d2346171c3d590ca81db03b44cc840f0c8e11242f18495092209e2207c9bf219e03b48e4802f081e190c36586cd092e41d489b91cd07261e948e886e305221eb417682e3098e0bd46768ab6a3a30a241408963239f320410f51cd8dc20a34373440f937e433c07691c9133200bc224918d0bc2178c24a84911072130c25e83930d1e053c0cf840f0f4a01ac2428c4705ca08d437191370f5a131c8e5c2f5061629128e4c9990c8a2e7422485e10bc6125424884bd0d1e05c40a78c47238f46cc03540ed81da44ca8e2d1af0e5e47063ea8acca35f1f545645175838a087a8b7c235238201da7f4c2450dc5131e2638a9a84bf327c226839300ce01a42f38e17002a3d7a076d1af137e433c7f486cb0922120c24b8495005e45bc8b6865b22ea47142ab87a501da450c6b540eda366196c3a691970dc21b8c402807703ae177c12f82811082028c10f8ca7066a03b28e2c44d0726019c2f386e10e9a311a8e1c74d1c7147060f681b8a37f465c03b51bd96262a6c6658a5ea35f46bc89951bb838a06e28dcc621022a0cd40d251b780f61d5488051af812615448d748c7918e1f828dac7cf159946ce3a682350dc546c60998074a35f433c4df86cb092a120c8b6849122de024c24b802f0bc6155c406874d228205c40bc8621235b16148ad5193a3261a0e0f882e305d60c8c34151ab901a46842f051a98726178432291a796da46963d5908aa347441476d51a18a16358a7f4c9bf0d99271e363879d089526fe4df9181138e1e74226839300ce17842f3888f0dc23fa470b519f95760ea454f427f8e8209fa4dfc9bf226546763ea8acea32f08fc3714fa184721b9a41dc88f097a01ec88085e30302191c0518fa11075440609481331f4201aa664c5e1232e179a4dfd175137d282e0078cb114163a824dfc9c70e8200bc4df881f100926fe4df802f138e467424a848322da12445a886c7092e1d043708f990726196c2ef87a50aae0e4419f8cc91c52058c0769071014639ec8cf891299930cfc0c281a7022a030471f8acf14f62ad45738a99073a0bdc664910111a13e8673d8074937f00bc4e3919d092a12445a886c7173a1d044c58f99100a196c68386e30726177c3d2855707223e848388e7b046a34f400789bf05d53e86032816304be3e840d3519f91c2392c495519d8892191432a912b233713fc3d5519996462d5465a8afe938f271c87a43af875e2a928cbc17d013d46562f0879d0725464e00789bf134e0baa8c8cb3f14ba1644588518f96de4414540518d892a1244346518b8266003a224cecf089213ac2f0518995a20e8c574518783822a6a4e3c02f219e46043ce8f99208a0e4c32d8659138d46063048c9ea2d70ab43c651398cb2196c8a24c47801e04e25a8c645103a1a344ccc5ff193d1ce65b38a7d156e0bf477b472d9022433a017c6a7005d0b7e16f872f0e5a2d3a16fcb510e722d6210bc381214500be0178551133245ac62391390852085c01784eb089e1b0c36482df22ff1e4c85151798c86144a16fc019079a0eec16f82bd0bd205541a6834900d609c43cc81d4a2ef0f241e39074a00f401c8bc8570a2eb13ac2a8844c9abb1adc3618448842f1a9c10b4b1f85160a141384217933245ac623821711ae2c7a623c4290dce41845c0834d0bd2060c6234b1f805e13ac227849521d6085c8b58427085226642f5842f22723574301917f0c3e2c7c8bb9175076e004c3298512a2eb260c1c083d9051615b42ed8356963f0f1c8ba8b6d163e427a8bfd16d22ef2db423bc8cb163e2c24587847716192c7e4658b1f13a62e945ad847716c135764cc916b227200bc275844f092a43ac10b8427085210bc6ae80930c0a01ac85185e906920d341e6916d0026144c39486cd0f4e073413882971a06) (ReplayFast.packedGroup 6 0x3fb655a83a915cd39ae0f882949abb43ec3d54af38f5631f42c98af290e308cc907827090770bec17e8a688f6b085c21484492145112e28185110f1911264478fe1239a004a124c2a916a1085e10b82490bc21a9c7fb4249842e1e4c076883b089239ac4478217049200bc4388d5d0cb200446cd86a70f6a484c3cb826b08961b240ec4d9b902e35fa6aec449214521c67358e83222520ee224821701da00bc3c9883b22123fb490e483b9cd63a0c44790a30cb2444c43880108893085c076802f089220ec5f685e10bc6402490c813504d635743da88069abb137c6ae84c323aa3dca41dc2170f2600bc07689c71076085c2178d9b005e03b44e3909f0d4e085c7fbc797072520ee10b86b70d861e5c2254449842e03b40178793089248442f04449889200bc0768dc3042e10bc41d8d9b9f3e19545bb86a70f2e3fda41dc02f01da370c8d54449805e03b46e182170d6e1b0c225879d0892124640b8d9a8893085c35b80ed0d863b3c84f4217842e03b401784490d4e1244365848310763e9c26f8ff3138e3e4c3228b77228520ee35384910d96120c01780ed042e11244e38fe110763a0c8fc86e10c8a1fec3f99142907700bc0769139089112460768217210a12448bd84df1f4d1246842802f01da085c22489c70d4e092436884911075271e6da85df241920ee7d384df1fe620ec3a08b770dc6271c11d837700d520ee7d385df06b208ec12086df00d60ddc0ae89c7107644b2842c21701da00bc6e18449042e03b401792230fe6421426f8d06a447488c3a091390dc1488e84f921189be3f127c9cfa70bbe48341ac823b048201ac0ae8f731f2644b28e4d13923f146ae84f91398bbe0d4a84fce831ee53e9e2f3834b0dcd3e4e0c080a296ef196c09b8bcd2259112610b80ed049200bc2f085e32012137c261823b0d4e112477684951f2645ec1a8823b026a2fb41ba826b1cae04d46c9916d1d42281c8c98b770f593e4e124821701da402411d85e3026a1784261802f06a22fb41ba826b138e267c7158010938f399c49542179f4e1a9c84f89c7042d2d460f68294842f427c07682171cd6179c097888f1f4e2d447c986a7049200bc36891390f3a1fcc1a88ddd10520744872865321ed44e61c0837900d6110c85fd0bf1cce42f287bcb6d0f56484285fcb69183642d284fcb512145085e5a880ed1f2600bc10b4fa78d4e2d440768f93049200bc10b8e6b111e428c7d3879d06a2377484f896321ca194c3218b6d217e43da7d3c0ed005e09243538f9316a2085c73585e7025e0054365888f21460e040358443017e0de41a5835b0c4e120c24b84950c3e1b347d381a52272103c3298571002230040f68de1042a439289cc1ef05c608540dc4fa7802a02fc31386430c8200448c981ed20ce0a5410d81570342103a10bd21d046e085c1a84b519f261a9c076802f239204d47d38b510d8e3b3c5cd80110e9208f40f682ab05292d467d380ed239204d47c986a7049200bc3688495090612448b691ab0cb22d44822801096a32d448e4812f068610bc89c8749047a0d448b58399054e0a540f99221a166487e3e59216a2d71d2440f916aa35700bc8d54fa781da472409781351f2600543538249005e1b343658495092e120c8b691ab0c4e19643228011047a0d441ad921f07023e9c03581a5088602fc8c9840fa0ce3b6c8d181110f5a2c4455a840f1641487e8e481352356196400881ed025e46a4221806b038a38427c9c0ed005e44247358e8312560924489921b221239ac7418f92a43b17842f184df025e01aa90dc03b007a0bb417a82e912b548662f084df2109485e5ad9215952a37545584e11846e06e262ecd4d18ba3842909c807100a19647158752a4232db485e90b4a41f082414a5187a30e29f27c2cf8515654836121835884931e9412451698caa428a124d16904921254353844a84931e64124496b9a06369c34e8be9126225ac4a8920d14fa2d545b18b5d15d21cac678520d8f961f841a385f91619369e6d38b4a9fef257c471801b12ae25344b086fb0af232747fb520b8022439471582830f19481600881f321c9435e4e98b6d0d421eac4658b1116ce17e459f5065a1e22d9a4e9cb6d13a5092686b86a701da1e7c12490651d06450c6da90a322da46a28a1c92b007601dc03c80751ee630248a150d781da41943cf8e83240a435c7b95209826a191c2f25207a1ca07b483a52058c8a178223dc7cb08f5480e7cf90a2a1cb439400852018fa21ebc5ad50c58c8a43128ffc74120e147f66da807923f147ee32190a323f31b848e68754a0cb1a9c1c940ed81da1e4c8324e0980fe38228fbcb5516c629f45748ab723eb1cbc4694f0f9e1e2daa608d0c1169a2b4c5b58b6514fe2a746088aeaa0cb1ee48994d2ba39a3f846954f0f95a62d5c5b28a7f15d63c3c55c47b98f721e4c07647b981da1e5c3dc4c0d8f9e29965328a828f7300bc0768f9f085e1a9c226844b0492019c03484950d861b248b687b910361e64403880520ca196c73c841508320ce40d147b99f3e30343cc91f5158e1ee45628abf1ab62b028fad1f723ea1f3c5a58a7d16462a6c881c1c11ab715e46ad4c0d9f3e478c3cc8c0d16122c4c5878a6d15ae2a24608c6fb195130368fa85f9169629f45748a9b038230344dd4acd9ca22af45688ac515922afc5668c111581)))) (q (q (ReplayFast.packedGroup 6 0x3b600981350bd100be0178793087d00be10b80ed087e00bc5c785a50d4e0e4c10b84eb089a03b421f85e90c06183c00b844f092a3bb42f5842f0e6e451c09c8b6d00fa09e48fc847684f316943538393042e13ac22680ed087e17a400b860f0e6e04e40b8807b0c063bb42278495228e2db42428983003200bc87a8b8117661dd413082790f56477a39bc5a50d4e0e4c10b84eb089a03b421f85e9130643ac776802f070234e409a87370d9a187c2898013054621c239bc5a50d4e085c27580ed087e180c22784951dda17ac21786c70f3e15b45b687368f7327c451a8b5314f631745a4473791961eac53d8b4919f22a6221fc5a50d4e03b40178737087e3e7c049443f8f72169410b84eb0d4e1cdc21f844d002e0e4c07680930bd2181458147378b4a1a9c10b84eb1dda03b401780930e6e25ac577802f042e13ac2d286a7089a03b40498eed0e6e25ac302806b072617a422784970bd610bc09a8d390f8a1b34681806b096a44c452787a71b460734197835104ba203410f917d0e52076c34e892f17f21abc84e47c58f8a207440580128e6f085c27585a50d4e113407680930c0a0e4c2f48017089e12548758eed0f7204e48a3807d02e21a5439b8d0723f11cde58c87368f73085c27585a50d4e03b4049860500d60e4c3dc4b03827201f45814b19a3e612d2581d1f921e92bbe25a91f3229925ae6de868522d91f163a388090f02144a3dccd3921451ade57c8599167516962a8821688af00fc01d8572888f3fd411d8dc303aa0acc7fa8270887f1adc361844e887b098437340ed842e176c2ec84eb005e10f421f86410caa194c32b80ed088e12542418571129647e487a845717ee260a22bcbf30c49111e076843f0cae194c32a843d042e176c2ec84eb005e111c00991f9214633ec4c140ed842e1824076843f0caa176427586a71dda3a642d244419fea0d5221fc0ed0f2610fc32d8659005e03b47cf82170bb6176427584410c4a0584353844d002647341a990ce888310fc10b8fbb0cb6196401785db0bb23c443dc80132386433a21fc0ed0f2610f410b85d9087e385437090a2887f10f410b85d923f510f610b80ed0d6e13ac3618797089d03b621f843d0caa00bc10b85db12d6260c72880ec887b085c4b5860308822db422b843f0bd610bc23b8457042e25ac3018441087e03b431385eb085e10f45b687c5167e2c445908b5316c23d6c57e47c58f8a2e9458c8d2115dd1f165878b0d15da2c1c58187c5161539463da8cfba1ea2fde1c08bf688af115c10b896b130610fc2ed802f1ca1115e10b896b0c06260c07686590cb6204422b80130e9233ea728cf1121e9317607b8ab492d7110421f896b22d2469a4b5c43f0c8a428a220c43f042e1824867802f054e085a21fc0ed0032005c10b85d90c4e13ac0178bb31fbe473423d87b50026196c0c08177087e11047af806504c2097431291f904f33d7c0328d070f361e7c20c844f017e125424b86c7022207d4175827888832db432d823b130642d43e484b4887f03b410b85d9239a3f7c009865b0c122ecc7dd823b226503b610b802f01da13ac84182a78bb63c447dd4217842e10a415387930bc2110410b8429087d1ed632986570025169632b85a5200d11ee3218647002511067bf82170852179c097888f1ff61124153802f085e11043da86590caa004c3cb86a712d61b247288c5d212623a423d834692d71a9c21786cf087201ac4b58233121d11067bf82170852179c097888f1ff6189c22482a7005e10bc3da86590caa206c4028013216e1ca43cb84410d92394462e8e2f213a250422d90168883110400c81d51fee10e436750b786e60cb476d4f7f842e10a42248f7e9db70d4414084148d573b6c00644418d5611047fbcff51fee01aa7fdc2a70f263fea84fc2ad08313fee10b84290892433c15387931ff541961cc83509ff70a9c10b84290892223c85186591b36004a7bfc02f24060a9a76dc57b0afe292a74cd1cd21450a9e10b8429054e1782380c31d1efe329a2e3cffb0d1d103e1a082e4854f085c2148017005e189c15387010bce223c2248cc91c2e17bc0a787f30f3a1a9c3cf90ed092a125c74c90f50cb2195440a86cd2326103c8d18edb0b8e1eb41ae8ae69d33204487a48d78f561fee5798aed0b322c1a380c21708520a9c21fc449219d0a9e10b84290bce04bc15386a7111e00bc21f86590026411436586cd087201ac1c082a30fe61fec438443f842e1a9c3808439087e1b2a380c2170852179c09782a70f3a1124447802f00d60e041a882330026194c32190f6887f085c21485e7025e0a9c353879f0892223c00b802f11ae10e421f86d1017e3a641bc90650026427c332873713a61c04820509f8c821a0c4e98736a0cb189c3298643216d3a6610b88d7087e10e403484290892179c09782a70d4e1e7c4478019005e1fcc1a8824700fe1cdc41486651056005c05f86d11d320834380c5690e013a6641589d3a31e1eb246bc2170852179c09782a70d4e1e7c224806b07021fcc3ce882b089e1b1c85f42a7842e10a422487b50caa1a9c15388d723510a9e10b84290bce04bc22487b50caa1914447865900261a9c217909f21ae06ec153843920ca2db44e987ab16b62bf45888e99167d0a9e0358233054e09c46d187a6a13f10ec27f91a4a10b0dd47fbc23323ad) (q (ReplayFast.packedGroup 6 0x9c2223ca73088e48e438390bc917b04bc2f1444794e6111c85e47b993060acc82c4447a4721e740e586d1247200bc9148a730f7220ac4c2879f0fe63fbc4c187d5088d1ee6539919d03961b445399239246200bc91487df08ea1d641a1879f153222f44698b3f0f7242040c183c71fde33e2469c6470c8648da45eca732472072c368802f24521e7c54c834324621f7c23a875924062cfc3dc8b7b21011ee653d8ed9169207045738b1116a628d44d28ab517161ee40f188d3178610dc39e88b7117a22ac49482c7196614fc29e8ebaa463189c90191df246200bc914923b105626143cf87f31cea260c223c447159d48ee313920323be00bc912919d24160e0411d8eeb1256370c73d8b7b06ae04d47e9523994e644d281cc99f207224aa5bdc3c9078e33e4261874316f61b9291bcaf719f148d609b8e99185a0d6432b8241001d3ed66da8dc3097a3fd2223d233088d061e02b886111fa061a290c73d1f69061e5c28521030d48ce1db83b919f148c63a1852708d237d2917c3c9078e33e2915cfbb201148962628f5094e729cc3ce92249b1b3634541522594e61f2453e87a51c962a6a8d5c709097a14b4221860709e139463d28e6694e7072c8d586d11ca248949158a6d18fa29ca916c00f196148ae912922b0f3e392c544522b98fa3c0227ac4f50d5948a638384bd0a5a18342785227897a14b427850819f8a36b484052258e0e180c41485310f3e1fcc86889851ccd39468648e5120c71f248784e51839646ac368853121a21eb418782fd0626394432386432449394629890d10f56418c2bb8e5088ef1afc23b5225a1821f245748e25106a3fd41b5c745055a0edc1b58418a4471f2451c521d8faa299a780c7d51e01484e6d68982a1a31c2401792129da72aac7698a52a0c72b5c79a8ba521a1394629888351ca2418c34a87430e8a065c5e252199b463f1226cc4d90d393cd679a8aa09ca314c441a8e510e163aca728c06b033a3942909c709097a18042785211806e00d4359520b93064022901c7070c0620a429887f318ba1a340ac85c10bc617840b884bd130a06828fdc4bd09e1475e3e48b4a9a5310bc694802ea35746ac3cf90a2a3ab39a40c6867689f313e421051c9906a067c64751ab8fa22a547258a76a3530de43f951a78b8246960b8917d829e06828bdc5310b521a32661c5ff19853b8e0e08ee294eb29d46928aaca2d3038c8b2c467007d40de81b8a4d0b3e2bb28aacabd0b262afa8a3cad7174a2b624f9c9f309fd450e32385e283971e6c0e551398bd205544d740c3818633da898c0d70075434e8698b1ca25b34f487581f322c93f7e7ef848d8aea12342b74fdf81c6039401d91d509863f7c07c5113a2361eaa4f9c5770ada398c2b78eaf13e617842f486050909442654782f5155543ee54382f5154543b654482f51549072e0e590ed21e543de09685e2a1db072c86050eb836e34f286bc3090626290a352c6a5005d2ff65fe82c483971a8c0e550bf9fea40d27fdc3b720e93fb636e83569ecb3d943e48b55156e2ba43978f74974f0dd45d34b8b9fda2da23bacfbb0bc51cde35c86bb03963fec3d086a90f461dd41e683cb07760f3c0fb8ea1200e1cdc32c8b8a8eeb1dd47cc50b7825e0e623bac6550eea422a84fc42d00ed3a868968bec8e6f1cdc6378ea1213b2ea451b5083879a0f3c80347378e6e2e6a803cc6f1d423ea46584ffb8d76072c3d086a90f463fec5819083103e381480383cb12ca10fc88287ad212d420e5818d7f2126420c70283bb1f32176c32d83590022091a841d093200e0f2c1e790d52105424e32c8d88a10735fc1238eeb06ae455c2ed8d890025401e1a985db1f313fee03485a50c8a20747cc88031afe0f2c1e787730e8e482c680801322ad3e4e3a3878c83971e6c0e54bf787920f1c0084a6f86b20a5409a8010839700bc53790a30396401c7fd8f7f123e2fdc7ef8f9320c2060c8165007a00e3f7c7c99017a0c2060c67c41cb9b6a090c7ad84bd09861b8c0e5806b0eaa04bc830920ca00f3dfc5fb892a9ff71e8c8518a6f1ff63f7c7c99061030641ca7c9cfdf23f213142ec84bd1f2647227fdca6f0f5a428c0178f7f17ee1aa48fe84c31eb6244c03a8077007600f483f4bf7826e3a645f685e922ce418425e84c300d62fdc0074f7f898a10b4370850f23f13d6e6da82430372130c37182910ea93d46233842c9e6b3dec5244eed8bc6178409784b900d53a6609b8bed1e220d4c2f48fbb16060584270862499f73c4467d4e5196063172683c3751bba384267dc00906a5317634984990d212e465c8807894df1aec53787a3210d29be89a8a6f21461ae435d87a30f42317432b877494df29bc89a4bf782fe2fda67cc00f1d4129be3d18a6e98bb2bdc7f7907297ef057c0514a6fa1461ae435d8a6f0f421dd25f9c0110026003c8118587122d2e065819008906f418441b4b038c024552537c7a10d7229bc5814b198f922bfa537cfef14de2bdc3e48e25077210fa581cfef15ee202c09a85e91d5e15b42ba80dd0ba12bde830887095df3abc2ba4a6f90e2202c09a8fad1ea23c4483848718e8a284a405c01312963cd23e2c3b7213d1dd63d58a6f0f5a43ec1848a888e6f12fc03c46a7897e004a2d2c06915ed11de759806a887f42345b3427984d60e6210bc5e9026e08dc119803f08d6) (ReplayFast.packedGroup 6 0x1b3436587ab0f5a15dc176883900b62a742c0830b14c2067c0258f7b0232045c59280db174a2c542ff90a31872423c1da90872059016e89b809d0f56016c5308597143f1e9458a405b82a6072c3659137013a1eac41c87ad05da15dc5b586cd0f4a067c0258b151836046408b857d01622c9406e8c3900b615b47558467240e00fa41cc7ad15d647445d483110f4a2ae45308b151ef615f4592409d813a44dc41c87ab0f9245842c18b409073027489b8839143d214659c859d14ad20e60e581530d9a1b2c89b8839013a21442d887c915361eb417a8ab71cc6037c3298657180e389250fc7c91682287c52f48518f4a418a04ec1cb23ae42ec41c8153039644dc36586cd0f922d8c39788510f561eb42bb82ed013a4584877858b14be1e940cf804b1536046408b82f5156e036c8058973126634746948c51189e11440ed849d194e14941de894aa017036c2ff87f920160e6c847894b210f07c48f5409d8aee027452f859706162c4c81dc7a51535027632082ed013921460a987c91072072c89b86cb0d9a189c42885ff0b6a1eb417687a515360c2c17a8a5f156e067c0258f7b022e1a3c06d85251296307c1de868290a3189c0a987c91072072c89b86cb0d9a36943d587ad21de15dc2cb82ed14be02760cf804b1ef6046408b8ab7013a037417a8a9b0faa2144568846908ce00fc02d894b123b07b481d45fd80ae24742fe505992c6087a72ac243037120e689b8e55226e418c89b88391cab1e943e4908c9b6309ac41b4839a26e20e43208e551b4920e641c8db11b493cd6244856c9b6344dc6d88e55974a45826d8d1370f561eb42cb8b6f231e3cd47bd83051485331e346848910a120e641c90c090a316a42b6483982a620e40e591370d961b343d58da50aee15f48b087ad05da17346d1805b05a215b4755848d0912119c263869502e6481a02dc1cd038e2c0c776805a8b9b1804295868c888f0de41db825f84be0d4a0a9c5cd0f3a111c0a986c716022da46a48b148ef71e7c8e887b082a717340a9844716d229fc3cf8a9d06121ec43ce8c1a8b9b111c5b485cd0d8e2c043bd8d2116851dee2e6844702a61b1c5808641164a322c5b445cd888e2dac61c84470b9a2d0c3bd87a5210d1dee223918316d117362e6844714fe072c368815316d219043218647106a2c9481682ad0ef616d42ff87a5183a2a740cf83091b6229823bdca7f18361dec72a8a9c8ef7306c3218647205a0edc1b98cc68b9b111c8638b6882a7111c5b492030b9a1e744158b1502a62d0c2c7877b0d8e0ad482c88511f4e43d2868c82b0fe610740cc898890a31e7c54e82b50f3a2c545a1858f1056260c3f887ed196e21445309121066a322420e9031032640b43a190f4a0b31e7c54e882b06f2434482c8c8315711dee2238b690b9a1e7458a81531686163c3cf8a9d1caa29fa0a9c5cd24061e7441586030ef6054c1bc90f48b9b111c5b58c39088e2dac90185cd1e422fb49208e271fea247c929c709246d17362238b6b2406173458a8fbb1e420dd4385823b20da494a2e6c44724062da42e68375160649522e6c4470b99494e92983568b9b2da492a8b6b0b9a3c8292cc79f24a1495e414877aa4ab31f45a152538bba04dc7d0891ea4a347443d6524197da389c48f82431b860d5c0bd812f0d7e4422901c44716d2431c3d587ad0d8e474458087a50b262c52900c23b06ad17363028b030d7e173411d87430e8a40b409a83568b9b08ec8368e7b1dd6247a0a9c5cd02a545563508c0b0cc539c60c18e70a1a31fcc45e89888ef7180c3f9877b21a2262289acd81025e43661458352a1a3180c920503984660d427d3c7071fde40e43f985e7111e3e9c8e6838d188d331e6638414a0731c1c25e9032a02f1c741c587f282a74344383806b0fe6054c2f145cd8e3a1fcc1c080650bc612141308e2724063fbc371846d0ee61d142ba86930d1a311c0ca85cc9e47004c77f4e398d7e1d1471c4b199fea0edc20c43298652073410f44479e4642f458c8447202e1b1c3ce87ab0ff6190488d50179e4643d458c84470d8e3c8c89a879d0d8e235c414879f117a26242f187f3026a0de47f983490a5e1a4c34681a1020a15dc106918f24013c8e58c91551e464674383802f24a2405c25e91fb1d061e043b990d92071405e3838ff31f8a3fbc80b4f23888e455458c919d1e46482a8aacb1922aa111a928c9830bb234e28aac79d0d8e49443ea91550f55494689a88d70e0e20a4868924d9fe61fca89ac6030c12235a791c2b10e0e41b41c0924496332c6489a4b7b933e40e4495870b0d7e13147dd8f2296332dec58c87c91a422d025bdcb1916f6111c36387c9249a1eaa927c5ff0c8216848f68eaf0ad949362ff85770b0e2c8c8f68eaf1091492e6038b469633111c3638b18a4930ed4923cff51f892dee5bd9134a1a314bc86848d38e16234a922c23b1dd648fc49552438f561e942bb855913e6178c2e38eb5032a027a920c693029e178a884cfef22120042813c019204d44263a2919693e71eac3d689f321f61664884523f838a08e4138523d866a067c20e523b898a26c291cc1331fde311a91bc4bd1b6948c625e815f00d548a64af85f9129916de74c85b7001d41b62628fef15ee03b275dc12f0bd12e2e836806a96f7111c36387c914e72bfc6a48b1291a70dec158823b039a))) (q (ReplayFast.packedGroup 6 0x25440628c4f0eca09d414e885f0a4221aa016c3030156303c4558f17005a17f2652c6412416467233fc05b0c0605b40a981cb0d9600bc41c8f7f1fc2454c67c9061210246720b6c05b02d634cc0a981cb0d96016c50f816b02da19fc6528ce90f561eb45db8577061629244168f350c82331a652c05b02d63294699c7ab0f3a372a46ec8dd1bad329602d8a1f02d605b44bd8d330f561eb45db85770616292465286411e6b1e745274e9f86161eb2699ca431a661e74544467f8c12260c38a867e82db05ac50f805b02da3a7a77fc7ab1b9736146e58a4c9d3f1e7433fc67f19d1372e63e8a528cff19fc7098dca9b0b16742cb8b068cff1f4452c424f805e093c79a416d80b605ac0b6867e9a833f844c28fc507723bfa33fc79d149e1eaa33ecf7f22a63f843f98fc5106e459c0088ea1241600e433e867f093905b60b6816b143e016c0e581530d961b346c28d41097a34aa6a0c02f049e48948db8fe11dfe1f546a08a471d3e2b1277fc9850fe63f1441b83ff1456459c0088ea100723bfa127c82d107216a43f98ff3049d36160e581530d96016c0b6816b143e3cd441f87f31a5612f47f987d51b0a1eb279ac02f244a20e432085a922a6178c8be8f350d1d05b60b5805b0c0605b44f187aa82db054c0b6805b0c0618240b58a1f0f561eb4831830b239629343a88a52a0c72a3c2ce8a429b0b2a0c1858a469a2f08ec775416d8ca617648fc416b82da05ac85e4209851206dc0fc416b82da2d4c0a98b610e5e287c54c8a3513e226940e586cd0d96016c1048daf167e174c68b90b11642418c375871312f604f43078199240e15dc2dd8b1112821f5422f8461159e04bc6c290bf014a2ad4422816b121a24f42b18be7189d05ae21b87d512621a7c0e180231096033404d888b18260494634816b12e61fe2903c20900b605b45a98d1720c625ec0cc860f0e2a1bac59081cb02a61b343658daf21622d8439783350096046408b80a501721f545888b6d12822b3c4228451201210bc24e850303021992831c1cb02a61b34365805b1b5e012c017906309321f545678379240e47ec9018fc5098648ca903c37913060abc7bf9244a0c72c848588b5316c21cbc831879d16da2504228849d095a4674901ce831b6a3dfc4955063964242c45b0872f0c1218344c18b6d1282114424e84ad0a6e141437287d504762b3a68bc1cb02a61b34365805b041236bc19a804b0b62345c0e581530d9616c40b686cd00b6082419a804b005e481c901815303961b34365805b041205b40179207244a34ac7f084bd236e418a903d2250c1a260c4c282af248a467268bc71312f6183c0cc8119022e02e40a88d16a4070de44c2838d097a179c664848502293fa63ce8b6c82db054c0e586cd0d96016c104816d1fd144463ce8b7c9fd336bc7f4879d18fa372a7f4c7d1167505b663f816c9f9f090c6c04eff83ae087c15484030eaa42047f4416d8396054c365805b041244440e581530d9a1b2c02d82091b5e0cd4025920302da1c4c4bd81990f56046408b80b902a22db468bcc2d0a6e179c2f183931f9d05b690181cb02a61b34365805b041236bc0258a1f005e1e743f98f7f1a563f8425684bd093a11cc8db87ab0f5a05b48768d1701be1014106416d866a163c9038a8f1dfe0bd48308eb702d9480e0e581530d9a1b2c02d82091b5e18244c18715055e48fc0178b7d0396054c36686cb00b608246d7804b143e48943d587ad240e43b468b80df2406398a903c335009603c42c7894d151e036417a811702da3b4c901c1932495475e09b8078a223261402c860d097a00bc76ec4f10a4647e26d7c3350096180c416819f0b82324462e8edd0c86191c714905d129508261048daf21793f7e8888bb719d136be50f820900b636bc7ef860919d22edc56b8c7d15b9460e5719087976e2a52104c05b0396054c3658209210e467446e9121805e3fcc30684bd246e47ec7418489085a24aa843c1530412016c843883f211a25ec30790bb9bae4672846c15300b61fcc10ac2152339421e02d8603210e25ec38a919d025e4024321864719f209041ab508780b6180c0a981cb0d9600bc41c8f7f211e454c831ccf9106e4672805c26b04ce087a104c20900b636bc7efc79d18fe072c0a986cb0d9a012c50f87ad1a520bb48c78e5b01be34447548ba09baf04bc6eb8d809b5f016c3ce8a1f0f5a34a47bd918e9a5334a45db91469a532a245d28a8a85471cbc34f892f12622fe44a886ad1b5e1d8a104ca1f00b6072c0a986cb0d9a18244c186030e2a0824151826104ce2ecc640804b043e012c3d6918f03de1eac01e857716da035c08b89df02ea2e82151c20902a6016c4c187150c1e072c36586cd00960a8c91f8271239e054c02d821513061c540178f7f0c0618240e586cb051207e48ae8fdf16f90a8e38a808305463e0c373850b0ea908564c187150c1a459c840420982a6016c4c187150c1e287c0e586cd12c6082410a8f830dce142c3aa9061194f0b8c4e94a1f8f3e016a41cc52b23f5027629b849c80b744dc04e805b168620e454e8a1f1d3e298250fc09d0396054c89b805b16861b343658a1f107231f458a85bb0f5616044aa8e6301be194c32b8c0720592ce64d8922a943f027489b8aeb143e2edc54e4a1f813a016c41ccb43226e31f450f405b813a2dac0a981cb226e) (q (ReplayFast.packedGroup 6 0x330c6458af88ee700b4195881f016a1e0c58e8c8516750e3e589857d16450cae611802d06560e3c3cf87730f062c7a611c02d06561dcc3c180b521a527ce3e58b2292b70f2c8068f8c8ee71e941c7c02d06561dcc1c7864510751e9e008801311c50e3e1c7832b0f4e1b1c0168f99079a0f2c1e79093001e401a3d3c773005a0cac88987838caa308c4f94773998e00b41c787830bfe19143d587ad0aee463c86287731eed1e0e016832b0f4e466a195c02d0656195440e8b7d005a0cac32a881d0f050cae016895b06552c7e3e584b492b71dc41c7802d1eee1cb63d289d2871f02d4016872d12b62c7c3228603071d308e1bd848d21263e643a4915e963f00b4396895b14171e7441dc83b0f550e3e84988031f321dac3a487f30f3e0e3c2f08ea90d4e13224f9c65506f6424c7cc874903aa202a4adc0b5219d237e1e88804907715dc5b6916d0caa107c2b7483987a638923d3c65506f6424c7cc874903aa45c42d1880a83ab19540bf817b03aa17a2396c0b50e5a00b23c1c7ab09fe1b1c728432b903a1eac3d68eff0aee1fec6c28b6d0d8e20e4731883b154907562468aee816b00b43a080b50ef21c1c0ea808f06551e060ce8692865700b424c88030cb2326c8a041d5816a1c2c01681d5065619145c0432b805a02d43bc874106f62df405a86bf03aa04bc01687410e160cac305922b173a179c32d8b77098a0e1c51b867d976e281a1c3c3cd133e01da0eac387016a00b43a0877906f61c1c1958b9d1006196c322919b0d8e36343e781d50e710e1e0168741016a1de41bd870b0d7e182c5818b7c83ab34b471240b5816a256c0168741016a207c24c87a70656308c0ea8b9d100619141c386c708ee173e40f8c9a88ef003c5038e4b19610e1e016881f0e821b4465282b50f190756016881f18461d0424c91090f3a17fc3058fbb08ee3294363852703aa17648e1914083ab126464988090786072433e40b58f4e00b43a080b506f61e740ea88df0d8e0e1c22488030cb619145bb91091f650e1e3a085ff1f76181c65282b10f190756016832b0f4e02d41c385cf0cb6191432c8c230e8200bc3c086c7141644240ea8391089201dc3c18d4123fd1e0e1c88741163e20123c0c6d10a661e3415591408b9f1d044cb4387805a2e2c05ac7a7005e0cac0168741102220743c08c7b072233a436889f30cb2196c32a87ff221236bc22491fb228201dc1c3806b025a02d42ac81630b9e041405143878f060e1c11a920e9b5f196c32c8fbb0bb2470c39049f398f633a4195802d103a27ca6a0c12d016a15640b185bb034d0e1e11a838699db33b409c4ce98656331e3638e6698f700b440e87a711be1b1c63d8655233531ee3a08c7b245532965c586590a65308e033806923fd2e2e3a08802889313142244af3956e25763e78a9e8f4f2574363802d0f4e204446b87410c8a200a4aec02d0da2237c4ad8741103e1264884895d204e262c8498805078619f24aec741103e12648848eb30a4e262c40283c3002619f24adc08f0059237e1958e668f4f0cac3d3472180263d9a33ec00f22ad0cae3d2802d0e8219f4195877916fa0dee32a8802865719f401687410e420dec40f849922120cac36382b50f1a237c0338b9d0a65237e04788de89330f1432d8808865700b433e837b005e1c843689227070a1264195804d011e0194813874112b61b8a195c065065602dc0cc8af289330dec01787210da2489c016881f0cfa1d0423b8489093245b45be495b9eae25721bdc95b00ca00b43a086e306f6409c03387210cfa2e2c884865b2202178a5c5cced0bc6287e32a8b7c92bb00b47cc88051b8e38743c08a1e92b70dec390802d11bf47fc3cf87411cf63fbc37091b3098a237c91c800f0cb6178a1bdc7210cfa00b43a0837b00ce0194097921917162f341e786e104863a84262895f18fa2532469cbbd175a319c2198d4486f700b48ff88d30e4200bc368922700d600b43a08e7b04760dec68b8f05176625745d4895a8e431e7c3904af3903e308c168841703a60f1488448dd879e435457947218e422c4c33e802d0f9e2afc46e806702aa05847e28bcd1fde3f3c1e78af38026003c4af47218cfa1c845794b3781b200ea50fc5cb09391c86363867d0b4a00b43a086e323fe1c840af816119020b4246ec5a523fd20e63d587ad18fa2db441d86551da51f0e32a85b108ae0364246467d805a1d043e1427594762c4a0a9cc7d1ce5016e5de8d4f0e661abc13a8764805b016c3ce802d02a643fa127c49902310856163869b0a8907960f286ae839708ec68b8bb3123d05b6053802282a7072c016815316d2016c36586cd02da36bc3cf8a611d3e2a720b6c02d16d2496402d402d8396054c36686cb00b600b45a4816d166e31f43ce8b0882db42a40b687d5158e05ac301802f1072093c7f9867d1efe3f84239416d8f3e2a446d78bb715bd00b60b690bd02da016c016919d02d725ec30788dc805b05b40e581530d9a016c50f802f005a05ac10a919c8cff1a7c011869c842b480c2629203097a3502016c02d02a605b402d81cb0d9620fc8469121233905ae0a9816d042a016a016c16d16a6054c5b08a1f153205ac02d867f0e2a32943ce8b2112f604f437586030cd2297451a89f1134a1f7c2e98b11149e00b4573838d217500b60558845086e1cbc016890d127a) (ReplayFast.packedGroup 6 0x1a8c2e586c10f4634343a68f7919c21a946c28471136e373c36f86a91b5e201c410839104e2086c1058ca69b9f17a47d091b09b5f0f141e989d29b0b07546de8d851d5e17a42f081791b1b1a146204d858aea25ac79f43ff805a083c3518d0d0f46172c401880d104241846c283ff13a53616016880310423de482489d29a1b1d2c6fc4ce196063d2c2f0419b83361a3a462c74d22811cb628788c48b97172c8674719814233842f484e10bc5172e38c820f0d4a02d4016874b0e9a3434360872d0d521d6c6c98d8d08e6172c6e78e2514fa36bc6c24dcf8e9a1d2c7bc91ef1b5f0f4c707901e8b97172c7ff4d93a44a12344a5817901c2039401d85e903ee1b7c0dc4d8d9c4e2f762d28bdc9b0b3ea455b4d0d841e1e8446b4bdd898a389c89c90268e331c6410787a121e11c6638c90ce8ef311a48b64719816a1cb43bc8b7d0e3211a43ad8df48ef3433c10786a5016a00b43bc871908e226dc3518803101a418442083c517b9331e8cb918100ed2f76008907a8e3300b4401871910811de626186a30dc11cb63d0820e8e33371c3bc81d50786123440546bb898626c2345d0c31019083e05a802d0d96083c35d87190d16200c6c390ee8d1700b405a86cb041e1aec38c86cd1a1a361c34587ab0f5a15dc52782ed00961cb4403829317ba331c0cf83d48e5b201c149872c8e3317fc60f918d18ba05c438c46bb8d7636148784d87891e201a6c2c6bb041e00b4686868b10722adc3d682f5207520e64038293107134361078803005933a626189c28d77083c01686bb10751cb61e98f788d7700b4107880710060a4c3458f79078a0f4c396468b8e96433a247c29303aa12345ca88c512950ffe82483d11c49083e867802d07fe208410786bb016a1b34247874d0ffa1eac3d6857705da1a2c5278771228e2ea45528ba5154d336684e8c6e8ee347a406d820c8d1715bc4a580e501ba437a1cac97f04c20e52247c02d07fe208410786bb016a1b34365880d091e1eac3d68577149e0bb40258cc70d0e1a2c71385e108e60e4c3b84cc797ba045c71483d112952f760ba817f022d123e05a86cb0d9a00b485585a9244a0754246916d1456252c247828507a21eb486f82ed231e1f0c0e3821e87ff433c05a820f0d761b2c01683ff0e9a2f72642c5e302f212325eec7ab1dfe2db4825848c9453003c0088f4911c50ffe05a86bb07fd125e25e8bdc87ff210436586cd005a20341e183c507fe252c246420fa19e1aec05a86cb0d9a00b410788210bfe178425e84970bfe17847138c1f0db21b7c01787191e9604cc3d28075072207140dc820b247d125e60f84970d6b05ec40644978e3200bc24b880d0e4e28ac134826d239d083e35d80b50d961b3401688410d6a083c8a749e387860f14712420f805a02d436686cb0d76210435a83ff041d21461578412841f1ad4406874d1ef2214471385e31f6211cc0998129095a12f436c86df00ea01ac01791bb041e31fc24e4851901a1d347bc8fbb0c0e0abc29b87ab0aee278c19a804b03260464209855304de098424e8bb308e51dd60b982e487ff21041e287fd21860ffc202876b0f551ad629d85a3091a42ac8b6922508a2123c3bc8dc70e521d344a580dd01c203940bc84570bc617a43ba8239038a17ac36c82af04e20d6c203900b03b61ad44b488c71452373c55b46b59a3a1ad442887aa8ef30f0c0ea894a8d771aec86747718aee3434527476b8aee3bec4f147198bfe307c2da809f0ab11aee05a802d0e96130c35d871913851cde8938b548e3313bc2f046bb898600b43a586e086572c4c5918f17153502d601680b506561cdc3cd8b670d7632146b546bb805a02d439b879b06561aec7db876b0ee21c643cd87410e0a331a3b8c0b5065600b439b90930ed700b43cd87790ee21dac6c28cc79b2641b43718cf9048635023b5c7790f363fbc6c24737816a1e6c39b46b9956a1ae45a94737865644aa35ccd87178e3362195c0b50d7200b43cd832b0caa1914663432b816a0cac0168fb70d721aec6748d8d1b0a1c6639b87190ed6340484188089b1b00b405a86b9065633a48498d858ef21cda674c7410e0a364c83686e31fde090c6748d4117e72fcc3d54d41879e3a6403a4ce99772202a195c02d0656191405a86b90caa331e5ba87aa865702d43cd832a971705c40a78c46865700b41958b8b219d308e0ba83d495f313842f4432b805a02d440e832b0d72235a195c7a1016b00b405a8af918460cac6b58cb1879a4112652c5db1e210cae4088807079a0f3c1954c85990a425a611c0b5005a2be46118d6b2116321657b86bf025e2f325bdcd6b0e920f345bd82a716ed308e0168f99016a00b457c83cd079e33e461190929673130c59c4c23805a02d457c83cd079e33e45b387791fde425a57cc0b5005a2be45678c23190a41146b54c85963e432a611c0b5005a2be45678c231ad6432c63dc70720c1308e01690cd163f20445c54af9816a44aa3c1c6bf1fdd1dce1e983d10657424c67c40b58ee600b4195881f0f0602d457c8c23163e434a611c645103e495c301898502963e642978ffc95f31dcc016832b103e20ea3b9c773005a0cac40f879d15f219142ff8c1f198617847679243077604d440487490e8e1f2c7124af9865600b43b9881f0f3a1e0c3e5914e8ee700b4195881f0f0602d458e87730c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310c44e8bbd18ce233c1d0839f040a13f44d58ede8f67452c36491b50df61f3c8f18a6715761ecc5414d459a8a452c51d91b50df61f3c5628cab1579375e2f185e11d5e44926e7d1c116c936be4d48a3916c62d2c57f8b2307d2364e5b1872f16d536364d48a3916c62d2c5898aff07d22c8a6c3c8330829361661c8ad116262dac5a08a5f15d22a6c8c48e8686570cac52f4d4d89de1c9a6a2cb4b00ba2c4a151cb4b16d6461c1514ced8f32001a04ec03f00f20272653c2df0e562d7a126c0070f861efc12641d58f861efc403824d1006075477e829310150fa621a857b18c2359449e86ff0dfa0fa2642c729236a1bec51d87cf1582239e66d8abc84b312f430085e080bb2d04591857916c628e44fa89a915fe10d422d851d1cb235345d186310c6a23a4473893117f22f7c34e8c6104b20172617c81b100e200c3a589e28f4f003c3d34b8f9036201c40183c3078a1d2c7ae4b4f9036324a57dc7c916ad234e00390cf18da234c87945c78b8e1e1641786c30d8a014419c819f0b86045c34a8e2902fe1e122e3c3210d861b14028819f0b86045c08c85c701ae181405f493f836600f23e1c7c30add234e00390cf18da43021f4cc0f07d215021d7c3af157d0fa61f48544919716ac62087c38ada3abc0e74499969e1f2c5aa448f8d4608343a585ca849b200c1268806884b2fd467c43e9829217f21b0d04f0931094e1788a98849b1cb4758420ba3da36340e7c5e104a617a20d6c1cf04e1001e003879b194d001e10590cd000e06b4105802d0e961d3467c83c5194e083640a8806813339a4749400784164334653879f0132329c10581ad005a1d343a58cf915ce2d4c5a480b50d9a2b3c5b08a99091e2c843e18ae715320d743a6874b19f205943948a3513e226942f185e11d5221dc0948179097a06a4106806b156a4414126879d073a0fa4588842519ee318c3568433086e24f400388ab06c2218a3e1cb21159e2b9c54c835d169228d44f889a50bd618243018b1116da2cfc4658ab5220a0e743e14099994e1e7c04c48779c4e46c42f14099994e082c0d6802d0e9a1d2c67c8ae716a602d43668b611532123c5908acf15ce2a641ae8b490dfa1bfc3a6874b19f205943948a3513e2269404c8e270bc61784754813302f2129c49581a9041a2ad4882839d0f3a2c4421283e919ee1ab449e88ab0cc60d8434d886310ee001a1f4c29903d224fc1f4409996422b3c5738a9906ba2d2437e86ff0daa28d44f889a50ba617ac304860316222db459f88cb156a44141ce842511a6026434d82991e761502465c74d0e9633e41e98b8e891f06b405a86cb04162b3c016848f190a123406e90050c12039452e8b3f16222ad4461c39d1d0d06b61058acf035a432a460c7d9159d1b4e2a186a5815a05b20d6c02d194e1a8c0d64425819a029c78a41ad994e082c01688c11c4e2e742f185e1097a1e7c369820b005a23045ce8ca70bc625ec0948cf904e61bac5738acf016a052c3528ab5073a1784253811b1c4e1e745888b3f0daa2d4c5a486cb16c228d44f889a50ba62a64882835d1d0e29742128b2116da0d741ce87c3118621148aa80a7038606b2461c4330a7e0b144578ced11511f0e13e80a71a891b4e8808cc719f11096369848d0f86465c06084850dd60b6409e88b7126222ac34e869f02da0b120d6c39d035a35142fd85f710be19fc4978bf9175a319c27e8cd110d50d16465867e835b0e7437e80990bf6218c42f88a115f645540de81ad000e0d1422f842511852bee29f843300460b140038c43115e079c3ae8c2e81330e7413e88d3015a008c42f8099114206b2352c6a50ffa33e2460cca717c200b204cc35d073a232c2a0869d11fe1bf45d688c110be2bec04c83449a8b09f4056867f1196008c469c6631ab622bc46988a899db2ef45d68c671a89329e105912a8d07125c4e145cb87860f1467c420b816a00b410585cb13a61e6c3414c5d8fb22b8a505c50b0991274e0a586031026178428586a99d62201a341c0b50b961aa482786cb04161a0c50585e30bc2142c4e991108d0702d42e586a9209e1b34365802d1416178c2f0850b1d621d4c34185e10bc6123424280670992119c63f916c94171aa405a86cb041600b43048b7d0fca361a354c0b50d96172c105802d0f3a200c40688150fca3aa42f185e10d5220ec5be89d3891a121405080671f02119c26446a9805a082c40187e50f3a02d436587fd16fa1aa463f8eac907701f487e47fd87a22032369c1d51b8d1a961e9880c8bdf01f400b84bf027217a22e5c20b016a172c3cd86cc8b97082c3cd820b016a00b436585cb1026180c62e814b0e961d345c585e28b97082c01685cb102a282a2e5c02d0b961d343a5820b0f3e1a942f185e10db217bc4e946a9891a32144a545ef8d52342c007894b0bde0bac3fe87f28d533aa40bc820c8d4b082c3ce802d0fca20ea351c8151005172e105802d100620343f287e31d82178c7138b9d1d521b8c25e9181232e33b226cc4d509b10ffe18c80e88417082c867421b8a1e142c2168078841f2084649420b8b96083c35280b5005a1e8410586d304361a8c35487a307fe1d346c990ef0e9a3de46708a73057a0e4413886df21d617846e785e9039205e417591ee94e72084650421b8e96130c35d8b030bc1082e10787a10d8229cc1ff802d041e) (q (ReplayFast.packedGroup 6 0x1c4d289f1146a2c4459f8b2115322b9c88e8b6106ba0cc452e8b1b0bde13f405685fb04f917be54c82ed1db2441453d804b0d6617bc06b82e505ce0f4c1e88a2b1bfe1d2c5f045ef9256389c262860f130617a40e7897b017e17bc8d98b8b1bbd1ace65e81ef07a20aea2a4c1890ce1079639981e489fb1b542e9879b09632d841ae8b1116422d4c51a89f1134a2d240b680a7058a22bc45488b111562fa45de8c6710a6233c27e85450e6a12c434f86ff068a1522258c1c30d36016c2a4416d86ba05b445788a9116222ac5f48bbd18ce214c467867f09fa390c39a86ff10be21ac1a2c73304f61aba0b6c35d058a0b0c0e181bd02da12c437e85f7068912c61ae885f10c223cc421845f10ea234439a84b112861acc356827b10e71cc45c244b1911a21cc2b08631096121d622f8c691a3a21d427e84b0971b2d8451a89f116921bb433f4a1b8316286c5e1473f87561cfc3fc4a1b83162a445c68b1f223a42545ea8a1b1d1d2f563ea8aea9437286c7484b8d83162e345e1cacf158a2b0455d8e0d15051cee39d8b8f83d21aba5c6cc5d1daa2c6c0c58b6d190d2c6e0c590ca8ee720443b98fc69523062c5488b6d159e2aec6438a829523062c5b68a9115eb1f3c57447058e0a3fba548ce61190e44a20c5c793031529962b78e330ae928ee2d7856f22d215b24cccb1513322d92505cadd15c6239c56a49fb94c22a747438aea93332d345928b571686227458048e78dda39ba465c7911b3a14ca427ce07119a37c21cfc39f1eb920ee401880721261d2457746ab88da302226ad1bd09aa17f22f2c0ab05e62f522e4c5c50b9112362e183a087fb1a4c8be85e487430cec3e3439f8fb22462198c35d0af2063c05583031d0e32bc13e83a1073e22a445888ab18ce24a44678d9107e22e1414e8e68863747340da86e683171e540c542038946129478d850f107620320b9c82f0a6205cc3e3418b83164464014818b891a062c70585ab0ade1f3c10141df8b5615bc0ef8e0a840727ec0efc819083d062e8a5848d03be20cc0c580070f9e2b2455f84cb13f62b0440182030e52239a16ec8330b860ce43e34203906616fc3e38339066e01347cf8ca314e60f0c7dc83fd09421494009899883bf452c51d818b091a001c3e78ac9099627ec5608abb1f3e206440187290526336c55e85bf03be308c4fd88190f8e1a44176879900c617ac5328369120e0cec52341df8316123400387c70f320c946088f9f0736077a0c5c48d105e0b741768a3b04060c84673832d066e0ce4465831b158e2ab458d8a9114aa2bd4063836303150c6e3e78ac11506299c52386ab1579080e16e848d105e001c10185ab0ade232c2988173971e1a54346815b02e60682101c48d05ba28ec003820306360c9419387cf158e2b045418a67148e15fc0068abd0b7e282c4274203891a0b7451d82ed000e1f3c5638abb153e080c2e1833306762e3c5418a671ed62af2101cabb15822b244178007148e080c55e85bf0a62213c34a8f9f171a424c0ba87491eb9080e2bf843508b6080c6ca8a67121a0cc46078ccb15052e3e4178531191e1a340868f2b0946109c4cc484f905e14c434a868d02b62c0c0d0807d00f6213c3c8878f0e161d5a16ec48d105e001c3e385770b7e170c02787cf15922afc5638a47157a0b7455d879900c61a240068a6685bb20bc3e385bf157a16ac56085c3148e013c2bb82dd153e282c61c42dd88b6031c6ca820305ba243453381db126230341124689856a089c11481b31f3a075c20e826d0d11282e4178f9f18da2e3484983d107a6282a246d133178612348998bc30f9e2e3c8674bc3978600a48994c0d83762f7a5e1c7991e062f0c00387cf157e2b1c26591e315762a0c0f08cab19fe25a455e8a471e1a1d6c5334aef8b5e202c0bd817f15de17a25e1d13318da433a505c00f002603e4505806709c204e42f1475b8b8a012c049875b09492d3e5a087c916852cf65b58afb95d6298467f8a9c959b2c8c8568ae91eaa297a4ddc9bb159a18924ddc4ef13752b360b0815b083926ee273879093572bec5aa497d9e062d02469d0ad2331227622d851d174501765448a91151633045434007800e1e4c02e4839961e3e1459e47c19cea299c54f8abb0f8247d46e747c19cea2b223d9ca9d160235e453f473796022c547378b4280bb1cdc003879500b9123661790ce86bf25f45e1424d90061d2c41c41d59296003c0ab405d800e1e5c67688d3000e44cc126805d03aa1b2424685af0ada107c40d835e83ab0754003405d99da093489988d3000e017436487b315a22d2c53e8ab715360bc40f190cf185e2ba46148c3e8f67001c3648c0c80bb44cc00388d30ba61ecc4d48a3916c62d2c5898aff16460174334881919ca0fa23d9d14b2266001c46991b50df61f3c5608abf157a10d45668d650e5234ea126d133000e33b446985d3169e09343d986691f3e20641cd88030f821b2444e8ad1169629f454d8ae9107232a43a58d02913b452c0efd1b50df61f3c5338abb03be2a0a3e0c7291b1a32148a547bf801e238a126c007049a12342d780e301ca15b42348467083e252c22b87c107a23ada126c007049a1f0c3df88071a5a3bf41e9880a8f67351423a86c90f662b444fa8a3916c62d2c5898a7d16822c8c54d918715d215e44dd8301053e0d7445788a91156) (ReplayFast.packedGroup 6 0x426c5758b4d16ca17e41b486fb0fc225a449989030cf61b4c61b408781ea354c0438d0d13ce3c0c3e585f916b22b8c58e8b4513d228b40f0857912d224cc4818c370da61a72043cd5301ea1ea42f78f030f9630f41608a03010e2d1469d87a694072c7469d902285832b8c69d8a36810f30f42fc836919fe0b04043896885833ef43f08b591a7628a2043c3690af217e44998903115a31a45018ebd0a863a4c770808714b62d646c68d3b07960c9c66082e4810f0da437d8fbd186e19fc4b782c110aa021a6c6cab314621a943314d5381ea1ea42f787cb161a34ec6a98d0d973a34346b2c5a51a99354e61e83e89a770f343a68a129983252c61ec65b09c121f6172887d05d52b3635282c281eb1e4c0318c3d1a76354c281850d01ea45843c98063187a354c69d85030a1a03d428487a90bde428c3c18fef025e1bac2f385eb0f922d045898fe5159a330457f86c30b8a136424d9187085e356a07ac62716ae2c545928b43169a2dac2fc897101ea2c042e286c309b2126c53f842f2205354e3c98c3d1a761ea42f790a31a97130c75d87829a7730f43c987a90bde352c3328e09028e05f40c081831c0a0d6478885e70732019c0ae80a31a75352e3c98c3d0f5217bc2708d5309c2352c8164d53a0e6352e8518d4595ee1c2c35f90091c0a44d26a1c1a502b244d21ebcaeb15720bbc1b48b4d14fe0f5c6b686eb15ed138603d81350bc617a42708e050b4a18941ab815f0b6e34ee69d84c90032091a69dc4c5048601d261ec0630f261ea42f78d9b102e00a48498d3b0c4e196c0078a3f07d2004c0089023007230f470e88e3245225c424786c30b8a36ea69dc8171b36201c63690d5079e003c0098e2c9a271f2455b4cf58b8638a2676c229044a0a0c0fc45ef8bde02a45678a990f3e44a2672c6590cb6206c5e08ec5140d17be05480628b971bac3c444b187a217ba054c0a902da2b3c2588645223912c60b68acf015212c488e86591ad6172c89488150fb23b145ad44b182da2b3c3e78fd7096131ee191903e896305b45888b3f16422b3c57380a90ba644743e78b6718f6189c6068d6b16da1f6425882ed0602286c53d83d117ad31ee6b587d916b631ec8224ccb866e36ca1d0c6c5074105b6054816d0c8a332c3c98ce499cf16fc78c4ce5815205b4322915899a7013470f456590660b740cf83390b86239c36280511c52046408b80d7129602fc15683bd0ac91a2619b86890015030e15580c2929f20c419b82b51bb619940c1894e998b2b2c62a8f5c987b28dc7918bc519fe38920b6c16d15921f3c3c98b5482db02a40b68c3d198a332e569879323b1331661e879322b130f632d8659187a3d7440d83c3100a1d343c990ce98ab0f0c7624c3d8cb619643c9881b0f9e38944f188050e9a433a473c3390b8a3efa463cf1714c123065308cf5157121de1e185ee87d3003c00983e88bdf205c3a4880489b3171402586c91c6a19940c081771b81132e39588e6891f003c0098011122d0fa6008895e82db02a40b683e90f262b421f4c0a902da0fa43c98e8c87d302a4014816d82da1f3c5608abf0fbe478c56285790c4e2aec60683690f2a28344e284cb158e231c4b4893312060d16749867e82db1f7c3e78ac1157e2aec8f18c39158a189c7aa8a4706d2196432d88171eba1d24402828507a22a7c177816d0f2a2b1a0b6c971157a1b0c6f687891ec6299a061c6c50f1102a6054818b091e2b3a054cc550fbe3f940b68c550c061f7c0c58acf15ce0d743348b2116222d4c51a89a50ba617bc5b088c116b646745b4814b10261ca43a6874b07d233e457e816510ee06a46628a5d149e02ac6578303115e22c4455827d17d22ef461e88cf09b20cc435683450bfa030c0544cc58b8206543484ca98b8214c46fb4c55831644aa0b6c18b159e123c0b64b1b8a5a3152247c7cf091e2d9a44ece43066221847348e4486631bfc798416d83162b3c3e7818b16a62c8456782bf06622bf422d85d315ce2db459f8b1113e228d44d28b6719522d8458d86d51fca10d45f2889d11d224c46078bdf0a8a029c0a482c102d932a60c58acf223a2c7c58d43718af20dc262ec04b18b9329e2bc8e5299470c043d64c438b2632da3b8d0190ee130fe4a58c42985330fc0eb4b478cae2d1a042c0851851323e3ac8ca6990b0df46ec4c6585b2033c066907891ab0c0c46a41879c92061a1b8c2f306e11a2641a86888b6f04dc2db4c5d8b7646e25bac3031cf922762c6889c86bf0bbc1af44478552111a3b5c76b16e9027601c809c8ee30cbc3b84c43934e41fa61fc9631aa51e163c282dc985f0edc76d4c29803e3f22611c6dd1a9530664188ce680bf350c02f48ed8cba23b25e5c243179530362fd8c1884ef15e413b4a29802628a245ec60f117900362ca800c934316444d04b938bda2e4a27dc65509f52f861bc8fc28ea319a43a84bd580ca38e25e1c82b1f4d0e1e3a6838696ef19445394329855e0ca2424cb7717d916862d08848839307247134b8b863a4172548c53118c9077e32081de89f320ac80b414b8c8a052a266c4cd09f1286e15f910491e701fc7a64421899a108243ac801205d1cd60b88cc48d6709bc669448f8fb22d6c3ea848f16d10796430885f170a079442145ef8fb21f545ad8b1f16d113f619a8d12810f021404383f08663286c548818b16da))) (q (ReplayFast.packedGroup 6 0x5bc0b380ce842b0a1c11340cf8fbe033c5a741a384de0e620b3c16f0fbe1e545a780870b660cec0d18167042a1bac3e48b4d19562c0210ac2431b6a1b8c2618eaf0eaa0a4c4e3856c837f037c63b41a3898a34ac6b28e270bce223c3da8deb1a86044c2b589b709da113a0b3c1671ee505be3ca808702de1e4c5a78b4b15d22d5454d89a916d628e44fa8b631bb629f46c9830111461bac00e8a5f015616440df8aff010e34ac0d182431eb636d437181d9098636c43aa41a38b5e3dcc51d8b47078e48d200ece9501be0c9c72d865317ee00720b7c795010e1ea40fd81a30f262d3c41e8b4b15d22d5454d89a916d628e44fa8b6314be364c05583030b22063c0df8aff01ea3744468892512a625cc1928e6d1eca28cc31c86370752222c5c2816f16ea096c6a941bf8a3a39bc37e86ff145a240c4568214807b00ec01e82e6834707ec078833b0f2620f45a58ae916aa26a45b58a3913ea2d8c6e88d9315fe2d3c048c4350b1a147473786fd0dfe28b448188eb012211fa0b3c0d9026e15c4616846c819f1f2457d40878f5217bc04380cf02ce0eec3c98d911645056620d841502b2068a0b3c0cf164a1e4c8b040cf8f32021c067879310621d643ca87a90bde059c1dd8b5910ee424c4038a97179a28fc71286271aae1e9c79185f912e23d0424788e714b5059e3c990a30f2636643d485ef068e1ea42f78087019e1e543c9816713560a6c03183430af206fc2fc90a70f9209da14dc79310620ad43628337129e26ec6a590090bc601a4032870b06ea04d457b8791083a269c2998f29034509de53f8ab903820bc43d98c1711ce29820dfc57910622a6c5a589a9215a0db44738aff11a610d448690b31a7e24c415a86c50e52172c34e4167810e1ea42f783b506420b8c172924700ce01a4384923720e234f482a86c5129e3eb2067c7990f2a021c3d485ef019e0a6c40d83bb100e0d8440286591a161d4c0df8273051a1e4c1b7816704ed0dbe1a18b0b143227440758a8916122c3c5898a6d07662a920b3cd0310360eec403862707ba1264031802906a20d6c2fc85790fc225a44b6890318d224a475e8f171dc2158c2b0867102ce1184432436d94722adc1b88a5e853745fc067c795010e1ea42f78793019e206c1dd88070da60e1c5148bcd0f7e36343138ce51bea004c79183e91296355c2fc800f12e23d0401c848f178a0ce42e28156819f1e4c3ca87a90bde0d0c5a78d990af2033c2fc80630f922d5c5a689ad13f228f45b289990df60a6c7b88ab907620db214dcb650f2a2d3437d80870f262d3c6cc85f90af21ea42f783b5064231341719247018201a425e8dcf053629fc8968c6b1a9a24bc2f08c671b550db653080ab05e63d0478b884504fa18c431a8905086e0dbc1b6805b10d90a6e62683b5197a009c06b8d3714c20d6c78b8c530fc1033e3ca8d99169e021c3d485ef06862d5454d8b4b13522dac8568a3913ea2d8c6c98e5915fe0a6c689837114be033c53e83b18d9213643ad437188a6243448a88ab110e0dc214dcb6b076a0c8462682e30182076c5138d55189d09de59d87cb168106fe1908072819f15e417881e312021abc69f8941018e033c49e8943128a2ef42308c0f1252227c4ba8ebd04ee0ec443581bf0536217a4f9c9f3163937fe008910e8ddf1bbc5ab4df7848637dc8378743002204d41ab92531b4537e609b83d9001e3a841a986b31fdd37de3a2824120dd37d61c3801121aa27a26edd1f716d5376624b806a97b31c9c6a68bd89b9f131469587271a9a13b4713888f1c421992695c4c51a563dfc8e6915d0125021e3cc80869a8f2adc3e58ab09a6b33c4535491f9d06247a377caeb16d62d945af8ab914fe1bbc6478d471a6a33c26d9c7c914bd36566758ab69b2338bc1c38fdd13d2408a6c6c3871fba27a451f4d57934e252c6ab8c6e968b366c40b909313ce2d1451b4d5386ce21826a0cf11048d222e1d2829907dd216628e8858824b222c0924859973e1d9a0dfc85910be011c0df82049a1b117c3564a5b94b6366c40b9093179a2f12660c12f06b130f63e48b40952f2a5c6cd88172126281c5e6c65b17630f3c40340878f2a021a5accd9b102e424c33d83e9168b196c4034a2d924a254c3b38299113a18e431b8b8523aa2e7a44ec97312a6249444e867491b7062433a489d8ff20f943b3466b9262303c44e416f86061d8c3b2866b053205ba0c3c18f1d72061a451cf0b18d513361d482ef18c9021e3c9808682df063c0558f6d0ce221fc4d080fb02de408207ac903110222b446a408781ea1ea42f7808715361f2454e8bb1070e1b4c5018a06835f145c3958579170a38c445188db015a303475e8845099a23fc36b8bf9035e2ed2514c6d3070e3894501c3cf13d11efe36987bf13d21e9c1c3c387026e2f324f4c135241a27a23dfc3cd21aa0f3c00987be93d301ec32d88dd1a81279e1e683cf146d237626280ec870f1d341208387098a1ba2369c6591fba130c3a58b9b0bd216946a6834d0dc919ee1e688dc810f03d43d4808716462d045aa8b1315d226a44fa8a3900523f946c98b630af22dac8568c0d1282118422f82c1115a31a468e8a27189e03040ed8be714660b9c1768327064a297c8c38d26858315e44a08461124a254c4b982770e7e0b2c4358ed110bd021e07a80870f922d3c58a89f9147a) (q (ReplayFast.packedGroup 6 0xedc154824114260d4492383591a160d6c20684bd1bd608842e491f903763004375857108a2144c2fc87e112d224cc3e48b65186e2d32289cb5516d62d8c47287368017021c14d86570ca61e5400e8793066e03ac26c800b056a1b1428c85b3009e089c1148a2b246a24fa26cc6570ca62d3c83a8625076e284c28989c685371e4c26c829b214513663ca8087003a1e4c19b83a30b5e1b247558fbf0ade1d6c6008cfb07723fea14dc087003a1e4c19b83a31bae1364049c795003a021c049829b048636d47da86e309860edc3aa473795362adc52f867585e6349a312cb4f20ea0edc12092351ee613145d986e90a271bac39485130f922d9439b8b4c8a272d2c5b18e6f15fd136641882b50d8a26ea049c08701260e8c00e8dd71aca3dfc7b984bfa46a04dc1dc83b7185a202a229c625025e17a453284c500750e8e00e83b50f26021c1908c4d01ca0b8c1d1865323d2342c50990a287470e8c00e83b50f260c8417190a3248e01a425e900909de36d469e43a3810e00741908c4d01ca0ed44ef82e309b20ec465e89a7004e12fc23585e90bc204bc3c9862509ce13ac2778513136e187c41882b50d8a1e4200ec01d0f2644ca07ac2ab007b07c4113401d803a021c07a879300c61e643ca8453007a194c32b83d70746428a1ebc3d716d50e8e36a83430eb21f2457486db074500f63c98799010e00f42d7801d0cea428a229c7930f32007401e80870b5e428c38c84530ce91c0e86c83568a3313143da87451fa90e8e5898b5513522a6c5748a7d14722adc8598b4b03c610dc7ca88b7126222ac6358e7719661c0a01ec0f5003a021c3c980630f321e5401e90a30686096c28c86530cae0e8c1ebc3d720590e8e1a183a2807b1e4c00e90a30f321e4c04385190ca6195c38c84530f6a004400787bd00791c661e388708bf71e443c38287056d0e8e3e4825b96262d2c57f8435216503d600e808707461e6407a8b15168617ec3c9818716d6096c57d86530cae1c622fdc0f516862c54043801d07461e643c985fb167903d607a917e8e3316bc3cc833b009607541558d431e52370408c828901b241f405f425b8f2616bc3cc825b1d5615b42b7833b09c2119c06c894b132a0aac0f68f2881eb021c00e83a30b5e1e6423a879503f61e4c03181870bf630f433a86571b4a1f2452f8ae9156e03d41d4824322122dd435f835b1b0119d66a28eab0ade13844a545fb8f2616bc3cc833b009617ec6a28eab09c207522fdc04b0ca6195c0ea8871055628ac79441878b5e0c9426c871907623aac072894a81eb1d645898b551352297c54d8b4b15d22adc51c89f50b220ea407a8b75124a25cc1ad836506ce17ec313873f0ff21cf40c345fb8ade05bc22b80e1246a37e41458eea87471e6400e879307462dac5a18b150f2a2d345808cab0dd63864043851915ee3fbc32b902c87471e641d145f7a24a17a21d1c7b30f2a00743c990a30d8a1e4c04387a90daa018c28c86530cae36942fb833b074630f22fbc7c91fca2ba455b8aff1c4a10d4438824105562bdc51586bf044236040dd835b22a914666a2867487471f241d187591352297c54d8b4b15d22adc57f8a390a3202ac1d484350bee17ec5ba83650e06211228cc9a914be2a6c5a58ae9156e2bfc51c80ab086a063c1d48e7f188a2dd4482851906ca0d9c5f487030d391ece043801d064a0ec43c9879909b219d4851471989b20c94671857514ca0b940f785e9079228ac09b899c89b30c941d884d908a519d66a584e11015136619283b109b115a65258a591f2e29521d7c56d0ade05bc234871887470e8c576859114950e8e2c6859b14990bc62b6856f1d5e059a048c4a30942139429b401d812215a400e82f1012215a400e87990f810bc63c98f0e812315a400e818b0c4e021c04885af0f321ecc41c886d107a25cc4bc8881115a22e468e885510ca0bc417686751ba10bc61d783a318a211442b880c105e20b6472791e090db2b4c7428b1513f62d0a432cac5160e2b745298a8f06ba32ba1d7c3af15ae29345448e07157d20f68e287d5233e1fe23d9cded0ceb1e4c41e4091803a1e4c8798793003a062c313856901221ecc6cc8b4f03f61e6433a47b38f463612048c1fb01e21e545a7809121e519d641c867507470e8c57046758f661f543978abd158e2a7c2c684350a3a3dd444e8e6f12ee23ac37e86ff125219d423f40918f6647748d791c10faa024233ac0850ce90246397898d138a283455e8091158d15a600e87930ad21e643ca8c108ad31e4c41e8087003a062c32b8653064a1e542b49075214607c417380df009e0b8c145828505264184374821f04da177c5ec47bf934e0aea3d9c7d515750e8e1d18a5715263a1c564401d803a45fa38ccc010c6f17a45d585e28b97164407a425b8ade3aac38c825a8ad30c946e845618dda132c69a44d98ca6195c2b489a719c512662c888d488a7194c32b917287630f1c5eb42f785de0bdc531437195622ab45578aab1566132c551436f95ca282c56f436d85de0b621b0cc4913410bc65408aa115562684522416f8ada15bc2158167980217a200ec799003a367a067cf5b106e09ac0ec401d810e059c3ca816f0686033c00e9090853735942f185e1026a130c611880a84ef15b475785e082cf05bc3ef883d02ce37b4067425b8ade3aac27080e682cf) (ReplayFast.packedGroup 6 0x1edc3c4893b0f7a1c9217bccfb00c20b92043c1b906861e543cc879300be352c14d8087170208ec3858d3917662bdc1c984731522113417b8453905e1b14246444d9a961cdc33485d302b20cae1cd832a810f1e543cc805f0e32021c009894b134e11cc226858905ce2a44193800c83731e4c02f81b921461e5432387930c8641d43cc8453048211c444d84d51fa611ba238c35106b204bc2ed85df034617920dcc7930372428a0fbc507093506e63ca87990f26017c0dc829b04f207dc26a829308df1c9c13789c30747308c3814279853633ec74c812f1f8a13640d182791eb63dca14dc0690c0240220abc04b0676055a0dcc05f037216fc3c987951b32018c043829b074645dc292908f098617ac3008b031386459c3948b950dd611bc3e48b6515d6222c5a6446f8d92128c02587c9164a2bac53083690606241a1d1c05f0f26021c0dc879919f604bc6f583a308de423c261860116063f140d18d3888df41d41208a1306a2342c432429b80be1e4c04381b90b7e1e543cc8b551b260a6c8bb8525211e130c2f586011606270c8b38b950dd61ed4364849b094610bc025888085371e4c5aa8d9300be021c0dc87950f3233ec6f583a30f6a1bac89682eb05360b8a1d1c5bf0d920c948c987c705ca423c34385c900c106e63c987951b32017c33485d303720e8c31385ae88a70f1c50982411a16315c17582e3064e27da1d1c7932146174c02f86690f261e546cc81b90f32144c229846f08e20e8c71344539176114c44d81f709aa113c120872704da09bc4db90e71dd63dca229ce9910da114c2708dc3133e0e8c6858844917722ec44d81f709aa113c120872704da09bc4db8eeb22dd22ee74c886d08a61384121899f16060e8c68591ba8a27174c02f86690f261e546cc81b90f32021c2708605160608ec1d191770a263a640d1827909b2395a1d1cb030476181430083a30986144c0d186e68ddf415435f86e485bf0b7c37748a394de0d441ac8267216d0a8e15186eb22ce340a367c8330b7e332c16e8cd28d0314ac3408ff50d9e44d4035488785020d423c7c96300d6341c8428f73110e41d23adc75b22c233346d942a3809a42445aa8b63216610bc15142198d8637b410c87370f1e1e441468f2d03460d423d9cfd30f660f6244ec6c31bda086439b87450f1d226e30084bd24123f4c45d83d88bcb3a0c22491fc83ef0f6432381351f5e07dc67044d5a0c2459c1ec8b030c8e4022195c32b0f9213521afc369053e078c1af44d5962a2c945758ab9153a29841d4c3690bc90cae5918b1313522dac51c8ae9156e2a6c52f83a91be215fc1b38365116e303c26a832a85bf340c16f87c90f69222e4518a7e8f6b2d2c5b18ae91536228c53e43a995d20ea43da48878a4a1194353917891032d2c64e832a90db191c0ac48659d3201fc26c8077108b43943c2c1d1198209e2021c3e9178a408c2478a3f140e31bc91680c70afe02ac179804303c63f02312c7850c8e1892344c82f0d8a1a24246804e85ef096c3e48b1516022bac5a68ab9153a29fc1b482f71a3520f6321864720e920ee56b8ae115b22b5466d8ade90732c8c5898b551696336c57f400d978a48b43d3848f07d200345034831a07201aa3e0cb031dd91ef60d190388f6f01ec03f828d1a160d641a88223025e09e23dacb2316262a6c2f28a5e8f670a143c7475b962a2c9455c8a9d199a298239ecbed047a08cc77680768e6f28dc712902307d240b46378bc51136281a367c2a516310876367821d0835189619c819f19e917e611d89af0dcd17de3348d99037216be3e48b57164a44545808b65169a32d472e8cb88b130c946718a2b05c914662e986691b3206e43008b031fea144c1dc83b720ea0e8e6cc9167074633a2289cb031a2e370c22944e197da1784847900908a600445e5883704d63d6a26cc4c51c4e2c0c3598d38897f1bec65644539ee613147138601089e270c4db821b08e10e8e37587290f922d5c5928b0119b62d3214dc32700c107de8b3823b0d660d5a0dccdaf16a905660ac81351d32483403a415980f601f446e4087826a0f247888b032285017e043800b0caa062c7a787930f32017c0ac8817107645c440340cf8776201a02fc6550f26017c0b787b706f6201c1e683cb172a033c577416f80fa2ee41e789e9209d056603e84e0819f142c2fb400b8f26002c8994093855a0ef40ac400b8f26002c851401d807e00ec2ba400b8f260e8c00e8087012616bc00588e7019e194c32b85190536114c4ca40cf8ade3aac0b78c01037233ec00a83b901cd002e04380930b5e1e4c005801d019e194c32b829b0f321e5483a83b70482284c9238d0b00d212f40ec86e721ca13b49129106819f16bc2b6856f08d2119c0dc824320d61e643ca9075076e033c5098ba703b238aa0dcc457098e48d41db85b681271e4c00583a3003a021c3ca80930372194c32b851905361e640fb845380220edc43841f7a20e16cc0fb429b8cae194c91a83b7001d07de4af88e1122e238c4a688f90b12244a0dcc0871bae169425f829b0032090c6fb8d4b03b211b40dc912503ee0024381429b810e0a6c25e87090bee41b401f40938f261e5400e80871b3213643c980928537021c2298dd680171e643c990a3010e0a6c32b86530f2a00743c9833701d60e8c00585af0d9237447df8b4f20ea)))) (q (q (ReplayFast.packedGroup 6 0x4282270c3bb09fd11361698f771e221d243a381351aad09de26a85e10bc63abc226879d09c209dc2ba85a7014205e4600901d1eee433a27fc81f100d13863ce90cf089a1e7427084d50bc617845f681350d4e13fc40f83bb0ad2202227fc797089a1e743d284d50bc213842f181350d4e2fb427f85691eee11c22b4c7470431113627084d50bc23abc2f18797089a09dc2ba85a702f2252c600850b0f3a1a2a226d0dd0f3a1e5c27084d50bc2178c5f681350d4e1134008850b1abd138626a85e11d5e178c03f807b09c20f0c3ce851904ee15d42d38dc7100e3004685828d219e15961fc8f048a331e5c8cd44e189c21e7426a90cf0a271d241e6880c89c301fc26a87970f3a2104354880289b30f3440344d58f3a1e5c246908a84370bc410d448d8f2e1954322919a88e32dc43d7446f8cb2196c22783cd0e0604dc1a983510bbe427c1234453856208a4136878a889f004411e90d506a1113648c801b129a258448b88f51b1e255a046cb5b16c22d243768afd16422d6c59f8b61011a2d4a1feca9b1c9629f21f6d0030f5d092e00a839104950fae40183c310810f5e3e78abb14ce328c54143a9a42e1f2c1d1cab71baa2a6a1afc3cd054d0d267dd86070c12176c119844110810cf65ad8b490dea2d9a195c1cf099218dc033848484f30da413c424b8496442a190cf1b01210bde03082ea85e3196432d801285bf0da40f082ef17050b7632c874b16710a8e0078013007109e65c181e0842b1efc6858214843b2b0454f8a47043a2a0a0efcaf51575031e063818f073a077a12dc65904b509c65688ae916822adc52f8a9b109e2c8a12dc65b228108760c780c703bd086e0078219802244320efc2d9119a0faa0e8cc57219d06e61e0832105c9062e26280f882db04d41e7807b02d9061e12e824682db35041ac4157962a231c592410d84761c2c371405f826e017c5f640c380ce380a02fcaf91a01017638185b68087004c008801c801b017c00681df103219147cf818b1e9e0f341e7879300c61e643ca802900862d148498c6d06d243546ab80130f4e003c061891905de114c37a8d6d2459010e00680290f2a1e64031879300be19140c583431f3e206440183cb079a3d3c0ef805d0b7e010c292874b0a161a3434a871f0bd217ac5818137069a419c1a491a502ae0af413881bb021a2b844e48a1114d22b7c55083b315c904361b4816c80870f3c1e6894b001e010c0ab80c280bb003401487950f32018c3c9805f0c8a2064401872903163e7c1e5839b1e9e077c086805d0e96142c28285c31a061c7c2f085e90d2a20ec2f58601160604dc1a68349030a0da4227821b03c225bc42a83eb07da1b6c14b90e882e71f2c53b416d9a061f8466f8da6821b0f3c1e6848f21aa19ec00987a7001e28fc712902300361bec66d405d8c8a200c39483cf01861d2c28585051a060ff441d88390bd6181402e81a10d2a07842bb8969120636fc2a180ab0ad1030e1e783cd0736281c33d89e71aae389481183a91789010e1e783cd0736281c86a89e71aae004c0078a3f1c4a48b41af801a801b017c3d48063001a05b4320818a801b1e543cc879300be003432085ab1c1615bc0c380431066030c7558c190b9a252c1db810c818719042b7818704ee3abc3008b031fea085c1a883b5076e0bc4405819f010f140434a404380be003432085ab0ade1e5404380430d8605ca021c00d00be16ac32080871d5615bc0c3894b01861e543cc8793008641a47e9828503720ebc16f86c90676343a0dcc29b1702459c4e1806503460e8a021c6410085061e09a817f19f5030e3cc87931476061c0728bf7240a07443c28350810f017c00686411c163abc2f481350b5609dc58182170c0a15bc3c980870dde428a043c05f001a19047058eaf0bd204d42d5827716061e4c0438b951362428a043c7930c821e64021c279214500363cc80630f26017c2e980871066030c02186270c86191c00685bf1b32365483a86810d9e1eec617835b1fea180434b819f0eb500363c98ffb0f2a1e643c985f70d12159400688712145010e04380c300be20cc1a187950f321e4c02185bf199630642e6810d07720edc83a85250d1a1a54581819f054504367fa8cfb1d3208641a88135025e187c38f878e8087021c06187990f26017c0868051037218948518d4b17021c2c10c8af70772010a10cc29b248d06e61a18795010e030c3cc8793021a424412d410d810e1e543cc879300be1a2408683b921461464270410d80be021c3c9833719f604bc0868ff500d60abc6c3410d8536428a061c05f10660ed41908c4d05c6043406186430c8e47a2061c321076a017c41982f70186067c2e085cd1fea105a086c28905060d6420d819f00c1030e19083b500be20cc3ca879919f60bdc6f582dd033e170c2e3821d0231021e3ca87990f26017c0dc882f010e190c323846f018616fc36185310f8e387c3d98219067a04346738ca51605086636187b3113a0862061c46f00be021c323864303720d0c3ca879900c61e4c061825b0f920f5a061c46f00be021c3238643037220bc3ca87990f2619a43628453009e1cdc155832b089a1ecc8348fd30a5e088c061826d0e49113615586c50f2a1e643c987b7089a3cb4061432b8ba60cac438446f80be021c0dc8793107a1c648bf40878f26021c851444d8556) (q (ReplayFast.packedGroup 6 0x123605e8797091a203435d83c5001d07463cb80bd01fe02742a682bd0c12181c01581d107d614d491284570ade004407280dd22b644ac3d691cb20c514d604e854d017a03fc3038609057a0744003802b07d614dc24d84a50f2e11cc0e4818b100e21048ad85850096383c71f912a8a330b74501800e87d701f426180f883a302f401582dd1bea280c0e842bd817a1e5c13b416f87d6203204ec7a5013904e603d83870271027607f85e3013a3ad42ac85770f2e1e748ad80ff0bc6027475a85590aee1e5c05e8277173a04d43d58cf8813b00ac2f1879d0bc212b405e84bd1c4e2e742dd816f0ab2027405c8df5090a15bc0038473093503fe3ce82bd01fe02f412d84b98e9a265a15ec797005602f432a80ff0f420af43ce84b889ef07c46968827108112e63cb86552359101e033806513861c9c26291be838b385c2f384c5097a01dc03581c503da474a10eca1b0f9e26fc10e8aba857b16ec2ac8cc9098a12b4203424b87a241020d0d1cb1d4a290a07fc79d0cb6196432a80bd0f2e0e1c6fa8d6b05e244f205ec02b0f2e02f42ff86450b6a307c3d0879d0bc21c7c07f84432342358c017807d00fe1494283868d0d1e128c410814f034201ac3d2804b057a12e4125813889733ddc24340ff817a19142ff802b183e16d42ac80ff04a2027a07fc02b017a17fc32285b50bc2156460f87a51d6a1e5c3ce81350ad203fc243c3a3211503fe73280fe87472dc43d6434b8a0e10ac31b40bd8f3a02f48674251a09e1ad211bc3351c0102f63d280bc84370f3481c42178e7a3faa05ec7a101790746009809c817b1e5c10b80bd00561e5c0e88fbb0c0e18242a88d5f04360f2c74c880710823fd41288f050ea608dc5c8421b8f2e00ac05e81d10a9a086c1d78248843700ac05e81d10a9a15443cb86091abe0d2c10d87528697143c282834a8467177409a80ed0022273a10dc1d10bd6182c30386091f7608cc1e68d030e3e0e8c10d8969121e1f8210dc9330f5a152c5b8869f03763fda0e8c0bd00561e5c2f085e3026a1e746af850b2342342c0e88eb50ab215dc2d180611d620bac84c91cb0f61074605e85e3026a1e5c3ce8d5f0bc2142c68591a1005616ec2ac8eb123d60e8c3e59214817b1e843cb82170cb619643ce821b0f4a02f440081d10f3a0a9c86743498d5a2d520e8c0bd051a1e7440081d1017a00ac3ce88010cb6196432a83490876110c82b8077219e113c7fa846f8f5a399c8c98b70884313dc21043498f2e02f43ce865b0cb2342c40086550f5615dc2c289cb0ab247ac6ea8d46817b02f430486590cb60d24226c00f06be433a1a4c0bd0c12196c32c8349081b0bc410c4349817a18248678797079a0d24402439f80220e7a05ec0bd21b9101e70e834b8936127402586cc817b02f432d86590022003c17889190f961e7471240bd8f4a11341e680bd1fea094689a8830817b0f343cb86550056110c05e85e709720d6411e807702de09262c287aa82df02cc2dd8558817b0f342268069185200ac22188050f2e1e740b7865b0cb219542ef8137017a10b4237807706964814124921f07f902f622184f100ce122412884870ab202f43d589cb1c9614d41a88407081a0ec428c453585120a04111851982e60ff2206c407081a38a2226c7970f3a0f34420880482df1e7438f402b8f2e00ac3ce8b6702de453213bc74d0b4212320b7c02b02de1e5c1c382dd0f3a013e5018cf8805709dc0b7802b009e1d047e8404f8f4209dc015816f0bfe2e742f084bd0a6a307c02781711e11013e3d2802b0f3a17fc0b78b9d0a3223143cb827700561e742ff85e1183e146404f844d0b72013c0b78e270d9612f45ce8803101a20845158589198e45022c4c72704d209b411183d707f91466015924f02de17fc5ce838717e500ae01585890f2e02d40b7874104ee14646e381c90b6e11b42d3817f181116de3a08b9d0986182c7dd84fb0d7e140426a45a782de09dc3a08dc703921f0c2d3846d101630241e88c011e3d16ae71385e10bc612f409486bf220116260b78277021b1d04086922a8057162413b816f0b5614643e1802b0e96202c2a685af9c4e178c2368179181100ae28c85ab04ee1f0c015858902de371c1e2880b0a9a2e72015c5ab0f3a09dc0b78797108216bc3a585b70a32201c0e4817f005516de2c485ab0f3a05bc8a885af8f3a1e5c4208277100516ae0b7879d0b121e5c2d5874b1406252c00986ab233516ae13b879d0f2e357a2c4c27702de1d342c485a1878620322c4c79702de09dc3a6848d8f3a404213bc797091a09dc0b744d58dca09743c542779ad60e1c567879d225105be26a816f0bfe178475785a10f3a1e5c13b908a89ff16e4777427782de135413b879d09fe15a641080ce84ef1e743cb908b0f4a09dc8c1444d8bfe1e84767855884ef1f2c13b40ff9eee0f2c28591a11a160b8c8c982eb068203fc2dc855884ef1e74850416f8f2e05bc10bcb5b0f3a42220b7c7a50a3209dc30484d502de1f0c2d38e2315fe2a6c6778a5e82df05bc13b85191f7613541dd83750f5615dc2b68eaf042e0d420b7c2770c12433c13b86090a323eec26a816f0562113423887cb0d6d113613b860916822bfc5748a9b0b32321a158c3cb089905be3cb88411abe05bc40383cb1d622e548b8850b0aea169c0b342298562073411444ff9c46) (ReplayFast.packedGroup 6 0xac01780b5018e027c07f80e90f3a1d047dd860b0d7e043473d8720821b149c26184d481ff030c5ce809f018e00bc3a085ab0f3a38947bc80c3018e03a6086802e813f00ac01780c32356027c30580e8813f1e94061838700f6031c2f18e27005e1d043fe8797005602d464a807f0f3a027c2178445025a2dc407f85a30ada371c2b7848107360a3c1428965018202843c580770dd6474c0dd81330f9e2a7c56382d9116a1a72099cb4b15a22ba455b835d22a904b606183870f3a1e5c89540ff8056027c2228797005e031c2f180c31c4e1d043fe80b5192a0e1c03d807f2356153c0748cc710062034032812d029e1df414780770406474c0ec82130ed61eaa04fc0c3070e01ec06385e3013e00bc3a087fd192a00ac3ce879703ee15642d181331019031e3cb80c30caa196432d80c701fe35ac178800f0022273c09c41a785661e2209cc02f01fe1d0489d802f1316320c63740ff805e207c62a40c78f4a030c01780ff018e3eec2ec8bd481ff04e43ce825a818f00bc3ce81390f2e030c3a080c71a5a201407f8964818f00bc3ce8139072200ac063843b0cb6196406191ab0e82155c07481b5034e08640b180770bbe08fc37441b58f3a04e43cb912b005e030c01591ab01d21d040f980c70aae1ffc09c81b5025a028c06b83a2836b00ac21d8797005e1e7432d86590e8201dc11f8b5103da08ca063c65b0cb21e5c01780b501861d0409c80c70c163eec0e885d90d7e2f543728d6b134e0a8c0da825d044611da099c39b04e208744b240c782721e7432d8659228200bc01580c32356031c074c6bf238d031e32d80c303ee069c3ce8139072219543cb821901d204cc12480c684670f5c39c4219825a3a9a0fbc02f005616ec2ac80b90d7e46cc8ff41f38efe0a0437141398cb6196432a8797005e030c3ce8b7b070e37d428c82f11aae273c5b787ae8217157c20c40c38f4a030c3ce810b219e1384017410ba1ba00ac085843b018600bc3ce813923421d243a385e900be04d410c413981863ddc3cb879d090d044e1a585e882174374061802f0f4213843cb802f018604e47dd82b1021608f43ce8585022504e60f980c30f3a17842f18bed026a04e42858dfe827300ac0178797016a030c0f9824b0aee042c3ce8f7702270fb4845410b81861e5c015802f016a16ec089810b026a0f3c0d285e9100e0d2c3bb849a8227017c09b81f70bd1042e061802f00561e5c05a81f30b76092c7dd82b10c1617ac3ce81130466410c0778139014a042c90f913e8467004c67c80110c6e115c11941a5879e2032089c5bb034a37fc29384a5009609dc821833f014a03bc089427788e2042a125c5e10bc62fb409a86a703ee0044264803f054614b44f741f78a4e07da0f9c79d03e6433a11ec02b0b460eba09cc1a50b7604e20f9c02f0186144a085ca9916ce0cf45738a1b04f1030e3d280c30f3a042c32c865b089904ce1e88132818f2cfc54c8acf16ce2c845738ab514ba286c06340c38cb2042c32d800f21ba005c017879d005604dc74183cd06a6132429684e322d6030a085c7a50cb6196432a8797021645120f6c3d103e60a52085c02f0e92173c085802b087601dc3ce81ed219d08e61e881f305d507b63cb802f0e9200ac222842f0cb21e741e6823d114607cc0f6834324410716089862100960cfa085c65b0cb21e74206879d0216433a07ac323009603d209ccc5d067e044a085c35f005e1d242e7810b21b904ce125840e82171e5c3ce908b0056042c2ac86550b7627dc2bb83cd02660d6414482eb07d904ce32a802b021615642dd89f7079a196c32c87970266464c20741338f2e1e741d4410b82163ad45d7870282170f343ce80b902163c4c381410b8f2e1e748458655079a196c32c846e817b0aac735409d8776491a017c0bd005e19142ff87970f3a307c5ce809d025a21240998c470f4a1d3440683c312ca0f4407fd12b14361eb204ec7a5017a00bc3228c1f00561e843ce85ff173a389c04e87970b6a042c07f8a0319c201d40b8817904721a3c348912b092620842ab86211cce46ec0f790de81ff281c4a58cf90022309401c89611e7a162c7258bc511c22edc07f410b817a00bc3228c1f00561e843ce85ff173a389c04e87970b6a156475a813914062ddc0bd8179184a001c23984a102160b941d1912a8273281c67c8c3f0f5903fe6488a36813b01ec3a68407027100be3d2809d017a1e5c01780ff0aa209dc5ce918b0bc503fe017802b013a110c22280bd0f2e195432c865b0a6e003c1c3874d0f3a153c2ab89c30bbe028c07f80d709ee1b3466940ff8f3a44ac3d589cb0f5a0bd4579402f8056027421d80bd0f2e00bc07f879d0aa2153c13b85e3038a280c754817102f244ac403856f1082092470782371c7d071667c894b002215bc4e78f3c81ff0b741f5402f8056027421d8445017a1e5c32a86590cb61e742a8854f01fe00bc12d874d080e0714366804d064100be3cb80bd013a00ac222843b0f3a03fc2ab854f0cb6196432a8443005e0c8401c804b002208fc3a686e30e4e09b489591d303e638fa017c4430876111401786cd0e4e09b4032916f129631720e8c65b0cb212e400840ff8cb219541c38df51f6635aa04ec7a5017a03fc04e86090c0e3eec01582bd0a9a15540e880170a32001c246874b0a6e003c24d8de908e5))) (q (ReplayFast.packedGroup 6 0x3aa2000c001005e02d401580c3019a049402740cd819a33e41e78fad034904963a584c3173617a42d2812f1bb1041e16983cb1fba05646ab40cd8e96200c2618b9b24161fa411d86e48003030c000409f89fa06cc0fc408d954e0bd454540018002422a02dc16d026a006431b400180562db405a8001013e000e40a80ce8003030c01580030bde02d47bb87730f3e2a643948b1115ce2db42e9879b16c20f2c5a98b5b16422cfc51a89a5011a2d2400084750dda30c414c805b14f61d944828883115e254c24c8d1d14ba2ed419181db00e502667bb83cb01133f1c3a94003805e02d401580c30bde000c5b0800590222f3421240038186000c50d8138800702d401780c3005617bc3ac812d16422ad45ad8b6d000a22dc486893d12a204e45ad8b53167e00ac58881a7016a00bc3ac812d09e62b9c51a89f1134a000c48488b31cee1cac083873b1c622e143b186f110c1000e2798ebd034e1cac0448002800b026409c40038e56319416b8003000a34340f48e8b1a3a254c0834099981e13cc5a9872b15ce2c840158b11167e28d44f889a516da033448889151a9e2ef445f81071a5e1cec6848cd119ee02645c240cd964200ac5888c0f16da2cfc75e85ef0686174c0d3879b12621d6451a89a516922e3419886f7019a029c4258125013504b63a981a519f104260f483a505ad041e14e86f30ec902260448c2b034e0e945c280ff0de2393207fc08918561d943b18145173d03ae5d289d481cf003c009839e810b021423f404d95fa10d45a4402f8056003405a80eb005e01341e1880d0e9a422a026c0eb005e2d9c05a804d079a4532026c807101a1d24420402f816a05d407580e7159e02d4099802f164200ac5888b3f00f601fc57380ff0ffa0f443a68d0b000e3d1407c8109095a358c2158c090ada030406f8a5d0ba2127c026901915320d741b08cae81ff00bc0758b21020e1d346e380ff0e1a418207fc02f01d62c8408380b500f604b40c580ff1f01062e09680b5026603ac59f802f1642039c5738acf156a0e74003802b162211440c5856f0182073c2568393094a010435c8a7b009629740c7859105f233520c5c12d01ce03ac59f802f16422b9c5678ab5073a00ac58885b1029f297474381398f3e2a62096c0eb016a00bc59080e7020e00ac3a68dc70392200c03d807f0f8611b42e88c0901b204b401d410781d6039c86640e9802e04e2073c0b5079a201c406828d01ce1f9c78240e7805603ac58880b5029e2a6401780e915ce2c840998b3f1436039c4828883115e39dc3cd8ab500562c445b08b53070e2d6c395807f00be28d44f889a500f62d2437684cb18622bf424c81391f02297431b807708a216c408d844f1a5e318c2b7835b128a0304434866281cf02d4075802f16a603a4590813300562c4459f8d4f177a039a075c0b50056041c3a687fd01d632543d5816f0b1e2f220b7cad717522a92075c0b5020e1d34075816e821301fc195823900ed03ae05a80eb020e1d34401810900f601fc096c7e3232d042608480ff8e9a2034401828b01fe4182084c07b031601da083c0b500fe03ac08387ab005615dc3fd916d0ade119c195410781d600bc6b740eb805e0e1c1e6810701d61d246e389f281d7041c1e68387005e01ec03f80b513e6371c4038d0b051a21042b28347020e02d41e6802b100e210463e8aa501d63ea45364107879a02d440387e70259039e3cd83cd1b8e1ca403f80b5070e017c03d86ad08a230242b68f8101ce0dc41b786cb020e0424692821514ee29d42b08a788273119c7c0402f8056156c01781390bde0e1c84541af85f633ca0d3c6351f5500be015855b16da00bc04f417587860832017c0b5026600bc01580e91bc62b9a074c3cd041900be2ad802b005e03a2086c2e307fe0baa017c10d0056156c5b68273016a174c1c383cd02722cfc5ad814f15321e6c000cb5316c21cac51a89f1134a0d0c5a486ed000218d43188b850cd6254473687630eca0a745cf81af1d7a214c4a4400196a62d84395834312820004017414f86fe04b2000cc0f1d7a000209cc55b018504ce3a48bee825b085c10d8982821b00ac6f240ff9f061fa487b40b58056003432d8659016a3c8c32a90231ad600ac1f485790f5502d6015800d016a0e1c32a802b01d32df42f740e185da40fc72040c78f3e34a205ac02b001a031c32a802b016a17bc845881507860de41a8828d1009031e015800d018e038486740c78caa00ac07085ef018e2db43a488110f3e237c23840e1818e32c484580c7196219544f9802b018e32c45d28dbe818f00ac00680b5018e2d6c3e5879f16cd031e015865516da02d45ad8b3f15322b9c2f783cd06862d845a9872b00562c4431386551642303413985d3128200bc00087cb1fad00be395894108be118451a89a5121a24f42b18bb50182076c5f382eb156900065b08b490dda2d4c3958a35134a24c44a38b8d0df21bdc000805710ce23dc452822d005d030e0158b7c816b00ac50f409f8f5617ba017c6d708421a72015c02b005e027c322881d1985027e01780c30e821e5c05a80ff0c163eec35f809f103e069a04fc7a501fe3eec01780c30e82182c35f8e7b2476027c063879700561e74074810d00ea44ac09685a301c215ba096c80d02ea0f4c0ee812d0b0a0fb2096c5bb01660712086c0c30f2e) (q (ReplayFast.packedGroup 6 0x1ec0834113807603bc0e381ef0449041e23980f9802e03ba073c1bb0d41033628285110d29010e2b780dd0085030e00687931edd02767f38c3900022b0a04cc7d121a5017e3d28f24809f000460d87aa80572b642be8ad6800b0134588400180560034000805f000a013c3a580e7029644aa027c005009e0004322805f1006201c3a68cf9079e0494895404f800a00044098b67229a001402f8387009d001602f80010c8a030c7748004811309a41378418800b017c061802b0002022407c809d020e001404c80cd18aa2ddc7bc40059a5a0012066c0010c8a027408380f915d2278c403409d800219146de80cd008605fc0bd809c820f03e40448107005647ca083c0010c8a09345d48ab6813b310460485e90b523aba044c0f9000219141c3810701120a6c04e40f9800219140a586030226201c08d8125001e04b451b80f904b21b64819412d800219143cf8113100e19f4092c12d0001046e0b58ea30fe5030e02f80c30986039c08d80010c8a082a08dc05f0186046c3e7805f0186039c01591f08237000407384c3028a049434291ec81cf130c3a580010c8a2e5c5c085e92476475a061c05f01ce046c00086450266030c07280428237000402f80e71026046c01591f10f9e05160158001102643ba099c74d0ff9046e0008645070e041a073c05f00022084409808915e60004410881301122ea40ef40c3800219146208c090b521a14713846c813343bc4ae8ba9112d02261c38a0319b1017e02f809901862d8484980888187017c5ad87592112000432289d28113017c0448cf901322f3409990ce8133017c5ad80011026422202fc05f0fbe02648674005800219141078005146d026604c8089000219145e680b5018636f44018043172a45c42858c090b5a059a061c0990002191406180e7019e2b8a073c0c30132000432280b5156200ac58681af163902d61e588068133017c3ef808901ce030c8678001016a208432281350086046c04c4125800219143bc87c282370004322812481cf00ac86980c38f96017e04480010c8a017c0738dbd1006030c0218b950a1645c43968c090bd216b41e58c0081cf017c08d813301120004322814513a63e2407341458266000432288070c06052c0a28753002622f44c490db0c6d051600086450c062fec0a5413380021914403812d8c063aa202fc0890002191440e88211026046c05a82511c4a433c000864500be04961e58f770a16143c4b591ec823700ac8774113800219140a58293100d03366de82931005022604490cf0002191409989d281130224000864509b1022600088130112422a05ac0010c8a178c08986850ad902260008813219e000404486450ffa0a44640807281130004410808901332ac45d48ae28113000441088130f96017e55b805b97522ba2017ccf31645001632d8d7480071d2446f40018056003402d8003159e44a402d8003159e00ac5888b3f000202d43ef8005163e2d840178fdd0e96130c77e8c2d173a1e7c1cd86a309f6046c3f48a9915ce114423486e506ba3f9457e822b232a2f92017c0050006016c59f8001005e02d467c805f0f360f4c6e3872901ca30242288b531a622b9c567802b16222d2404481a714ba1e7c5bc82e51532076c176835d01562ff4358408981ca30242288b3f00562c443a88b1f16c22bf42d7851d0bd62e8a02fccf9159e00ac5888ab500be302406e817f14ba08343cf8ae711862a6202fc79b156a2b3c2688ae7073a11445a98cf9163e2d840158b111692017c39486ad128623bc5f28afd034e053a02fccf9024a371a002c05b219a000e02d802f016a000c0028b67020e425a002c3cb100e3ddc066805f0131000e02d802f016a000c044800502ea013a044c00300b60004017802b000a013c3a584c3185a3f743698b97025e04dc1a681451255001602d8b5b00b64224001c05b167e000401780b5000a1e6c0668b5b169200ac5888b610dda04b4604856d000633e45a984cb15fa16c404440038182000c573802b16220f3c5dc8135179a037439485e90bc630cc52e84a70fd62a641aa89a1045621fc4a386d6825b2d840668b5b00562c445a9812d099611a457e41758e961c146af41458d7e2eca02dc001016a0514015805b000211a446b414598fe15b2044cf8118022fb42f487e50a160dea02fc50b0fca178202dc001005e02d4021805b00be280c04480e50ade15dc8ad408980be016c05a802f0002010c01580891dfe280c01580dd034e30242d78bdd08d9022602f805b016a00bc0008043005602241e281451dfe280c01580dd034e30242d7846d0b4a3534813408980b602d401780010086017c5018175039205fc604856f08da15dc0d383ec80bf02d4000802f0086016c02f8089039205fc604846d034e15bc2bb83d3078a0fb2044c001016a00bc021808901ca31fc2b74089816a0004106802f0086022486f81a781ba3e8a044c05b000202d4403802f00861f942d7405b800202d401780430186016c04490ce818705fc0bd81131811010e007804280bf482c38a823b07023bac5d980c31b86007202dc001005e02d402f805b0085030e1e790d500260072044c001005e02d40448dc6800300ac00080c30bdd069660788ab159a15020c5c0a51bbd05d64068fcb100d05b63998b8e828b207c870413992f61b9a092c8030fca) (ReplayFast.packedGroup 6 0x5aa00dc0bb0f2e02ec2bb80110026003c01c895f035e408c2bf8bc500361e640ea401b8022003c0098039007e15dc05d895f035e408c2bc8f230af6123c0d9801b0afe2f141768339064e0ccc19d8a3718de281c916829f036a1af44718a3f0382078c0ff8899038b24c44558d18836b02ec0088013001e257c0d79023007200fc2bb857b091e1e546dd41b38d863c720d7c0130aee003c008899482eb14ac4f740bb99f21eb42bb80110026003c01f803912960bb40ba8a37060a0c445038bc50ae2045481180bb224505d62bb80110026003c01f894b02ea23842b885770026004400780391296408c4e7858b19222f120bac2ed0aee0044009800f007e00e44a58313178a045c2b8819f139d05ae3e68e2482cf12bc2eb414f80ca08ec7c1414b88b63d4c628408392c6020c10f41258c22232206cc5b100960cbc06e80d902ce00fa091c6b302c213ac214843d00d5046e224891e822728840008a3c821b2ae40008aa8820f14bc2fd410595d217cc56b40fb942e03ea080c1f1104d03f63e887d3165903be71d8e4715a503b637e89b2816f115422c8b86813f048c5998b410bda2c4a048ce6305ce0b943268649145500f60c0801c8077089c11282af03ad001e3cf8006804f10e400984650209001e00385c50aee00f400385b10b7617142bb8001096a1eac3e68b3080170cd4025809f044d001e00383350096045464880b7046e029405d80b1030a064c3cf802701da00ec07e810101de0004005802d012103be07780919c3e128404884e5045201aa080c00700960cd408a80b1004e08dc0c980ed007603f43cf81850176029405b8c91007e10ac080810701df1b240774107800e08dc0258335022a02c464880b701761e7c01380ed032600ec07e803f0856040439a8013180e0aa470f8ced044e07341668a2b1a160a24035834f09d21b9486741018002002c01685e10c7e387a07ec57308ce115a076c027000e31cc3cf804b066a001c08a80bb192203f4000800b01d903f615f80630f3e001c11b818500960cd408a80bb014a3244077cb6d12fa1eac5b68b1116622c846db81250c522132013c79f000e012c19a8115017632440138e350d9200b407e865d01dd03f689b8d9918fa2d3a013c007046e064c0258335022a02c4648801d007645940258007046e064c64880268077071c48e8010804f15c400ec66100021992003c79f004e03f400380dd01b20074364802d020202dc09d80df066a012c083810d05520a3c10f8329038e01ac01d843909763d42086c94b07b611a41b983570476090c035803b087237ea083c3c31d5a252a07ec027003a1b240168f6f0776433a05bc335016e06646f04027800e037406c8101066a012c013810708ce12748288101066a03f46f08199023503f619a80b701fa0432083c03b038e24744a58469093a140c7554027800e037406c801d0d9200b408083350096041c07e8199004e252c08d84390076071c48e4107800e007436480dd005a040419a804b1bc202dc0868439098e071c48e894b004f3ab47b74007866a001c06d8113016e03f43cf8027020e1494295894b077a0432083c101003a001c3d2879f004e1b240a78e890782193c3b84027822603f405b80070f4a035c00e86c9005a04040608335009603b408383c10a2a32f40138771021a10e40a2c4650939044e3d2801d0d9200b408080c1066a044c6f040078f4a0074364802d0202030419a804b000e38a4089c185033e2db43cf8def16da25f43d58b31164236dc31488571ef903b65b6803d8f5644da016c0010059001e00e86c90d82419c3638101066a012c03e807b02fe064c0c08de1014a02dc0868069007a1144241848908e610ac00c811309de001c4c98e89029d001e00c800701da30cc30d400796da001c30d8389082e20547af90e32169044e0bf810d00d2060403d90670d1e476c2788b6d0f3e25f438f8b99048a1ba43948113024a09d2089c8ff17f2276c1a4403d82fe043436480c1007a131c21c849d0a2a14ac27384dd23b61e7c083cb6d022500f60bf810d03021b2436086c7018200643cf803d16da041c24e8515095a139c8ed811392fa1eac08941258296150a089cb1116622c847be89211725041e00c8393193e476c3cf80ef96da05aa01ec52b093a327c347401d8202012c00e807d01ba064c3d18823007a00646f3403d82020cd400e81931bc2036c02582cf19d900760808335009600f46f0812503321e6400e894b08d238d4232850f0a02044c252801501ae1e7c67681f9039a089c03584110802110c404814e803b0404092833500960aa427e8227038e07c408380d908ce15ac00e403d82020cd402580bb016202dc07e8167098e0514250846508ce252c07782a90079059e00c81c70f4631e4008811308d236ea0a2c4c708720e1403582af028904361c2885100d50416291849e820304142d88101066a059c0ba82d1035e0eec1a984131a6e419c0bc8207021906be0b383350aee171408281750366205400081ae8367000420b83bb0f3e06be4ed90b882eb059c00085c50aee0e240b5c7ab16621f345b341678b6216ec2e2879f029f458c6cc8ba5226d052e09185ed16650516096822708260b840fc412d80fe01ec15482271456104a092c3350096378425184a10332139408dc385209a01aa083c1f900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c13f9061021e0f521b7c79d23b10d8617a835f8f3e2a0a14ec58d086a1bfc14e8cbf12a233721a7c06f067e07c44f5434d93b62b4201cc2b50a621b1c01c87910e0e1c5c38e8989131e088c0ce85111ce21064149801a868f00044ed409d813a0d1a0fcc3230b6207e21a3c34715890d2e63e8abe868f0d1c5684349814e0b1a1a3c79d157e1e4c63e8ace83bb204c0ee8d2d04b6201a1a2ccc50e9640f219fc5ad1cc503ee07d854283cb48440f241cb8afa320a05ac0010169046e000811a826f00040e540e181c22dc2095c001183501d60958074826304c403a40e381c601d2057c0af00e902ce0598074816302c403a40bf826e01d200bc017017d04ee00b813a802b005409d433d8bda1522140cb67227e42e2099c07f00f60074099424d904234b4140422f95b633fc528400f9036315440188070e960f1400741dd9a5a0f4c0ee42179032085c1e783cd03b9085e40c8807100a1d3412d4161883a0cf420b41558e1a00040049132805f2c0c12640098f2a00243d189af025e000401786410c8e190c00d823d02aa2da45928f2519e61e8458a4155801200bc3238643135e04bc00d870f0e063fd411e86410f461c343e48a9b16ce286c5918cf30f422c4a017c001005e42943d0802f000205543e4925482ab00046cb405da41a40ac5cb402f8f461c3400489af0e1e1a645a08b67005e08bc589402f953604bc0aa8ab7217e01745748c2d060a00ba0aac58f19050176097823d0036051c1e4816106b21b7410b4009935e04bc388805d001208a202ec9af025e3084388870d045a055403a86b302be01720aac22d098617a40aa813700d612cc03a425d833e170434742078b5231d2050c3b51f4a259c1bc8c2f082a105c6e4820704ba01ac6268cbd014201d412387350e26484c224433d850a4052048c0df01210cce199800122fd0cee1e7801a8673386c7668b5c866703f470d8028816b0f2c05a88050a22413c3a98f8d051a3c141ac8383014204ea130c2b304c239c2195c65d1b110ca63a5874d003506be62d81ae85e3185c4c242ad855a43e216ecd8b00350b3e15988ca851301f403d875681af035c87a41739f1205cc00181d48147028c03a40d78002035a0b9d04504b63f1a087c8050306200a06bd0011b062b2a045c81b0115024e03d809280e70ab41e1841a80a3014453880730fb6299a039c05114e2390471e83b500e63e94194407380a229c406b8073048635ca039ce3d00a20bb403940d7848235ca039ca7103ea01cc167405180a2298c1858a411c8238f417680011cea299c1da810f002a035c62b828905d1043e02880011c7a39045318e7514ce0ed408782dd05e240d4097817306660cea0b9c9890d7e05cc53e42f180a2000453f8e411cea0bc216ec051000229fc71e8e411cea299c08790c910561ee2087c05114c60c2c5208e411c7a0bb416e810f000239d4533832b14fa0de44b3812f026e0cec6d6898306710cee0008a7f0fa229da19cc97b0667370c224921a865701441768e3d1c82298c1858a4105c2043e16e8e5b021d0ca63e68a7c821f29c416e87cd14fa0ca473a8a6706f2043a194c8151a62383c193c2711009043e4b382f90e6a035c172405194c60c2c7208e3d05da01444168821021e29f2190c1b705130a240fa42f988260be412e835085f3221c15c40519482067c02882dd0836105c16e82671cf20be44028a7e85f31f54178ca6706f2432216ec3c1076a487453f40519482067c02882cd05b90b86000810e859b0b344c942dd9482067c16e841707820ed48ec8a7e85bb29f4520805105ba0f0408742dd94fa29040cf841b04ce2c0c15dc7cd14e1043e3e48a7e80a3067c15882bb05ba006c1df80db082e0ba417085c10b720144087815d017e00540fa42e1833e307480742dd833e14a434986430c9e3dba15dc19f05620aec00d85290d26190c3278a71059f1f4c53f42cd8716261a15ec7f307ea112a15dc19f077e082c30b852f07f61a4a158c2ad20b50a066498b7705010a8e1e08d3116ee2014327828700350a560cf828f8b821a5a145c82d0fe50a06327801a84f33bf46968d71003509de56187d5166909d60c1801c84b7193c12d42718a22007212dc651003509662868181003509463a18745003509367a5888e81030c04040424b8e6213d43b142498dc6142c37342458306006a11fc31d189908f61e38fda82f70d5c1a8817b07b108e64988c0f068908ce1e783cd003506be28e81ae845b389c5f68074845700347b7422984860d5a111c8350f0108761e283c30035085615d807b0429086e6e59190843340dc52e8b110b2a2bf2108c3b9003501e6108841c80ef01ac30e82af247901d603a807900ee006a10bc1290bcd084e0cf85c1046d083619c85b30f8d055e5928157179e2302105c82d130a105a103c25d0571080e18c8e5a807f1704025803e81b3119c06c41f98096398c06f8d1102ee2e820fbc65f0cba006a0f9c033006a0b6c4e041ed866a30d20eec01b0c9e3ba20ecc7cd155107561e9801a81fb03f47938b3483a3147465341c9960a3a0458b41b59036315477e81b39976003a0d7c18f0b3619da0b5c5ed182d006e0078cf900361eaa01fc5310d8e128a01cc2b50d8e36a2008c7970019003e01c80130022003c7f1803f20ed00e60068038807f000401cca230f26) (q (ReplayFast.packedGroup 6 0x21e410808681b320741ce8d7f0e8e036209bc2b5026d00e601c83a4826f0cd4794407580ea01aa092c7cd147102e606f8f9b180a39942868314804f1eb40138a2505da04dc50080b9140a0c2c17a89fd14121eac2bb85830b32163c50e8a151432037c0df8b7f0096119c05940b9804e1132039c52f106a01cc1e2825b00361a4c2778388804f1eac17681371402009c508831105f60c144fe8a09140a0f4c15c8a1c804f15dc09b8a01004e287405c8a150b3e164c4fe8a1907ae282417a87a5140902e609b8a010172282417a82ff140a001c4fe40b9804e287409b8a01017227f40258ee681730c2c2cb81591409009e2bb82ed026e28042ad858b0afa161c4fe8a19142a001c025819f0426281408c82f50172282406d8263024a009c30a83e90a4a0512013c1371402012c109819f0232036c12c879d14721f3c50683b506a60ec43808851004e1d3a092c4c703de0a6c03581251c3a05d214dc2af22e9098e221843b00d6131c15781ef22e9096609b8a0104b226147fa829b14710966109819f009604942958175052a09640f883f8826f04dc51a844b061228141318a1d05620ae62be8158856304dc3d58a3484c704dc51a844b062627f41878a1105fa28241848a0505da098c3fa8f87141a1e7c8ac429b8f9e2832131c137146a0a6c5188a3d0f5a1eac176830905fa0c3c1898a05141228444fe881f04c6324c512825b033e0ac214dc137146a0a6c09b8a35147a109450882b9089b289413187aa85731d6409b8a3503f6208422582fd0626282415c89fc889704dc3d68a34884b04dc5178a348537392c5024137826e1e4c51c4137826e1f2451e41378fea04da131c58f02b31e9450c41378f9a044a073c42f01cd046e5a1858f1629017e3ef8c391e423dbc225842500be11346da811b026e2c0a02fc7df18723c842258f6f02b2017c13180c316d20a6c6e183b5076e2ae4816844f211d0a6e7fa804f0535098e06187df1ede3c840aa8c3900be36e43ef8f6f1e42055461c844b084a1afc1318457170211ec12083b706a1115e26280c316d201a491d8ba7249221d455c85e1089f00447d48a7e84c702fc1ab826317b110967b78605084904de1ba813682b3191c1dc8158889b12f47fa806b08ae116c6fe81368897030c0bb405f8186017c0bb4425825e0ddc1f5405f884a29fc0618b690fbe3dbc7908c390bfe112c847801b00be1eb2212c0c316d2392c226405f81862da417683b100bd0e46157806a823736d408d432f8c9a006a11ac23500350b4615a8835068d074e4108c551042074c5bb874b0035074e40288030786096a0dcc80503721d2c01e41cd96ee094462a839081770b443d181d28023000400881770002113c592842500222da40168b030bfe2c5423885970b2629845808f7b0b02012c2bb81cd065e02ec67680191b7511c600080112169113e000801116d2113c2ff8ba51629113e0088470884b1e54000817700021e6c899879b0002113c8518605160617e411d85dd098610941ac44738002030c016444f8002113c0008ab90f4200346ea8b6888e300040bb446f974a2c9222dc13517d5116628b862b0cdd05de22a8b6916861eac3d68d2118fa15dc2ce895516022c5453087a5153a16041848e6501be323453f846900963444603817688af0edc8e684bd248d115685a8b691686163c58a87a524a1113e3d18a9c889b1e9454e433d8c5e0cf2225c5ff026a450a135c26b02ba01aa21ec7450dc608d483844298f922cca212c23d0792006a115c53b045510863e78344881f1e5c115440d9c561d52061c7970185101e1a883c9078e006a200c7970f260f321ffc07f00f6199a1f6c0b101450fae1f587030bc6179c284801a87d704d45f843e9862a006c42881f120150f5e06f83a91cca301c324801a85730f0418f819f068e105c13382b91cf2237a1eac45b15a9036612d80d887a706fc1a743cd838e08aa043c64b0ada021c764433b8e6621ca0e3c1c70002276c0144217900a200c1e6825a821f40f408788df0035071e10b8332822b1d1c06cc33b100d02ee2338469009615dc06c8115022e02c40ca81c718f202ea1d7c64920850ea63268cfc816702cc08a417782ee006a1d2c835056a0e8e2988d58873f185427f41b390ee0cac0d9439d903a35fc1c8c25b10050e2640f8f92870f195c329801a870b1e246ce875686ff139c2994339a146000419c4315877a0efc00d413b84b6202200acc85062a0ed46268b99027605e400a413ba3ce05e409d40918b5a02421bdc81f0e82201440186e10a12087201cc7ef007107b60cf883503d9024618f8090813b00bc04e4371843a07dc40342758a1209d21b0c63911b50d7e0608566868b1e4c1a24347833e0c7c20d402f868a00bc06b434595a20d1c899402f8f262b3c0178abb0f3e2edc541402f86be20b41a28ad31c76180c84787f3130a0e2c25e802f239a3d721a2c82d0daa0d121afc6d50e0e1c544bd871313260d7c416819d0f3e1e743c98a83157e2b3c1b08a9f05ea0dc4569834596ee0d121b8ce3b211e33cc56086411e710d861af8793159e1c544c9882d0f3e2a0c4bd819d03ba2b4c71d908f005e392c7ae8b8b14cd0d7e1af8793159d0d7e55d836103ba2b4c71d836f157e0d7c1828cf31c262b047bd8a4686c32a7c3c98acf06c21eb213fc1730e82) (ReplayFast.packedGroup 6 0x1e5459481c10f262ccc06188171dc624bc49c8bf911662ffc1a281150116060459587291a4a2aa20d9c0c3102e06cc3ca8b2911ce2bc40618797160a10d40e38793013e01245388799151a07045938d5b162d01263c9879700920f3404f41b58f262cca024c0490f2e2c12024c0490f322a32024c2df15b6030c3ca8b29045629440e48ded15e210d42008b270b1a012459981b5162e150447f8c670f9e0d1411780ce836b0b7c56d80c3036a0cca16fc401164e08ac52881c91bda2bc42c6804916661e5459482df0b660e8425f8b2e85bf0124599836908022c9c0618795165208ac52881c91bda2bc421a858d162e150447f890318ce25a47de87cf165e0454117c627064907260e48b2f102e01247b741c980922ccc2008b27045629443ca8b290a761bec65580c315e2206c56d806303c225a44998903186e1a7415882df039207e4554422b80c608ac2c88401164d08ae078853b0f262ccc11783d106b60d8c1a283cd066e08ac40d83bb082e37141a943d18f262ccc117833707a20bcc554879306663dbc03e81c71036022c7a7827907f609c21e8c0ab04f908be07880c3038e08bc59343b388560eca024c7a9009104561a28d9b022a200a0c0c3cb100a1444258895b030205f443e4275900a09d437041b9836a071c1e081b8876711ac8fc43b18402224c0f5428b930a0a2a1d7c985215d0e560c18d7c86f72f4c1cd849101850bde1e582f7189507561e881d4869b01fc18e831518bd0cee5ad8a9505ea2ac2197c0bf0bcd0cae59f8b2123be18a40008b3084a738f453d825315690c965958cb515e100c610381be804f00c4013833a81db009c07642398062009c11c40b78062009c05b43178062009c7a341a5804e00c40d240ff806203fa170c031004e21620f2c02703c90a8601382a0858300c401382c0859f009c26642bb804e172a15cc031004e2e7a158c02700621a9214dc0270bf9098e01380310cfd03de013803101ed008e0188027004509860188027076509660188e30841b00c442342078062210a101c031004e2e12100c031004e21ba0f9c027006221aa036c031004e01b20ecc0271095015e013805683a3009c43141cf804e21820dfc02710bd05660138b88826305f41384007800e1eb201ac81f065600d205cc7d5013901f603e834c80df1f6c5694007800e0bf43cf8ab719d6001c17e879f156e00040ec40378c920cba003c0070f3e29f41708007057500d664a801a806300c44f24033900a200c83081f6806301bc05c803313aa00d40189211127a2514498889f02b227840df8037137204c47638201060e272410689b4806f48440ac89e1128a22fc4a188ef127a24c403780b9006627540188037039e1e5c6e889d1139a10d423e87930aee27d43e38cb90d8a27b20e7c2ed064a07ca0dfc06300dd05663ca806e8007000c0fb406f80de27c2075c373019e30bc0fb406f80de27043d682f505f60bf417f89bd139226e44da8007139a1e946a489d080df01bc3d540e1864606fa037c57700662754075806f139a16642c989dd13a239941d4864901c21eb2037c57701d600cc4ea87ad05da05644ee8c7d13a2399464684691cb6060c037415985da00cc4ea80df0172081c07081950c9a045c34a848b0ae5038601989d501be02e400d806f040603848238283068d01be18a8a2b139201bc13040eb936a03ac4dc83130f5903ae4da80eb1d3e26f2075c0eb0f5600cc4ea859d0b3e165c4ee89cd13a20ebc81487ad06222722075c317006627541729019197a039400d80e308d61eac2bb859d0ada19244ee40b981d627d405c826281d703ac0e840b982b227c401989d5039e272412c82ed06160bd418489b5138226e47c389c501721f3c4fa40b982b227c401989d5105a277463e8d2113a202e44e6425982b21eb44f841cf82b22edc4f8417592fe090c1ca415982ea27e4000880f04b22762075c0010f9a2762019c1cf13b200d4019803701d627c40ac86790acd0566314815881d7073c4ec855b01d627443ce82598f9a27d20e7c1cf13e209644fa855b01d61e744e842638f3e26f2130c3051379096600081d18f9227e20e7c00113f205d63c987c913e9056620089dc826304c44f689e1137231ac37d879313e904c64f086c30d8a27344dc81c117be3a6a03ec9db11e101ee1e7835104760d4c093806b024a051c403807b0fca0f3c6e18131024e25ec37088071026203c3a0817900fa1e740ac84f10a7232645be4159884e2f8c3d5407b879e0d4c1a881251b8604c4093897b0dc2051c4038813101e1d04394823b00d605e4000807b00fa2d845988b53167e1f943cd879d16922c440ac8427087238dc57e81d11641056659f84f1085a14e464c845116422db46b04125848608ec0988127097601aa054c82b0e0e1e4c3cf8a9904b204943f9879d04c61b84373825102ea260c0ac845b04c202a40e78c9884c71e4c383837b1ec220ac38387930f3e2a6412c81250fe61e744c1860f0f0610f40ac85d90566006c64b845b193202a212cc79310561c1c09287f302ea00b430689830c060b3a0bac7930e0e0dec7b0415990561e4c0168e9d130504963c9898506f22b3c09287db009104963068bc282271b1c6e640498f262cc200fc027003e3b2c02440278226009c09241138226488c013c0270f2628d20a2c2910015))) (q (ReplayFast.packedGroup 6 0x345b387ab001a0004899812f017e112435f8155045a131409a8b67057a2c4c1688b2301f23d0c89f85870f4a423c23d8aff07fa090401681f100960c8c374803b04290b4600684c516ce47b42b58b41136e166421d8afe857b00340008b6b16ce14ec2c7838f23da3c02151c00d2171072600684b4817b09041e380bc82b7012c3638323000214c42e0825b022e1a5434684a502b613ac0e486228243048440382a305c60a440fb42a39006237c0fb41618002001a03cc0010fb6001a014c07902c100363cb800d000e1e4c014428d86523f4a014c7cd005109de3e98006841b0d1456740c381862da20bdc8370dce1b8c0bd850b080d07be03187ae819f11a400d400f90560de41dd800f1f8d01261bc88150776033c007c80504e205f45ed4007801e2cc40248b27000e0c920cec81500ef3bf462a8370800f001c03b40e981d22cda0acc15905b500d640f803503ee1d2464d4035903e328401a41739e0a3ddc12081f6824b018c3d540fd829e264a077c6fd19ad02ce34d82c6808b0114106885a80ef1e745994049801e2cc40248adb145e0be4538404983de01dc0598b3500e601244168f688093012405981ef00ee144407783ff0ea903be07e80b300ee07bc01b8287083203bc1bc8f6e81fb02cc0f780770a22065c00d828d01de3e947b740b380ee07bc400825b051a1d3459680b306a235a2059c7cb16660de4800407780ee2cd40f7882114e60ca406780d680ef003c59880b3151a1f24599882d064e0c241858a7114a2067c03b84ff0d222c142e08d4915e101260f78049024a1db43b788350e3626244c28619033a106434980738526060c288801a809304940078b3101662a340248af1074a29c41848531106a01cc14a8a510f3a34545824073801e2cc40598a8d00922bc41d28a71061220d40f7861313262c141c582b30f62165c2be8a51162e067c8e482a3083101260078b3100922ccc15e80730c263f64582407385be01cc00784750da2012459982bd166220d43f9828b0a5e1e442048c711dc901ce0078b3101662a3403981ed19de2942039c049166620d413b87f306f20a2c15a81ef052605cc07e82fd07e601cc0c183da84ef02cc546800f1662184c03b8b051886294207ec1ef0526065c128801b0e8e03f20b9c049166620d40b983b504ed0af641a80b3151a003c59882f506120c2c5548a7114a20b440cf8077062a0af417ec83517760a2a16fc04905bd0a8e1498036827720d4404836b027504960248b3280eb090411d8125003612dc479807483df0a8c59a81ef08510a8e0f78b3310421f3c10b8ac2800f001c19341ef83de003c59880b3151a2aa417a832683df003c59880b3151a07bc74f8a50841720b44c2820b082a06741c841ef905a07bc18f819f068e105c151837904ed07be0078b3101662a3419382f515520f040f74077905a184c30c89930c2e0e2c03b4211876e08420f7c3b501dd02ce05987df1ede02cc3e581d3165902ce3cf8b32800f02cc0038336826714ac14a40078fbe01f4099800f1662001c528831105fe0cb456d40078166003c59881ef15520bec56d80070f5507be0078b3105da02cc09981ef07a60c020f7c00f166229c4189830f05fa294456d81ef155104ce0078b31164e04cc192cc7d160904ce3d280b385da1f7c0078b31151a0c1418482f506162b6c5388aa914a20c941b18b2713b6386c7b783b51f0e04cc65e82e51c1e44c41b480b3003507262dd86c703910da60078b311a422bc2192c00f16620c2c52882f515520c1456d82ed064a3e1c4eb4363801e2cc41828adb05ea0cb61968aa8864b0c94582434384b6210219bc7a516090cce7e38bf503a9012602489da865b1f7c70d824d1edd0c9e00787ad1661001e0078b310b26165c578800714a10c960078b3106032e9458b42f9801e2cc43d587ad17520bb4182831115522a3452887a507a62c142be8b1685bf1e6c5994265965200045a6416782ce1f72130c241003508be1938c92845729c40008a7e80931f7c7b78e1b103a1d0402441ef833e0c641b983b5082e20d417c41e187860f1400d83f50d660e220e4c08b01ea006a0e3c3351be506e615a923c820f01a40834117832a036c08b41b5802e2cda09fc1c10ce9048640383fb064d025e04b813f024106be2f681af1af50206350853d010106ce21b85f0805300a4207418183de3952098c51f00ae23f208ac93d12a21ab4684824b041a118a075c3cb133d027e27584df0bc100c605380ad0061023e8f2847e80c7018c2c1809f011d02ce80d843b1c41027e3d48fe8811f3c0c89f406380c62c5c3d48b6d0f3a3fe2045c04b0646022c0358bd10876023c0f791310165023e1128265044d022e22185230949018e3d48001164a2db43ce91608093085c7b7400f836a030c3ef8063001e2a34045807c801f1f7c03e83330186018c007881b011e2cbc0248a710f2a2ca41a18b2b0372098455440638f2e030c0e387df013e03ac56d808f165e1e5459486fb12d2078403140eb811e2cbc3ca8b290df601245388f0d00c5022e196881b038e309c06780eb0262022a047c333009229c43cc8a8d011e2b6c1808795165207043c98b330186205c3a088050f9e0d141e58aa913fe22a45958bad06f5023e3c98b3301860454596808f084104563cc8a8d009229c40d98a51060e) (q (ReplayFast.packedGroup 6 0x68e006922e8307003450d4181801a293a0bbc00d223d05d60068ed882e700344e54171801a0d020aac00d14f505460068b3e827700344d2412b801a2b9a091c00d107d03e60068b5a81d7003455a40e3801a2d8205ec00d16cd02ee0068afc814b003459040a3801a2db204fc00d0ba101fe0068b1080fb003454c4073801a297202fc00d16a5017600686ca80b700345a4404f801a1b42019c46903aa0baa00ac0090e0e204400a874117de00cc13a40158012004c40e80d904fd004e40e81cc8023096c10740098672003400480070f9a3dbc0088b6700fa0ca41e7801300fe00540bc804e802700247b7807d00220ca41e780070f9a0d4c0bc817100262adc03f800d16ce0bb417d82f515d22a6c20b88210f4a43c2027c013156e0bec17a8ae906e62a6a00ac00d0012001c3e68f6f00222d9c03e8329079e0bb400a8ab705ca036c07282fe802b003400a8b66802700345b38c8105c9004600680091ede01f400980110dc609040fb825b00b500b637180750dc1005617d82f515d2309c54d40138012004c4068f6e80270034004807d1ede001c3e68f77156e2d9c1dd8ae905f600340394011801201f47b7801300220f2c7bb8015142600b200ac00d00123dbc03e80070f9a2d9c126801507fa04040fb81248023003400480070f9a2d9c03e8f6f156e004402e805f0036013c03f82f51536309c0be880c80ff00340048073800e1f3477b404f80be002400387cd009d017e004807d1a763dba02ec009000e1f3455b80111ede01fc02e81f7101901760068009000e1f3455b8b670f5a0bd454d87a521dd016e00387cd0501013e0098ab700223dbc016c00d100a0d0c4064013801a1c2c38486bf0012001c3e6801316ce01f47b7802d05a60f2c7bb839d009e02f44768124809f00345b383fd1b46312c782817302a2090405d81f506320bda016c00d0012001c3e68b67156e1afc03e8f6f1f5229f402d881f07760ddc15a813b04bd004e00480070f9a01f47b780eb156e267c008c00d00123dbc03e83bb000e1f3402d8b6680130004899804f026a004405f824300121ba44c88a0f1846130c1088bf707b100260009133009e004405f82430012177400986e6801300340009133009e04d40048011017e1f2402f8177003204bc039908f0db2006c2f08e2b052609b46e187ab07321e940954009809e00048998011017e04d409781fd005a0024039402d809e07f40009133026a094400c8011017e04bc2e9805d00e61bac36c85e1205614446e1840d06b609bc0dd806b0d3e1eac27689390aee00b445985590f4a02941648da080e748dc7f0806b003636c47154019801a44da009c00d02aa0004899804f026a094400880bf0ba607f43598d4d0f92370c13680c300be0a340c08aeb04560c3c68f40118022000400980c316d6017c3d587ad02561e948e840138f9200340009133009e2d9c0fe8019045a03e409a87ab0f5a004c1768069247614440398d0b24320ba46d082f51b2901765a587c904c900b60068001226e04ac6cc87c905790046000804f098a17840fe87c90186017c00890c68027003426280012266013c09a812f00d6004c2f087c12456027c277849716da10b412883b2802700340009133009e04bc0358577042a131400c81350bb611242768e2100260904374802d226e01cc685828700ba1f2415e8b130f4a15641a881a303ae0ff475a833504410176262806b089213b4710801304821ba4039800116d604ac02f87a520c9013e027800100ba09a43e480c3098a179c610862722660d641a982a70482048c359812b070e10b43708b2508a21ca44a08b56809f000402e82690f92030c26285e7184201cc4cb804e80bb0034000913300ba1c0c1a98357045208ec1f58b031f76028c00d8c2d16da038c15140a3830605fc2f492310145038e0068001226601741ab823b07d62c0c3e4817680bb038c3e481c90002038c3e480c300ba017c8e8405d8002017489983731b460df425e8175092e0cba071c00d00ba00048998b6705a22ba416f8311060a0bec52f8a9b156e0be407183ec85a30174000913306ea3fd425e8b97065e0b4415140e3801a0004899805d05f22d9c89880e305ff297c591858b05450be65cb920d09862fda16fc00d1ded017600680012266017425e84c30dbe1b641ac835720c208446d1801b0792468c0e487c9087d072600080b18f5a030a02ec5e9001a000489982df0a2201741978b031f7601cc1ac835304820e1c89b8063007a028c0e487c900be381457587af01620c4453042df84760d5c13786e684d3000489984c51842179c15182d104d248ea168c00d16ce2c0c7dd8b410b1e2c4a134c511047634e413783551f160a4c00941fd800244cc09785dd05a202fc10a81fd13361a0a0fec00122660b4405f85dd026a07f40098293239a13bc3598fc483fb0034000913305a202fc10a8b67026a09445b1872916961774097850f16aa00b44db842f09d601ac69c826904da1bac34e892f12622fe44a886af0f5a1d940ed82ed03fa088453e42d1801a17740009133026a04bc5b58b6704862e5c373872904a21bac27786b302aa2d8c0358fc5169609b47088b9503b628ac2828b55005a313c49e8d1d1262254c34e87ab0ec610bc2bb847909362bfa10ac135025e131400485f9239a01ac259801a81f3) (ReplayFast.packedGroup 6 0x643e887d50fa603e4106897b00b2066418080ae82c7005c17a80791b42005c17a80791e6e005c17a81fd12f601640cc816302fe0c040578a8282ff01e4748416380f23cca057c12f0452058c05782bd000d0576397805e81bb037409bc5b1046d04660438276821b0e340e34105859a0b7c132401781d606840fe8137033e046400b81f5021a20b491e82af0552264c08287aa821b04346ca4137802e0a145558d2101d504360758017050a04dc0fe8269156e2054075811903420bb40cf8417077604320a2c2a704c904de6908aaa825b20d44c2838d06f22624178852f229240c412282fc823300240fe8379021b2a7c3ed87d5021904162bb8275006e1a4207ac90b0369021e3e8800c801716c411b80dd009604b4005801b055e2f44234806b09ca128a01fc1370d8e0ad40a2401781d60684075801715560c8463e827e80531f5c006401783ea012c07581fd05da067c2e0803f0052046400b852b0416021c55c882101ea105c157815d1fea0e5a043c7f503ea07f4075802905da00fc00b852b04163652014c1a1007e005c0fa81fd0b820bb4043802904ed021e0d081fd020a096c74440298b82067c01482af1a2620b44c986968053106c4168d12802f170417681f5009607f40cf8119192205fc7148087043a300c24e801704ee192401b8d1314560aa4416905f005108760fa81fd05da14ac292801b043a0aa413b8a2b0053089c10f826b1a2620b401440178b82012c12e84a3093a057c2a986c1002e327a043c1f50096170417681fd033e32440bf8e2908d215ac00d8a2b043a0aa413b82270912344c4168694807f06840fa81fd010e472401f8395026d0ade097800685230afc1848050851f3fcc1a9428385a60992133c33f0752409434841718a621e343c382670d8e0ada081c8290a6240c40b883a30f1a0a440814171905214c481882ab0506040e29888290f3e0bac171817102060a3a0bcc17905d505260a4829a844714a411142f385e601ca168c42b1d7d09b63ec820c84bf1f5c07c40018002030a0f0c1dd0625069e18081e081d3398c2b781a701d105ce07c815b02e5061e1da83511dea30bc20a8ddd030d078617c806a83bf20ac8d441dd85ee0b0400d419b8432030a0b9c7d10185056e00080f8821f117c2198d0480f301f43d68009021e01e403e81fd03ba097a001c81100060cca019c0330ae101e603c8ef102e6043c0ce800880f301e4126810f80022a52043c1a103da07d203cc087104236f403c408780fa021c0d08ed6810f0f0c12d8bc11042067c04385290d2607840dc81f51dad021e5e083c304b6043c0cf80790b5a021a03cc0791dae2a2c03e810504b607d40d0882101ea2e94157839f1511043e29285c11d1104160fa882107860aa407a4079877601e454140f585da3e440d0408b8eca134c3b3402b950a08b40fe8e41061629240ef822d03fa39045708a8506162924087826d05da156c6458ad50d8e012c01f85c10a62129470f850f08ca387407a8453085e056c575831905a200ac0458615033500ae2ad802b15ae041468242d18ab60b4218cca490a621b1c2ad863b05a3451c2e0808b05a2066a136c4511f9a00fc1ea8ad8821f2a141858a491c8207f4116810f03bf086c56c410f821e322c56a410f950a0c2c5248e4103fa08b4176831904da043c56c8037067d043e2e0804b022e006c193842f021e11145d28ad6821f2b845728adf021e077c57583250fa60b7a0efcae115ca2b7c087825b03be1ca43a5832a821f142c19687d315d6043c004432d82c20b34647832b9de62b8a193c55b0a4a127428784650a0e38740efc32515d63ddc08781de864b156c3d587d300560b44132431986320c863ce8008863307f41168a85061629242288fcd228d0c5e2e0804b093a3be4295852501063fcc20342a38c660a8a016ca0f0059003e01a800e862b174c30e40078bce001a189c5e3000d02fe05f80068603183c00342ff8bba001a094c129000d04be0978006826b04d400342f98c1a001a17bc657000d0b9e323800685bf190c00342dd8c82001a169c603000d0b462ff8006859b130c00342c18ca6001a15ec4c5000d0a9e25e8006847f0eec11f82eb06420d62151c72f058106960d2827c82af06040ab422f878208ba045c5bb01150a3618f82dc82df05bc03f403180d20eba010c021006103ce41682cc804b009418b40d9877a03ca007c0d9001d0386070834e807320b401c42878b523cba03ac24300e9043e409810e811b0234052402b805604aa142d0fb01750a062a5805a84ff43b403f42779e4a030a13acb7301d50146028815484df1e7c004426d83fa3904542830b149207c402582ed202647441718285044e11cc13b400180021f5c00342698fbe0022116c25f060a2b741168d2115a909962f08006845b097c182830b149207f41168e4084bf0494542831114862a3c72081fd03f2348454342538bd2001a07ac0f5045b07e409240f58d8e03d402581170a6232a4414801b0a1e14343c38e5f08a61a34383898e84370cfc01b81f10435056e36380f5103a056a115c5750a023264236421b81be0c8c17342198fa203e210ac0e302a23b0c05d420f8faa0832006c00d067507f600691a283eb003412941d7801a0caa0eac00d08a9073600682188393003410d4005801a0012026c00d0099)))) (q (q (ReplayFast.packedGroup 6 0xa6413d814306ca022a02ac2cb0fa611d433481f300aa1fe41cd8dad01e224e44598e7701da33c43b280f5076103c60f988fb05a611d43348331026e014c09e851f12f601ac3b3852b054e13c414f842f076206ac350405583e61fdc2ae814101e203fc02a890517d204da0a0ce77182a050208cc2cb0fa624c460788ab066239dc09b82990e7e022c4a98d1d0d5a34342ae80ef05363a4c0f2408b8116046209bc20303e6073c0768cd6826306d4063c79d018d023e04787ae81c30b7c00d40b18262030c04cd25102622bac0618099016200ec18882fb14c2038455c41318f3e3f7c10c40998f3a066c04c812d88de2c5207ac3df130103c647d80f4809b1e6c02680f1018603143e987d5041a04b405fc2d301aa042416e831300620af41c0823b026a006c05f83510526465a096c715025901363ce80f100fe02ec052857b00b6013407180c3027619a43ef805f0e5e1f4c6308cdb127a1bfc37e8c0f0a8205242a240f181e22b543ce8d4915ad04b63e9810993260b7406a8313054e04bc03540ff81da03fa078c0f10f3a04246ae411982621d9a078c79d02322ea40788aa482331e7488941098f5635245d48a2f039a29ac10d8aa281eb03b428f82b90ed100be3ea802e81e31eac51781cd043629b206ec97b01e9035616e8282818b066c0628ae30f3e421a062c79f0fa2494205ec0c500e502de0b68bc7021102be25d86e0800f0a9c0038029805204d4128408f860a00aa020c64b0081021e3ed802e80d31f4c037406784a2266c7c184c104690176314862d164901163e980c2808315bc20f856c80772bac1878a7e80630b341324029825e00c44d180be800b00140b0803a800b02340fe80050f9a02f40548028807707f4002808d023202a40044031857a1b8200cc12d03d9003641583f722920f6c3f9837f2061001600280088017064c06e4005831607d4002804b011a00640fe82ed0016261400680310fe6205413b803b0fa601740bb80af00d6214411d8249042100ee0fe80190016261401887f3102a0462018c79d001607f40fa818b0032001404682ed006200ec13b4031930a00c40b0881503320c5201dc7d303fa07d4005830100d60abc3fa800d03160064002804b011a0bb40438177008a005e1248016801b02343ef8fd6801701040fe800d102a09dc04681f503160064002803102a2002c313862d04ca0a9c043400b811a01040fe800d102a09dc0c581f5000a012c00c82ed00161b043e98067007610e426f84950fa2017407c8e29046e05dc6da80d480cf20543e880f9054e3b7202ec1fd102a02340fa82ed080a10440228fa502ed00ee033804b0f3a00ec2028411008a3e9410740458412416201dc5b100960b5409b400b8f3600ec0fe800d102a09dc04680e300be1cbc034806703ea062c00c80050062012c17688250806102c208800b0f3a029405189410fa205dc22880f906a6370c82980be807707f40068815007501060fe800d102a057c13b400d801a0be4033808d02fe07f400c8be100771f4c13b400d8f3a07f400c87f306f201a403381f50316001402582ed001a137c06b831b0dce3d7c104890b044a087c24a84091bc1003600c800d09e202340fe87f306f2083406b87db054d00360fe81f5031600640028031095a148c3ce803b0326006c8e6808d03fa0064006403b800a07f40fa818b003200c4256808d05da00ec006c00d0fe60de4136403b8fe60de4034806700960c6c3738f5f0412242c1278224806320b40ce82f1052a14ac4c24017847634e410882ff08810016105827700121f7c04680bb01c601f409d8019031603c400b81f503f607f4176805f000a20b40a887d5041a0de43ce827f00623f94265814b01f2029441b803b0bda07741328313059a1d54016403b8b1a147439783dd00ba00ec7618925052e348c33b86270c5a06141328413059a0842018c58d011a01f409d8019031603c400b81f503f607f41ee85eb0fa203e401d89251a4618b418082f900d608ec0d68031050206ec6bb403b8e5e147402e82551d86163448188eb1a3a01047498d09015a00ec26b8431008a11fa02ec58d0e5e254c4ac89031a3a24a47498d230c7202da020c9030b1a150a01dc16d05410016046820b04ee00240fe800506f2083a002c20b04ee0234107808d01c602ec0fe81f503160064004819d02a214743f985eb041609dc02f872f0fbe0bb43ce879b1fca09fc02e80050996163407c821304220924104824312c6088401d82970082023c10a421381c602ec0a8851d082e10540c282970cee229c10a420b801200640c581fd05da205410583bb17c20de4442420b82c202340bf41e984822efa05bcd090d5e1ab40f480b6835b0abc1ba823b035906d60ae80e281eb03d4370419d905a48f43f982af1325057e3e982f881eb0a9c0354043806e010a046c08d002e0bd40ce879d153500fe01f8112811b07d400b82f50032062c0fe82ed04fe067454d8d49050a31f43d58ba5151e15dc046819f0426378407a815f00ce0a2a0d0c82d05a61fca0cec01705ea01e46a840198032062a086c2b5131220ac086418b802e0684179807c80b31f5c0ce80f8803300640b080590051058e2f685790ac6150c060818a80b3058c17681fd00320584004881512f601640ccc199082e0eec0bfc7db0419006613b816303fa) (q (ReplayFast.packedGroup 6 0x1e7c03c812b003e0c0c03982ed0f3a058402d802d02a2038c041807f0bda24c46078331009e3a4c2a08239004a1bac0b981a90fb608341e582e501b644c419480af0051007e3ce800702c21e7c03c802f0256016c016815101c6020c03f85ed00462264467890d1246254403d806d02a2038c0b085ed08b204ac19e805f011e04ec15c8085003e07440e7807310ba009c1708215008e07e40aa81c10409023e37e8437193a06ca042c33103860d946b3401f8bda063c055816b035e03ec12b81c1003d01ee0a881610bda116419e813b014a075c3ed8f55181a3df45c9820d00e6030428d83cb05ca0bac15c832303b605540e081fe8047001c3ce81610f3e01e4017812b00b600b40a880e3010601fc2f68c0f1156013c74985410472008c375817305860d6c1ae820d18963c1403d807506521b82041c05f00fe17b409d80eb000a02dc036808312460cf422c81f3008206fc09b8935036501061988c0b0081020e03f806d016e04ec4988c0f0fae069411c83311d2615041ae80ed004a008c45081e7046206c2036c0ad06ce09f2026c4351af2147414e8084805f00b43cf804c805b001c0b0802f000e00b40ad404183860d94331402d800e0584017802d0aee001c4098041005a001c0b0879d1ba615f47f8402f810e204c69d821704b62ec4194402d8f3e001c04780788057240c6348162803b051c00e4007800e01b40224029805a0a3a003c0c5005e00ac0618007017a083a003c02b0186083c01780c50e0e001c062802f0e0e00a4041828f20c230ea041c70700523fcc90080b0805700ac3ce9185005e031404180b9017b1c1c01480bd000f0be400340bd847a3fcc1a98357079208ec00d806b059a0c0415b40b181320c4c180806a810700ac3ce8083023602c42c78f0081631e740b7408380561e7c11687ae805f1e6c01581d50fa6020c0368177018a00ac091802f017a3fcc0588301056e1b643f940bd8e260a9c04c82c123f102c67f980c512f603c4035409985f20512041c06d00be016c058879d00fe038c0158151025604ec062812303aa028c05281d712821e7c22f846100fa30343ea82a3041a24cc19880991c2a02f44ba897712f2353c494885501060eb41d581368107038c02d879d00fe04ec09582a31a3a313c0ed8c691826030403e88b9059e03ac0a580bb0fa6039c03980cb05da05d417481550346012c166803101060c0409c40cb854631a460989031c8624cc1988d1d01ea06241b080cb07de1d8413140f5857207941f787670cda3a4a073c30d057502f6165873f026d02c603680e3005605740ea40998fa61f54106814f01ba0c041c1812f0fe63fb415b406d805609bc026c22d0f5900be0a780dd06020e0c09783130e060772015c04d018600bc015804d018602f4058404d81ce00ac414879d009a1c1c04c8b1501fe15dc2be806d164a2b4c3ed80f481ff02643bd40f585a60b7413387f280db00ac026870700da264c3f880f1847605ea036c70715ee15dc414879d00d9026601580ef009901b63f98ff3070614bc78386970d1a065401b825102e2446a026c0990f361f4c026404f8bea3912026c0e7005620a4169804d05ba0c4c19f91a50d2614bc06b82d310520384926404d81ae0b4c01580e710521e7407087f31fe60134078804f020d0136169882901c21fcc7f9852f009a01b416f8103003503c629791130d8e0e8c036878705560b7c3ab40e1809a0b4c4c487ef025e1c0c070831281cf00ac04680c301ce03be05e802e81cf02340cd40d199de2982063c7d310520b4c16e80d5062645ec757808b0aea16b460040bf800a1eb205ec7d30e0e20a41698007249901b63468693234e0c4a026c2d3026a0b9c189403b805e030a015c79b005601b4061402b8f5a00ec3cf802a80771eb402680b106220234029803b04362982046c7ad0f3e0232029c053005d022e16e856c81030b64060857080db00bc02680b100a71f4c029405583820202029c1090e2a02fa026c04d01861e74096404d805e02c402680c7027604ac071805b014a04c43cf807d00a625cc4ba8979126622e468e8d4f10aa017c3568c4f1a1a148422881db059e03ac02a807d00b604ac3ce82ed060605d4039815500960c5c041842f07261a7437586e680ab04ec0528d1d00be3434095807d1172148416780eb01c6313c0ed86ad08a224cc1988c69115a1e7403f84750cd2015473b813701160a5c14f815500da0c8c025831701ce087a036c0a5030202f202ac3ab0532050c3b286ff0115014e03e879d00fe016c071812b027602c4026805f00aa0bb4181818302ea01cc0aa85c10096045c02984f30c7a148423081a30036250c63d888d06bd014e02680b10fa60bb40c185c10096045c036817505a611d4334879d00a624f43568c4f08a2076c18b839305060adc16f897b23f1014e16587d3126222ac029406d85a609cc068873e80a70cc417782ed00da07cc09b889511f6014c1b380ad0a3e0b240dd81bd03d6313c68e89530ece0a5c1f1821f0ff207c4068c6270062006a02ac7d300be0b2c09d86690fbe015431e84cf0a4211847ba893d128634744a08931181e22ac44689530afe0cc42b380ef1cee073c14d887901a20d2405382c50a8e0f7c34d876480ab04ec02f84750cd21f7c08c88b7119e24f44a886ad189e343416780550756) (ReplayFast.packedGroup 6 0x20ac016810d00160034002802b00633e3c06b402b8ff6008a006c0050431002e005803e800b00b400d8043006a001c05480310ff6003401b87b10056001201bc043003600b43e9800d8062001c19a810d006a0ad44158017006e077404c898521a2071c20e8c89034e064c006806704a2037c11590f8805b006c0218035039200b40618a9d196e2982016c043006a006c0168031009a262438e800710561f4c0d380d7000e04bc22381e0809b001c15a86c710562c6c4c28113070a1fcc1448293021500c600382b50d8e20ac58d89850e0e044c62c8251192e39c464c402d808600d40168057018500b600d809f008601343e9802d000e20ac18e8031012607742b7856d1d5e09941298301090900b600d8007008620ac01681dd088e035a026c01b013e010c3e9803703ba15bc2b6802d01ca3abc1288f58806f1c1c0038745239a16f4156401b8086006c003819f021a0cd42d680f31dca0a2a00dc043000e00e401a801b00ae00da01ac035000d00de02680c28037014c021800700720ad44158059063a00dc02887d305a603541898eaf0aea036402f84850446006a02fc00706f2061a02cc0c70085014e0218007007202a4009805300af2a740688b0080ab001c38382b510560c7406c805104a2006c29490f880a3065c1df841a80871e7c021404f8fa6005c0bb40438086013c008804d00a6030a027c0110086066c026c1610082097a021c011000e010c02c81608097004410c40438022030c10c801d8f360074017c011018600bc0bb401d802201f400e815500b60704061815101c604ec00383dd0fbe00140758e750f3a01fc02f81e301ee313c49e8943128a24c44558929117e0cc409f82c717a60b6c056853d0a7e1fdc0c8401d8022030c3e98017041d00463cf801d000e205405f8011016a035a008c011000e007405f881500f20a44126827903dd0046003801d017e010c08080108087001c40a831d07820482020c1d3000d00ae7c7806e803b007401581531685008600383b51f49007601080d7003a023401580071f1e0492010c7d50041002e06f80430016301c067402180820234010802f0695010e2d88b7e808302341b7802f8fa6001c1da89671b5a3e941208075005d00c6003831d06f20ed44b38dc51f4a0d344288cbd048d00be09a812f003625ec03586e10a22026200bc00706f2005a010c02b1e0100760158d32802f005c0108837005e07740a38271003a053c06e402f80620c4c09a801a805b15b42b78eaf1802094a00ec00706f2019409782b701620b3400e4021802e001c3f1897b088e008415b82cd0035005e003830105f225ec035823b002d00ae3cd802b0f561e7458a857d164a001c2cb8a610b262c040cf8577105a00b41438043005e0bc44c987ed054a418420c402f800e067c017882d0d22021c16e402d80561eac3ce8b150b2e29842c98b0116be1f5c01680d6805702343d5800700561e740208091039a0a1c023c029017100ae3d5879d0aee023402087d3005501063d58007105a060418f80a1225e15f488b4037800e036401b4033a1ae0142017c007105a00a432480cd01fa1a42016c00706f2067c41682d3034204cc14a87230a4a08440444029800e20b41088dad1f4a264c014402b800e20b416980d505ba022c34684dd05a100a60108260804f0b4c08240258f3e008e00287b0803f007c0034021800e0de41dc87f306a6049c4bd401f85ce0264189828b025225ea003c79b000e1e7c0b0879d005a00bc00f802302a201fc2c680bb0af2164405181c90aee016c095807901c6008444c802503f2037c0aa817503820a7c0ff81db0065009649188cf00be05842f6813b00f203ac0028025031a02b41b38e7707e222c4429814d0a8e175408e84330ce61d843af8114804b010405b8951127a248c45b81610bda04ec0138259004a18ac39886730d5a1d9c1f284510101009e49e8923119e22dc2f6862f03120e9c667867305b21d7c3b0816901921ab408a8263084624bc44885d6804b17b409b8259040607cc10089371266073c076887b10a610dc26d85470952029c04a81588043054403f858d0176028c0e4812b00f224c401081f900aa0552010c05f00f224c419888ab181e01fc2c680bb0aee05842f6813b01d600143eb80b701f2009473b87db02aa08340258029124a249c49688b91a3a353c42a8027026e1cc412586ad1a1239b422e80210166151a013c8ab1cee23642f6862f074e009c66782d905ae03b43ae81690192079c10386ad0846175a014c16100f21f6c4558e77016e24c419888d90bda00a409b825909e618ac39886730466011c16280a704c61bf407688890055011e0c2807906b60f9c1f08dc30ece03a44a981f7117209041b68355018237ac088402b8cc60b140de8097004212ac2eb4029915639dc0b081650652009c3758a0f01d207a40fb402792621a7c34e82630562032408f809a804b07040e24023802a097a00fc02f000e007c00a815a803f00bc02d800702c200b40a8879d00fe17b4095879f00f21fd43ef80e30106023c00f82ed02ea0c0c0288073004623a44868923127a00940fc80bb0a3a013433b402582a217b422c833d00be023c09d80a503ae01c40878c0d0ce202ec0c2817302c600ac36a890512362fa4198805703b2079447b8e970fb6059a011c02f000e))) (q (ReplayFast.packedGroup 4 0x5e1e088050a22156c117803d0fb205f411f820c8027001c698881507822014288816102a200140aa8d2d0f3a0a3403f80730bda0c1c60b400b8022030c0178218800b1e6c3cf80230016001c00280170056004c01b8f268027001c01c80a90026006402b402b8016001400b8161003e0094069402380160014015805501ad001600b8007001600140118b25001e005406b40238016005c01680230062001c01a8037801e035a01ac02d0016005c0118f270063001c41580050f3a1e7c00a8707162a2a745a68b4316ae17b402e815712e200fc5804023805a005c0b0879f01862ae43ce8a9d03962c5200bc00b0046005c3e98025800e0de407081a0802f005c06b4019800e20ac00c402380460014031802d0049005e00580ef002d007e003870705a6068427c801f071a094406e40178fa6005c05c402d801600ac06b800b000e0c7415a882b005a09441df8775083500b602a8707000e0ad4415878d022616f47ac402b800e0c741bc83b5191100660cf80190371006e00d80068047001c005801b81520862005c011001603e400080110432002e0088005000e002c061816100820036024817e80171fd4008804f0fa6009c02340058f3e1e7400d8043006a001c415802d021a0014005800d01861fec01880230185003600d80070086) (q (ReplayFast.packedGroup 3 0x1c38381df0052264c3a1814e800b000c002802501ad00163e98003000e1f5c5af800f010d000e3cf8003000e00140b08815001601dc006400b82c2000c12f40058006001c00280a9003900160cd8003817e1e7c00380050006002c00a8f8f0f3a072401987b08017001c005882b002600541bc83b512ce008402f831f00c2371417587c5083206dc1598246802b035c009c0070016001400a8707002601a41bc83b512ce00846e180751eb2094469e81788027002c00a8005017a39d404e4003800e002c41580a901f2004c06180031a62005c05240138036002e3cd8011000a055402d800b0f3e01f40e0801302e5) (ReplayFast.packedGroup 1 0x240008005000e000c01380110052010401d400780060004002801100820112000c005002203e40258000800b0014001801f010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h115 h122 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z975 u52 52),Z3981,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3434,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4048,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2470⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨Z1386,Z4112,Z1386,Z1386⟩,(R u71 Z1991 71),Z2771⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2228,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3300,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z3997,Z999,Z999⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1184,Z4064,Z1184,Z1184⟩,Z1849,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1408,Z4129,Z1408,Z1408⟩,Z2034,Z2801⟩,⟨⟨Z786,Z3930,Z786,Z786⟩,Z1537,Z2250,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z141,Z3316,Z141,Z141⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,Z1725,Z2409⟩,⟨⟨Z474,Z3589,Z474,Z474⟩,⟨Z1283,Z4080,Z1283,Z1283⟩,Z1890,Z2689⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1427,Z4145,Z1427,Z1427⟩,(R (R Z2138 u41 41) u58 58),Z2834⟩,⟨⟨Z860,Z3949,Z860,Z860⟩,Z1567,Z2267,Z3096⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2430⟩,⟨⟨Z513,Z3627,Z513,Z513⟩,⟨Z1365,(R Z4096 u115 115),Z1365,Z1365⟩,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,(R (R Z2191 u41 41) u59 59),Z2875⟩,⟨⟨Z905,Z3965,Z905,Z905⟩,Z1590,(R (R Z2323 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z3985,Z981,Z981⟩,Z1627,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,Z2479⟩,⟨⟨Z563,Z3715,Z563,Z563⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u71 Z1999 71),Z2782⟩,⟨⟨Z749,Z3908,Z749,Z749⟩,Z1520,Z2232,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z4002,Z1003,Z1003⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z433,Z3563,Z433,Z433⟩,⟨Z1194,Z4068,Z1194,Z1194⟩,Z1857,(R u122 Z2582 122)⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,⟨Z1412,Z4133,Z1412,Z1412⟩,Z2045,Z2806⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1541,Z2254,Z3052⟩⟩,⟨⟨⟨Z164,Z3320,Z164,Z164⟩,⟨(R Z1054 u69 69),Z4019,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,Z2413⟩,⟨⟨Z486,Z3610,Z486,Z486⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4084 u115 115),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨(R u6 Z651 6),Z3808,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,(R Z2143 u58 58),Z2841⟩,⟨⟨Z876,Z3953,Z876,Z876⟩,Z1572,Z2271,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2435⟩,⟨⟨Z522,Z3653,Z522,Z522⟩,⟨(R Z1373 u123 123),Z4100,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2203,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z916,Z3969,Z916,Z916⟩,(R Z1609 u64 64),(R (R Z2328 u105 105) u125 125),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z3989,Z990,Z990⟩,Z1633,Z2366⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3479,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2484⟩,⟨⟨Z575,Z3721,Z575,Z575⟩,⟨Z1394,Z4120,Z1394,Z1394⟩,(R u71 Z2004 71),Z2786⟩,⟨⟨Z760,Z3914,Z760,Z760⟩,Z1529,Z2236,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4007,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1698,Z2387⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,(R Z1876 u5 5),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,Z2054,Z2812⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3941,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1552,Z2258,(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨Z190,Z3335,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2418⟩,⟨⟨Z495,Z3616,Z495,Z495⟩,⟨(R Z1316 u89 89),Z4088,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1920 6),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4154 u115 115),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u122 Z2160 122),(R Z2854 u115 115)⟩,⟨⟨Z892,Z3957,Z892,Z892⟩,Z1578,Z2275,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,(R Z1797 u115 115),(R Z2458 u64 64)⟩,⟨⟨Z527,Z3660,Z527,Z527⟩,⟨Z1377,Z4104,Z1377,Z1377⟩,Z1952,Z2756⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1505,(R (R Z2220 u105 105) u123 123),Z2890⟩,⟨⟨Z929,Z3973,Z929,Z929⟩,(R Z1613 u64 64),Z2334,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z3993,Z994,Z994⟩,Z1637,Z2371⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1172,Z4060,Z1172,Z1172⟩,Z1842,Z2541⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,⟨Z1404,Z4124,Z1404,Z1404⟩,Z2022,Z2791⟩,⟨⟨Z777,Z3922,Z777,Z777⟩,Z1533,Z2240,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3312,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1720,Z2392⟩,⟨⟨Z460,Z3575,Z460,Z460⟩,⟨Z1212,Z4076,Z1212,Z1212⟩,Z1883,Z2685⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1420,(R Z4141 u115 115),Z1420,Z1420⟩,Z2062,Z2817⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3945,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,Z2262,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),Z4027,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2422⟩,⟨⟨Z504,Z3620,Z504,Z504⟩,⟨(R (R Z1345 u25 25) u59 59),Z4092,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2729⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4158,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2165 u105 105),Z2859⟩,⟨⟨Z897,Z3961,Z897,Z897⟩,Z1585,Z2304,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4044,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1810,Z2462⟩,⟨⟨Z552,Z3674,Z552,Z552⟩,⟨Z1381,Z4108,Z1381,Z1381⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2224,Z2896⟩,⟨⟨(R Z950 u115 115),Z3977,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1617,Z2341,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3258 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u52 52),Z3982,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1622,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3436,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4049,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2471⟩,⟨⟨Z559,Z3710,Z559,Z559⟩,⟨Z1387,Z4113,Z1387,Z1387⟩,(R u71 Z1993 71),Z2777⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2229,Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,(R u1 Z1653 1),Z2380⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3519,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1190,Z4065,Z1190,Z1190⟩,Z1850,(R u122 Z2578 122)⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1409,Z4130,Z1409,Z1409⟩,Z2038,Z2802⟩,⟨⟨Z787,Z3932,Z787,Z787⟩,Z1538,Z2251,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z161,Z3317,Z161,Z161⟩,⟨Z1048,Z4016,Z1048,Z1048⟩,Z1730,Z2410⟩,⟨⟨Z478,Z3594,Z478,Z478⟩,⟨(R (R Z1291 u25 25) u58 58),Z4081,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1892,Z2690⟩,⟨⟨(R u6 Z647 6),Z3791,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,(R (R Z2140 u41 41) u58 58),Z2835⟩,⟨⟨Z863,Z3950,Z863,Z863⟩,Z1569,Z2268,Z3097⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,Z2432⟩,⟨⟨Z516,Z3629,Z516,Z516⟩,⟨(R (R Z1370 u89 89) u123 123),Z4097,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z682,Z3870,Z682,Z682⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R (R Z2193 u41 41) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z907,Z3966,Z907,Z907⟩,Z1592,(R (R Z2325 u105 105) u125 125),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z3986,Z984,Z984⟩,Z1628,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4053,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1832,Z2481⟩,⟨⟨Z567,Z3716,Z567,Z567⟩,⟨Z1391,(R Z4117 u115 115),Z1391,Z1391⟩,(R u71 Z2000 71),Z2783⟩,⟨⟨Z751,Z3910,Z751,Z751⟩,Z1522,Z2233,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R Z4004 u115 115),Z1004,Z1004⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z437,Z3564,Z437,Z437⟩,⟨Z1196,Z4069,Z1196,Z1196⟩,Z1863,Z2583⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,⟨Z1413,(R Z4134 u115 115),Z1413,Z1413⟩,Z2048,Z2807⟩,⟨⟨(R u1 Z795 1),Z3936,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2255,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z187,Z3321,Z187,Z187⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1743,Z2414⟩,⟨⟨Z487,Z3613,Z487,Z487⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1904 u69 69),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,Z2154,Z2846⟩,⟨⟨Z878,Z3954,Z878,Z878⟩,Z1573,Z2272,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,Z2437⟩,⟨⟨Z524,Z3654,Z524,Z524⟩,⟨(R (R Z1374 u89 89) u123 123),Z4101,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1496,Z4167,Z1496,Z1496⟩,Z2214,Z2886⟩,⟨⟨Z919,Z3970,Z919,Z919⟩,(R Z1610 u64 64),Z2329,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z3990,Z991,Z991⟩,Z1634,Z2367⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u71 Z1156 71),(R Z4057 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,Z2485⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,⟨Z1395,Z4121,Z1395,Z1395⟩,Z2005,Z2787⟩,⟨⟨Z771,Z3916,Z771,Z771⟩,Z1530,Z2237,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3309,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4008,Z1032,Z1032⟩,Z1701,Z2388⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨Z1204,Z4073,Z1204,Z1204⟩,Z1879,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨Z1417,Z4138,Z1417,Z1417⟩,Z2059,Z2813⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1558,Z2259,(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),Z4024,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2419⟩,⟨⟨Z496,Z3617,Z496,Z496⟩,⟨Z1322,Z4089,Z1322,Z1322⟩,(R u6 Z1921 6),(R Z2698 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4155 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2161,(R Z2855 u115 115)⟩,⟨⟨Z894,Z3958,Z894,Z894⟩,Z1579,Z2276,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,(R Z1798 u115 115),(R Z2459 u64 64)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨Z1378,Z4105,Z1378,Z1378⟩,Z1958,Z2757⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R Z2221 u123 123),Z2891⟩,⟨⟨Z935,Z3974,Z935,Z935⟩,Z1614,Z2335,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z3994,Z995,Z995⟩,Z1638,Z2376⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3510,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1176,Z4061,Z1176,Z1176⟩,Z1846,Z2560⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1405,Z4125,Z1405,Z1405⟩,Z2025,Z2793⟩,⟨⟨Z778,Z3924,Z778,Z778⟩,Z1534,Z2241,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3313,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,Z1721,Z2394⟩,⟨⟨Z463,Z3577,Z463,Z463⟩,⟨Z1213,Z4077,Z1213,Z1213⟩,Z1884,Z2686⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1421,Z4142,Z1421,Z1421⟩,Z2117,Z2819⟩,⟨⟨Z845,Z3946,Z845,Z845⟩,Z1564,Z2264,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),Z4028,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2424⟩,⟨⟨Z506,Z3621,Z506,Z506⟩,⟨(R (R Z1346 u25 25) u59 59),Z4093,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1926,Z2730⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1481,Z4159,Z1481,Z1481⟩,Z2170,Z2862⟩,⟨⟨Z898,Z3962,Z898,Z898⟩,Z1586,Z2306,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4045,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1820 u52 52),Z2464⟩,⟨⟨Z553,Z3689,Z553,Z553⟩,⟨Z1382,Z4109,Z1382,Z1382⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2225,Z2897⟩,⟨⟨Z951,Z3978,Z951,Z951⟩,Z1618,Z2342,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3259 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u52 52),Z3983,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1623,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4050,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2473⟩,⟨⟨Z560,Z3712,Z560,Z560⟩,⟨Z1388,Z4114,Z1388,Z1388⟩,(R u71 Z1994 71),Z2780⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1518,Z2230,Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z3999,Z1001,Z1001⟩,(R (R Z1661 u41 41) u49 49),Z2381⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨Z1191,Z4066,Z1191,Z1191⟩,Z1851,Z2579⟩,⟨⟨(R Z604 u5 5),Z3760,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1410,Z4131,Z1410,Z1410⟩,Z2042,Z2804⟩,⟨⟨Z789,Z3933,Z789,Z789⟩,Z1539,Z2252,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨Z162,Z3318,Z162,Z162⟩,⟨(R Z1051 u69 69),Z4017,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2411⟩,⟨⟨Z481,Z3598,Z481,Z481⟩,⟨(R (R Z1292 u25 25) u58 58),Z4082,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1895,Z2691⟩,⟨⟨(R u6 Z648 6),Z3792,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1449 u25 25),Z4148,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R Z2141 u41 41) u58 58),Z2836⟩,⟨⟨Z872,Z3951,Z872,Z872⟩,Z1570,Z2269,Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2433⟩,⟨⟨Z519,Z3644,Z519,Z519⟩,⟨(R (R Z1371 u89 89) u123 123),Z4098,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,⟨Z1492,Z4164,Z1492,Z1492⟩,(R (R Z2194 u41 41) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z911,(R Z3967 u115 115),Z911,Z911⟩,Z1595,(R Z2326 u125 125),(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3263 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z3987,Z986,Z986⟩,Z1629,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3456,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,Z2482⟩,⟨⟨Z570,Z3718,Z570,Z570⟩,⟨Z1392,Z4118,Z1392,Z1392⟩,(R u71 Z2002 71),Z2784⟩,⟨⟨Z755,Z3911,Z755,Z755⟩,Z1523,Z2234,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2385⟩,⟨⟨Z440,Z3566,Z440,Z440⟩,⟨Z1198,Z4070,Z1198,Z1198⟩,(R Z1874 u5 5),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z613,Z3764,Z613,Z613⟩,⟨Z1414,Z4135,Z1414,Z1414⟩,Z2049,Z2808⟩,⟨⟨(R u1 Z798 1),Z3937,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,Z2256,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,Z1744,Z2415⟩,⟨⟨Z490,Z3614,Z490,Z490⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,(R u6 Z1912 6),(R Z2695 u115 115)⟩,⟨⟨Z656,Z3823,Z656,Z656⟩,⟨Z1468,Z4152,Z1468,Z1468⟩,(R u122 Z2155 122),Z2847⟩,⟨⟨Z882,Z3955,Z882,Z882⟩,Z1575,Z2273,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u115 115),Z2450⟩,⟨⟨Z525,Z3656,Z525,Z525⟩,⟨Z1375,Z4102,Z1375,Z1375⟩,(R u70 Z1950 70),Z2754⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨⟨Z925,Z3971,Z925,Z925⟩,(R Z1611 u64 64),Z2330,(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z3991,Z992,Z992⟩,Z1635,Z2368⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,Z1839,Z2486⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,⟨Z1402,Z4122,Z1402,Z1402⟩,Z2011,Z2788⟩,⟨⟨Z772,Z3918,Z772,Z772⟩,Z1531,Z2238,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3310,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1707,Z2389⟩,⟨⟨Z454,Z3572,Z454,Z454⟩,⟨Z1207,Z4074,Z1207,Z1207⟩,Z1880,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨Z1418,Z4139,Z1418,Z1418⟩,Z2060,Z2814⟩,⟨⟨(R u65 Z824 65),Z3943,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,Z2260,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4025,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2420⟩,⟨⟨Z501,Z3618,Z501,Z501⟩,⟨Z1328,Z4090,Z1328,Z1328⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨(R u70 Z668 70),Z3829,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1478 u125 125),(R Z4156 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u122 Z2162 122),(R Z2857 u115 115)⟩,⟨⟨Z895,Z3959,Z895,Z895⟩,Z1581,(R u61 Z2292 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3403,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,(R Z2460 u64 64)⟩,⟨⟨Z550,Z3663,Z550,Z550⟩,⟨Z1379,Z4106,Z1379,Z1379⟩,(R u7 Z1965 7),Z2758⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R (R Z2222 u105 105) u123 123),Z2892⟩,⟨⟨(R Z947 u115 115),Z3975,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1615,Z2336,Z3211⟩⟩⟩,⟨⟨⟨⟨Z35,Z3298,Z35,Z35⟩,⟨Z996,Z3995,Z996,Z996⟩,Z1639,Z2377⟩,⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4062,Z1178,Z1178⟩,Z1847,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z587,Z3749,Z587,Z587⟩,⟨Z1406,Z4127,Z1406,Z1406⟩,Z2028,Z2794⟩,⟨⟨Z781,Z3926,Z781,Z781⟩,Z1535,Z2242,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3314,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,Z1722,Z2399⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,⟨Z1214,Z4078,Z1214,Z1214⟩,Z1886,Z2687⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,⟨Z1422,Z4143,Z1422,Z1422⟩,Z2132,Z2823⟩,⟨⟨Z854,Z3947,Z854,Z854⟩,Z1565,Z2265,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1758,Z2425⟩,⟨⟨Z507,Z3623,Z507,Z507⟩,⟨(R Z1347 u59 59),Z4094,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2736⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1482,Z4160,Z1482,Z1482⟩,Z2175,Z2863⟩,⟨⟨Z902,Z3963,Z902,Z902⟩,Z1587,Z2311,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1823 u52 52),Z2467⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,⟨Z1384,Z4110,Z1384,Z1384⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2226,Z2899⟩,⟨⟨Z956,Z3979,Z956,Z956⟩,Z1619,Z2353,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3260 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,Z3984,Z978,Z978⟩,Z1626,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4051,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,Z2477⟩,⟨⟨Z562,Z3713,Z562,Z562⟩,⟨Z1389,Z4115,Z1389,Z1389⟩,(R u71 Z1997 71),Z2781⟩,⟨⟨Z746,Z3907,Z746,Z746⟩,Z1519,Z2231,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z4000,Z1002,Z1002⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,⟨Z1193,Z4067,Z1193,Z1193⟩,Z1852,(R u122 Z2581 122)⟩,⟨⟨Z609,Z3761,Z609,Z609⟩,⟨Z1411,Z4132,Z1411,Z1411⟩,Z2043,Z2805⟩,⟨⟨Z790,Z3934,Z790,Z790⟩,Z1540,Z2253,(R u122 Z2998 122)⟩⟩,⟨⟨⟨Z163,Z3319,Z163,Z163⟩,⟨(R Z1053 u69 69),Z4018,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,Z2412⟩,⟨⟨Z484,Z3602,Z484,Z484⟩,⟨(R (R Z1293 u25 25) u58 58),Z4083,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1900 u69 69),Z2692⟩,⟨⟨(R u6 Z650 6),Z3803,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,(R (R Z2142 u41 41) u58 58),Z2840⟩,⟨⟨Z873,Z3952,Z873,Z873⟩,Z1571,Z2270,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2434⟩,⟨⟨Z521,Z3652,Z521,Z521⟩,⟨(R (R Z1372 u89 89) u123 123),Z4099,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3875,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1493,Z4165,Z1493,Z1493⟩,(R (R Z2196 u41 41) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z913,(R Z3968 u115 115),Z913,Z913⟩,Z1601,(R (R Z2327 u105 105) u125 125),(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z3988,Z987,Z987⟩,Z1632,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,Z2483⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,⟨Z1393,Z4119,Z1393,Z1393⟩,(R u71 Z2003 71),Z2785⟩,⟨⟨Z758,Z3912,Z758,Z758⟩,Z1528,Z2235,Z2910⟩⟩,⟨⟨⟨Z88,Z3307,Z88,Z88⟩,⟨(R Z1027 u5 5),Z4006,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2386⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨Z1200,(R Z4071 u115 115),Z1200,Z1200⟩,(R Z1875 u5 5),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,⟨Z1415,Z4136,Z1415,Z1415⟩,Z2051,Z2811⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,Z2257,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z189,Z3333,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1745,Z2416⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,⟨(R u122 Z1315 122),Z4087,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1918 6),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1475 u89 89),(R Z4153 u115 115),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u122 Z2157 122),(R Z2853 u115 115)⟩,⟨⟨Z884,Z3956,Z884,Z884⟩,Z1576,Z2274,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u115 115),(R Z2456 u64 64)⟩,⟨⟨Z526,Z3658,Z526,Z526⟩,⟨Z1376,Z4103,Z1376,Z1376⟩,(R u70 Z1951 70),Z2755⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R (R Z2219 u105 105) u123 123),Z2889⟩,⟨⟨Z926,Z3972,Z926,Z926⟩,(R Z1612 u64 64),Z2332,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z3992,Z993,Z993⟩,Z1636,Z2369⟩,⟨⟨(R u1 Z373 1),Z3508,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1841,Z2487⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,⟨Z1403,Z4123,Z1403,Z1403⟩,Z2019,Z2790⟩,⟨⟨Z775,Z3920,Z775,Z775⟩,Z1532,Z2239,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3311,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1710,Z2390⟩,⟨⟨Z459,Z3574,Z459,Z459⟩,⟨Z1210,Z4075,Z1210,Z1210⟩,Z1881,Z2684⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,⟨Z1419,Z4140,Z1419,Z1419⟩,Z2061,Z2815⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,Z2261,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),(R Z4026 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2421⟩,⟨⟨Z503,Z3619,Z503,Z503⟩,⟨(R (R Z1344 u25 25) u59 59),Z4091,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1924 6),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4157 u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u122 Z2163 122),(R Z2858 u115 115)⟩,⟨⟨Z896,Z3960,Z896,Z896⟩,Z1584,(R Z2298 u41 41),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3410,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R Z2461 u64 64)⟩,⟨⟨Z551,Z3670,Z551,Z551⟩,⟨Z1380,(R Z4107 u115 115),Z1380,Z1380⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2223,Z2893⟩,⟨⟨(R Z949 u115 115),Z3976,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1616,Z2340,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3299,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z3996,Z998,Z998⟩,Z1640,Z2378⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z4063,Z1181,Z1181⟩,Z1848,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z593,Z3756,Z593,Z593⟩,⟨Z1407,Z4128,Z1407,Z1407⟩,Z2033,Z2800⟩,⟨⟨Z784,(R Z3928 u115 115),Z784,Z784⟩,Z1536,Z2243,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3315,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,Z1724,Z2401⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨Z1269,Z4079,Z1269,Z1269⟩,Z1889,Z2688⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1423,Z4144,Z1423,Z1423⟩,Z2135,Z2824⟩,⟨⟨Z856,Z3948,Z856,Z856⟩,Z1566,Z2266,Z3095⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2427⟩,⟨⟨Z510,Z3625,Z510,Z510⟩,⟨Z1354,Z4095,Z1354,Z1354⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1485,Z4161,Z1485,Z1485⟩,Z2188,Z2869⟩,⟨⟨Z903,Z3964,Z903,Z903⟩,Z1589,Z2317,Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1825 u52 52),Z2469⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,⟨Z1385,Z4111,Z1385,Z1385⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2227,Z2900⟩,⟨⟨(R Z973 u52 52),Z3980,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,Z2356,Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
