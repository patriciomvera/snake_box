import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9372026984762366017710) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588483047582) (lf 136904298930377)) (node (node (lf 401425) (lf 1153058410180968664) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 7896026205551422750854) (lf 3227925) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 136349643374616) (lf 12282405043) (lf 12282405043)) (lf 7449731143) (lf 9003074085041039229092)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 123159530176596) (lf 106115288719541) (lf 106115288719541)) (lf 134704470204565) (lf 136905372803273))) (node (node (node (lf 172037) (lf 13577312605488242360368) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 17248559265) (lf 122610245066955)) (node (node (lf 12013756563) (lf 140203706269886) (lf 12013756563) (lf 12013756563)) (node (lf 1417387) (lf 16107044871) (lf 1417387) (lf 1417387)) (lf 48933703852103) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3391779) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (lf 53331750412361) (lf 131407277777063)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184553) (lf 15302606948) (lf 136902151184553) (lf 136902151184553)) (lf 122610110881991) (lf 131407411962027))) (node (node (node (lf 1122313) (lf 9445818464107209818288) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 13422362629) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1613893) (lf 6241820701)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 13422960712) (lf 11879702695) (lf 11879702695)) (lf 128106595147913) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 117659958689846) (lf 105015777091763) (lf 105015777091763)) (lf 1080987069898670224) (lf 66528037642343)) (node (node (lf 8265006124671490523280) (lf 3375457) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819194011) (lf 17047519332) (lf 12819194011) (lf 12819194011)) (lf 53332287348809) (lf 13429734148748914294828))) (node (node (node (lf 94568470151300) (lf 1117027413064843444) (lf 94568470151300) (lf 94568470151300)) (node (lf 101716168335525) (lf 16107044869) (lf 101716168335525) (lf 101716168335525)) (lf 954873085387358340) (lf 140202833862875)) (node (node (lf 47832446984211) (lf 3326217) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 1603338648727093284)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 15705047104) (lf 35737953558569) (lf 35737953558569)) (lf 1531274456747122756) (lf 132506789404901)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (lf 12953575607) (lf 123709622509781) (lf 140203907735787)))) (node (node (node (node (lf 1204357) (lf 9372022478413690945710) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 3506553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047669792) (lf 9150593986187843240136)) (node (node (lf 1450129) (lf 1153058409375531192) (lf 1450129) (lf 1450129)) (node (lf 11745452195) (lf 14227767303) (lf 11745452195) (lf 11745452195)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 18143619768329) (lf 3227927) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499315) (lf 105564391079976) (lf 1499315) (lf 1499315)) (lf 14027448519) (lf 9003074085041038983332)) (node (node (lf 10671579287) (lf 3457353) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (lf 9002984002601856041108) (lf 9150666052579048063176))) (node (node (node (lf 1220741) (lf 141303419363561) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 1089553) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 999920078253867210)) (node (node (lf 46730922074131) (lf 141304358904033) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 2080903) (lf 15906250925) (lf 15906250925)) (lf 99135164195684672269221896) (lf 123709890961617)) (node (node (lf 88520954912905) (lf 3309861) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622741) (lf 117659824472116) (lf 12416622741) (lf 12416622741)) (lf 62127843418185) (lf 131407143297191)) (node (node (lf 87046200935750735069642768) (lf 3359063) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433594024) (lf 16644784248) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 118211661586583) (lf 1071986469458690218))) (node (node (node (lf 79791760605864921497911300) (lf 2007251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 14362001413) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 117110136348821) (lf 3260675) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 14362484822) (lf 12819226795) (lf 12819226795)) (lf 128106595131529) (lf 15369789603)) (node (node (lf 10537361555) (lf 3473717) (lf 10537361555) (lf 10537361555)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (lf 14295916739) (lf 66527500754985)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (node (lf 1581229) (lf 17047535718) (lf 1581229) (lf 1581229)) (lf 48934106505241) (lf 132507057823917))) (node (node (node (lf 1433745) (lf 206716306915384) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 2080773) (lf 128104984289447) (lf 128104984289447)) (lf 1026937276696404100) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 98966247473176) (lf 97318524526761) (lf 97318524526761)) (lf 7315497035) (lf 128108474425541)) (node (node (lf 1319069) (lf 3440961) (lf 1319069) (lf 1319069)) (node (lf 66524279136297) (lf 116561655005256) (lf 66524279136297) (lf 66524279136297)) (lf 12544200349672429617172) (lf 136905372803303)) (node (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 123709622509769) (lf 132507192058063)))) (node (node (node (node (lf 1335431) (lf 62129856946225) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 3375485) (lf 25841275035683) (lf 25841275035683)) (lf 12953575609) (lf 9150593986187843141784)) (node (node (lf 1234000593027235859) (lf 141304358887647) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1053937981860438178) (lf 1785863) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 12986944728738600517712)) (node (node (lf 84628054252200188107210772) (lf 3424537) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466515) (lf 14631108648) (lf 1466515) (lf 1466515)) (lf 14966972619) (lf 1612349146718330950)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297257) (lf 123159664394326) (lf 136901614297257) (lf 136901614297257)) (lf 52232641372183) (lf 9150666052579047833768))) (node (node (node (lf 73735) (lf 132507057856721) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 11274616837) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 999919527894007962)) (node (node (lf 46731190542357) (lf 141303956250817) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 99135754527527676485861384) (lf 141302345474209)) (node (node (lf 101715631349897) (lf 3375401) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772698647) (lf 126455917625396) (lf 31339772698647) (lf 31339772698647)) (lf 101553901283135817486237712) (lf 1044962122311188646)) (node (node (lf 123705863954585) (lf 3490135) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564851) (lf 15705309280) (lf 1564851) (lf 1564851)) (lf 972895731106496662) (lf 1941613))) (node (node (node (lf 7379454313395251101828) (lf 1728691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 15033171973) (lf 57727649128487) (lf 57727649128487)) (lf 55531042054213) (lf 123160135106716)) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 15033573472) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 15772442819)) (node (node (lf 14698143899) (lf 3408183) (lf 14698143899) (lf 14698143899)) (node (lf 828762948696850582) (lf 17047142454) (lf 828762948696850582) (lf 828762948696850582)) (lf 14430134419) (lf 62129454227497)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (node (lf 12953493677) (lf 136355548954736) (lf 12953493677) (lf 12953493677)) (lf 53332287332377) (lf 131957302001836))) (node (node (node (lf 1695879) (lf 141303956283609) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 1187975) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3211535) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 116558433779736) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 1810589) (lf 3547567) (lf 1810589) (lf 1810589)) (node (lf 66524816023605) (lf 125357748158536) (lf 66524816023605) (lf 66524816023605)) (lf 134705007239381) (lf 136904835915945)) (node (node (lf 88255274378863047984037892) (lf 3408241) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 119311441666201) (lf 140203773485287)))) (node (node (node (node (lf 1597603) (lf 62129454063665) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 122610379350171)) (node (node (lf 14161191059) (lf 140754603065566) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 84122774184073) (lf 3162395) (lf 84122774184073) (lf 84122774184073)) (node (lf 169328549208084) (lf 15704850472) (lf 169328549208084) (lf 169328549208084)) (lf 16040845519) (lf 1612349146650951718)) (node (node (lf 35736342749209) (lf 3244369) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 131955757547606) (lf 101716973658265) (lf 101716973658265)) (lf 12617996333166656798742) (lf 131407546245291))) (node (node (node (lf 1122439) (lf 141303419314353) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 12214255621) (lf 127005875298467) (lf 127005875298467)) (lf 15235342531) (lf 53332555767837)) (node (node (lf 83418980732527781374738436) (lf 1157564758855778496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 12215001142) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3506473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103861782) (lf 17047126068) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 132506252353743) (lf 62129454243941)) (node (node (lf 7084274890716363292816) (lf 3162463) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1466523) (lf 126459138850916) (lf 1466523) (lf 1466523)) (lf 53332287348821) (lf 7584194637))) (node (node (node (lf 1417361) (lf 16712114357) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 15435874309) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117111478853827) (lf 1576312652513787934)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 1916945) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443753096) (lf 59930430971941)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 14631305280) (lf 35737953558581) (lf 35737953558581)) (lf 1744981) (lf 66528037642313)) (node (node (lf 15235113123) (lf 3539301) (lf 15235113123) (lf 15235113123)) (lf 35738356211759) (lf 66526963769417) (lf 1648379043718676526))) (node (node (node (lf 927837191354318982) (lf 141303956185305) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 11275395112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 6715326495144419672198) (lf 3326223) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 125354526933016) (lf 132504104607913) (lf 132504104607913)) (lf 5436465223) (lf 128108474179749)) (node (node (lf 6375612447) (lf 3195205) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 134704738771093) (lf 132506789388457)) (node (node (lf 99517413499043) (lf 3506545) (lf 99517413499043) (lf 99517413499043)) (lf 17114325167) (lf 123709622493337) (lf 140203773485231))))) (node (node (node (node (node (lf 548883) (lf 8855513644349823500462) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 3424633) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 123709622395033)) (node (node (lf 663569) (lf 1153058410180968632) (lf 663569) (lf 663569)) (node (lf 11611234467) (lf 12885426183) (lf 11611234467) (lf 11611234467)) (lf 118211393167559) (lf 1843297)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 17046896664) (lf 1482931) (lf 1482931)) (lf 7449862223) (lf 8707908163813707907236)) (node (node (lf 10805829783) (lf 3375433) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 125358553464916) (lf 101717107974313) (lf 101717107974313)) (lf 9003002018649834406084) (lf 136905372803241))) (node (node (node (lf 303109) (lf 13577312604388730732592) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197630113) (lf 122610245066907)) (node (node (lf 7748434236364146507923) (lf 141304358969585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 16107233392) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3178789) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170901) (lf 105565196386356) (lf 12148170901) (lf 12148170901)) (lf 62127843434569) (lf 128108608413863)) (node (node (lf 53330676293661) (lf 3473749) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184537) (lf 15436824678) (lf 136902151184537) (lf 136902151184537)) (lf 122610110881943) (lf 131407411765419))) (node (node (node (lf 40134926082057) (lf 9445818464106941382832) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 13422862408) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 46734143692867) (lf 12839366271999003951132)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 14227767313) (lf 12819243183) (lf 12819243183)) (lf 119311039013061) (lf 15504023779)) (node (node (lf 155033153011739) (lf 3375413) (lf 155033153011739) (lf 155033153011739)) (node (lf 101717107957927) (lf 14631223350) (lf 101717107957927) (lf 101717107957927)) (lf 1080987069898621072) (lf 62129454243913)) (node (node (lf 1335331) (lf 3408225) (lf 1335331) (lf 1335331)) (node (lf 12013887643) (lf 15705358438) (lf 12013887643) (lf 12013887643)) (lf 66526963769431) (lf 132507057873125))) (node (node (node (lf 647215) (lf 2039929) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 16107217008) (lf 128104447402149) (lf 128104447402149)) (lf 1026930679425286276) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3178765) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 2080785) (lf 62126769446953) (lf 62126769446953)) (lf 129207314768067) (lf 1603340847750348836)) (node (node (lf 1286299) (lf 3350935) (lf 1286299) (lf 1286299)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 1531274456747122708) (lf 136904835916005)) (node (node (lf 55528357404707) (lf 3506535) (lf 55528357404707) (lf 55528357404707)) (lf 12953575599) (lf 119311441764553) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 1974385) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 3539321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047604256) (lf 8265118743802991411352)) (node (node (lf 1712273) (lf 9445854496202495295672) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 14228185172) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 53332555800657)) (node (node (lf 31338296188951) (lf 3277079) (lf 31338296188951) (lf 31338296188951)) (node (lf 12282388643) (lf 109962437656616) (lf 12282388643) (lf 12282388643)) (lf 14966989007) (lf 1892455)) (node (node (lf 12819095707) (lf 3490121) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 9003002017000365523092) (lf 9150666052579048063144))) (node (node (node (lf 1351813) (lf 132507192074449) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 1187973) (lf 100616656707747) (lf 100616656707747)) (lf 1450199766641705027) (lf 999920078253867162)) (node (node (lf 29139004465171) (lf 141304358904001) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417381) (lf 10200743953) (lf 1417381) (lf 1417381)) (lf 99135754491495030974873608) (lf 141302345474265)) (node (node (lf 101715094446217) (lf 3162407) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148056213) (lf 14631206964) (lf 12148056213) (lf 12148056213)) (lf 62128917192781) (lf 1071984270166999238)) (node (node (lf 88521357631641) (lf 3408215) (lf 88521357631641) (lf 88521357631641)) (node (lf 9150449853405433594008) (lf 2080986) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 122609976533143) (lf 1071986469458493610))) (node (node (node (lf 110512261243017) (lf 2007219) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 14362386518) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 123709890928797)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 1785873) (lf 16040452267) (lf 16040452267)) (lf 128107668971721) (lf 15772475619)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 15704965174) (lf 105015642742935) (lf 105015642742935)) (lf 14295916691) (lf 57731273269289)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (node (lf 1581213) (lf 16108044400) (lf 1581213) (lf 1581213)) (lf 66526426882073) (lf 131957302051044))) (node (node (node (lf 1695889) (lf 1693419987324829752) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 2080901) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 140202833862863)) (node (node (lf 100615582834835) (lf 3293453) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 100065759117336) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 130307497681093)) (node (node (lf 14832378013) (lf 3473729) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 117661166649416) (lf 66524279136281) (lf 66524279136281)) (lf 121510599237843) (lf 132506789404873)) (node (node (lf 55528894308389) (lf 3309935) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 136904298930391) (lf 132507192058031)))) (node (node (node (node (lf 1597575) (lf 62129856716849) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 3391869) (lf 30239321546787) (lf 30239321546787)) (lf 12953575601) (lf 9150593986187708924056)) (node (node (lf 10134659219) (lf 141304358887615) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 1785991) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 12986944728738600517664)) (node (node (lf 84628054252196339615170568) (lf 3473689) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 1612349146718330918)) (node (node (lf 14966841503) (lf 3440975) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297241) (lf 125358687682646) (lf 136901614297241) (lf 136901614297241)) (lf 1540282755513507910) (lf 9150666052578913616040))) (node (node (node (lf 188423) (lf 141303419347121) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 11275378728) (lf 127005875314855) (lf 127005875314855)) (lf 15235326147) (lf 1810525)) (node (node (lf 46732801155093) (lf 141303956119745) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 119309428072601) (lf 3408169) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638307581975) (lf 15704948788) (lf 34638307581975) (lf 34638307581975)) (lf 101553901350691461298487312) (lf 1071984270166769830)) (node (node (lf 123708011454623) (lf 3539287) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564843) (lf 131956428636256) (lf 1564843) (lf 1564843)) (lf 999917878962077846) (lf 7584194661))) (node (node (node (lf 630801) (lf 134155586912434) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 15033475168) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 1826911)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 15772442787)) (node (node (lf 14698111123) (lf 3424567) (lf 14698111123) (lf 14698111123)) (node (lf 855785096552431766) (lf 109964048269376) (lf 855785096552431766) (lf 855785096552431766)) (lf 14698569923) (lf 66527500738633)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (node (lf 12953493661) (lf 17047617648) (lf 12953493661) (lf 12953493661)) (lf 66526426865737) (lf 1957999))) (node (node (node (lf 1433759) (lf 141303956283577) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 10200743943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 3244303) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 117657945423896) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 1302559) (lf 3359043) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 126457259802696) (lf 31339638497305) (lf 31339638497305)) (lf 121510599237781) (lf 128108608430249)) (node (node (lf 95119098552483) (lf 3441009) (lf 95119098552483) (lf 95119098552483)) (lf 12819292335) (lf 136903762043033) (lf 131407411994831)))) (node (node (node (node (lf 873787397950718084) (lf 13577312605488510992464) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3506557) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744825) (lf 121510733439179)) (node (node (lf 10403111059) (lf 140754603065534) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 141302345490653)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387139475112755220) (lf 131952670539816) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8781650092566125297862) (lf 131407277777123)) (node (node (lf 53328528793625) (lf 3342673) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (lf 122610110882003) (lf 130307900334283))) (node (node (node (lf 1237127) (lf 9445818464107210014928) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 14161633475) (lf 6510321741)) (node (node (lf 99516071190675) (lf 1157564758318907584) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 12885426193) (lf 7449468967) (lf 7449468967)) (lf 114912455614601) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3522857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396146674501730326) (lf 105565330604086) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132506252353737) (lf 66527500755045)) (node (node (lf 8264866511433774596240) (lf 3277151) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1400987) (lf 15705342052) (lf 1400987) (lf 1400987)) (lf 48934106603593) (lf 7584194605))) (node (node (node (lf 1286277) (lf 16443547861) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 15436128358) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907571876035) (lf 1576312102153994270)) (node (node (lf 47830836387863) (lf 3178761) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 1917073) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 59930162274341)) (node (node (lf 6241394717) (lf 3211583) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (lf 51133264076869) (lf 66528037642281)) (node (node (lf 8338730055520019054755) (lf 3359079) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356211743) (lf 53332287234073) (lf 1648379043718479918))) (node (node (node (lf 1187857) (lf 141303956185273) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 12080021511) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 7895918115861830975622) (lf 3424531) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 126454038577176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 17047289928) (lf 66524816023593) (lf 66524816023593)) (lf 134705007206597) (lf 136904835899593)) (node (node (lf 125905692565667) (lf 3539313) (lf 125905692565667) (lf 125905692565667)) (lf 17114325151) (lf 136903762026697) (lf 140203773452495))))) (node (node (node (node (node (lf 548899) (lf 9372026984762365821102) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (lf 35738356162593) (lf 136904298930329)) (node (node (lf 1187977) (lf 1153058410180837560) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 12886007872) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3162391) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 98967321215016) (lf 12148170915) (lf 12148170915)) (lf 100949364644900102929465414) (lf 9003056068993060733092)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 126458065109076) (lf 101717107974297) (lf 101717107974297)) (lf 8117540287063797563540) (lf 132506789159081))) (node (node (node (lf 565253) (lf 132507192107241) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 122610245001371)) (node (node (lf 1220629) (lf 141304358969569) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 57729796874249) (lf 123710025113761)) (node (node (lf 119307280507017) (lf 3195173) (lf 119307280507017) (lf 119307280507017)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (lf 62128917192783) (lf 131407143526599)) (node (node (lf 53330676293657) (lf 3490133) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614182553) (lf 1917146) (lf 136901614182553) (lf 136901614182553)) (lf 122609976631495) (lf 129207851638955))) (node (node (node (lf 79790579942186610048679940) (lf 9445818463007429755056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 14227767301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715075) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 14228267092) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 15772459235)) (node (node (lf 10671595675) (lf 3391797) (lf 10671595675) (lf 10671595675)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (lf 14430150867) (lf 62129454243881)) (node (node (lf 2617548835) (lf 3440993) (lf 2617548835) (lf 2617548835)) (node (lf 104465551409306) (lf 131956831289446) (lf 104465551409306) (lf 104465551409306)) (lf 53332287348761) (lf 132507057873069))) (node (node (node (lf 9961593105864873607174) (lf 206716307046488) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 16643981317) (lf 101716705222823) (lf 101716705222823)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3195149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91880723694654925561987088) (lf 2080913) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119860593516738) (lf 13134568226422339960868)) (node (node (lf 14832345243) (lf 3375425) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 1531272257522401300) (lf 128108608659657)) (node (node (lf 55528894275619) (lf 3539303) (lf 55528894275619) (lf 55528894275619)) (lf 12953575583) (lf 136903762043093) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 62129856946281) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238511067168) (lf 9150593986187843240088)) (node (node (lf 1204243) (lf 893021) (lf 1204243) (lf 1204243)) (node (lf 15772016811) (lf 14362001415) (lf 15772016811) (lf 15772016811)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 48932092846103) (lf 3375385) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282388627) (lf 116559507521576) (lf 12282388627) (lf 12282388627)) (lf 16040730831) (lf 57731273252903)) (node (node (lf 14966579355) (lf 3539273) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184567) (lf 17047388244) (lf 136902151184567) (lf 136902151184567)) (lf 9003002018649834291348) (lf 8855486620552901755048))) (node (node (node (lf 1613957) (lf 141303419363537) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 10200743941) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 46732801122323) (lf 141304358772929) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 99135754527523827993837576) (lf 123709890961569)) (node (node (lf 119307280490633) (lf 3211559) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62128917192777) (lf 1071984270166999206)) (node (node (lf 123705863954589) (lf 3424599) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150449853405433495704) (lf 125359358771296) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 999917878962176198) (lf 1062978719843958954))) (node (node (node (lf 6198790635083801870468) (lf 1859795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 1785861) (lf 57727112241189) (lf 57727112241189)) (lf 46734412161093) (lf 123160135155868)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 1786001) (lf 12819226791) (lf 12819226791)) (lf 119311039013001) (lf 15504007363)) (node (node (lf 14698127515) (lf 3522869) (lf 14698127515) (lf 14698127515)) (node (lf 855785096552530086) (lf 131953610063926) (lf 855785096552530086) (lf 855785096552530086)) (lf 14698602707) (lf 66528037642341)) (node (node (lf 12013838499) (lf 3539297) (lf 12013838499) (lf 12013838499)) (node (lf 1482925) (lf 16644915320) (lf 1482925) (lf 1482925)) (lf 53332287332425) (lf 131957302050988))) (node (node (node (lf 1302663) (lf 1693419987324829752) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 1187847) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3326221) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 105563317338136) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 125909316706469)) (node (node (lf 1286293) (lf 3506497) (lf 1286293) (lf 1286293)) (node (lf 35737953542185) (lf 14631370824) (lf 35737953542185) (lf 35737953542185)) (lf 119311307530437) (lf 132506789404841)) (node (node (lf 55528894341157) (lf 3342703) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 123709622509721) (lf 140203907735759)))) (node (node (node (node (lf 1335443) (lf 62129722695761) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3416479) (lf 56627600613411) (lf 56627600613411)) (lf 12953575585) (lf 122610379350227)) (node (node (lf 10403094675) (lf 141304358756543) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 8486466154191170060422) (lf 12986944728738332016672)) (node (node (lf 84628054252200188107210760) (lf 3490073) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339638464533) (lf 125355600674856) (lf 31339638464533) (lf 31339638464533)) (lf 14966972615) (lf 1612345848116068390)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 126458199326806) (lf 106115288703145) (lf 106115288703145)) (lf 1540282755513507862) (lf 131407546245347))) (node (node (node (lf 319495) (lf 132507057660081) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 12080021509) (lf 100617059360931) (lf 100617059360931)) (lf 13624729795) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 141303419248833) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 141302345375905)) (node (node (lf 6789122479188201341064) (lf 3424553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 131953475846196) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085573321) (lf 1071983720075411622)) (node (node (lf 123705863938201) (lf 3195229) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564827) (lf 136354475212896) (lf 1564827) (lf 1564827)) (lf 999917328870719638) (lf 62129722662989))) (node (node (node (lf 9887797121271134814212) (lf 16712114405) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 15301640197) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926090784102505085681668) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 15435874321) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 8634112179769926238370)) (node (node (lf 981871590655615122) (lf 3473719) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855784546461073558) (lf 116561118134336) (lf 855784546461073558) (lf 855784546461073558)) (lf 14698569875) (lf 66527500738601)) (node (node (lf 15235080355) (lf 3457381) (lf 15235080355) (lf 15235080355)) (node (lf 105565197271196) (lf 17047683192) (lf 105565197271196) (lf 105565197271196)) (lf 48933972287513) (lf 62129856897103))) (node (node (node (lf 1695903) (lf 136905641238745) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 10201653272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 118209782145171) (lf 3260687) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 14630977560) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 134705812644037)) (node (node (lf 2214846487) (lf 3490115) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119913) (lf 15705112648) (lf 66524279119913) (lf 66524279119913)) (lf 134704738771141) (lf 136905372803301)) (node (node (lf 99517145063587) (lf 3457393) (lf 99517145063587) (lf 99517145063587)) (lf 12819292319) (lf 123709622493385) (lf 131407411994799)))) (node (node (node (node (lf 1089541) (lf 13577312605488510992432) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 3539325) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744801) (lf 121510733439131)) (node (node (lf 12013723795) (lf 140754602934462) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 1916935) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 119307280507029) (lf 3211553) (lf 119307280507029) (lf 119307280507029)) (node (lf 169328347742228) (lf 136350717116456) (lf 169328347742228) (lf 169328347742228)) (lf 1712209) (lf 128108608643271)) (node (node (lf 53330676293663) (lf 3375445) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280857) (lf 17047404630) (lf 136901614280857) (lf 136901614280857)) (lf 119311441748167) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 9445818464107210014896) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 12885426181) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15235375299) (lf 6510321693)) (node (node (lf 117108257235091) (lf 1157561459784024256) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 12886089792) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3178801) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 109963377180726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1008921229322158224) (lf 57731273498697)) (node (node (lf 8265006124671624773776) (lf 3318163) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819259563) (lf 131956697071716) (lf 12819259563) (lf 12819259563)) (lf 66526426882133) (lf 7315693645))) (node (node (node (lf 1417349) (lf 16443547829) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582280) (lf 1916933) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 47832447000599) (lf 3211529) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 16107044881) (lf 35737416605737) (lf 35737416605737)) (lf 181424653697099) (lf 1603340847951945796)) (node (node (lf 6241361941) (lf 3244351) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 48933972254741) (lf 62129453998121)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (lf 1432179870104141854) (lf 66526963769369) (lf 1648378493358686254))) (node (node (node (lf 139273) (lf 141303956054201) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 12080701492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 7896026202252887867526) (lf 3522835) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 15704719384) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449747535) (lf 134705543946405)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 117661971955796) (lf 66524816023577) (lf 66524816023577)) (lf 121510330671253) (lf 136904835899561)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833775) (lf 119311307448473) (lf 140203773452463))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9372026984762097385646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 3473785) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047669808) (lf 136903761928345)) (node (node (lf 1319057) (lf 1121530463204868280) (lf 1319057) (lf 1319057)) (node (lf 15772000427) (lf 13422878792) (lf 15772000427) (lf 15772000427)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3211543) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 100066832859176) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 9003074083391570215076)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297269) (lf 15705210964) (lf 136901614297269) (lf 136901614297269)) (lf 9003002018649834406036) (lf 136904835670185))) (node (node (node (lf 1122437) (lf 141303419363565) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952419553286) (lf 1187845) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1597507) (lf 120410684874907)) (node (node (lf 29138736029715) (lf 141304358969537) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450157) (lf 2080775) (lf 1450157) (lf 1450157)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 119309428007063) (lf 3227941) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622757) (lf 116560312827956) (lf 12416622757) (lf 12416622757)) (lf 53331750395977) (lf 131407143526567)) (node (node (lf 87045020344130017658339344) (lf 3539285) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084382990303170461848) (lf 16107913328) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 122609976631447) (lf 1071986469458690250))) (node (node (node (lf 79791760533807327459983364) (lf 2007267) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 117110136316053) (lf 3227907) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 14362001425) (lf 11745452199) (lf 11745452199)) (lf 128107668906181) (lf 15369789635)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (lf 14698586323) (lf 66527500755017)) (node (node (lf 1306066984232058915) (lf 3473761) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1581237) (lf 136354877866086) (lf 1581237) (lf 1581237)) (lf 66526426882121) (lf 130307900350637))) (node (node (node (lf 1302673) (lf 206716307046456) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 16644087928) (lf 97318121824393) (lf 97318121824393)) (lf 1026937276495052932) (lf 140202833862871)) (node (node (lf 84023517438318590189256710) (lf 3244301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 92369177608216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128656686538946) (lf 130307766132963)) (node (node (lf 10805813397) (lf 3408193) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 17047224384) (lf 31339772715033) (lf 31339772715033)) (lf 1531274456545656852) (lf 128108608659625)) (node (node (lf 29140078370853) (lf 3342701) (lf 29140078370853) (lf 29140078370853)) (lf 17114341567) (lf 119311441764505) (lf 140203907735783)))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 1441187618644951072) (lf 9150562459341049888920)) (node (node (lf 1543675923) (lf 25502253148) (lf 1543675923) (lf 1543675923)) (node (lf 15771984035) (lf 14362402902) (lf 15771984035) (lf 15771984035)) (lf 127008023109831) (lf 53332287299617)) (node (node (lf 48930482233365) (lf 3408153) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466531) (lf 117659019165736) (lf 1466531) (lf 1466531)) (lf 13893198023) (lf 61029808136231)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (node (lf 101717107875993) (lf 14631485526) (lf 101717107875993) (lf 101717107875993)) (lf 1761367) (lf 9150634525732254580904))) (node (node (node (lf 1105927) (lf 141303419347177) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 10201636888) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 990912328639266970)) (node (node (lf 29139004497941) (lf 141303956250849) (lf 29139004497941) (lf 29139004497941)) (node (lf 1941677) (lf 11274616849) (lf 1941677) (lf 1941677)) (lf 99135754527527676485877768) (lf 141302345474257)) (node (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 125356405981236) (lf 1499191) (lf 1499191)) (lf 101553310987325458780586000) (lf 8781695141208057757862)) (node (node (lf 106113677910169) (lf 3473751) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 126458870415456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 999917878962176150) (lf 1071985919098699946))) (node (node (node (lf 7379382255801213173892) (lf 1859763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 1785989) (lf 26940786663433) (lf 26940786663433)) (lf 55530505183301) (lf 121510666338460)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 15033171985) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 15504007331)) (node (node (lf 120407194820755) (lf 3359031) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552530070) (lf 136351656640566) (lf 855785096552530070) (lf 855785096552530070)) (lf 14430134467) (lf 62129454227529)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (node (lf 1482909) (lf 2081002) (lf 1482909) (lf 1482909)) (lf 66526963769429) (lf 130307833233580))) (node (node (node (lf 1433735) (lf 141303956283625) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 1105937) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 3162383) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 109961363914776) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 134706081112293)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 123158724870216) (lf 35737953542169) (lf 35737953542169)) (lf 121510599237829) (lf 136904835915977)) (node (node (lf 88253503491431971867082756) (lf 3375473) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117039) (lf 136903762043081) (lf 140203907735727)))) (node (node (node (node (lf 1597587) (lf 62129722695729) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (lf 17248559295) (lf 122610379350219)) (node (node (lf 12013707411) (lf 140203773386943) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 12986944727638820388896)) (node (node (lf 84628054252200188107194376) (lf 3522841) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 169328549208100) (lf 126455112319016) (lf 169328549208100) (lf 169328549208100)) (lf 16040714439) (lf 13208364209916567142438)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 15705227350) (lf 136902151184565) (lf 136902151184565)) (lf 1540279456911376406) (lf 131407546245323))) (node (node (node (lf 581639) (lf 141303419314385) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 14161600707) (lf 6510321749)) (node (node (lf 83417800140907063963435012) (lf 1157564758855909568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3457321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973103861798) (lf 136351522422836) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 132505178595529) (lf 1908841)) (node (node (lf 123708011454617) (lf 3277149) (lf 123708011454617) (lf 123708011454617)) (node (lf 1466539) (lf 17047486560) (lf 1466539) (lf 1466539)) (lf 1777753) (lf 62129722662957))) (node (node (node (lf 1286289) (lf 16712114389) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 15301910628) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 15436226662) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 1286173) (lf 3506487) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (lf 8043744303020015894674) (lf 57731139051561)) (node (node (lf 12013887651) (lf 3506533) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 66526426865689) (lf 62129856897071))) (node (node (node (lf 1695919) (lf 136905641107641) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 11274616839) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 118209782210711) (lf 3293455) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 123155503644696) (lf 132504104607917) (lf 132504104607917)) (lf 1695823) (lf 134705812644005)) (node (node (lf 4228128799) (lf 3178821) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 119311307415701) (lf 132506789388489)) (node (node (lf 125905424130211) (lf 3482023) (lf 125905424130211) (lf 125905424130211)) (lf 17114325175) (lf 136904298930389) (lf 140203773485263)))) (node (node (node (node (lf 73733) (lf 13577312605488510795824) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 17248559289) (lf 121510733373595)) (node (node (lf 14161207443) (lf 1153061708313116862) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 1917063) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 141302345490649)) (node (node (lf 101715631349911) (lf 3277089) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387139475112755220) (lf 17047027752) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 53331750412365) (lf 131407277777095)) (node (node (lf 35736342732825) (lf 3391829) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288604825) (lf 15034171488) (lf 106115288604825) (lf 106115288604825)) (lf 119311441748119) (lf 131407411962059))) (node (node (node (lf 1630343) (lf 8892402629997261095088) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 12885991488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8338874188302428700867) (lf 6241820749)) (node (node (lf 117108525670547) (lf 3162371) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 13422362641) (lf 11879702699) (lf 11879702699)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3211569) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396149973036613654) (lf 116560447045686) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1080978823360086160) (lf 57731273498665)) (node (node (lf 8265006124671624741008) (lf 3342687) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819259547) (lf 136354743648356) (lf 12819259547) (lf 12819259547)) (lf 48934106603545) (lf 7315693613))) (node (node (node (lf 1417373) (lf 16443416757) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 1917061) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 30238650327059) (lf 3227913) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695672361) (lf 16107315312) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 1603340847951945764)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 126456722931776) (lf 66524279136309) (lf 66524279136309)) (lf 51132995510293) (lf 66527500509225)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (lf 1432179319744348190) (lf 66526426767385) (lf 132507192090855))) (node (node (node (lf 270353) (lf 136904835801273) (lf 270353) (lf 270353)) (node (lf 11745468587) (lf 12214255623) (lf 11745468587) (lf 11745468587)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 7896026205551489900678) (lf 3178773) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 131951596797976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 9003074085041039229124)) (node (node (lf 6375858207) (lf 3162439) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 14631469140) (lf 66524279021593) (lf 66524279021593)) (lf 134705007206549) (lf 128108474212521)) (node (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 136903762026649) (lf 9372026984762366017742))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd441a781930a2a35ce16680789ae3268434b8d6f91a2271267fc73f19fe215452a4d6d8ed222026b5c3871ad321644424d2f8b6e008c00f8d691482176c2ea8a51148a215c68888850e6e0e846974d698046007c6b388811112212442a83a10b622954518848704b61cfc52c4d678046007c39b87871a5d359642c83971109358e50a8944996732bc011802119653516012801f0e6e35142588d618a5a29826afc65d0b5d32c66578023004232c44424d538bde351c4404caf8046008442c8cae9a9b16dc6a985b70a8a33d42d88a51090e35326aec9851ab728544e84d599412355e4e589149aa729142e885d514a229043338d529aab1e044404d53890e16ca6a8c94f143e25926a7c5b71a9e29142e885d514a229043338d470b5e21244404d4f8b6e215c67a888114a2351c6a6c5db1481351e1078c8d1a8d352e4688a029233283448c4d498812280c50289689a8b1da43c18d4514b1351e52c87871a8b086c5184d438f0e33426a0c5d70bba291467a8a509a7f064c2004d3d87ae102269dc6710c5534e639b8023003e086c12f8a5905c61da45304d378f06298269ac309083e0d3a699c309069d34c619587069a5f096c5184d2d804a00842b24d2b87ee29a2694ca07189e1c4a693c565148934961808387069d348e4a4825b1a43234c49b4d1f8cde347627086309a371dc41d088829a330e241a94d178fce226a68aca011a2728545094d118bd622cc4404d0f90ae17944434d0d8bca221225cc5eb114a199c35f85af0b6621242a78509110212e42494d0b90ae34262f288809a0f1d8c4434d05914e340e1cb88829a0315142d84cff8e6e1d143a58a611482228c67ec5ef110133ee60d894299f318dc2b44cf786020e041a74cf58a8a178433385ae99e7008c00f8c9b9936096a678c6730b6933be677894e99d7151c6754cef91b227fc4344cb9872232e2676c4e30c6133ae322862a929b235c4a64ce9946a339e18d8945119e3396500886899c732ac5004ce186020e0c1a84cdf91aa269266ec56519b727544fb89a299b3229c5344cd7863633564d289cb1295334e50a899e99a321641cd8886999f31144a44ccd8a8a17842d78ccb8cce29a264ecc9d095933261ca820304e9331e50088cf128a0c6c1e38a34998b32144ff4cc398aa21aa660ca03140a27ca65fc6710b6932f64c489f7140d32ee4528a6899730c241a84cb7861a0c2c00d492f93fa24ba65ac38d110532ce4418cb1872e32be18d8a34995b097c4998cab919e251418f4c9b993624da654c38d1109329e2438c94994b117c26c4ca3878e28f2650c7631101327e256898b91aa262a64ec9891937234c503886c993317ec4404c9788f2164c2818710992b15142f185b098a7314c4a24c9386020e1c1a84c918ed2323e4578880991b121c3b785ef0e6221342d84c8b86b6086c18d8c898e2a321e4a18c85943e276a641c587190305c40304c7f88a21b8263ec1710c9931ee4528605110931e62a285e50b5d31de3808c758f920182639c4610e09319e28b8c6698e31ff428b807898df0a3c3d74c6d845a1dc43984c6b8fbe1eba634c85910a5319e168807898cb228c44c4c638d9e006a630c4e3051e006a62fc20f03b5317614483c498b70ed43164c2998522ec262cc851077218aa62bc6c910a531564e88c53942a2802628c0e301c23132627c9f713c1313610f8221180f301c0034c4b83ba1c1a61ec3fb0cf6228261dc0a5063530a6614828f050e2b4454a8a53173e30c40308171187a30a4146828f15a22a545298bb7173e138c61d801b1893054c3154c47940e1b74622c8d313a9310e06e8338988311442dd8560987f086c19b4c37986e26a261ecc29051a0a3c5688a9514a60eec5db8b9f186218c461dc6770cea01e261cc6cb10a530de46c899c986b1c1c37f877d040d307e00381ed183d30c62aa8553003530a65db8c35186230a442783c5109a2b4454a83fb07f201e45cf86750c6130d66188c29109e0f145688a95176e0fec1fc807909c22e7a614ca9515a22edc61b8c290f5e30c45298c35173e138403c83f918660f1261bcbb718622a5452983fb078a21441878311003630d45cf86770c6130d62718b9e98670c3c188801a98632b4454a8a5302c62e7c0a88153184630bc6148bb6985f1ea41578060985b0b340ed4c2b841e07740ed4c298ff21fdc03c48f191e2239602a88c5918a2392613c8c1015a22fe45f8006984b1b4427187ac98471b44369801a9843001c60fc055117e28344714c1d866e27fc60dca1f129d30663a686de982f23bc5068994982b236423a8c1393b61c42608c4e10cea18a2607c4870b5930362288b6e88fb11f4605c4df087d30261e0862a980f01944618a0f11e1301647880649807234450b4c01886610bc3d34bff90ca21a43a0836516c52ff61c7813c97f7153c2a8801a97f308b43984bf781e616c25fac74110cd2fce119873097e30c244294bef8e9a219a5f6c45d0b112fae063858897d30d944344be78e8221925f2c0c706592f8e598874116692f861b88b3a97bf16dc5eb858308be2f765ee8b910bb22daa5eec5c30b8e2dba5edcbd916760dc45904bd986be0d945914bd197b22efc5e3873917a12f665ec8bb90e822ef25ecc73b0e9a2f125ebcbd717b22df42e18b8097b3173c2de8b9097af2e2c5cd85b91769) (ReplayFast.packedGroup 6 0x8412a8d67146a0c6c4a588d5134a1b8c4438d278b6e17fc69346e3929623544d2894911a6275401280230042215442b8a55148a1b8c44685669acf299442c84a9910e29a401285b70042042c5168a650bfe29142b2899f119e26142f98a490c0a29443038a41003e228c5308d670a5a1644254425594ca336451e810b145a008c010839d07260e9451a8a3914620c6c4a288cf1266259c12a8a689b2f083c1a84d958e6e009400f85b70bfe181c3028a45148229446b08d2c9b2323644d4859286631cdc198836114621df43b88d4314aa296452084751b2a333438a49bf8e6e1dec4df4d8d80a204f409d8167030a06f26c1c8d913b61c526b0c99f1346233c469898513aa35842584d818fc2319269cc023003e1cdc69c4d75942a24ca12ac023003e228c53082e304aa0ccc2034d61996635826b8cccf063d26b650289ac9ad3287c4d44d678bfe181c5228a411a5a18dc29689a11ade1a42697c7370efa350c52a8a411b2a356c6974d5f9a861dbc0868a3114b2083c10d8d53992628e26a6c39d1ad134e669c825a9a8b008c00f874519d30b8c12f4ccd990a273a086c7370ef604346b34cb38e6e1dd44df4ca390b20e7463d85f3018e151463c81390b0e19ec0b581bc821b360452a410b82162994651810c937f365452a410d937e037451c810b14ca04340698023004233a44348a690206008400f8a011412333446788d5147a267c48a8d2d022e29140d28a5107ee32ca67bc8f513d2257a679c51d0d7933361f68cf7146a008c0108ce2998f11d43884cb38602289c510801d069e0d541c1820f14620134679875b0ebe1d5439b8a61148229542fa853b194926fe0858a6501a626fc1ab836b06fa363451c49bf81a604340858a6510d229244df8a3d004600846634bfb8182054c05149bf90d20094010801f1402282446788d5133e24542b28117148a069466649b98046008467348f9941a26e2466c9bf0973019446688f882170434069810b01ba28e46ce8a3509720d5c65944b99472367451a8d450046008400f831b17f625144a588cf11aa243c4d281171a5a29142fb84b914a135160118021003e336451e8d9d146a0dbc18d8945119e243c08b81a51a9d32ce1b78d8c995f14b434a4c9f8e6e009400f8d430ee2290464f8a58995b276c50f898297f728e46c88d6b146a008c0108bfb10ae291466b8d2c97f735ac51a80230042007c442888107221cdc5188cad0e6e008c01082e3063e29844a4877511a629544ea8d94897306946c8410b821a034c52484b906ae042c6cc8a3917f635346c64bfb89722fec2f585e50bde29445228a411a8a29a249bc1530c6112e6657893714a217ac25c8a68996315346af4937995e0094010801f126e17942f78a45148215944cf88cf121e045c0d28cb3147924de6578021003e354c08b81a5147a32c44a4894b11a6235449b89a519f229126a9c0250042243c48988cf11a6267c49b8d26995f336451e8caf1a9f32ec5284caf944200940118021003e00740d28117121e244446788d1128a267c4e889c5195e0c6c2b28a35148a15142f28c790b62194c28a86930c66160c2c3842d0182006c18288530d9e1b2452c849314aa36546a1873f146135366a685ef148217ac5288357004a007c1b78379146a28c442c88830e6e1e0c3be8a6114aa14b46ca8d5d096135361ab8d75110a28e442c835d1469351601280211146298431b852d1a8335c42b44bfb97f6336451e4d379ade261a5fdca27144200741b1836f06f228e451a8a311a4a324c117822b17f616c42d78515032601e2659ccf9133e269446788d5129632cc6c58a3899f300940108cf8996732cc697c98512660094011801f0e6e351412d84b1146214b469b44b9944e288433385af0b662124440889d1132319c38f8185097124de42b88810e6e15142d8846b004a007c49b8989095a29046c18d671aa628e267fc42d0925332e1c38886821b16dc0868ccb01ba172c2e285c90b7e366c51c4ccb81a629246658d40999b33345284ccb949204342db80d3199628f466c8d9f196228e44a28d4f119e24cc6974ccb81a629246658d4d14b2365c520810d0b6e040c011801f080636944408d8319fe1cdc3c3877b147228c452a833304b636066c08d94999716dc42488570b5e29142e88ccb14a133fe44288811b061e1c51c8cff074d36966d28a689b4f054c1e24da5914a29442e88a45149a19c463c4da384b624ee46b893a9b431f0c41f4d9f871a35d249aca05126936766958d249b3729945288a41148a215c65d8d829b330094011802106ae0d9c1ae8363146228d451e885919b2359444185e50bde1cdc3be8a451482295466e8c7e9a8329946a08a689a9f353c5344d4d9a9a29a267fcd431462008c00f821b066e253c46c893104b633fc5344d978bb617545288ccd1489328e1bb837d194628d26cac02500461b826c9c45f0dfd364651e8d8b871a361a601cc03128d327e6c58475193e278a6c7cc03134136366c38a3c9b171cdc10782330f0e29645208d8988ea1c526c3c3e11a653616119872c9b070094011801f110a22041c8838d0e6e1e043bd8a31147a298452a82e304be1b846c0cd5b126535fe33c8d7d8ff622626bdc4870e5533861198ce09af3008c010801f022e0c7c6bbcd63121d35d65138a21110a212442585af0b62)) (q (ReplayFast.packedGroup 6 0x86c3894ea58b9a3a8e296869092a728144a949df940a277a750c28f0f593a7e0f58317199e31fa74ec0f3071604f274dc5d7016637144354e97810e02141ab83771d2d3a6636587a69d2f2ab474ac0f302793a4e2eb837d10d13a4657280570ca219843274e8f80b228ac0e682069d1b0c0c55a4e8b9362272c4ab4e89825e049c0514e358112021c71a4e87802a005c36a4e8587ce226a64fcc9f133d23564e488d512da103a741c47508a23a062c98c370ac139fe045808500d629c4515849908ce134a631ca7114561b346314e7d8d86214a73dc087010a0d5c1be813d155939e639d8ad29b830224043835706d6370273bc37d034a21a43498d6f9ade280a73ac1eb063d39ce39b87630eea2b5c56f821b1ce30b8c12e4e6f81ba06942ca89a911b2270434949a5934a23544a583189cdb13645604e6b810e02140338a7101f604041c2813e9cd335a44ff4e678ebe21aa732c0dd0b29398e0338a71013e03ea12cc9b104b221aa730c057145602640674e4f9c9e0c6272fc43d09c9397618188529cb70b8c40e4e598b6e022c04388a50c021af456086331caf11442b04e558cc21af2729c7d30e2139460448085072236b2727cd691285393631b85629c970ee44294e498fa6226265dc753197631fa723c39b110539166638ad69c8732ec36f4dd9811202141ab836b1bb1390662a86de9c7f08e439a4e3d84721cc26ddc08b010a1cdc3ab8dba9c771d4c5604e3989ce18a24b7c4e70c61235e46b896e9c6f139c3174e3587ce1092719c3c7156938c65568e2f834a0de42074e2d95a238ae296881a9c5314b44114e27811202141c8827c9c4b1cec4324e238112021411982729c431f4c3894e1f8eaa219270ec249080d386e22786dc9c33111423684ac9c2f021c042806714e2031c1968135060e0c040804e158882162a709c21b0e29384618283070035383e5368a2700f602a40588c209c1b0f1c55e4e0b8bde17945608451158938260cf80af0221230e50788c29c0f068c478c8f100c9381606383191569380e23585969c03022c04480590fce37fe3e7883e9bfb0a5c2074dfb81ba0cea656ccad094d37e623a852d1bef206c4f78c13943e304a6fac39b04f937ce044808706e20d7c6e08abc9be302bc18c4def816615926f6c9ff10c937ae0d286949bd30fdc44d4de793c203744698955067537963e98de3841e1c4a6f0c5951591238e47180549bbf194c35e4ddd8ce22b226edc85f156a216c569885715c216dc4328753158217f46e68aac9bb309ec1198ab89baf08cc6cf4dd58166158a6e9c77306fe2ac26e8c7531b9f114436e4dcd86ee21a2460c44109a522fe46088be9b9711d42c94dc19b822ae26e4c865016637166e28a089b8f1d3456f4dc599be158a6e1c8d1140621a2532ca65142537061f684249b7f0fdc55c4dbd81660c626ddc4d3158136e622886dd19b6158268fc54d1a3d36de66786de931f28344c74db5885e119a6d9c5470c5536c604e80f89b5f0e246d6c23304f536ae11b87309b531fac6d2c2370e59367e1c4834c9b3b226444e83f118cd26fe24789be9b370064246872b0e621fac11e4d399a72366c585875116e1366e3ae874f162936663f588429b2b021c0458ac915a217ac35f4d8d8fce2b5a6b3c05901161f3c4224d6196f61d5c5e04d399a722ef26afc737005600b4521874b0eae354e52d8a571a9f1b0c3824d4786e6010c08b4d45973a17945c64d3996ee1d5c58d4d2f8fde227a695c39f036e04f2693c6030d7d3496242872a9a031dac3964cd986e221a265dcc5510c932ce2de8d2c99472114162883a993f233c4e1869294cb233c52cca0110c92956114827894a308ac1a84a419a9621924c4c9f7131128c633284830b6526fe3f4872a8dc708e41a844ab88d61cd2254c20f066d0cc66698a0084b32354504410d821628b4532810d06ae09640118021095236546a68331110912a6011802104aa220c198ca350dc60c7212cca651976294466c8a3d021a034c0128023003e096451a836d14620cc439b88790efa1e1c3c18a5514822984370852d13a2233c4c284b1095617042e6846b14923404522433181a62994086835719b228f412c8a3506b228e4254884b1a560d3a12cca651976294466c8a3d021a0d5c0858a2d01a6289c510801d1ace21e412c8a41137e292419885c1147234946498c9f1b1926fe0698a65021a336451e83571ace21e412c8a410e6e32ec52880250042007c6518a451a8e35842b242598e6e008c00f8d430f0226fc5188a6113a20d8417188cf147224cc649820f04b10436532810b145a0434011802114b236546a68a350636251437188cf110a24cc1c983a3074a28e451e8d391461296601280230042095451a831b12961b8c46a8881134a349a12ac859073a220a086ca6519b228f401280230042095439b810d146a0c6c4a28a59129104365328cd9147a0954659887b10f232ec528810b145a034c5138a21004a008400e810d1abe292452085c10aca2914063813b00a234bc1378d52821b299466c8a3d04aa32cc06980250042328c0868a451482351c2b24cb38e6e0094011899f1346296646788d31266275465986e114c229543b1877d14b235145184d478b9a353a086c10d041e351c6a94ca394ca042c51680d3144e328c534425594ca042c51680250046) (ReplayFast.packedGroup 6 0x1a06035806914e228ac6318c23100515ae1e388bd049a3bb4450424d8c66194c7488ec51592385c56f8e6b15c2093455e89a91dee2ab42b5869b15a217146ba89c3119e284c777456b91a22ae44d483011cd62b841c386811d22215c762806b00d2019c02c8d6b0bee15cc2b5867d065a186442983f71136073c1e287a1052126a61268efe91a309347488e6b15c2385c56f8ec51592194c319805900ae234434d8ad1135217145568ef707a926a655e8eff1aea270446c89a91dee39945564ef7810e02141ce85ff1dbd35d604380850d221a4c29681a515822ab42fd839d1dbd2846069859891a33b14564824d157a39ac5708e9110ae194c3198f01142223444404a119e0218cc3298e911d8a2b247358ae10d02093455e8e1715be35d455a873714222ac41b082e31e0e284c467896713e2101c1eb889b0fa63bdc40e4f07911e3bde3d98ef715a535d639b835914222ac41718d75062e250c4a288d9119e26a4499896704ae101c199859494231df43b8878715a62b5c56087b308ea223c6c88a109aeb1cdc0f58d7515a62b043b18ad704363c1623a85931e0726bc469c8d313c21c52780c6331d223b145648e6b15c2093455e88571c2e2b7c2db8881110a0d5c7818aad1a9a0e9455a8ab105c635d456085c11e0135d639b876f0ef62b5c569821b0f6607ac44782571aea284a781cec515923a442e28f019dd62b4277bc85711a222044428d4d0ef61df41ab8aad15822ac47328043136624ec73948d18bfe17dc5568e6f15a1093634083e71d8a2b243408e6b15c23b4c55c88a71d22215c70b8adf0112021c2128357072e0e841d18ab515622ab444d80dd0fa63bbc5088a13142e236446788d1129e27c44a3833b062e086c0ee81eb049a092456b8ad3103a1d8c36187b10e013bbe7488e6b15c2215c70b8adf0c66223c3d887b315b62b3456986c50c2e3bec1db87ac9da7229c044808707da0e342124e6b9cd62af41e38ec515923bbc56885c31da53bbe7488eeb8c8a2b32769ce6b157a1a043198ab51dd628044678ef7140623444e2894513fe23644d48ec51592385c56f865315a235bc3498ac11dde2ae47628ac91d22194c0458087010a16542c98e6501a611ac55685fd1da604da777cab51dde0e2c5568595020a0c62777c3ed0112021c77784249def2ad477589ff11b226a47358abd1d8a2b24340865306ae0d7c6f98ab90d36225456885c31ddf3bc469a4eeb9cd62af47628ac91c2e2b7c3408e9101120214775835706be0dd46f98ab915621a6c56885c310ca1cdc3a08daf15ad3bae045808510d22fbc43385b70b8e2b4c39b8eea9cd73b145648e1715be3a447778a13119e28047358ab506e221a45f78ef69cd73bbc50988cf14023b145648e1715be1a0474886530c662b343308ad10b8635bc73b886915822ab42fe8e6a9def219c2e38ad30e6e3bdc5604e6b86ca0df473d8ab9155a03ac0638e6a9df7151c4294eef8d0218cc70b8adf1d22194c56d8acd0cc2151c30b8ad11ade39dc5608aad111e17f4045808500b228ac3d887b315a6216c362845f0f5a162438384d9051e031c3bf82069c2f1a047628ac91d22194c319806b00d2019c538805914563bbc34d8895114622ac568867d15c22af42e185470c3239dc5568e1715720d9443489ff11b226a477d8eff018e0c0c1e2885303b20a44611859501a6028a77fc05900ae0f5277dc05900ae217c1ea4e178ca61a0477788a315c222ac55e86330d362b447628e77155a019c035867d1d22151c4488895010e021477d8e170ae215fc09f4efb80b2015c1c283d49c2f2af45648e77155a170c02c80571c2e27fc46c89a907aa0c041a78ef181a6165270bcac90b86022c0448a7100b228ac778886919b220fc1bd8ab515620c0470b834f10a6080c0758c230f9d3bbe3408eef15722b6c77cc7e11bd13bde045808508be13642db85fd10d20df45564ef18e6e219443385c706f63bc2777c6331d8a2b243408eef157a022c0448efb15c23bb44218ef91402233c5098ef69df73bb477d4efd9ad2270277dc08b0112210c39b87690f061e0456b8ab11582086c1b0847511361c541eb89e111a6255419b4ef98e6e219443385c706d23bc6560878515613bbe1f38eef15720224043842506ae3bdc5088ef111b22b844a783a10746226c5588aad0fce037456b821b06753bde0458089111e3bd63d88ef395b61f844204ef186ae284c4678a01159a21a433085c315a13bbe1f6889b1ddb1f8456d46819d8a3a4403580670cfe19143404d0d90ae3432775cca515813ba66428a109dcf019c538811b012603e2772ca1f13dd3b8e40387a69dc3021c042835706be0dac55a8aad0bce3b7e063813e9d8b3b145724e6d8116021439b87531cd93b761db88529db7344c4e14ed9810e02140798ed7872604f276ac77115613b4e2be84d09adf17643ac8d6f1da314b42ec86909d9f11ac7294ec1814a3b02766c81d1d971f4c44d4ec9875a0cb2763c087010a0d5c1b2837d15722ab407985e702793b1602b86670ce2193273bc5dd1ced3b0e1d480c707593b0622085889d7f07ac36f4ebd83d61b8275dc5f31a993ae62e788649d6f1da44214eb58d962fc2759c7b10db93ac62438ad69adf35bc4324eaf81160214243876f0bde135a756c5cf17cd3aae059831a9d531cdc3c38ab11d4f))) (q (q (ReplayFast.packedGroup 6 0x1645158a7100d603e4049858915ca15342d7809b002e00542d688531c7618c436286cb0f3e118c1058245113212d413b88a7074e221a7b9cacd1eda3d645708857049a2b242a685af1b2a019c538806b1dee03e46d8809b15ca214c71d86310f3e37227b8c4091aa20ce27b6c24d1eb22b84045808700ae19447b786be9b2b3d64570824d1eda1a0c6ca8f6f914a2b927b6cac91eb22b84566854d049a015c5158a710ca2179442b8c790b5a3b6407a8ae51eda032c2c4842d196e3a5a7b6cf5915c21a046b54f6b8e7e3af27b4ced315c93d9e50289869eb33d6456448cf8bc6233a7b2cad10c8a2b127acc56b15c925664b889589aeb1b1437f456b9aea15ac56f824d11523bb444c4d758ad62b7c7768d749c77005c04d896e9aeb0934566854d0ad62b7c56880570ca238ec7b289ff143e253c450889907ae22ac55e8ec70d020fdc2b88ab91aea16ba71dc56b15be022c04487371ece2b5c3f3883f1eb21b2c39587c3090e38ec5694f678e761d1c5698ac10bc63cca7acce0110b63d627b2c86510ce16dc2ee8ee10b5e3d8e55680f315713d6612687e71b931a0444c49158d0239e22b5cacd1b92191456889150bc62b0429687590bce2ab42b885b70c6621945018a05138a1a5c0d28abd15ca0f9c2b547a58f4a0f122b5c24d0ad53d561018272997b32f42534cb7945629c465b4dc9958a245402b86510bd217b45608dc915593d4600b848d01f216d273cc7f1113137263ac89150b6e2b342a6863310ca280456d8a1513a2308c56986c51b922ae473c8ab510ba0c0c5668eb18a9a214a73cc36b10ca280450a89451b7937267298dc91569394e1808dcf90ba214a611c7b31b9d2456566854d049a28ac53886331d623d542d780f301ea2ab448a8ad71ca62ad41808f51158a175c4328a01142a284c56d8c2310a6217473c4f51945629c442f8e979ea22b6a729c54d0b5e03cc55685ad08d603d4758880b00b228ac5388e9717ea281c4fb89e115b6308c18488531eb2318474d8ac510b61f4472987a69eb33d6442d8e9b15893d6e3e987a89eb301643e889f59ca61ea248acf55049a2b342a685af01e62ab407a80d30b5a3ac4405886300b228ac5388633090e12346318ac10036177c11c830b1eb221b45008a07141228544fb89cb133e27d448a8adb10a63d6c14781db1ec6216c3228ad30fa22b443d987a90a5a1f4c40d4f63956a2b1443080b303ee044c0218ab09eb73d7c42f8ad31cae2b127acc3571d2e0dfc55a8ab103ea388a7aaceb1159a1534126863315723d547ac8ad70b5a121c5608f5b10ca219c2e98ee115893d6e2a685ad090e2b042468ab9010e021450089ff142a287c4cf894f15b61b2c7ad83571dc20dac1af8ac5155a2ad42e9813f1ebe02945698f6188a215a27adcadb01a62ae47ad8ae49ebf28ac538885d1c22214a7adc7f11ebd3d6655c8f5501a63ac4566854d049a16b45728f5b10ce27fc7ac8a1f0fa6253c7afc8a107ae0ce27aec85d0d013d6e126808b010e015c77083650ca22af445686be9eb311ac5038f5793ee27843884f55959a153412685ae9ea711445694eb18eb23ac45604f519846214a7a7c4751e9b164c3888f4b989e26ba7a4c08b010a29c403584d709b2116424c4ea38b823a8a7a3c0d3026e2ab27a2c08b01121ec441f87df15b53cce39b87471e653d0e3e987a69e833b8474b8ab89e7f105c1a64f3d8d8a214a79dc7630e593ce62ef886c9e6f1a045724f358ef63292799cca515813ac604580850e6e1d0475884d69e63080c55a4ca5811602146524f2f93ee27d2796c5c108ea3cae29684a69e5301a403586c50d86200a793c7590ba63c964328f2386621582790c4e50f593c7e3ba88449e3b15142d64f1b8d86080c3b387049e3311042b04f17940221aa78ac7f115b53c4e00a80190aad3c4619c8c51066d23ce47980649c8b1f4c3f38e449e1f11d42cb4dc19b822af2786c0d302693c2e1fb889c9e1321fc2124f0787ce2272780c0dd15913bbe39b88649bb30dfc6ec8ab08ad715ac44e49c999de0ce24d4c69711b3272c4e446818d022b32467c545181d1a062b583f715720f9c55e889311b222944548ae115be0d943408ec51426233c5008bf517de26a456b4ec58c663a4656d86c51cf32b4c618c7b3111d1a065388a2b0d02186c6188c6f15b51a061268a7114561a0246cc56b049a29c402b8a2b0ca2151c46c868190a630cc1df868091b3015c328854715a215ac1fb8ab907ce2af444983d7049a022c0428e9118ca2b841b288d910d2219c2db85c30bb21cdc5648ac10b5a121c26c8ad708be39e246ccabd06ca015c3288adb13fe23644a7884f0a8e29c402c80571456308c0a983d5018235d40514e9180ae19445688abd0c66016456f88bd15b61b1456987b307aa223c77b8a13155a233c1b181a512ce1022735c01702a625ba70bc4d11581345668a888e9aeb034c19c47a190a2138c61283c30c6115ae1268a7100b2015c515856b10a230cc18183b907aa22b432686818c62138c56d456b849a01ac02c80570ad60f5445588ad0ca219342a387a08ad715ac454824d00d6015c4508eeb0c9e1a0402b864f14e228ac618861d078a0a3c56d49a98d862b4a468c7b30db915ae126806b00ae194432685470ad6228c3d0c8a10d03214c340801702a618c41e287a309cd) (ReplayFast.packedGroup 6 0x3ee01d80fa81ff00ec07f40fd807603f2121c03d048508f601e823c820300ec0804461805a1182068c02901a10bfe04482fe841b00ac10641bd810e06f2120c03d0481091601e8244847f00f411f4467805a119a231c02d08c511a60168468841700ac105420980560822103c02b040d3fb60148fec9b6b00b46da50378efa3f5a81ac5eb110a40ce42485ac9393172c06e89c8a063172c732502f853a0bfa816c3091f8940ae0d2836f081140a60b88650a04f1384314502589c21eb2811c48f0e69408627087a6a03f14642858842a03b20f42868844a037138436587f30f4d40667328af0a02f1ebc3d382870fa1405602584d6a027138428d4fcb87423f2a808c42d0e61403e025813ea01b083c2358730928f28144a3500b84fe0b4a804c7c500c123be4778064a00f199c44e50058a3a1a52801c2bd05760cda800c65519ed23ae02a89bd11d53ffe06e835d06763a2c2cc4987940a261c2574ffd841e3fee069833a9ff30f243e748c39186001a7fbc2e5118b0154462893e92f727f44bd4ff5856a0acc19b4ff3814a0c627f8c99712f3283c4bc4fef8f0e181c4444fed812a05840674feb8396082a7f4c04b02693f9e025860702793f9667d833a9fc70cec0ee820f04e93f863e988a08e13087c38947038e06211c3844fdf8faa1f5c67bc06519ee0f727eec7870bde222260bcc1700c93f6e0ee83169fb317bc7ebc855110d3f5633888a09fa711ac7e74fd182a206527e7c51d09a13f3642a877d11053f2e42a88829dcb206c4edcee513b527de3c3888893c327dc3e989e10e2d3f2668989f09f8f0f140b18c2e92ff28344bf4fc584660d327e1c7511cb53f0611c83549f7f1b0c24287309f7b063c0c98c789f771d1c23a88651cd2166271ec6cf1c793ee606e85c90b2d3ede24885090a2e20fa7dac8691f67314c18b4fb18caa1a547d7c4f90b253cfe20f8f3e9f5b228c4404fab8b7215827d4c73b10ce3e9e66287149f4b0cb40b680cc9f470fac077834e98e731cc7d0c02d0e093e7e3c18e469f3b07dc3804d5d9aba12b26b9c03d1ae53e6e3f78f9987f2226a7cbc029005a16227cac5ef1aa93e4e3ba87089f2315142f285869f1f0ffc33d889c9f1b07ac6668ebe9f172a9403c4ec5831e16d2736c62b0c5a10ec27348ef941a23ba666cccf062d318621784e694272ea42fd8b6c94071c4466686dc933f00a4016858a929f1f9c56f41059cda2b5c5728acd122a2b846ca824d00b228ac5388633020a2b7c3e88a030c8a2b142de8865140227fc50a8a1f15b6267c509894f1d8a1fc42b187a90f4e228405283bd0782186c63083d707ce0fdc0518abd1572034c7a3c3650671280e56d87f1128b228444c83e7117904167368ad715ca24545708d95049a021c04280570fce228444c83d7115222ac5688651157a170c4328a01140627fc50a8a05143e25144b4894f07ee1a0455c885f0afe15c41b28ab50632102419c81051e8d39b656b8ae515a62454570808b0112015c39b874d15be1f9c42188a90ca21a042bd85711cd93e162358f849f13019407288f513d2242a7c3c40b07ae228266dc56119b61b827c2c0d30b2d3e061848f7f87ee0d527bdc6311e970efc4294f379e96164a619c1050ac5245648a8adf049a30ca708c7811e9130ce5728eed18c92456708824d122a3cdc7bf49d5841e1c524e8c2e3104524566ca891515ae27445608475186527466ca891515ae27547bd858f1f023cd47a4878715a62ac43d98c331c2e110436e89cf13a2287c50a89db13e23aa440e8ab905c63e0e7b48abc9867245456b8d9513aa3dec2c78f811c221c444ee8ae5142a284c3408c329f032b5c39b87431e922b0270bc08b010a11ac23a8e169efb1ce436e4c33959a27542a38e11049a28ac5388ae515b62274762885318660efc6764f7b922a2b5c4ea85fb15821d0c6ca8475159a1914568852d0bfe2ab42db8e11049a18cc7bd8f370e8611d47c04f7b93b6278450f89f71382260c4d784af0b2e042434b49d59c22365448a8ad7049a022c04380570c662b143288f6f0d7e16dc3028601155a2b0423a89d515a63dec56f87431efa3e063888f7f8fa622645724f7d80d229c44ee89e1142a27dc4cf89af0ac6165c05280b301a6037455a8ab919260c041c38883065a1df40fe823e9ef72b5c23a89d515a6022c04487751edb211472cc7c315b52756045808908a21cf42b0899d133e268c50f8a1513ee276c4c289d50e2212b461187d300862b7c55887831085274e502844113a61b72708cd95122a2b5c126805710ae1944572885515a6215c562808b010e229435f889915b6180472c87d30fc22b044ce8adf0e9e305248ac0571ef63db448a4c6b945629c47084915922a3dec56d86cb159a093402b8a2b14e219442a3885318661b2c02c84e30c620f0c3d08c6b0fa1245656d8855049a24545724da1811602243ef8da09e6b17ec79a4f7b95b609347bd8ae4934328144d04f7b914a39e27bcc7f115c93dd666d86dc9edb215c3284f59940a274a488ca05122136566ca8f5915c22b2402b85e50bd619426cacf6d1b293dce45388849edb2b341268ac90a9a16b45158a71186610d474bc3b90c6136565668f5915c236541268ac90a9a16bc7b688571ee628ac5388f7501da3a5a7bbc8b11ad93dd642b854d0b5e0224042806900ce)) (q (ReplayFast.packedGroup 6 0x38ba869cbcb0a5a2dd2868c51309c9433e0108023063536466c889fea19b11040ee8d4ea19708f400c81c918e543268648b810b762dba864c5b90b822da2863c7750e01222e1d1888aa18b23fc05c50c38a2e1242860c6c30ec61caa85fc2e31c5142f62a4845d087d42ee36186fea1730b6441050b78ed2220a85ac7370dbd42ce2ff90b187262212853c8570bfe429a857c4f511c542b63b78880a157020c03f8694a1532b34009800f002225ca003c457000e25f2853c3a3110942961c98882a1470c2c11f50a18c6a427e2298560a13b42741bd83711609427658483751645426e84d836906ea2c8284dcb0506be2c1a140c2810f5542662c4842d0b61425e33c867b00254256285851509ad424e83a84390b6142461478fc6a11f14ac29288f0a11b130c263883ea11703742cc5089831a0552843c37f0086097a842cbc10eaa2c7a841c1870375420616582cf03b541fe11b8734a0fb40243d3507b8ed61caa83cc5150a2210fa83bc06d00e219f283ac03f007616c2839c19101fd41c628a8498a0df01d428a906d81f216c2825d04b17953e860158fa0a0d714b402184aea0d32c7c5e48e1316a1419e28c880720cb01cc33f5063805600a419650618da6417e1828852a0bb01c4036867ea0b720a441787a6a0b315243688852a0af064407d50559d160cea829d05320aa17642ef8af6a0ab2dbc2ee8aeea0a72ed458085db16f13d468178f50a0a30644080504f8d9a1caa028c08500a141368268b0706c62b9a826c37906c22baa825c7b31775412657a80dd168540be8178b910b962bda823c01903ae411627287aea0871b44369801aa08316240b78582a07f0c1c81ec54b10a52a8e1268aa2a06b03d41a7502f8b8617745794feb940a170c50f4f8d885e405a54fc85f002a0c1c54f4f51976a2e6c2e28b009d072cb459485c3166d366e01f803d0e692aa6383829f83960a7a552c75b10cd2a8e30b86490546018254fc0c104130cb415582089537118c2c14a9790ae17ec54ac76f110d2a4e0f58316951f1b142a3845d1517138c21f4a8790ae17ec542c77b110d0a8e3d382a30f5d0a7e14f8206950335442034a7d83d21b7a53cc73f1f1929d63668d9a94e3229481a4a6f8a9e3d42527c5bb1d05006e531801a943f292c50f4a15948e2852507ca3f141d283651d8a0c940b294c50249fd94ce27f24f4ca6b13d1272e52f89ca937b290c4de49b5946e26d24d8ca2f1361264e52d89929323295c4c84975946625d24b9ca4f12e501e6515807892e328ac4b849639452258a01cc027007100be511802e925700744954a2580563faa510c2bf205d01460138050809b009c026404f804e013a023c07d008d011603e8044809301f402440478062011a022c03100890126018804880f3289403c4013802601e2008c01100f1003e007807880372a8c00d4a1f951e006a50aca8b0035283e542801a941b2a0400d4a05952a006a4fecaa5003527a6554801a93972a7c00d49bd950e006a4daca7d003526c653a801a93272a6c00d4991952e006a4baca79003525ce549801a92e329c400d496394de006a037c06f003501b6036801a807f00fc00d403d807a006a01cc039003500be017801a9257288400d407180e2006a01dc03b003501564b18054800f258c00348e192c62382032c9bd00c923a64f488e8919727a446548c993d22322463c9fd118d249e4fe8926921327f4484490193fa240246fc9fd11bd249650789b49243283c4c84917941e2492482ca0d125523f650689048123281404841c7942a071a47aca1f11e923b64b888ec91f725c448b442b939610aa47bc9cb136114164c98504885725d421548f592e610aa0e3c921038d024647d809091db23f4048406591ee0192474c8f500c90156476805491cf239c02a48cb91d20152003c8cb000d23264648006918f231c0034c6f8da631ba4e4c36b13913eee2e38fba9d3f1d5c74f503b8e7a36e2739c3611ce5366e0098d9a98a300cc6284c3590aa30d2626c03518993ede01f8fb69c77155471d4c238e86308a74dc3771d353d460098f509cd715547354d9d807e36725efc86317bd38462fd8e109c130dbc7044d678112359a69ac3f71a693fbe1d28fee9f7f1d947df4fcb8efa3f2a7e0c30b1f813f9e1d28fe69f2721547c94fa387163e8a81cc73f1d7d3e7e42c8f9e9b531b3c6d44dab8d9e36aa6f9c3571be526e61af89b899b3170c66c4c71807e31c2073c03301cd0b9e04082e6834f01fc0d341a980fe06a205cc02101710b9604082e483df008c0f741f1804607c2072c03301c9089601a8224844700d41114227806a089a23dc03708f5115e012845688ab009422a452f810614ba636c6cf18d9011e00f8046808b007c0224533810614ca298c0830a61012600f8048816f008405b4fd98ef63f627f5c29f1fd540be044902e9db317cc76c4da18ec236827c8c8571f213c6e42e8f1a99ff00fc67f4e518ee239426d8c03b1b61126601f8498892300fc2484495807e125224bc03f092d124e01f849288cb00b42324051807201422a1c08b0a8514f6045853c8a83022c2a0453f811614fa065c0290195033601480cc819f00a406742fd81120bf217dc08905f506e604381b8837f021c0df404d807201320e0c0870381013e01c804e8377021c0dd4c67807e319a07cc03b01f1) (q (ReplayFast.packedGroup 6 0x267c52380090016003451d863714960ee41d88a6b113a38dc32983a3186e26c271bca3b109621444cf8a4714a6292c0148027001a002444e889b0ca6414428c8c37145e04d40d780790cfa1fe471b4c378b72399461b90eea53321448288101031218aa94bc851037a0604943862aa52b144431752938052009c0d780ef02694a46425884f0052009c006800b001204dc09a887f0c0e0e947d08a4312ea295c0f58d5f08a20c5c66786e4a51f0d8c47d811101664a361818a36a517214442585e51f2d4a268e384088d4307040dc86a1030a2272943c18703794a163df888ea50717848f652818f8e018293fc05f0f9d3c0e7818596a4fb086c06e84750e96010c7dc89af1366348447d895904ba0454202833ca4f71e0426c5279886e142424c527788ee11e460352618556498293ac5bf1bdd49ce0a6862ea4e302942c3526f8f8620ea936c5bf016626942b2526b8a76135a934c42d0931499e29d86c0a4cb171432a908aa4c718cc447526182c60f5292fc0dd160549766b18318a4b70f1415083d4a4b30a841e2525790363304433525590ae1632929c85d04061c02928c2e30eb62082927c1eb248949364298097061e00fa925cfc31ab627c2924c19f081d491e19c922507b623ba922cf590dbd490e0c381b8a4830e1c1c28f50a47f080c3e3832d02da018291ecad10022003c5024c81909232043154c1f83ca307a91dc3ff01f543e636590f8a4730e1c1a652378cf21fec4505235914e43da919c5dd015248c631b8dc4a45f062407c522d8d9a48ae36789caa45313fc913c17f1809489619c82b9067511b62368596a44708cc1c88278a443029c18c521f86de251c18b521d8096135290dc75510cd486600880130075485e0db813ea42b1f7c3965213805200b42c652118b62145467f51558bee4552907c093019548365008866a4170bdc420514f8bae02cc6e68c5398a60c62867c5bd0b290436010801f021a433c8a78a2ca41323ec4d95207916632a2902c7b31035480e42d91fa9b7b0dbc6de52018b1247fe25a91fd885a118a8fdc5470c8a161a8fcc9df198d47de3348665221d47d60f5825aa3e7020c0408820a3e3021c0458d950d7947be22684a6a3d347a4043808b049a1b028f6c5450b0d3a760db85ed1d3947ae4f8881aa3d3021c04586bea3cf00dc0198596a3cb23bc46d8046a3c714bc8f0c0551335477e2fa86450a8e4532607c5e9181d47763b48886a3b70c2c8c251a18a5a176c87890e10d2a18f48d04c33935a26846198594a3b311047d551d788be216c37f51d586f2069420651d38a9a17c487551d1842a1c4a8e7c42f08c547360b0858a9b271d946c951cb88ea129a8e4c8df11cd471e46b89cca34f469c25351c58d2205e434b51c38a5613cc40d51c183ba44828dfc46d0b2546f60d1815d0d2546ee22f91b98a8a178c2c140e7811e039a61dc1dd187546de2f38586a36b181c54251b39a2625428d8c8550e021c1c8d7c77b08c146b61b98dbc9807300c18c51ab8a8e2eaa8d4c45f0b11423e041908ea34f35a44c14fd78ec63f5a8d2c7bf11c92a1642a8a84a3471dbc6bd4a958c0e2a5276bc0f30be63b5a8d0c19b11e1467e2848540a33b3e440b08db2a317462c314519b8f861bfa8ccc9010171465e14f87aca32b15541868852a3270c2c8c8c6d310a512ae10784aaa31f010c256518d82c218ba8c5c18d0c5d46260d388e9123d461e34a84ed0d25461611a834c82c3058404a80caa307093c38b5181808a12ba8bfc54d21d545f62908471095d45ee3df8a7ca2f306942045177956a003c0098011136945d62e18b9ca2e718dc5bf4d938d86364a8b8c5450b1145be0b5813ea167215c859516d82f605dc08a516b82fe195460251698e7e1b824dbc643119626da8b3c01112e945964a48989094d458e00889fca2c317746e6515f91b21a4a870c63b21c145760478594a2b721543ba8cb4a2b31b1438351578a421a528aac38d10ae2212085c021003e042c089515388be1c0a8a8c0f30275453e4a58d570225453642d845f0b05452e0ef8c20a29311742c1514782ee1a4a8a2c54d0be643aa8a1c0ad0ac545062808592a27323bc89c8c04a27f1b2c39a513d88a623c289dc76b1af543d62e788ef180a43d46e280b1015244e64718447118544de87a90eea26b1104382513390aa1b0c860848d18e544c607088bea25f24cc12b512d816a02b447188e7117e237c10a912b808e096a88bc607222d44a64d28562a24f17c424385b0a24b0adc15d8256a24702b46e24447888e1582890c4410e0d447e2e78868a23b2ae45568ed91591446e22886e4a23317bc85651178ef6220287bc3a321ed44562f784d8a2271b4c14287a8a22302d418c510f8026003c01e510d80860972883c6c30f86441a885c6c50f8e1c1a884c0430961441e3b08700a20b356c881c1eb0dc944064a38d4b063221a405285b70b0d43fe05c890111e543f62888c60a1f70aac1034dc59b8a21a287cc7df0e5543de2f98884a1eb18e431a88e4a1e733542b44cd78166335c87750f18a5a176c34850ef8ba23752760cd5b1ac61b84760831aa1db15142f390eb81e616ba874c219042a301a873c51d0d2143964778976a1c7179c2c150e18a4e1a4286fc1dd0e0543761ba8868a1b71c1437f82ad040d43661718406a1af03cc1a750d585c6) (ReplayFast.packedGroup 6 0x4a84644873702664a2c523800d001600242db85ef10f217cc2f58a431362294c0598637258e295c3ba801b0a5a4b2c4f989a10ac54b2e427800d005604cc94591b10f62002c0048e371036283c3e98a6b1132226c33d867907de01e2963c00d0016002422885691346269c622894d063607ac51987830ee2006c960cc2313254a8695083570266212c006800b001222149608a2f258a28ec1ac8a0f246a29aa962c029004e4542960c00d001600241b792b3a53a283a950c133001a002c00492a0991304cc425800d001600246448357110e4a862f992c113613226425884f1f42295c099928b148e00b4013800d0016002496285ef09aa2204443846b090e264c95080b3145e0e941c98975147607ac39f821b19120c5a950c00d00160024950897503d61cfc64592b2a54304cc9458a4710a200340058009074a0e4418c8947142e4a84319863712e6294c32e862b245e32c2962c84b109e3e8452b81332516291c5218451258a25244a58c4519be4b1c9658a33259e221c2db85eb0ad24b4631b8a52a59f04cc9458a4710a200340058009074a0e444d885d50ad218cc31b897314a6197431585eb245e16ba965c84b109e3e8452b81332516291c521845103d6357c37052c79486212c4278fa114ae04cc9458a47001a002c00480b3145e17cc44383a51d3e25d2962c84b109e3e8452b81332516291c006800b00120c640598a2f0be6221c1d292c3952625d2099c84b001a002c0048a4b02664b0c9628a47060626d496389b125a2295c9658a63115e4b3c44086011486114493652cf8166003400580090ed21e043c18993148625d40f592cf06354b460058009001a0c0c4da8133258a291c96389b11496212c427802d00561c143bd87630efa290c4c98975235a4b3e23a80430e6e02cc2df89491286252c4c48d6919be355c2578dcb0ac6351c28e86530c66065c966c6bd10f21ae2965c00b0012003418189b502664b1452392c713624b0c525884b259649b422889bd0c024b2444052cb8012002c00687b3060626d409992c5148e4b1c4d88a4b25860034005800924da11444de87870ede25d453c8992a58f002c004800d060626d409992c5148e4b0c4258029004e1814963839325962204967801b259a065c09b90510202063c44e8a6aa59f1dd49488a56a59b04cc302884b2596220439b8a4b258e0e4c51d800b0012003418189b5074628fc1d2897525860b8c2078969128e277c18b81eb14ae1dec3b18a43132611d470952cb82664b264528a6aa58f04cc30280090052009c09f813b03620c2408052c590a2212c2fb8f96a5874a341ab813310964b0c5178c7b14d54b0e004800b001a4b061ae92b29c9f16fc0598e4f1cc94afe0f5875105c649144b48406a57b04fc09d818303794aee6e58efd1d49467e26a919f09b14ae62dc8c9f834a327c6ea52a388a207ac66d4df78e5a1cd43b78490826704cc3198a5314962144425805b001a002c00486511f2e17ec2db85ff148626c49518a571bee194c535800d001600244e58d8100361ecc29692b5147e069495bc6971db73b6c44752b587ce4ab6453889c9bef292c52981330c66016c326884b10a219447cb85fb001a002400585ff136237dc52192a314ae16dc013802b255a264c23a873d256a1f4c6e58a6b135e26cc1818309189e25644da8a3b0e2a0d7406e820f04360ce451983d704f221f444d52b58e7a11d4006800b00121c444f188f721164ace1848a0ca55b29ac428884f001a4aac39584910cea143c45083bf0c614aae3f88a5e9bef290c9518a570b6e213c02e800d0016002439b88791bee1da400d87d10f6614b49558ea3138e3cbc40d89cb0fa61ea453583bd11354aae428800d0ca629ac44c889d0fe21fec3fe92aa9bef1cdc52b8a43001a002c004899308ea4ab43c1801b0f6614b453592b10ca622643e98df6a5633a8c4e289ad0b254ab63c68a6b255a19d433b92af9f3601e2956c851001a31946c0889d0fde1fb4955c4e700f2062c31852a38b6e212c427802d001a002c004802b0e0a1c1c3b1877d0e6e1dd443c87b1132625d400d8475008614b425789891ece271c4f990f11036194c3e9889914d504ce1848132a5331ecc00d528f8f0e221a71bc84b109e00b4015870525461dd45314133909621444cf8a470012002c0068a530c6e292c2dc884f005a00ac51d8e37147e4a649478a2f060626d41ac813314c64aac52b87750e094aae425800d00160024948888311020e943038975148607ac228831719aa1582948c00d001600243c1878112ea3a7c5214133948e4a3c51786370b724aac52b87b325221cdc09952ab948e18dc427800d005646c495192a98f624a9e4f892a59a26223a948c7b31452288c00e888f142e268492285630ac2450c0f681e5016a114c2258c208267212c006800b0012220c440835704aa049c099929113694a3e31b85b901ba069494789a721de4a32951c84b109e00b4006800b001200ac8d887050ef61ec439b877d148638a41718974a5330024005800d109621444cf8a4714a618dc71b92a1142e268452585b900b600a4013897306064a5c94c89b51baa28bc09a887d026d4a86425884f005a003400580090056223c53587b111461c1c00d929f8f66295a71bce37253b229c535529b8f621ecc3838a569c6f4a34529884b10a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb4013878525a94d6e3298898a6b3060c0805357874a4d563b88886a5db00b401492eca6a7017402d83d4a6a302cc31b85d122514d3e4e58d8114c54b7e529800d0016002496f8972a2af19548ab534da11201e49a5c2cb078945c62f29170a66306bc02e805b06260f524d2c0b30b7e26946ea5171805a00a442b91709ec3003400580091ec226f46188a630f024cc27b0c5d51ec1484e02d802d0052162490985470c994d263008880a62b181498a534791621e04444534583d61d5c63f53438f064aa29a0c23d0e6906be0d78a6aa63700b401587370e924c6a99fc50f0e694cf60f5875526770d7c99ccfb310cd4cde1cf9216a66b21a4999ce690b2d4cc601680270a7617a426c532f805a00ac3bc8702a65b151c2c5532b805a009c39b92d51abd4ca63b38d4e9f2f15147cb53158746485a989d315148d4bb690988490b0933ee67d8318a42f00a40139216a5bf003400580090c6e4bb42a38a14835f0f9c004800b001a4ca40d7813325be211c97486770cea01e44e5828d078a18943d752df8012002c006897326520024005800d147606bc99589fd26264cb4455801b1aa6219c4ff8d690ca600a40138671149641448188421083e4b7a996c1af11354cae453889a882b00a40138415082204d2994c1af26414c9e1f3889e8833106435d51478cae451a992c7a926471ec444753219142105c44c41af835e4c3298fc9ff18360cea987c5cf0c6e21943d98d14835f00340058009261e0fc40d78a1f0cf6297c4b981330a9a4c760a88cf70c6106be51d81af261d354e39b802d00561d343a08d52a637353c52d50018cee22727e8c1510c5a33de3d183c4835f163c006800b00124c6c4fe835f07e206bc4ac8a0b19ee22b4336889c99ef003400580091fd621a20d7c00d0016002498d89fd07e2400451781af113a19dc97441af835e163c1af83f1001a002c00488ad1122294c7f5886913fe35a467b859501a606540a8897299ef06bc1af81730806003400580090caa25cc67b80d31fa133de5148a23244a33dc19c5001801a002c004931b13fa0d7c1f88173080628a451185cb01ba489419c931d113a22b44348a5313fe35a48008e64a63b194c336903114a623dc5049160a6370fc4006800b0012229c44e867712e54c6623a8a42a62f0544315530fa61e1fe452f53158bae26c2694c21b06d234a4552531382660d5c1af9311a0c628da987c0790fee297a986c3c7146d4c2e2f380f8a6130b1417e530787ae4c1632988a0a523034c0799290a607282c46b8406a60313ac2768560a5ff10240ad81590ac54bde2f885aea5e7068c20452ef85c2101a202ca0911b2281c7978821080a1a5a96fc135145d3e8616d9003103904ce006800b001204cc4fe92f306060c244da8a3b06be4b7c5008d131f42294c977888e9f4300340058009026627f418189b5061228ec1af92df1402358c6898d5b25e63e84428884b109e00b401592f7148e29ac4b989cb0cc20c64447855f0c661b74315862914ae0efc383879711414bf616a851d10454bee330889ca5f31ff403c52f7801a002c0048851109600b4014858b255f19144b94fa1801a002c00492af003604cc4fe884b109e1cdc3a68fa0a5eb02b418c52f3801a002c00492af0036212c427929b805a00ac94d52df801a002c00492af003604cc4fe884b109e219c5f792dea5c307b418b52af94d64abc428800d001600249708a011a264bcc44a83fb077e0fe44b989cb0c62138403c52e1801a002c004813313fa4abc4558a3f061228ec1b288a914a62144425802d00524b8488f85b70b122852979d2af1152294c004800b001a4bbc427897313961f84450888f0cee19d43d8807925e30a343d452ef90a2212c976c00d001600243198637133e2852975c66112e54ba6004800b001a25ca973c58909b2291c2e98a42a5cb134c4de52e38fbe44ea970c00d00160024099886913f94b7e39b8fa19f42295a96ec17711e14abe53592d907f64abc004800d00161fb444c92db8cea25ca96cc89b0fc2297a96bc67700f14aa6013802b25514b5629d84d8a5a71d54967c1eb1c83390443352cb8cda01e2964d14f13614b1e9628a1ea567065c09a52a985f209f2950c7c30e0d4a468678a4aa51b1fbc3f68078826704cc946528b8c5625ca881c72d05820bea837c72b0e621fac11e4f6b83d631fa71bc05d004e00ac13c827d05820bfa644c00d001600243b4878313263dac4ba4a2b874a2212099c00d0016002464492a1026626f43bd87870ede1e0452b89751326006c1a0c7b314f104ce96992a1191204cc9458a4700b600a4013834114ae28ac43d92c914a618dc2e692c7016628bc09f813b03064a740de4a2ba5a6212c44281332516291c1a08a5708a24a846448737001a002c004929100361ecc515877112ea07ac6669102945700340058009003604cc9458a470682295c228849b1912264c3c68c23074a275c4d88cdf01664b3a1a0c49b25a63224099884b0ec61df471b8a53259222141a0813310a2212c0068ca921ee28ac2d785ad1b6336c403a849294572144006800920de19a42498db10b610d061898851145629ac8038667068216bc2d68899074e03c46334e37801a002c0048c890eea006c099928b0e6e14b49548e3725664b2a954c00d02664a2c5238637109e00ac95491b0a5a7) (ReplayFast.packedGroup 6 0x457e4508fd182661fdc3fc8fd100f1377e006800b00124e426afc00d001600244478c31253525b664685b720c64cc451b81af147e04cc014800d001600240158859065a0e6c1ce887d12ea26c46ef801b05c6357c1eb938714d6294c0d2889d081e4b7c329915f12d9357e006800b0012377c00d9331146e04cc014802b10b20cb41ce89b1073625d464685b720c606bc51f934f143e45c42f585ef148e294c5218d5f034a010c296840912d225b44888f6711b2045c9c784b0a69f06bc51f800d001600249988a37026600a40158859065a0e6c4ba8ddf00360b8c1ce89b120c628ec06e8a810671377e5358c8d026600a40159331146e2164196887d00ba002c6ef83d711363e6c44e928d0fc20a440c683c49bbf0034004800b266228dc099802900562164196839d136232342db9063035e28fc6ef8a1f0bd617bc5298a43034a4d3c2044ddf801a00240058ddf13264cc451b8133005200ac42c832d073a26c41cd8975191a16dc83181af147e28ec9cb8a530c0249f45215397801a00240058ddf132628ec9988a37026600a40158859065a0e6c4ba821b20c60e744d880dd067a254c9ce4ddf801a00240059331146e04cc014802b10b20cb41ce89b1073625d4646887f10fa16dc8318a3b005a353c3f38a57272e292c06e93992736294c2fb8601148e290c6af84511bbe0cf41078733092219ac44c4ddf808625444aa895719a626246ab88f70ac2442408a85950c6614740cb8ddea73728ec8318c8d026600a40159331146e2164196939714960034004800b073a26c406e887d27324e6c9cec969035e45e451f539b92a60ce29ccc3d71a2d4e5e006800900164cc451b8133005200ac42c832d073a26c4646887d0b6e418c0d78a3f0bd617bc5298a43034a4d3c69e8d16a71b228c6b6538b8a9a287a9a6c9b101ba0cf2646c02d001a002c004802b191a0f5c535934d271a4b7c9c5888f27261ec452b915913954e2e9c6934d266228dc004800d001606bc51f8c8d026600a40159213148e4b7c529832d14d60f5c8318a17143628746a588d911ae4e2c533839b073a25d44d88e2f034a17441718693272b298c32988a311394e4e099800d001600244478c310f62298c4e589730fc2228433b867500f24da414686250f554e369a68a53001200340058c8d14d60f5c8319331146e216442f885d13fa291c52b938b0c6e2804689938d272622843f089caa72700340058009266228dc42c89fd269a294c42f8a470c6e06bc51f8a6b00b600a40138653250e39dc517813712e619c4828538d8012002c0068c3100354d366468a6b0012003400583d720c64cc451b938713fa4d34454938b00362804689938d1092217452b89cb262f0034005800925d630c445086330fee1fe44b9931700f14e36006800b00124e349c8c7b325374a6c4e586c514ad4e36006800b00124e1c4fe9063271628046898a07189e354c7978a3b035e28fc53583db07b20f5c5148a23003a223c97586331142272c97687d30fe2291c92b881d1326190431f82e10e22239427c8c04a69b32349a68a6aa70f29ac452934c991b418c64652cb8cd64b2a995c5bf1cc9418e9988a37035e28fc51d813306ae0d94831885914cd32369988a37035e28fc0998029001a002c004802b191a25444aa895312b2356c6698c4f12d2282c9c58a6710b20cb41cd839d12ea26c4204840705ae0b8c16e8199034a067c5318a53270e22bc9958d6d13264e4452b8715021e4e3450a410f9452288c00e87150e26140460288e508a61b7427a8561021e159a9c8c77511014e360068009001635b44c99171149611d4440878113794e2e099802900564cc451b938b065a06bc51f800d001600244348867272a28cc1cc89b10b964e429c5c00d0016002442f885d10d2219c5238a570b9e174c3a6875514a626f453192d5146532369988a371476003400580090672034c9c689691a9632344fe939310be21a452385cf0b7a4e2c5295393a66228dc0998029001a002c004802b065a4e4c517839912ea219c9cac7552636295a9c9c1af147e28ec006800b001203749c8ce932713287c7cb8a14991b4e3451d8337041e0ce40699331146e06bc51f813300520034005800900562164196839b073a25d44d8821b01ba296c50f8c8d1f2e290c52393890baa294c0d2934ea71f157c34b534f94a625b446c800d0016002496f86930d2e194c296934f14d54e3651d833901a606bc51f8029004e003400580090812065c09b89b101ba06945298009001a002c9c5ca1f271332c44b95387a66228dc0d78a3f147604cc014800d001600240158859065a0e6c4ba840704360b8c52d8c9114c54e1617193838a5a20829afc0d326bd4e060f38316a6ff071418b537d862e0a5c20348ed815a23b29bdc5c3034635229bcc85724254dde3f088bca6eb016c01480270bce151409b92870b5d4dce3b6872ca6e30a341e251c9a392011270ec92703e10cd61ac8a17143a251c4a988d7062e387419a52f98ff64be29b7c2c70f514db614687aea6d70b44200534d8266016c00483d7113a226c335866d0cc24d32975c00d001600249755369851a0fe41e2536786b20f6c9b2c0e30671452e0f3914aa6c722a444c425185aa083c013802b0e6e094413b8a329a9335244345361835210229afc197026d4d767348dcaa5ab)) (q (ReplayFast.packedGroup 6 0xe243bc92a8a663002c006800904a2283c8318ec9136a28ec4c98dcd140e313c6a9915f265f4c5c0d78389004e00ac97e93299bc609ca98bc1af0fa629ac456931387da226a97ec1af026609a46cf92e787da29aa8afc02d00561c148acc6c514bd42be016802700561dfc381827d09b21ec497e5063835e0e24006800b001216dc2ef92c51f2e4c4a2efc5b7001a002c0048a4b1fd6172c99b8a2e84a3002c004800d1d9226d40d7837104a216dc2ef838f1362175c2e593888bbf002c004800d1d9226d41b882510b6e00b401480270056177c99787790e0a09f4426883525cd177e0058009001a3b244da840306e209440d78e370efe290c2ec85df0ba6171c5298a2f142a287c53592eb21d93b260d78133005200ac1c1832c991b24b4111496d85720acc2034251801a0024005896d04a2006a51dc02d00564ca2128c8691402344c0d7800d001600246af92df0c6629ac4b989cb25d60fdc8af41afa62e298c0d78a5704a228cc4b6d32f075b1f0c52f4251801a0024005825113264cc451b81af14ae21748ac8a3b12da27f464685b720c64c6c43689ff183630fa128d331146e06bc52b885d262e298c016802b0ec2353a0d7c00d001600244b689fd262e298c8ac8a3b191a16dc8319331146e06bc51f8027005621a44ff8a0b1836235c203840905aa0eb44de9397149609443c2938704fa083c1cc934c84a306bc51f906322b20034005800912da27f464685b710d2282c46b8409075a26f49cb8a4b13fe306c9c7840704a20a6450488d91ad228046698a29144600744ba8ec905ae291c9c590af145e180c529819d273223cc473865509de13d43485399801a002c004896d13fa28ec64685b720c621a45008cd313fe306c6b481af147e456450588d7081209442038299075a26f49c79397149625d416b8ec9148e4e2c8578755140e34849988a23003a237c4808047016e159436d844b04b6084c46350afa2b228ec006800b001225b44fe8c8d0b6e418c0d78a3f1452288c00e80dd033240c419e859709fe084c47790af22714e5e64681af147e003400580090be217a44d881a514a54e3e8ac8a3b001a002c0048c8d20c60ce406a80e1145e17c450f538b801a002c004896d13fa32342db906310d2282c46b8a0119a645640d792ff147d0946006800900160eb44de9063035e28fc8ac896d13fa32342db88691416235c20382d51402356c98b8a632716083c128938712ea092436f4ec992da32349988a37035e04cc014802b10be17f47645387804e00ac3c28276875b418c006800b001225b44fe8c8d0b6e21a45008d5b0ea64e3c9c38e1b07594e1e006800b001225b44fe938f0ea6418c0d78a3f22b232342db88691416235c2038a011ab60a5c36f43ada0c606bc51f9159001a002c004896d13fa32342db88691416235c203938f27160acc3a98409140e26245008d5b262e28a400e938702b6239449f83ad05ce291c124911aa71f0034005800912da27f48319159147632342db886913fe306c19b8a29271e13d400e9063035e28fc8ac800d001600244b689fd191a16dc4348a0b11ae101c14c840902b623944cb893f0ea6281c4c4931705660eb41738a47049e114425884ad0d1a4e4627c8532a71f418c0d78a3f22b20034005800912da27f464685b710d2282c46b840705321ef49c3c00d001600244b689fd27161d4c0d78a3f20c6456464685b710d2282c46b8409080e281c4c49387075a28529c5ca3b001a002c004896d13fa32342db906310d227fc60d9159066d0eb6514801d271e239449f8133005200ac9988a3710be0cb498b896d191a06bc51f82b305ce091c1d681270bf24e2c0ce8a52a71f32340d78a3f0346067c52985f9145d4e2e099802900564cc451b885f065a4c5c4b68c8d0b6e06bc5148a23003a238c47288ef123a24fc1738247049e0eb408185f926ea06a48be8a4aa70f0034005800912da27f48318c8d0b6e21a45008cd31cad4d3e0d28e770d2e13ec2985317a2b228ec006800b001225b44fe8c8d0b6e418c0d78a3f262e294c5f489ff18364d3c4de85e90c064e1a9a7c00d001600244b689fd035e28fc51d8c8d0b6e2fa450588d713fe306c8ac9063266228dc099802900564d3c52b885d065a101c1718a330672272c4b9839913623cf406e938aa69f0034005800912da27f40d78a3f147632342db8be913fe306c98b8a5322b2418c9a78a150bf217849c3c9b11886292a9a7c009001600343d9896d13fa06bc51f8a3b191a16dc5f48a011ab6374298bc00d001600244b689fd035e28fc8ac8a3b191a16dc8319331146e00a4013802b17d227fc5058c1b11ae101c20482d505c6065c0d28a33145e0e6409a827301a6083c19e52a188ea14c294dc02d00564a828acca5f2536298c53583d7266228dc016802b0fc2226c454931714ae21743e19158a62f0024006800b147606bc51f8a6b266228dc4b689fd191a16dc5f48a011a260f5c98b8a1510be4b7c9c9531794a606bc51f8a3b14d60034005800912da27f464685b717d2280468983d70c6e4e4a94dc00d001600244b689fd035e28fc51d8c8d0b6e4cc451b8be91402344c53583d72536212442f885d148e295c4e592d1a62e4b44618529b801a002c004896d13fa06bc51f8a3b191a16dc5f48a011a2629ac1eb8d5f0c66272c4b992df25d6) (ReplayFast.packedGroup 6 0xac74e8a3f06e228dc1968849139629ac1fb92d09d3b218c2ac8357001a002c00483ad875a26c41bb930c875b06bc0138e9d242e180c8574251835e04cc006800b0012094442e8855136a27f498183ad1fa20d5c1ba8377069e28cc51780ef045e01e49cd8a6a9fa30034005800904a221544fe885b148e06bc0138fd10bae173c2de8a2f14a6287c74e92c9147d3f467e88a6aa73f18a49cec5190f4d3f46005800d0012094442a89fd10d2280468992c9141e334c1d6885b148e21744da8847035e04cc7e889cb269a4e6c03c8fa31baa26c29cdc009001a002c4e59303251625ca9a6c7f9058e4c92964c25110ba017402d92ab88060f52945c7f70cea22827e8c25110b6291c004800b001a18cc31b8a5312e619847e843ad94d6094498181af02660d341ab8355001a002c004885513fa216c523885d136a0eb407992c89fa3094498188a11092003431485131fa2139a1d6c00d00160024128885513fa0eb400d9303035e04cc1a683572556264c5fa89ff1ad2281c7978a0119a60d54069885b148e00b40138a4b0b7a4cd42ca846b08ea194c4de88a10fa64a2c07d838b024e0e3c51f84d112ea1474928528b801a002c004825110aa27f442d8a470b7a21744da8849035e03bc0c489b11baa18cc94552ab84a24c0c0d78133069a0d5c1aa80d3001a002c004885513fa216c5238847269a292c2de933508d64aac39a534d84a24c0c09981af06aa211c07b92f90e6a16ac450530387ae0034005800904a221544fe83ad003621744da934d271e28fc1b8939b12ea0b8c9818aa4a73701749c481af004e00ac71b834504ed4e2616182fea69b0f5c006800b001206bc9a683e1141d4d3639b800d00160024128885513fa0eb400d885b148e21744da837110ce282c46b840708120b8c0cb8a330ece1dfc4c98a43269a287c96481af0052009c0799388a69b0034005800904a221544fe885b148e174c1d6801b10ba26d41b8840705c628cc2048197035e00a40138475266a034c9a68a2f27130e3c09a534d84a2216c523800d0016002442a89fd10ba26d4998c371229d0eb69c48a4b04a20034005800910aa27f442d8a470b7a4d34998899310d227fc6b4802b005a0eb438187771486372c32981af14d64e661fb9397914220a444e538f87c206ba9a6c00d00160024128885513fa21744da837106ea283c9a68a32a71703cc2f68cb0a7130024005800d035e25cc4e58a6b0ce21f849c3c3f711414cc6016802b0ec20eb4381531b8b7a21a297ec3fd07fe01e28afc1b90d7d456e166823e8b3f048407d85eb0375094653581af04a2299c02e802d0056167c53188a322b61dd44418d4f0722457c1fe83ff05f601e4946901f18c9167e764825114ce202c016802b25fa167a98bc2cf047d4bf698d8763262e06bc099805d00121b9c3e6885325fa0d341aa839310f622742d39056a5fb0034005823f00ee0b3c16388a125fa1eba98dc05d005a00ac38187050d8a1f3298bc1af07223f343be9313914e38da128c1af1bbe09426a9cd1312cd0946016802b04a2296c36187071a9e1d8402e8d530f9a4c463f88a6aa5fb18842725159835e04cc39a835508d616a406990898b2e292a6a9c02d0056094452d86c30e0e353c3b0805d0f9a354c09983c5005a00ac1288a5b0d861c1c3d88d4f0eca290c006800b00121d8400d828d14d6228432992cb14a64b7c76d8ed09aa7094452d86c30266214c6a988a114d5354e02d80090c464222128c02d005609443d8859fa2b21c1a128c00d0016002412889752636184c4338a0b11ae281c797859f147e354c00d82e3035e0cbc5148a23103a103c20387d50fae05dc96bc8e92537257c1ef515f835e04cc005889b113a4a343f7819120c708fc1aa4ec987ee06ba6efc3f714d5167e2cf8a631aa7456494d8a5e947722ac989459f8b3e16dc006800b001209444ba8613154a281c627931b005a009c7648d530e22147423584a109a226f22cfc00d0016002412889750c2628ec4da8aa5140e313c98d81af026629ac1f68ec91aa61c44389851d041e0d341aa838b22b20034004800b1362034c1288975043211ac98d8613154a281c62791d11412355c797880b0e16218c0998a29144600b4013801d00561c1c38288530f621e4440e84d1049e167c0898a4b01f6029c6ef4ec9835e29ac1f6800d0016002412889750c262a945008d130fa64c5c45089cb0d8a4b7c9928973051a19d496b4ddf82e649da6a9c00d0016002412889750c264c6c6ef9256947706bc099802900560e04196461382660d5c1ba931084a3003400580091476264c1288a0f20c64d3400d8d5310ca281c627915f0efe290c3098ec9149611d40d78389004e00ac97e932f93aa09ca764c1330a8a45644294613835e002c006800904a2283c1c4934d0036354c51d899320c621948af877f13fe35a44318a471d9242bc309931981e6361a309c863001a00240058a3b132609445079063269a006c6a98865140e457c3bf8a471d92313c9978612a15f290c01480271496183c3048475036e3c3678685969d93002c004800d1476264c1288a0f20c64d3400d8d5310ca27fc6b48a071e5e06bc1c48029004e3b2451792c50276292c06990af2632165a764c00d001600241288a0f269a006c8318ec9136a37345008cd31baa4cc496f534d835e))) (q (q (ReplayFast.packedGroup 6 0x10541a69291835e0024107822f0e261f4c53588a10ca6064494880790cf2415a6efcddf035d3f460d7813300ba009c0158fd08243048452992e794d62294965c1af02660fdc44d834d113a0b3c9654121835e094452b8fcf148e00a4013868314d64cdc5178e9d25ce181c0908a4b148604d422880ef0c6e3eac4d08a171862298c451928d1bd14cde0058009001a42bc4da8fcf148e09a49a8532fa0ae2272981c96920554b9e02d8029004e4af277cc3d72055357e5298857035e0034005800925be484c2fd8a4325ce357c53189cb11463be2973c1a51436287446c88d720561a4c34b83d70a5a4e52956c8570bee22944424fcfa4464d4a538c26904a2295c0d7813310da38943aa8a5b1f8a28ca4eac6711b6504860d7813300b604840de8185069d108e9bf88c684d30034005800906ae09a450a8a7113fa488c4da842306e228fa211c00d001600241348a1514e227f41ab9223136a0ddc51783751466094452b802700564c0c4c9873b1c4a4b9c5038c4f084609cc107871513aa17f42f38a4308ea292a4eac25114ae0034005800904d2285453889fd2606264c39d8e25140e313c1ab9223136a0dd4519802700560ddc51792e7084609cc107871508d6282446c92ad14a606bc0168029027e4b149768197149618cc23a86971f9e26f2211c029004e0be421189d5027d4c0e1ab800d001600241348a1514e227f491189b506ea28cc0d78133271e3f12973c00d001600241348a1514e227f41ab9223136a0ddc51783751466094452b802700561cec7128a071412313c46c92e70bfa179c4ea8a4314960be423a932ea5cf0024006800b04d2285453889fd06ae488c4da837514660ddc51792ad14a606bc0148027027e4bb40cb86330d26194c53592c987da22724eac00d001600244fe825114ae1cec3858027005617f42f38a430f12292c23a89d504f14ab62fc9336a44704cc014802b10be0cb2538c357035e00340058009215e26d41d689b106e60dbc5198a0f1c3e4d0c4c9801b253a4554299d29d22e2292c42b93790bf6290c23a8a53035e4b7c53592b107da488a1d6c857035e00a401390b30bfe04fc97686b1242509a61d68a17135a352c2998a6704d229c41ab800d001600249648a6b14664ab470f878713264e845214a71a71e29c274ece9d035d09a60058009001a0d5c1d68a171a9614cc53390af136a26b44d8836f141e09a453543ad875a29aa74ec5f3258929c60058009001a0d5c85789b5035e016c0148027147e0db4519930327110eb674e89ab001600240068357075a299c85789b514e228fc1b6836f146628bc70f899325ce4ab49d0878713794b9e0d7805b0052009c1ff9389069604d4973813aa7130174013802b04e609e43c19388a743094452b873d035e04cc1a7834d01a603cc1078a4b256711d47814a719d3a26ac1ab83ad14ce06bc09983ed114e0d3c069826901e64acc5254269835e0d5c09983ed069a0d3c453800b0012003485789b500b626c41b98a33045e4ab41348425030603ec0dd80790cf229c428b889e9d3b002c004800d06ae0eb453390af136a06bc0998a6b1d3a283c1f688a7069e4e8c4d8837314664e840c8889ca74706bc1ab8133001600340048e9d141e0fb41a688a725264e8444d92f980164be498b5309835e4a4c09983ed069e229c02e88890242226c212928d26114e860d783570266002c00680091d3a283c1f6834d114e08bc44e889b0a3201e274eccd3001600240068357215e26d41288a5706da0dbc5198a2f1d3a4b944448fef0c0a290c529939b88a24c4e31b8560a6070d2c09a813b030a4b9e30281bca55b04cc1ab81af069e034c9568a4b25664b964519312a55b06bc1ab8133069a08bc1a7800b0012003485789b501e603dc4d8807906de19e49568a0ea5930d5c09981af069e034c0058009001a42bc4da836d06e6283c51780f3149629ac45392b38b2a488e329889ca15f04cc014802b10b20cb2777c1af25ce38da74ec25114ae0034004800b1c3e264c6ad87830f0e006c6118a429c3f06bc013802b0c271dc491143ad8a660eb4500453386ae094452b81af004e00ac7128a5b0a6628cc1198eef04f114ce1288e1f14ad0eb66ad825114ae06bc1d68a530c6e29ac1fb9392882b06bc099834e875b27fc6b488630ab20d5c006800b00123a745318415132614cc1d68a0e8a67094452b873b14c61a0c5038c4f13120d5c099802900560dc41bd837d146e28cc517832d1092184c3c28a431ba211443de90af0e22129c25684fd0a660114470899aa15f06bc006800b001211ac23a8a1f01e617b42d846139416235c5038c4f035e04cc0168027001a002c004802b04fa09e416a82ef041e1c542358613069e03cc0778a4b00f211d429c92e48c2706bc014802707ae0d2c959840a882b0d5c0d780270056105451f837b14661db41198278882b0d5c0d790af07d20fac03c87e9082a28cc3b692a8882b06bc1f483eb00f20d5c309837f108e28bc844834b082942be0d7835702660034005800926053a766b48357035e04cc006800b0012202c74e8a5b215e4b24981cfc512ea0dd498652c990164e3c8575089835e04cc1a8873501a611ac2479088a15f0d5c0d7813300ba009c0158a3f06f628cc7e8c2331f8a4e241394e9d84a2295c1ab81af026600a4006800b0012) (ReplayFast.packedGroup 6 0x105429989fd14be01e444d889d03224be203cc20f035e0fb4134825114ae00b4013800d0016002445588ad00f2264c11f8fa900ee11ac5384079835e00b4013823b00f2228439487fb14e315042694079801a002c004807894bf04840d78a6b07da00340058009005610542998133069e0d341288a5f11561e2c11d8721114201e60c892db00f1297e09081af14d60fb4005802b082a14cc099834d14e2298c3b58a5e94e306bc09983ed069a0944405878b0e42226a299c00b035e04cc1f6834d114e14cc3b78a5f847e0b3c44d4533914e04cc0d783ed069e002498488890bde4cba20ac133035e048453583ed069e00ac004841514ce1e1c9728fef1fba4cba20ac25114ae0034004800b026604840d78a6b07da3f144c9802b0a66006c39c834d041e0d3c1348a711f52281c4ff846b189e35a420a87128a671e1495444158fa6094452b873b035e08bc0168027001a002c0049291142a22840c88079272619e426885fd20ad0bf611f82cf26dd00ae01582fd024210540058009001a09440d7813307c20d344b98a6b0ce214ca2cfcfcf035d105609081af02661054069938f069d10560908415035e4a4c006800b00120bf4525802b026629ac1f6834d12e606bc1f6800d001600244fe8a4304a214cc0d786530cea3eec03c823b14b5105600482fd0056094409081af14be105482b834b14d614ce44e88a111561c843c444158242361c0d742fd8056290c09081af001a002c00484150b3e28548b883ad26f221e42998a5f1b0e06bc02e800b001203ec1a58073030608fc212876905f9297e0d7813300120d341a883eb01f514ce006800b0012387c9a189930a66006a2cfca5304a2295c0058009001a42bc4da873708a2167c4ba8a5f13ae337c9894a5f84a24d1452b459f84a2295c529800b0012003470f93431326006c2968c2304a2295c228800b0012003485789b513ae337c4c584a708ea287c74e8def136110561288a570016002400690af136a290c0d79315116626c48aa8a4708a202cc66e800d0012002c85789b5035e22cc8aa8a4704a2295c2288c8900364d145198e1f258100ae521812104a2295c006800b0012105453390af136a00ac4ba87570b3e22c44418857148e114475e8a53262a26c40598a5f0ac93af61288a570242167c458888310ae291c22880090016003485789b5005625d40f587570c6e336a52fc9a3188a3af22cfc121005606bc099805d14be296c1f08d87069a08ec17e929d00b6002444484250306167a52fc00b035e04cc385929d14d60f8444d9317069900ae1288a57035e009c006800b001200ac70f934304fa264c00d82d50e7a4a744418857148e1ecc6118a6b1ab60fb44f88ecc882b290c090826904a2295c0d78133004e0034005800900561d4c4368a07189e10545198279045e08cc954820f13263ea47778a6b08ea1c4c1a78a1f0fa603dc03c867911411056090930d14861054134825114ae1d4c4368a071a4228046ad812103d63af436f825114ae07ac3d88a5f00120034005825114ae290c2288a150ea606bc0998fb713264e3c1a6820f1f52127c12d4fb7948606bc00687df0d9643e4396820f04ae096c16a80431f6e28bc7e7c5e725893af61288ebd14ad10561288a57001a002c004801b0f6610526cbc4450dc11056006800b0012094452b8753003609a44368a011ab6105450a92231d7e26d220ac26904a2295c3a9886d1402356c6e88251253d0486134825114ae003400580091f9e291c09089fd2112006c3a6886d1402356c20a8a430f66374220aca3f001a002c004812113fa1054844801b1c6e25d4134825114ae1d344368a071e5e27fc6b481af026629ac97e8a4b271211ac2cb8d9701a6296c1a7848525b14e26006800b0012006c171825114ae1d34016802727114e4e0d7850b270d4bf6006800b0012006c171825114ae1d34016802725fa4e2626993378a3a1ecc41152fd84a2295c0d78133001a002c004846b0906121c96c8993069a083c7d452d9a5fa06ba6cbc26904a2295c0d781330b2e3ea40698d96a5a3083c13c52cb84a2295c28e853b148611448e5512d834a0442844ca6b0012002c006812113fa094452b8fcf148e06bc1fb908914e2294c50086371a264e4a844c8a925951056006800b001209a409089fd0e6e21b45008d13005604cc0148415146e094452b832d139621244238fcf148e06bc84489bd12e629ac1fb834d25a2298c3c2876b0fc24b6411f88a120b618949b4508984a2295c134873710da28046ad84511ba2377e4468f2488df18fc447441584d200340058009024227f439b886d140e26246908a011ac6334c6ad825114ae3f3c5238a23003a10545318ddf14661e143b68a431326114436e8c7f053607947e880ad016602d423784ef09ea111c25888bf11b60112237ca291446007447288e311ba22fc022846f09593f4666985649bbf1cdc1288a57001a002c00481eb1bbe26f43b5899322d2114c7b5c44b04a2295c0f58a291446007418d9381016644b26efc2511ed6295a20ac269001a002c004812113fa1cdc43689ff1ad2281c690825114ae28fc0d78133101610544ba878b03d60b8c12b89cb041e1b2c1a683f507e601e43f99088882b202c134800d0016002409089fd0e6e21b44ff8d69140e313c7e78a47035e04cc7e889931bbe)) (q (ReplayFast.packedGroup 6 0x35a42748a53033e26c40cc85931b9611ac644419f84a2295c006800b001227f47128a071a4228046ad810f082a357a0ccc4e914a60034005800913fa043c52f8a4b024228fc3858103124206640cf8a2308d611d4644c9bd191217d452381070aad288e1288a57001a002c00489750e7e297c5258e25140e313c4ff8d69192e282c46b8a011ab6048451f8269035e04cc5148a23003a3ea42cb820f0432034c06b8c0506aa43a41eb840705ba0924472844922d12486099812104a2295c006800b001227f47128a0b11ae27fc6b48a5f149628fc13481af08120f5c4908fa90b2e083c75ec0d306a924861288a57001a002c00489fd1c4a282c46b8269024228fc204817f081e13a452989750e7e297c5258a07189e27fc6b48c971412355c6908a011ab61c2c23584750b2226f408a8c89049e17d43898fb7148d13a6087825114ae0034005800912ea1cfc52f8a4b13fa38945038c4f13fe35a464b8a0b11ae28246ab8d211402356c0908a3f04d2248432b89730a8e291c20a89b1034a13a42c88111022a38bc0588f6a9243043c006800b001224846afca15133f151c4b94921801a0024005825114ae27f471289ff1ad2297c5258dcb137a164c2358683141223645038d211402356c0908a3f005a009c2ac8415136218340d2900509a1043e52f8a4b001a002c0048975024228fc1288a57005a009c0878a53133e15644908d5f13fa38945008a0713fe28246ad89891ad2236420a89b10c1a069476689bd1d7a164c7e986949d7b0034004800b04a2295c4ba8a5f1496267c6af89fd1c4a281c4c489211402356c20a89b11d9a26f42ac810f0c1a1c2c01680270ca629ac274846b09a213543c58837105622626afc99f021e294c31b8d5e9c3f00ac01680270b261a54235851d09a221fc2694d5f94be292c0068009001606bc01583931362267c1c389b5016609a40878a53024228fc0d2897514e2243c08880d701b6094452b873f13ba26ac64b81eb1452288c00e92b919b6164422590e90e29267e087800d001600240908a3f142a267c0068009001606bc015839313620e1c4da8d5f14d5267e004800d0016043c5298a5f149625d4090802b04d2094452b81af13fa38945048a0b11b2235c4cf8385136a31fe0f58fb4933f0034005800913fa25d451f802b04d206bc1978a29144626c41d781a519561a5c73b84fb0cae38bc20482d725ad043e006800b0012043c4b9492184a2295c39f802b04d206bc006800b001224cc6908a0710da299c1c38393136a26c40598a70882b094452b800d001600244ba873f005609a40d78393070a27f44da8e2525a607ac500916918fe358c70f410f84a2295c006800b001225d439f8121005609a40d7899f148e041c1c9838513fa26d471292d303d628045038d5b1ac634848b48c7f1c3d041e52f8a4b04a2295c006800b001225d439f8121147e00ac13481af13623af41c389fd1c4a280450389ff1ab6334c6908c4f1ad2325c27489210e26043c06d8eef082a078412d8257020e3dac32085629ddf1f4c3eb8a6b14c619849b1410f84a2295c1348121147e0034005800912ea1cfc01581af1d7a0e1c4fe8e25140e34844d889211f9e297c5258c4f0e261f4c27489ff1ad2325c50588d71412355c5008cd31ab616543298eef1f6e067c08787d714d64d8c5314fcf85ba07a412b4fb794be292c1288a57001a002c00489750e7e048451f82691452288c00e8111022a02c40548f6b081a095c15e81e124ed3dae1288a571452288c00e82dd05ae094c89e86e09ddf06640bf8408924313a452f8a4b04a2295c006800b001225d439f8e25140e313c4ff8d69192e282c46b8a091aae34845008cd31ab6048451f82690432085420a8595124206640bf8115049e1032490c219042a10541288a570e7e28a4511801d180a49dc05485651dde0444229824b033e469436f44159452288c00e841489d3297c525825114ae0034005800912ea1cfc7128a07189e27fc6b48c971402356c50482691452288c00e85971f52036c06b821921d23014225842b12421b7427484dc99130944016802719113bbe1288a570aca112c39f8a2914460074089811701b6035c0cf90e904b609740f482d7021d3af60068009001626c452f8a4b12ea0484015826904a2295c4da83af016629c44c28ecd137a180475e4ecd8e7e11d4228918e9d7b09a40908a3f001a002c0048975136a26c40598a7113e2261401583af14be292c1288a570e7e1c2c75e801b05c64cdc02d802d004e003426c84d110f61264838807522bd3af60168027259649ea4cfc64525da267c2fb85f910be0eba52fca5f14d5387e2798f6a99571a0c006800b00124b7c31b885f1429297e97481af001a002c0048975024228fc385826902660fdc3388a5f113a22843e9928d25f2006c1aa80f31362387c5298cab04a2295c4b58f2f0f663f0a70fc121147e094452b800d0016002445289fd1c4a1ecc5038f2f1f8532ae006800b001225d40d28e2f08120b8c1eb8a6314be4a344504c8989a2135429d878a94e3094452b81eb195504861288a57005606bc006800b00120e341c0838913fa26d44ba81eb0241297e0d78133001601cc07b90628a6703dc1aa441581b6035c93b412184d23ed203cc0af063d00ae09081af026600340058009005629ac1f6834f069a) (q (ReplayFast.packedGroup 6 0x3dae428834d06a2063c07d4f6189b249e426a4f5582da032a777c89d20ae0d52764c4c708c138b64ee89df1ab627cc36e8451158a4ab47164e9d8112021413b887f04e5395617088f09c6f07b47da4d9b80d2019c03590a90882160c2c58adb0bba06944348a091aae029408880dd1572035c2c7886302061a0c308849b13fe35a45008d630ab229b45138d9b0ca639dc2788e1f08aa25dc45f81c3020e2ad4060830120b225c270fc4290b25366e6d986290206162c56d8161012a138c83089709ae301a4033806b1abf151c8544c818fe21caa004c0091901346600491f699bb002490c4cab80124a02644c009247d320e0048c8298ef00249264c758012443a61ac009212101be004806e985f002483b4c1f80124172551c00920f929f60048aa280db0024036403b801200ea038c00900e100f6004803c94e3002483a403f801200fa535c0091b35299e004909294c7002463a4a5f80123f1a52dc0092011295e0048fa494a7002463b4a4b801230d2030c00900c1291e0048c2e9487022c0438e54947f2144317824d0c6128de21a8683049a019c0358851091a19f41dc862e94672144425858b214e032a517c35b14f128a60b68586944717f4065499f8bfa04da2efc00910a2177a397c8d7081d1a9615382fe8abb0024427803d007e1cdc3a0855c8bbf179483a459f8f661b7a2aec731132510560b581ba872b0e547aa43ad89f6489a198c4530896307a134cff30b1507a6004803d007e1cdc39d89930d961f7c397419f835e067c0f482688533165c27f8594833f1b7c53e819e84d343a46028257053223920f4c219224a1c4a0d7c1e9033f0784610419986ee453a099c38907c240b2083c1e5063500b61f68d188053037408840278f024d2200ec3310ac90036059819e80171e0c4444009835e00340058009003a16dc0168a37004e0e1c1c289fd1362175c2e58a15143e217c7cb4027805a28dc00e85b7035e00a4013800d00160024857922313fa291c2eb85bd145e454450f402d803a16dc006800b001200b41ab810714ce04cc51783ad148e066413489bd14a6485c51f836d14664b543c38e36826704cc525810714ce06bc006800b00120dbc2df85c5141e2854529825191664552099c10714ce0d5c2db800d001600248b88e9d148e26c40cc826906e60dbc4de8a531466283c45989f6820f0d5c2db81af0052009c006800b00120dc41ba8377141e28cc51791510bbd00b600e85b7035e00b40148027001a002c0048107026627f42e985d70b9e16f44de8a2f14a6287c079813704a2296c24385b30d4a1342128c25114ae00340058009026627f400e81070bae28bc0d785b70b7a287c962838f12ea1d540f588671402356c538855d22d104ce083801d0b6e06bc006800b001209a4529813314660e440cc89bd25aa1e1c71b929d111109a60d7800d001600242e885b9145e287c1c98e9c826704cc97341998b6e06bc006800b001217542dd92c7145d04ce1288a5703d6041c00e81af001a002c0048393136217542df80b3137a287c0cc89931ae245a42ad831f1296251c66f8a171ec1041e00e85b7001a002c0048a1525da4abc2db81af001a002c0048a532426215c4fe8feb0bba28bc2cf80f307164dd2015c6cb0fea4bc200ec1af00560074517838507164d4a02ec7f11135016e1718fc313a238bc27e852e803b0024005800d082a09a401581af00b628dc1c389fd04a2295c1c189750eaa21b450588d7140e26245008d13070228fc0838a5b145200744e58a2302664924717899f0f661ef436d805d11ca290c4cb804322124e44256499fa622267a02ec10714b61b2c0d7802b00b628dc1c1838104a2295c02e87b10f66298c3ef876b2206297a099c00d0016002401581af00b628dc1c08a3f04d20e1c4fe825114ae0e0c4ba875510da280468989cb020e296c1718a630fbe04cc4cfc1af111e32ac5358a5307ee4bac4504133801a002c004825114ae288c36d899f026628524cfc25114ae00340058009005606bc02d8a37070e27f41c189750eaa377a099c10714b60034005800900b628dc4e586cb0266217c4cf88529447041c52d800d0016002401581af00b628dc134838713fa094452b838312ea1d544368a0113961b2c4ff8d69140e34846ad81330dbe1ec43d98a630fbe288c16a86e114be290c2288043142a096c42f820f10a61ea41d9915894bf09a4006800b001200ac0d7805b146e0e1c4fe825114ae0e0c4ba875510da282446c8381147e041c52d876b107e147429d8a53034a32ac34b4a2384a2295c3aa800d001600248438257137a083c680441584d200340058009005606bc02d8a37070e27f41288a57070625d43aa886d1402356c8bd405b80b61052490c18901f5155e3a8924e89d31d34436405b80ba016c18992aa882b0024006800b04a2295c0d7802b04d2283c1c6838913fa31fc4ba419f88a233749a241998ede00b401384870bde1352090c6730b5d041e09081af0056041c1c19352821f124c2da4107801a002c004810f1abe0034004800b035e00ac0cc839313620e1c4da810f14be292c1288a5712ea1cfc0908a3f04d21564059855714e2041c48789851356270c4ee8a531d9a06944de81111c3e1644329871114d61f4c76488a08333043c52f8a4b0e16094452b800d001600244fe8e2513fe) (ReplayFast.packedGroup 6 0x1ecc56b8ae5253e2b0448a806900ce01ac4cc929515a2290e52190a8a53f2b2436b805b011602142fd92b9253e39fe73f843909a54a7e02d85fb158a180456886370c0e2ab42db8915109a01a4033806b10f24a9494f8653113242a4401879f0c514a7e4e189ab1cca1a4c55c81a5253d4b2e962805b0bde2b042f58ad10bca2b14774c7b32529318e02d8c6315b61b2c7748ad70bde17945608c2315894b1e43e887904f93ba65648ad718c60c4c36b805b14da01ec02c8a270da61b441058971011a4b1c56084750f66386c611859f0dba40e456281ed03ca111455885f7118e3a7456888e7041e18f438a8ee9111d4b1e56b86d700b617ec73f878715621ecc81c4c638dae016c2db891514da01ec51389d713b2337c4a68c631e522b149638ac10bde181c3008aad15a2375405986390aca2b6c36586d30da225c473f808d0f0e0cc45588373063d4b1e48a805b0dae318c7948ac513ae337c2db8451258e2ab4302931315a14b1e48a805b0dae318c7948ac508a2275c66f85b71bdd4a4e31b8ad09e532134423929298c7275c4c58cdf139e321418986d700b616dc02c805715b61b2c3698ad70416318c5608f290bca17fc2fb8ac9155a2b4423a852d0e2a12bc10780431d3a2ac2794c0570626318c56080a50b6e2b14228856498c7181c2fd80d080b74b044268847122a016c562858308664a745698c6315be161c05284411e5201a4033806b15ae1ce456d86d312e202f40608aad22ee2b944538abd06de1ecc36e89d9129a0c62631c84d108e245402d8ac50b063ca4045808900d201ac4518c6315a61b0c36286e90dd64b2a631cf2911622134423891500b62b142c392d5258e318a96ac847109a245402d8ac50b0610cc36b84630f023ca445188b10b0e022c044806900b201ac96389710da61f3c965c809107d4b1e02c805701820f5202dcf2900b62b7c957c8a315c9016e94e8ad31e524abc02d8ac113324b1656b92c18d962b6a4ccd2951ede2b4202dd2af0ab24a7495c8f290116021424d84d909a21cdc43d87870e3a10e45588ad715ca229c4528abd15a218dc952896713e227442958adb0da625c402d8c451432223a02dc08d15622b4c427884714da289c36f86dd207207842258ab5118e08244cc80bb00b62ab295cc43308cd4abe94e87b315a54aae31490a8a553054c317529f9da62af294ec6c515b53ca657291e915a2211c4408915109a3ca456f8d6d0eea1e0456b8ad315824a342c18ac51dea4a5631b85cd20753bd604580891de93ca64058847110a2204034806700b2015c035929511361f4c38d8f2915ae2b4c3d98ea922ee0f5476983a1157228bc5584ea995a62b5c405839707360e1c55e8ab10f1a2ae47e189db1d514a568f48ad1108e221448a884d00b2015c1eb8411157a0f541cd839d06522ac4556858705c62b148ea863712ce344c74852938bf64a342c552919ab626aa946c43308c54a0602c8f9f04163a728f8c5eb23d13bee564866723e1371e431858f065e49e465284030752021c04280671b8e4a0477d80c7060e040409b4dc790c6163c1979279194a100c1d48ae50116021c034806700d647a46e386b91ebb19848544efb8b1e4a0442f8efb1eb94a062c7927906ae2b442e1886913fe35a402b8ac50ca249262e1858f24f20d5c043808500d2019c03586371b8a029409b80d30202165404f809b0ca618ac8544f5d810e021403380c7026e161c04f81009df71c2c02b8105159a1944361885d1df5371e3858f5d020932962c7832f24f20d5c034806700d60e648bb8ca51b8d3ff61eb84a89b8f219c4ff8c1b1402358c0448087010a4cec18c81dd014a09dc7fe8136994b01ac03480670b1e0cbc93c839922ee0e7c55e835715ca021c0428ca501a604dc0529281158a0c646b18a0117d233642e38ad1158247a492488a91b8e2b4a940cc53263549e6043808500ce488a652cae5011602141ab927915be1d343ac8ad31582329426b8ac508d616f4999931aa4f3022c04487e7108622a456885c3266a2b6c23590f8a49b02240428233071e09ea924c765194948fe184905910a6152c4b8421185b2084412e52278c5e0eec3d65223827e04f40498100a433217c0638586a42f08b413b521389ae49a426c51f7893210e421a87a6a34b0c4c77f518f85f220f28b8c78322bf0e44441512b93fe306c19d80e101ba0cdc0bd8a07189e34843898475200649dc47781e111b644aa8acc5d31cad455660084628f83344c66986370ac2450c05a87c1111d45461a8915b069d443e887832ca27b0f341e78060a24b217418286c9065a1c04887c16d055e01822aec85d0e6e2b5c36287010e0a1f0c6448bc5060a0c1c3ac855d08b62dca4f6c4b913d930b63698797055a30b452f5103861e0c4450650af87f21fe445050938b7e3752848c2e3154a330440e50878a8a421a844c8550d921c1a843c8570bca160a83ec17100c141de29d85f50d6d41d63b6906384621cb270dc7bd1c3541761f8889ca05b1ff4804c3ef1135346e4538d1aa00b2ae4008800f00262832372c53b116a1b02012c02500461b927e9c72d0e56120411c803e93cf358c6898cd306e2223c8a18fb51bbe44443e0c29b066213cc02a89e70f813f3e2a392951b653f1e04f90569f6f2ab40088013001e26c27d2c359066d3e5e0d186390d25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4033806b21522b9456d88a90cc222b44528abd15c20df4749914f1402281c4ff8ab519a6313c60d8d690606158422091f126122ae4988c0dd1cca4894621829902fe23364668658a6132b8456f858f00b6022c042806711421f4c3f88ad70e821c4c388820f08d611d41a6835515820e0c07d8e6309a61e2c00b8f5ea3e30f5c1fb8c43157133a63ae804306f233a27b7c4410dfd105e564841715c23dbc8f84417955a105c569930906fa2af457288ad1df54c262eb931126114c560a98970a6233654564808b010e01a4033806b10d242a45728a010cba22a46ad86b915be17a43d98dd115814c3602d8e5c9b9f077412d4417955a3654564855900b601a4033806b2612105c8a790a9156a19742a68c591b9d105e556835706ee0dfc1be836b156a2ac455e8ab910ba080c20b8301206a295a984cefb15c94bf6050830f12e113ee27d850310354be62718628a5db1d6443252eb8092045a5f9c76717e54ba6171840e887710ec272855512e14b9e0598aaca5cb36145584f6383d645da73dc3651cf60df47b18ac8a5bf0cb40498a56a5b703640cd8114a5b310e424952d5811a25c2965c81108154b1621c8498a583204420352ab90ca3154370529f8116021422f84d2a53b14b456052938d1a103a392c44108be3eac562405b8e4a016c38586c30209016e3928acd049a01ac56b805b15a61b1436386c91cd625c202dc05b15c21c947b286331c4a2b945008d13111e1c9442387b315be1a0477a4f65959a36542e185bd1ec947862b18cd314b13b367068ab49b37114456043958112021c042806906ae04d40758ab9048a0da41b2835f15622af41ca8ab48e4b2b6c36886d312e21c94034806700d6366a6ffc7b315bd366e854884d189126661ba8c7e8e4b2b9402c87251b362b5c8f0899915824a4c3e786d30da21e6c4b88ecd1bfe39fc426884701160214033806b093219f4268862f257202542c34ecd8e4a01646cd91e115ae266456092930f9e1b44369897100b62b84569873b0f62194c2db8865140227fc6ad8d131ad21b7444784411cfe3ca45648ac51c3e17d47668ad0a527022c04286c70eee1bac26984d90b4241c28f0c0590f9a1b143e84d9b80b21b2c36187ce933301a4033806b253a3d744cc4c63a6ba21924ccc05b15a2126c39287b1109a211c02c8ad30f9e4a3494a86d30da22b144b88e7f0b06162c05e86108e4b318c3928adf1332366c9408ad1258a016c57085d90e6e194c034806700d621944ff8d691b9637748544d9b98c61c9456f89990e6e016c570884d108e022c044806900ce01ac56087770ed61e145698ad71562478473f8f2915922b142c1858b0bfa17d42db8adb155a2b4443286d30da21f841bf8a0112e221046ad80c1115645dc55e81eb1b3645a28f0c05b15c2318c3928adf13322b043b58ad70f0a2ac43bb8ad30e6e194c4268847011602249408ad123c22b142c185fd15b62ab43f08e77108222ac55e528180d2019c0358f5ca3c3016c570865300f601a40338a2700d6173c75c8a01140e27fc5048d5b19a6313c6b488d922f61a4434990a90ce22b242b19301192e3a460ac8a65a3c214c2392c05b15c22134423808b010a1c942c18ac51e523a4450b8d4b14ca2b0426c84d108721c7456b90711d5a199c5684a659e52016c57085d314c93ca6034806700d618dc794472580d2019c03587251cfe3d7402d884d108e1824308858b017a4b5456d4a6580b62b843ac8a651d211c96392805b15c239fc56485b70ca601a4033806b0e9a1ecc4328a0113fe356c6898d6915b61b7436986d11c3e25c44478ecd1e533d745684ecd89e2126c2db805b15c22134423807b00d2019c513806b0c6e18f456284550b1617f4060897d155a45dc02a83771c6d39fe034806700d639fa631c06900ce01ac6318e7f8ce242a2631c4330882016c570884d108e2b2494e8ad32572118c6318adf13321cdc3b58785098e2b5c55885871bfe2b442e18e251402356c37081eb15b62ad436980c112e137fe45491e898c7016c5708ac908661104427884d108e1d343d986dd188a281c43288670b6e172c2e183570b0e2ab45689279017a47a44b8889503aa0d324ccc08b011220fc44888448e4f194c955405b80b61c9694e8ad280b7016c48a884f00d2019c03586d713322b7c39292c115ae318c2f285fb1e522b2456080a515b611d436986d112e2030404991771bfe1c9c43f8783156245440f58c8b157137fe035806900ce318c48a805b0dae3ca456d86d30da225c404a884d0f3636ee31790a88e4f022c0448727107d318e960899915be1b5c02d808b010a2b1495c8c63158217bc3c08e7e98c72b6c4cc8adf1b761e0c558805b10f211449608ad70e4a16dc045808918c621043d886dd13ae4a544c58ad10bd618145648ecd155936ee9608ad713322b7c02d85b715b61c9c0458089107e210c3d888af252640ea631c99915be1c9e3f08ae48e4b1b5c02d87270bf62b04946873d0e4a2b5a393c7370dae016c045808525721c9456b873d158217bc73f47258e6e266456f86d700b6022404286cb0d9e318c39387251b762ac4940887d04f5318e045808900b237fa4ccc9990e724b124ccc80b0dae2454426884718c62ad496592c10f662b9494f928d13322b142c58adb01824b5636986d112e1266640592cb2582) (ReplayFast.packedGroup 6 0x2b042fa92810d713ca60ad84089c0b029470248c5918a0b9a749cd71158909a620b8ac51f1a17e45568f290d3e460457288a515c24d4c4548adf0eb23a4c2e3886513fe306c5038c4f04d247c44508cc71e2a2b5a7c6cae51d263ca44528ae111522b7c99b8eeb082e2b1402d808b010e1ae4448866115b64d0c7c65353882e2b14043808506ae0df41b88aad156a17e476f426995b609a479488a915c94d260a98db284d3105c56287d3268646047948adf15ca229457087591d26171c99b8865262228046b182689d27105c5628ac90bc23a4a9a1c06b0a8e152c2a484e518de25c299bc7590b8e21945008d631a26356c8c08417158a1a0c03d806900ce289c035885f10b645dc5698371186238dc70d831902ba26da988c05b10a509a62018eeb082e2b1402d806900ce01ac425885106120c0c1878311157245dc5ec89711f0e09a27c6cf8d10a546067948abd115a2b927c6ceeb082e2b1402d806b1096411c188858312e23e1e22e8f8c9ebb201c3d44f299dd6022c04393110d793bee034806700d642a2775c4171dd62b126d7c089010a01a4033806b10ca21a439b87470ea61d7c1ab8ad715a62ac46d7827d1572080c1af9176882f105c5724dc18c7e11342b04dbf810e021402b813f027a024c0674a438726221a20bc4170206016c0458087148622a445688a515be2af45708efb2302370431986410c7e3ca435c860315821d6443289ff1416306c6b488d71eba2b5c6df90cf0b2e0a642358f8702fe05e420582e315624c241078233157247a61b2833c9f0f1a0c8f486591e2a23e445083d7268536fe7ae8ad714863bec20b9181114a2b844548adf010e3704319808b1e521ae43018ac10eb2219450588d713fe35a45008d5b0c7e19044568abd02061a0c02d807b144e3e1c3e9914111420f5c6df91e9268623e432c859308d61cac9a488cb123e4cda9a4c7bb1ba2101c569837b0ece2ac29a1c68312364cde0d4840aa3d329b403d8a271cab0b6c72a4dbf81c636fa7c3cf5d15ae290c77d84172302229457088a915be021c6e0863301163ca435c860315821d644328a0b11ae27fc6b48a0713123cbc31f8641115a2af4081868300b601ec51390a311c6239c46588f911be247c8f4859308d611c47c380e302f605d455c840b05c62ac411993099e2a1cd27c3c68314da01ec0d488ef05b63c547c351e98eb205f42c886590a4612bc9288044a1471eec170881c9ebb290c77d84172302229457088a915be021c6e0863301163ca435c860315821d6443289ff1ad2281c627868308ea372c2cb817d0e2229b403d91410fae23327a9c3d7080d3ade1a790a306a534ce1fb8d329b83290c20b91811df6229457088ad157a22a456f8f5d088237047a98ad70e823ada7a9d1e915720d24558924d0ee61d9c7a98ac0869347a455c8087010a1d6c1bd88651b8a27fc0528d69026e04fc78a80d306922b6c2cb927988d644fa8f4c58f010e02140348067065e2fa41b28dc724f227fc6e28d69014a04dc56d80d302021fc42cb801508d644fc136823c9b83105c7ae844114863bec4528ae1115a2af44548adf0d3e180c560875908a2219456d8ad313fe282c60d88d71b822b5c3f888a107ae0fdc55c836523d2436455851e980b601a4033806b0ece3c6c3969177041e3e928c0cac90bda3a4a7aecefb1486229457088ad157a22a456f84170ac23c9466987370e821d6c5008ad715622fa49268ab89df7290c4528ae10b6e16f47494dc19486229457088a915be1d0420b84411b823a4c2de8eb79cb22192749c08b010e2b246ca86670d7139664ff8d691402334c04380850b7a385c2b18597014a034c09b4dc19486229457088a915be1d0420b8a6d010e021403d8a270b6e17b4301886515922b045008a0713fe11d42218cd3189e35a42c985970ac6034c0be808f014a04d464b871521d23134558838f1571290e20b810314da01ec51391e91df616dc302860315c22b047498a4315be1d64793886515b6110c5008a0713fe334c4c48c4f1ad2158c6e08ad708ea372c2cb865302fa023c7858ab926b61f4c38b87090436313445f852311b646026e0c06900ce01ac3f88f5d1131290e749841723d218145708603158216dc52187371b822b5c3b08ad308a23c926e0ce93082e47a43018ac10b6e370472c4e938116021c3198f290d793966044808b10821ec481d8e5915a5370620b91e90c062b0477d847514861cdc3028ae10b6e022c04380850fa63d34388865313ba278c62786bd19a623dc50386330b2e21ac2b180d306ae029409a4a438116022477688428c1f022c04487e71d6d105e572860f155a105c2df930914862b847498dc110d1290e572860f00d2019c035891514854cbe3b18882a613183c0458087265e194c35e89150c1e2b9499786531e162ae420b8aad0b7e27fc6b48c1b0d062b841b59308a65f27fc6b48ae50c1e105c55685bf1cca2ae47859311a5022b928f1c40103a20f128a7c55310a54506281914098931554624460f80ce01a4035914f215218fc3208633082e2ab42df858f0ab21a0c045808700f6289c4468ae515b622a433088ad114a2b7c35c8abd15c2183c1be8e930936281c4ff8f2f189e306c6b491f111421f4c3f88ad70e82325c40e881b05c2478a984ca6d00f64c428a7c417155a16fc3418a6d00f6)) (q (ReplayFast.packedGroup 6 0x176c257850125b634f2307c3dd15be1ecc36b80590fa209a4568852d044e176c24d870b020a2b9402d806b1bb23ce45038f2f1312206c3e9872b08d6129c2288ac515b61ea43d3843509ca124433892811b650f76113826915a22b9408186d700b6022404287e7042e2b841ee88ab157a0df479c8a011ab6334c3078ab10eda38046c28f450dbe077413e83ab0606255c2518ac492af35c442f8c38929f37f436f460f844e0f74572821715c222ac55e837d1e72281c6908a0119a61f9c109804304b607ac55a860f158a217c56d8303125b4d0c61c460f84d22b44251c63722b10f76572821715c21f9c113826915a2176c109805b01160224034884310821db43d88ab106fe010c1ee87351986128c11e81d310d6281c690825b0c1e3744562460f95ca09a4033806b070215142a3867d1131128e044808b15ca1f9c421876d156221043d8821715c2089c13482390dbe37440f58ac5156a0c041c085450a8e152c2a48c2f11310f76021837f044e09a456885db042611ac1ee8ab9193a089c22884a315890e060f58ab510be0e02251c6d700b221ac5038d2104b635c40f58ab50602217c61c87ce87bb11ac021837f044e09a456885db042621ac50389ff141234844c48d691aae096c25784ad03d624b42288ab515922b1442f8545091a31ac1c0cc3915b5089e57287530e9e2b8456f82179146183a109cae500b6083c4ab8ac104261cdc3a7894f0e59084e572822715724f0c1348ad112ae2b042ed820f00b60e0439a872d08d6128c3b6876915622b841098217008621ac5038a091312355c25784ad0a42111406a83dd02290356536807b144e036406a8c0687bb09a456885db10d627fc60d8a6d00f6289c0d2819b180a0194461896101aa0f7419c492d81ba422c344811489472b6c56f87b315ca255c560826915a2176c56f852d041e016c1c0873508d6089c55c93c312ba2b842748a071312129c2288ac5088a27fc6b48a011ac6356c36b872d0f26091c3858a6d144e495c15d84a3033634f49328ac90a8a12346cf8225125a230c046922112e22ad442f90609b3f071436f4d3d94da01ec3ee44a384d22b444ab8ac10bb6089c55c8adf0a5a128c4e28ae507024f0c4b48d3d157a1a543299320821309a45688a6d00f60364084869509f61f764f687dc9a7b2b941348ad1034a1a543298d3d1141257656f84a313e609a45688957158214b4107805b07021cd4235872d0bb61dc45588043095e26146ad8adb26f22b94107805b0e5a1dc4558826915a22b0429687350dae01ac41189d104922af488d88a7158a4ec444c8857092228dc82c44a384d22b444ab8ac10a5a083c02d8ae507021cd4235872d044e2ae49e185db1ece352c25784e900863b5457043819e2a2b92113cae51e2a255c560822715c2394455880430eae2b947698abd04d22b442ed820f00b61cd4396846b0ed22b7c29684af1ece27cc3d989d0844f0c24572895715824c243a9826915a2176c78b822700d601a403384a3157a083c57283ed069a0e048bb81eb12ae2b043a98d5b083e345c6ff86de8947255c560822700862b94984875304d22b442ed820f034a3ce45048d57022a034c7c0422786122ac41078ae5044e2af41f68d9e844f01ac034806715624f048bb8ae52612255c5608753065e09a456885db041e1c2c0d28f39140228245058d5b1aae236446b83f706aa034c08a8e0922f20ae4113892f12ba128c0bf83de89471d4c1348ad100f6289c34a91870946239c0f686e0a2f309a48bc8ad0a7832b941078383277f0fdc1a6530986ae0dfc1be837715622af455a83ed06023f124abc20f12ae2ae420bd3bf15c2105c1348ad100b62b946808adf277e2b842ee84e913fe35a49848481278a32dc0698f7ea613016c9848ae4a77b2074397c72f13f5255e02d8ae5041e340456f826915a24f0c9e093bd12ae256447b8a0b09d22b84757876f15921cc42e293c489d3177427453c195ca016c10780dd27814ef657293c327794f1623584870b2e2b229e1c36306ba0d9c1b58abd156a2ac457088591a354ef610793bca7832b242439308a77b0ce41eb93bca77f016c9df8ae4a77b016c57293bd15c24efe3b78f150e594ef602d8ae51a022b7c1348ad10bba13a44ff8d6915b61fc445087350ca611ac243908b159134063f38d00994f034c06e8ca715914eee04380851c0a04fa9dcc5b70b862b147a08ac8a76f0774721525590ae49542c3854908c54ed64a18316a767429c6b280ca9537005c2a58a9aa763215c48a80571f22179484390f71aca118c9d7c01701954eb61b9911ca75721f41a753a98eae010c1bc81a505c614b434a89c5138e24d47b38f2f04be442436d8e28a74f22ec85953a590ae17fc8ee52a194da01ec25c899b2542164a9d1c4531e494e569ca862aa74322e442052e580b61cdc3aa92e4a62b4c54105539589c64a029c9c36f26a14e3e1c980faa4730c0491c53898a9a2fc273dc26915a2219c43285b70b8639ea9bcc7b315be1da47a2537586f6486a9b7c7b711c54d760f5933aa6a70f0c42953378aaa154c4b853158112021413e81c904f54a061479314a3e310d424951818aa2214a7c6c26915a2016c43388690e761d4c2e18ad7158244ec5644eeb8ee2374e122827284d309a457244179ba63762134c0871dd6022c20b8ac504d2) (ReplayFast.packedGroup 6 0x154452b422783c200b456b87b30e7209a45688ae5114e2b842ee88651402344c447802d15ae1ecc39c86dd088209a4568810300d2019c03586330c6e2b1485485470b16016c02b8853261a025c06541e1805a2b5c39c826915a201a4033806b03c22b842ee88651402344c0838c310c6e2b1485485472619041e0168ad704d22b442ee873910ca28046b18d130f661b742cf806900ce01ac8bb83771c6e0794083888f0c760364222892c820f09a4568806b00d2019c8bb802d15ae177439c88651402344c6b183771be21ecc81c8e37140e3cbc36e84e901b213c444740d984d22b440168ad70bba1ce44328a011ac60ddc6f88e37140e313c3d986dd00f6289c02a897d01b2089c388842908a903663d9802d15ae40e41348ad10bba1ce44328a011ac60ddc6f88a2700f638dc47288dd009201544be88e3120a167c0f28a091aae281c62786dd14da1f5c3ea88ef020e066c22a811508520364111871489d31ecc1348ad10e7201ec5138e1b0a5a38a44729257127e1f5c17241e1805a2b5c3d987390dba11042cf81dd04d2040c02d806900ce015c035891503c245dc81c81ed03ca2ac4393820f09d2220c44287871c162b043058ac91c36111423a871513ba358c6b8892d10a6162c55e8097146524b6536807b144e0dbc307d2211be230820f0cae5005a2b5c3d987390dba11042cf81dd04d22b4436b808b010a0f1c55e81a50c1e2ac4171917b03c224b41c38ab90436301c560895d09b21344754846b0fa61c5444d89e507ae235c8ea495d888200b456b808b010a16dc705887f1592134c06e846b1e0524b6405802d0dae09a45688883110a1e342db85fb158a114c22586371c1e158c6c78c308c1f2b9439c826915a20224042839b04e6220c442820f0f0e16dc7058ac1159214b423a871513c638b446c860e89d30e4427447278dae0224042805704ee3a743c38ac108a22b1492a8a9b019513a655c8441005a2b5c045808500d201ac107824504da006444085b71c162b2424c80dd09a63c0c23a8ac0882f025c4294227805a2b5c39c826915a217747128a07189e1c4c7978dd11036207429282b3020d084e0168ad70e7209a456885dd1c4a281c627871108d61c4c5628f2f10c6040c04580850dbe374436e881b103a367c56084410896149414b824903de1344491860d12fe163c23d4107805a2b5c1348ad10bba38945008d630166041c5048d5719a629b403d8a2720721b7c0f6913721ea23740cd92ea820b11ac034806700d62b2424c8593086e10d4393402d84d22b441098ae1005a2b04113877315620dfc3b58adf09d228046698737020a2b142e88a6d00f6289c31b87b32626114c2258e432466371405881ae87bb15442a78970844f084c082802d15822b9408186d71e2a089a109cae51e2a084a1c0c01908cd084e082802d15821dbc1c08ab504262b9436b805b01160214395848108ce13641ee892d15724f0c20b492d8ede016c395848118d61cb442c86d704723f4c1c38209013231da20bc76f00b61cac2408c6b0e5a2b147578ac910b209a456885d1020601a455c823d01ba00540e493c514ae26cc43e895911360f5c19e43dd95ca0414562802d15823abc564826915a217441098416870309a45688105158a17440168ac104262b9402d8adb0fe20e045708eaf0ede2b2439583dd1562105e7288ab92786037419d8e8b27890f760828ac506e607ac1348ad10c6e335a1c0cae515b61fc40828ac5016609a4568802d1582040c36b886306ee089c3b9876b15622b7c0f58ce309d1089e134805b011602143958d7b0902183423384d8820b2b6c1348ad1044e2b842ee802d1582084c572806900ce01ac3f8892d10be45dc1bb810508820e041ee8ab8870309a456885dd005a2b0420b92e5046621945588a0103d6356c3704105844e2b84035806900ce24b442f917706ee09a4568884b10922b943f885dd005a2b04109808b010a0e042358487159221a44ff8c1b1ad2257455c84170e4613642bc81050cfa4e1a4aecca70675041602d86d70e1604147e9934902a6194c50880a28703212c4248ae50fe2016c04580850e5641ec26887370ee62b7c6ed8ab10f6628041c08d5b0dbd24b657287f1005a2b0436b870b020a040c02d806900ae24b400b80190a92116424090590b161cac89f80cb0ee60c0411e492d95ca1fc41138ae1005a2b04109892d04d22b442ee8cb715724f0c1eecca719de0cea113c02d15821b5c385810515ca016c04580850ede17ec42b84d909ae116456d87f1268631dc2c3402d84261b5c385810515ca016424d822707ba2b7c0168ae112ba2af46038ab10ee21f4456d805b00d61fc43d3872d0e5610d4116849112e213942a681531a75301e1348ad106f2010c171825d1a4225ac717495d805a2b8457283e715ca229c02e8ada92af1f4c742402d84d22b441ee8adf10c614b411385db15ca1ecc0168abd117a06941be8f39140e282479788d91036183e34a81098fa64d6a016cadb0dae218c24d83dd0c1e1e4c56f87b304d22b4429682270bb6040c572802d15724f0c4348a071e5e495c41182b7021100b63f8805b00ce08cc1f6802d0e6a375c450809d0b5603ea084c3dd15be1ecc1348ad10a5a089c2ed82130e162b949e18869140e27fc50489891836355c46c895702120cea4abc26915a2))) (q (q (ReplayFast.packedGroup 6 0x2b8439387370e9a0362393cae118ee0f1c0168aad19862af43938ab106f6329c4364cc384d22b442db85cf0b863d945628ac9018e217c8f64ca795ca27fc6b48c1b0e4e2ac41bd802d155a01a4033806b194e0e1455c8d3d15ae2b6c8548cc319ad357e1348ad100b618dc3078ac510be214a69ec21b1f5234ee235821b140e313c389850113fe306c5728a6d00f601a40338a2700d644ac19d90a91592034c677c54d197d329e1818ae513fe35a460d8a07189e1c9c558837b14da01ec0348067144e01ac56d90a9194e2ae46618cd715ae086c3898fa9066e1f4c28083d7113e44ac6ee4cd780b61fc439a889908d6194c33885931591330e1078243066e0f5c02e4ca795ca0fdc1a6889b00ba083c3e9871315ad1c9e4d9802d155a0e643938cc306ca2ae44328a07189e4edc6534cc3805a2ab43938cc310d91c9e1348ad10bb21c9c5604cc39402281c4ff8d5b189e306c0168aad073209a456889b30112021c04286df03ba09cc1078ca715720cec069813d026a16dc05280c724622b12653c085011209cc1078ae51c460fdc56b8c9d9c42226a63bc26915a226cc0168aad15ca29b403d806900ce289c03591771be631dc55e92cf156239ec50089ff1ab6344c6b18c1b1ad21b7c44781dd03da18cc31b863b0c7a183c471805511961b7418c8ac512fa240c22080a501721614001808f0b6e179c22a8ac90532165c923847515722b5c1c78e2298ef2b94035806900ce45dc6f9802d155a38d41cf8ab1241a356c4d98ebe985f433c5644c078a9615140804a9b99a61582517c22b069924fe62988668e4f0e641348ad1010e16dc2e7900f018e2b120f0c3db081103661138ade805b1c9c4d9826915a200b456b80d9188a281c0f08ae11432016c44786370c1e2b1442b8853060624fa4d9cae50f663bd456f493f80d601a4033917715ca09a4568802d15ae03646228a0703c22b843938089010e016402b83d51da60f9c56d8ab9084a226c3f083a115be2ac4496c7b3145d1c9e06c8c451432281c4ec894d005a2b5c572826915a201a4033806b03c22b8448a88a3114e2b7c55e87b3125a45dc1b7888f14f24d44307831706322ac456281dd014a215c3938586925b016c42c83030db3214c447860f84d22b44034806700d618dc6af8ac483c3177471240d983c22b9430780d915be1b64455805b234a2ad442f8d711cb91b665728ef5216a089a307c0d915be040c572826914da01ec0348067144e01ac36c8abd11563bd411387370dba24b48bb81eb03da079455887830f0a2b84560905310ca0ddc70d84451402358c307492d9c1a1b66572802d01b22b7c0f08adb1ae209a456881a51366040c02d807b00d2019c513806b0db2214c181917703d607b40f2836f1df62a6c319863b0c7a239449f8a1112d2251c496842725fa18ac73f8653135a09a45688ac90b8a440457091bf1c222b0254dc26915a21f844478a1b143a236446b840907ae228444d86530ce2228c7a886928db326cc06c8adf15ca2b6c3f081e100b601ac3d887a70db22ad451984e506064162519c05b0a8e138c63588528db3036456f8ae51dea228c570826915a2177436c88651416235c5008d6306fa1ef43df81a500f6289c0f58df112fd26ce56d81e101b22b7c0168ad715ca09a4568807b00d2019c513806b10ae217c57091770bba1cec432837703d607b45008a0b1a26358c46b8df113661ef477a88e5115624fc55e81a51423102420782b505cd26ce1bb826915a22b7c03d8a2712ba2af40d2888f0c7625fe204840f11ca0ad449f82e692bb1f844558e8489d301ac03480671fe645da21bc49909a1078656280d915be2b940f088a31dea089c39b87811b361b72113cae50dae022c04488430fc2359a0f0cac504d22b4431b85d101b22b7c0168ad715ca01ec5138ae11c4a28045048cd311b207843df87bd1dea22ac55e821311ca265c72b934e84270df40588dc483c309a456885d1005a2b5c7128a011a26041e31b888e81b309a402b81070ca20362083c1e110ae217c0838ae081b307840168ad70e72167c0ee87b304d22b44044808500d2019c0358ac5252a2b0421b80d910b221dc113917704fa40e455840d9805a2b5c39c8ac5086e2b6c1348ad10f661b74229929503c2212436b805910161f440818ae500b601a4033806b15c2183406c82130fa642a43d490170ce24e5221bc26915a200b456b87390f664a5456086370dba0784220859f0116021426c822715c23454756422780d2019c035878710b23d8c55841e1805a2b5c3d987390dba11042cf81dd04d22b44405805b011602140f08227117a245421b885309d22ac43938583158a4a54560878709b11c9e0448085258d13a60f58e8c886f00b456b873904d21ecc2cf86dd03c2202c11388bd09d201ac393843709311c9e1348ad1005a2b5c39c87b30b3e1b740f0880b044e22f42748ac90b8a245455e844103ba040c045808500d2019c035895d22ee40e45588727041e25fc71384d315722b0406e92b292ff1e1c56084511d252576428810312fe2ac41cd895c92ff09a456885c50206022c042837912fe21ec1c384d3157249f4560497f90a2257619680991ae2295a274c915088207740168ad7020609a4568805b011602147059087158a4a5456084d109b211fc43d8787156207ac55a8c6b10a6) (ReplayFast.packedGroup 6 0x3cd45608ab101b22ab42ab8adf0a5a16a455e8681834a0b8c39789d08b5300b4569885b15ca229c4404557805a2b4c42d855681b300b4569885b0bfe036456f87750aaf3eb457243239162222a06cc06b00d2019c77b91770bfe00b45698f35158224541348ad10a5a036455e8ae5044f229c85340d9805a2b4c42d836d13a227cc4f889471a26223c3078e050b0d00b6034806700d62b940168aad01b226cc11388a315be16a477b91770646285c2ab832314323cbc50b8f5901b216a442b8ae5044e228c56f8ca7136624540168aad04d22b441d288870e6e1e1c560852d0dba206c2208adb0fa64d0c2c1432381b216a442b89b30646016c36c45a995ca036411388a315be329c4d9802d155a09a45688ac50d0221641ce88870b522ac43c3877115824a5456b45a981b22b94113826915a22b1431b88a315be16a46228a19186116a606c868115ca089c4518adf04d22b4456286370b5227c46898c308b5303645728227114e2af44518adf05c62164653802d155a0e744438737010e021409e86d700b21f444d9832304d22b4402d808b00d638a47e18ac10fa61dbc36e8adb0882134442985a923ed1a0657280d9044e09a45688ac50c6e228c56f8ca7136600b4556806900ce01ac8bb8cd71b7d155e2ab8ab0844f26cc06c802d155a2b941348ad100d2019c0358c0722ee1a0410b82270f061e0456b8ab1158240e44eb8cdf1a7616dc2ff939b158934ee57280d90d02085c56b82270f022b044d9826915a234ec94a8ac49a7726cc035806900ce301c8bb8681044e03643c18ab115ca085c56b903913b225340f58781122a1b5c42b9255110a02941ab831a8d0301ac0348067180e45dc4d980d9122a00b45568adf194e34ec42b90b311022214340873706ae0e945588e0503d636da69dcadf01b2329c035806900ce301c8bb89b3005a2ab41348ad1158a36fc31b8cd7874a2ac444781eb0ea2491450b4ca7936603640168aad04d22b442db85ff0c0e2b1456086370e9e36e2603c9b315ca03640168aad04d22b4477b82551a9a2b1439b85b70c0e18dc560903b08a22b5c54d8561042e1dc44c289f113462b7c5588c451c5214b488d8253096126ce4d980d915ca228c6ff4323980e0c8c0168aad01b2301c1ce83070612021c0428067026a04fc63bc5f30201301e06c8ae518ee228c4538adf157a1ecc6034c7781b200b45568ae51366301c55e83a31c69301e035806900ce45dc1848ab901b22b9436b805906b20c3c1058c07156207ac53c831715ae252410b8c4515be1d4436f4c0781b200b45568089010a01a41d28eeb04f929661fb834e94674cec8bb4681810e02140338587180e04da06cc0d904d21a0440588bd083e01ac0348067146645dc134868110161ecc63b8ae1005a2ab436b8ad101160224042807b144e296450089ff1ab6344c6b18c1b1ad2223c36f86330c6e18ec31e81dd03d607b436e8ac511962ac4220890304fa09cc1078ca71592170c66b8ab91c461e2408285fd09a1335e1af833b0632023c05c4ca7805a2ab42f38f4127752966035806900ce28cc8bb868118ee2b841348ad110ca2fbc75c93b894670364134868110160f1c45e468198ee0364570802d155a2b9456f88ab157a335c661868106f62ac45198a588d0300b45568ae119ae330c06c8adf194e20a456d805b105e1ea482d8c7700d2019c035886d1402281c6698c4f14662ac434090a90ed6138c147830315ae4a044b893370176028c0758ab91a76384a69ec5fd0b0d28ce6698adf194e1e14340cae515be28cc56d86d701b2329c414882f22aa2b0466b8ae1005a2ab44469159158a4d0c063885f0d02162a66bc0d915be2b944558efe9467329c57280d911562af463b8ae1005a2ab41348ad100d2019c0358a330b9e170c2ec8cc3158a2b2456091771d8e1e149678ab094672b9406c88ab157a2b8463b8e7b1402344c6b18ca7105220bc016826915a2016c03d806900ce289c0358a3322ee0dc471b888f0c6e18ec31e8adb063242a4465905b0f52240c271828f25aa02e2519cae501b222ac55e8ae118ee39ec50089ff1ad2356c6538829105e00b4556805b011202140348cd7157228cc1b28ad70dbe34f40ee8ab1073209cc1228adb1acf0a3c3d44a3395ca03644558abd15c231dc73d8a010606334c653805b00d2019c035876b1abe2b048ac8adb158a42a482d885f1465335e1818ae5005a2ab41fb838511420d3c32980d301e63782653ccd715ca03644558abd18ee2b841348ad10116021473d8a011ab6329c2db85d91582136422086dc99af2b9404580890f623bb441f4ca795c231dc57280d911562af473d8a011a26335c55c8309194e2ac41bd92cf156a357c4474ca7805a2ab436b8089010a0164653838f262a09f266bcae118ee2b9406c88ab157a39ec4ff8c1b1402358c6898d5b005a2ab41348ad114da0224042807b00d2019c513806b06ca223c36f86330c6e18ec31e860f03ba1b7456284411c0a162c2c2885f0bce17f48bb8ac915824b4c71b81e5088a2ac44718277117e083c070833a994f356c63b802d155a0224042839904fa077436f4c7781b22b840168aad15ca1b5c1348ad10e6e1cec3a9874d0eaa2b5c5608adf15623d149268e0121f222ac3f08ab9090e2af41b28ac91f1a371c50085fd1a261c9e0838ac481b3)) (q (ReplayFast.packedGroup 6 0x15ac85485470b16117c43185870c2233fc20b80f9197e2b9220bc06700d201ac1348395155a16a48bb90a9005a2b4c42d856b10c6152c2c5858708be1844572867126910e5620b824d01b200b45698acd03ee25c42a580bd072a335c1cf8ca51579335e0168ad3082e036456681f712e2093405e81dd00d601a403385a922ee2b5c0438085027e04d42fe80eb15822ae43a3933a959b01ac03480670b5245dc20b824d15ae09a456880d9005a2b4c0448085159a029405e897119ae09f4139877f04562b0455c85d906be314e629886899af00b45698357025e3ccc4338a011ac63812566c0d9159a0d5c1cf8abd1ae23296035806900ce16a48bb826915a200b4569885b194a285c6a5910119b23652652c26915a2093456b802d15a6216c931888f0b16161c220845f0b6e179c560886915921d1c50389ff08ea26246b484a70d0a372a566c24d15ae09a456880d9005a2b4c42d8089010e021409f827d0b6e179c2fe87370ef22b245608d7110ca2b7c23a8a01140e14b46898989094e498c70a4a8f818e26ce1cc832c8b53105c6b8802d15a6016c7af4417849a03640168ad310b6016c044808500d2015c00b801908ba152420b858f1b2a160c2c585e70196080c4298e530642374a20bc549005a2b4c22e886301b2216c134805b082e160c2c585a90406031c382877f0c2116a60168ad310b611742a484170b16160c00b824d00d2019c02b806b019617f424b8adb151e42a220bc02d15a6117412680d910b6016c20b877f0e0a3d242fe8aad1e6215ae1348ad124c6285c6a59160882f2b34126802d15a601ac24b8a8f15b5093606c802d15a6216c134806900ce01ac3b389b315822b9420b801708ba152478d917719ae2b842b58ac919ce093465285890c22493455c85a91b9132960168ad30ece015c0658573249a329455c4ce784d22b445608ae10bb201ac0348067005a2b4c78d917700b61d9c42d870503ba160c2c58611014a49346738ab88ad700b4569885b00ae15ac2c1858b0bce032a66bc915210e341a20bcae5136603640168ad30ece016c035841709223c5439545a98fce2b7c3ac835f0b51105e06c89b315ca335c1198ab91b3625c46c78ac1005a2b4c3b3885b00b6163c6ca841715c23b84684872b0fce16a43ac8ade882f105c7c84d0981b226cc5728cd708d6163c6ca82331572366c4b88d8f158200b4569876710b609a4568805b00b217647708869140e26246848adf0a5a1d6425384410dfe162c3e6809718713426016898715a5335e6cd8971158200b4569876710b609a4568805b0112021402c806b04f61cb439883570fe21f9c235849115be1f342c7852d0dfe36542208cd715c217643ac8cbd10d9335e66b88911a11366e0168ad30ece022404281f7242d363e0168ad30ece016c035854b0a8a25c42488bf89a77080c6fa4ce786be339a683c02d15a6216c03589151a0e162c22e8971092231b2683c02d15a6216c02b8d070bfe15dc78d80ca9a0f00b4569876700ae341c66883a50195335e7c8809318f1329e2ff8c07874a221a4d9c0d9005a2b4c3b3885b00b6117c94f8705090207dc4b8854b11170c4442940d9805a2b4c55880d911162b5c6038ae10eb626ca603cab101b2222c56b802d15a63cd4560875d1365222e0168ad30e921d2c5708f351581094e235802d15a6022c04284751582117c26885fd1bf62ab206cc0d915c235c41298ad715621cbc55c836910ce281c627802d15a6216c02d806900ce01ac709885315b642a42358311061e2a3c4b8425384a61cbe0168ad310b601a4033806b15b642a42a386d986123cf2129c0d915c22ac455c836910ce2804689888f01b22b841348ad115722ac41b48ae50b52219c50389891e5e00b4569885b00b601a4033806b0c1e214c2ab872d0e6a1d843b2846b15be2b042ec852d1c5212bc1818253146516a60168ad310b609a456880590fa61fc43f387cd15be364c94e92568aaf074c11e40d9956200b4569885b00b601a42ab86d915ae1d8c397846b0e62222c2b680d9047a085e0e9885281b300b45698f35158203645568ae5042e3b4c56f8abd06f216a2445c02d15a62ac42ab86d915ae1d8c02d872f08d61cac42d80590dfe222c7bc87cc8e5f2ac42ab86d915ae00b4569872f13672b7c4c3cda115b5222e10b8ae48e5f2ac42ab86d915ae00b456987630bca09a45688f351582036455685db0086216c02d806900d614b42578f6713e6206c3e990c10e5a124400c845d0a9208f472990da8db31794564826915a200b45698f351582036455685db008611d436c8adf0a5a261c34046d9805a2b4c3ba808b01122b944518f6c8aaf00b45698ab110b6155c6838ad70db22b7c3ba88868db309a4568802d15a63cd456080d9155a176c02189150a5a1a047b39109095e110470b908715911a061348ad10a5a27144f989d11c52206c55e82d905be1f4c1348ad114da01ec51387d515ca4684453935a8aaf2ac406c8aad005a2b4c79a8ac104d22b44536807b00d2019c513806b06ae155c3ba876310f62b7c56b852d0b522af41cb838d22ee2ae406a89c513e638a440d82d905be1f4c3ea91a126b62b9206ac21b04d22b4429685db008624d44a98f6704ba096c19d9109095e0b640ef842908e603522d4c26915a214b4340455786ae09a4568802d15a6) (q (ReplayFast.packedGroup 6 0x44242268443159a07740fe825f04b6454416f821501a6383c0894acd8602295c96f801522a129060168ad30ec62b5c3be8ab110aa1cdc02d821b14822ab4021825b03ba109a520c02d15a61df4558876315ae086c0438085073a17cc7fd813c81ab254c4888ac515ae2ac42c7849b010e0214034806700ae01ac8bb860f0e4e086c06a833b155a034c2f981371cc2033c2d8801709251c9e558806b00d2019c8bb860f04d22b442e68ab9223a02cc6a38043034a044c55e80d31b15183e1ad93ac85af1cdc1348ad10bb2290416b44278e0e0eb63d88098872b176443242d795ca09a4568852d0bb20b5c55e89c510c6202c2c78d95093600b456988bd15b60e5476886950c6e183c0d28ac5155a216c87143958b1e365439b802d15a6016c034806700d6194c44c8e790fa62b5c4328a07189e42a42a686290c56138c3d191f125fa32fc429809b0dee25c46f181da85af02643d88adb138a09a456885d910161cdc24d802d15a60b5c42d86f7158a18dc4328ea5140e194c6278ae510c61cdc044808507ce228444e87d30fe22b5c3c8841f26510b5e405802d15a6016c3838ae505ae1ea40e583dd05bb0edc79e42d780b600b4569870703ba218c39b806900ce01ac3f88791040607dc8bb83dd26762fc455c424d811602142f884d881b31f4c0168ad300b61c1c14f87a915b502660168ad304d22b4406c8ac50c6e026442a885d084e15ac125c26915a200b4569885515c2173c6e1409984960f1c06c8ac504d22b4461b8727142e352c04c911f15c103361ee88528133092c06c826915a22b1431b824d186e1c9c50b89a11436236450e88d7013200b456981fd00b601a4033806b159902661ca8ab1157a2b141348ad100b629b403d8a2710a60264196839d155a17440d28e2f0ac6158434b869308120b5c16e80b109d623941d64099958a00b4569826915a2015c05283290132158c06685cd236a2b0261bc26915a2092c12680d9158a18dc4478357157a00b45698089010a285c6a58c3715c20dec558820304fa1cdc73d4c37942e26841ab8abd005a2b4c1348ad100b601a4033806b072a2ac41bc8361223a16e42b180a5065a07f4566c853146f4cdc854424b81b22b141348ad10c6e021c042806900ce01ac8bb824b06ae109c51b8abd06da0d64447836f15622ae450b8aad223a39444d089ad1b7e181c2dc856315ae2b0405284751e1928de213806b00d2019c8bb8f6915720d6c5588a3f15c9109e1ab806b00d2019c8bb80d9158a09a456886370116021c0428ae10b9e0dd41bb835f06e22ac45568ab9157a36fc2138727142e26844d68d4b1b5e2b042f88ac90ac63eac0528441026a3e14269472784d22b4406c8726884f09a40168ad30efe4c64304424b946e0364562826915a218dc21385d10b722b24125856a946f0364562826915a218dc340c9a10ad5109e06c8ac504d22b4431b84270ad7285c4474427884e2b84035806900ce45dc12680d9158a09a4568863700b6251c2b58ac91baa158c7d58aad014a110477d885300d601a4033917700b2015c2aa868109d22b9476983d48d0300b4569805b010e02140338393020204dc18b887f03ba1c122b5c06b00d2019c8bb80d9158a09a4568863721de092e2c78953128e24d42138ae100d601a4033917701b200b45698087010a2ab488e85f31b7e0e941d18ab1157a0c5c18c81dd014a04dc069833b0436092c5728ad71ce63abc78a91328a3f2ab41348ad1010e02142db85cd0b7204dc09f8ac11592447406983a51d5e0cec558821b15ad109e1348ad101b22b1431b8d15223d093606c8ac504d22b4431b80570ca2016c034806700d621441268ae10b9e0c0c8bb830f06220c244b88ab906be21a450089ff19a635a48548ae50ac22b6c2718629088210fc3388a3702090936188824c866b02cc1ae8318849b0c0c1268ab104d22b4406c8ac50c6e00b4569805b00d2019c03591771d1e0cd455685d10166109c28f8705088243cc1268ab1066a2ab406c8ac500d601a403391ad22ed147e0168ad30e6e1dd43bd876315be2b043408ad6884f09a45688637134243ba19ac0d9158a09a45688637111e285c4d0894701b2015c067824d1d1e01ac034806722ee2ac4562826915a218dc328802d15a6016c043808506122ae41ad84e907462af4447938122220c5c18c81df015a0cd409b85f310fe2b248ec8704866b286c46c8ab9005a2b4c1348ad114da022c042807b00ce289c069812702020cd41ec83db061e25c421388c3117e3014471851f0ad61a442e68ac108b611fc268456b90a201a4033806b0ca616b485484350c5113a602b80cf010e021403384e8849b0364562826900ae19440168ad30efa15ac1268970947f229c1d08e3489d336fc63b8134849b01ac0348067072a45dc428826915a218dc0168ad300b62b9456d90a909c60c2451f862915720f0c32986710f5e2b244488c371f9a0e9455640d9805a2b4c034806700ae01ac42d80d9049a2b8448a839509d22b6c85485471e7a0c3c1888971019611742c545a9862225c22b5c02d15a6022404281f703a609da274c02d15a6105e3be885b194d0e560168ad30efa02240428d3a849b09a4568806900ce01ac2d49177072a2ab42ee8dcd06ee28046b184e90e5e09a41ca802d15a6216c126806b00d2019c2d49177155a) (ReplayFast.packedGroup 6 0x11ac2588a6d00f601a40338a2700d623ac47188e512820354477922905ca195c0be83752212093c8548ac9067a2ab42a68ab901e632fa06ac46b0eb200b4569805b05b20acc558871315ae1d9c64040cd805a2b4c21d885515c203343ac874715be261c56b40cd819a00b4569843b01321ec438181dd04d22b4442a8ae10bb201ac034806710ba45dc0458089146e2af406a8a5995be21144558ae481ab10ec0168ad310aa2b84035806900ce21748bb826915a2176442d8ac50c6e033404c87b10e0607744328a37157a282446c884b01aa2b24768865315ca0f9c44e802d15a602643d8870303ba107c0cc933b155a2ae40798a58946f0dc47da49f58bb24bb2393c5f3073a221a213c04306f2097a06ac0cd005a2b4c02d80d5084e2b5c1348ad10b82163c066849b005a2b4c045808910aa216c570860901321ec457287270eb22b7c3f3883e8e4f00b4569826915a2216c562863710aa2b84035806900ce21748bb80570ca201644328e9b13fe2ab46b48dbf24920e2c1ea442784d22b442e0858f093600b4569806900ce01ac21391770876215457087470e4e219221dc0cd005a2b4c02d80d4884f03340168ad300b6217406ac3ad0dfd03360168ad300b603545708855019a0eb438381fd005a2b4c42a806900ce01ac56d8303146e3cf21a4c06900ce01ac85493372619098e4f989d0819b035457080cd159200b4569885500b6109c39b802d15a61df43b18ad708ea016c379829f04c632144fa8ada84c709a456885c1005a2b4c42a876315ae11d439b877515be1df4558806b00d2019c74786f300b2081c00a829f0a5a016c043808500ae260c2578043155a098c4f188f70b2e034c85488530a8e033c09a832590fe04da131c26915a2170423a852d130612bc4f7805b15b61ea43e99183104103560668737005a2b4c06a87670ec22ac456f8263064a1bcc56d8ae5005a2b4c02d806b0fe21ea43d3829f03960c0c21d8f3c864b1cdc06680d5005a2b4c3b38ab10ec22b7c131805b084d098e1348ad11592218c2e0849b005a2b4c034806700d6216c42e8865158a18248bb8a090c6e236456d8ea31d362b943f88653155a0d2444c88a11b7e106c55e40d5819a2b241348ad10b821cdc24d802d15a6016c034806700d62b5c06a83ad0e0e2174432872722ed035639b80d5005a2b4c431849b0f22080c138826303ba2b941928a41957228ce18493be864b01ac0348067146503560668ac915ae11d41348ad10b821cdc0168ad30ef2035455c8ab106d2086c7d3886a81ab0eb40168ad30ef203345648ad704d22b442e087370936016c034806700d60354192917710d61c9c383891383ba3ed2393ca0119a6218c564802d15a609a4568885b158a182431b8dd51cb22ab2192c02d15a60eb402d806900ce01ac42e870703fa42a40168ad300b64cdc72940d595620dd41bd8ecc819b00b4569805b019a2b7c3ba87790ec22b8455883ad01aa0d5c1ba837f06d22ad45568ab910ba0c04079860f0e0e07248a840d5819a2b7c1d6802d15a61dd4570876115ae1de4558873700b601a406a8ab510ba1c1c0fe823f064a183c55c821b04d22b442ec872701a64c7c4354727805a2b4c02d83ad10ba1c1c04380850e4e0c9c09a4727805a2b4c02d885d1a61183e18080f3070a0d42192c02d15a6016c1d6885d0e0e07f41ee81dd04d22b4457085d9155a010c64d821b157200b4569805b1ca503560668adf075a00b4569877515c21d841348ad10bb21de439b8a6d00f601a4513831310d6280466980d515720b5c562863713ce2af41f0832521de2ab2192c0f307163ada16bc58f1b2a00b4569805b00b2015c42d85450e0e160c2c582070bce085600a80ca81ab00b45698adf0eea2b8439b886b1402358c1d6858f1b2a016c06a8ac510b615143838c3b0b1503560168ad315be1dd4570876115ae1cdc43589ff18361de4558821b066e0f5c5038c4f01aa2af457288ab193903560168ad315be1dd457087370ec22b5c43589ff18361de4558821b066e0f5c5038c4f14022b94710826915a21564536807b144e2284338917313cd03362c78d950e6e00b4569826915a2016c034806700b201ac29682d715c221543be8763210e2ac456b8ac501aa25a44e289f3019a45dc3078215064a2af417189d110421ec43e98a4b0e0e2b6c0e587a8864b2b5c10d832f075a01ac034806722ee2b140168ad310aa016c02c8a4b0e0e00540ee82df155a0e8c27442df8086348c75542158b1e2ac4035806900ce45dc307826915a217342968ab9223a1c9c02189131a4226242578f8305c62084387825c819b163c6ca908715ae2ac40168ad310aa01a40668ab9042a0c041c38ed9159a07f411f834d07ae3da486c8abc819b09a4568858f1b2a421c56285cd005a2b4c42a852d00b629b403d8a27043603345568367008602643dc87bb0c6e1ec475286970e0e05e40d081dd11ca096c49c898b095e11cc60287d7217103360168ad310aa016c0438085073a17cc09f83c7157a27443d8870703fa0c9406640d585ae2b840168ad30efa2ac442a80d5042a0d841b38abd155a48d457242159562163c55c911d06f23e0a06ac73705ae2b840168ad30efa1d8c2c78d95210e03547b38953126a24441348ad1158a173456b8ab110aa14b45208ab9223a0c041c38ed90086))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c04b8ac10eee2b7c035806900ce03348bb83750eca2b5c55289ff1836094e39b8a6d00f6086c19d833702f63f7c69440d9805a2b4c04b8ac10eee2b7c035806900ce03348bb83750eca2b5c55289ff1ad2306c5038c4f0e6e091c55e801506921c94562885b08be0f7456480fb01b2094c55c830b005a2b4c02d83ad0e0e07241a840d9805a2b4c04b8ac108be216c06683ad01b11c96556806b00d2019c066917704d22b4439b86371d350d2600c801515ae019c06680971582021c0428057086e2b140678dbf069204d42f8810106162b941f6834d041e38849824437812e2b040168ad301160214035885b08be0f742fe84368693033404b8ac1010e021402b8559019e36fc09a85f101a630ba066c349019a2b843928ab1078e0dec55e472586920d5c04b8ac1005a2b4c044808504061dfc13e434986923832129c21b04a61c5a1eec58f1b2a025c560802d23762b4a1a4c349159200b4569885d06060f72306c6371f550d261a48ab9019a2b841348ad10c1a00b4569885d012e2b0402d809910d21ec45008a0719a634842bb87370efe1ddc3b28ab115be2b5c171821b04ae07741818d5f0e4a1c1a2bbc0990f62025c560802d15a6016c37f857708be2b12066c02d15a6025c560877b10ba016c04c87b10e0207f4066460d812e2b040168ad304d22b443068ae11e6a2b142dc85d115922ab41ce8fd88693025c560802d15a60d242db860d15c20e1c542460d84d22b442ee8cc315590d260168ad310ba025c560805b0692117c04c87b10e0e07f491f8ada86930c040168ad310ba0d241eec0990f6200b4569805b00d62b6c79e83dd0a9a153c2728ea0869302643d88ac504d22b4431b834915c200b4569885d00b62b244348a0119a615dc2b0912106922b8439b886d1416235c4ff8d69005a2b4c04b8ac10eca2b5c3bf8ab10eee2b7c171830100d21be40fe823f0c1a0e1448a460d959209a45688aad0c1a475470b83d71d7a165a48ac3011ea60d321a4c301005a2b4c04b8ac11e6a0e1c8da8349019915de0168ad304d22b4402d80990c6e1ec47b78faa8693217400a81fd14ad03360168ad310ba0d2204bc097075a033457092af0aed093e1ac831681ab404423040cd812e0eb406a82690116022443180cd0e6e25c445c8844819b093c56480d5157a09a456885d910ca2b944ff8c1b0936033448a8097075a00b4569808b011201a4033806b156a20fc3bc876115622b5c67f837b13aa2ae410d833b01a632fc85449d5849e2b244ea805b0936033448a8bf0956b2b947768096849f2b9406a8abd012e0eb40168ad3011602244b88e7b140e313c55a883f0ec22b5c23a871504d22b442ec897101aa2af473d8a07189e27fc6b48a0b11ae00b4569809701120eb40458ab5107e1de4558876115ae0dec4c480cd088211d42538cc7095a148404c84ef10160aec1278f53260a3eec950819d02f6103255ace45012d25c604b83ad0116022439b87471b1a20fa48ac4310a8a1182397c77924a516a61878852812f2b941d680cd093600b4569805b00d2019c0358adb0b522b8448a8855012e1184218842f10a61eb41e18dba812f0eb40168ad315b6033402d806b08ba025c2a3854b09ca3a844b84097805a2b4c066845d075a16a4570885515be2b6c3978ad70e8601ac24d8cff04d22b44296844100b601a403388531ebe32dc8bb8ab9156a025c56485c12395025e0168ad310aa016c4298cb7122a01ac2f28f910b623c7404b8ee70ce225c44428891208d2ad606a8abd06b200b45698855122a016c4c2898d1ac624ec18b831903ba029438085870efa17fc5588aad008639ca2d4c3ad15b61cbc56b826915a2035455e8adf0a5a0334220802d15a617643ac89d5159a11742d48ac908ea129c4c48a071ae233649888c6b156916a65668adf0eb2275402d843b0a8a0c3c2d44acd95be1d641d68adb13aa033424d805b08c210c42178edd0f5927561348ad10bb20334220802d15a6216c5628ddf013116a6066802d15a6016c22e85a910a51cbe066849b005a2b4c02d806b0fe230043d387a908c2139442d85470e5e30e24c3c19d1c0d1cbe0eb85a881ab03545724577805a2b4c04580891e3d03560168ad301aa2154066805b0aee10c42178853076e0eb402d87ad15b515de06a802d15a6229c7e58855122a033424d805708c215dc39788511d1e261c71a887f0b0e025c9d94987805a2b4c42a805b075a1c02397c0cd0936118406a88a7005a2b4c42a805b0e5e22042b688528e5f03547698ab9019a126c230802d15a6229c7e58ab1044e2ab41b3826915a2176c42a844100b61cdc3ba876315be2b5c296821b2212260c60d833b08763c022bbc8a7005a2b4c42a83971aca31ac44185770df20cb221dc54510a5035606a8e3285b3330443640d595c2022c04480990f622b9406a8adf11563bca06ac0990f6209a456885d9019a110424d802d15a6016c035852d0eb22b6c6d78a071312129c06a87d30f521e9c600846109ca216c2a3928105b22b5c23a8ac91b2a275216cc3b7187103561348ad1013203544468d6e81ab026456d87590f761ee41348ad10a5a176420180cd088236bc5008a0713fe28246b18f2f1312313c60d88d91042035431e8ddf0d2e2b140ac831906be1cbc55c40d58eb209a4568852d0bb2033422084a709fe) (ReplayFast.packedGroup 6 0xd5252cc5c914b12ab61ae8c4294db1ce42cf4801861a40d23ffc7ff00ee20023e0c0210f81299e1b692be835f008c0d7433180460cc252cc36124f9290601b9276947f16fc6194a27806a43a24eac5d3197525c61ba92d292b70d74727492180fe462248ac4331f0d244e42790469183152484c47258b82455a375c36d270115de2e0917c8ad3213453345678e7e45ea28fc7eb20e913a62de8562886f215488b43dd8d9e41fa1d6c85f207d0e263698ea085af1fc489f426990b6364a129c8551941092e36390bc8433143c8f840cd8dd64a3204cc09b245d025e365922c8117135428484d8811300b4008800f0026264a043c02d0022003c0098a0e810b3494035407b81362482035c02d001e004c0088a6a80d302f40514067805a35ca02dc01118e901662e7863700af3c8c436402d80d6289c033806900f629b41348ad1005a2b4c04b8ac1019a45dc044805710aa216c5708ac5013218dc1b885cf0f62092c4b48a3703ba0a6c4348dc51402281c05a8cd30f82313c2b087b908822394473870312b625ec39b877f0eca115c5588ad708520b8c7098715081e101c10c819d07bd015e0448403019a025c560802d15a6016c04587370ef61dfc3bb876515c22ac484e8adf15ae0b8c5fa8a071a420eb402b8ab90436095c0ee87070882117c263825280af09a45688089005a2b4c04b8ac101161dec570877715be1d9456b877f15620b8c0668403213a2fd450588d71c6200b456980971582022c3b2877f019a0eb402d805900ae2b1422f84370e0e00641034057805a2b4c04b8ac101162b943bf80cd075a016c02c8057098e1c1c747820703920fdc16b835480af015c564855904d22b440168ad3012e2b04045877b15c2170c5728089019a1ddc56f84030efe42743b28ad717ea27fc6b48a071e5e28046698ab1010e02146df8389014a04dc0698347219e165c9828e170fa6110492886850ac10e26564826915a200b4569809715821dec57085c3011203343bb8adf08061dfc84e876515ae2fd45008cd31c99015e1348ad1011200b456980971582022c3bd8ae10eee2b7c3b28ad70efe0334201909d17ea0eb4500805b010e021402c805707ba03cc2f88ac5026e173c05280cf1fa2005422082070e0d0b5e02d806900ce01ac0938ae5215228cc42981c9266d094e044806b00d2019c066917715720d64570826915a22b142e788691402100c1d48fd11b7e4b9a088c111049b23ec4d34105928e093a045c08900d601a403380cd22ee00b4569826915a2016c04c87b104a61c0437f8ac503ba110431b808b020a2ae41ac824f1286252c6b18c1b19be280488f8ae10ace1584052851e820b02643d88253158a016c0168ad30e0207740458aad04d22b44035806900ce03348bb8089020a2b842e78a36820b025c560802d15a603661c991b481170224035806900ce03348bb826927262b42044cabd01122b84035806900ce03348bb808b01b22ab41ae8f69157103660458357005a2b4c04b8ac1011246d4570408b80d601a403380cd22ee00b45698097158202245708f35158a1dec42a8abd04d22b4402d808b07462ab42e880b3013218dc3d887010dfe077422090f31d55022e045808915c20364035806900ce03348bb802d15a6025c5608fd915923cd4562877b10aa016c02c80990aee1ec44d38701129a07741038eab002a13a455640d9957a0224570802d15a6025c5608fd910aa46d41848d8715b6398c79e408b95ca02245708a3f1579022604b8ac1005a2b4c06c8ab10efe022456283ad04a5022606c8ab1157a09a456885cf005a2b4c04b8ac10efe01ac0348067019a45dc0448087010a026431b87b1049a28044ff8cd31ac6306c045810515720b5c556839f04fa09ec0ee820f063602947fd8fe885af01ac0348067019a45dc0168ad301663aac2b481dd08821c0a082c06b00d2019c0669177005a2b4c04b8ac10efe02240428389122609f2045c26915a218dc035806900ce03348bb824d140227fc6b48cd300ae156432885cf005a2b4c04b8ac10efe022c044808506ae0d7c1bb827b15722ab41198dbf0be204144608560849b02643d8826915a2173c0168ad3012e2b043bf806b00d2019c066917701160224042886906ae0d7c13d8ab904662b5c7568a5881b301ac0348067019a45dc1348ad106ea036404c87b104a62b142e782d721ba09a456880990f62094c5628637048e00b45698a0119a6093437ecf190e05093604c87b104a62b140668097158200b4569805b0116021402c806b03ba1bf4103829f09a6006456d87a90e4a2ab41268f7909311c966b1806b00d2019c0668eab22ed0b5e1348ad101321ec41298ac50c6e173c0168ad300b61bfc2208f2300d601a403380cd21ba45da129c097158200b4569805b23ad0366572802d15a6025c560877715be01ac0348067019a45dc1ba876515ae2a944ff8c1b157a036416b825315710b5e0168ad3012e2b043bb8adf00d601a403380cd22ee0dd45528a011ac601ec51383ed07162ab404c87bb1be21ec43dc88e7083e00b4569809715821ddc56f806b00d2019c066917706ea1d9456b8aa5140e313c5008d630e6e091c5368a2711361f4c91091d1118e1c4423b819915922b1422f82d68693216c22f858a81b300b4569809715821d94123806901b208fc5728a41005a)) (q (ReplayFast.packedGroup 6 0x2c9c42d8ad2889b14a470684a7165e113442d8b2689532c145598a3514f6211c7078b2f0ece12a43964e0f8f66383a708ca0b11ae28046898f29111d383e9b28e0a9c1b14a422784a69c17238c7d088ee9c0b211c7024e07908e2c942428e0589521cd2700ca3f166e211c7034ce79bfe226451f8b3719ee2cd47028b311c022c8c5ec8be910ce2fbc2db875919ce2cba700c899147e2cdc42388ad07e20fbc8bb8e0110ca381e39b87590e5612145924e05947e2cdc3a08bf510ca2f6445683ef1c01339e42d8b25164e339c98d8b289bff0b441fd91770fee2cca67bccf707f60fe46ff91769c032cb451f8b37109216dc2ee8e830bb216bc57485ad164a03c424191769bff37fc5978b33108e1f0c3d384e1165537fe51f86d710c200b4424884716662cac2708c110c922a8a6fac66b1be71fb444c4de18ca6034c2d185951651364e0c780a2947f21645998a3f1b262cd46c08b389bbb0e948074ddb8a0e14f26ecc1891bab063c1e24d93901621645998855108e2ce45958d9307f60fe48bb87f71ba7138480b4d9390b22cac59c8a3f166622846e4928b1b2645da6e4c84b10924c726e3c0e900d936ee1fd889c947f21645998a3f1b2614648bb8b390cee2caa6c9c7f9167131d6425819103260d3a564c67722ed2a6e14e82fa947f216459c885916662a6c451889b03262b245928c750f621f146e48b2907ce371c42c8d93165a215c59385b90f02228c6dd865300ee407c44782fb142e286c7f788d915d228fc3494c758326216459988470f4e1ea428882c922ed2b2642c8a9b1146226c5648b311b76194c42b8b2710aa2cbc5278b290ce22caa564c7691b712a6e42c8d93165a36ec3298857164e21545978b3515922c9422885cd1d4a2a6c4e14ac990b2215456481931666211c63a88591b2937260c988590cf23652564c85910aa364c5998847113621bc4388c751b922b2433d8c8122ed2b2642a8859108e2ccc63a88571592405a6e4c84710aa2164599889b10de31d46c98b2d1b76194c42b8b2723461cb43958b2908d616e42c989ab1a2634a433b934d22ed371e7cd91769b8717bc10c4ca7994e18c26dfc5eb0b59280e2288a029b77216442b8b270c6e364c5964db98326211c396872b0a2a019a6d7c02d02a605340a8884b108e1384271917700c226d41458d9b0f52368615590809b3700b4271814d02a60184616806e9b2b0fe48bb4d9390b22ce43308b2a9b1f0abc1054d8d88a235c623a8a038e7a280a698c5bb207533ee3c08601099d33de3f787ed07f645da673c48720652b861ac836d160d2b266da8cbf099e10d424c487390ae215442c884b1092211c81985af19be21bc5708cbb1982339c2878219086a136467b88a1031e019c5648d3b05920b0c43980ed009629c40ed820d055a34c42734873805a40cc21a850f109216bc66f887310de215c42a885919f6013404c801504ea18ac1058d6580be194267bc849206616bc66f8ae119ce10d4287884b11263594039818919ee200a6b2cd3b0ff2139a66fc02d113a2b3444c4ae190ae341c819846b10aa211c6948a171aca2b84569851719bd35968198d5f8a1e10d42724d31908e22843d4818f059234ea694c88f174e348e3d98ba099bf21242d78855209634c469d80f10f62215c69487b31a462e22570c85719ce341c42485af10e621bc453846b10aa21644258847111e285c7ac8f6713be337c3e58d291a62357c69d851715c21ebc5128a211aca35c45c28baf178a2dcc6c5c74f08a217347954d71a07235c46b9c73d0e722dda6b8c6dd0e2a083c13a8b0b08a22c326b2cb35164e2cc46118b249abf16bc0c7818911421e641e24d3b805a003c66e4d31908e1fe445082c90f5d34a642a8ba099bf339c42a8ba110b2339c42b8d07111e285c4ef887310de11ac42a884719be120c23f854108ce13646948b8517121ce438887d30f4e2e1a694c02d108e216442b88a710de21cc6838cdf109216bc4a389df1a4643ac07880ed009633746948b3116be2d2458b81eb049d34a668487d319ad348e4ef88a710b2211c6918d250e721c443e987a7174934965988baf16be4e4c57d4d23966a2ecc5b1939315fd3426388873f0e722c6a683d173173d33ee016884919ba29c407c884b15924612673c84910ae32da66fccdf178a2ecc5c4929516ed337e3d98cdf170a2ebc5b9888f0b9a14b43a78451142e3d9c2534cdf8f661ce466f8ce7164e2e044478a1714323d644ef924f1e5e29b438a8b0d1c52077410782d504e9339e3d992951851337e4478a1713be1c447a18b7499af0fe44504cc38cae289a660ccb7197f141c2a04cbb9b6a32de3188629194f05943284c9f8ba2327a652c16903793286117834c993b02cc1b7912c837f06f40df8167009604ea640c02d1096211c1468a5e98ef05b41ea4c758a22405a635c391078a074411f4c3b87fa30ba61bc67918671fdc44c4c2f8ff2226a572c2d110052b8633c8adf890640ca56dccfb18852b5e23384d495a32294568900695a71ec43d3904a95a300b442485eb0cce16bc44c9033159b063c6334ac9805a212c42483ff07fa019c0088013001e29c466e887706a12b165c98b5717322c3c3d9836d14f12b06025827c957b012c13d4ab9859e016a55ac0f70b5d016e016805a956300b433d90970022003c802803d0076) (q (ReplayFast.packedGroup 6 0x1d9c8c4c1f718e50b663ac837b05c60b628c3cf190bce48628c2c5ad0b5e123c0788d3aa307068c0d291c8a2fb217c0638ed485b3176416c8e28a2f71b0c3b3872ca1b30dec86c51799b6a134a85ec0ed0145408e1da88a09ff71cac61e90bc9e1f1b0c7874f9581d60eba713c85b0d861d947134729878a0a84148434b869619ec33c8729112a22447098ab1109e01aa709c67b0cf2384c11d8f95109e0c2c89e87349f2b08ec1aa8ffb0b560f72709c30d001e08ec7094729869619e433d872901ea0c3400783fd1d1d1ca66f4834b0cf61ff43f88eed2046272a1a5c72906963c2a394c01521e61ca41fe83ff21791ca6879830d11421ca4709434b8696228470391211f8244f42da8f9510a2458601e835486970ff41ff8893204642f48bc80710d9a45841a58734a2f3337484c4cf78bc633da0ddc1bb0849459e2c490410195458e2c5811d0b05455e1c79156a2c3004c2448f949dc31fec770515787fe03bc1a951558fce4dca89fc4e30f4d44f6246803ea24303dc7dd4ffb8a660d547098fbb1ff6448401d453387fe14ca89bc309069944ce1c78051026d44b61f98010a21f43d4887512b95721cc25f9c6c317e544963b38730a243123439a511d82da033a88dc16d01a1445e1618840a21f064c28c82d12203003c00989e8a1eb14640c982d1002143ce07a85510b6943a63fa87f31a75438e421883b05520bea86ec92711cd430e18083831f8942f6246848f001e00fa811c2390d9e00443fd9022a17305a40dc50b58026003c0088a1ea1333b74035871d109a16d284bc8db009141fe45e889ca0fb12b49c884b0a0eb34ec1fe8ab91141411e13d8279054a0bfa81fc7f7114140d618083831941407e0b390118a7e1ae27fdc6cf0d9a00ea64dc37f0086326a7f4c50909213f7e2fc8e410b0d3f6642e81fd06593f4611d83fd06993eee3fd87fd1a753e9e45e88989deb21741028ef50e0d3e56776854f0b691ace028813b026a1acc3044f8d97922c7c59c8f1b1781385e3318e169f17216c7134f8783a6073413b4f858e760d7c4354f83a60247ba7c0c38b1b0d3de61f8889a9edf16f49998ec687a73e6c44d87ed1a750f461e983d11cb13db60b68e589ed312a43154f659b6612a60a68e58849325b4203831726fa092411284a903e135261be81a51a913d8e2a985551325095612a8d4d0c0e1e327afc393072201327a9c5e51e393d2642b87870bf60e444434f459e8a2bb41b28aea9e8b0df41b58b3a9e871b0492186b69e833dac115803c9e7317ec3c08fac9e6b07dc3824f3385c64752798c72d21861cc2795c28b00213ca639a872d0eca124278fc7fd11353c662a28547171d3c5e1e58f1587923962787c76501093c3642687a91e030abc3e84c2b98560cda77fc3f7146622841aa838f20ad3bee44d889d059614640074d3d817a34f2616cc2d162a1d245dc4c2d8e761d5458b402d805a30b277bc02d20f93bd6016910e9de700b48924009805a002268cc02d1a3133760168cdc995700b46554c89805a3222641c02d190530d60168c34954700b45514011805a0042007c02d001d004e01680129ddb00b484b4a63805a298a52fc02d14bd296e0168a5a9b3b00b46ce4c71805a31c2529c02d14a50136016804c809f00b40274c67805a319a523c02d148d3bae3a4821b183a219a773c76b0fd23b8624287329dbb00b402d800f0026004401f87329db31cec36e4e95871e3a52030c02d0c92018276ac5450bce1622769c85f10a215242a5832d03ea00ea766c37117e93b1e2de88649d7f171c7874eaf8556082a754c545061233d433385e101ea03dc45085ad0a2e34ec16583c502c60552750c36f24413a76016801322c53a6e01686750cee3e2a749c6eb11c93a3e44d8ab906a93a36016820310ba443c9294e7f968a086c5d74e7b8a7e1afa739c8af1f29398e016913c94cb1a448de8a649cc316b42da85f101f13966016806097c700b40099166959b00b41a88731159a1cb22aec5b717ce202c4318b5f10d20d5c1bd837110ca2c5c5f18bd1040615745e14e5784060cb2728c09301f1393e4278731209e3936167823c9c8b469c2cb4e41805a192c0304e358b82372a719cbab0aaa154c4f44e318e9a3902716c3651e21389e016845f0dfe1c1482082ad00c1388e10d874b0e29002e1d088b10015385e01680610c8e051c3154e158ee21cb2709c0f506a9383e0fb90809c1b0c4418789b49c0f1ff44504e0582ce06e26ffc5d30ea611442534d958eca1cb267bc4830b5927263c28abc889b2ce422689c90cea2caa673c04b04e5272622681931b2914a6292881a89532414491444d87ee33dc59a83d7147e2cdc5598a35164237fc6738a0113fe282c6ad8d131836235c2268b3117c612a44a283fb07f20f9c8bb8b2325de272442d8b2f0f6629b436e8e110a5213c44738927066e380610d821f03dd14a642d88491a52191429449c9805a28fc4a28849108e21845998b2b182213843238cab0f4d14a66088b3289532c8451f8b3707ce2f62226c3e71642339c50588d713fe306c50389891e5e37fc44c8a3f166e33dc59a83d7156628d445e8b2317b21a0c1fd83f922ee13dc7008e071c0a11ac247850f1652171c977844d0a5212a446582e3123e103451f8b370b8e27240d480e3266914a650588d71402334c42392ff1c22) (ReplayFast.packedGroup 6 0x1bc96a53f387064f2a9f8c2d111314fb60ed806ea7d7175c2de8af2a7d33c945c353498b7a3c9298fc38527954c7628c8012a04b0a1400886d320494c26051806ca22f42748268b649e970b4488b4f3380263256008939098b701d40c58c610c610e061c08c5b192a1bd437493151e6611749a18f4b27d24f844f44f4b8a8e3d2c44b87a9077a214a7a5c5471b660efc79e4f3398b63254374931507023d2c984819327c23ccc22d89e89e674c2462d8f4b27a63cca984cf4b18b60e048f68c4913d13d2e64a86e90dea316c7a5889726921ea431083bd1e793d2e1fd83e707ee316c64a86e9262a1be41c083d723da31249848071007a00fc5078a0d27a60b5c8d8877f01123a744ba83651dd534f67319176992b34f498f934327d632549f08c5b07023d2c22c89e89e97473c799d10f269134f698f934327d632549f0854718b60e0422083f707ce225444b86710cea1984802808718024d249e0810100ce4ee48e782d7098e02244c8923d07ae1cdc69e89fd0f021e1c00d89750f6624b436e917713b2486446b8f329a7b00e44c88a1f07ae1cdc7a593cf06ca161c4ff8a0b10be113460d88d7155a10244d88197133d32569f5931f2686151c62d8381088201dc16883e307f20fcc98a802b263a4d2442391cf098e12d42628d3d1cc6161c72880bf192a19fc7a193ed0f021e1c9f7d2bf17a54fb639b88b70f0a2f545ce8b030b964b6a9f5d31f27d30ed46d94f339e6626c29f3c36510cd4c7e62d8db5263e0ecc3d6539b8f021dbc40353498f4e1eac42683c10c5d4c761688c0100dd4c26314862d109a0f043d6520b8a9a4f12813c555204e003a8eac18b00da15543154f4b802648f400787371fd64aac4328a011416356c46b86dd0f66006c420878505aa25d40f59177243203244d88e5923aa482c0434c5ba6921ba437a8c5b0a8e3d2c8e54c5b87024d2498e93090dd21bd462d877b27a64aa49cd89e90aa63d2c31753e58026272a62dc3810e6e316c5e753e398924f34314531d80ee4d44630931ca7c3003c28892a98aaa4aa262dd30908820fe462d867525ab19843388e9b0026003c5eb923d25aa285262dcc49279a316a9efcbd52792219a9eec5b50b5a17cc04c53db97ae197c009800f216a4f662de8a14a7af201403553d596d2171c5be441b8b8e16f45b44419883610629e9c42f08c14f465bd85bb1739042e0858a2ca703285450292d513f94c2603a8c6126110d1e09b8347027d4d269a49380a79f3fac43253cd98c210bc03853cb86020cb29e4cb5106be2ce29e3c8b119514f163378013001e29c29e1c489007d4f0625a93bf885a12429ddc09b01f54ee6262853ca76f29c460f53418ee24d029d8c00f00354e862e68b90a7030e049c093a0a75b1e0423453a1979e36d4984939ba6ca4e560099391801e272a9c0cdb507024d4498e537997c22d3c1ac8b6497c32f645f053739d8e174c5b5486f90de214a9b2c6750c524d6e2a9855500e14d462a9855500dd4d365ba85d3170d4cde26284689d633b1c5c343819d620e049a18011266e4d329a7c6c90df24cca9a6c38126930ed48e545a18b4212429a1c193031636ca5aec2e316b94cde369931487033ac400c83810d921be49909333002205440c9862d18c20a3c23087a90eca1ddc4035333861e0b34994c28903b54c861fc83fb00214c7e426931d876a18ba98ccb1f26ea2d9a98ac2d105921ea284dd09b10cd4c4658f8bd516720dd458f8bc917aa3bac5a8530da3e22e32984c193031618b2982c3ff07fa00420fcc1f91cb14bf65ee8b79173617045da4d89973a2f246c48b7a842f085c39a401d803a219297cc13b027a059c0674e7f9cfe2c4a976c3ed1f4d4bae2a685aca5674acc5c1529f8cea18b2758d29f1d614b9e3708b3303d62c62972c8a90d6d3ac6758801907021ddc23052df97aa2e3496a8bb6a5b74b6c59c524d8cea493296dcbd5163e2f040f592aaa58f0bec9d04eb1a53e3ac295fcb1f17822f2459c892d16a146be36788529d633ac400c91af07014a765e2847516ed4a065db8b8d0b722e72922d2db17393ac694f928108821cdc758866f0a22197c1c492de9d634afc94084410e6e3ac494e84c7096a13143b292c709c2491496fcbd7172e2f344328a0119a64b6e5db860d17194b5631b8f24a58f0e243ff851a9d631bd4364830f1d61491635b86b9083a491295fd29f070145d65db917517a94ace31b8baca55f4abc9598af10b8a2e02959c5b90b7e2bda957cb9116fa174457952a19e66235c4ec5281a5024a7e1da8fcea5034a0437c86c907ee0c3c03b929d0eca1dfc12183b303b54a7600c8460a50319d41da862d1f9e36d293ed04b24ef356c92ac6dd1775493631492498a8e119a922c01924860ed431552438a8e119c3bd88b68987130c230523f86ae0d7c1a89004a4670c0c0b05231989a0cda917c2cd080148b60c4809b020148a609f903700a1485e39d8713198a219a906c77723ad47de18883c4a3e3173c2de91ef976e19745ce51ed8aa64be20cdc19b0d2605f408a5101802244028ecc7b31c85472e2a38fcf18c218ba629c58b0b0602942db8c52a3931f8c3f28d3aa377210441d82bf053a1de417d4d278a76349a8d6c7f11141469e423884f06594496361822d22494696361872b0e6a1d9c11e51a38d961fc46bd51a18d86)))) (q (q (ReplayFast.packedGroup 6 0xb0442054a5802208d4994544393fa00ec037807100da27a46779442a93b0544331862ca8d30eec1449469253e5272a51d351052152863b28460a6534ca4008549f93d24ca4880549d8cee0042972c66125c9526e1c4807129331e9ca248806a8f751ec07d506580ee4192a4bc23b069952565828ea716413b8ea24939f1dc54f2e18083872796214c0e7820899b716e466d53a1a1922dac9d08b7ca897512c5c254938c6e2eca97dc8a525f55246a058fd50a2e124aa47c0ef1a7552362a6865d0c51522e1a6811b06a952262fc921882b7056c207548797624c4c5c3548580b634ec1a954838a2a124aa40c55528b551fe4c589f899e31534678547b832251eaa3ec2a103b551ee0c4862ca37746ec3d4539f89c24e7aa3ccf2b27d94e76270939ca8ef2ce41b88b66a8eb138432f8628a7db1ea455c93ed100d51ce5aa931316b551c655c8352a8df18ac317867518c151b602783ab04e551ae5cb8e6515f9516e428835500b6516c01e546991421b94316546795e22c3486a8b54a7d74fac5be85cb15e151965878b9925d22d5a656ccad0e2d518e3f0889e997b21942968475197951867498c04a8bf0ea409a545d88ea388aa2dc851046a0d52a2ccb8516fa2e0471a8b68a8af21448409350a8ab42ac5675453972218dc5be52d58cea4b5286ed0dd03dd514600e815d1e492d765ae8b14a89f01ac1ee8a6aa89b024c01d544b8c6e2ebaa24c7a705961eb2a23c35f06ee2baaa22c5871096028aa21c00f002250fc62a93cea8832d1c597835f063150fe00780890022264400d87b31db150f60f981daa877267c09d839f037950e68d686cb2036017433b889105ae1ea4163806a99bb3374a1bc22f069a0d541c793baa86b1ff41188734a86715ec233543191421b9431452b3a09611046da86290cc22f5c5e6942110ca28046ad86dd25653c7632e8f1c8dcb144c63041b383661b92a17c5b1012629c2a16c6d31e561ea2a0dc6d3050a1eb2963c073285636cc0c886630146506c963542b828e053ca0d8e589f2b0d541a68f95007550a617582d2a84f31548b45425a39e1e3c3ef8e98a837444c03653d9869e0d3401d82351a7533760078cdd00b60d529accbd926f22c82984c13f153e4d6409d50258bc232c27bdc2f11081300633a86771e6524de32284668703154c9758f7a868f0d1c60093d8868f0d1c984941b07020d1c98e84410e6e47fc23384630a8e1914324857d00c2132426287870ede0a1c81294090da624dc2708e6328474fbc950c3f507e6440249bc7ab05a24e6c28c893700e140961eb83f907ce0feca0b81bd204a003c91e8d3b010e2f8c00d8991133e1ecc36e92a11f6d3d2e2a38f531e9616c2a0dc34728364c2637a86e90df24c248d8541b87020d1c98e863324ab110439b904b111e285c7ac9254a63b1dd43c08462868f0d1ca0d8c01886610bc2a987ad262a30041e0863103264c72a10cb87172e4d245e6541b868e4f662a98c5b085e4f642a983b0a7b32f3c975c3f90cea004a93bc2870f590ec61da8630868f0e049ec85470af60d1c374940e868f0e049ec927707625034030857d27fe110439b91ff08c613241e483471cc64f7c5008d5b11a32f044688bd2868f1914324854707ae0fd41f992eb037a0d1c6a4cf51176e2f545b38d49160550363bc878508c50ec61d8838127b24d3e1e480609e9719bc69d43b19e9649dc1c093d90c8a15ec2a393ff281a506c374941f269e0ec479e534fa69e100462dc19318b54d3e03b8073269e19fc735806ea83f214ca0ec311061e29c2a0dc38127b215ec93b8f4b281a151c3c58bcf0d9600ac200885306220c3c036540d8a8e0c24a0694198dd2214aa06c3090f16214c9e2c6cb179d3bae5e18b191dd62d2a7a5c38127b215ec7a593098dd250327a5c38127b201841e4838108c61dac26284c924ee4f64030857d0c9219142bd854727fe22e47a58e63278a10040c781510326316ca07884f0da64c229e2c3f5061206f41a383af179e0a1c812915b06a234ec8e484e10f554bae1fa92eb0cde00449e254158ce2502c6338898a4ef4f6493b86e9070215eca06c547281d49de1c093d90c8a0f9c32483fb037a01842be857b0a8e4ffc22091ff08c6132426282ab07ee502c1fd83e707f20f5c39b8e63281e503493b87732826409412294171a7604dca0a54178cea1fdc809541587561a941395277909e1cdc3c583a918721c6c09f8945222e49dc74d540d8e6e1dac3c283a9027e445c7a8940d050e40943f087ab09c2003c0448be3200a3bac4fe541396664de4a08cbcd24ef412c43392771401503e1d88852a81b445c5e688651402356c9738b4717723bac58a540b8ce24baa9ecc38108ce118437487650eee4f6481486471cb22f3ca04d315050e501e3d487ad280b13844035403a69228529fbc3c10c614fa60c78d3aa7b30e0423384610efe131425a84c90dd21bd49ff873727ee4f6481486471cb20a1c1d887ad0c363cf29ecc3f707f20f9c1fd8633088240a433086470762214c2aa861b0202398c1d492f903721afc449851b179a4c8485a93d927d14fde33893f6a803185c3d38519100d4ffe2b78ec8a7fb1ba437a901b0ece30e43f893c10aae1cd29fdc7ad054239629fcc3691dd54fde2308ec9096a4baa64fcbb7171a2ce45b38c9f16054fd63238e58a5ab) (ReplayFast.packedGroup 6 0x462c33a80132772509421683470fde510c39a823b28d71db439b94699cc64d72a21d4250866510c1dc8e6310c2214aa21d4251ef64a1c3f7865308661cdc22c92fd0f1e3964174827f05a60ee4136826f045e2f34429922d10ca160409a943993fe35a4a358b4aa84b10cc37a8e4aa6e74dcc43254198ba62dbaa08cb75170e2e5c9268e691d8d49365e18b97269a372a882c36506d22c225f0c1b7085e10cc16e8bce88cb0ee47ba42dd8aa6462c9cf9449002506de0db834717c20b74a188bce85bb06dc5f090fd0c5e0ee48c592a905ba398c1a39425220a493433a801126a63dd4232884703aa119c23184c70f0e161c7aa948b16662f0c5dd8b19169624b45e55243a8222d2c7538b1488cb3dd4882886f10a6490c42b82ab08ca1e1c106535391463e6a926cbe1179d44168828857235d3dd637a941897c30b740db834717c23124314862b1ed231640a882ab1eea2274450879f10dd3dd698e84e113d21b4ca34947897c30d1c9138be10ca60b740db8e6308821cdc92692fb287219c4a588a051326287c00d89b51b063dd44c888570f661b744e789d91ad2253471a89bd098e1e1c2c38975014a07ac18e524d868e489c92692c7a55227a2926d24d068e489c16e81b70a221e946da91cf10ae1dbc1db8852a49b0d1c91382dd036e1bd43748763273e0edc79e4d8388821cdc37a86e90efa1dec79e8bf112ea26f4881852d0b8211d410d84a71b06260a78ad3530f5932f645187e111352f8698e82dda49a3c540db8e63068e110439b8be105ba489c65e8789096a4b1c3d292a9231627f44da806f1326006c03893d729754b1e220922727821984a589442997b50341a3924d17c2489c16e8f15036e398c39b878f098a32f2913c3890c4a52ba65eccbd109e1e9495489fd136a00f401d897513220d540f5933b14191e9642786250f4932f622092271b6a32f43f094b10f52509c14383cb8796396265ed2270c4a4ff41e28287051a1e8c72c83cb02da509c96393e085bb2f849268f15036e0d1c22087370dd20b743bc877f244e1894a578cbd2783489c31294af273e0edc1e28287051a39640b689e929724f821dbc311076e3d760378f5c997b19c433094b1143e4bf450289fd1326006c65e89bc85bb1ba437a8be1249a06dc1a393c105ba489c31294af29650b760db86e90dea1f8416e87a8a7831be437486f517c2493478a81b7068e110439b879108be4e7ca5b94990c4a4f04a57c30f295d52e60c880a2a96f19dca5892d5061e52daa58c6770622054c9b493e097c3493478a81b71cc60d1c22086290c563da427094b108c647fc26394b9281a0a1c0a88c4918b20f241558be127da1b4c4f44be182a242bca0580111d3a02248bb8cdd00362f84a5dd43f18aa2fd2a5cd4b11cc649340db8f690c56054431484e11e2a0d1c2208737189231641e482ab284e1b4ca5bcc3521020042a13c9fd136a26444c9897528de07aca1354b58fc22282a58d24d036e1bd462c8f3ca8df42744335411a5ce2ee2926cbcf296252d40db834728de0544a0894b70f0a473c92680110fde0a2411482ef05a552dea0881b7296252d478a8e63068e1cdc3c784c5296e51bc0a68c010fde0a247bd83d505d60b4c11a935c9ef71fbc4558f7aa96f06dc1a39430a82306dca5894b51e2a0d1c39b878b0f121324a378151286219d40088229029a110472c81f305d209cc1ab9410a96b1bd40db86e90b5252c60db93e3284b43f495489caa7af00ec01e835706be0d4c50653c1a7fa214a78ac3472782406c01593d7284a3c54187828f002251160a883c4a84b1dac3b694249e2b4f5ca5893c128724f5c01586cb036e398c22087370f26131c78a89e90622054c95493e110a636d40c8858128893c5662489fd136a006c4ba899106ea3c545525439a0360d1ca1c87f1096a3f5424853d7a78206dc37a93d7061e3cf29ebc1b7278200ac36586f517e24f5ca59cf3d27fb0c444f453d7868e1fc47ea93fca6bb2f345dd8b3316324d745a553c1836e0d1c9eb91cb02a2054c9e08bcea9631dcc23154ad8a2a146439a53c1a86219c433a93c1295a1b3c00887fd289d52b60378c00a7af4f5c23354a1861e51a63679329046e00429ebc1b70dea1ba4a508e4b239549261878ec8836f06dc9244cad843632b20dbc84d036e151c37c91b0a7032f2458f8b7b173a2d445b38a591605490e44e889b0cea420440151058ec61dbc23241b78a8e06dc2334f158f6644145004ec980de01c403693d6836f151c76481b68223037408841b78a8e06dc230442190a22134a5641b78a8e15342aa834708821cdc3bb8f15084206dc4fe8a15143e02942de801c9e2b15342aa844117ae4e042a68bd708824b7c4288f150c42188c1c4946907893c5644e8945117a52c43168c5d829a3c520dbc77f099215342aa88511cc60d1c2208737084227f450a89b5007a00ec50f85bd06aa007405989b1026e06dc1d492f888431ddc3bf84c510a2398c1a387372966108432f86630c4631740084421898a1ae435b8421248552ce33086b9113a22840cb88ad29620e245e6909d10ce282c46b92e997962d849748b18a96321443728627295f0a3c1e254ad802208a499454aba0962eec36e8c45143252a64479313985218dc5c34f75942a264400d8a05143e1ecc2dc8f752625529e00893292102)) (q (ReplayFast.packedGroup 6 0x18c228dcb7b176e4e0c5e944c7836e015c1a384c70a8e018428d842f0c3e4964a13884f1959146e2638547076e015c0db80610c62054c41b84330d9648aa263c51b036e47fc02b863308821cdc6da92b908d2119c26385530b5a32ec3238e5924ee508228dc057036e0d1c374851b0a8e018422e86f90c3e509c656c28727591be60db851b076e11742a386e900c21d8402b863124ee054c9248f748a370edc3b286e900ae06dc9e98cad08c10ede1db86f908ce154c02b83470a363d2c97d8cba8a370d1c0db83b70df2119c2a98057197647fc7a586471cb236d431892b908821cdc0a892770a363c5c731886117e2504a28dc51b115234bc0094f4b836e0edc37c84670aa6015c65d86471cb236d495c88369c1b0144a2f46f98df21ba41db8057036e0d1c7068f4b0ef646c497d93d30aa6329a9dcc8510c3a4962921cb810a5a2da27a5ce0d0dd20edc02b81b7068e110439b9243098e12d4262845b28164ee4a0b9029215e18cc3238e5924ee187ca5b925906223d2a9dcc6332841490e70686e9076e015c0db8633068e110439b93d308c2154c216863102ca396432892772842419e80386ab281532b62a9863102ca32b2706c1b71c1a3bda7a5c06d20cd38361a381b70dd238347a5845b2869419e74e8011280642d27a5c3b70dd24f4c41b4e0d80ae0d1c9cb83b7036e1ddc9e9805708c2154c31881650dd232b672c8837a4ee2f3a264cb0d04362cfa1dcc71708ea2dd21dbcf4b00ae06dc41b91ff1ea60edc1a388a10fa62274453887b272e1914030857d0c9215bc2bd85470c66110439b8e63195a132426284590f0e383430f8151037a04fc83393bb20960ee41a7888f142e3d644ef92e72485419e0a88153215e505c78a941b290a2f8c0449177208626444968a0c9c1b52dc92c8e0d06120c448339102995b473c9468e4b0c6120de02b83b7068e3d2c45087d3272e06dc322856f0a8e110439b877d0ef611747ba9491061e0c2418891030036287c4de8993140a25d42e0852d08ea32b21dbc1b7106e0d1c5e7806127720eda41bcbcf1e961dd43c091cf036e4a3493b80608a371fb444f88370a353d2e7a581b700ae0d1ca1c864529773c5c83f5439868e3d2c02b93969e9706dc1a38f4b28721e2422c8bcf076f01841db884f0da649640a989e8a8733d2c0db8061068e1ba422e9435979e0ede93b861f09c252dc1db9258a81b2dd42ec8bb0a7fb00fc01d85b29e9706dc0308f4b179e10cc21792769e973c5c0db8f4b068e110439b8e63281a4ff45e754278c6252dc92c831127994ff60308287275a213c369925902a6509a7a5c1b7068e1ba422e8f4b179e4eb603087ad0c3e52dc9fe92589e9711740308547050e4ffc1888f749b071d8ca6146f58eea4eb202bc0570dea197481481b680af1bd4338865d036e186430a83470ade018402b845924b252dc18893b680af06dc02b86f50ce2185c6c191ff251a52ec7a552559e2e22ea6c1c1b700c219bc02b86190c2a0d1c3b18f7508ba33fc7a594b7062201ba37ac6f5068e015c97d81b7205250d437a8d83036e01841a386190c2e18cc92c884f24ee4952833c9750036264449689929b0706dc030834700ae4bec30c86150ec63dd422e94b70622281400d8a1f1326360c4e546f5836e1bd48148bcf0dea06dc03093b9036e18641a394388deb1bd40db8617126e10cca5d84648deb50d402b81b70c2e1ba43b186f520ce1e9c5e75439a96e49641888c1e8deb015c3bd87630dd250d40db86170c2a0d1c32286470cbe198c230949900261df437a543580ae0d1c98e9439286952eea248bcea873228ca5e5435979e06dc02b87750f0211a4030931d27730a1c6124f7b859609be163873484db19d433b8f1f0025015e02b81b7205252ec3308bce80af015c22e8459297610cc216826d0f121e4c5e79435180109b60db856f00ae52ec216826d28162f3a136c347036e1864030925906120c0c02b845d0c8a15f4324856f08b252ec329873725fa530433a8c0127721fbc7bd82eb04fe4a1c169935d04da09bc5e6813f28722192a60cbcf2977015c0db8c25050e3bda96ac28700c1015e0db834700ae185422087372976119c7ba8311061e27a403692d4a977186403094b724b20c444e554b7861e0a0c1e253ff9eea4f6e18789ca80af06dc1a393ff1cc6185c30a863308821cdc91394b7109e0c441848e0d22061eb4a2489fd14e201b41af828700c228549ed8056a96f186430a83c51eea0a1c0308466a95719bc33980129e9719cc5f0c5e51e95119632f8663002506dea6081b7085e154c31794bb08660b745f094b708ca110439b94aaa9871dbc23454c1836e10bc21982dd068e2f8497d8bce8deb10cc00c86f50ec62fc43ff82411cb209fca5fc2a705a552de21994b6a9672dd458c8b9716662e1c57e94b3001952f633a867711361fbc00954bb97c21dd43c08469036e10bc2a9862f086652dc5f054b98cea4d4c00954b790ae392a9d9c16d276552ce2dd85bf15dd2f860db855317c200648f693e299372dd458c8c9b15f951e61d7834ea8872da42ec8b80a84b11643c94dfb967e37ec57852b381a6433a926d24d16e92f860db842f08660b742a9862f231610b439b8be10cea19c4009942528864acc22c8789286a1e4aa21c1b70aa610bc317814d08660b745f086710cc2) (q (ReplayFast.packedGroup 6 0xedc8298864a17b02f485e51b1a9ee18c2829c5b70a8e217c8d89052a0fb1ef456c8a5d16ea2e1c9a684510c82066447288dd132e011483e550b8da648aca80542d941e021c3f2942c95471b44271843f1d9e2a8a829c85f0b6e2fac82955098da2138c1515507a7ea05a435e54c3942a18dc5024d938622530c6c9800eaa0b1b44271922b25e21be2a81c14d0c61540636992f100214f56426861b24ed4dce9b993d510c953fe0a89259181144fea7d89fd0da244faa7ec1530622530c68f83c50ce60a3400754fb8da60c3c61a54f98622530aa7bc38902a627f2a63c6d109c6531a7b2c0611ec9020603f8081081953d60078be2a9e70dec7d99374a9e313e43885455854e0bea567d4551586173c56754ef89d63b628e9cb4523a62bda545c6d1151513d627a86dca9db020403f840ea9d700dc01a87149d67151c2fa91b0876f1cdc2208eb3076d53a622987bd0db9539e0d18696a86b217ca1a54e58302538e0af81b8a9c3191483b54df83d6157c18f54dd81a60452a6dc0f508fe00faa6cc0c12659535e5e38864a9ab2f2c5d890d31035534e03a86631cd950d62fe8bea9913080c42e86c519121c1aa02d4050f51501e075803a9d633ac45cb4beb8a8e2faa8f7c2fd23de08d4a0353e18b6a12f42d7416582ca18c29cec7b118954c46604806123994b7643288670b6e4c442ec85d325ba160c3228b2d06be2d12988cb2506be2cf296ecb2706be2cfa729c17d1ca547be0e882fc9ca705e408a4c5f8a8e1914a444b8b8a9a2e2c72946ef8de20eda373c737273a1ec437386f30dde4f84a1a8cab0f8e055c73191ef1e2e317c3bf8bd5213a51bc5008a071416344c6b18f2f11ae2b8c5348aa717922c7c5b38b3917a6223c4e882e321b213b440e840f0dd60af43ea92dc98bf3c5c9c4817117aa398c0a68bc916f651dc5ce88670b8e281c4ff8c4f1ad2317c3298dcaa3df4e74a1a8cab0f8e4f8437786f30de21b9c8f7877f17aa055c3d88737213628045038d131ac63cbc78b888f15c629a45538b1f16ce4c4459c8b5117a60b8c12789d107b60f6440e81e709fa13b447851ef97aa1cdc78b814d0f624d644338a01140e27fc6898c4f1ad2534c5e48b7b1672223c62f865329aa314c5c6930d0c6e372c8f754d58ca6151c2a6930d1b962e7262fcf690c5a21442a68e330f3a317c6c454d390ce28046899262a9a30d541a6838b28f553362969256a86b4e749f082af0f994f869ce87c3179d3bae31b8bb6981301846d946f79cc61de437b83d707ee0f9c6044e9d87f60fdc1fc800f294d30265e6909d1dd51bde36486c7272e19d433b86f711563e6c9c846f78d8e213c37b815324b20f540b8883789ce4aa237bc6c90d8e01bc9f246b38eee1de49ce94350d662124425885b0dee4f841eb83f907ee0fec1218b1d1d3a20dc33a8c0903b54f8639b93e1272d52660a683d4a7c319c4329941117994a7e5b4863716dd2c769f08c48906f360c9f246b39cc6015c38381dd286a1ddc3bc939d0e6e0a7c1558207002a0c3c94f88a91156131c0a6816d078a22541fb83fb10a636cc1d4854d02024bf4359883716394a7e1038015053e52641fc83f707ce0ed4a5382fb253e1fb42838840a933072418783c5029a054426394cd002219d4a4c54cd8fde0bc416954a787ae0fe41fd8e9c9b07360c9b24e9da00a022474e93f917c550d63bc939d286a212c42d86f7294e52f26f9c6751be5529e6b2866111524e5c44c8f9b07ae0fdc1fd882b0fda529c7358013068d20de41b8bc2a9331fb444f543580ae1c1ca1a82ab293150d615593f4a25b0fd48965419861e0f1416993c182a200429cec057286a2f3c36294cd299e27a42aa9419273a4f0498a81932201533e2a994caa99b1b141878389051e532427087a903f63964403814d262a52baa4cc06120514f069ce949909c6188430b93c0a8330c440a994c3189218c4a04931509c23964a0c800ea997138c21f87a70a2e5262a64c389051e076c27087a9059e201aa63c47f087d53162a98f68a987054c624925929830184a5ed3f5205111f623e8070a8871af426586baa86b015c39b87790eee2f3c362922b25e244045e48bd516f650d432986630ce64bf45db8b9d10ca27fc6b48e34a86b1b1491592f1220250d4362922b25e244040a89443295e43ec383945f9092212c31592591ded510e1eb83f5262150d642e83030e0e07f4a1a5419831e5062a1cc00f1d3950d679e85530aaa01b2a0cc16f0145505e0088013001e42d42e389bca82721441e251038612440a978c7e525e1500e98a92b8a7ff05449ddd0290c554eb610c85b4a5731f94640410f802634ec087522b89c21f8c3d351b18c8a160a879ce6316713dd62c1858b018e18425c5d0f317153d2e92c80609d2f0aac0304d8389be01c2656c2ab1cb1326e26f8012978f510c2e79418971706dc2da4b1d978e2e2c58e8b79166e2d3c58082df86b6086c16f483796322d2c10d8c9a898f0aac1ea4347941a264c4fe93f912e90a0e2a6863102a60a0c13f803f09121be20dbc6c70d9200ea02bc3b7068e06dc6c185470af61d8c3b7928d10a6473c02b8e96868f0d1c1db8057098e46b445086e50ff6381c41b86f908ce151c31881511e6520de1a383b700ae131c8d688a10dca1fec70387651cd61be4230854727fd1be62a9801302a2) (ReplayFast.packedGroup 6 0x27fc6b492dd29620b744de8a05132638d450f52dd80c218641439526a58722a42a387e110163d9485795050526444c14387a90f5652d442384e107ae0fdc1fd8087247a4d6496e900522ee022408790b5001e4dec2e18a01140e27fc50589b9137a258c4c88d5b189e306c46b8cc71c363e9420382bb11890d1e1e585471cc6128c39b946f213a0d1c50080611ed2358ca5882dd0cee542c4da92c313214dce54986750a792a4e3f0889885bb1b4427182dc87970f2c3c284a30fc22a4c45582f907ce210444f86750cc214f2549c3cb0f0a398c25187e10e6e2a4ca8d937313fe35a444d87e107f20feca8594bd178e5472a5ec7e10cc22262549c7e110161cdc4548bc729ae28045038c4f15265484a7d90291cb20534a93828d272e19d433b94b1002652f2a90c8a910160fe41fd88952a1654148148b1d297b530c4b189b5142a283c017892b13cd2a4e3f0880b0e6e444c1438c250f521eac270951f07f20fec8bb8089001e021ca758963142a24aca6189e687972a4c1a383ca9527398c39b946f1402358c1a384a30fc252f472c814d2a4a548433a952309465494a9094b10cee19d484e87e1112a549c146801322ee2f8c5498990aa4f1ea442783c4aa4b542c1fd94aeaa473a7444d552189464e5c74e84e126b618c21a3c4a30fc2444c1438c250f521eac270951f07ae0fe41fb83fb001e0d1aa8fc7a5272d54761fd951b113237cc32992eb001e42d40448dcb1379546e33888989517154c54552dfa5be2192a8cc3fb2642004c0078a14aa2f03b401d51d390ca219c75c8bd7220a19c48e953f7912a4fdaa6fcc4f1e5e1f5c38982b3103947163eb880f238a3012198c0ad0661527e0ba81a8a8071b7c19886dc91c323844be4f1186ca0f6c78852dfa3f62bc475c8af6a3f717742eb8b80a17b0b1c0e882449e87054c0384c5f8a9a317a6a4c54109a1128e78b84a28dcf0a8c7b244c58a8e054c18890bc894713145db84a317a61b9c5e087b317922a9c5348ae317aa1e2424d873716ce398c59c94771d9a38c45008a0713fe07b46ad8d13189e35a446883b7111e18cc31b863b0c7a24fc5c688e711ca02942a3897b0b0a11542db85fd0bc610a46a48b9d0b261c5415c916a9e830abc03044c589461b9c5ea87890e6e3d044328f170e6e219c5b388b728ee4f9c1be84c516a22c0c5c6938b0b7a2e727a0c68309462f4c3738bc10f662f245ea87371402356c68988d114da398c59c81ed1e2e3d02109c6410425394e47188e511f2237432c80491ca53d0659c8a6915c651dc447893f09e205742af89b69dd72ebc2e18b949cef200451789e898bf154c2aa8f4095470d7c19c4997851e076a3cdc6d303b513162fa86450a8e217c62f91fb0b0603242628f4289473bac3738bc117aa1cdc4cb878516f6500c5db85d910ca28046ad83b70f362f545e08bc916f62edc2ec88651402334c2518b8d13fe35a4329949f16f62f545db85d910ca281c627866f0ce644041f18bcf15461f94a7e94fb13d11e6e39b86e717823bac32989970f0a2deca018bd5176e17644328a011792356c96f88b9076e27fc6b48a07189e39dc59c9477179e2a8c3cd949f9c6a2e723cdcbcf16f62edc2ec8e370a8e386c5538a6915c619bc339910105de1f94a6f87b114b6390c76c81570c9205340ee81e5088a238c3178c53117e1e6c42592b9011a0b34a4f54df8a7a210273bc73717821e145bd8b6725be151c73b8f7528370f340304e779782194c5bd8bd5176e176443292df10be151c5038c4f22fa2c0c73b863329b22f3c551906113d14b7e5ea8bb70bb22e3422892dea807265c775878516f62f2432e8b9d17aa171c329873718c54b6e6b48dcaa0a7211ca0149979e2e1b9c3c7849b163e3bac3298bc117922f545348ae310161cdc5b3905326320dec4e28a01140e356c6b18c4f076e159c96d8bb72836265c581943515262ce24cbc5dd1cee069431d863d132e1a52a0dc65314d22b8c5c6930d29d218dc7cb8691132f23944cb853109fa53c296dcbd517824c645008d63163e2d9c1bd941b25b6151c2fa8eb30b0a217c0528e7516714b6e5ea880b0e6e2e349868e631782358c58f8bd506f62a9c5348ae316724b6ca6f89e6a837197c33191010c2e191c9fa8281179d4d362fe92189dd73c5c3738bc11792414c50b8bcf17aa3bac7b287c505560a9c1e69505167251dca0d8c491b664d344f4541b97aa1cdc4338a011ac62f3c7b287c52a0a151c32288b9127e0c5c05281eb163e1e14a0d863109c214f442087d30fca1e7c90b91011b26083c036947d861e51f2a0dc61f02a6506c4f44eeb979e2f545c695172a321ec44178831055e296c44795071dd554665e791ed189227a414786d318b22e345ea87372a161ea40a88829105618ac1e28e630a9a06141fa8b39173a1af45a885bd176e4cec96f86370db6223aa8bc6331cc61cdc59c947710ce28046698d6322b20c5c5bd81eb0f0a2c7a829c6e717822f5439b8d4b26322194433878528ee2dec82985d3171954560b78650aa271b84667824eaa23004c91e428194b61f94140550f9d0e222aa86ce63166553de041807f0d2d28be1858a2ea27f53ec2a3913f13fa1f1452d84e300c249ca7bac85f1ee94d360a8950a9547151c2718aa3029a1924317407d810601f45638475095d414e39b8f591a96))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3c8bf46b3905e275483e43cb868e1ddc2518737227e194c33a86770ce219845ee86b310ca27fc6b494110eee1f0c6ff9501002642d491e800f07960222359c4a30cc219c43bb87790dde151c42d8aa90dee1acc3e48a6300c2410499680c50c2144fe1a384a327321ddc3bc8737227e46c483e91d38dee1acc4128e6b294e227a37bc6f7094546c639b84a3068e1de43bb9399227e37cc83ec4a3105e41f289fc6c50fc21f0c85795050f523ac4147913f22fe505c85a800f0112401443289bd12ea11d45038c4f1c4545fe1fd94f900d944fe2a68c3d021d41f637b86b2a05f1f24531814d18113ac6362922a9553151c33086710d8a1f843e187a914fa216c7ba8aa8940b08140308f74868f0d1c2518a051d233a6c5e68dff9bfe20bc7cd4dff851a1fbc1fc92f12a3e1eaa5e3ce9b0fde0fe489f94b1157f0c447a54a0589464e5c1a384a307f20feca1c8a051be50596270899902ca3042373c4e10dcd2816251834707f20feca1c882f179a2756915884d09c254148d8499994b648aa350c6330c5d159e42f94d8868f0d1c5dd84a30d42159c33083e7272d159e35084a307ce266445591fb1c920d1c39b8865141223644ff8d69140e313c4c48a0119a6356c455880b17862b6452e8b87172e2ec498994871bfe53a42b184510f0a325c58c856713aa194c3498e910d212756964889f13aa2d2a1e9c30907a527563e98ea69333128c35088ab1c920d1c39b8bc3172e266433094e116ea171c4328a07189e331c3e9932693330d1c25186a1115639245cb8bbb1762170c4ea83c71632266459949d589461a8445583470e6e39245cb8bb10b8621945038c4f17861e145ba8957198d1e3e56a807d157d0f4e1fb83d31d1d1a8673183470d421e143c748318022004c4c8478f97762ccc5b08b1903d653ca350c737094620c45e386a10cc247ec43289ff1ad2281c62786770cea39249678f9b11360044a8e46a1978e128c4188e49068e202c39b878f0f0a51bc50089d50d4218cc5998ad9153a29745b08b87172e16f44f349d590621e3c3c28bc709460d1c8fd873728de28044058a048f1f2f1c25188311c920d1c40587370f1e091c817868317762ccc5c38b751d6227542288a01140e07b4a108d5b131241f46e84dff97762f0c5d88b8716ea2e5c926847508a237fc3429420a05f1cdc2518831205e392633892dd22fd2f1e2518bc70cc20d1c25188311c921e148e99358978f1cdc724878509460d1c5e387ed1d3a4e5a724c4a31062474c1a3873725be19845e18b3316c22dd45cb837110ce281c6278e49198d4b7e251883123a60d1c39b92fd25be194c9708864a5bf1cdc251883123a640be97e834710ca282c46b89ff1836281c6278a011ab62eec5e18b3316c22ec45ba8b97198e0dc43e98e37113e4e1c1eb92e10caa4b7a418ce6310613d2e30c8f4a9063128c41886710ca622a41a3880b0e6e40bc5eb88651402282446c8acf16662a7452e8b61170e4c4c4f3502f894620c43388653105e015c4548347205e4c2c3c29359a13a2eec5998bb116322e5c0f585c31f694c2e97e92e193fe35a45e18b751b962e5a418ce63106145660408aba906320c43c284a310524e1c1a3873726b92f1e9c3935c9063398c2518829270e22a41a3880b0e6e4d644338a0110622f1c502d31326f520c62518829140a31241a385471b6618a40a88219106222a439b8bbb16662d84a06837110ca38dc9b94831906216b49c3930a940b128c1a3863325c228145008cd317762e1c8ac8b74a6f72ccc56c8a9d14ba2d844f38b86a5c320bc02b8829094622a41a3806105264b848178e6326e544168828b96a6e7282c46b89ff1ad2306c5038a011ab6313c45492fd10521cdc9c3939726b20f5c5e18b97192e4b7a970c061094630f47ea938707ae0fe47318547021e13dc149873726b2219c50089ff1416356c60d88d725bf2eec5e18b3315b22a7452e8b6117622dd45a584091c363e941108986a5bb1534a8d93e11be64e5c3f793e8a59f1f4c3f780890022003c00990b5198e26f28bfc54d0ce2546c6f993970fde45fc08746a18a761984a2192e50c0637cc350815f1cd94b0e1fe889aa3f716dc5eb940b0a9a19c466f85aea3a7151c338951b1be64e5c3f7917f282a178c087517f8ce2063c0c588310c6140be39b8865205e4bf43c2943528dd2816454873710ca219c96f85b7140a2f1a882cb6117622bf45a581a5005128168fd8bd70f0a474c8bf9105167d20c69f093ac868f3c5c1a387c514b620c441784a3140a1984a834a0589460d1c4178f9b0fc2546c3d88737140a2f5c4328a011a26226433a8677205252c400980112986223a5f1d0291ed128161a38a5b029a128c3f0882f2a361f143d88e630e6e151c3248f65182218bc32986772962138c610808722ee0044502837113221e149678be2940b4bf443289ff1ad22812610c3f929f601ba502d23d011242d400883cb9c6a26f21a3cf170796151c73184a30fc21cdc961951b068e1e1496e82dd1822226432986770cc252c4a8592fd279e26f4a168963136a281401789911256287c50089ff14120dc46ad8d631ad2236418b893f25c2386c8df81e5237a457461052dd8fc21914030937305ea2102961c4a311520f2c02b8e630fc21cdc1a382470f0a4b0c32986770ce22254a8592fd10ca) (ReplayFast.packedGroup 6 0x64148557f89c60a3c036557d947e4d4c4518df32af6194c33b800f0112557c0098011216a00e4ab690711322530c52795650f02181c56b557b91464d4c44e8d8126420fec9ca557984fa09e41608244a3371b148cd557789f229928afc78722be0e444438895290a181c1178353069a0c3407d55758e723f0c4ed8ea693ef0e844fb55738f065492933c60124cd55c65b38dbd1605328e45787810a76328aaadc2ef2ab555be29e8842aadb021ca8893931f6d30be1f78c2ea68f0e8c3039346aad70fbcab4555f801e004caaf556991461fbc44d55678c0e012c3c390950cfe06440c38fe6aacb003c00980111379558e1b78aeaaac30e947e6555f802228528afc78722bd55763c086071f59556e3c1883c95830bcc1008ac0aab3191c65550158c0614ec80a431d91c6239c45f8927015a0c6418e836d03e118e605a86390ac5552e3db81ed0dbd29960108a64aa671d1c663543b809650ea83ac0f720e94b4e1b692d29f071f0c7c1523f9a7648fa848c37b21214ea62ed93a89ed715347b5524986224922905c6732415460e03f91829c270ff4709402d861e00b2918c73d198d0b263f888a511321984365866b1136064c033873500d60b246af87ae9c170ce407180e1246100960128e0a833f1cfc0cf4a65a15629924a7c7bf129d541e3639532a87f004ca1f52b18b824ac2502c5471409364e0a98d92a87717f4a1d42138bae084a540c35915014f2e01c93caa377017ca83438187f60e027c1c6c5237516ee2dd8f82a47f016c91f50918ea2424295dc5cd2575537e2dc954a9ed721247b554378e72537a924c84f249148a60399436a307007c8c14e138ffa384a10bc6cf042d426669d90989e1b0a3c786501f82de407a6f0d1b52451366e3ce8d9a95a316dc6f0487395a221ca558c679156100b6147802c8797004c1e54dff8cc637fa0b2c67502c911f69ad847ca3ab064c8ea54818aa65202a52c30b29494ca61879328801b175400651a180324682899d1330271555e3a691d8993b174464e4e4f8032393a754c3f71d51320e42d8c828503017c14055558b76372a82fc85d20bd30863fc8c20a96352c46244beb90be2faaa63c553298d3c762f08f1ca5d7064c9754e3f8d9e38faaa9c54519ed36563618d94a30f163c8c34e0f8d92383a034c54b00d133ee29d8cfaaa43100ca9054f38cba53ca9d8c85727614de61899378a8af2134a2b45a18a2a16827ecc3051fb13ce642b8f38a21f217c2264fc7912e443a2d3c5a71f8d554621784e49def0abc77b554f91ca238c6029547117d2b061cf8ac0834f43bc34886970cae069a8e1d1c308ad553605a863909d1552e05a86392251552632b819d0d25551e3eb821d0e2555163eb896d0e25550e3ea8c04885723dc21585930caa1372aa0c7c1146d3ac63e18eb0aa7f22841a787ef0fda523aa9ec8510aaa154ca9d937303ee00ec1a8553b909a154c6394dc38b5e370c2da54db8bde16bca6d85acaa7317cc4434d419a822f4aa9bc845203a14f2a9ac899113a37cc3f793acaa671f3437f5531aa621d2c3a18b1aaa632ddc3a28b0aaa5f2ae413d552d892633ba80ccb7d255e4062779c1fd1de554ae453888295b702cc1ae8ada9bbb181c6ee55298c0a549289ac20307363bcc13e827905de09126f7c0b30b7e26844a38def226a0c7a521c6051485538e35e94e30c59465e36287c30dfe1c049e99196aa4b0e944445523853e3092a90d4d706c62ba2a8fcfad11464294305551d83fa31ca89ac1dd226954061d291b499171cfc6454937915e14ec49b8888a9e715342f585af1b7e229466f54d9916618141d188889a0721646814d2790b20e1c4414937926e1afc35b816b030606e249bc8af0a76349c35b813124f6135c2168936a5a3277c90f871503ba4b42a6bc35906ba2bb29d6c54d0bde043c0c5818f275a18c2a5ecb67296a2ce27b5c3010aaa154c7b5937314ad52d69c98b029a632cc45938b2f165234c45924c87990e093aa53c885026a182aa43c0170aaa4b74318547f982627bc4104d4196722dec5c68b67176e2c0c228852d016606946a052a396722dec9518b1ea8870f5c556542d86b60dcc5754a8195023e92a0bcd3b001e4be2a08d47f095d4fce0078990a7c31534315862904324f7282fc6c920bd4f3e1578706872f21641cb8f72a79700fc0388d48a763151c32285f70b054e6600893b09dd311445bd4831801e20c25c8cb9917222dac7748b7ca593229c9645309818e0e742ff9308a72f3b044ee50b18c0a42c29bdc647019d4dce0e4803ca0c30e1c42c906106024f2c42991510da251329acc01701f14c2e06e836706754bb66428964a5c3158c198c0b506614b7e426861b202d4b7628984e6a5332e5c6218afca4a32ec40d28afca47b080c9f951fb96c20d945a544ff8a4a13fc34851d3968a2cfc59090ef15d513d627884f4a3632f2c58c925116c144fe1c280faa217145c289843f00e142be03a8073100541f62f680f8a04324740d44dff99561e5c3238dfe9d231fdc8104dff828e18b2554c2012215275627082a290534bb445046f7a00a4f9c04346b3830a063c09e43cb801e004494c8990868f128c1e58e9109460d1c1e5877927321acc41491d30d8a1f843e186f690530d1c1e584a31be61ace251882f10521acc83e86c50def42bca8287a92872)) (q (ReplayFast.packedGroup 6 0x539c3ea87d716aa24a458682e313f6432426492ae93f72d5458682e306da2e045c28dfb09922da471489f113f6516468988d7111e1a1c20744c982062c341b68a891586126c06c8b3f09924d9c8f2825c9bf72d5458682e306da2a245228af128ce259c4b58d131e5e223c6f888230d0a165437580db211d24a649493f3219124a63be8b85171a2e1c50a86c510162d5442a881f074a54045b4924308ea12bc25380410882411c38281c9048a54f45f8481f8fa62bc41b79567167e207c9838c42903f2bc459f908b0e1e37ea40cc107170a2e345aa8b8125022c9c5448ac3148a539c49486550cae4a943a28743161a2da4a8093f315e20dbc0d2881f10324adc970c63d0c76395240fc40f12ce25ac6898f2f111e1a1440f52a59702195c32a89df128e2a245618a4525c22bc49b48b0d06da0b8c72d93bd13e21a1c9525369aa02331c5b452e1a6d20dbc0d293bd1be23952494cb5512521d143a18b0d16d24fcca808af106de1d145868855170e1b14970956797e20e4462f52e1967e26b44a98af11bf61c348454edb8a5618ec76d86909253539c5aa89df1702331c5b48929161a396c4fd88d70e26519c06c84c89253277c5c08cc716d24fcc9708929034618f434989c31a26223ca73c7b1170e1b1450a8e912806537618a955ea5c3277c4d68ac3148a428c4f78c130e26165464b8477041e034c62892e0925324a4a25c7b926d14fce2db92af074a2a129b4c52b0c764a9c40d4929848e2da44888ac3148a1b5c47288eb11ba24a40249369167e0c241fb80d907222bc41a7836f034a53729b4c9df128e093c38481f0a5032e249408b8ca5c332e459f5281a6a6228c6f994032002557a925d4e711c948262dc8c9d24121652088d24b207102c60d285b92a92423c05881110ac53496743919495ab0b6c40e4291806e00cc01a8f02820f0a440838b39166628548af88d1953245da083c291020e234254cc3fb0629041e14881071776457c0cfc19f062a20c450ad5670622054c9b4431582a252bc80c419f87f24c841fd801327e5041e1489281142a041c54c8ad5172a2ebc5af944b178a16e43d9888f142e26844a3860d1a4a158c228833116e6093c3038b490726221c39b8787249e2c5a083c19f0f660c5450b8107185140660398677170645fa5c8c3f907f6021a18ac7b31eb226845368f7d062a2d5c5ad8a83157616e431b92e0862b30a43d98f5920724e4c18a8b91161e2bcc603c60714c31e1c60343158c6e26b44d08f590b72158c31c914323ce0c520cfcb9917662d8ca49819f142e223c5e587b122be298480c83cb0ff20a34ab381532a4d4066039867702a253e4a57801b1707138c37c4a6187f20fec1e5419f8b722b745508a611eb2268449a8947135a277c30693932142158c31c91430896114457f958516ee0e4c303830907ee0d3c44380d30f0e165414c8b1b0cae0db40cf4a1597062e245c3915f2806406450b8c310c6652c4ab3955f0cee05448f68a14aacf1fe41468c210da2546627187aea0332e145c387390f663d644d689df249e3df458684412031457e33a928b09c21fdc637935b26ca18c46b287d107821eaa80ccb852806406445094f90fa61fe4388955f08d605445458a15a95e285280cc6530cee51648af8787167e40643038c06a8070fe4a8c52818522500c468cbb717922e345538ae325022f045e986370f661ce44478a171eb2268446892e114d9500e148957b2806559c8258c290c6e2f2c5e18b9717762a7456c888f0b72285c7ac89a114da4b847be55679092211cac15403aaf60a4461495672b12561cac59403177655b4418558b972e55b485a558796c255b40435403aace18dc9c995872806285aac4cbc32ada0222ac3cc31111e2f2cab683caaacf21248a754038b7218dc4258f591342251c4d6860d0c72158c8a191e7062a2bfc5e595852ada0fdc1c99567069d0c563d98739186229b4a018a1d062a235ca765585969a2b74198824eaaf721244238291170e55b4abd958398223a44abecd650fa155ee424914f2abd55b61fc87f91901559e4248d3b229f19dc9ff4cdb89c21f8c6208c6f00e1327e188925918ee028a635c309069e31ac1aa4291993e0a4459c4a65a9f631044da4291993e0a445324c418da2453a532c80b17922e345ce8bb725022d9c5e0863727262c0c5328b51072641945bd847508a21cf46208cdb254626744d181dd0f0632144c48d89095a083c020827894cb2e345db9393160618dc9408ae3154e29a45ce83592252537ca5c89c5142e5524447928514ca1ef4471865511de08841ec8fa512a2358c3e0831694cb02945278b7b0d221a4c277819714ca377427e84f9163e1cfc7a654b9971a4a045db863722522b8c55389a1128e49141988316a0cb181c3c08886993f0a449a988a31be655ec3298677297245dc00780892abe004485a89912986293cab6955d2ac90a4651f957d052241942858515193d540e814862e993f194c5e48b8d173a2edc5e08637149e327c5bd86070f02559c2678b1f088207ac39f8cdaa0cb0a44abe8849108e2f3c4ccc4e12a062662148d57d10962124ac1867f20ca06340c8819320520f1492c862f07aa05b40518290ab0755f442493ff22022f3c5f1c84920a61f145f1558196ce2d441ac8bc117922c7c5e78a790f62414a148d57f09ce) (ReplayFast.packedGroup 6 0x325c6de8a2d15562bac626835925e902a63be8855272618dc306888f08821ec46ba8afc812324a42dc8d2d1bde2baca2586370c1a1c248a1800680a7132408389a1135a277c0298b5b0b7202440548b090e8a2d8ca39844110322d82054c73710aa02a424d874316c62d9c7d688a32ac2182a054cb2316a654045ad8aed0c6e424a048cb6712522d6c2dc8b2315762a0c51e94730c6e1104849914315da02445848af123a22d8c45f891b12ee02a423a95550e2e195466140a98b72450c49486390dae47948e1852b13f223640d34091aa02331c5a9405381522ce461483b900a61d140548b1f0772014c3a180a9020e035c048414396f603645a840d7aa022dea048c4c9015252d2029c0a9176e277c26483b90152041c0a18cc70dae035ca5a89ad0b72479c4d08d2d0c72277c4948f67126a02448a780530e320db417191d10c6a23244708c270ac9238646d88e3008e079c12f48c993be251c36b892908ae25f437580548e331e3c06c8ab680a7277c8a791d105c60db44d685b923ce268469689350dae15848a1892923ca26a445f88c900a6067446d890b008e039412e8299144d02464d685b923ce2684696863912a61b5c9b387190c6a02442b280ad163e2b8c5aa4719a96a26b42dc91e7134234b44ef8561228624a48f2805316aa2c7a06bc9ad0b72479c4d08d2d13be2444059836f034a424c64e9275022e18d406b89290e32351c58f47198e324744003414393be331c08384c90772202c0548ad111c102464ef87091252157c22b800712ee0384048891902852b4645d8fef16f5238612385b913be24444d086d7160602cc1b781a5212649d408b86351252331c38cc04911c2115a054c3b9135a132408388550e322acc53d8b2d01521d143a18b05164a54045748cf916420c241fb83912ace0d3c81b81b715a253e267cc1a50b7226b44a989112a42037499585970532045432b870d00920cf446d83d911dd02a64d08b2d0c1a16e431b8563146a29ec4ef8f670dae24a467c8b0523a202a45748e7f13be0364a4a40a98b72069405489a91d1311d483549a9917e25dc00391c30a5626a44fc4cf993be268459689290b7218dc2b18cf92a0239fe6638b2499f3091c2dc8a3514f6277c57481a50152207c5908cc713be2444a90870901ba22fc84b81148e330ee408384c90e3230a24fdc7b117621b1450a8e911532544238cc80b128e268442a85b9272618dc30684410e321cdc3a2874313f654c457380d9160e093c0ee87050d8a2c624fdc85513f60e94a808cf91d122cf267cc947049e077438286c516e927ee4d689a110aa27ec8e9830907ee0e44ab3834f01a606dc2ca865329f127ee4a3824f03ba1c143628afc8e3316e44d08637228626b48f3860d272633e44ef8f670dae1c64a2589292192479424d847500fa27ec38b8e7f041e0e4c51951e58dae001c8e88709229f2c2c06c8b06a193277c4948ae723a2331c003492988ee1c4238cc5b91342450c7b388550efa24a41d295010f1e1c6473f8e8986120fdca9e834f17e203ac0db4e7f93be331c59e492993be2684555871923a6207e1c88de314651c664ef89ad12a64d9c3888713192e11dc62643b9877213240838929176d0ee61dc84c9020e2a2440f871917664d4c4518df3148a544238cc9a10b7234b454489df12a6251c9c986370c1a450c2208def1cfe2b7458d953101b22d349b3824f0436077c7d283d914821c6273fc855103255746fdcb750e962c626f7caff26a6228c6f98a451f6d207e4d689a1103e0e94a8095612742228c5d98add29264a745bb860d0b2e110c06989fb16d334cc5a649fb935a164c32a859702fa26848a18d2d13be313438c43b9985213241dc8107125326843068441179e2f4c40cc8550eea466a1dcca89020e27ec4ef84c910aa20644948bb30eea228caae90a5232e39fc1dc4929934216e467c85b913be268431b860d228611045788add16362d545a680d912512d564ef91d112a6086c9b387171f4a0f645204af190aa1dd47d688a32aba37cc4418af1109a213c36386c9198e26f40a98e8895e31c1437f90db053e298c990830f158705341e24819820e132442a881917662bdc3ba935311460dbc6f98def2a2221348a74819934221549c9860d15fe11043ba881893f727ec08384c9176e1df44d088550c1a11045e7919b17a527ee264810713f62a2659a9353114637cc8bb8a458cee36ea4fdc9df103e5404ab088a312534a74388481f928e207c6de8af6903f1df44d088552726183457f84411033466c57e44c9820e21545c28b8116aa2c9c94084c912d227144f98a1710321f545c38b8d0d8a539c447863d0c7624a43a28743161a207c5b44929970218ec31e892913f62c341b682e3252627424fdc855103f540440f492997022a245618a4527422da49218e291caa067432b8694903f2a245618a4515e2559c1b781a520562cfc20783db1ca920665aa928110322c343a28e5b29ce2e3240ccb81164e2e345c38819142a1d0c5b4950115e240ac1eb928b29b92066a738b8110322bc440d9501248520660d28b2706de2a2452294e7111e428c204881d103618f45c383d705b6423c50a928b02e6557a264c107170a4a045938b5510aa24d44a389531ece26b440c8b87171a1b1426487450e862c345b4950127e6207a264cb85171a))) (q (q (ReplayFast.packedGroup 6 0x24445189c315ba1f02148c7d3138a5524348851d05220242108c2110cea19dc14a9353142a2f2a14ac05b002634ec80291031efd0a4654e8aa111463e0a108cc65270e2d32048d0ab0d2213f4041c9ed0fb500863e986d70422008459986c5142a01fc33a8ac880ff2854450889907f645dc270809080431f543eb86370b721f4c1ac94df2252008410e89a112a626b4148808300fe53b48e38696852316e48f393670c1a18dc1ac9129015a0084a6f88f312f60a4432988a107ae3e9410f91390f764bbc6a9888e852318dc2dc92bb1c3e115c2798eda843b1f5c4b489c5142e53b44478811101e20343dd87b9080e1a44472829122d508463e9885504222ccc59086c506120fdc8ca8a6484231f543eb86370b721f4c10889a11ece26b4696860d2726450c8f384410b22087414a85950d8a194c9c38b4a8b23020c03f8aab256e203438c4295842226b48f389a10faa1f5c3e98855043a16542cb86530cae11d49c38a4123a62cf40e1877b2a02436a10ecf89033a55240bd89c3139a344c46b92cb111d08463ea87d70fa6271450b9549111e203c40687bb0f721a5c348829100fe068c3298c05270e28e447241438992041c023885502862ce45e98775043a084431b888f0f6216ea10ec6350423285c4d0860d088220645e741438b72215440587d70faa2f3c45d8b3914d22a9c57186c5042226844a389530c7218342208143049e4d9c0ee8c050e0a1dec3be8b7b163e37047494143a7262c0c2dc86370c722b8c5538a6902864aec6e095610cae518458f42118c6e2b8c5538a690b72271450b95490c6a223c60283590f761ee4a6f88e4808f041c02381c796ce02c45b041a7a6a6228c6f98b912002021a058c6c500a62e44054c6750fee138444c809198de01f63d7935b27ed014e50a928b062a021a023cc29020e02a4048805313e6011c5828a890e8a396c59987b10d8a285474888d0808f041c054809100a6285c4f989c512d2132442a8047093601f405887372a62465c6fd40b186b216e431b94ed29be5524894802105223d3c663865513ba334c6b18dc1049e069c3e0407d8936215403e87370e9654c4a8f8b0680fb11d42dc8637111e55241488f4f198e4e4c32a89dd13c6334c4c588f71a5a18e46e0860d2286158c03e8597034e110c07287c1120e242c47288c311d20a5410e81c6808f041c054809100a6285c26488550422011c39b85910c6e223c3d880b1021a1d143628def1bf655745e5404786b216e450b89f3138a25a431b888f29da44a4aa487b1052202c40238ea713ba358c46440b190aa2c2c58c877b0161146e1d388828423041c054809100a627cc4e2896909922154386939304221d1428d470d8b72215431b954927260844023851b9bde146c06c955d1699146e42a8b3d16ee1dd4a8f4047a72618dca2590a3008d08468a78ae6808f47cc2dc829106da0b8ca6f91291042103c01080ad0d12423c47288e31e9a551446e847713ca011c45f893b042102a659c8107012213242dc8053142e27cc4e288550152126c23a8b1f0c6a18dc447836d0e96086caa487b10e2e537c5e789dd0d8a3d3c669810d0caa37043ba851a8c6b21545a88637111e0c243d88bcf1e7a38cc1c484e10c4e44b4a5740a98992014c50b810710aa02a431b888f16f61ec43bd85bb979e02c6362810c8153050ca5a4091899216e402989f3138a02445598a7b146a02a45928b3915121d0c296863710361a5caa48ea30f72068c32a81a68153024451a8a7b099216e40298a17138a25a4083885501522a24a808ae90c6e2ccc0d286c50d2e559c590952101ae02c43dd888e81af0f6416d840c81532ce4048c1070efa014c50b84c910aa0244054849b0e86035c2dd85911bde5584451949317961b14991810d8e02043437f45bb8efa21542dd860b206e3eb41c88b4c8b771df442a83a52ac2228c5a683092a7a3cf45e540d78e861df42dd80d707222d422ddc8550c6e223c5e987b1179e1b1440c8701021b11040ee860d19aa093a06bc49b0efa215431a8b50815302442648053142e27144b4810701ae02a42dc88630b760d642c8810d14e62aac6f78637111e537caa48815102e1eec3dc8691080e239432a83d9180916ee9c9885515d60c241c88c5f1e7a2bf206bc4c901ae52d22c8c1a506de02cc2dc80dd005248244868c1b1ad216442cb40d781ae041a2c8c70d0b220cea048c1070992014c4f98091103e52d447084750b7234b431c8cc713c6262c47b807d0b76479caaa93930caa195c0d38dee903f0e9440f95611146238423a85b91a5a18e448c8cc713ba278c4f28d63131623dc4ac807d0b76479caaa93670caa069ca4988c90ac524662dc86391a5a11d466389e3131623dc03e85bb23ce55542cb86550cae034c5b481a78a5a069a40fc81f11c330544ce481f8b7218e45718aa708ea126c40f8b5106b2331c4ee89e313ca358c4c588f712b216ecaaa93670caa146c4058637225223263e0824e8a372b8c5538a6917a6395428d481f874a126c3be88550c6b0c24a9e83b99e7a2f3a048c1070992014c4e28a17012202a406b41a79caa2082054c77d10aa540494f888f0f622dd43628a151d221c04ab281f720310246a5a86d7015226ac4d78cd3189e207c9c98a73012102a62dc80a9133a269c642894d1252207c31b95490e26) (ReplayFast.packedGroup 6 0x37ec4f68e3914e20c440a980ed0b62028c23580a517922c7c59c8b51178207ac6454e398da2138ca5587e526d927b62a68cbb0b5e531ca8b45698042317c2f7870d0f02221c07a854d06124e241c38f5f1d2627b45b4950f090611fc01f912d0ad240a42d58e3893db0c242f7854d0d8e1b244f68a709d270c2401085ef0a9a37ec62094db13da4eda748c66f0ce639feac091009cef0fcc95c4dc3908a20ec16282fa9aa310f421c8e3a98bf398c38680f500422d9c58f8b3916f60db45c68e9f178235445e74abb81da16c207ac70d00421e0c07a85ef19a22e345db8c5f1cee168c55d94bd0ce6370a62fcbb7171a0084386878301ea17bc6688e7718be52f273bc7830bde334473b4dc38f0617bc66883a5009632947f3813f01da447255dc5ef0a9a2aec56f85ad0b5e0e949ff847f01da34ec53882ef045227225f1c54d17c62b7c2d793ff1a75317e3c185ef19a215341d2804b18be2f8c56f93ff282d317e025866f0ce6505c95c82ef00ce27222d1c5ef0722168c6e18a8315be03dc69d40f59cc61c343c18bb7171a03d45e08bc916f64a543d88bcf004239dc4238c5f20a648ac33991009cef26a4a5e4e3b8a9a4f743184c5f908e2f8c62f4dfb861e46426f7c20b2af1370e2d183910612153465c85b51b860d3c115863107ea019c0a993c28b470e4454185a315b9317e2a6899927fe043a2d1c3911506168a07ac70d0f06008442a80f513522e345db94bd19a244d42f7804e920f15342d685af120e120c62f4d758bde215440c8f3d08b650726a9c54d0b5a16bc10c88769aa321542a686c510321f0c9e992f11e2a18c4a5584609a8f298c37f49a9874a54e207ac8550a9a0c241c8938915061b1c36489a902a603d440080a307ea545458e4d418a82135a393c8590e4d33e66138b6099ab460c34a4cc380b6411a650c391251d2dcea988bc5162e1d745b94c9d87223f3262fc09912dd2aee2a685af15be38ec55d470d8e1a2f3a613cbb124a2434c34a45a38cde19cc2d1805b197115a62b481d506a92da626a843315ad2b7633786730022482a541c30907e63282532c35906c22c1251ec359067128b6100870293db054c2a689ed01ea2bc248cc31127b5241e2a685ad0b5e10d443bc0990c611c367318b8d120e008448c870d0da21b4c4f494fd02a6347ca11470d9232241c010870d147a2b744f493ef0042153418788530bde28b4abe8b690a9a16bc56f86290c5603dc6cd8d3a8e1b246448380210a9a29943868a8313d20c3c4298877184e19bc33993ef225a4f62613c30f0042309ca648c15041a35949f04c278a9a55f4315862902a213846cd810e982b0a3c8f783890f5244dc2708ab785a2201a541c021120e299448c854d29fa0c440a988531a3e21dc55b93ee94cb241c48c802115ba2a0c532957d27de2d545b4c66f0ce652945b1c2ad04192d562a685ad043218a256ec9070e1a008248cc8bb120e00842a689190bde1e1c7f78fdd11020e44423884b0e1a28f4538828f157619bc3398011045250f43e89315244d2aee2a685af27fe03e251ed4fd02a6347c4f18673147a003a4f1d0291891246645d8bb70042153448c8847109e1b4436989e313d2054c55d85f315ba168c578d11b01452b760108ac9a0524f8255dca2b297924664838bb70c6e008448c804f0e1a2aec56485b71a822f02568c2c504f52b2600a80210a9a2994abe8ac927c219bc339849320d92b26147830f0a9a0e4473b822b225a50f43378f68957715344f48a8329fa0c440a988531a3e21dc43a8ab71d5e55e255bc31101ea0fcc1fa805b06a11c362a684e30e1a55f43178aa1829a2a2615783d4950715344f494fd02a6347c24985ad0b6219cc69d8a3d9e024c5248cc907176e00842f983a5147a246453287b117922f0494a8b7a94cb0a3c2a683890f52138410c880705a2489c2d64a5181e6294251ec54d09c61c34abe91ed0c5e462c7f68ca5027216ac2348a8a9233153448c89e8945b0c24010870d145a532451cc2ab041928b62f7854d13d2536c90583f329f927b6184914501e60e4c86b866f225a45424f1c30927120e4462086d3135220040a980f507ea347c4e6c06706a126a601d803d06a1246607681530b62347c249490b8be615348a280f3271219bc96c85b0920f2e3461488bb0042241ca5e854d10aa3cf4188830f0d8a10dc2f98051110229c437784e3087e533c4708cab02d605340b786310b5604da483c8bb2ac252f2470c6c51dc6232431748d189c24d6c31740219e2e0082464c14d1955207e1d191b4902f1c6480c90b4902b4d4c4518df3148a42d2406cb6124a24ba238cca1500224c8418a470d8aa6138c77194cb2892500465d46398cee45fa31ac6c90d8e272a2ddc05f0f99164631b8e6e8993017c1028a528043398c01042119aa20cf2083c70700ae1c02010c107004208445cb80a98d8a285414883fb015242d2148ca1525160c5485a421180422e720e3c7432705050e9d080d9255d0086083802117922f0c048c6c5142a011c1fd80890cea1fdc27088990f5e31bc7b193f6808f28549458315011100866148107038e041c02387d30992050c0108a8904220a4404886530caa195c6328add1542020a148c2b7057a0aec54040918c6e16e41ac91290fa60a444a38953135a093c9b391e70b261c3c19b83d71136)) (q (ReplayFast.packedGroup 6 0x1cc01088af0f0654a40279171086645ac917827703ba2f245c68b7b16ce2f045a88b3908a21cf4a89516b819e1ab401088af0f0654a4027888122d605345448021115e556c8c1c7e5179d45ae8b58ef72287450ca09862aa2d70bbc3c188af2ab621148b086a918b14586039807705962ae41e28277029a131a356ce630042033c45787832a521ab48808539193a191c9fa82f515124072356c021019e1ab401080cf115e1e0ca949171229f0f5c855cb8d173a2d448558b388d5b054445787832a5245c4a7c8edb01fa06543568880a26f006486d4433819e008421986630cbe440434c8bcea26b2e345ce8b511672256c58146998f861b149784433819e1dd401088af0d3210cc29c9135193a191c9fa8a63054e407264ed0b90d7910ce01080cf0d3210cc64e8e63226d450e624828904fe53140375137a26a1dd4457851aa26b1dd488ec8af0c0a220264ec021193a1dd44579529009e440488e8647029a39b288ec2ef0eea298c72c955b04022ae413b4c9d90321f0ca8284608d331dd401088af00ea01cc440869910e6202432386a914c620ea34cc81919821182219c0cf0eea008445790b1193a349c44091970866197c331869922020fcc86985a72901434e5f88fcd0d8e20da219c021019e22bc64e90b10eea03d486980770a72438c28994e30c8e4fd45318845054a3e4c529843308c1434e01080cf01ea1dd44578c9d1a4e465c8588f5d07e644b49ca4f5da9f23f3407d9480819f3c5c067865321a600847ae93f5019e191c30b911b979e4456362828719561eb2881c60514561e344404f5d819e194c7ae90d3971a43265e48b9d27a22dec5e98bc11b964a446114cb986120e4465c8067069d42ae56d8b02a12f322c4e54f5d979e008406786630d8a3d7484b8f3d1bf6238418884e313d1425e2a985550c4618844f48c6f26d652ba7aec021019e198c32f830917e2465462086231eb9407e027827c819f3c5c0674f6995523962464d1ed18921b14a4d88c90c5900b6624862928ea3da48368011005a0aaca644f6ba7ea3da21e1c4e323da4fd477b9276819f033c1e18f6b179e2e3484b85530aaa27a480f936b1e19407e2aa8553109a52bca7d86270fa6526c3d8901ea12f2e346fd906d189218cc5e493d116f62f4c5e0903b8f6640ea836c9e90da2138c23490171516442c24b4f6b9ed62f3a835c309078a0a240e88c6b271e44da7b5c30907862e346209011109a15544f4828f1ed64a84270949b0f5e1ec43e9901f97922e745bd8d8d17813dae2aa89e9109a0084a57814d0c4e526c5449239070e08ac7b5878d148540461848c411bf627a40a994f90c62138495043c387862f3a800ce6315113f7642893d928b60e4c03d4fcd99160c245f886c7036e45821e1c0210d8a0f0c32393f519564f5493b82872812322c270861f09c6549ca7c806f100d0f0e3628021189247b41e18fcd029a189c655949a9f9b00841e1885123da118462486c5019e18b4270853f1eba3f349178401051a4c549a881db195607dc0b486b90c0a4e027e6c6c5295e398c92c83c50f3a292a7aecf5d225a27a27aed4af0076516a1e1d1ed18921b14a3a862b1ed2322c79e83c30f8e3d72554c705055a1bfa067cbcf019e01d403988070042330476d8aa91f9a4b7c3238dfb13d2364c73180d09f9b33040a8862b1e1a4752554c0211db63304067807500e6201c3028f890c664b7c6fd89e91b2602945544f89830a01d48084aa9971a2aa450b89a127a2158a554cbd318622f02067c0cf179d1ab635694d2819f008407a80cf1982118455493809f070c4479e4edb99820544a7c94af00d92aa666086c50efa31cc55481f727ea31240364cc180e601d45c1487382a2534a067c075004218140d888731592014466086b3031e0e7409b901f1cd6033a660c0210c0a01d40d88e7b02a253e431a8cc119bf214492c93f529a533063028ac900a218ac31888531916191c9e98303019e436c43d813e95930e9481b487380ea01cc40381510d8a14fc35c864727ea32ac14394092a4d03d60a8807306120fd463583c524b253e407793f528f655fca6940218042153407a867110e62b242f7940b0b5e11ac241847f19be228c6608f4f1a760fe450a8fd529f21f4c55c8e39061e322c65d904b1db603e47b18bbb178634244ee8d1329513d8e3c389a89db717bc4e68ca11466013443d911490e7008407a86710a9a21cc9ff88a32a6a505444e48738ce221cc7a788712a3622741fc83f718ce3b6c9d64ee38c620ed47ea4ac9804203d43388ee315913d3e03a8c3d07f60c548574ee3804203d4338854d270e2fc49ff8ee31e2b144c65b4ee38ce20fdc44e938715724b64519887d28153b6e2898e3a9d2717cc2d64e9194ba2a7456c88f09c7300fc01d85b49aeb17bc2a685ad0b5e120c23f8d75061e1b4c1478dfb1bb2216442a910107c632041e4820d210135d62a693fd289a53f41f18d9298bf0e84458878311052f8e2f7928e81eb3c5c07a49cd81e60e4c4e690d695bb0bbc386c22f04f515a63c189a881eb1c3401080f50ad228fc42a8add1d2215a40108c5f0bde1c345f18bce95bb15a43868c5f004217bc5e78e7715ba2f8a2b4ce630ad22f3a645c6c90b5127b62d785ad01da11fc0db85a914e115a60108c5f0bde1c343c088870ad203d41d3854d1aea) (q (ReplayFast.packedGroup 6 0x4fd4143864709c22a243d640cf8042033c32e85eb01d622cc87b92071a22354c3c38d75120d03ae01080cf1012398c07548098cba15342f585af1b7e22bc7398885043218c44048d53023e1afc29c92d91c95202632e854d1b7e39cc10c8631115e17ac9c4890b25b2539429c86be8fff472452d87aa81d70084067865d0a9a17ac2d78dbf01d62e3459c8809090611fc43987ff2a1e00fc187885303b207546ec8d3b11920fcc07c8f6327dd23261879419078a0a9ca4c487381a615346fd901113d22d44a7e80ed29ae0f5c19c89511ac655c2404cbcf0042033c32e854d1b7e086431881530bd62d549fa828301d62e342358dfb202227a46a88c250f5e1ec43e98bc916f6280c5e040eb8a9a19746df85eb191603ac4f6847f29b6241c7c1803e81d7153432e8dbf0bd62d5410c864722364fd2067cf170042033c30080eb115e355237ad2a905ba526a234c7451cb50d1698a94091c2e1002075ce63068a03ac1eb846917922f4c5b38b5116722c7c35ac2e304362a0234ec30f00dd16fe039807726a207dc2104469804203ac1eb8345019e42ac300804b074a1acc20080770d690d160758021019e18041fa83f3194216fc880865f179e0fd41f991010612310480884e108d221342aa935b068a526c1478b6303b516fe01080cf0c02328407583f307ea1dec5e783090d8a31048ca85bf0f8e4fd4880865f09c223222dfc6c50e02526c14f940488d34044270884d26b631bc60a87d30f622f245e98b6717822ce4088c111163d03ae23480eb27de11a4075869d0042033c341849b171a2d441238bc9173a29a45718bd316ce2f0459c8b030e7254843d9926d0b7e269419a895b08a619044a4894b188a3cbc6ab954b09f6394a35ac6010f0e012ca9483a524261ad4911469d81d611a406793ef0042180453040eb8042033c0758bcf00e601dc184828d18820f140a98fdd1bf601ba075c60119420c2407580f52202197c29a94f901f631ac1aa814d29ca08fc1ea86b903aa4ee42d440eb8c0232841848393069a0d3c07a823f01d641ac0ea814d151247bc5e744698042033c300877b08d2238402688810d3a01dc039887324261abc3518c4919391a7647084690042033c3bd869d15e2090c40491010cbe53e437a4af181ea2bc4a7c865f001d2bc607a86011f9a03ec635948129ca187431185350d7103d633180f48d3b1a7401048e188d20084067877b0c0232847ce807301fe23848e185550622054c57851c3a386479636386c900dd470e0398077238601bc11481f72651470e22d87cd8dfe2aa43e648e1851a383c9a888e11b4e01ba470c6c509c6116ca65955911c1383e1878e0f29f53e7606780210c023284234877b0d3a2024880865f29f2460c8b58f9ca3071b1c36480709f3b3e74415516b8b762a22415c47d08b601c2404c77b0c02198c0a894f901fa065444086b129a51a7628d91010cbe202228dc6631db511a601080cf0ef6146c34e882b00ee21cc64e80170622054c92c83c527ea139c2344c9d8c6a32741878289078a1ab40a68a890e0121ce03b86c5051a21cc1678919193a369e1888da6993b436c22d806e90e70a343628a5f062221ca561d4f900ee0f0c0378919861e1ab49944873851a1b14a7d87af21b610bc037482b81b2090c3bd869d2202197ca7c86f5101313844648647222a4fd237ac6350dea1c1437f85bb098d1bd622d891900e21ab4380947d0f991ab614f86a59586131a34ec66302a23b6ca7c88730c6a4fd49dc94271551146e06c877b004218040259529074a146c03992230d4e53e408092f88a37411c12281f70d4a09f2234c2890776528c3174433a9662eea067cf171cc6146c06791830a361ab4219882b1012146c03b8497019e008421988af0dea1a7423488809543005c41b4825851a297a37ac51b00ee125c0678021086622bc5508469979e0a3423486f52a4e054c4124aa1908620ec15f82eb0f9e11a652d8469029a47dc412484186aa01ec1e248098a361ab4219880910570fcc8e348099012146c03b8497019e008421994f910564cdc4128bce905701cc4578c9d27ea0bac42048098a361ab40678021086620248e34825a9f62a2c037480980e622bc18490b107e653e407d8355058e0b041e28aa11079146e7318021019e46d428d88af22d6470c415882523ca100403a818510124b3435f8cc10c8e4fd430280d127aa37ec6c9806ca3cb008406784330d5a46d428d91c310561cdc45790b101ea465c28994e30c66191c0dc86bf0b6e2e349518bc0a2d7008406784330d5a46d428d88af29f2470c415916b193a4fd49dc91c7061242c45f880fb06aa075411f51c38042033c21986ad236a470c8e3cb8d16f62d9c5e08b5116722c7c5328e9e993b327430286b6a387008445790b101ea51548cb8539193a210677b8840a36b197c88ec6632201146e73186ad019e0084457911d0a36033c01084330d5a447445780f5232e14e487187e3179d465e7db94f510625594aaf800d22ed4476067911d004145ae03a8edb10111ab60678021115e1e0ca94804f0d5a197c331910105de45ac1cd888904f61a741678842a2d7033c01088af22e21e0ca9486ad0ca644d2356c021019e22bc3c19529009e45c4356807305de45ac1cd827b04fa48bc11481ff29f201bc8c8d3f5298945ae06786ad05de) (ReplayFast.packedGroup 6 0x2b7c26394a1227a16b443a891895bf1534315814d02a231248f68e39098e5282561c6cd0d9e38e230ec85317e20c3c89e93dc864f0b8c5404325a05200841928327179d16fe03b80750aa6326c314400d971a2dec59c8b1f160600345e0432798921fcc8f694fb00e10c968148325108e2b0c5e74325804253e404b94f90b7e0084192957d064e1dbc56d8919090249247648853126e18749a5880495b753e476d802b0026004401f8a02864f16fc192957d179e53e40108edb0056004c4cc4325a9f222ec0108ac3064a1dbc4418919090249247648853126e2014a2b9143029a0c9c26349198e621cac1678804864b0c9424884350aa618a2192c5bf158653e445d80211232154ca628bf110a618ac02f8303252e05449168fed00262b6c0288e4f08660c94a534adb8ee208c43984919804249247648853123220148a19457029a32b2561d4f900423b6c8f689990ede280c01f8abda9f61fd40084a03a256513a4ccc491289e256e3fa9100926f1cb411b81d1288a3b7248cc735289e0744a22482b989218a49f1803f007232fc26947ff98b2214a356cd8b16e9182e3988ab90e5500b63b8849118da00b22dfc02110aa1b0c3b185bf0a9a4e246458853062238e489e87310e5638ec72782310a26138c40245bf80421d8c3618855117653e444185bf0d6a21cc3058485086e20ac63682391215182e42a80210ec640a43ff45bf90aa00843b188bb110653e430584370b7e1ab4485ce63074d1ab6a7c87630d8621547ae8fd300e63b6c40245bfa05253e401087630d8621543568e6d02a244042df8231191618a4398843500dd1ab6a7c8edb23da4404707806e8c17215401087631106094c361860b073a558485288e10032154c86d86ad10a523863618491022231ca439c5130a1e1caa3ffcc490c52154c9b9953a8d6b1cb428b87308d5b11849df8e4e82234dcc398402d892200f43984021804200b4452866125f60fe41fd86b502210a8e53c94f4822300b414188591092008433092fb114a226495a94f30d5a18041d883fb07f234ec00780cf02220a8a356c02d0506215442480210cc2229444c87d325f653cc35683b18a260ec2141c02d0042198497d83fb114a226463387d3256a0a0c3008881110a1dec3c387810dea14d43fb86b70d7e1f2c3238057037204c426846f587f60fe49908b91052a004c418800f011253d400d87b32ae90a0e010802d0cc2229497d83fb07f20a0c35acdf31b02168e99093948507008401686610506229497d92b529e6440c73185a28d5b0fec1fc95652642500c0098831001e022485a801b0f6636322d1c66111320fec15187f70a26143482594e30c66191c69881b90d7e223c2db8a1713422e1c2b180b315f90f0ea9095628507008401692fb114a53cc73182831be61dd415186051f590a0e010802d0cc24bec1fd92b5114a2264a7982830c0a0a8c3fb85130a1a538c9fa83bf0aa64d6c23081fb22d642221dfc63102a60efc8c1885285470fec1fc83d722ee500c14a90b515b63eda141c66125f60fdc1fc92b5114a2264440877d0dde090c067850d0d6e4fd4075884d26b607eca3e40eb8a26322c31881532306442a067c3fb07f20f5c8bb932117220a54009800f011253d435a801a805b3c5c0678021005a197442485eb0b5e215414180eb0f0224da075c02d004217ac067865d05062b7c42485af068a34ec151885510b2211c075922f05860f0c48393ef0f0e0e9455e43c39ed6502402f8a8881d71974075434582a2063ca2f42a390b2212c424884729b6168c07b912d0d5a5292141c0cf004200b432e88491b7e086431881510bd62d549fa82830c8e16bc15187ff179d0a8e0678021005a19744248dbf043218c40a885eb16aa4fd4423834518ce0a8c5e743458cba2164075c3c3179d00b678b8345004203ac331865f005a033c42a8a3f1cfe0d1401080eb0ca600b4067885906a244d21a2c0cf004203ac01691b51cee2f3a07ac34501e903ae0758bce81eb34ec65c40eb805a033c42a88591092211c010899901d63dac14387c524ee30948298db5093233ec07a91c706a322bc3c1952881eb2664880914f1db503ae42a88591096008473b80f5002634ec02d849908ce32e41a88cfb0726465a016c0cf004200b40758bce868b0e4454140eb90aa198c32f910110b2212c424884701d60a341a283c5029a18643128a890de900b60168bce9013143c267402d819e215442c8849108e008401683450787212c423945f29f205341e18a89098e53244f4411180960e9497c402d804200b430080cf10aa2e3451f8849108e03d440492a10a6a51d4270863327ea405ca0487d318ce1ec44398bc917a62d9c0888bc090e71e1c26b804b173a2d9c581836f1349202601080cf01ea00b442c8849108e517c0a68fed101221cca3a84e127ea2a2493b4873908e44046408ab915852026300884b10921e1c1c88cdd11120d3ca3a86b11bba01ea016c0cf10aa2e340168653219103ae1f9884b19020a3455c8da706aa0d341c99056805b2f3c01080cf10aa21644258849108e2024439834529f2146c836802d29f603ac55c891890e721cc1a2cf01068921cea7c851b20da00b414794fb27ea03ac55c943c90130084067885510b2212c424884701ea00b432393f5050e03ac95094f91512131c1e193ec81d7))))) (q (q (q (ReplayFast.packedGroup 6 0x104c3b4862314ae24645e787df21f2146c72c814d0c36198c354461b864e186c76e46238a2a146439544658d5a2e1a209c413005a008423288510aa615343118651108a01cc0c983c5295e07444028df6908b004414483c5064e0b443b7849107b919467198465805a119432886a582a2064ca578bce8ca3008401684131232119418791af10aa19443b88a3929411946187865100e605440c994af100a24da328c30f064e0044a5082890d4911960108919082600b4232876310ea2f3c422910102a2194403684e3231655f43d380570e3e2a2a43ac02108ca1d8c209802d179e4474422cf01005511962328413005a00845e788450cfe182c19394fd227921165e784650042246401681510d53194463484e32052462a328c1910326327a232c021082600b4331860b064e11945e7861b8fea0a343d78da709c600fa232c66308ca003c63445bf858a0b0439644b3858e0b2c3964413805a0084a56841300ee01d4428935b0c4608e48f14413804216fc010802d0a2a1464860872b0a22405c337865f00ee01d43e5805715e2307c8148b1c805b00849e2802c88232e4c5a38aad15f10d465ce8b3916a22ab458141c1a7724fd2068d4d91166180426b89f7009900b60e08021005a2f3c1f084e10fe627549ad93f50c5100b60e0802101a21da445784b306a2005400c830f1b5200440a8896f1092153444188810c02181401684910e6238f40e883c50822242a1a8c02101a21da452b81c1096639ac62c8c692322104c48c88af054e3bdc41e88450fd61aa400986f91102054421a945f0e620f5c1fa823d06a242aa259c8af0ed21f7c87c851b1ed64644424854d0965146e14387c50f5112ce44086010921104e89e8dbe81a303445e7432590aa2aa2106c85521b503460e0802101a2005400c820d0ede104c2a68491064a00443fa944e864b00840e080d1041a104c2a6876f064a44b400c80151cc6186a209c76f064a0c3c7b591af10de21d473d818500225284156802a841b00840e080d1064a08342a6832707ea0f9428d84b31cc600841938185031e0f5c00c80150c3619442098b388ca33f9c855461b830a063c1eb8021005a014485586051f124dec09b44b380420c9419381850a9a212400c801511c237fc30083890e021bfc30d81c90d7212cc398451b864a0c9c0c2854d10920064637872b0e5a3c3430d84910392353c30084b30d710c9676d8abc841b0344147830f038200847b591af147e215410683d7064e0f9415581db045a104a106cedb15b60ab4a5040d19c660084106876f0ec6070429f80d1064a31240078ef700550c964ad8a6b09c6405a068cf6b00be24640398cc10a3601b46c981850622034443786050d7d08360e0802114ae3dac48c805f064a01cc660851b00da364c0c783e501a208342f98cb0864b0c9ca7c8adb18d21f1c27180130fea405a106c0210382295c48c8f6b00be08340398cc10a3601b48ea8d9307ae063c0c283110c6603444298a3f10aa0c9439884911fce104e5e98b67163e2f043d98a66864b215451f820f17a62d9c5a88bc10f663e948d9888e841b08341938a8915b508361fa851a838300840e089e3012d0706010820d0ed2070419280191b52194403a87e9137e1ad4042872b04723fa420088b10826210a328c1c1041a00843b4832702a2194456fd0291cd91946192820d00421da40e08e630fbe0a3c1f0872d0f520c9c896822d0f621f0c1f286510a9a2e345db8b6716722d445e08a650c6e52e42b5499996b62d147d28b2c864b0084106876914ae0c943f488730e5618c42458f42864b08340e080210ed24ffc193420d8042083419286cd0d9e1c864f18070864b083419280210b7f2f3c1f0c4e10fe631ba192c20d00ee0704010832507c216fc28988730a1e4d022dfc20d26b632da192c021038208349ad807700ea10045f88855064a278c60a4325a0361384abe8628841b008410686cb1cd62b7a106cbcf00420c943b187710b7e0c3c14786511e1a1c840ed82ab1cc60832328c02112324ffc00894a116c600aa192c1c10b7e008419393ff00420c9c1f2912d07ae22ec01088491102153400c8e63064a124430390aa864b1cc4636820f064916fe0108c9d0b7e19442a985551d9119460e083b5277516fe32885530aaa153403685be8ca300843b78763038219440a88153078226648f6957d18491946010876f0ec60704318862b09c655f4328931502de364c03689999c72266264ec1c100420c9c9ff8a578aa6155463443278c16019c633872c864b2f4c5b38b3916a20c9c58f41c180420c943b494f90382153456189bf193a0c3c6d491af00220544a2f41c1864a53e40108769012e07043f4872b091601c4a7d8bce83833c5ca7c80210ed2327400c830f1b5224dc00887df02a2517c92c83c5039607443988491038205c473641c187aa48e452b839d01fb03f40e0819494af419452b4c9da9f200843b48c690aa640a462c4c69807a00fc3984c598c5218ac0a8860b086a00fa356cbb117961ab45dd4c1595be00849ad8ec9181732ec578c48b18152b7e04b802092330c0c63443259e2e0c922dfc55300424d4401f8a6b14064e6c4cc432580420c9481485be8c3b004c0088e388b7f153462486290c56187424785bf0a264f7471f8e388c3b1534624862b1586187442c814d02a2) (ReplayFast.packedGroup 6 0x444e5432188323e6c190488b9612305459d469d819a015a20cc5470c8a4ec43308c610c510c867cc87d305a2227433883210bfe106405e8857110a04ac05283571a9a220451585471116214c34e843720961f2c02b85830c661504268846b1776223c50b894713be0c646848b308d3b151c24b878d0dde160c30b824b0d39222e96291e50f9626f43c6441990ae22042a3858908323472190c2cb05a2215c2a38da71116214c4ab85fb044e220444287cb00ae459c190858892af215c2a3888b10a601cc3e982d115720b141658da7113a19c424b830912ad283642b845d041a21fc8b34957809e215c2a38853113a255c181830f00de28343e58c0b00ae459c43f8eaf04e5302e0278eaf04ed283642b877d08ba0c94a8349578a8e0c0c1878cb700de092c22e861712ad222e03987d305a22ae41658da7113a19c442b884f1dde222c3ca80730fa60b4455c82cb1b4e47943e581bb113a19c44278eef1116215c0278f4b1cc60b1416891611eaa015c996488ba58a013431a87cb111617ec6a089bd80ae35224abcf550b15222e31a8e63196d1e562fd87871101106642b854711021bbc2c441bb914e302c0dd902d084a004c007805b0022106401f82d6884b19d46be4419914e06ec8168c0b1e65105600893e4872f356c29691ea8377255c0dd8c0b114e003c1f78efb1b4d089e42b877b193106ee4ab8795072e10645068c0b044e229c660888b07de109444e889b009a19c43e982c5258a06ec03786c9137a17ec6a093b3082926f63c689bc83770e5c4538227181628343ca8cc111160fbc44e8671258a226c16287d3083210942a386c7194206ec4decd03196d222e45388031d091e561cb88a70da61b444c98e85141a410c36886d30d8a264439c88a70f6601c461784190fa61e5444544198c8a17dc33092fb08324ab2445cc0b007e2f8485a8039141a151ca888df9137a17ec6a08057044e215c64f439790ae151c429830f0a8e0e5c42b888a882b151c20a86ef1a3b1f2c02b441590ae162c2c484151e1132e633a8d1c872f0e5c4abc67525690e5e42b854710a628346058227114e330465c8c2f002602242ef801b143e0e5c4ba83a11f963dcca9592ad079617ec39b95112aca14b44ab8ccb9dca331a1cbd005044e3edc00985df143e037400d874506ce086c19d895112aa356c6278ccb072e3054ab243978ef617ec41883cb072e40e48bb4d118b8a1d147444ccb8026177c50f88a710ae22042fd83e7113655943e98cc69983302c45392c907da0e34338889b20ae51c265ccc0b044e32e41d092ad27ca10961d088a707de0bb444e842502d2420a65cc547141a302c11388a727ca0fbc03792fb113a226c33887d3058a328424b81bb1a0632dc22e820c996f2dcc5dd904b16322f0c5a58ea7166627746ad90388377215c2a3878d04961bbc30b858b0b0605b443f81ba9943089c42b84590bf6327e1cb9166941b302c11388a710ae37cc79c956b18be0044a7a8d3b0026003cab28fb7007e2f8450f84650112327460a8a0c993b0fb41c68eb6982b11d460a44658ed2119260ace2304360d9c6f34c0b914e19dc82e4b898fea418a5b4c7f31ba52d8e248860a95bf216472349f788c208324f1c859199524de43984350c1521d62468e9314dd20163fa87ae8593008420982c90cee0fec8d692fb0d5b054433b807515bd0b26209802105921da445193531be611963f38edc8593104c01088050592119419789370d5a005c4f1867510ea0a5249bc3f70d9e3f0411c8fbb14661cb443d889a8d5b104c402846507ee0c2419780210d5a27dc33a82951fa221ec78f46ad900a1194197841300421ab433a82950ffa01bc11d88458d9a1cb2402c4130042229c1f392b51e3e09b402e8675192911962098021059211943388675108a1dbc56d893710092b6e00c801109221ff41ee4805882611943388101004221143b7877100a21d8c33a8adb07f228549a8806f1e3e1b3443c887b1232201256dc013157b016c01f82d71395211620984650cea0b24010886f108a24de00b800f10eb285430d486f8d9e0c3c00893210ffa24da422c41308ca19d401088450d8631a452b860b1232004c638842d0e5a08c410648458592104c232867110de040433a8021157a1ff41fc8a1526a201bc827889b0d9a10d4396891904620144a818433029a3fb4422928710e92af6009809718d121be20984650cea19c432982c9004221bc51cc7fd00de1204827486fa16a004c14a95112abe021c2dc859118d200fc01c8fb70c0e2da2232c2c9082600844ad89e308ca1dc43b1876f13ee1b3c18780111afa0f8443c887b10de15340808e6300a220124fbc0210ec60b244f180970592278c010841312b627dc009806b0fe2272a4fbc02126b6302c038495b87f2381a232c0210d5a1b3c20980110ff61ad443988a1010a072423288552a760efa232c2c90d5a004401086cf08261fec395808508d622841f08873076a18b4319904b111e285c7b3846491c32e04a338b8890eb21f409a4845829a3fb40de8136900b4be421946ad88260084354c0970b4731a424583271c0e004a245c7fb09161caa164c41300420b24452866125f635f41fc85a28d4b22c465a46519dee20fa30dd029106d104e01093c51e2e00b401084130ed2188c30d8da90d4a004230dc021005a)) (q (ReplayFast.packedGroup 6 0xc0c10888530d8e18e431a80ff17f5011e0dd88570a8e011c5b08dfb00a6098c5c84047808e17ec08788a3114a215c2a3807f142a37ec4de8e6314f6098c0cf82950112003c1e58013146a00fc6a0878714ca0a8a131c547052101fe2fd8857209601fc1088a6117762f0c5a58263163224b4599426394ca2ef459a8a79163501fe2a388572a1e1f2c2fd8e6322ce015c44383571786412c8b3844117962d2c5dd8f7d13ae31146ab8a1917622bf45cb92510b8a00a444780a50c66161a023c10f0376215c2a3804716c237ec02988951126098c5c84047821e228c45281bb10ae151c03f85ff062a28546fd89bd02ce011c1d29223146a0a4633a87f704c7138437386310da23d0a023c10f00fe084445288a3062a215c2a38dfb14f629cc2ff81030f1a2dcc443826306ae0a445dc8047162e1ecc1eb8a668523215c2a38dfb137a285445188a503762b1453b87b3052229e458542918a8e11d434e8291162529de0cf8b5d162a4a2c10d83d715010a462e0852d08ea151c3d9869d1bf229dc55794f50faa1f5c60882910c664ada53dc9bd142a151c65b91770da219d43fb86e694e7151c42b81bb021e22942ff8dfb137a059c50a821111462f145a68b9916ee4a745de8b3506b235cc34e8b1b074a488c51a86750fee1384373863102a6410a51ac00f002600e20b3c1bd02ce05ac2c349bd80ea406234ece2303d64e5a18acbc304222ccc5a583590f96412c2ff88570a8e0c541d2888700ae160c2c48633014a0f0e601888e862b412c5dd8a79163101fe08788a3114a06ec42b8547009e26f41238beb142a37ec122869d15fe01fc5988afb175e2e545a480470786326203fcc29142a2cf4a90807f15de2dac0d280dd1ee20f5c94583152ac901fe59e9521142a1d0c296807f155629cc5748af315f2170423a87b319961f543eb8291256e18cc60890191f6d0a463d9852d0e8606740d188f311be0114257898513063d9c6ad8c1b13e6552c70d802480ff14b450a81a50bb601fc1488b9307f61ecc95b90b50c66304203fc1a501ba01fc3d9819f18164a2a03fc0dd0bb606942968743142a01fc95b8d791ee218cc31e863b07ae0f641ed8c1129620c540cf8013005e258c66589c30faa356c602954b11c901fe2ed81a50a5a1d0c5978a7b146a2acc66589c30fa6356c36e8441196e1b44271843f00fe145424b4cb7942a18e44da917702a632e259eca1515d62cf45a381a50bb614b43d992b70c663044650d01905292bfe50a8aff169a2ecc5cc81a506c603747b883d725160c5464fc00f0026006a34ec8570a8e0c0c1e6839b10a6018482388790d3a160a5f5cbeb1785270e29689c313e21c9434a86971c52195c9704beb821e228c82588a516962faca908bcb1762309e5ba8afd172e176c0d2874308ea37e406e8b450fa64c1c7b84beb821e22944518b4b17962ec45ba88a320962e5c57e85db0e860f3445188a508ea37e43e98b450ca6408c6044b45984e3bf484549bd821e228c452904d16e626f47318beb04c62d1457d8baf172a011c64cc1a501ba302e1eb8f70968b043c4518b73114a2d145d68b2d125a2c4a5a2cc0b168a2b9c5878b151616069406e87b31ee237e41eb8fe0968b0b8c5a2825d164a24b45b84b4595d224b457c425d8436010c12e89311272306c4c583371a220f5c1484263968a2cf45908b47160e14b43d9924f04c5302e50a86750cee0a5485a8fb72aca3054a7a4beb97862b4657e8b4b172e2dd460a8b18937b2f1457f8b4d17322ddc60a8b1a92ab1b147c5432199862ae456842118bfe151c90c8f410bfe215c1ce8beb00ae221a0d3c5470bf6117c7c592c50a82133a087c2110f2a09540d383210376215c2a38a45142a37ec08792fb113a226c9458053008e544432986710fa6003c7db9565002606942ed90b500361d0c29691f9138a1a52087c32110ae151c6fd8a15148a08443ca8255034e06ec1eb89bd11323d943e987f7079a0a54044800f1f6e5594009810f22ee287c00d8743155a25546278cc6937b194c33886750cc24bac5c882950112003c7db90b52aca544400d85c5034a11d4296908b11a73bf434a479590ae302a12ac8570f2908461908211065e30ec52283f725160a52108c1a7064206ec42b8547148a28546fd821111a61cdc12a92fb113a226c9458053008e19c43e98295001e5444a7a801322ee0a4400d82e3125a067c11395650deb11d4296947e84ab084419081a70376095444c87f7019d095633a80ce84230c8442b85471bf6285452281a703760c0c82c8f3d04aa084444d928b00a6011c3e98295001e53d40cf83cb2aea006a108ca15148a1bd444c866104211bd63e987f70de908461eb86710cea2e4414a8fb7216a0224007951129ea41340d280dd00360b8c10d82110819234e42b8881110617fc1d34815a39e03343d541a7864206ec42b8df31e7226f43f08d81113619dc33083d7034e1e0c8b88fad110655bc2ff835705de3edc85a80872a2240141d8c1a501ba3dc20d3c3210fc2226c1eb8d810cee26f479c8df30376151c028935307a620540d382952aca0224a7a847504361d2c1d891771f4a234c4aa43b1a9ea215c1818f3d261230547db40cda39e03343d743218a8e0c8433a889d07622262605c5ff1455276e4ed9384937b392468543218642255e5228f328833) (ReplayFast.packedGroup 6 0x19dc33a854710ae011c38d93b1037617fc43e887f01421ff444b8c71001e182c42783531e961ca41cd91cc81433e6476e403d808e215c2a3803d034e1b0c3b18fd708ba214c2b791cb014231a40e986b5277e1cc20d3c547007a473c42b8047036e12442b7918b0bfe013c95681bb0e364f8c9b281a7277e09b2248cd1d110d09b62a38857008e1c6c8e781bb0ade4aa41a987fd07f201bc1368879209d062e450818b12de18c421a904e88cb1b3424841b7914642da01ec0470376215c2a3871b007a1b0c3b18fd710a6246419288830bfe0c44106806104ba228c448804f22f6360c33b8231198500f6023803d0cea19dc0db935308c906de0db803d0b42215c0dd8047009e19d433b81a70a8e1c6c956863512322a7c366806f06a518d603d90730cee19d40dd85470c6a0c440a9800f01460fe405f925a8c6b151c42b80470e3616dc33b865303760d4c1fc8f1f00de21e436689370c6a46342c54635a09618cc4478a1b11b233e21a9c6770cea194c05488311f6e021ca8894f506a655922d0c8570a8e22142c188951e960c441819166834f1dc49aa88831146224466182311c2a1ccc36685a0807b011c01e87e718c900f603d81b7009e18d401e8547008e4ab40d38919153e025a0d3c54710ae011c38d807b04ba168c02f88790c72032c0d38633265906de956807b008e06ec42b85470bfe06dc9aa90410cee014494392228e370c3c8d741a792b6069c1fd8893281e3b743668070834f412c0d345a3808e256c2128a45113a4c8473593e4807b011c4ad92ad0376215c2a387711106228c823822d0c7200f42d186cd0916192462c46398a8e005c188815322fe03fc62485730145168e01e86cd0b4603f61fd815101f918d60db804710ae47749aa8e6310ae151c2c480a50b0618cc0dd904b00f62d84826843d87862cca0dbd2ad00f6011c0dd88570a8e17fc8ee93550b06412c028863300fe1acc0d3c8a10fa6043e953810e80ff059c911407b808e215c2a38eb50a8e215c02381a700f60e4c1c8838700fe1b0c3b19195141a31a203fc07b00fe151c42b928d17e101fe1c38393065e011c42b83f7061201fc43e8425148a06dc14a407f8a8e160c8b38f4b29f101ee2a38857008e01fc03d4353a752006a0dbc3fd1e3d01fe02385ff1fae01fa0d3c30b235d043e69c94d480f70fdc5f883090d9e0d3c7e8807b0e5101fe02388570a8e17fc8ee88870f96015c03f858281232ca47518b2480ff011c42b854707ee2fc41848f4b0e362282023c1bb10ae151c08788a51146011c03f8671228a31e407b809119ee536c7a4930520ea34ec12291932472476c825919d06ae18cc4478a1d11ae2032048c07f0ce23d4c2f2804710ae151c1fb8bf10872524203fc047021e228c45288570a8e02440d381b700fd07669348d40834f17ec542877b08be3d7c04581a680ff011c04888570a8e0d4c1c9807f08b20fdc5f883090daa07640ea884086a7043c45187cb008e02447a485fb10ae151c44380570b060d4c44a838080ff215c0238d25012217ec2a3807f22cd0e061848f4a86a74e1c5f88a3303aa4c5a048c04710ae151c0db8090862b0ff445041b7865e0fdc50a8dfb25163282048c1b701210a8e1b68ae684bb151c98842458616315a0dbc04710ae151c1fb8309036e53e433a8f4b21a506de1fb8fcc8123043c45288a3008e215c2a3904b0f9602442ff8393110e1cdc3c680570b06162431980bd111e286479781b7270e1f4ca6a41b78cea19dc44a8617092e5214517822f00de0d34427843e812306ec08788a316c2011c42b854700fe2ccc048839101624e1c1fb83092a1e42bc07d834e816319d433b8895290a08bc1a9834d061a415a048d04b17762f0c57e8b1906de29e203fc04710ae151c180838710a63a1c03f81d5007a10f4048822f0152506c31440a98cea19dc0094091847e0b3c8ad915120ae228203fc3870602324c91d834c808f043c45188570a8e011c33885e518f23d4c7a7846b012201fc4838cf713da11fc5308d3b20962eec1fc8fd50fa6139c3148633111e285c4ef8d09178501fe023867118f2043c4518f4f01223d4c23585e50376215c2a38d5316aa086410884c50c6601fc6458ac9036e29c422e83811daa3f5405287d316c22dcc5e18b3315c20c647ab894880ff3d4c42b91fd1daa029403f409190ae151c50a8dfb04c634ea03fd04b16c22d2c5998053911e0d646014047821e228c4528547008e014c2fd877b08be3e2c0d386752306054c3188cbf1011014e2a38857008e322c08788a3114a06ec0298a151e7a024405489bd04c609141888303052a5444ab28a35002611d42e0801b0e8614b403f877d082e411c7db887d01ba459c2208e4480ff151c42b8c8b137a285445282632a22228c79e83110026006c29687430152170423a81bb01620c0c53d829506b228d408086c529ea0b8c12e89b10bfe059c911813710f6029486d831908824592029cbc3021e228c452804700a62ccc0dd8b6116960d6403f841717960a8c4fd87bb0f722e5c5ba8afd24a211d42e080dd168a3dc432a865707b23a447048d771be10a8e5d88359184d0a46626833a80ff043c451804700a62ccc5a581bb16c20d640288ad10bfe2e5c5ba8b1908ea086c71189dd13ca358c4ac88d706320cec97480a526bd014e2a388571916))) (q (q (ReplayFast.packedGroup 6 0x1864030867501364c84a5b409b808e19c433a84970136028430b824b0cee1e4a21ec3991d19028604d885b008e028437790fd08ba472c954814d1cb2272c0fd86c90792400438040a18136216c9968671007a19842a385830c2202f4645843d0a8e216c9968671007a19842c18611017a04b4062812f008e19d433b83f923ca3c5c7b488bd1cb21e4444d820105d22ae4139409b807a011c050809b0fa62f44338866125fa412c5e6818b90ca281c79794d4814319dc33a92eb07f24c849c8409b913600f433081a6808f011c04d87f10d9619c44ad86e7187a426204dc0470ce2151c05086c301361f9c3b08fd5137e062c193409b8142011c2d187fb0ffa1b0c2a3885b10a6026c3388c8b0622194471c45a3808e026c42240a18142011c3f3803d0ce2151c4ad85bb187a426424785b50b5a179c537809901f2302400a946b0b451ffe0a7896e8143011c04d87ff0ce200f42a3895b014221143fd8e6b158618d43fd83c318e2280a422c671031300f44a2409b8ce240946758f1d01360624247848d18e200fc9908fd48fff00f402386710ffe151c4a287fb0e3e16d431a8d3a90831fc444c91ad0d9600f403089d50ffe22f41f8806a8f9b1b0c4398c610f9920e67a28868906f1d645b8418b80ea062a3a7c74f177d20ae36686cf00d9203637880568fff1ff4703889907de22f2232c8ab205909be3fe82310e5a11943994047808e1b2c3f88a1500f61b9c8d683fb00d501ee33a867700d5011e01e807b0e6e011c3b0876d04de16eca3443c38d9a2bc4009426f80f6011c2a386750cee2b6c13780610c2e0f0c3c9d3910d530fe455f806e87871f9c36692eb0152345c13f82eb105e0b4c02b8723087d09be33b867515b609bc9c8883700dd09be023866100f61db43b087e7007a151c36692eb0152345c4558839105e015c1e1884b0d52189421a826f07891aa602b86cd087e18bc391814d201639621e1c5471eea1b3497e8bf1265a02941e14047807a151c023895b0d52216c3618c8b10a60c443c98645128a1fec4e58651807a19423c9c5470ffd1aa603d8d1d00f600f43c9804712b6151c354864519d618a46248151012e326c4e58adb045a1fec99f46a9807a011c2a386a9128a1fec735896f02a22b6c4e546a9808e256c01e85470d9a2bc4328c0130c6b069c522443d8152272a023c6770cea2b6c023803d0cc20fe40d38f1e864b335425741a79e2e22f203dc54700f6069c05086750cee4efc946860a834f216c361845d191610f442940a192b6118c8e781a680f700f42a3807b12b616ec05087e71132228445488ab07f63b74245863500c20c942d1885b191518d63148c4901950c9676e92fd07ae151c3248061037a168c00a86cf061e0404429872d0afe217c226822d1c1a4de45e6886913fe306c208832526b9168e03881530c62141c2878733047a0bd4157883e89171b3424540a180f616842d180a08b77256c197938707ee0c243fd94ff0529168e4ad85470c8a33ac3148c4902a2326c06584e68b43216c36187cc887b0c4463440cb90e61b3c6c140a180f602841e3807b007a02841f38547128a1fec73587d32096256c9a7862b02a221bcab29511002650e441891770ea6006c9eb94cc814300f44a287fb1cd6256c45e8a4510de4f9203dc03d0a8e19d433b866110de032c03d87e701423b74455889503763dd4248932d0b0610f430883090476522a248c847109612cc2df83c5029a2a2429e883e887b151c7ba92fd265a160c0528611017a01bc366851f07872f345ed88691402358ca20826d064b1d4c3aa8b0a84db24fc59941bb80c20bac29e86508197198433b8675007a216c3618aa90e0a032c3058a05040e02a46388091846245ea03dcf17007a19d433b886f0cc222f405087fd008f02a49c8403d808e00f403d8671119d01ee42b803d0bf6011c3b78881114a3ce454b85470e3601ec048895b021e01d43fd84851dc202149c3904f047a213c415807114c209ac0a980ff09aa15f4051410f9cd6043c22c8039007e3502087d3cb0a821204267409180f6151c42b80470e3600f42fd876f110219d433b889511223b7451c831102a63d2c8e58582807b00f402386711ea6123424785e510ae151c38d807b1cd629c201ec03d00f7011c42b854718721fc43658dfb142a0c441318a6b01522e0a01ec03d012201ea065c6750cee2d8a048c8570a8e011c36188530ec61c6c48c831118d2117419287050dfe08340308261082e162c8aa85bb019501ee023885701224e3403d91cf008e3474087895b08c6069e366848b0df1043e03d80470cea19dc9df928d0f96015c3054091808e01ec8e7803d10fa21fc2b78425148a4aa49df80970c1501ee023807b114637cc3b487e7148a028203dc54710ae011c38d93b1007a0d5c03d809112b6069c2c18589209618cc05281bb04220e9405e85a3047a21ec08783c30fa621144da41bb8a8e215c04881a70b06162405286330376412c01e835700f6011c136839b08790d4e1e18b2c84db0e9c48c80c1012d069e023854710ae1c6c01e887d10fe10945228e6b0d5102462a38857276200f403d81a70b061624052826d042218cc8258653007a0d5c4478a171436251c46c8319165a024459a426d8a8e215c2c18061008e06ec1368771073622048b38895157d09b61e683a6834f) (ReplayFast.packedGroup 6 0x226a0c4c3ef0ff2227a041cfa707de2282023c047010600f450a826301372a64a1c40478136020c0c480470fc24d8a023ce6301360624041853d0d8a19148f68547182233ac0238f65142a52c40a88719052a0a1c3e38d3b011255948bb801b06be1ea467a86ef17ea1f4c49b453d8a8e020c0c4864518222a64731803d008e1e240c48083013619148f6854718223d9450a94b10e3232dc0cf829500b6022451a83cb00360d7c4968e3129ea07741538276831314f40c447cfa3da18ac0a38a5b285514f6023803d068e020c04d87e11eca098c3e2853d0f9d26c606e836b244a23bc48cc47924c91e3e3628aa884c71fdc2708c6f04c5062604d8f650792020c3c78047007a062437789190fa61fdc54c8d3b002654b4ab292fd10ca24de5038c4f198e42d248cc03d01363e9a0c4c083008e06243fb8a990111062604d8188843313c4253409b807a026c10c80828f1f2854041409b81061984023803d0ce24bf433b86750ce2194c50a95650112026c85a4219942a3a6a0ddd2db1305026e3a38c628107026c02385470106191431482191e3a020c04d846d03751bbe3a0874716ed11b64568f06837700f40dd8bcc852311d47dc41bb8136020c14881bb079a026c04184a919d50a4667581510a8e191431488a9052214e42738c9b07f234ba148c8a919d6191497286bd0bf253920ddc547007a026c041864519d618a40a8811b17b6011c5a58bc314ba2b645cb8b7517962ccc5b085c70e8e3b345008a0713fe24fc6b18c4f183635a40529367037617e457e953301ba3a843ea846d052106ee32285472406473c2c2411b86124e1c1fb85130dca2ae41a68cdd06aa0ebc08d85f90b09020e01e8bcd1cc6020c9a781ba810700f40dd808300c218cc04d80470dde0d1c43f8919281a1e3a48cc54710b640bc645886f1c721b1c22e8aa88f1f2f6c43489ff1836281c62789891402344c023803d068e026c2a38bc3108a2dd45dd8b3316c22d2c9ae888f146e0bd43d886db123207743c749198fa63f5441f83d70a3a3e9438784a68f1f1c44389846b041e1e3a43fc3f7126d1e3e2da85ad28da049c13a46ef807a151c45e89451e9e22741fb8ae518ce505428985b50bce21da096c2f503fe09f2041c1bb00c20f2473181bb025a15ec01e92fd00c2026c02385470dde202c1a3878f07ee020c817845d0f22272c437c1531cd6521c31885070f9f0a9c41f478f808e00f41a3880b013653e449b8083205e11743c889ca8ddf011c01e85590f1e0f5c1fc83fb07ee1bba3c7c03d117a1f3a096c03d25fa06ec030864910de24641fb8e63008e00f41a3880b0136020c817812c81072f6c4348a07131221fc5e188450f1e020c5b04919808e00f41a3809b0a8e53e449b8e63123124de1978309270e49643f787ed02a20a5248ccbdb10d2246442d88a10fa621fa48ccbdb123221a2041cbdb10d2281c62794eb13fe35a460d8b9716662d2c9b38c972006020a48cc89d1142209c3e9887f15521c0c64586c703ba283c51b89b490ff281c6278bc3172e2dd49188bba90df00f40238559117a1f3c1eb83f907f60fdc73186ef96c24bf45ed86ef169621a401a8a0113fe282c6b18c1b11ae2ec459980811786102451e8f3304420c648158159033a023c27b90fe8f9f026c44e479391563c1a3c8c6c903f61c020ddc7910a8e026c31481bb0c56054464d8c490f9e0ed43c948458e761d1c5b847cf8fda10623c9c09b11411e462a3809b0c56317401e88bd0376151c04d86290c5631240a88c9b1396004428983b5113d1bbe5a5886913fe306c7d28b328ca30c2479f41bb813606ec2a38c5d0c5506ee0238547013618a410c862b03761fbc3288b550b6a179c7ea83fd013119460dd8047007a0d1c2a3809b0c5201dc630862b1eea1fbc03b814d0ca106ee01e88bd013602861fc889c8137026c023803d068e02840dd8c008dcf02a464a41bb8cc219d43f781ba8b77315476c40a1807a2f3404d803d0ce2198497e86770cea011c05088ab07ce3e6c44d8089216a55943e984750e8e304c6f640a18a8e028487e91cb255216ec42d845d212d16ee2a385bb10be0c0c94688528b77053404d8047007a0d1c33086770cea16ec19783d3052a2244328c53d0ca239622ddc4410136011c01e83470ce2198497e86770cea2f6c4348a01140e356c62785bb0a7a396423180a905d620fc3d88bc31db22eea050c09b008e00f41a386610ce2151c7ba80a110b64cb42c18611018a298c096c4c70e0502863308671007a151c7ba809b008e0d1c33a8677025a212c050832f07a60a54448853d057e017c328c2eb025d028642586610ce200f42a38f750136011c1a392fd0cea19dc5ed8869140e313c2dd80a10b0a184429e82bf00be04bc94382eb05ea34ec70642bf8cea39643e7814d107e20ec317889509ce0f1415f80a88143011c33886750cee00f404d866125fa151c7ba8bdb10d2281c62785bb068e14f40b68e59014204bc17a83a88b771fbc96788310e760222050c53d1cb2028402882f5025e1fbc0088a34825f2a2441f412d8cc219c401e85471eea026c02383470cee19d499685830c22458c062812f025a34cc050cb4b0a7a39640508c2d05ea54bc2d140a18a7a4bf45ed8869140e313c96780a10b470bd413e82ad107d02865e18b9716ea517458c409b8142)) (q (ReplayFast.packedGroup 6 0x20c008436b808e046c01e845f00f612f422c844100fe2f4450a8719033e02241b59438897b011c22c845f00fe151c42091ad0d961fc46089343064e47fca2744b58f6604a203dc03d00fe046c220804708be116403d8bd10cee19d43388a150e32067c74d808906d7006c3d98feb025316ec432407b8cee19d436587f1289e01ec53584b513a9046e731807f06d61014094811b0ae20dac25e411b86d601fc08d840584c62a64007411b808e151c29a91670b6e178c01e807f023604a4420836b00c20a4c31982630e322a647db8a7b287254440448013052a42d46e68377125600bc00d896301ba280450389ff14121d046b18f2f183635a446c8df118860cec91283d7228e086c53389b1211e1f4c49e8821080a0b9229ac36b008e17f425ec07f008e098c38c8a990b510dae50a807e829f0eac13a41299cc6151c08d862b00fe00f40418129029e409a094c0470a8e046c31584bd02c216142f185b7007a01fc29e808310b618a48f68c111eca05444a282950e3236bcac5819f052650e4a888fb70fa61fc44dc836b005e006c3a687b30252373404492570cae28045038d63286e37c484744bd808e151c03f91ed182217f43c487192795020e3fc808288fb4de45ed8b3688db1dfc79a426da89e29ac25e89bc823719dc33a86710ca601fc023803d142a0a5438c8e9b0152016c00790b51fd600fc00d82d701122f9c4ff8d6902364f2a094c07f142a02245f389ff1ad21c6414a804704da29ec42f812884db01fc50a808917ce282446c89ff1ad228046ad8295008e126c2ac812910b6067ca1f8a6d03ca13c470f845512ee44c42ca41298a8e160c08dc5fd20623eda03fc54700fe19143308ceb02360ed4a18411b808e01fc32286610bea151c314858519d63acc42f8161014a00f48ef8151025211b45e8811b04da2f3208dd0ed023509b65ed826c825319846758151008e17d432285470b0a3acc42f81610c52256c1e184e70a6a121435c812909a10f261008274821f1d943618aa881d7143c21a896e80ff398c03f810f0792159c023845f10b600f42a3882906120fdc42980eb100653e48f243c980fe043c023885b08be151c2d08589079211f40a980bd0c6232fc28784cf09a21dfc026463599c6219a2d4c0132795168603f810f0af611f41e4457b808e178c2fe80150c7111f6023845f10b6151c8c185a908f90f26023807f021e216c22f853d007a159c030894515ca0f2444e4567808e117c3b285a0821f00f40878bcc8a7b151c3158c49029a1bba087c07f007a1e2c023807f0ace043c2b8857b007a2514030884b0c6a28143fd85410a7918d61fd815124b1043e2b3904b0f9618cc03f8047007a151c31a84590ade015c0878bd114060c241fb8853113a1b540ea86511179043e023803d0a8e256c4a286e50ff618c49e0810e8f170fdca5d4635807a18d43c58bd10ace412c319854713f6543c8b349fb8b6e288a3c5c567209618cc03f8047007a233c7a88a2317961d345dd463580fe011c01e85470bfa162431a8a0f13f620a43c5880293f700f4023807f0ace17f45e8904b00c218cc532878b14ce0f9c4fd4a67913e0f261e488bc8f17145c286878a94cb00f403f88031289288e68a8864941f01fc31a803d07f228144148309059e522a502c5670c6600f45e8904b1405279678b8b608c6b011c2fe803d128a1fec2a086350a79159e03f803d0a8e18a43158c4902a22514289856715ca52ea2b3c95b082914f64ad8c71002228d426842c5834a0d8c014407f807a2f347318f170a7a018402382c508be216c33b86750a8e01fc79983f904fe369c8b3861700c2011c22f885b07f247945068aa9097a092a03fc53d00fe13061fb838080ff14f416286770cea3ccc023845f10b6151c2fe8589017a185c33b8671007a0fe48f28a0d1f16092c3bf84c11d8601fa29ec53d078e151c162885b0a7a0c0c73e867117be011c8a685fd08be159c82b932d014a19dc33a803d117a2794a8890b51f6e021c14a808906d606945ff8d590051279618183f91d1e3d144348a091aae441229ec2c510b6151c023845f265a45342fe81610c5e281433b867507f214f44f283110126288c5078b32944734d47474a0fa88e314a4f2c85b08be4cb42a389e5229914f601e88bd0a79281633a80a909cd14f642d804708be0fe429e82cb11351b9e7aa932c8a7b369c4f642c5807a2f3433b86750dce398c01e853d0ffa225c50282c4941b186403094b70d5128165e8904b0c660e04501cf1713f72f6c68a8866858b14f416588971b4e00f429e87fd17a2011c44b86770cea19c4162844108b2472c037830f1e2e49f4500886728de33745ed42c5807a14f43fe8bd1058a0b2c02386770cea2ae444b87d30ce2151c4f6884710960f1431289fb0b6e3d447418eeb0b0a522c501806f1d5e10fc2358711189e281c433909b06ae339a501cbd12102077499d8b4a93f70b2c44b884b078a053431288470ffa412c33b867515721f4c3388865140e313c59995890e2211ac21f806f21020774263933b1c8653445a349ed8a8e160c99689e58bfa3d524eac9371b4926fe49b89b489e313c42758690937b211c6d249b5890210fa3c5c4cf09a2012c3c5453d8cee19d429e86e6926f1b34367806e8f1302f42fe85848ddf151c2c18a23265914f61fc803d034e) (q (ReplayFast.packedGroup 6 0x1cec76c86e10f6207ac8c794f4825f004451a804709aa17f47db9443113504a603d88ab185d032e33b86750ce2194c01e804700f608d402a87e10a8e032c42f811b1d3602a476e800f1a7654440088087146a41c47f581291f6e031c2fe8167026d04a60088a351dba02241be81a510d228045048a0b1ab6236446b86950a3a134c909844108be20c476c87b1211a0b54207411b942a0152085c6170501032e02380cb08b2117c22086770cea19c4329803d00f608d402a87e10a8e2f1c50a8719080a067c65b8feb052a3b74a8890b50112021c495802f12c63e140f48bd913fe2824094893f267635a446c87bd0f7e46f48ae81e511c6263c45f84770855032e33b86750ce2194c01e804700f608d402a8bc7142a1c6420280a9052a54440438a351fd600fc5ec886909a61354504851d0bfa23646f58fb680ab398c78b805480ff012c4cf4055808e015422c807f00f6151c06586e50fde1fb43188e6b02a21062065c04700aa00f403d807f046a4e1c065864900c215f41e5810b04da0b4c7a888a107ae04bc5e6410ba70e01ec023854702160fe469d8cf702022a24437410ba70e53e47ea8100819701fc9c3804700aa117c220803d00f608d42a386290c563124630850f019605440a6853719ee48b40858f5102360f5c0978bb5166e2e6c5b28b01169e4de41d8412f97b620e44ff8c1b25322d2a08dc5472861042e2fe826d09ae02940258bcd17b630b44338a011ab6358c973944081fb08cc77040eb81d618c202ac07f00f603f43c9805481fb00f403d8047046a216c817853d1d2e1c0a02ac28900fe00f4023807b046a0eec02a864900c221fc169811b02161fb407e8414821700f4023807b046a01fc02a806110fe046c1dd82890796042a08dc07b008e151c2bd82ea821701843248235082a14dc085804d0236134a085c2f5025d0156144807f0a8e18a4315815119364b74023807b007a08d403f828905e2178c2db853d1096211c2a3862b029a054462486290776126c2ac9387010a228420a83d7089a0f0429b8d830a1e4de472c84d30526013417a943d107e083c3d8843500aa2ed45cd8b6516020ec45a74055907228044ff8a091416356c60d8d5711ae10444cc810b0c7a18ec5e18fa91db210a422a897d22b2015221acbcd1a2a20e21ddc07f007a011c03d82350a8e17f417583bb02a20fec1e58631113a03ac41684ce85d739ac0a982eb0c610eee03f807b008e00f411a82890bfa0bc4030887f07750f2e1fd88a0877717f420a853709b2133c025811b890a046a178c5470c5218ac0a88c9b09ce0bae29b880885a7011c2f1890684db06f42fe826c857f17f490e428980fe01ec3f78cd6846f012c13b42358ed60d1a114d09d10d101fe33a867700fe003c1148015002e1aa2114c675154201fe73186770cea3ccc023807f08b201bc11480610c320fe4a5b422980f61fbc03f804708be00f4114846511560bc41a38ff9107908a603f804708b201bc8e5803d00f61fbc023845f0cee19d41fc814d0512131c46494a1046a08a408dc3cb179901fe33b867500fe02a420c407f80f6011c2a3807f10b61ddc8f28f8b155217f403086e680ff01ec3f78047007a151c03f80610c2e0bac08d8347046e22ac77b883c846f01fc3249287046d09fe1c7804b15b909b6a1d8241875204e208dc937023508de03d807f00c20bac30b87ef0ce2011c01e854707f2130413f8f4b141a4144169884f109626fc21f8ef7041e0d1c235883f096e12ec8b3813d06ae2eec5e68fa9178501fe03d87ef00fe22ac804407f807a2f3403d803d0a8e011c33a867700fe08dc2c2826d068e19c42fe905707f2212c3f7824124b20f141448a25058e0afc1aa84cd075655e41e542418ce2011c2a382370b0a17f482b83f900fe212c33b8675007a090466e94788483151c023807b0cea19dc03f82370b0a09b401e83f90fde09040378289119208a41e54241808e17f401e83ab0c4a01ec1a383f9108e1fbc2a38019087e12dc25f84350482053472c83bb285110d62d18dee84db211c3f7826d20f610d408d42379eaa0fe403f884b018a496c062807f0af2211c33b86750ce201ec023803d0a8e189408d8347179a08dc037907109aa131c02594a5079730b49ae4237807a2f3431288470a8e006421f846b0ce20fe442586770cea0f2c66e948b185a42741078236879711ac06283f900f61fbc1e582411cb20eeca5f43cb97b601ec01e8347018a011c177804b098e09dc1078bc31f522eea11bc867140e313c38a9588823726d4680823700dd01fe4f6804680f701fc03d86452962398c03f807b0cc2011c8ef85470c8a30448f68a15007a17d425e8441153245dc69d805b106250e40088cf5079600e400d803f143e0b5c04484b5287e172c62289711f6e281c4ba8ecd023512f603f807b0cc2011c8ef85470c8a30448f68a15007a17d475985851096029454c9177106250e4008923f00360dae3a6893e823734ac043408390be2a3a03dc07f00f62854202407b808e046c22c845f088201fc01e854700f612f4131836b0aea020c54c94391a7600442d78feb09690dae03f8a9906d514d613b827905e60eaa1b5c07b008e046c22c807f0a8e14d41b585e327fa16bc8c980f8896b2f444c9899113fa12d400d453580f6011c08d845900fe00f42fe836b27fa) (ReplayFast.packedGroup 6 0x47409381251cc225141a38289061e214c0e781d504f20cb45e1884526b90a2601e80711b06137c6534281834e001c2a680390a2e143c7714217807a001c2a680391976069c03a80e9246e123c3fd83c304c6085c43083cd076a0022131c039007a1c820d3c0070a9a03a401c82351532069a10ec0f125ed062e5e5904b043a062a11ac00f0c39069e003854d01d200e401e8e6b0d5a18720cfc8a126ee22720b2c8ab28c500de0e8823c800f00dc0748039007a001c0b2809a800f00dc0748039007a01f4003881702cb1fdc2708c6f26b6329c9b2407d865e0fdc9458edb0529001e01b8039000e1fdc270894518de4d6c0b28631108e213c0a98cda800f01f41fd83e707ae00f401c80e9006e01ac5eb9005001e004c008951101122e44495802f12c6530c5f48007140e27fc32a8c4f1836067c4a282350fa61d04161419f87f600f4a0183e717222fa45008cd30c1a11041b283d71416235c97f89ff1836371400780110026258c017892b10160d1caa0917704c6067c42e919a80fb00e401b88a1113a1f840d3406ba35a1fc436583fb113201ac27083e100f909b63a6930e806f3c5c01b411b91ce238c463826d01c2489201bc0371799032e42e923c806f00dc197803d01d200e49c383f7113a22f43f686ad052900de5cb8b4b007a2f5c065811b16c20d9498d8a0113fe28246b488d9006e2ec431b8dc529ee5504a8642639a26334c85092851196240c19c8c4301c202da065c28101962e5c01e8bd710ca282c46b8a0911b227fc6b48c1b140e313c5008cd30502202c45e8b87178608ec6968ad917624c4c5b08b4b23f6098caa4828907ae4bfc97782c30fae3a442238e2c858724a4716428980722272140c80b117a00e46be80e912ad09fe1078a3284c711e4131426f97e608cc137915718e109be119917a806f00dc0198597151909b647788bf01c20a62131c6550b2508ee01b80331ede2a3211ac3fb2642327a10ec21d0e9e2de2114cb81181a2eb2074c03d059203a210ec74d106d04be7b7870f067504a64f587da81d300e41fc80e9142a279401c83f9080641fa08dc03d170d03a63f788a08163245c0f740a986020d3489f835480f732fc8bc405b88ee11e46288594808f1b0c7944039807a0b2433b8675008e0044054800f2a2219c485a803d0ca63a6c05894c3052a001e044803d2abe16e4008800f007e258c495802f0072016c0748087000e006c1a388ab00f620c408d886510d21d241af94f522ee0be4664411b8b72282446c86910a3a272c3f0926e80f716e439d8e25149e3c9450495650882236487384d2800f16e475687411ade280450389ff14123c946698c4f1ad2236470f84f10ac6433c2c98e6522ba1a4c071847902b2248403d9547000d03a604485b90022003c01f8963125600bc01c836517d237145008a0713fe28246698c4f1ad2236430690cf2aaa164c8ae8f970d2255242208e1f09e2559423c851d09a61cdc1a3801b00f6001c22b954721c901ee070847908ee038c6268ead140e313c5008cd30e8216e4850807b0fae1c4a058c0470cea19dc00880a9001e2af2023ca15008d015636587711711011e78b8675007a011c3f78055004255a44518769059a0b0c6dc8d6d0e6655bc25b8d9880ab2f343388b971cc600f402380550ce203a41a38bd70cee19d45c3811b04524c6c1ab8bdb07a609fc058411b807a194c023880b0ce22f5c5c3805509360ac450089ff1412334c6b488d90b26433c8f38acf176218dc30686910d2613c427c853102ea305a02ace63179a00f4023867101d22e1c5eb880b0cea04a408d805482532b1c5948b57025e0dc46724055807a011c3388b8717ae1fbc02a8229263604a45ed4055807a194c33880e900a904be5ca8a49151a2ca45ab8b6b28a61d1c4f34129861208bc77f40e9808e19d407487611b5204a402380e90ec21b0c6d49351025e07a642e8e5c825f19d43388677008e03a43b086c30c164efc3f783271b52147c24890da81d3398c023867501d208d46d481299472046e00b803d0c3503a601e8671008e19dc33a8adb26a203a41fc886102360c2411d8bf10d9a3e5208dc3a9086601443048ca5244503a63b6826e808f00f41648e63008d01ee23b80e301c2553c52087b703c6390a023cbcd1796011c03d80cb8e822f0a03dcb33007a194c3388bd710ca282446c8a071e5e28046698d4b008e0ac45c38bb1172e2d845e1954d06e22ec454e8a5d26261a44aa4821d2146423a023c7fd008d01564ff8d692499011e1fc88bd113500f6023807b007a198445494e0807b01ec02a87e1008e00f411a81290c92018452d80cb115607a2065ce63025201ec02a811b019600f40238235025d01a60748068825f018403d87e10c92296c889803d04c62a6476e805b146a228474e82f5098e09da094ce6300aa032c03d87e1025222ac99341298a8e0154608803d0236032c03d87e10f9e50e48bb808706e2409c8f680112a2234ec01f8cef216a33645008d630632029418b81dd0072016c02382351dba18ac7b2887f029a09b445085351d39032e01e804700f608d402a87e10ce219d433b80cb02523a6c0548edd001e004485a90711fd604ba0f4c2f7107904be03d81290fc234f403d8a3b200a00f402382351dba0224455835f10d228044ff8d5b183604bc220845f1062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac38c8a992abe004c69d800f0112021c8028963125600bc00d803f0e820d9467786f7216a281c4ff8a0b0b7a313c60d8d6911ae325c07587b30f72377caa2811b07ae0f6c0928c050fa625e466381ce8237382c2038811125103ae5038c4f0e8216f44ff8d69192e306c7978a0119a60d9400386831f4203ac1eb83db024a23bc3e9899524ae331c980852e81d7282c46b89ff183628046698e11066e4bbc19c821f01c6038460291390c7e2392040c081179902b632393f5015308045294081810202a40038661148a3c2c056854d200e226411a8c67282a144c67785ed10ed02b604080070cc202b47838b60815b02040548a451e6610945e18b97000e19847858b4b06ca37cc5e580ad0f76046a056cbc317961d0401e8b87172e16f45f48a0b11ae27fc60d8a07189e28046b18cd306ca100c27b80ad025e1ee444680eb1b8a55141ed81591d2103ae97f833704420702056cbc317960d94825811a810302a4040800711522f2c01e8b8701d61534456866102a6054411a819503162f0c0568b4b23f6145c244850f090600fc5fa8fd5291a2dd450089ff07ae1aac6ad8c1b0b5e308c0698bbb1546417c599418b800e19840c54195891e48dc1fb80ac8283171c4324081800e22b4454803d015219840a08081170e2f2c5cb8bc30b7a1d045f38a07189e06541ab91fb146637949c34195807a2e1c5cb85bd000e22a45e58be71416235c4ff8d691836281c6278a011ac61d044568b6115b2297427b86610d0604bc82587b30f761ee44468ddf1b8a55140ac81c111ce238c5a5897b11f24e1c0ca87d3039f24a422b4159814a2d84109911102b22bf459992e907320c0c42e8e56825f00f45c38b970b7a2f9c5038c4f1e5e1d0403a80070cc2046c5a583f7270e0c24a7c87d30e2611a41078b1914660d541c780fa823700f45c385bd17ce282c46b89ff1ad2306c5038c4f1e5e28046898cd30e822b6454e8a5d09ee01d47d0888f0c66190431f8b1d1b06070408d81c325de04bc1ed80e10666290438a41c195b22a7452e88e31d22038c9234195aaaa3afc0be8658810300f40ca81410ff6001c33088a107ae4e1c27b8075115a22a401e80a90d062e1c52e8a9d15b22f2c5a58b9716c247ec5f48a01140e27fc5058cd31e5e306c46b92ff25de07043198561039e1b0c78780811b822dd20e7cbcb20962eec3a6845306723e840718e9083832fa45008cd30ff6001c33088a107ae282c46b92ff1a2613dc03a8683163a025c04087b908dd02065f48a0b11ae4bbc4ff8c1b11ca247404081c101c6037472a81a90819070699a84ab0679050600388a9015219840a0880307963cca0a0c03d028206565c385bd172d05060548f33000e19841fd94f910560544a2f814119be2fc20a0cb97007a001c45488ad01523ccc1fd8151170e198445087d316962d845f48a01140e344c79781c1028239b439b87650ece18cc3588b75236250840ca849d01a63dba0e0c0071152412c931815129a6001a0c5c3f7270e144c28b906729190506003866128be22a473687cd038218c208ed3f1200d046e3a089290e12428c2de881b111e4c043208c971c5a0f6c08d40a98152001c33080a0815302a45e640eb8a9a001c330862b01d61aac2d640a9800e22a45e58007115200f4054811d0cc20ff470383150fa60b3c5198357271622b45c38b6117862bf43a08bf5140e3cbc62781990e222ccc235903517162c648258468823b02a400388ad115201cc33083f912b653e47ea87d3015a11ac5e58b4b16c22f0c3a08711198a4f9a056c54d000e1984677907d0b5902a60038661015a0c5416782cb0fa60ff408e88ad115201cc18494f914660d541e280a906ae034c0a09229179a2e5c01e8b87056216f498d93351402281c4ff8a0b19a6313c6b488d719662ccc5e1859511da2b645e592e916321d040bc91d1148102b65e68b97169600f400388a9115a04745c385bd031619843e981cf07f253e48f2821717b621a44ff8a0119a632cc60d8a07189e0ac45e18ad917962d84599874126ce24fc38480ad1482304a10bc1e926a207f4a2b41cf97a208ec5a585bd10ca28046698cb313fe35a460d8a07189e3cbc6898d5b2096223c320863f15b22f2c5dd8b6123f62f0c8518929192e3c440124125824a001a0c5c00707f2049633088a0823b001c330895a800f00f41648006820b041450b40e984923e9201cc77115bd001e08e80e90072001c0e7818b0135001e08e800701d200f40e7809b0fee138468f928b22be31bc0a68153078204944fe41cf823a2f320d3c9db1d4d049e0a8896e823b00f40d380070a9a00e408e8f15270d04760d38039023a049c0c5c7f71d622512093c03d034e001c2a68039024e0f9c78a8fd4824f001c01c854d023a049c2d685b719de034c0d3818b1faa22743f688bc83170f5c0c5885d089a2f6c43489ff18362a8c5a5418b8a9a00e41df8c8b09be098a093c1a7000e15340748039007a120c28b850f091e12242848fd5128a18a431883e7068e3594230814d04c6298c381883f03ee0bea08ec1a7000e00f408e87f709c2347c945915f18de05340a983c100e2049652d8c24823b00f408e8e6310c1047600380390a9a0a042d685b7042e069c03a950f1cc204743e987ed0315047600380390a9a0a042d68cef034e01d410b950f01f2) (ReplayFast.packedGroup 6 0x1a452d87b1026a1f0c36587df178214f45a88bd516ce0d941328a011a262eac0a6876d05de06b4133cc6f111e38cc35041ad8d961f7c3e18bc104ca282c46b8a011a26296c3d88bb70f3a06b427084e3029a003c44784070c6610441eb8db329f6369c3398c1e84cb2edc5ea8869072a14d48ba41ad9abe43e2034c7df0eda05bc41e82f51cb214f45a88bd5231e2d9c1b282ef05aa20ec09a8bb710161b2c5718aa70f521e9c2838ddb001e44ec0a2917517d228045058d6311ae06b41e7816d02e2103c59c82c3034a55045818b8d0bfa01a4276957f2aa106b636587df0f4e1ea4188957f035905be09a8f17117104d609a82650eda1b2c28f84d3045a099c3e28e3302de0bda29ad13b16f50bde3b684d304ca1b2c28f822d04ce1f1452d87df0e560bdc007947517550bde2b38bab028f051c31742678fbe1b2c41f86af0d4614e400781ad14ae1f3a0a7cb391fb6053a132c83305ea1db43ef86cb04ca1ea43d3828f0ae10996177800f20361db40d6c6cb05ed04d629a82f905ea0bbc72c8135001e14e40b781ad0d7a197c5d541ad836a42e209ac7df0eda1b2c09a872c82df4fd45d541358a7a14d417c82ef05ea1db4116826504ce2f545a88b6706ca083c0b78be9140227fc6898d63183615d43d88a5b106a06b41e78135111e2e743198d190d7904d65a882c30676029406980dd026a2c0a2bac7df0d9615d20b7c7df0d9605bc2bac5710f4d05be2db8a5b106a06b435f86c11a320644720816f026a4faa29ac76d0fbe2f5441e88430a7215d400785790a6a08b43e287df0d961ebc2b8c57121f115e63b687df108614e441e87b10a761f0c5e08575001e2dec3e2853d16a21e743a98f1716ce4f9c5008d5b1ba22e34720949d175515d6365851e8ae31b2c6af8a570acf385c6af453d846614d63b684d28a6307ac1ad8eab199e4d12286c605192113c63f587e9001d12de42484b689db1614424858c89bf13b44e844d38d964852266c8a7196913065d08751162112fe4438f5f2129053e11b814e897b473c314918b16d205d225dd2330c5d0e161c290d68193032472c43ff8bea453201dc47f00750ff65b3800716b103f61fe83ff01fa003a0dfc04b21d603cc74a8187037d12de0c9821c872b1d4c1ca40358cf619e40074033806600d419d8a7e896b21543be952a8957003c3358c32894b1d7469089891ce2403425644a3914a220206ac7010dfe09842b780d4892336f419a8b3a89132dfc5c785b90ac5109e21391c1221111be42b89a888d306942ed8696823b199c08e4465850e3daa12cc74704b23afa229c2a905fd0a7614e8276889b3cdc38b444783d63b0221ac76921f1004630080108867445472c40118f0249aa007c0110026003c880800712e510ae1af893e8853160c30b843e884b43a4a8c4415882a221220cc3a51456105644387831175104e5d58bcf00c21b2c3ef851a82cb059498d40ed98a21c5201fc1710c9d00ee2f8804b073203c4076803b007d104631b8b8c881b0c0474644058b56064430543e18d8643040dcce4d0e6105ae9098075212a1adc35f816b03710f4e68a8eb887973c642c343bf872240da1ddcef702e21b4421793fa876b152442d845d0b163bdc38343b190b645221a8c857116217fc1d190f7268e4e94444800b173a2dec5e487370eea2c7c23a869d17810d1e16e92c6867b2b2c0038ae286672d440038b42838f0b8c3a1852d0086069434b89c5138e24d47b38f2f1ce212bc38781c6862b20349d842118a8a17fc04d82110c9a486217dc05f0c990bde87c87df1abe1e9a178c6cd085a41ba176d049171d0bae77b858a85a716fc6cc42cf8f063342166c28919fe01d472842cba4b231da049c5e50a8a215c049858908c6005c21688c101f206442d640938bca151442b82cb0ca63d4c63c809323fa459a165c2cd129623646ab8949188a179442b888706ae0e8416580a514d22a9c5718b67176e2f045bd8b0316722d442ed81a52056438434a8693022e0f6c1ec85210c7a1294477894f11c50b362f28857110e0d5c05282c2859702944b4894705870c6459c42638a8a16c42d6819104c50a061408e50852b47fc7a942898bca15149088c78850301d40c88cff1ea5098e07c801708c509262a288570b12459c049801718f2520c2d8423b95163b3ca8442358f6a4dba10bc0211755084e4d68290839f03cc97c41c18b12136442685450a9620b47e98f60832b15642ff925f1a89062e3b88882831306440bac67d000e19fa0b2ce69219d056600384a2825f0bb4386403b803207d47798a55002200ec2418ad6807700ec080812583ea08ac13c411b8a1a146435f40eb8a92152c4f4409b81920e742ff8169027d02262098baa810f2ce41a88b0312a64c0a040c8511096452203ec5ad0b6219e433d809d007634ec3fc891280d71fdc3f88492807b05dc0ba833880372e347748bc0800f00f41648081010e001c0408a150135001e0408087010201ac07580070cc2006c03e83e702c901f6003866103122a64044401b810201ac0038661142a01f4549801a81d7020440580070cc2285403e8f17003501ae040806b010f13843fb80070cc231bc9ad8f6b0c6254247a1406b8102021c035408980264e62043c0070cc2285403e406b800e22b4454801b010100be3b392528037001c330803d142a)) (q (ReplayFast.packedGroup 6 0x3dc2f985450a9a212416f8ba701ee17cc457854d0e162eac2a783210cce0474249800f01e216ca16fcb8116de2cb45ad8bb316260d6474f8bb7175a1dd47d642438486073e07b85bb10a20e4c0e78a5100a1090e2a68b4282370a8c614880b0e1603dc2f9854f10920b7c44282430cce227444c83ef15ca046c28b82f687df199c61b806b1cf60bde08f85b285bf15344528baa854730a407b854d05be0a8c5d542df8a9a2e8a0e7c5f30a8a15441c981ce8547212428685f30946199c4528c7b0dca35fc08f8e7a84e31df438642438a9a2eaa07bc54d01ee2eaa088c11115da0a8c574411182220dcc1b78b0882232c8c1bc8b0481ef15342a2884d0b760fbc07b81110a9a16ec5d28c372641044645288931a0e044450b8ba5051e4c92088c8a511460f5c1fb89a11a0e474c0888b23166a2ba45968675164904464d08d0718522bd48778b7e81ef153407b8679207e2e9207bc0f702220fbc2a2854d0aa2153c2dd8851109a124c138889d1142228c12185b301f20264a5790ae8487228c027887d10f214c4401824305ee4dcc0e8827d08a63c82121c24316e60b7c0ee8996838f2cd45828ae9165a071c59245318ff22e92138c0f707de16ec4288849109a166c33d800f0a62226c4408885210209c41d345318a9a19ec4488ba50b763cac2e540f78aa2153c07b867b0cf2169ca2d40f78a9a214445080f70a662e9417fc7f70ff2003a07bc89d0222153445080f70fee2e9207bc54f10a2124c55c80f7275616ca088c5bb10a215c42b392370b4a381c0078111047214ca088c2ff07de15142a685510a9e212442683a70a621d8c7eb8c730b3a04422d2c5510a9e21342d2867b1122513a17fc5710ace151445183ef009e16ec4288849109a1dc48d08c6d045a0a742d28e151c0e31c417f8277144a39640a283c48ae316ec2b888930daa4c142478e3e8dab15c444986d5112a15442dd932107f6123c07c85b28dab213443c859d0e550fbe45386d50e1e229c2a2854d0b762144424884d256a166c33d867911023dcc007873707420fbc44d908103ba0b7e57a8ba316fe2db45958b4305be2c42387c8a7109232a42cd92c88e1b1b248c446f7aa42535c59142638b62098c0c88e510b1114c65a18ba116da2c445958af50a622dfa377c0a300d91bb62f791190ede121c45d8891110e16cc8908fbb01e20e9a373c8a71d091b96452866711321c7c2d946d5a05a35fc2b383f187e2003a0dcc1b90e5519d60d283630ce91ad661b8c3b1f1e003a357c5eb0945030e061916e8d5b0064364951c8cd7064c0ba4305860a0c1c03646138cd6184a355cf1319151aa63ae93848d4314640ba469d9176001c5bf467f9166340a33ec6c50f86431a33bc29f0f5119d694484688c2719b40074311862201b218fc5150322003a105c8570bee323a075c78310ae19d44058103048e15645718aa722e23d241c888b1115e2dec027888716ce2edc2db8d45034a03ac5e0814b179211d439e820b063e25a44e28a172056103c3929549250a0ad4477893d14210c7e39e92d0829714f45e740eb90ae45c43c18391110e040c7a4804f01d609f413c883305ea08ac7c987010ade11743628e5900da2eac0a591ca81d707dc07583090b7e2f3a105c85722e222bc5db863d0c762eac31988b116ce06942ac87830722221c6a285e51e922dec33a880b0416184c18f89491ac6313c4b3840f05aa09ec6d6820f1b110c7e0ee854710ae0c7c0528bf10dda162a309d17111622d9c1c887830c2609f413c82d5041e103c4b489df1b11082e0d2839115c629a4105861304fa09e45e482d5041e11d420792ed0e29082e0d282470626077490f896920560f5c517820b052625fa33ac37706ba0dbc5ea8b5116ce215c45891708ce317ec4aa4661851e1b1437f86092aa20e2232cc163295d19465e086c510aa46ac6fd8f3d062201b422e86ff19562eac32484e324e518e63628dfb1e7a436c188862588ba01b230ec6b50e623cc49df91368c371f8c3f2800e8c171ce43ea94f110351126461844911c9182642687a90a261eb22e5c84d0a9e153482245bf90aa3cf22ddc5510a9e01b22d4c89911363e6c0c9800e8b4741242cb45a187e64dc22c2c5ff073a031c09d457ba70a2d9a213c2e30eba27443d884268af30b245954575862246022b8cd7f0ace0fec1fc800e8acf35fc44e8f1f0a7319ec0074535976e2d9c5e984698a5a11a228fc78719f90ec62fb8e590b0e0ec405fc0bf00d9141e8f68c4900d910161218996879f154c6764321915237d217bd04700e60c82177c54b0a9201b4424884d08be11b214ec1f3053a50f2133c6cd091a09962d686650b6210142d641ad8d861d94311860a80e301c45d041358d96357c09a416f87ca003a037d13d0e6a01bc033414f8aaa154c03640718e9a2e9a037c1931d8901b6036807100de003a09ac7970e5501a678b80690f862f0452d87b102de04d429e8b510eda1f7c3658bd5048e2d9c1b282651402344c5d5814d029e0b5442182670f622edc3e186cb0fbe2f045ea836504ca280468989ff1836296c0ab880b15c629a46ed8e6322762ce48ba888f1c6e3fd431d88c4829f01a452d87b1026a1f0c36587df178214f45a88bd516ce0d941328a011a26358c0b7876d05de210c17b8ddb035a398c118814e85ef2eac0a6826685df) (ReplayFast.packedGroup 6 0x1c14220856d077e02742518ba718522e8c5b682ed171e2bd429684750e86176c72241018efa0bbc33840cf9e2e2d6204ec009175500ce0048033175501ae5968af701660d4a019c03300d612ac00487c30f623c5c3bd81008067044404e806b0956398c42a80091956055c3e187b10d8a221c4408357114e0b040a1824b019e1c14220845b07e22d640828d071852223c50b89a100662c9c3068b28806728647978a1712a626840118033080a3eac5c28b0d167e1d140f384cb26ce3e848474405943a235c50c8f2f142e26845ca8b7d161e51942b0868f09950416683810487e3214c2ba85bb18421012067c85500121f1c65587c30df6081c35580cf0fee120c6378cbf099d033e00a80191842003c99080ce84971b1442a814310a6398c04e81111102229c00484ab00d6341c3d8823f003231cc122c1dd020b2cac5a18b59020a223a11fc9f7086208320a1ce6302220024255806b0f621b14428830f06220834216844108b608fc12293a11a0e050c5bf42459dda16b211fc0090d8a01dc3fc891313ee0834217936c83b300d40ebcdbb001d05164538c2f038e30dc29c4111828a04420e7c7d3260d051678b8144838f229c6178899113a1fdc1f8414580d617bc303877b0b6e027400484ab1a0e398c42a87c30d8a0e9c44186ab21b611043d8869d02871a042b0409d801201ac73188550d8a0274088877b0bde051486d845b00da0c34429809f22a221f461d823f1efd04fe0e78bf0822301ac25580090f861ec478b8100813b0024255806b10aa1f0c3d8813f013a0364080cb7305822d645cf8d0716222db4171888f1f9238a204ec4ab00d602740a187c310aa04fc0048d071cc61ec40268b8f02022e8c5ac8111038e223c50b8a1d1342235c470909315e90516789824482031dec04e806b0956398c42a80090f861b141fb86ab21b6076425f903e813b32ac0b485bb07ee1962035c06b195605140eb854b0a9215b40368101013a21e46f4409d80da215400486c50e0a072c04e41d780d605a642a86d8828b01ac42a8cab0d8a0514429919320820c34312414580d632ac36288510a961524036810107ee30d209fc8a7195104063fc87f7260a003c067c145295d02763d784e50a224e1a035ce6310aa32ac06788a700d62a1c2fd845f074e03142c6406b90aa002465586c5020210ec2a285e520820a2422e809d0bbe01f40eb8d5f00d61eba080ccab0012215473180cf114e092c2ff80c500a205a432f813f10f648b431c854b0a9201b4080818f295d05a60b48caa84972e3c236824b16a511b61998b6d16222e8c52c8af484972d7c4458aec819f12ac655822708da033c44e889b0fee1e643cb86a1092e063412583110789197e06285ff026d033e1f38e6310aa1f0c36280cf0fee2264288851518de1ebc125806d077a40f22c6cef70b1912ae452865f07f60fe4255465f914a227444d87f90c250eb61d6905900d9188635c887d0d79132e3a289d088db21542f285451a161bc48204411a32a464c036413390aa4d54190825281ff2e242e540a38b7a364498d4009801211b416440098012194c7318cab029a001c3e387c30d8a04cc32e93f50cc6197c007828d0822188427187970622297c2d0816d00ce2f4c5ea8b39173a4f245a886bb00da028c06980ff02ca132c5c646bba65207740fb933b0eb62c7a265c5f92405104626193510c5d04ce0038bd508da001c3e18e6300121ec4265867b17a64c345db8411142e0f4c6a587410eb621a45e48b1f279204cca3b467b911e19d62088c288997001c5c644c3a95e43d4637446d995605343e3885b0a8e018431784e3005b0c4479e40099cc632ac0a680070f8e1ec4604802d0cea52bc0b8862b0c5a1534270912d0cf632ac0a68675295e05c431684e1225a001c3e187c7181200b478b88b702d200241e78e630d8a46ec35d853f0b6e130c265860308da1c1488b81dd17aa3ed459c467b97ae2f549e48bb710d2104468a46759dee141a304c5bd1e464c6a188c30f0621172e00787f3010916162f48a30860f44948d24183818a19242c3409b818e0e742ff885700a2026c76f8585030608440808307195a0cb2108c54504223aea2d9c0f30511169642b8bf08b3b2454231444786b61cfc22344c584360d6c39f91f488530d3c09e813b0d6603140de43a390aa4cba160c2c117a508461ce85f3243208443588ede80af17cc1d18857110e025c7eb806f0242131438d941f227a21d42d88be108523dec02b84250f95025e04b871d1575166e00c848d07c115c63b78d7b09461bb2037c39301e601bc42886e30b7501be1c985f321d62fdc2478571032601bc42789cc8ae320042b8406f8be62fdc24790eb03262734633830b061a01ba2b8d13d0b563f02193c193064d114e84390410c990b060038ba680f709f413c8a210582114c3d68d5f00f5155606392bc8aa31e0c42b88868a2f1794167450d83e609f21f7c5e510ae342c4438321874222ea17bc6f715d62c841b78b3a802f151c00b8631279a459a16fc8570bfe4d5a090c54d0be603c409040178aaa005c03a87fe85472d9c5db8b1f217e2dea121cba50317001c5e7411d874a062a08dc28f10a2213408e40f781ee1534424811b246a2eaa08ec1db0de6182208dc0f70be6212408d811d0ad228ac5d988a517a5047615182430236))) (q (q (ReplayFast.packedGroup 6 0x123a29cc4410a711c7645386691a351c6678b8b668dd31aac11e41c990ae07246ca46e380ee01cc0ba895a81fb03f486141c98bf6389c22f81550392353a358c393099d19a644d8db91131083638281c90419192e5ce930b16a1188618884648be315142f28857251a16222d6c8591a0916ae0d6859b8dd216222b4c8570612310442b854717e2464c2838153059a18bc7e7800f23aa1e9229fc7630b3514e63b190ba8a6b14d45bd40698dae218c842873b00d22f2225fc40310ca38945f493190e9a2f245a8814b17a512ce0e982051905074e42d81d306590ade40d8823052e0adc7fb448f88be1dec2fd919e88cb0b242a3885710a510962598a9b107d0ed61888e7c83a7213c1da8304835b1b2429c40f9890e1b0c3b28731037207440e98425035a16d404c8dd501f106b63618765037236ac31181ad0ce60c9c0c694af1749109689385f101e206b42d643f39132226c1fc803483af184c0eb43bf891a0c42132cf87045a0a7204bc545012e17ac7318265077e1a6c3258c791ea6483c8fe8588877f421c8fe80971cc64a0c2f5816d077d09961328f1d023d0efe9d78215077d09962f588851a16151404b829504ca1b8c1c885690f1a3814247848d0e4639ec00780c10b560fcc1aa42958a8a17ac90042659a1647fc2f588851a16398c04b82490ee23c5c1d341218a8a17ac6df85b10cd239449ac84630b11025e2f580971a9a0e7439381210a8a48648be80c70d621a6c6f0829482430b2408fc4ab175503de18584be812f099404b87710505025e25585eb0d0603dc08f82650f1a025c5e78bab283e1974658812108ca1092132c4ab0bd61a0c07b811f14860b044d492bf179e099c0e6c6cb283d047e34180f70bd61c6444082830d860994133848f0a7e073408f869b1c8216bc07886212a2d047e2f588870d86099c34180f704ca123c7c8811f018a02f43348e590c4307eca5041cd8e3217ac56482830d86099c34180f7039a27da08fc5eb0b5e047c31041cd8d8631cc0e68852850717ac2558bab0cba2d5432282828e3312ac38c8315862a2eaa38cc4ab0e1f1d8c10b470d8e0e0aac52546fb8fae550a37bc2d127d11bce44d889907f2184a255c4ab04851bc6a168ae906ce2c82376c42d21b51ab6865861c807300e435681b88dcb2bd40598b7e8dc717ac90346d58ee236122aac7ed03ad120e45890a6843b00d4aa9821d001d11fe1cc8554807711fc241804b0b6e00ec09d813d017606c40fa8a55001d049602581250a76180c80a84d9085a02eca03813a8ccb1994aa945698cd22ad21c3c5e507260e1c12445178bca215c44389e307260922049c8570f06145c2b480928d7b02f409d46bb9c8241da35cc1530ddd1abe4548f9b0c26226234ec3f5001d19ce339866f001d1a3e8ff82488d0321345fc85ba87d7110483c43e987d20fac007467191561f9c742466b8b7a2fa232fc7c924191966348869309de261a312c7d5101e492c8e2460f959a0d32306c77302b113c63b381588977121c424884709750216423853b116a0b4c27880848bdf144433545e990ae17dc64845df85de3e2a208c6cb082116e669b90f08b43215c2fd90ac8b1b072410344a586f2010c3618d21094a4334674424d8aca09340894579890e153432e85ac8aeb21543ba8c8e864717fc191454b881a032c77985398d8e01b2272c8a322e1133e42b85ff110d132e27a93a2897f16ec30784b5045e34620f6c7b703da30620dfc38f0be206fa25dc5e904c912d62f690ea894312742508560894705544294497a9d6553a0ddc5c1037511be2e089c2847f055411f4347800e0d1a236c7431bf110be3a18cca876305541d842598b8e09621e9c63707a50bc600c82f086970cbc1a54271803209c2202c0190e190fc642884ba858b1714162430b861629421e1c7392a950efe2dd942e8307151c0c142678a9e099a1c2c55307850d4e003930c868b001c8f8430d800e3aa217bc7a106210b3618485a084970c041c241e78fe23a620b4c191068905562a4816881830c2c0aa406d818201b20a4c14900d902f605e806c817702ec036415382a601b20b4c54b00d9025604a806c82ab0c34036409f813e01b2046c08d00d9005600a815481f3005407c40fb802a03ea0abc45d0059050e77b84ec827f012c5fe410580122eac035c7b10f8632ac0ab80091cc600cc03e806b0956341c0a18ba716fe29345958ba3173e2d645c78111111e16e4a808a171432286c5b689a11e5e236495d94f70cae19545d18a9116da1d0c6e08e551c5101ae0198e6310aa1b1403583bf0bde04fa035c00900fa0414683803310aa1df44d48e630f622eac0a281690af20bdc088806a82d3002403e8b7e82232d649c98af4820b00cc42a877d00121abc5d5407d80661df47318855001232ac3e186c502020414088846f0bca09241df845d051201f41f7864b25060b3472886691ea501f621d8db100f904460198417020a215465581110c9617dc5144111822204140b441118066040473180091956055c3e187b1022216dc0f382f7174e30a45c78a4d15962e8c5488b4316da0bb45ac8af50a5a069410992b71ee225a44e2863b07b6103c3928e5483cf00240198143874212d45d54111820a2154655904108ba0c442df4105806604043be885500121f0c36285450a96152420b806d03ee) (ReplayFast.packedGroup 6 0x22c4358878d23562f3c36285a48073031c259401180a2003400885f300722e3442b854500ae01bc2d983931dae03cc87590411b0e4a1a04bc21b06b607ac223912e80af01440088039171a084459c8b1f16a20d6c2a2809702ae2d9c1a880571755055e04b8051002200e45c682111672151442b85f302ae1b0c29f941e82af100c5a885f301a21da453a81cd179d025e028801100722e341088b39163e2d441ad854510ae17cc5bd8bc90e96025c5e092bf058207ac2238351126627745b384c520d2127ca89409780a2004401c8b8d0422151442b8243175601f4362802d2a46041a01cc559011100460448b1f16f62c0c021800d176e176c2f28545002200e42d88f5301a6194c04b8b67034a044c48889c50d2618cc5d58569179d04865db8caf17a5025e2a285e510ae0e349e38d0f179e3ad45e786d90f1900e600885450bca215c58f8b7b1606010c0068bb70bb611ac01c8441085a025c5e482890e96034c256898d11f6044c5b3838d278e343c5e7802d0f19044e0d283790229025e0088039085a151442b8bcf08222eaa01cc0110a8a179442b800d210e410401c848d179e104432640398a8a17940088249007241845e740398bca215c1c383010a2e151482085ab1dea3962008c5450bca215c5818b7b163e2d441b38011007211ac0898bc90436025c2c49041049206b409087751a8d048658f8bc90e96010c0068bb70bb62f4c5e7852d006612bc383898d03ba368a089c0110dae0bc45e74097802211742a28857005a2f3a01cc5450bca215c0068bb716f62c0c2ed8b1f1ea616c432981911ca23e442c48633088200e45e9875d0a5a16e4884403990ae15142f285b11ea60644728858926b24c7444088871162242a008c027002218cc8fe9086804f15142f2885704c63d4a008cb1f1ac22c0c5a883670a8a179442b8b7b008600345db85db08d600445e9852d095e260c4c68989190a23ec4e39069091a118c2c480a50226034c2d7865321e100462358b1f1ac22f045a885450bca215c7318b3900220e9c7bb8bc920d2111c4ee40118bca215c8ee868f1a1d003658f801116f6009c5e988af001a215c2f485f717921d2c01c8d6b01362c0c0d98d0b0aea22140908329052900e60088b7b163e009c5e9800d0bd22f243a58857115e2ce41058775178207ac01c8b9d08ea055c58190b116a2025c8348c8716cd055e5e985e917922e7423a820b0eea2f040f580430b92055c22093b11755055e3a58d5d22d100e60138bd3001a17a442b80110505003658f802717a622bc00682171ada28fc1298bc10ed222241ab8011171a3a7c5bd400d842e2c7c0088b7b0c0a2c0c02185eb173a16dc5c6802717a622bc3b48e6316720034059837310aa1b0c1d1861d041a110412680dd16a208e41a1823f10a5009e5e780271782027401c815700322f3c0138bc10d8a0b240da403990162f3c0138bc1007222cc73181570d8a0bc401982d3053e0e243d48513100e0b4493094ae85e32f043b1865085a7055c00c8bcf004e2f043628855020e06d20abce63179e009c5e0809d179e009c5e086c510aa1c345e7802717822154044815502ad09465f8830920b205540dac28f026100e60138bc1007217dc42a83151101025e5a8809716f506ce5ce85c90365025e8538c15160500e60138bc110aa004401c85eb04a60a0a01cc01116f62e3404b8b030baa2f3c0138bc10d8a215458f8b9d036a2d9c1288b51270203743b183a3094a0e9c4d78e03007109465ce8b7b171a2c0c2ea8bcf0d8a215458f82170ec6349c30e84a5167208344d1844124e906d60138bc110aa06d43878cb4836b00445bd8b8d012e2c0c2ea8bcf004e2f043628855163e1d740d98bc90ec619fc30e86ad041a0b1c9e9880483672e745a880dd08ea086c7814097804e2f043028253042d009e008880b16f62c7c3ae87b3004d00fe22086d716f60a3440a87d30fea35c45e440278dae2f3c5bd8bab0592151c322947510ae4ec404b8441239e2e7436e949d139e003c642828d102a1f4c3fa9231179100460088bc9004e00fc45988af02d643ca01fc03f21e502161478a46807f00fc3c0802700222f24042816b963e2d9c1b68bd306822f02042c03f0f0200440428251042d021600881b4804f00440b58bce80232f3c365801117560c24232401180222f3c3658b390606009a008c011179e1dbc5a880851166034436b8651011103465b38bd3163e2f040f587b30ea236dc12740858ede00fa008c76f0c0222bc008853b268e35b42ba80d1009a021424084d9286606ca0dac313179e4fbc0b5c0330d8a1dec8eb821682631ea486887ac807f180444084ab1096211c013c46517550046013872702d618043c088af111214ec01f92670d6e04c40d881b5212a0044007842d1946298c233403f8e4e18041698c91007d0b4e01387270c021e04457888902d60e4c42a943305e200fa013c72702d618043c088af111214ec67d927b02621b0435f8515004e211c42a874505a6438c00787df0cc6193c02f927f1b851d163c088af0a761804444816b24f604c43608727007f008401f4027915e009a393c8af10ae009a0b5c53b115e1e04300804d00221364216872708ce17a4685816a8e4f18042ba47239efa2f2238fc2270e3e207c45d472197a638ac5db471f844e2a1c45d83a1009a)) (q (ReplayFast.packedGroup 6 0x2d9c5ea8bd30eb2006c5e081210f621ee45e786c502262ce442e81ad10ba1b143dd87b90f622edc2ec875910ca282446c8a0713123484797852d16ce2b8c5348aa703ba080c1028b1f06f60b8c2bd842704ae1f4c15d8b03041e2eac0b586751ade1a5c31281790a061f720b5c0c710ba1b1424d87a700c213849969187277e11044068b9d094e1ccc23a8bc882272f545db85d910ca28046b183711fb62f545db85d917560dc45718a69154e041c42d8b8d0cea016451b8113224611042218703229613c458f412180362f045ea8bb70bb22f4c3ac88651402344c5d58121167251dc33d8fb5179e216c0ee86c502af0024083412180362f045ea8bb70bb22f4c3ac8865140e3cbc24d82a3175613c4181885d040604841cc89b3087a051e77986c70175048600d8bc117aa2edc2ec8bd30eb221945038f2f09360a8c1018bab09e238a416a8a0911b227fc60d8b6715c629a4553804f160609dc13e81a50a6a083c1c181210c7a18ec5a884fb1caa05f40bf91e880372f545db85d917a61d644328a0911b227fc6b48a0713123cbc5008d631a26126c5b386d70f662eac714872105460b6417081470882006c222844f2aae05ac0ab8bce82d70b843d982d90a5a17643ac8ae314d22a9c1b8888f127e0794319863d014a238c47384ed117e237c910808f160601142f384af173a14042ca86571ca9055e0ee849b16ce2edc5718a6916720c0c0418b03034a14d409086330c7a194c86e81c30a0d051e3d98759188e2192089d11f1402358c88840f38f664b4a06dc14f02e205b40a384e30ddd0276a4b948f069d026e32281510cc636ca04bc0bd0b1101e600c86d30261010e1558f6c80831b1438086ff053e116c09840118ef6215467e400d808200443bd885500862f3c36280790e021bfc22d800d0e3e398c14f82c9026101e6020809d179d01be05991288087010400880890ef6215422f919b048501060088b1f1782398c59c8043179201bc2fd8f1716ce01e43c080410d62013412187810d622ce45b388570bf622041b681eb012e11046669168812f0c240e084d902c214dc165808d859a1a72020cbc117922c7c39f81eb16a2093ca8989490882348462784c520d2010423584d480f3398c59c804317923c5c0b5406f842e010e044824310ae46ac008876f008643e424086cb00af0c4442940438086004400688bb0b420222021c01101122a5c20f85a0802343cc044824300f21b1442b8b1f00ae2c0c1b9831316f6010c00880970f62026c4c6893b011a2f4c3ae80db179201bc0d940db8ec61874380820f1b9d026e42b8057160600345db8b7b00222e742e08b1f01b62f4c3ae852d1a22026c88440db8d8a215c58f8b7b00ae2c0c021800d176e00445ce85c101a203ca04bc0790d8a215c1898b1f16f6015c5818043001a2edc0088b9d0b82025c4c580db01a21f0c079c67d10320a7c22084ad0e962f243ef87a881b72edc2e08bd30eba14b45d58d112212002404dc5391791025e03c86c510ae0c4c5bd800d176e2c7c4fc808d17a61d745d58e2b00121f4c33b8106811b01e43628857163e015c581831300222dec3e1867d10320a7c22e87a902621f7c2a38bc917e21d2c0d94079963e015c581837316f6010c0088b9d001a2b8c5348aa7178235840f5809b011a275c49c894b1b2e096c03c820f012e40e45e4876909a5025e3de87bf11ce4884211408d96f600445ce8b1f001a015c5818bc11ac2026c068809710ae0dcc1898043176e17046ab898b11ee12bc28e84ad088202343d880db0ca646ac5d58689022e045412e80a501a6065414382f716a230948c986b881b72dec0088b9d01a2215c02b8b03001a2edc2e0908b16a2036c36587690fbe1a9421287a881b700345db8b7b00222e742e08dcb179102365d58b7b163e358402b8b03008600445ce800d176e17045e0898b1c3215dc46c8d570136034442b837315c629a42a380db179240e40d989cf0ad2464c5f88c850c661b4438a819b011a289a06dcb1f03d6015c581837316f6010c00886cb0ed2214c269820f04b624c460d83090c9503462358475086a2f2204dc043176e17045e9852d1756026c4c58d11096212bc5e4844108d61b2c545862081371ecc0f589d70dbd025e58f8bc11ac2015c581800d176e2dec00881eb10ae0dcc0218b9d0b822b8c5538bab0a8e3b04487893312ce26144f8825f04b615dc159820f012e2d9c04d8bd30a5a1ecc6888e2b095e2f243e9927881373ddc9e381b31791025e089902b01b6037496b405780222dec58f805716a2022442b85ff01362ce404b80d10eae07ac2418b67049e25246278bab2a26151c220858308262f2410d8d8881a3090c0448857012e2f043ba832316ce015c5a8809b16722c7c0088b9d16f60bc436287c30cfa2f240ee829f0e96086c23a80f3049d025e006805716a2022404d8b39163e0d6c2ff8857176e2dec5e98bcf0eba3c5c5b382e301a22f2410d809717821b140198157035b041c5d54157963e2d9c171875d03ba0a7c12b87a9126a1f4c4f9857a812f46ac04b40d19e2e2f3c02b8b510112026c59c82f10dae0342079c7a913c2252202bc0890726014400688570bfe42cc358805701e620bc121830920b210a4a0380ef0da6542c12840f3801a4e9c02bc857179e015c365806f9756151c5f84057a166) (q (ReplayFast.packedGroup 6 0x126184800717a600bc5e0800d00921dc401087b30c8a2edc3c385430486215c2a3919300c215645e48b7b0c664164429846300b216242f88d45092a11d423692b10fa6194c809828702a603d46ec86ee80b3001c006839100921dc401088570c8a15cc78b841480930b24003800d0722191442b9255110500be0178049000e215416483090a8e0ee2024c007005e0164046800717aa012401780c10c662edc00d81ad01aa216c0b580a881ab001c5c685cf223e28046698007171a0c240038bcf0ac21b1434c8eb10882440438186ff07ea3b6c0b48c7504c20d52046c00717aa00bc0608633163e02345db801b035a03545008cd3179e0c2436286991d6244041fa81511db652bc32986150c2e0e04339835303122e345ce92451b8a028c22080a508d610fc37740d590d2219c88f85d90e922e345bd826917910236003802f00b32f3c184864727ea4454143861f09c202341e24049800e00bc02c87630ec2006c9fa8647035a2f3c1849115050e406c015861f001e0fd41e2402f805e016402440ad82a6496202cc00702b2044c0064049800e05ac003802f00b20124425885500364fd432381ad179e4454143861f09c21ea455b925880930164003802f009202b40108bcf022e0182056c00700364fd410081ad020d0126003800d00364fd40d6804880b3001c0178bc9018203545ea80ad1672217426493f500c22edc5c681ad0e5e1bfc58f84410e92016206ac00710aa00340548020815b3c5c0038b510626202c0178bc9018218cc19e8b6701aa2e340108bd5266204745818bb727ea1f2405680f903ba1c0c2208609173a19742f69033196210b4a8b80f12a162f3a07cc7c9000e4cec5e78fb50e8e414c758851b068a16f45bd800f1b9212dc5ce40ad8c8e001c0178bc916a202b45298b1f03ba1d2499d40d5800e00bc5e48b5110b60184324865f0152294c5bd800d163e07745ea874b267500be00380c1067a3c5c06a8bd501f22edc001880b005e04742098b8c823b2ce45b38aa7223e28046b182c30b9e550207cc00716a23c5c06a8bd516ce030436b863314d22a9c19e93f50c8a05f41498b8d16724cc4581811d163e04cc5bd860301f215e40878b9d0882182207cc00716a23c5c06a833d154e29a431986d701822d9c5ea93f5052619145c6817d1672047458f813316f605e44248ef701f22e742de86090882437c7da41338ba6399c3af8a01127e4cec6698d6313ce02d40ef8dc11e4e110c18e411d800e19145c68f1716ce03545ea817d16724cc458193f5018218cc3b38201023a3bdc38184410c122e7425d85ed04ce118208ec201000e1b0c0ab40d58d86001c42a800d01aa4fd4100815681ab001c00688550d861df406a82c90153018432480a881ab001c5db8e63001a2154361877d11762f3c09983a3023a002406a94bd0bf62e32017c00717aa05f45db885d0d86030400d8761099201845c6911f1402334c0d681070dfe00bc0fe8441248a29d40dc848708c106b6003812082fb2174361800727ea08140abc107024300245e741178402055a089c77d02b103060038e6316720484060885509e23bdc42d8b8d06ae2f541bb8b0328ee4f244258fa3022e044c17c93f5116a0f248c7901d1571045e77b80071cc62ce4060885517aa0ddc58193c928ee0484278885b171a0d5c00d93f5022e28b2060cef7000e398c59c812102fa041c100806105922f5427880c10dfd05f6003816b8d8a2f3a090c00d163e0dd45ea40c1901a218c1ab800706260ddc1ba947727922c0c58f8117171a117c030845d0afa15bc324864504020bcc060801b04ea1f2452981d52a6e501c1a7841d2265045e40684410c66001c08993f52716080456082f3173a09d45bd934904661d1c5e441138ab240a2024c2ab020d006e78b800397aa2f4c5db8b6700362dec089812100062f040be804908be19d45c68bab179e3c94362800902d501265e08bd5022e28046898bab035a012459c41ad86e206b20becbc116f604845b38bd50882045c5008d13175605f459c9477035b223c33d863310b6151c629417d96f62f04220804990ba012208bc86917ce0dc41bd8f8c80932eac5e781790d8a002437f400397a6006c5bd811302422d9c5ea84bf1402344c5d5817d111e11045b384bf1416235c50488d91aae27fc6b48a071e5e28046ad874d16f62edc5718a69154e18cc33a86370c7a18ec08b8b3928ee03cc0f688e7127e237c480897b014a012422a84ed0006178c05c8b9d034a40ac7d8840f22da395208bc5470c7618f431b863308821d345bd8ae314d250d442f8b032372162c1be81a5173a02944a7811711ce237c4bd804908aa27443428e1e82fb2d9c5ea84bf1402356c3a686dc82432f545db85b70bba173c8ba8b03171a04845e0817d0882398c0d6419b8e9a066a0d6c74d28ee066e6238bee82fb1d348be8b3928ee2fbc500893f1a260294447863309d904862a2885b08be389c76a917d1792029459c94770e8224fa089c01b16f62f545e98bb70f621ecc5e78bc10d8a04842e78113171904863d98bc10d8a1ec45bd8b6717aa2edc0908b8d0cea2eac0b5817902fa077451b90f282fb041c381885d088251dc02c41798eca05620b5c7370eb62c7c9298b3928ee447c7da8a0103ba334c37e41218f662f043d8811384d2475c0ac8baa8037) (ReplayFast.packedGroup 6 0x28fc42c866910e201ec9d08007171e001c68386cb0fe21cb4107872b08d604cc3298333174246b43d983d707f6003c439848b0f5e0f040a580a50dde034c2cb8e8b067d052e02983fc8267164c4d58d1318622e8203dc6cb0096172c03d86b3144a297a096c8a30cd206da090ce631655047e25587710fe21c7436586d50e5611ac396820f00aa08b408e800715ea047c5ac83631685047e6148b8f05da2d0c57a85c520aa168a08ec6cb0fe23fea08bc035230901ee025807a8227215c251410b8c7e427a018c33d003e00c4478410786b23dc2080c8470d9e025a07cc8a90d5e3e6c3f681d681eb0bbc8a640eb85f20e7c4e440c19506003a05fc0c1017d03463bf840c8183020c0fa8154817f031c42f808303fe3f7a044c7650b4207244138268810f12ac005406988b2162202cc84b0dda393a024c0690e9a2f4a01fc3b30f5d008636884e305ba49dc9fa400d8d8a00240bc91d6801702240068021007e2f4c5e7810117821ecc024800b0f0e18045d586450a8e4ec4a3a809b00b21104007894900aa31143914049801a008400586011a862ce2010c0890016008408f403f801617dc42b800d115e1e0c440402180422f04090800d0016191401f80ad179d00fe42b81f704020ec2010c00b2762151c32286d70486473ca3a918b291a003c5ce803f0f620e241a3400b801a0124005808910ae00843b8935506422202010c08910ae2f3c024800d00422f043be807d0d8a1c0437f81f7040211740aa8e59017e161c0178baa80432eac0058bd30f662f2439c8087173a022442b8049176e003401085470b06161c22086dd13ae355c4c58f2d16f6116406881831fde030472c82f31175034600680891e922d4442b80490b0e02945ce8bb716060b1438c40c18f0e215c1d28183009602f42868e58810f022442b800b179e2f4c0248bb7001a0fbc2a287370efa1e1c5e08b7b0f662eac01085830b3a0edc3e98396801702245e78bab10ae0124006800b010e10645814087804215a442b80490a8e161c5a8800d0092002c5b38363020602940108bb7059e37ec59c81610a0e18bc16184e31ac6015c4b38ef90f49012600685b70112156442b85ff0bf635145818b7b00921dc47318b39010e03ac5a88bab0042151c121871b0a0e134c0688653041e3ffa043c0890bfe01242fd85e510ae00345e786cb175600842a38853018212f4996805709c60fc2024c0890bfe398c59c8049179e2eac010856880932f245818b510b6e15642f285fb032a35145bd80d5138225944a1890d130603e423a8b5116060d745db8313001a091c5348aa715c607740248b67034a38246fe8725010e103c1ec83db00ca30144a088e505ce149c3a1821908d1012623a8b0306ba003402480f5063103e65a882170ab217ec6a28b7b17922c0c1ae80d5276903d60528857176e2f4c2968743094e11045d580212659035623a8d691f710306044877d0dae19445e740ad8d8a216c08340a98c460c9a04cc89b193a1fdc0c44093909a166a046c3130de22c1c1ae8ae680b3215c443858706ae3fca024c00b0f060e8417c85ff0bf6407a01dc0070042006c0038bc900922e745e9802f178200845ea873b02b22a9c19e93f50c8a2e343d9808d0bae174c5818b7b271600ec59c93c927be38c40cd8a010662016201dc04b0b6e07fc1cc803b2af2006456b408d800e00bc5e087b300422f5439d8633144501260038bd3005e2f040108bd50e7618cc0248645171a013e3d98d151d8d01260108007003500860178007001a013c12182c9004217fc42b854717a62f0416f8bc90f6601247ac8f7d0882277c39c8061047637ec04b4049800e00bc5e0804f17a61ecc319856a8043001c0278bd3005e2f0416487b30c8a2edc0308293001a00845a882470c662a9c19e8b0300922f2439c808d08060e841798093173a037404c8b7b0f0e0f4459c835d0ad63d644a98fe314d90266296842f08ea1f5c3ea92b10cae23bc49e82e51c5227cc4d68fb88127001c006833d0c6600bc010804f059201843228049011a0e845e08bd317921ce45818bb710ae090c1f785e517c62dec6a980270bb614b4329866f23fe1a4424989c513be08ea046cbc117a62f2439c8b03176e215c2ac8b51001a2d9c45d808d1a8a2e741f7851f004e10548ff839b049102360d283630f660a4c55385c501ba0f3459c888f00a64adc7b88a17143202bc292852b07b63d644a98f2f004901260038b03009e2f4c0178bc105921ecc3228bb7001a18cc3b883ef173a17140248b67117606942d08b7b0a5a4ada024c007001a0b243b8806107420bcc54b8048809f0b240038645176e215c324854700422d44006804f0bf6002c5b3808d06ae0e941cd8b03034a024c0548b9d000e0184188809907ae3ef42008f7101a6090c0858c78813301847a59259013231e2054c5470c92215c02785fb000e003401080610c8a02341d2839b0126002c5b38bb70b1e021c1eb831110a649640a986d3179d024e22c93af0b110236003800d0bf6154202ccd630585013e00380210c8a00340178093173a2edc42b80610a8e2d4462f8b67009e0d5c1d28b0301ba06947b883d7179e1f146fd8287184a0c44056404f800e003417a8783099e012602782ab04f90086003800d072201243c1814b004201843588f491606013c075812d1671))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c08d828f1142061c0aa81668237378409e80a501a63f9418c40a98d8a215431c81550a921984147807d026a062c3f8904481432154362803304a10046008800a811b4d4c2aa889880232e9425586c5011a041400886b518763c2c05486a1112e06440c68c6a8023023408286c5168600440b08c370ff20762046c6c50ec6023473c40118956004444c889d0fee0fec0504011820a2e8c5c784ab173e00445ac86c50ca602a43e987e1174e046c5b685c10e8611d429686f518260b8c17089c113064384192411b971e2e7c0088b59044e10dc5bf8af5255e1642054c89b0bde1e9a008cfcb16222eac2558b9f00222db40548ba30e96046c5d286c5006605145c785c108ea02645a1821b041a3de43d3851102e9083632987d3089902660a28c2f09560fb404c411b9756071c5d240a980222eac78387630d8602a442a8763099a16b412986c31f9640b42b3811b0d5a08f42ab820d0ada46ba046c0a900b900465d58fcb10aa089c21b80110ef62bd45c785ad099a2cac0468b7f0956341c4d2411b8d861d8c30e8731006a3672035c8d31c69016e58883d717562e941f383fb07f20fdc3628b59001e2d0c3fb805b112a037c5d484ab10aa1df401f8c2900d61ea492983bd051e2cac2df81130b762dfc0868b8e81bf2c445d58ba516b2202c007805b0fee2d0c4318365117a037c4338bf50eb22e8c7878b6c81bf1a0c5a1836517562e943fb84f7162228044ff8a0b19a6358c60d88d706720cdc97780d3041e45ec5d1874104c633d42c28b7f16da174c6e080df08d616d442485bb0236101206fc9ff18360cdc5d1821f1416235c9778339140e313c526807b054206b40cd82a3131e037c26e81d5088623d2150ca0b11ae4b04708426396860d9419b8221043e0ce45888a4d0dae2e3c176826301c611dc0e682690146245c5bf81f1028e0a261278b2a80b71fdc5a186c5149a0fcc44c86f3171e194c288851518521e9c183810517462ea41b285c317ea27fc60d8d69066e016c2c9407380ee01cc0ba4223839624bc11141319cb20a84098428185020a22172c45f09aa136428492c51ec23e2a013d1ff004d0b6661f83d7197a002a169c6792aa509ae30988a0842b15148db40ad801202b20edc5a71f81074e3d880db209500e606380391fb205520c5c7f30f5d02860ba80a1001d04ee06383990bfa012c9a68ed30275051e06383990406074a093c7790706152a06dc6d30f5902ee36386c9017503461c1877f028e034204dc2ef0691000e0c580030a8e138c368918b00c201d61579276802f054403992590e52036c1ea4003802e026c0a88547000e0c4403a81271b66302492c8287031e0fd41f28ef7055608544238857221e15fc3d493790dde1f4c0ed820f0006104c1674139827204dc13583a8859f2f545e09217179108560a881271b66026c1888c0924b20f940038215117201d41538ef70a8e18c442986cb0f3e056441e8002824f01d4188819303220b4a03ac547062201d409381931e96139c8c5401782a201d42a38215002e0b3c188925900c230248c5819109ce0b4e0a89259295e036c72c42cf859e002461292d505b90b3e22e86c70032085400b885b02a201cc394830305a62aa427882ce85a7151c030858b02da3c5c1ea42cfa1f64f3a10ac0070015005e0a881931812216c2a3801705b20b3c0ac854710b6064c0a88c09002e0b6416784f10b120fd41f28db31cc6063c0c2809b042a043c70682d285b305440c98c09031e216c2a3880d18b6117400483110f221bba169c85b0ade043c308421599e20efc73e401782a20fd41f281931b663024731885b0a8e15cc2be82cf02b21d9400b84f100a20ea435940178a8e216c0a88db30ae6192410a93af005a005a167c07515521e3c363812685971f5c56a42c9851e1e6a162c14f02a618ba161cba31b962db215dc1c903350ade19e82b6825b0cf40968624856704b419e8658854704b419e86fa846b0cf411a4295867a04b42244293867a04b48a54283867a04b43ee40ed867a03b202dc33d00b509a6096833d1199099e19e812d08dd098e19e8e0a84c30cf424b425d825a0cf472a425b867a04b41984025867a04b4012424d825a0cf43e04245867a04b44f341af825a0cf40d74229867a04b49234219867a290210bc33d136d0846096833d2271082e096908e83ff04b446141d7825a231a0eac12d117d0736096833d1809072e096833d11e5072619e812d11dd0706096833d097106e6096833d11d10196096833d00c906de19e88ca836b0cf447541b3867a239a0d6c33d11c9066e19e88e280f3072c03c41958f5e144482240ff8ee61b2c07f417d961e1d6c5cc4069860a214442580c700d105e624387730d02303a0b5c7712a4905a62ce908682c3226c44c93150069055e1be8bf482970e3c185412d9522001c553411f8d921b1c04b411d88362dac2e98b7c80f71c445d14055944a363c3d4403f823e1dc43f883a5025a0b0402a871d0d961b54396822d023a0b7c00384ab1a0e1cac03d8a95007e398c6af81e70f620914099c705085a31ca01fc0071a0e2e3c0038b7f27421b2c3f8872b08d6001c0998653235a0fec0078873007d04ce2c98e81135a08a44e28ea316d901ee08f87710fe20e9409682c105be1b2c02a871d0daa1cb4116811d0956001c424884b10aa) (ReplayFast.packedGroup 6 0x2cac0ee8303073a2f92028cbab0956341c0288053807e2e9c0088ba10f6615aa028c03f174e00445d087b30066009c588924f024101063698084807f090c0138b111cc62cac01f8b5906da00445d081eb1756228c3f08d8111363e6c2d483f70a162d0c871824f0ed2250c5d18c1b05b100fe5d5895d174900ce0908011004e13045d38bab16222e843ab8b6d11461cdc39f8ba30fce19a4aae8af51e722dfc338805080630f1c5ac4029878e2caa013c029004e021c683402980b2002c0148af500821e0c5d3801117420b7c5d18737074a041401386330f6600c42368e2b171e27cc4e99086806300a457a80410f062e9c0088ba10f2a1ecc013863d0c76229c5ac83a5020a14b439b82df1746215c6038633048e29343e982430fae1f540188169171e170423a80330cae072412e88db1c520114a0840338a5a170423a8695037612bc0ce804511be072a018c01117421ecc52689c5138e3d644d68f2f0dba38a4220825d210e2e3c32b8e3480530164019825516da176c03e8ba300520e6c7cf8d0d174e2e3c296800b006200fc3e98ecb1132194c1f38b59034a01aa01fc46d174d00a603e8ba3006609545b6805910ae00a41c891711a1a2e9c5c7800b07ee3b2c23680318022348a014c01116562e84019825516da01f45d1873d00b2176c0818857004e18cc1238a4d1686014c5d3852d007e2e3c06a8031139e27bc4a1890d13060f0c27a8f2d0882111401480a5014e02bc2c5819b02aa070c0ea402986ba00a418d81a10db60ada018c1a50a5a2d0c1ae873d0bb6040c82480d5139e27044b2890d078613d4392869501ae382408a86570061014e03e8ba316860d740088ba1006609545b6873d00b2176c0818857004e1e0c62f8d0b16b218ec31e8b8f05da069406a8107139e27044b2890d07b20f6c4a787250062045201fd08705023e42019c121007e00cc5d1403f80b200fc5c785c5004e00445d0809f174e1ce400588a716b218ec31e87b300a60e44082846d0fa628cc1fb88a1041e194c782405386de069439c8b8f020629345a182ed020e0f641ed805312d227cc20782e104ba082c3ea920480a717147ac8911135a0f0c08a8919006100fe0138633210e3e4422080a500662e8c050801117421ecc7be800b13b2229c4a68b5906de0c62019c06f0015009e02c803316fe00fc12a8b6d01521dc45d1808d1cc600440138053171d009e3b8879504aa179468682490722009a029c68300a502a60198b7f007e09545b6808d174e1e5457a8e631656215c685888111062e3c2fb83a107222e7c5ac8b4308d2002c4e2895304262ab45d183d700ba2e92046c03316fe00fc3ca8af510ae1e0c62f91711a1622045ac8b43171e16dc2fb8bab173e02343298e6e807f027c01f4041874a133a01fc05900821a0c0548ba3080622ec01f8ba481532e9c0088ba10f66398c595803316fe215c4318a4d0e72002c25588a7173e2d644478a17143228746898f59128e277c79788d7078629b47be82cb03ca11040548b6d142604145308f4906ae2bd45a18319244240ac057829507b6182c0e640a9974e00445d0800b09562e7c52680d901522e3a082c85710c62db4509928e81b31ce43d982671c3648c40ce81a3035a0a8a054c8570a8a1794229405380222e845cf8ba7001611d43d992b1021211b2019c087173e00cc57a80531fde2db42e68011174202a42f9957302d62e9c81d8ba28153021c5cf800b00222e840198af500a63fbc5b684510b9a2e3c2b0899d134235a450b8c31174e2e94046803f0ca60b0a029c05301432e9c04fc8a30015014e0438b9f00662bd40088ba10ab21ecc03e8ba3252a002c5b688a70c0e29845ac8849147e223c50b8f59134229b47be825b00a612240df8b4280fb2eac037c03f048500ce09080330ba201660438b9e806700cc02883a100de0d745a18243175612ac45386e7256a1ad463a86a080a3040c00584ab02222e7a019c0b30ac6269c4d0894d142e00cc005833509ca2d0a019cd2900230044019804196b2229c00540338242004400588a3174e12ac5cf840310aa090c362807d16fe044401982470efa0e94a808271007e016c4d48105171e1bfc086833317e20c24218809f069d00ce008800b080612ac5cf807d16fe044412186c50626228c42a8b11015201445b6860701b2010401985710fe21b8c3748f3a80a32c44054800b080612ac5cf807d16fe044412186c50626215424d80510be62e3c355823f13ee2fc479e8b4300b200cc08640518022002c03e8b7f0956341c588836d173e173489480a511462e9c171852d0142065c24d80510152100c08882430d8a21544438393168604dc0698113049e07743808c73026600cc00c83e0822725244a1894b1e5e306c46c86a90672073c75240a986da004400588a3174e0b8c20184ab173e01f45bf81111a0e1dec43c887b16da14b42e680a1032e378405291288143235434b407d8022002c121831300fa02a408d8879014101f636288550efa00fc03e87010dfe07dc22e83110225046e57a82430d8a004400588a3174e12ac5cf88551622013486a848f12d225ac5b689351ece3cbc29685db084d028612186c50022002c18988a3174e12ac5cf840310aa105c58882e306da02a439b87630ef621ec5d1807d01422db40288b43034e086c3e98a810f52)) (q (ReplayFast.packedGroup 6 0x341c05482c117562e944468633004e1f4c3f887f90fee2e8c309800f0e8206c4679881a81532eac5d288a90fc2009a011c01117522dfc059837724b9007e1bd8aa505c6282c46b840706f60b8c5528a0b11ae056c3ad8a071e5e007c4468e5a803f1d6c1bd8aa5140e3cbc01182e31a42007c50588d7015203160bb840e80471ee426f401f803e008c12f40a9857a0f5c1bd8aa51416235c5038d211e5e0b8c3ad9173018601940dc81c10392258448f899b03361eec4e8840f0a5e0a0c1ef81a9043602a2061cb7f1a0e140c3ea850117462eac0518ba5235a199c5c740bb835a4082057c1a9081d02a61bf910c814302ec8d3409f86ca28046b183191416235c4ff8c1b26fa2a8c81581b3011e466204ec0071745026642d91a8812f06fc046c14b0b75022e1009152810f2fb40164085811e0ce201ec03d03c101fe184809c80fb384c01a407984560b22037c1a90372247a01bc0070d961fc4396872b090a120482282c7006d01ae1fb94fa80bf001c63e40598d8e153c0f440578d96015c271818b100a1be202ac1b92535014e38990a31c0100e600580070021003600685c3185100364318f5117ae2f742db800d00720162028c04b0732030c23f403996820d7c01c8b9300a24cf4587405196820d7c01c804b00a60144423884b00aa0294062805f0ee60afc24080bd045a0a7472c405f97262e5439d893e80ab13b402f805500762e3a02ac35f00722e4c02f8b950e76219c5cb8a0b11ae281c627804b06261e1415f808b08d612647d487110032083c3e9805500f9017e0258f190ee60afc26c808b0902150403c806e80a72d041af803917261104029805f17322fbc5cb8a011ab61ecc7be8b8f172a000c07f4053814a1604029405f8f0a11045a0835f00722e4c081805f172a1cec4338a011ab63b6437081dd00fe014c1e58085041e08dc17a806a810b0d7c39d886713fe306c5038c4f0e2a485c19b833b200614040bd80e71212072a03fc7b116820d7c01c8b93172a1cec4338a0b11ae211c121807d041e42f47ad921680fb1e14025835f10c603ac11b8b5705aa103c2038b9d032e0f5c0cf807f212a062202fc4591e32017c03c8587108e01be8aa8b9c80bf017c035c061171d017e3b9804b16820d7c01c8b930626017c037806b073e01f45cc82f504ee07cc757407d96ae11645a0835f17de27fc60d808500fe034c9168a3d07ae01f2042c05f037a06140c0807d86224962037c04b08b20d7c01c8b931e32083c03c8b9917de2e5c4ff8c1b00dd01e6118822d0ee6012c042800f1b8e04dc0c083110ddd014e5a0835f00722e4c029836b173101be19b833b07ae034ca1d8137030e46b45ce4053968201bc5ca80530096116478c80791cb20bd403e8587017a3e1c11686cf053901f65a080791cb201bc03e8b94810b121429b84d680fb0bec003841280f3060c5c7406f86be00e45c9873b0855014e1af8737127d01465a0835f00722e4c78c88630b120294029805100de18345c7406f80960afc045843902024b12028cb4106be00e45c98f190b120294029804b2082014415f84d9011639642a082f508561cec5ca848104ca025a029cb0f0eaa07ac31a40518e6e3c642c480a508562d0201ccf1908be216c2c49041014a00e47c5877f0eee2c3c5cc8aa51402358c0378c4b063500e642d811e801b218c5eb8f191ea22f742db805100723a0c006805300f2117c71387770b123e2c172884f0d9204ac08c915080f32c3c5c981eb0eaa0dd499c4053961e0dd442d8b93243607ac7d9400d90c62f745eb8f511e32014401c8e83161e2e6403c8b57001a216c03e400d80a22c3c03c8b5710c62f745eb8f511e3200e42db80850b1241042c18053001a2e4a042cb9900a22c3c03c8b5710c62f745eb8f511e3200e4741845f00fb03cc5c940398b6e217c90c9241007201a4063931f041205c40fc407990c601e41e88e8280f301e45c9805102fa2c3c1ba921b1402356c0f5859f173101e64318f51071601445eb8f1917ba16dc22f885b229a00e4820800d80de216c22f8b97001a1b1417d870700f2081a037ccab172d01667318e8280a74dd45008d6306f6218c7a88bd7014a031c73a8e8280a32e3c4318f5117ba012c1c78bd71e3216dc028860d00b201bc029800f01de04fa037c04b071e3964045845900d608aca0386bc80d709e4152827a80b308bc13d82e91cb1014e4318bdd0c1a16dc5eb8f511e320144025838f00a6003c09781bc80a7218c0018bd680a31924062805102be06ac3158fcf02e901461c7900e807f0dec1ba802916b100ce3c28124804f1bcc5d5401184862eac01981c7114e00fc5d38027162200445d083c716561b9c3f88ba3013224b45a14033975600fc2558ba7173e009c5888b5905c6014457a8e2f007e2e9c0088ba10f662eac25589671a2600cc683888e806700fc5d3802716222d641718bab09562e7c019801117421ecc4b58f2f1c522db44e8851d12d23d6436e844112ce344c4d68051009a218c50984d1111e11ac31986850d16164c8438b8e80a301644b48033004e2c445ac803f174e00445d087b3175612ac02c89f313a22e7c1718e2916da014c3468e5b0fa60144121840f08160d5c1b0836d07ae2a5c5a18b2b29f60554830405980a2215c01f8ba700222e843d98033004e2c447ac924f0dbe) (q (ReplayFast.packedGroup 6 0x27445888045188a1b7c0f18d9f00a62cac002800103ba313c3058ed91756100c4058a4d012e27fc60d830301622d0c1b2833b066e034c0bd8261005a18f40418b9f19ea0bb2058c383270e0fdc54180f31135025e0088ba90e9a21940ab93e70ab62bd45a18b7f0602020a034c40300222ea43a68a0710ca4f9c9ba8b43162202cc04b404580222ea40298b2b03861d34022863309ea18fc31d8c4516fe2e7c503815502ae522457a40538f660dc40f28e30808b1c2c20187b300222ea43a68c31142e3d646a586df1c3653a40ab855d26ea07745b68b7f15ea2c440348082804b00445d4874d0f664f9c5008d5b0186281c7978d1300a6274441182e1004a13d461840258e9a1ecc9f38a011ab61b7c5039437189e3cbc6898365186200f402280250161014e0088ba90e9a4f9c5008d1318621ecc0088ba90e9a4f9c5008d5b01863b6427586df140e50dc50588d7189e3cbc1b2803d008a245c49280251656014c01688130ab2103c0ad868d0c8500963a693e7140e3cbc3d98c4f0c1627fc60d8a011ab60d940f6893f02ba0092061c01117521d349f38a071e5e28046898d5b149a0d943d980c32146207490282db0dbe1b7407384eb165624fc447803d04b60574105821681cf202c0088ba90e9a1ecc5d193e7140e3cbc061881d01ce0b6c85180ef13fe306c5008d5b06ca100c36f8ba517561fc407f40e780222ea49f389ff183628046ad8365080603ac36f83d703ca2eac5958ba506061b2c3f880fa81872e8c0088ba90e9a4f9c4ff8c1b1402344c6ad83650f66039c5d286cb0202070c07586df07ae07946188b2b01860c0c42f83ac820300445d4874d27ce281c79787b301ce13f441182e1149a2eac5d280630fa603bc5d189ff183628046898d5b06ca100c40586df0dba03fc595893f111e096c0ae84f5042e027c34183d7117a017207fc6cb06260c0c0f78923120a089419b83d701f7228452f805d051a03ce30988bc81df00445d4874d27ce281c79787b31f86274427e80e780222ea43a693e706ca039a075cd9f066d039e4ff8c1b140e3cbc3d98fa1007a0a0a055c77f0d8a177a053c2e305b600445d48ecd13fe306c5038c4f0e82077452680d9011e02ac053825915ea2db41718b1100960b544ff8c1b140e313c5008d5b00222ea43a08a4d0e261c441078479046e09cc3bf838f17422d0c01e822904ba08d4a77925681b324a43898711038a08640ff93671919025e5cf8011175217645b68b9f00222ea400685dd012e2bd206bc5bd0c7e0dc4304886909e63452027c17916d900a60088ba9171e1d347638a011ab61ecc2ac804f003e2d6436f81eb0051013e3a6804e804f00445d487b30e9a2e3c7638a011a26334c2de80d7021627fc6b48a071e5e1564013837b003e3f0c6e285611c861f4c5d5844b035e4e1c329915c804f00445d487b30e9a2e3c588801117523b1c5008d13140e313c2de855907a6223c36f8b9f175602dc5958371004d031e0088ba90e9a02cc5008cd31a2616f406b87b31ab6042c4ff8c1b140e3cbc2ac836501aa01bc94281ed1756031c595802d013901be1b2874d00de009206bc641186103564ff8d69140e3cbc8a084fb1f5e495a063c7b3000e00445d48dd1174a2db407f83fb0cda46b2062c01117520d942ac885d04060cb40528dc50aca00b42208f1b174502de18183f707062a0c1a68fc50c26083c04e8e21114102ce0088ba910ca219c9f3835706e20df45a18b2b15ea0c2405f80f716fe16f45c7409d813a2f22044cba1000e2f02037c0e3067205fc0b2404d8aca514405b4043861e265a01bc7650d8600dc42d845f1a9e475c02182ea806f013417787650a8e46ac01b8ba4809b0314177845f0eca01bc42886c323ae02cc0268089028617f478b83ae809b214405980c50eca0bbc42d845f021e353c037858d1f7e0a7c2a28155018e013406a85fb075e0fa41aa8dd901f5035642d845f021e1d942768e41233d031e062845f0eca1b0c8eb85fd0285031642d845f0eca010c6a740b38eca1b0c307885b08be043c3b28d4f0d86475c11982390b1a055406482ea80df217422f815503fa353a02dcb11000e2c7a02cc22107b20cda016c88d00222ea45fa8a010e82281c79782cb1416235c4ff8d69189e356c5bf86410c7e29348b98ba5175602cc01e8045035a4bbc85182e107ae1f54411840f29f60724134891b132a06a429785d71cca308c5c78ba100b216ec42e802c808b1c2c15181cd103613e403d403d9416235c4ff8c1b0079009e5888b7f0c8218fc6838d6300222ea44468ba517560c6405488690dca0b045038f2f189e009c4568b59016601143a0805b00e101165bf863f0c8222345d28bab1a0e02a41608011175221a45038f2f189e358c18c86e5004e22b45ac80b30abe06645888d5b0dba2e84022805b9746024402d826a808b00445d488691416235c5038c4f1e5e2dfc320863f22e6293416580c70faa011414b8dfd018a01ba022ca4d00222ea45bf863f0c8221a45038f2f189e031c3ea8ba11416235c4ff8c1b1312077458881ad036623744c081cd124e01140f8800526fe1c5406282d5102612c45b6847b0efe012c9b3827d071e2d0a062c0c5080d031e85187130366071470e40b380222ea452687d30fe21fe43fb8ba3001e1d0438881731036207427c825c804f) (ReplayFast.packedGroup 6 0xa60088ba9004a2db42e38f1716b2398c5958b7f005a1d644338051168600f45008d6306324cec4ff8c1b140e313c7978683149a00a402c82690a461f54053882080a32dfc0168011175200945b6875910ce2e945038c4f1756007c186938700a22e3a025cb7f005a00445d4802516da1d644338ba5140e313c5d5801f0bc22e3c0258b43270e01463e987f1198e2e8a025cb7f0bf22bd42f08b8f1cc62cac0168011175200945b6875910ce2e944ff8d6918362eac00f8aad05220f5c8d68ba2805b3c5c5ac801117520dc4016402596fe012c5d1802500a2014e0548ba680a32d0c5d5805100222ea478b8b5906ca2fd43e98053171e1f5c3ea8a0b11ae007c34188a107ae01a407180dd0392246c150936080d327fc60d801117523c5c7a38b5880a7007c67a86651142063c1fc8d3a80a300445d487411e2e2d641b28bf5140e313c7538b111e2e2d642fa8ba5000202ac5d04025809602a40128ba500222ea45d08ba3174e1d0478b8b59065e007c00287b300d231147978c4f286e2eac30593870fa60bfc848921702e6367c1114025809602a45d38b7f004a0abc5bf804b01522e9c01287b108be2e8c78b8b590bea390407a83ff09da2c440aa805101922caa028c01117521d047668a071e5e396c5d287d300d62eaa012c45f10b62e8c0088ba90bea3c5c5ac80251c8203d41ff84ed162221340aa80a506f61c1c0ee81fd1656338c766402588be216c5d185f51e2e2d640088ba900a22c441bd805300da1c1c42786c90d8e024ca26802522a101b62fa8f1716b200445d481dd03f608140aa8b2b01323b340528ce280a7117c42d878f174901463bf808a8097012c00f8bab009b4e1c3f88ba480972dfc01b8ba10e163c5c5ac8b4300961dac0618ba680972dfc0258b43174e1c2c01b8ba11e2e030c5ac404b96fe007c29d8bab11521f9c41d86bb0552210a00fc01f1755009605e806d075d007e07c801f1756184c78b8b59174e02fc05980a1004a1a7c34d8309174a01ac1668c81051a012c52f8ba1109a1b4401380950b0e2dfa025c28d0d8a297a012d2c31755007e0088ba91e2e2d645d380bf171e194c5268b4306ca007c5b687590b8e21b450389ff189e00a401280c3174100960088ba90ca602fc5c78ba71686007c5b687590b8e3c5c5ac836510da27fc6b4802500a100a66b491bf08ea304c2cc87d501d9009678b8b590ca6028405f8ba71756184c5a1801f004a17e40088ba906ca2db43ac8b8f0b8e21b44ff8d690b26216c30980bf171e02cc050846b08ea2e8c1ee86c302aa226c1da88530d360202012cb6d171e00445d485c706ca1d6443689ff1ad246fc5038d211402334c1588a4d16fe4cac0518165058611ac23880e301c21b0c04881cb0e6a2c4448081d7041e0b8c7388257093e077c026401f9756184c05980a1003e213442888251749007e78b8b59174e2d0c0008ba117560284059801f0bea453434d889a800300445d48001004a014c595401f968600445d48ba71e2e2d641b28bab0c26028403889ff1ad2280466980bf171e194c5bf85bd2656028c0b28af508d6034c30186f30d461a9c0258b11003e00a42b18ba1174a029436281e90481012e3018f1716b2031c0258ba10efe135a016c02d165502fe3338baa816702cc1fc8baa8167184c5d540b1a1b22c42050cbab0a62184a03fc38b00fd025e0c98519001d01c60088ba9000a202c5fa8071154a2e8c1188b1081070f8c0b7407180222ea45d38aa517ea219c5888ba322f601c2028cb8f168600445d4903115e901165d0873b174500fe0088ba90ebe1d243aa8b6d174600dc5d04031880600c200ec1b7123d0016002803f003a2dfc01680308067217c0fa832b02aa161a016c01117520dec1b2837d16222d0c57a8301017d00762ac803f000a0d5c0088ba9060601440168ba110ba080c1e3832d16b202941b2837d16862bd407b80d1014204742068737003a11046448ba4805b00140088ba9008a00140088ba9012e001401f805106ae00445d480f7171e00b45ac8027174e00cc5b687530282281c62780b71755009e0138c4500d101460088ba916220dec018403f80222ea4028803f1621014600880051752025c00280831742080c0088ba9173e01445bf85cf1a0e0d5c18080cb014a0f1c5ac837d15ea028421e873723c1020e002835700222ea436b80b10ea61cec0388b6d1746020c5a190c319c208cc0c78ee70181020e0088083175102c60088ba9173e01445bf85cf000a0d5c43289ff1ad202c41b2837d16862bd418083d30f662e9c5d583f72a7e092c1a7865325662e3a058c02d16b1014600880051752014404bcb4301070d94018405180a22db40028011173e2ea418080b1174e27d43ac8a011ab6020c04b8af4810700140a38083174207742cf40b1800a0c045cf8011175201445b685d906ae049c5d083950ea6281c6278ba50a7a2e8c0168b5906fa2bd404181dd255611048be8b8f08ea1c5413f8baa80a300140088ba900a201160228af480a30f442fe80510275025e0028011175201161be8030805b0f1c002cb2b00222ea41b880ce800300445d483650e9a1ecc03480c3004a2fbc6228c4f000a087c50089ff1db21c2438a8d1318360cdc1ed82a312f230c401684f50002156424e845480031ecc0088ba90e9a01a4797881b0fa6)))) (q (q (ReplayFast.packedGroup 6 0x9e03b828d0f56397c3d4402580222ea43858001173e176424d8653006a0b0c5c7402380222ea40008b9f1e2e2d641b885d910d228046b187b11a962e945d58a4d174600743f881e700562d0c26d824f013e00f414d83d707b206d40d6819f113607344f58653006a22f42908b8f101611c43ec8504803f00940088ba900022e7c78b8b5919b2007c0118b8f0b6e1cdc8d189550089009600a8154804700445d4800510cd007e0088ba9000a21a200ccba5002b00645d58015003e2e8c0088ba9000a008c434401997561b4c00c8001173e00445d485d90bba00345b68af50a8a0b4c10e87f905164112011c9ff183628046b1800500222ea41eb86d307ee0f9c5a18b5927f20cdc588820f008607740fa8288802b00445d480231742007c5d1873b000a219c5038c4f1402356c00a86d3175622843e987e10e262e9c1078a6d03ba010a011c6d3003252bc0b18cab02610056a57818d02c6005200fc6d300322eac3f8801f235a01740ca81d105160a1416b872d295a00d46af804703ce416c3e8401f97561fc43698019003e0f5c5d587f1004600946af8c6e804b2eac00e8b430fe21b4c0088ba905ae1cac107822d0e6e2c441b48c1d10d9008e0008b9f00222ea42ec800d119e2db200fc19503260744a568f2a803b0004008804d00fa01cc18483f7003a375c33880231a0e009457a838b1f0201fc519831f0a2208e40aa9407003e1b342459425087d009600080231a0e00743388ba700622cac18483f71bae2c440088ba9009a01f40068103004a2e8400f81db02a900960f59556804700445d4830907ee00746eb8b110ce22e9c3ad803116560004026807d001a00144348a0911b228046898cd300e62e3c3298b9f1da22e945b686cb0fe2008c57a909316fe00dc5d081eb23b1008e1848fa300fe3c3c2888ad3111d0076026865300fa2e3c0088ba900020034002886913fe35a4778832f009a194c03e8b8f00222ea4000800d16b2398c595801d07ee0c240028fc106aa05541198b11003e31fc5d0401f90b639f200ec01100022ea40028869141223644ff8d691402344c6698b9f149a2dfc683954d2726035c8679123111e28dcaa480e5053623f40cd4001803a2eac000834b003a00040128af5175600445d48f1716b2398c595801f12b617b408b85bb109a2d0c013837110ce27fc60d8a011ac6093c5d281dd235a3ff4021400180222ea478b8b5900a6398c5958bab003a009c1b888671402358c00f80231686009457a85ed00020c641278ba1174a02940ee804b0052228417f80f1036216bc09c80430b7500a67318b2b00462d0c78b8b5900222ea41b8802700a6219c00f8bab00022e8450588d707ae0fe41fd90d901bd00967318b2b00222ea478b8b59004e00941b888671402358c2484023804e00445d48f1716b200947318b2b06e2219c500801d0ab2007c184804f0052008c57a404f80222ea40298f1716b22c441bd8aa5174a281c6278027003a007c5d18bab270e1f4c17f8de30a65012e3628ba4805b19044474027803a014c00f801117521d6c3a087591622013c5d1401d805a00445d48025171e16f478b8b5900a615643418a4d000a21a450089ff1416334c60d88d725fe4bbc0258b43004e2cac51e80d70046102400e949e804f00445d4802500a6001478b8b59171e16f44348a0b11ae00b405880111752009402980051e2e2d645c785bd10d2012c5a1830313fe306c5008cd3004e2e8401680c50732310c57a404b9756009478b8b5900a6009c5d0801117522e3c2de800510d228042ac804b0e6e1d6c3a0875916222e8c5b6826f01fa2bd40118b2a80972e94029802d000a3c5c5ac8011175200945c785bd10d2282c46b92ef1402334c97f8559003e1a0c526938705fe05cc0258b2b01ae008c05d84088097014c0088ba9004a2e3c2de8f1716b200144348a0b11ae281c627802d016e02c2016c053004a3c5c5ac802d1742009e0138001168500b601680531016004478b88b717520f5c00f804b0e822e8c8d68ba480971b5c0088ba9004a2e3c78b8b5900a600b4002931b13fe35a4028880b116e281c6278f2f1402334c2de801f0d06012c03183d905b60af415c8b43104220749c39301174a22343f88609174624a438b84a108ae3fc4297405182f605fc867404b805a014c40580111e2e22dc0128ba916b22e3c002931b13fe306c5038c4f1402334c1eb85bd003e293402884e900962e9442e91ad11422cac5d187d301ae28dc89180b512520a4c06c405180a6004478b802517522d645c780052636282c46b89ff1ad216f43418a4d111a18fc06a81c904d2015448d90310c820974057404b802200945d48b8f000a4c6c5008d132646014c016880b00223c5c45b8ba916b200945c785bd000a4c6c5008d130c1211045d286c500962cac181801f07ae46b45d189ff1ad2281c690870703ba080c0fe8b1105fa0b8c12b821b1686015475e82988097223c9ce8a36805b0f5c00f889d175500a604684b4804b014c7318b2b1e2e2d640088ba916fe00b40128b6d0eb2219c5008d63174a012c0288b4300020c645d080a510b600a4428808680533c5c5ac8e6316562dfc0168011175200945b6875910ce28045d28051168600045d086c51416235c4ff8c1b1ac62eac00f843b171e00a45d18e7d235a05541eb81c301d1) (ReplayFast.packedGroup 6 0x398c00380191e2e00141888b39001a31bca5780410052002c27083d702e20024199800317820774024933a801b006478b80230622003428388d1004a0b3400781930322005a012c03911a2141c0a7800716722d9c00283110666009472c816d0dde034c0c8800f051a0f141eb8a3d12a225646b18a0b062e21a49ef81dd06a601240568088804b00e419988d1029e001c59c800506220a1c92c82a705560abc3d483d723aa019c36586c502b22f245e093f90092016c49f827504ee02941d581230ddd00360a780071672006478b8023000a0c440068ef7005e009c1439259178202943d583d700921bbc270886701a637644ff800f18360b3455183328047001c0028e631e2e51da005cc6f295e13848964003800e52bc369828f00164ccc0338d3f0006008c315401980720c443e9801909c21e7c3d18797078a4c541eb80830dee3f1c731800f00060fd423e80230c5605c400684c7004a1bbc0528027800e00140178b391782012449f40258072008c23e800728fa083c01782cf10c2015a011c0070a9a053c01c847d066600145c68b9d16ce2ce433585bd13fe3ed460d8c2a8033008c318862d0032053a011c3110046130ca6082c480470a1c92c82d1055e1eb442680970c61007e3688074803b28045038d5b189e1b74220823a80330a3c00acef701b500460a684e3086500360b883d480171b4c021400580162f52000c12117562e940028011175200045cf8f1716b2293400688691f6a28044ff81dd1ac635a418c80a5004618cc68386370c7a18ec00c801509ee007c012801d1686027c1eb819f00ba194c45e8031036624040138c3d171e457473280b8804f1b2c00781752ada0a3401592e30b16441c0664025803e005427b80010046341c3198f1716b200140088ba9173e00344348a011ac60c640528a0911b227fc6b48a07189e2eac5d28ba3004e325c0128b8f09fa140c61e8695001e0694ab6821515e9009e0088ba90e8e00fc39d8b6d1622026c5d040259746007c00a84f70002008c6838633000a00445d4800d10d228046b18319014a27fc6b48a07189e2eac5d28c9700f62e3c2398c3d16da003c2f1956d0795007e00a8023111a00445d4800500022e7c0068869140e3cbc5d58ba50fa61fc43f08ba3174e1d042944015804622340008b9f0c7618f40088ba9000a3c5c5ac800d10d2281c7978bab174a293400a87d30fe21f8417f8ba3174e05cc3a0825d103900565d280010046341c00a80111752001478b8b59001a21a450588d713fe35a41898bab004a009c01a840f08120f5c15a81c9007a05ec5a1859506124e1c5c78ab12ada007c16682af07aa41640a44035949a00045cf80230c7618f401280310366240401386371e2e2d640028011175200344348a011ac60c6450588d713fe35a460d8bab033a06940e480b9056225b48ae808f171e0cec01a8046806300040118d07003218cc78b8b59000a00445d48b9f001a21a45008d630632029450588d713fe35a47da8e370dd637f45d08b11034a216c04d8af5042a162c5c7845d076a0b0a013c001173e008c31d863d0c6e341c3198f1716b200140088ba9001a21a45008d630632029450588d713fe35a47da8a4d11fe066c71b8dfd1742069442d8af5017208548ae8b8e804b00045cf80230c7618f40088ba9000a3c5c5ac800d10d2282c46b89ff18363ed45d58a4d0ca61a1c9c3840f081237f45a18ff507b60aea011c011175200140008b9f1e2e2d640068869141223644ff8c1b140e313c5008d131f6a2eac5d28a4d111e1ec414d8031003e009c5b68037008a42a40118653270e2d0c01e8025174646b40f383d70a1e3e9410782d6804b1d1c02c81b900ca26ec4f5865b198e1f6c3dc812c804700340188f1716b200445d48001173e00144348a011a26223c3d8801f004e2db401b8fb50536358c18c8a0911b227fc6b48c1b1756293487091bd056635bc1268023004a0164023d3871685011600680311e2e2d640088ba900022e7c00288691402344c44787b1003e009c5b680371ac60c6450488d913fe35a46698bab187a2e3c022865321c246f434885931c6a12840114045975630f45c783fb02e627fc60d8a07189e2e940028f1716b200040088ba9270e46b444f8b43174622f402c8747101601940948cc6806f00445d4800500022e7c4348a0911b22eac27b8521001e1a4461e8655171d00c678b8b59000a00445d48001173e00347da88691402344c447829b1416235c50488d9140e313c6b18bab174a29343e987f10fc20bfc5d18ba702e61ecc3a087b92a8a01ec389937f09fe07240dc89230336257c0f892f304360f7a013cf1716b200140088ba900022e7c0068fb510d22804689888f05361ec46b183191416235c4ff8c1b19a62eac526801f004e0f5c1fb83fb08124bcc203902b168642a40ce8ff51f4a021427b937f0422072486240279e2e00445d48001000a00344348a011a26223c3d8801f17562e940138b8f006a067a013cba51e2e2d640088ba900022e7c002800d10d22804689888f09363ed414d8d630632282446c89ff1ad22eac0cf889b0ca622f43488593101613bcabb401f804e2e92006cbab174a00140008b9f00222ea42db85cf0bb217740068b7f16da2bd400c801f043a2804ab68d630632017c93840298da6359a00cc01902a9)) (q (ReplayFast.packedGroup 4 0x3c5c5b3801b0fa60014369814d002251d43cb800f0c5242040ee82ad2122555c1ea805b0b6e00cc1a9400982a2053401780090712189c008c6d3273e39646d0800e801b001c00181510c3600140058153051e189c0e98089000e000c0a8861b05821d342a685470fa6002c0a983111e2e2e345ce8b670b7a3b1c84895571402281c4ff805b03ba356c6898f2f1836108403c84cb005a428c27b806f16a1002e01c8007000605440a6801101120014024800b001a21945008d5b002e186c160801b00421ecc00986dd013a11043fa8384802f542472c400b8006186416e82af0015004e3d8801d1cb1003601c80070006054400595090c361b4427192770f6200442a98629000a2f0400d8f17009219145c685d30b7a2dec5ce8c0f00762f2400e9318801712a4001c0070006138c2a983cf0c5e0014006806106a6002a006c4e3003d002e0038003000a154c271862f005e2f04024800b06120c0c9e4886b14022ce4534863327ea01846148b8d1e2e09b41228b66801700e40058007000600142a984e30c5e00bc5e08049079e194c36883c524b23d2c14683bb1dee4fd41a98673087e1e9c00d8b9d08d61f4c3ef8f4d1791002e0038003000a154c271862f005e2f040248633079e1b447e381930f5e29f41468353171a004c1f58f248007) (q (ReplayFast.packedGroup 1 0x1b4c00287af14be00a46cd84e1010644b420040058006002c0a9828f000a187c00a40058072001c00181510c360b04005831102a6002404487b3001a) (ReplayFast.packedGroup 0 0x4860004003800302a2002c1888153051e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h59 h61 h62 h64 h93 h94 h102 h123 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3859,Z884,Z884⟩,Z1585,Z2266⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3099 u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,Z1775,Z2434⟩,⟨⟨Z526,Z3415,Z526,Z526⟩,⟨(R u121 Z1246 121),Z4029,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1977 7),Z2589⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4115,Z1402,Z1402⟩,Z2163,Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3896,Z916,Z916⟩,(R u94 Z1629 94),Z2313⟩,⟨⟨(R u65 Z411 65),(R (R Z3263 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3971,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1804,Z2468⟩,⟨⟨Z560,Z3479,Z560,Z560⟩,⟨Z1298,Z4048,Z1298,Z1298⟩,Z2016,Z2627⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,⟨Z1419,(R Z4133 u45 45),Z1419,Z1419⟩,Z2201,Z2739⟩⟩,⟨⟨⟨Z141,Z2909,Z141,Z141⟩,⟨Z948,Z3915,Z948,Z948⟩,Z1693,(R u62 Z2348 62)⟩,⟨⟨Z457,Z3318,Z457,Z457⟩,⟨(R u71 Z1142 71),Z3992,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1835,Z2487⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,⟨Z1349,Z4067,Z1349,Z1349⟩,(R Z2061 u102 102),Z2652⟩,⟨⟨Z791,Z3758,Z791,Z791⟩,⟨(R u93 Z1468 93),(R Z4152 u63 63),(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2228,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),(R Z2998 u126 126),(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z979,Z3931,Z979,Z979⟩,(R Z1741 u102 102),Z2411⟩,⟨⟨Z490,Z3359,Z490,Z490⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,Z1892,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,(R Z4097 u53 53),Z1380,Z1380⟩,(R (R Z2138 u41 41) u58 58),Z2674⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,(R u93 Z1561 93),Z2250,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3863,Z894,Z894⟩,(R (R Z1610 u30 30) u64 64),Z2270⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u93 Z1041 93),Z3957,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1783,Z2444⟩,⟨⟨Z532,Z3425,Z532,Z532⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4035,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u71 Z1991 71),Z2593⟩,⟨⟨(R u71 Z723 71),Z3656,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1406,Z4119,Z1406,Z1406⟩,Z2167,Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2890,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3901,Z925,Z925⟩,(R u1 Z1644 1),(R Z2323 u125 125)⟩,⟨⟨Z425,Z3298,Z425,Z425⟩,⟨(R u70 Z1099 70),(R Z3978 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1821,Z2472⟩,⟨⟨Z564,Z3495,Z564,Z564⟩,⟨(R u94 Z1307 94),Z4053,(R u94 Z1307 94),(R u94 Z1307 94)⟩,Z2023,Z2639⟩,⟨⟨Z761,Z3716,Z761,Z761⟩,⟨Z1423,(R Z4137 u45 45),Z1423,Z1423⟩,Z2211,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z164,(R u121 Z2933 121),Z164,Z164⟩,⟨Z952,Z3919,Z952,Z952⟩,Z1699,Z2362⟩,⟨⟨Z466,Z3323,Z466,Z466⟩,⟨(R u71 Z1150 71),Z3996,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1841,(R u121 Z2523 121)⟩,⟨⟨(R u93 Z612 93),Z3568,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1356,Z4071,Z1356,Z1356⟩,(R u121 Z2098 121),Z2656⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u94 (R u93 Z1509 93) 94),(R Z4157 u63 63),(R u94 (R u93 Z1509 93) 94),(R u94 (R u93 Z1509 93) 94)⟩,Z2232,Z2792⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,(R Z3937 u63 63),Z984,Z984⟩,(R Z1745 u102 102),Z2415⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨Z1190,Z4016,Z1190,Z1190⟩,(R u6 Z1915 6),Z2570⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3616,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1384,Z4102,Z1384,Z1384⟩,(R Z2143 u58 58),Z2678⟩,⟨⟨Z858,Z3823,Z858,Z858⟩,Z1565,Z2254,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z3873,Z899,Z899⟩,(R u94 Z1614 94),Z2274⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3245,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1053 u69 69),(R Z3961 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,(R Z2456 u64 64)⟩,⟨⟨Z550,Z3434,Z550,Z550⟩,⟨(R u121 (R u93 Z1261 93) 121),(R Z4039 u45 45),(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u71 Z1999 71),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1410,Z4124,Z1410,Z1410⟩,Z2188,Z2698⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3905,Z931,Z931⟩,(R u65 Z1675 65),(R Z2328 u125 125)⟩,⟨⟨Z434,Z3308,Z434,Z434⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,Z1825,Z2477⟩,⟨⟨Z570,Z3508,Z570,Z570⟩,⟨Z1330,Z4057,Z1330,Z1330⟩,Z2034,(R Z2644 u123 123)⟩,⟨⟨Z772,Z3722,Z772,Z772⟩,⟨(R u94 (R u93 Z1455 93) 94),(R Z4142 u53 53),(R u94 (R u93 Z1455 93) 94),(R u94 (R u93 Z1455 93) 94)⟩,(R Z2220 u123 123),Z2753⟩⟩,⟨⟨⟨Z190,(R u121 Z2944 121),Z190,Z190⟩,⟨Z958,Z3923,Z958,Z958⟩,Z1707,(R (R Z2381 u102 102) u126 126)⟩,⟨⟨Z473,Z3333,Z473,Z473⟩,⟨(R u71 Z1156 71),Z4000,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,(R u121 Z2531 121)⟩,⟨⟨(R u93 Z622 93),Z3574,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨(R Z1372 u123 123),(R Z4076 u63 63),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2106 121),Z2660⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u94 Z1518 94),Z4162,(R u94 Z1518 94),(R u94 Z1518 94)⟩,Z2236,(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3090,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3942,Z992,Z992⟩,Z1751,Z2420⟩,⟨⟨Z507,Z3384,Z507,Z507⟩,⟨Z1198,Z4021,Z1198,Z1198⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3620,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1388,Z4106,Z1388,Z1388⟩,Z2155,Z2682⟩,⟨⟨Z868,Z3827,Z868,Z868⟩,Z1570,Z2258,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3877,Z905,Z905⟩,Z1619,Z2306⟩,⟨⟨(R u65 Z403 65),(R (R Z3258 u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2462⟩,⟨⟨Z555,Z3441,Z555,Z555⟩,⟨(R (R (R Z1292 u25 25) u30 30) u58 58),(R Z4043 u53 53),(R (R (R Z1292 u25 25) u30 30) u58 58),(R (R (R Z1292 u25 25) u30 30) u58 58)⟩,(R u71 Z2004 71),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z745,Z3691,Z745,Z745⟩,⟨Z1415,Z4128,Z1415,Z1415⟩,(R Z2195 u59 59),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3909,Z939,Z939⟩,(R u65 Z1682 65),Z2342⟩,⟨⟨Z443,(R Z3313 u126 126),Z443,Z443⟩,⟨(R u7 Z1127 7),Z3986,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,Z2483⟩,⟨⟨Z576,Z3514,Z576,Z576⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4062 u63 63),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2045,Z2648⟩,⟨⟨Z786,Z3750,Z786,Z786⟩,⟨(R u94 (R u93 Z1460 93) 94),Z4147,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,Z2224,(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2976 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z3927,Z974,Z974⟩,Z1721,(R (R Z2406 u45 45) u63 63)⟩,⟨⟨Z480,Z3341,Z480,Z480⟩,⟨Z1170,(R Z4005 u53 53),Z1170,Z1170⟩,Z1851,Z2554⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,(R Z4093 u45 45),Z1376,Z1376⟩,Z2117,Z2664⟩,⟨⟨(R u65 Z837 65),Z3783,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1539,Z2240,(R (R Z2828 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3095,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3946,Z1001,Z1001⟩,Z1763,Z2425⟩,⟨⟨Z521,Z3390,Z521,Z521⟩,⟨Z1207,Z4025,Z1207,Z1207⟩,(R u7 Z1965 7),Z2583⟩,⟨⟨(R u7 Z695 7),Z3633,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,Z2159,Z2686⟩,⟨⟨Z876,Z3831,Z876,Z876⟩,(R u93 Z1575 93),Z2262,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2855,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3860,Z886,Z886⟩,Z1587,Z2267⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3100 u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u93 Z1035 93),Z3953,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1777,Z2435⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,⟨(R u121 (R u93 Z1249 93) 121),(R Z4031 u63 63),(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u7 Z1978 7),Z2590⟩,⟨⟨(R u71 Z717 71),Z3652,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4116,Z1403,Z1403⟩,Z2164,Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3897,Z919,Z919⟩,Z1633,Z2315⟩,⟨⟨Z417,Z3295,Z417,Z417⟩,⟨(R u70 Z1093 70),Z3972,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,Z2469⟩,⟨⟨Z561,Z3488,Z561,Z561⟩,⟨(R u94 Z1301 94),Z4050,(R u94 Z1301 94),(R u94 Z1301 94)⟩,Z2017,Z2630⟩,⟨⟨Z755,Z3712,Z755,Z755⟩,⟨Z1420,(R Z4134 u45 45),Z1420,Z1420⟩,Z2203,Z2742⟩⟩,⟨⟨⟨Z161,Z2910,Z161,Z161⟩,⟨Z949,Z3916,Z949,Z949⟩,Z1695,(R Z2351 u45 45)⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,⟨(R u71 Z1144 71),Z3993,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1836,(R u121 Z2516 121)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3563,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1350,(R Z4068 u45 45),Z1350,Z1350⟩,(R Z2063 u102 102),Z2653⟩,⟨⟨Z792,Z3759,Z792,Z792⟩,⟨(R u93 Z1471 93),(R Z4153 u53 53),(R u93 Z1471 93),(R u93 Z1471 93)⟩,Z2229,Z2780⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3052,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3932,Z981,Z981⟩,(R Z1742 u102 102),Z2412⟩,⟨⟨Z493,Z3372,Z493,Z493⟩,⟨Z1181,(R Z4013 u63 63),Z1181,Z1181⟩,Z1895,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3613,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R (R Z2140 u41 41) u58 58),Z2675⟩,⟨⟨Z852,Z3791,Z852,Z852⟩,(R u93 Z1562 93),Z2251,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3864,Z896,Z896⟩,(R (R Z1611 u30 30) u64 64),Z2271⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3104,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3958,Z1043,Z1043⟩,Z1784,Z2446⟩,⟨⟨Z533,Z3427,Z533,Z533⟩,⟨(R u121 Z1257 121),Z4036,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1993 71),Z2594⟩,⟨⟨(R u71 Z726 71),Z3658,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,Z2168,Z2695⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2891,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3902,Z926,Z926⟩,(R (R Z1661 u41 41) u49 49),(R Z2325 u125 125)⟩,⟨⟨Z427,Z3299,Z427,Z427⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3979,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1822,Z2473⟩,⟨⟨Z567,Z3498,Z567,Z567⟩,⟨(R u94 Z1312 94),(R Z4054 u45 45),(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2025,(R Z2641 u123 123)⟩,⟨⟨Z766,Z3718,Z766,Z766⟩,⟨Z1424,(R (R Z4139 u45 45) u63 63),Z1424,Z1424⟩,Z2214,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z187,(R u121 Z2934 121),Z187,Z187⟩,⟨Z954,Z3920,Z954,Z954⟩,Z1701,Z2368⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z3997 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1842,(R u121 Z2525 121)⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,⟨Z1365,(R Z4072 u53 53),Z1365,Z1365⟩,(R u121 Z2100 121),Z2657⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u94 (R u93 Z1510 93) 94),(R Z4158 u53 53),(R u94 (R u93 Z1510 93) 94),(R u94 (R u93 Z1510 93) 94)⟩,Z2233,(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3076 u58 58) u59 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,(R Z3938 u63 63),Z985,Z985⟩,Z1746,Z2416⟩,⟨⟨Z503,Z3378,Z503,Z503⟩,⟨Z1193,Z4017,Z1193,Z1193⟩,(R u6 Z1918 6),Z2573⟩,⟨⟨(R u70 Z674 70),Z3617,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4103,Z1385,Z1385⟩,Z2144,Z2679⟩,⟨⟨Z860,Z3824,Z860,Z860⟩,Z1566,Z2255,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3874,Z900,Z900⟩,(R u94 Z1615 94),Z2275⟩,⟨⟨(R u65 Z396 65),Z3246,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,(R Z3962 u45 45),Z1057,Z1057⟩,Z1795,(R Z2458 u64 64)⟩,⟨⟨Z551,Z3436,Z551,Z551⟩,⟨Z1269,Z4040,Z1269,Z1269⟩,(R u71 Z2000 71),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3683,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1411,Z4125,Z1411,Z1411⟩,(R (R Z2191 u41 41) u59 59),Z2699⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z3906,Z933,Z933⟩,(R u65 Z1676 65),Z2329⟩,⟨⟨Z437,Z3309,Z437,Z437⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,Z2480⟩,⟨⟨Z572,Z3509,Z572,Z572⟩,⟨Z1339,(R Z4058 u53 53),Z1339,Z1339⟩,Z2035,(R Z2645 u123 123)⟩,⟨⟨Z775,Z3724,Z775,Z775⟩,⟨(R u94 (R u93 Z1456 93) 94),Z4143,(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,(R Z2221 u123 123),(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R u121 Z2945 121) u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z3924,Z963,Z963⟩,Z1710,Z2382⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,Z1848,(R u121 Z2532 121)⟩,⟨⟨(R u93 Z625 93),Z3575,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨(R Z1373 u123 123),Z4090,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 Z2107 121),Z2661⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u94 Z1519 94),(R Z4164 u63 63),(R u94 Z1519 94),(R u94 Z1519 94)⟩,Z2237,Z2806⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3091,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3943,Z998,Z998⟩,Z1752,Z2421⟩,⟨⟨Z510,Z3385,Z510,Z510⟩,⟨Z1200,Z4022,Z1200,Z1200⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨Z686,Z3621,Z686,Z686⟩,⟨Z1389,Z4107,Z1389,Z1389⟩,Z2156,Z2683⟩,⟨⟨Z872,Z3828,Z872,Z872⟩,(R u93 Z1571 93),Z2259,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2880 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3878,Z907,Z907⟩,Z1620,Z2307⟩,⟨⟨(R u65 Z405 65),(R (R Z3259 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2464⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,⟨(R (R Z1293 u25 25) u58 58),Z4044,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2005,Z2621⟩,⟨⟨Z746,Z3696,Z746,Z746⟩,⟨Z1416,Z4129,Z1416,Z1416⟩,Z2197,Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3910,Z942,Z942⟩,(R u65 Z1684 65),(R u62 Z2343 62)⟩,⟨⟨Z450,(R Z3314 u126 126),Z450,Z450⟩,⟨(R u7 Z1129 7),Z3989,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1832,Z2484⟩,⟨⟨Z577,Z3515,Z577,Z577⟩,⟨(R (R Z1346 u25 25) u59 59),Z4064,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2054,Z2649⟩,⟨⟨Z787,Z3754,Z787,Z787⟩,⟨(R u94 (R u93 Z1462 93) 94),(R Z4148 u53 53),(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,Z2225,(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2980 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3928,Z975,Z975⟩,Z1722,(R (R Z2408 u45 45) u63 63)⟩,⟨⟨Z481,Z3351,Z481,Z481⟩,⟨Z1172,(R Z4006 u53 53),Z1172,Z1172⟩,Z1852,Z2560⟩,⟨⟨(R u6 Z648 6),Z3608,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4094,Z1377,Z1377⟩,Z2128,Z2665⟩,⟨⟨Z840,Z3784,Z840,Z840⟩,Z1540,Z2241,(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨Z315,Z3096,Z315,Z315⟩,⟨Z1002,Z3947,Z1002,Z1002⟩,Z1768,Z2427⟩,⟨⟨Z522,Z3405,Z522,Z522⟩,⟨Z1210,Z4026,Z1210,Z1210⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,(R Z4112 u63 63),Z1393,Z1393⟩,Z2160,Z2687⟩,⟨⟨Z878,Z3832,Z878,Z878⟩,(R u93 Z1576 93),Z2263,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2856,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3861,Z889,Z889⟩,Z1595,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3101 u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3954,Z1037,Z1037⟩,Z1778,Z2437⟩,⟨⟨Z528,Z3422,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4032,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1979,Z2591⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4117,Z1404,Z1404⟩,Z2165,Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2886,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3898,Z921,Z921⟩,Z1638,Z2317⟩,⟨⟨Z421,Z3296,Z421,Z421⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1818,Z2470⟩,⟨⟨Z562,Z3489,Z562,Z562⟩,⟨Z1303,Z4051,Z1303,Z1303⟩,Z2019,Z2632⟩,⟨⟨Z758,Z3713,Z758,Z758⟩,⟨Z1421,(R (R Z4135 u45 45) u53 53),Z1421,Z1421⟩,Z2207,Z2745⟩⟩,⟨⟨⟨Z162,Z2911,Z162,Z162⟩,⟨Z950,Z3917,Z950,Z950⟩,Z1696,Z2356⟩,⟨⟨Z460,Z3320,Z460,Z460⟩,⟨(R u71 Z1146 71),Z3994,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,(R u121 Z2519 121)⟩,⟨⟨(R u93 Z609 93),Z3564,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1353,Z4069,Z1353,Z1353⟩,(R u121 Z2093 121),Z2654⟩,⟨⟨(R u1 Z795 1),Z3760,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R u93 Z1480 93) u125 125),Z4154,(R (R u93 Z1480 93) u125 125),(R (R u93 Z1480 93) u125 125)⟩,Z2230,Z2783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3933,Z982,Z982⟩,Z1743,Z2413⟩,⟨⟨Z495,Z3373,Z495,Z495⟩,⟨Z1184,(R Z4014 u63 63),Z1184,Z1184⟩,(R (R Z1900 u69 69) u102 102),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3614,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,(R (R Z2141 u41 41) u58 58),Z2676⟩,⟨⟨Z854,Z3792,Z854,Z854⟩,(R u93 Z1563 93),Z2252,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z3866,Z897,Z897⟩,(R Z1612 u64 64),Z2272⟩,⟨⟨Z368,(R u62 (R u61 Z3166 61) 62),Z368,Z368⟩,⟨(R u93 Z1045 93),Z3959,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1786,Z2450⟩,⟨⟨Z537,Z3432,Z537,Z537⟩,⟨(R u121 Z1258 121),Z4037,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1994 71),Z2604⟩,⟨⟨(R u71 Z727 71),Z3660,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1408,(R Z4122 u63 63),Z1408,Z1408⟩,Z2169,Z2696⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2893,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3903,Z928,Z928⟩,(R u65 Z1670 65),(R Z2326 u125 125)⟩,⟨⟨Z431,Z3300,Z431,Z431⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1823,Z2474⟩,⟨⟨Z568,Z3500,Z568,Z568⟩,⟨Z1319,Z4055,Z1319,Z1319⟩,Z2028,(R Z2642 u123 123)⟩,⟨⟨Z769,Z3719,Z769,Z769⟩,⟨Z1426,Z4140,Z1426,Z1426⟩,(R Z2217 u123 123),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z188,(R u121 Z2942 121),Z188,Z188⟩,⟨Z955,(R Z3921 u45 45),Z955,Z955⟩,Z1704,(R (R Z2379 u102 102) u126 126)⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z3998 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1843,(R u121 Z2528 121)⟩,⟨⟨(R u93 Z616 93),Z3570,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨(R Z1370 u123 123),Z4073,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2102 121),Z2658⟩,⟨⟨(R u65 Z826 65),Z3764,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u94 (R u93 Z1512 93) 94),(R Z4159 u53 53),(R u94 (R u93 Z1512 93) 94),(R u94 (R u93 Z1512 93) 94)⟩,Z2234,(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3078 u58 58) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3940,Z986,Z986⟩,Z1748,Z2418⟩,⟨⟨Z504,Z3380,Z504,Z504⟩,⟨Z1194,Z4019,Z1194,Z1194⟩,(R u6 Z1920 6),Z2577⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3618,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1386,(R Z4104 u45 45),Z1386,Z1386⟩,Z2145,Z2680⟩,⟨⟨Z863,Z3825,Z863,Z863⟩,Z1567,Z2256,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2871,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3875,Z902,Z902⟩,(R u94 Z1616 94),Z2303⟩,⟨⟨(R u65 Z399 65),Z3247,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1796,(R Z2460 u64 64)⟩,⟨⟨Z552,Z3437,Z552,Z552⟩,⟨Z1283,Z4041,Z1283,Z1283⟩,(R u71 Z2002 71),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1412,Z4126,Z1412,Z1412⟩,(R (R Z2193 u41 41) u59 59),Z2727⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3907,Z935,Z935⟩,(R u65 Z1679 65),Z2340⟩,⟨⟨Z440,Z3310,Z440,Z440⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,Z2481⟩,⟨⟨Z574,Z3510,Z574,Z574⟩,⟨(R Z1343 u25 25),Z4059,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z2042,(R Z2646 u123 123)⟩,⟨⟨Z778,Z3743,Z778,Z778⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4144,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,(R Z2222 u123 123),Z2765⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2974 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3925,Z972,Z972⟩,Z1715,Z2387⟩,⟨⟨Z477,Z3337,Z477,Z477⟩,⟨Z1163,Z4003,Z1163,Z1163⟩,Z1849,Z2537⟩,⟨⟨(R Z628 u69 69),Z3577,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1374 u123 123),Z4091,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u121 Z2109 121),Z2662⟩,⟨⟨(R u65 Z834 65),Z3780,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R (R u94 Z1533 94) u126 126),(R Z4166 u63 63),(R (R u94 Z1533 94) u126 126),(R (R u94 Z1533 94) u126 126)⟩,Z2238,Z2812⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3092,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3944,Z999,Z999⟩,Z1754,Z2422⟩,⟨⟨Z516,Z3386,Z516,Z516⟩,⟨Z1202,(R Z4023 u45 45),Z1202,Z1202⟩,(R u6 Z1925 6),Z2581⟩,⟨⟨(R u7 Z691 7),Z3629,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1390,(R Z4108 u53 53),Z1390,Z1390⟩,Z2157,Z2684⟩,⟨⟨Z873,Z3829,Z873,Z873⟩,(R u93 Z1572 93),Z2260,Z2845⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2881 u64 64),Z35,Z35⟩,⟨Z911,Z3879,Z911,Z911⟩,Z1623,Z2309⟩,⟨⟨(R u65 Z408 65),(R (R Z3260 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),(R Z3969 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2466⟩,⟨⟨Z557,Z3470,Z557,Z557⟩,⟨(R (R (R Z1294 u25 25) u30 30) u58 58),Z4045,(R (R (R Z1294 u25 25) u30 30) u58 58),(R (R (R Z1294 u25 25) u30 30) u58 58)⟩,Z2011,Z2623⟩,⟨⟨Z749,Z3707,Z749,Z749⟩,⟨Z1417,(R Z4131 u63 63),Z1417,Z1417⟩,Z2198,Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3913,Z945,Z945⟩,(R u65 Z1685 65),(R u62 Z2345 62)⟩,⟨⟨Z451,(R Z3316 u126 126),Z451,Z451⟩,⟨(R u7 Z1130 7),Z3990,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2485⟩,⟨⟨Z578,Z3545,Z578,Z578⟩,⟨(R Z1347 u59 59),Z4065,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2059 u102 102),Z2650⟩,⟨⟨Z789,Z3756,Z789,Z789⟩,⟨(R u93 Z1465 93),Z4149,(R u93 Z1465 93),(R u93 Z1465 93)⟩,Z2226,(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2981 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z976,(R Z3929 u53 53),Z976,Z976⟩,Z1727,Z2409⟩,⟨⟨Z484,Z3352,Z484,Z484⟩,⟨Z1174,Z4007,Z1174,Z1174⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3609,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,Z2132,Z2666⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,(R (R Z1558 u29 29) u63 63),Z2242,(R (R Z2832 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3097,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3948,Z1003,Z1003⟩,Z1773,Z2430⟩,⟨⟨Z524,Z3410,Z524,Z524⟩,⟨Z1212,(R Z4027 u53 53),Z1212,Z1212⟩,(R u7 Z1968 7),Z2587⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4113,Z1394,Z1394⟩,Z2161,Z2688⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,Z1578,Z2264,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2857,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3862,Z892,Z892⟩,(R (R Z1609 u30 30) u64 64),Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3102 u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u93 Z1039 93),Z3956,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1780,Z2439⟩,⟨⟨Z529,Z3424,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4033,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),Z2592⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1405,(R Z4118 u53 53),Z1405,Z1405⟩,Z2166,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2887,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z923,Z3900,Z923,Z923⟩,Z1640,Z2320⟩,⟨⟨Z424,Z3297,Z424,Z424⟩,⟨(R u94 (R u70 Z1097 70) 94),(R Z3977 u63 63),(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1820,Z2471⟩,⟨⟨Z563,Z3491,Z563,Z563⟩,⟨(R u94 Z1306 94),Z4052,(R u94 Z1306 94),(R u94 Z1306 94)⟩,Z2022,Z2633⟩,⟨⟨Z760,Z3715,Z760,Z760⟩,⟨Z1422,(R Z4136 u45 45),Z1422,Z1422⟩,Z2209,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z163,(R u121 Z2932 121),Z163,Z163⟩,⟨Z951,Z3918,Z951,Z951⟩,Z1698,Z2359⟩,⟨⟨Z463,Z3321,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3995,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1839,(R u121 Z2522 121)⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,⟨Z1354,Z4070,Z1354,Z1354⟩,(R u121 Z2096 121),Z2655⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3761,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R u94 (R u93 Z1508 93) 94),Z4155,(R u94 (R u93 Z1508 93) 94),(R u94 (R u93 Z1508 93) 94)⟩,Z2231,Z2786⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3934,Z983,Z983⟩,(R Z1744 u102 102),Z2414⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,⟨Z1186,Z4015,Z1186,Z1186⟩,(R (R Z1901 u69 69) u102 102),Z2568⟩,⟨⟨(R u70 Z670 70),Z3615,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,(R Z4101 u63 63),Z1383,Z1383⟩,(R (R Z2142 u41 41) u58 58),Z2677⟩,⟨⟨Z856,Z3817,Z856,Z856⟩,(R u93 Z1564 93),Z2253,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3868,Z898,Z898⟩,(R (R Z1613 u30 30) u64 64),Z2273⟩,⟨⟨(R u1 Z370 1),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1048 93),Z3960,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1789,Z2453⟩,⟨⟨Z540,Z3433,Z540,Z540⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4038,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u71 Z1997 71),Z2613⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1409,(R Z4123 u45 45),Z1409,Z1409⟩,Z2170,Z2697⟩⟩,⟨⟨⟨Z88,Z2896,Z88,Z88⟩,⟨Z929,Z3904,Z929,Z929⟩,(R u65 Z1673 65),(R Z2327 u125 125)⟩,⟨⟨Z433,Z3307,Z433,Z433⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3981,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1824,Z2475⟩,⟨⟨Z569,Z3501,Z569,Z569⟩,⟨Z1322,Z4056,Z1322,Z1322⟩,Z2033,Z2643⟩,⟨⟨Z771,Z3721,Z771,Z771⟩,⟨Z1427,Z4141,Z1427,Z1427⟩,(R Z2219 u123 123),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z189,(R u121 Z2943 121),Z189,Z189⟩,⟨Z957,(R Z3922 u45 45),Z957,Z957⟩,Z1705,(R (R Z2380 u102 102) u126 126)⟩,⟨⟨Z472,Z3331,Z472,Z472⟩,⟨(R u71 Z1155 71),Z3999,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,(R u121 Z2529 121)⟩,⟨⟨Z619,Z3572,Z619,Z619⟩,⟨(R Z1371 u123 123),Z4074,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 Z2104 121),Z2659⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u94 (R u93 Z1513 93) 94),(R (R Z4161 u53 53) u63 63),(R u94 (R u93 Z1513 93) 94),(R u94 (R u93 Z1513 93) 94)⟩,Z2235,(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3089,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3941,Z987,Z987⟩,Z1749,Z2419⟩,⟨⟨Z506,Z3382,Z506,Z506⟩,⟨Z1196,Z4020,Z1196,Z1196⟩,(R u6 Z1921 6),Z2578⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4105,Z1387,Z1387⟩,Z2154,Z2681⟩,⟨⟨Z866,Z3826,Z866,Z866⟩,Z1569,Z2257,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2872,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3876,Z903,Z903⟩,(R u94 Z1617 94),Z2304⟩,⟨⟨(R u65 Z402 65),Z3257,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,(R Z2461 u64 64)⟩,⟨⟨Z553,Z3439,Z553,Z553⟩,⟨(R (R (R Z1291 u25 25) u30 30) u58 58),Z4042,(R (R (R Z1291 u25 25) u30 30) u58 58),(R (R (R Z1291 u25 25) u30 30) u58 58)⟩,(R u71 Z2003 71),(R Z2619 u59 59)⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨Z1414,(R Z4127 u53 53),Z1414,Z1414⟩,(R (R Z2194 u41 41) u59 59),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3908,Z937,Z937⟩,(R u65 Z1681 65),(R u62 Z2341 62)⟩,⟨⟨Z442,(R Z3312 u126 126),Z442,Z442⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,Z2482⟩,⟨⟨Z575,Z3512,Z575,Z575⟩,⟨(R (R Z1344 u25 25) u59 59),Z4060,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2043,Z2647⟩,⟨⟨Z784,Z3746,Z784,Z784⟩,⟨(R u94 (R u93 Z1459 93) 94),(R Z4146 u63 63),(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,Z2223,Z2766⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2975 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3926,Z973,Z973⟩,Z1716,Z2389⟩,⟨⟨Z478,Z3339,Z478,Z478⟩,⟨Z1168,Z4004,Z1168,Z1168⟩,Z1850,Z2541⟩,⟨⟨Z633,Z3578,Z633,Z633⟩,⟨Z1375,Z4092,Z1375,Z1375⟩,Z2112,Z2663⟩,⟨⟨(R u65 Z835 65),Z3782,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2239,Z2813⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3094,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3945,Z1000,Z1000⟩,Z1760,Z2424⟩,⟨⟨Z519,Z3388,Z519,Z519⟩,⟨Z1204,Z4024,Z1204,Z1204⟩,Z1958,Z2582⟩,⟨⟨(R u7 Z694 7),Z3632,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,Z2158,Z2685⟩,⟨⟨Z875,Z3830,Z875,Z875⟩,(R u93 Z1573 93),Z2261,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3881,Z913,Z913⟩,(R u94 Z1626 94),Z2311⟩,⟨⟨(R u65 Z409 65),(R Z3262 u123 123),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),(R Z3970 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,Z2467⟩,⟨⟨Z559,Z3472,Z559,Z559⟩,⟨(R (R Z1295 u30 30) u58 58),(R Z4047 u63 63),(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2013,Z2626⟩,⟨⟨Z751,Z3708,Z751,Z751⟩,⟨Z1418,(R Z4132 u45 45),Z1418,Z1418⟩,Z2200,Z2738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3914,Z947,Z947⟩,Z1687,(R u62 Z2346 62)⟩,⟨⟨Z454,Z3317,Z454,Z454⟩,⟨(R u71 Z1139 71),Z3991,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1834,Z2486⟩,⟨⟨Z579,Z3546,Z579,Z579⟩,⟨(R (R Z1348 u25 25) u59 59),Z4066,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z2060 u102 102),Z2651⟩,⟨⟨Z790,Z3757,Z790,Z790⟩,⟨(R u93 Z1466 93),Z4150,(R u93 Z1466 93),(R u93 Z1466 93)⟩,Z2227,(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2982 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,(R Z3930 u53 53),Z977,Z977⟩,Z1733,Z2410⟩,⟨⟨Z486,Z3353,Z486,Z486⟩,⟨Z1176,Z4008,Z1176,Z1176⟩,Z1889,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4096,Z1379,Z1379⟩,Z2135,Z2667⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,(R (R Z1560 u29 29) u63 63),Z2243,Z2833⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3098,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u93 Z1032 93),Z3949,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1774,Z2433⟩,⟨⟨Z525,Z3412,Z525,Z525⟩,⟨Z1213,Z4028,Z1213,Z1213⟩,(R u7 Z1976 7),Z2588⟩,⟨⟨(R u7 Z706 7),Z3642,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,(R Z4114 u45 45),Z1395,Z1395⟩,Z2162,Z2689⟩,⟨⟨Z882,Z3858,Z882,Z882⟩,Z1579,Z2265,Z2853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
