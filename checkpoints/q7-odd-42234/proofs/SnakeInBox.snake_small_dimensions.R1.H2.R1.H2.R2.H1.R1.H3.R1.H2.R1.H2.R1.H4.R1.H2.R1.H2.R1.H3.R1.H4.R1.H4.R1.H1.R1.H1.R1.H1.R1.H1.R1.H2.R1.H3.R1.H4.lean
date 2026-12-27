import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162391) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 126457663258823) (lf 130307766132901)) (node (node (lf 83417800140907063963435012) (lf 3375433) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 16644784248) (lf 1532083) (lf 1532083)) (lf 16040714439) (lf 132506789388489)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 66526963769431) (lf 132507192058063)) (node (node (lf 10773132750418941878276) (lf 1786001) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 864796144030826654) (lf 16980287645) (lf 1153058410315186392))) (node (node (node (lf 92369178460297) (lf 3162407) (lf 92369178460297) (lf 92369178460297)) (node (lf 8707709976289488486564) (lf 15436562534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 128108608643271)) (node (node (lf 47832446984211) (lf 3408215) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638441930775) (lf 16913317990) (lf 34638441930775) (lf 34638441930775)) (lf 132506252353737) (lf 130307900334251)) (node (node (lf 10805829787) (lf 13422362629) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 119311441764553) (lf 13577312605488510992432)) (node (node (lf 56628540203047) (lf 98966247473176) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744817) (lf 123710025195735) (lf 141304224751841))) (node (node (node (lf 112161730035856) (lf 3424565) (lf 112161730035856) (lf 112161730035856)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 48932092846103) (lf 3424613) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558581) (lf 14564368533) (lf 139104396091627)) (node (node (lf 53330676293661) (lf 1523719) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 123709622395033) (lf 8892402629997261095088)) (node (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 1585320401457250336) (lf 3219847))) (node (node (node (lf 663569) (lf 3375425) (lf 663569) (lf 663569)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 1941709) (lf 66528037642313)) (node (node (lf 101715094446217) (lf 3408241) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 122609976631447) (lf 9298240007368016167084)) (node (node (lf 8265006124671490523280) (lf 11275477032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362592311) (lf 999919527894007962) (lf 16577650871)) (node (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 9445746397715736690848) (lf 3195149)))) (node (node (node (node (lf 303109) (lf 3375385) (lf 303109) (lf 303109)) (node (lf 7315234853) (lf 126456051843126) (lf 7315234853) (lf 7315234853)) (lf 48933703852101) (lf 1062977070778040484)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476628) (lf 15705309280) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 62128917192783) (lf 128108474212521)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 66526426882073) (lf 1080995317913796814)) (node (node (lf 12148121765) (lf 15302008932) (lf 12148121765) (lf 12148121765)) (lf 35738356260897) (lf 1135030266031079580) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3375401) (lf 368657) (lf 368657)) (node (lf 7449485359) (lf 2064570) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 135805324288199)) (node (node (lf 84023517546408279781031942) (lf 3539287) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973103861782) (lf 136355548954736) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855446076609772716176) (lf 131407411765419)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 136904298930391) (lf 132507192107241)) (node (node (lf 11745435815) (lf 109961363914776) (lf 11745435815) (lf 11745435815)) (lf 141300197728441) (lf 123710025162911) (lf 141304224555201))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 5436448837) (lf 66528037642343)) (node (node (lf 84628054252196339615170568) (lf 3359079) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558569) (lf 52232775720983) (lf 130307900350669)) (node (node (lf 123705863954589) (lf 14362001415) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 8265118743802991411352) (lf 2023651)) (node (node (lf 89464347826474012186542088) (lf 116559507521576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042021443) (lf 15101321377) (lf 3350935))) (node (node (node (lf 1712273) (lf 3506497) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 123159664394326) (lf 132504104607917) (lf 132504104607917)) (lf 7449747535) (lf 108807751488355205353373736)) (node (node (lf 7969822190145161576596) (lf 3506545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 9076798002144061571270) (lf 9298240007367613317292)) (node (node (lf 1859749) (lf 12215001142) (lf 1859749) (lf 1859749)) (lf 4228309023) (lf 15101288605) (lf 206716307046456)) (node (node (lf 8560118009301034107016) (lf 14631206964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 15772475619) (lf 3326221)))) (node (node (node (node (lf 319495) (lf 3490073) (lf 319495) (lf 319495)) (node (lf 12684992683) (lf 16912924726) (lf 12684992683) (lf 12684992683)) (lf 99135754527523827993837576) (lf 1892455)) (node (node (lf 116560313417877) (lf 3342673) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 101553901283135817486237712) (lf 136904835670185)) (node (node (lf 1548445) (lf 139269) (lf 1548445) (lf 1548445)) (lf 7084382990303170461848) (lf 66526426865737) (lf 1076488969238724782)) (node (node (lf 125905692598437) (lf 1917073) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568176) (lf 53332690001999) (lf 16980484285))) (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 11879702699) (lf 14631305280) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 135805726941351)) (node (node (lf 118209782210711) (lf 3408225) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 119861130461395) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 16107044869) (lf 14966579351) (lf 14966579351)) (lf 1423172670715166748) (lf 136903762043033) (lf 141303419363561)) (node (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 141300197630113) (lf 1008928926708973726) (lf 141303419248833))) (node (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 136352864600136) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 84122774184073) (lf 3506535) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136297) (lf 1540282755513507862) (lf 139104396091621)) (node (node (lf 106113677893785) (lf 15435874311) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971885) (lf 14967070931) (lf 1859763)) (node (node (lf 128104447402121) (lf 125355600674856) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 15101272273) (lf 3514795))) (node (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 131955757547606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448523) (lf 128108608659625)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 9076798002144061472918) (lf 7584211023)) (node (node (lf 1466539) (lf 12886089792) (lf 1466539) (lf 1466539)) (lf 106115691405471) (lf 16980336845) (lf 141303956300009)) (node (node (lf 12550774955) (lf 15704948788) (lf 12550774955) (lf 12550774955)) (lf 98530627489893313900199942) (lf 59930162274341) (lf 3260687)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3244321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906250925) (lf 14362820694) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 1612349146718330918)) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (node (lf 846776247694688404) (lf 16913301604) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506252353743) (lf 9150634525732254580904)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 105016045559987) (lf 53332287234073) (lf 62129856716849)) (node (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 6510338079) (lf 778303))) (node (node (node (lf 1679505) (lf 3244337) (lf 1679505) (lf 1679505)) (node (lf 11745452199) (lf 15705047104) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 9076843046387410583718)) (node (node (lf 117659959279767) (lf 3514795) (lf 117659959279767) (lf 117659959279767)) (lf 9076626847213796245654) (lf 186922882998292) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187741) (lf 136903762026697) (lf 141303419347153)) (node (node (lf 15503646887) (lf 131951596797976) (lf 15503646887) (lf 15503646887)) (lf 9445602264933595480224) (lf 1843297) (lf 1157561459784024256))) (node (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1712333) (lf 62129454227497)) (node (node (lf 101715094462601) (lf 3342701) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 119311441748167) (lf 139104396091565)) (node (node (lf 7084274890716363292816) (lf 2064391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 14698569883) (lf 16712130775)) (node (node (lf 128104447385737) (lf 136350717116456) (lf 128104447385737) (lf 128104447385737)) (lf 125908377215173) (lf 15101206689) (lf 3211529))) (node (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 15302606948) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 136904835915977)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 48934106603593) (lf 13503521126143398363182)) (node (node (lf 29140078370853) (lf 14228267092) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 15101239453) (lf 141303956185305)) (node (node (lf 15772016811) (lf 12483739702) (lf 15772016811) (lf 15772016811)) (lf 127007486189767) (lf 13134568226422339960868) (lf 3178773))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3211543) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 4094042157) (lf 14631223350) (lf 4094042157) (lf 4094042157)) (lf 126458200178887) (lf 128108474179749)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 2064602) (lf 1482805) (lf 1482805)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 53332287348761) (lf 132507192058031)) (node (node (lf 11611218085) (lf 15033171985) (lf 11611218085) (lf 11611218085)) (lf 860289795624386718) (lf 1135030266031145164) (lf 1153058410315186360))) (node (node (node (lf 109961364504713) (lf 3211559) (lf 109961364504713) (lf 109961364504713)) (node (lf 1433647) (lf 1917114) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 135805726957799)) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 16108044400) (lf 31339772698647) (lf 31339772698647)) (lf 8265082710607389065360) (lf 130307900137643)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 136903762043093) (lf 111225344864161882050265136)) (node (node (lf 10846928735012546469894) (lf 100065759117336) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 141300197744801) (lf 123710025195727) (lf 141304224751809))) (node (node (node (lf 253969) (lf 3473717) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 66527500755045)) (node (node (lf 18143619751945) (lf 3457381) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813353) (lf 14295802005) (lf 132507057873101)) (node (node (lf 53330676293657) (lf 12885426183) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021037) (lf 136904298930329) (lf 9445818464107209818288)) (node (node (lf 22542605918217) (lf 12483625000) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 12986944728738332016672) (lf 3227907))) (node (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 136353669906516) (lf 132504104607919) (lf 132504104607919)) (lf 1695823) (lf 66528037642281)) (node (node (lf 101715631349897) (lf 3441009) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023593) (lf 118211661586583) (lf 8855504637150434525356)) (node (node (lf 1368229) (lf 12080021521) (lf 1368229) (lf 1368229)) (lf 4362592303) (lf 15101288661) (lf 1117028512710705334)) (node (node (lf 8560081976655523119240) (lf 109963242962996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 15504023779) (lf 3244301)))) (node (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 15704965174) (lf 7315365933) (lf 7315365933)) (lf 99135754527527676485877828) (lf 1044961022799544484)) (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 131956428636256) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 53331750395977) (lf 136905372803273)) (node (node (lf 1319069) (lf 3506559) (lf 1319069) (lf 1319069)) (lf 136902151184553) (lf 53332287332425) (lf 1080995317913796782)) (node (node (lf 15369347237) (lf 15435874321) (lf 15369347237) (lf 15369347237)) (lf 35738356162593) (lf 1135026967093543068) (lf 17249050861))) (node (node (node (lf 630801) (lf 3408169) (lf 630801) (lf 630801)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396146674501730326) (lf 16913399920) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14430150867) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 15301640197) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 123709622509721) (lf 141303419363565)) (node (node (lf 12282306727) (lf 116558433779736) (lf 12282306727) (lf 12282306727)) (lf 106115557105825) (lf 122610245099727) (lf 141303956250849))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 62129454243913)) (node (node (lf 84628054252200188107210760) (lf 3408231) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 48934106488855) (lf 130307900350637)) (node (node (lf 106113677910169) (lf 1785863) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 9150593986187843240088) (lf 2023635)) (node (node (lf 89464347826477860678582280) (lf 117659019165736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412161093) (lf 123710025179345) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 125358687682646) (lf 132504104607913) (lf 132504104607913)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 8191327264458147414166) (lf 1957999)) (node (node (lf 1400999) (lf 1523729) (lf 1400999) (lf 1400999)) (lf 11732417495893667069982) (lf 14698586317) (lf 206716306915384)) (node (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (lf 56630687899719) (lf 1892579) (lf 3162383)))) (node (node (node (node (lf 581639) (lf 3522841) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 12886425664) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877768) (lf 57731273252903)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 15705342052) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912858317001) (lf 9150666052579048063176)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433594024) (lf 48933972287513) (lf 1974385)) (node (node (lf 125906229469349) (lf 16107044881) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568160) (lf 6510338135) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 9076870068535266394310)) (node (node (lf 100066162573463) (lf 3440993) (lf 100066162573463) (lf 100066162573463)) (lf 7010591510958326464662) (lf 1744981) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 1423171020843745308) (lf 123709622493385) (lf 132507192074417)) (node (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 7121298999747529801888) (lf 1008928926708908190) (lf 1157563659344281824))) (node (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 16913072200) (lf 62126769446957) (lf 62126769446957)) (lf 1679563) (lf 57731273269289)) (node (node (lf 119307280507029) (lf 3539303) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 1540279456911376406) (lf 132507057823949)) (node (node (lf 123705863938201) (lf 1916935) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971869) (lf 14967070923) (lf 1728691)) (node (node (lf 101716705222821) (lf 126455112319016) (lf 101716705222821) (lf 101716705222821)) (lf 97926681079912863791333380) (lf 17248821465) (lf 3547567))) (node (node (node (lf 46730922074131) (lf 3260741) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497287824) (lf 136353804124246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027448519) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 9076798001593970114710) (lf 7584210991)) (node (node (lf 1859755) (lf 13422362641) (lf 1859755) (lf 1859755)) (lf 106115691372719) (lf 16980336797) (lf 141303956299993)) (node (node (lf 15772000427) (lf 131953475846196) (lf 15772000427) (lf 15772000427)) (lf 98531217785703672605851654) (lf 1603340847951945796) (lf 3293455)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 1786042) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 1612345848116068390)) (node (node (lf 47832447000599) (lf 3490133) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 15705358438) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085556937) (lf 9150666052579047833768)) (node (node (lf 4228112407) (lf 12214255621) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 66526963769369) (lf 62129722499121)) (node (node (lf 30239724216359) (lf 2064401) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744829) (lf 6376054863) (lf 7449862207))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 9076870068535266164902)) (node (node (lf 1253401) (lf 3539297) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 1531272257522401300) (lf 1639371844329504812)) (node (node (lf 53330676293663) (lf 11274616839) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 119311307448473) (lf 141303419117745)) (node (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933327044768) (lf 53332689952801) (lf 3162371))) (node (node (node (lf 139273) (lf 3211583) (lf 139273) (lf 139273)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 66527500738633)) (node (node (lf 119307280507017) (lf 3285391) (lf 119307280507017) (lf 119307280507017)) (lf 31339638497305) (lf 119311441649815) (lf 139104127590605)) (node (node (lf 8264866511433774596240) (lf 10200743953) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 14698504347) (lf 16712130743)) (node (node (lf 101716705222793) (lf 16912810024) (lf 101716705222793) (lf 101716705222793)) (lf 116561924391109) (lf 17248821409) (lf 3227913))) (node (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 15436824678) (lf 1482931) (lf 1482931)) (lf 14966972619) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 66526426882133) (lf 132507192090855)) (node (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 864796144299327662) (lf 16980385997) (lf 141303956185273)) (node (node (lf 129205167055019) (lf 105565330604086) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 130307766132963) (lf 3195157))))) (node (node (node (node (node (lf 73733) (lf 3227927) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 123157516910646) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 130307497435301)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 125359358771296) (lf 31339638464533) (lf 31339638464533)) (lf 8781650092566125297862) (lf 136904835899593)) (node (node (lf 1286299) (lf 3408255) (lf 1286299) (lf 1286299)) (lf 136901614280873) (lf 66526426882121) (lf 131407411994831)) (node (node (lf 12148088997) (lf 15033573472) (lf 12148088997) (lf 12148088997)) (lf 1581121) (lf 1008926177527169180) (lf 1153058410315055288))) (node (node (node (lf 109962438246537) (lf 3227943) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288719399) (lf 16107651184) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 131407277777095)) (node (node (lf 84022336846697872777953286) (lf 3473751) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 16644915320) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 131407411962059)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 119311441764505) (lf 13577312605488242360368)) (node (node (lf 10847144907794660253702) (lf 12483493912) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 106115557171377) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 385041) (lf 3506485) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 14631370824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128656686547147) (lf 57731273498697)) (node (node (lf 84626873552489231146975240) (lf 3506533) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772813337) (lf 972894631594852500) (lf 132507057873069)) (node (node (lf 87045020344130017658339344) (lf 13422362631) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021021) (lf 136903761928345) (lf 9445818464106941382832)) (node (node (lf 89464347826477860678582308) (lf 105564391079976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412128323) (lf 1585320401054597152) (lf 3260675))) (node (node (node (lf 1319057) (lf 3440961) (lf 1319057) (lf 1319057)) (node (lf 106114751766697) (lf 16913170516) (lf 106114751766697) (lf 106114751766697)) (lf 5436465223) (lf 62129453998121)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 122609976533143) (lf 9298240007368015970476)) (node (node (lf 1400997) (lf 12080783412) (lf 1400997) (lf 1400997)) (lf 4362592287) (lf 15101288653) (lf 2039929)) (node (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 15772459235) (lf 3260685)))) (node (node (node (node (lf 73735) (lf 3424537) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 99135164195684672269221896) (lf 1062975421309026468)) (node (node (lf 98966516727957) (lf 3178833) (lf 98966516727957) (lf 98966516727957)) (node (lf 1387141674136010772) (lf 136354475212896) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62128917192781) (lf 136905372803241)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 66526963769429) (lf 1080995317913600174)) (node (node (lf 15369412773) (lf 15436226662) (lf 15369412773) (lf 15369412773)) (lf 35738221944865) (lf 1135030265628426396) (lf 141304224653501))) (node (node (node (lf 368645) (lf 3424553) (lf 368645) (lf 368645)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 118208171548823) (lf 3342687) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835849238) (lf 16913465464) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14698586323) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 136903762043081) (lf 132507192107217)) (node (node (lf 15503532199) (lf 117657945423896) (lf 15503532199) (lf 15503532199)) (lf 141300197728433) (lf 122610245099679) (lf 141303956250817))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 15705112648) (lf 62126769446959) (lf 62126769446959)) (lf 7315497029) (lf 62129454243881)) (node (node (lf 84628054252200188107194376) (lf 3424615) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023607) (lf 52232641372183) (lf 139104127639757)) (node (node (lf 123705863954585) (lf 15033171975) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472877) (lf 9150593986187843141784) (lf 2023603)) (node (node (lf 89464347826477860678565896) (lf 14631108648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 123710025113761) (lf 3449251))) (node (node (node (lf 1234000593027235859) (lf 3547567) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7084346957107568115856) (lf 126458199326806) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 3375481) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 9076798002144061571222) (lf 7584211047)) (node (node (lf 1466535) (lf 1523857) (lf 1466535) (lf 1466535)) (lf 106115691405495) (lf 16980336853) (lf 1693419987324829752)) (node (node (lf 102816082665643) (lf 125356405981236) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 1925347) (lf 3211535)))) (node (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 13423296584) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485861384) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3391829) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163571348) (lf 131956697071716) (lf 846777897163571348) (lf 846777897163571348)) (lf 123709085573321) (lf 9150666052579048063144)) (node (node (lf 4228128799) (lf 10200743941) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594008) (lf 66526426865689) (lf 62129856946257)) (node (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238511067168) (lf 53332690001951) (lf 909407))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 9076870068535266394278)) (node (node (lf 117658348617879) (lf 3473761) (lf 117658348617879) (lf 117658348617879)) (lf 9076653869361651925158) (lf 48933972254741) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 2064389) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 136904298930389) (lf 141303419347177)) (node (node (lf 12282355879) (lf 126454038577176) (lf 12282355879) (lf 12282355879)) (lf 9445602264933595545776) (lf 1008928926440472734) (lf 1157563659344150720))) (node (node (node (lf 1695919) (lf 3178813) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 117661971955796) (lf 62126769446953) (lf 62126769446953)) (lf 15906480331) (lf 66528037642341)) (node (node (lf 88520954929289) (lf 3309929) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542185) (lf 12617996333166656798742) (lf 132507057823917)) (node (node (lf 123708011454621) (lf 16107044871) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 14967070875) (lf 135255098540210)) (node (node (lf 128104984289445) (lf 15704850472) (lf 128104984289445) (lf 128104984289445)) (lf 117111747322053) (lf 15101272225) (lf 3383707))) (node (node (node (lf 46731190509587) (lf 3342661) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855301943827363070096) (lf 16913186902) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14966989007) (lf 132506789404873)) (node (node (lf 102265185861787) (lf 3473785) (lf 102265185861787) (lf 102265185861787)) (lf 136902151184567) (lf 1777753) (lf 7449927759)) (node (node (lf 1017911383730471076) (lf 13422960712) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 106115691372703) (lf 15101239501) (lf 141303956299961)) (node (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 98531217821735768159698950) (lf 1603340847951945764) (lf 3326223)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218149) (lf 15033909344) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 13208364209916567142438)) (node (node (lf 30238650327059) (lf 3539285) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 132505178579145) (lf 9150666052578913616040)) (node (node (lf 6375596055) (lf 1523717) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 66526426767385) (lf 62129454063665)) (node (node (lf 56628003282983) (lf 2064529) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 6376054815) (lf 210014103650366))) (node (node (node (lf 1679517) (lf 3375413) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 9076870067985174806694)) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 1531272257522401300) (lf 1639370194458083372)) (node (node (lf 35736342732825) (lf 12080021511) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665325) (lf 136903762026649) (lf 9445818464107210014928)) (node (node (lf 1035927981531660455) (lf 16912678936) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9445602263833815416992) (lf 1585320401457315920) (lf 3187075))) (node (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 1679557) (lf 66527500738601)) (node (node (lf 119309428007063) (lf 3342703) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 135804250415255) (lf 139104127590573)) (node (node (lf 8265006124671624773776) (lf 10201735192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 122610245066907) (lf 16577781975)) (node (node (lf 128105521225897) (lf 100067638165556) (lf 128105521225897) (lf 128105521225897)) (lf 125358017413317) (lf 123709622460577) (lf 3293449))) (node (node (node (lf 46732801155093) (lf 3260743) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 1917146) (lf 12550856883) (lf 12550856883)) (lf 16040714443) (lf 128108608430249)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 48934106603545) (lf 132507192090831)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299327646) (lf 16980385949) (lf 141303956054201)) (node (node (lf 15772115115) (lf 109963377180726) (lf 15772115115) (lf 15772115115)) (lf 127008023109831) (lf 128108474425541) (lf 3227925))))) (node (node (node (node (node (lf 172037) (lf 3277079) (lf 172037) (lf 172037)) (node (lf 4094009381) (lf 125356540198966) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 1062977070778040516)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674337476644) (lf 126458870415456) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1712209) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 48934106505241) (lf 131407411994799)) (node (node (lf 15369314469) (lf 15301640209) (lf 15369314469) (lf 15369314469)) (lf 35738356260913) (lf 1135030266031145116) (lf 1121531562716496056))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 4228259887) (lf 16644522104) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 131407277777063)) (node (node (lf 84023517438318590189256710) (lf 3490135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396149973103861798) (lf 2064618) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8855446076609906966672) (lf 131407411962027)) (node (node (lf 14966595743) (lf 1785861) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 123709622509769) (lf 13577312604388730732592)) (node (node (lf 10847144912193109417990) (lf 105563317338136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115557171361) (lf 123710025162959) (lf 141304224686273))) (node (node (node (lf 647185) (lf 3522869) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 57731273498665)) (node (node (lf 84628054252200188107210772) (lf 3539301) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 1761367) (lf 139104127639781)) (node (node (lf 87046200935750735069642768) (lf 14227767303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138605) (lf 9150593986187843240136) (lf 9445818463007429755056)) (node (node (lf 89464347790445215167578120) (lf 109962437656616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55530505150531) (lf 17248821471) (lf 3326211))) (node (node (node (lf 1450129) (lf 3473729) (lf 1450129) (lf 1450129)) (node (lf 132503030833321) (lf 14631485526) (lf 132503030833321) (lf 132503030833321)) (lf 6376005711) (lf 66527500509225)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 135804116066455) (lf 9298226494919463764140)) (node (node (lf 1466533) (lf 12214255633) (lf 1466533) (lf 1466533)) (lf 4228309039) (lf 16980386011) (lf 206716307046488)) (node (node (lf 8560118009301034123400) (lf 117659824472116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 1876195) (lf 3293453)))) (node (node (node (node (lf 188423) (lf 3473689) (lf 188423) (lf 188423)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 99135754491495030974873608) (lf 1062977070777794724)) (node (node (lf 116558702772373) (lf 3211601) (lf 116558702772373) (lf 116558702772373)) (node (lf 11363464596172608667668) (lf 16913268832) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192777) (lf 132506789159081)) (node (node (lf 1286293) (lf 57349) (lf 1286293) (lf 1286293)) (lf 136901614182553) (lf 53332287332377) (lf 1080995317645164718)) (node (node (lf 99517413531813) (lf 1916945) (lf 99517413531813) (lf 99517413531813)) (lf 96716463925156082222497824) (lf 1826911) (lf 17249050813))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 128107668906121) (lf 135805726941383)) (node (node (lf 118209782161559) (lf 3375457) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 14698602707) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 1916933) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 119311441666201) (lf 132507192107185)) (node (node (lf 100617059377319) (lf 14630977560) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 1008928926708973774) (lf 141303956119745))) (node (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 14027432139) (lf 66527500755017)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 1540282755513507910) (lf 139104127639725)) (node (node (lf 123708011454623) (lf 15301640199) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472861) (lf 9150593986187708924056) (lf 1859795)) (node (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 141302345490593) (lf 3482023))) (node (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 15705227350) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449862223) (lf 128108608659657)) (node (node (lf 7969822190145161560200) (lf 3408249) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 9076770979996205891734) (lf 62129856897071)) (node (node (lf 1859751) (lf 12885426193) (lf 1859751) (lf 1859751)) (lf 106115691405487) (lf 14698586269) (lf 1693419987324829752)) (node (node (lf 129204361732267) (lf 126455917625396) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 1876069) (lf 3244303)))) (node (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 14228602964) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 1612349146718330950)) (node (node (lf 47830433718291) (lf 3424597) (lf 47830433718291) (lf 47830433718291)) (node (lf 828761849185206420) (lf 136354743648356) (lf 828761849185206420) (lf 828761849185206420)) (lf 132505178595529) (lf 8855486620552901755048)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433495704) (lf 66526963769417) (lf 62129856946225)) (node (node (lf 1026919682631073957) (lf 16643981329) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208974138999439392) (lf 6510338127) (lf 909375))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 8781695141208057757862)) (node (node (lf 117659959230615) (lf 3490145) (lf 117659959230615) (lf 117659959230615)) (lf 9076653869361651925142) (lf 186922882998340) (lf 62129722662989)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 123709622493337) (lf 132507057856689)) (node (node (lf 15503581351) (lf 15704719384) (lf 15503581351) (lf 15503581351)) (lf 9445602264933595545760) (lf 1004422578034032798) (lf 1157563658807279808))) (node (node (node (lf 113261375897744) (lf 3277117) (lf 113261375897744) (lf 113261375897744)) (node (lf 91880723694654925561987088) (lf 14631469140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 101715631349911) (lf 3309933) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542169) (lf 1540282755446259734) (lf 139104396091597)) (node (node (lf 123708011454617) (lf 16643981319) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401632412) (lf 14698569931) (lf 16712130791)) (node (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 125907840344261) (lf 17248821457) (lf 3178761))) (node (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 15034171488) (lf 12282405043) (lf 12282405043)) (lf 16040730831) (lf 132506789404841)) (node (node (lf 119857371906203) (lf 3506553) (lf 119857371906203) (lf 119857371906203)) (lf 101717107875993) (lf 53332287348821) (lf 7449927727)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 16980386005) (lf 136905775456473)) (node (node (lf 12550791339) (lf 16912908340) (lf 12550791339) (lf 12550791339)) (lf 118211393167559) (lf 1603338648727093284) (lf 3522835)))) (node (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 15302344804) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 1612349146650951718)) (node (node (lf 47830836371475) (lf 3359063) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638441930791) (lf 136354877866086) (lf 34638441930791) (lf 34638441930791)) (lf 132506252353741) (lf 131407546245323)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 123709622509781) (lf 13577312605488510992464)) (node (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744825) (lf 12913153249393488019486) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3391797) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 16913006656) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 1908841)) (node (node (lf 13745439023113) (lf 3391845) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 14564368581) (lf 132507057873125)) (node (node (lf 53328528777241) (lf 12214255623) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 136904298930377) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 1585320401457315872) (lf 3195139))) (node (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 106114751783081) (lf 15705210964) (lf 106114751783081) (lf 106114751783081)) (lf 15906480325) (lf 57731139051561)) (node (node (lf 88520954912905) (lf 3375473) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 122609976631495) (lf 9298240007368016167116)) (node (node (lf 8265006124671624741008) (lf 11274616849) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 122610245001371) (lf 16577781943)) (node (node (lf 6789194545579406164104) (lf 12483723316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125358554316997) (lf 141302345375905) (lf 3178765))) (node (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 16107913328) (lf 1499315) (lf 1499315)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 53332287348809) (lf 132507192090799)) (node (node (lf 55528894341157) (lf 1785873) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299262110) (lf 16980287693) (lf 136904835801273)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 117661570236615) (lf 130307766132933) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1a617c6d7185d317615f875b0016001416b82e11232245c5aa81b30f0624b431f869112422dd662e83eb16ea234262fc6ed0c2d317631f819903661a44496892107d6186a62dc593125131665fe892298af1bb4320861898030db46004c55836618d25fcc75b001600240028b5505de06643c1863f17fe07245fc892098a71d6c0058009000a1e143c082f905ea18fc3458685122e247c498892b04aa07342fb8c51986220aa627c3fb0c652f7e3b3864317bd31365cf88ae989708fc02b4c49912e1714623c7cd11653116339878098870bbc3c24c41987a218a42ac85506612ffe00480050c7e1a445ff4c3f86021e125bcc009000e2de261ec8ff107d2e0e00480071705305e00580050c7e305c20a8c3b891e24c261cc64f0ed930de2d084ec96f32de43c24c358eb214b460c87809867220c618c8ff117d30be36c8040985b2bac4144c2b819a30a647b881191722042613c759167d30965a688ae98471a2c3c04c219092240c4304c1983322d3c60c4c1f8f9a23c260ec8f1183723cc4324c178ce61a3460b892c983324b43488c17833e245a60ac3fb033e24b2609c691174d304631f8009000a067c0e6892d04aa19cc4984c0f981e0db448e4c0f926a2474606c27d06760c8a605c68d1261302617a834b04ee2d54603c1630525301613583ba98070d041914c0184fa0ada5ffc1c9122d2ff6005800709752fee3ad800b0012001c0028b5505de1e143c185350a7e18fc4918921097622543e5882b110607245fcc411122e2fde1f58bf5836624b25f9c8f517e32c7c30c4bef8976248a5f6c75b04ee0bbc15b4beb8f9e20ba5f4c5ab088215825f3c9350ace249a5f2c6dd00812f8e33d8be186161e0a5efcb9d12552f763ac852917b71ebc3c04bd98a461e125ebc3010f052f5625584ee97a70024003828b054e2bac41e4bd184ee0ba415b4bcf801200145adcb5b03912e265c4882e972b190c5ca4bcd84d60ef25e3cbc7050d211e3e98846979716a402b4bc589762f1444a4bc985162f1e41f8bc58f9623bc3b54bc3869a01025e0c009000e1db45dfc8ef177b23fc41f828a977709dc17582b897731f4444d4bb78f461e125dac4bb1767230c473889897631e8c49a4baf8516226c5d6c8b910892eae4418ba991fe22525d3c3050f0d2e9658a8842974712ac28f84ed0b42249a5d0c8ed173f240c4804b9d83262e6e13d82929733185c5cbcb4d11d92e5600580090bee2ca43b64b938e4a2e464788b8f91e6238a5c6c3e90c2d2e2e4438b8991ce23d2488c7a11269243e48087d511da1daa0d3c911121e01240d387ef104b23ac4124b878f462e1617a878297072de43c14b818012001c1454b7f92422df61fd8b5e96b72d6c4174b7b87b210ea5bcc301051624625bbc66d0f012dd62088b738fa222225b8c6c70f252d5e3ae800b000e2d5c1fd88ef16be1f2c491889509752dbe29c878096db0fbc267846f0c2d2dae45188f3120d2da61fd863896cf1fbc5b2c8eb10f52d5e5a78b5696c70fac2084b6187c2185a5afc4ab0a4213ba5aec88716b71f3c47a876c964f2c9c41f4b51801600145a84b5986960ef25abc76f12652d5613b875b05de0ae25a9c7ab0f012d46208846508292d3e3ae83fb0cf214b431c874f09dd2d3648188c896971d343a584c5052a04445a4c45d00812d1e1e685f6968b0224183878f168709ec14a4b418222162422984610d612cfe255852309d92cf6305860908be1b540204b3b8c16182422f83da966312045984b3983fa1aca59bc1ad0cf618e259ac70100ad2cce3ab87549663090c02b4af995f22a22597c8c9120620a2596c1ed06492cae2f38754965322fc593c8ff11dd2c9605180a116392c8e15386191643213c58fc8e7119d2c760d08adb95b6000a58dc1770c192c661b8832295f307f457c4b17879217ca58ac7cf11852c4e04d82a896230f3427c84b6961f067c1534afb95f6227a586c4f509d22aba350c6a10ea92c2e3e5883f05112c262f4875495f71f544494af1800605fc5784af9930a2bec57c8751064e2a3c53b8b07868a0d0c582c57100812c061a28ae295f32bec4c28a8f14ee2c0457c8b0385020c9a57cca8f068a2be2580c6b115ff15cc5714afb930a2bec0818af9151e2b8c57b4afd8d5a1acc10f845500812bee14085ed130a0c840958afb0d5a1acc22a8a7701e211040208057043a08fc0ba4afb82562614121805708fa2bdc5478a7701e22b8a57cc985151e29dc1a1843f00812bde2f686b08fdb1fb457ac0330f831f043f047bb8f76000a579c00315e300cc3dd88fb0fbd2bbe1538aed91da2bae481884895d319542fa4ae78fd623ec4464ae59192185a571c6cf0d9a0102570c279066a0c8a56fc7510e9a2b3a56ec3fb09d12b6e02487bf11fa1fb256cc7ed00912b5e0d7805700c601944ae82f701d92b560d6863895a702bc2774ad18c921da2567c1b30c712b3632a876895971d4c0448ac9830a0a5a563c08909892b16166876a958719243b34ac18326182a55fc9ef0c9227ca55ec2d913f52aee52e864914c12ae655c8a690a2e290a55cc5010a0a291a55bcab513f60b644ee4ab5858e0b344f04ab395662a5c54f864115512ace5598a910c922a52559c6430caa2a72558ca6b0a022a12557caaf156229542808a589563143427d8a68955f298c53984f71519) (q (ReplayFast.packedGroup 6 0x1f443c0889b195507461838782834f24cc0608915001600240038bb1123e244449481a70eb61d643ab87710ee61dd448d8925125a0d842c989350f3e24c4376879d12021f5441e8893051624645a58c7b17dd069e4998bb1123e002c004800717a618fc0d38919051620fc60c8842834f24cc5d8891f17a6321c3bd8779122224a406089150126244c0058007034e322c492892109fe12ec491808901d6009460581d11911069e4998bb1123e2f4c64380c1122a024c0058007195a069c4918921168a12ea643c63f0016002444a889918331f2c3e7882b118630242fb8931125619b4343892d190e245a5a2cb451269069e0d3819918323222656c4ab180d2f4e49980c1122a002c004800717a6314448c828b108a1f4444d8787195713d429e8bee98a324cc5d8891f01822454049800b000e1e1c27a853d0a8a150c2988923124224a449284bb11261f5444f890118a2164c49784cf0f3a0f841f586eb125a32a62f4863297a724cc5d8891f018224540048007000a0c1c17d830f1232246c48b828b107a20fc3ea87cb120220ac1b08935125e2f4c3cf87a10332067c4988929125a09542f486390c6a073437586650f3a24842c983fb1249329e5d484bc994b18fc005800509ea14f42a28543124624844948c3b17f9328e3ea8ca1913e133a64fc0c1122a32762988786854718fc15182c9122e1a1c33d8c13125624b449083eb18ce2ffc30d4c9b8c7e1a146414c99804a03b40758107024a057261dc89511321f2c3e78883118630ec20a4c97833e0d845e94c5989ea14f462c4c118012001431f8c10992b23fc4154c3b981230ea649c903117932465b584ce991f23cc4514c8d9206227a605c63f0d0e304c495892118ce30c46054c8b982619e40d38917125a06640cf8c8996aa246a608cc11039131ee27a80c1122a0c1c3c38b4b124613dc63d4c87801200143268c0e96971d34489808916960a54642c21b052d31461ad836117da246a607c25503992ffe5a688bc968b1d6418385310f0a1e845a289290a16248a0d3c63f0d0a069c5ff4c098c7e19fc6414b458eb20c1c2988b450f09069e628892a818302ec0d389331812026c48d80c1057e0b7c1728919123e09dc607891d126a249c1a080f1052a15b40474c8398ce24aa42ec04906d61fc446d885c9903066430e4c7187d6185a62ec5e50ea930260d389330126249406082bf05a60b9448d891f0ec230d2060c1a7126603045fd4c07923a24bc13c8c7497f7002c0038935124e1dac47787cb112a12ec2b68922979300240038bc896ff19443338b7e97f3130c14c4be785fa2f325bfcb7f12592de600580050cc22f9a3fac279066a0a4a3e4c8ad049301243e487f4834f03040498b790136026448d875b17f224640d382bf05ae32020d3c91b17f22464603875b0012001c002828b034e20fc42287cb0fa2202c44d80cd17fa248c29a8929028609225fccc070eb60bbc49a8bf918ba32025fccb550332001c0028bfb12522fe43e7880f019a050c604891e97f320bc4438bf8980f002400380051762247c603891905ae0a2c41f87cb101603340a18c7a980f2d5413b82ef126a24741a08c0698df1e74629c3950e32170a5bac48f0b852d4631f875b00160014609867b12422dd4496438d9192240c44041a792361d6c0d38249028624a43ad8c431232002c0048007000a1e143c082f90c7e245c1c681cd10561f2c44a89350aee2fba1c6c63f0012001c1c68255051e24c4421867f0f9e24ac4618c66834f246c3ad81a70493247c17a8c34834f001400380cd101e1f3c443882f12361d6c00580090f0a1e0462982f90c7e248448b8b51082207240e6824907d6069a619c7510d592de60608093124a1d645bc82bf18de246c6388c33190330d448f4c7196f231bc48d8bb1123e0b5c1708919122e06ac5aa4b798eb22de44948529186f249c5c1c4af186d2de6638875900160024003800516f2148c2968923124212ec44a889b0f961f444058845019a0a2c0a18919123e0c045c18c7f923630d6600891c96f331c43ac8007000a31fc0668143123e2de442188450f9e1f4461a889b18b131fe00580071016203c3e587cf112a30d45f74c719762247c6388c7b922224a2638c7590016002400380050286033440587cb107e225445f828b0976246449184ab0a462cfc277847f04f61d542f585e7125a10044958c671826191c48b4c3398e214b4490852912520afc3ac800b000a0b8448b87830c7e1a3434389311256123c6338c33082931c615f87590f09312662484bc982f225447f88b097071d645c18c0b910620ac0058009000a18fc60b81c9082a245c2478c0a986b1d643c0863f095613bc1f0800b000a20bc44384111242314c5ff8c3512352f9e2478414818313d40608be701361424281850718e2246a5f3cc7b1266146c5f3892898f731ec4924c5198a2319a63ec27d18e931ee3ac891d124e24bc63cc4af18ef0a0463ac5ed0ea931ce369804090671f4c419482d91e620b260dcc1b105931c64998929124224446294c6f8eb2002c0048007057e0b3c16282cb122e246448f8bb1187e1e0c291852d0c7e1a1c4918921125631b65da8b4698d7165c3ce4c6992522e8c4914c67801600242fb4bdf92262f7c1a487670c7e190c324892b126231960c98b3c98c70f643034c618da6) (ReplayFast.packedGroup 6 0x248c39c83af124a2ff444a87cb11de1d9c65689211916173a656c1a7038e0afc39c8c0712462ff444a87cb11de1d9c644891b059a247c31f80c1122a007c65a81e9032624ac32a8cac996b0eb41358b9d195f24c432a892a9913024c6444ac18c7e192432a892d1256178c560472b8b26170a1d7c1a7180e1ce40e380c1122a024c1d7852f0a56248465589290e5632bc659cc89123532c6279813300ae16ac4934caf859a1d9c657891e8e5718fc32d86610c9e24ac498872b125932be47a87cf110e2de4656c9350f4e24c21d7c1a7180e248c39c81c7057e024c0058007075e32ac5efc4ef0e9e12ec644889512361f2c16688ef123e1d9c5ef85cf8b9e24b2655c92107c20ec44968c970b9f248431f865b1256178c0c98b3a8763193c64b43af838e0afc06089150126244c00f80ed01d6041c1d884ef09e21d4c2e78127030a05741d782928763030448a801f038e0afc0d3809312260fdc0c28c8912360b3448f83b10296077c0d48056991306ac5dd4c07838e0afc0d380c1122a024c64481c7057e069c0498c07193d2fd648d8bbb19162fd2395c5e3032618243958632980f071c15f80c1122a2b2c6034c978016001464b4ca591ce221a64fc91905b20b1c64dcc7f123d322e5b1864f19153266166891a992f1044645c8870f9e23d43b34739838e069c049891309ea1ce4491850d09f6144449489251242322c48b82d105ba0b8c48d8919123e2f441ba837300ae169c1fb84f09917069c39c89230a22248427d89250a1a24a427a81c7057e030448a80931226007c0768c590b9e05340ab84f1123e0fdc1668057123606d45dd473989ea071c15f81a7018224540498739124a14042828929124230ec00f8c89922e0b4416e82e31236246448f827717a202241cd829498770afc0d380c1122a024c07680eb02ae022448f82d912311ce627a81c7057e069c39c891705ba106c48c4739812613d425584ef09da11fc0e382bf034e030448a89130e72173c2d480e900ae022448c82d9058e247c48d837315ae0aea39cc09309ea12ac27784ed08fe071c15f81a70182245448989290a2e248400f80ed01d6041c093808902ba015c48c83a303520b1c15d891a838f069c0498009000e071c48c828b107e1f2c477876b09ea1ce4491850d09f624a461b89248e73069c0e389190012001c145883f0f9623bc3b4876b01261ce448b8b7f0cc624944988501187624a239cc1a7038e24640048007051620fc3e588ef0ed218fc3b58739124a14042828929124230ec4988ad10caa24b449583d90bc62e8e0c3860a8e73069c0e389190012001c145883f0f9623bc3b4863f0ed613d40608915012612ac5d184ef1252145c4908b7d003e24b4568864318f624c449584170e72179c3034c87834e00240038bbf18f718fc321843b07b224aa62cc0ed01d6041c0484c51834e024c004800716fe2efe5df8768838f069c0e384f517f5071e0d38bfb034e030448a8093038e249427d85010a0a248c4948921011230ec4988c5901d603a400f815718a131660d380c1122a0bfc1818c51923e0a8c48b4c3b8f4a24d20e3c1a70126071c60cc9231223143461b8928838f071c488841a96a32d445fe4c1583720ae2608c5cf01d9302e31f81a70182245417f8303123e245c1518769126223bc34087cb125622fc6334c0997621dba5e7c1a7012609dc15c81990366245c3338bce97ef06641534b63801600143278b6297a71dac5fe8bb1975223ba5a8c89b0ed21f4447b4b458b7e24a257fc21b0081106e06089150126244c04484ab01d61314277841b004924460d380c1122a024c04484ab01d613b400f85c71242145c49448c38cba1944495892d0bc60f640c6860a85470024002866304aa1da45c481cc838f069c060891505da246c18189170126002400284ab16fe13bc27687690b8e23d449487cf0a2e20bc4908c150391069e0608915122624cc0d382bf038e0a8c3a6875b1236247449a8927125e2f4c48c82c1123e0cec3b9caff0f250a8e3c18ca50f09071e0d382bf1266030448a89131762247c0e3874d0eb6246c16082c91232245c48e8935124e0d0414a8293010a063c58241c7926624444948bb1123e069c049800b001200140e3891905aa245c151863f0ef21a1c348868d1256248449885f7091e22fc3e58883082a103c27f850b07c224945ea89228547024c49981a7057e2ec448f81c712320b0448d82d5122e244449480c1122a327c492878709ea151462c89211126164c3ea891d113e09f42678bf70571071e499891112522ec448f81a7057e030448a8093122631443bc81c712421dcc49282a309fe246c5f68b5516a232623b9c0931266069c5d8891f057e31443bc81c7124218fc4888929018224540058007000a32b44918b45187612ea0e3c63f00120014609868b1936245c49888bf059209543e5891b10562d540cc81c6834f24cc06089150012001c0d387730e9a1d6c3ac875712362494496891d126a24bc5e98919051620f442188450faa1f3c3e888c91186226c62c8c0b0f1218fc6048c9b126224843768c7098170c34187891f192e245a5e9c913060e0d045a5c793052a043c57147738012001c3b98ca50eea2464145883f0f961e1441582fb061a0c3c48d891f1822245a3bac3070f091dce0058009000e074448c828b108a))) (q (ReplayFast.packedGroup 6 0x2c004800519161d9c64b892d11de23c447a84cd0f961f343e78895117e22cc4438c9b082a248c243808915822d125a8cacb052224840d383b1124a141404982cd17e92b2e0d38acb12320a4449083b1124a14145e44acb852224840d383b1124a14140e380c1122a002c004800506062b2c48f8bdf16a2248c044876d11de23d43e587cf117e221c5b18415125a121c6038ac18a6e24a45bc893104d619dc3a38bcf1581301e5ef81a70a0a002c002876f11de23c447a87cb0f9a1f3c44a88b3110e10442668b451936248a5a2c0c1122a0c0c049808901d204dc0ab8b449597030448a8303076224941488921034e2b2c48d8ac512460224282800b00121dac47787cb117e2f3c495865b0bed2f3e0c9827b052d2b2e060891506060a4449081a7076224942828bcf191624b21d8c1a701260ec427a8c3b1596327c56580c1122a0ec4292892309ea0a4449081c7034e002c0038c0712360b3448f8bdf17cf30dc3b34bdf834e030448a866117be24c41a4815117cd301e0d380c1122a0ec429284f5052232ac61d8093122609dc5dd8c07056e06bc6584acb818224541d88525124613d40058007159630de65388ee8763024c61b83b097bf244c31f865b0cc2193c4958931125a178c6324acb8ed6069a1d8c2911242069c04989290a2e30ec565891917be0b1c48d8c07076213ba5efc1a71596246449482911242145c5e481a6959724a41488921034e145c61d80930016001c565892319562f7c63d4c99821630ba63dc1a712460a44490851717a52b2e49482911242069c28b8c3b01822454049891301122b2c07484c509da042c22e8127008205740c78347053530ee0d380c1122a0afc1818ad79792246220bc26b07690a461488919034e2b5c49280c1122a30ec29d89231936226c3e888450126071c20b84f5112a1f2c4778c5b123e2e041638c7e9877071c148891915ae249420b80c1122a007c04980ed01d6041c61d809098b70b643b54c3b8182245400f82911232069c004800718f6316c61d8bbe98b731ec0d38ad7124a24a42808c5b0d1224ac6338c8796521d9a62dc2911232069c56b8925038e105c63d89290a02030448a801f012603b4656891f026e316c3b388ef11e21f2c3e688bf1166319c2e1892b090e2dea5e0cbc1034d31ee04981c70522246456b8925082e069c63d82c7123609fc39c4c7b8522246456b8c7b034e321c4924c7b8c7e030448a8093003e071c148891915ae249420b80ed034e053463d892d1932244c1fc8057036217ac0f382370c6932b60d382d9190f321c4944417834e030448a8009000e0afc145883f108a1f2c3e888ef1136321c4948c9b1246150420b8768993713ec5fe44178c7e030448a801f034e105c64cc439086e12841ec8cae882f069c0608915003e31ec496863f12260fe420b814d00ae3264498865512560f642ec843a9933128438182610e89105e0d380c1122a007c63d892d0c7e024c48980e7010e17ac64c84170942126c49880410caa060c305892a9933130c21d4c7b8c9231ec2508930990f14045e44ad78522030448a801f012614bc56b80ed01d6041c04880930182245400f852f15ae03b41488919034e244c5be8b5f095624b41fb84ed024e015c0d48c99123e097c0ef81e702ce107c15c891b058e321a64cc0c1122a024c29780ed095613b409381a716fa24b4075810712260e1416c815d0b9a321a56bc1a70522246415f8ad7124632644948093018224542978c36993314345e44c898e8e08dc39e4ad7857e00241488919034e001c0608915051620fc3e588ef0a5e024c5be8b5f095624b43b480c1122a007c0d389130c7e190c3248c7b125624c420b84c5010e061c2f38b3c8523069c0608915193213d429d892317fa22543e588ef05221d9a560c6b50bf224aa148c0c1122a326429d892315ae2494181801f038e069c489863f1912246c562891f052205440a58ac103d2079c0c9818f125601043218655125a24c40d8849d00ae1c043a242918c7e030448a8303003e069c04980e5010a2b041de829103d12b06489826b04ca24c4020865515820f5c4954c99834e2b5c49280c1122a0c0c00f809301d6022449184fb17fa22543e588ef0ece326406089150126007c18180eb0112248c076810715ae24940d389130c7e322421c84371236115c5628041123e063c13281e899332b5c49281a701822454049801f060603ac044892309f62ff444987d5113e03b41f084cf18b6247c6598ac589f62ff444a87cb11de2b1262dc15718b52b5e64c80c1122a024c00f83030a5e03ac0448923034e2b5c494850d19361f2c4778766993722545fe4c9995ae030448a8093003e0c0c29780eb011203b408389130c7e326421c843709de13c422b874f08ea129c63283de993318fc06089150126007c181852f01d603b408381a712260fec64d892d024e190c324818509da24ac498874f16792b5e0d380c1122a024c00f83030a5e03b40a68157123e32b431f86891256319c45f87cb11de2b5c64c876895af030448a852f0606024c5dd8c0715ae0fdc2774cad993610e42e684f09937244c1fb8057030a0ebe0d481e4838f069c04981c7057e0ebc48b82d105c6326a1d7c1a7038e0afc04983af193d301e3a9873983560ae21d8c3e1076224b40d985cf84fe0ae21d7c1a7180e) (q (ReplayFast.packedGroup 6 0x16fc45888b70f961f4444a886909720e5c1958cd499df0fac1e684cf15f612da676c06900c6013c01c840307be10d2675c0ed12b933a65fd876a99cf0b940a1876b19cb16fc623cc4711e1338e027804b0b6a16dc670c5671339337e0be85f699bb09540e54cdb87c210ca621c75b188533662688cd7991a23b266ac06f00fa0a544b24cd38c0e2622668c09b09a120f641e828897a72f4c3554ccf84aa1c82666c3cd096d332e1958286907b323441e4cc987c210d2663c2f90571321e32d8c87168d331618287829987164c2de4cc1990e17d261dc06700c60afc1698c3a997f2ca42fa4cbd837218f25bac1b90c7121ae0a18b748fa71f4c4354cbb86c20a9a65cc2ef04ee0a4a65bc48f0e3d32d624787269967190c3b34cb186b60ee419d896c995f0ba41de4aed95da0aa2656c08f053532ae339879f0f05327e424890310112e3e1b082a8827b2e3c4064079827a01e406347bf91fa1efa3f6c7ed0091325e2c984d095cb240c5724c9582760d7c1ca4c8b860a07a263fc07d097531ee46487d518d323b43b34c6583321862630cb2512d131462c984ce8fbf1f7c0194c3b83ce06cc4b44c3789ea15144ae8c3580fa12e260cc65b079a17ca605cc870be51ef616f876a8f771ef43dd4c0787d6133a5fdc8f7177212e25fac7cd11e21daa5f7c43512e92fa61e685f3176612da5eac4af17d12f4e3aa855716692f4622883de979f1e9c5e6857f16fd2f363c98581185d2f2e24f8c6097870bc45e0c1b303cd2dfe1a78bc296f3116c22b860696c71c0c0db863496a315ec5f287930afa2f0a59ac45308852c1623080410afa1b9a56bc45d07b52b2e22e83de905f20bc56589c70cb22922565c6650cae2742417c82f15292b164618ac18dba0a8a494c5e30c15244646186d90545230e3c9834d054520be527865f13ad0a8e2b98b0485230c240ab80ec838f024c0e3891f034e0a4448b82a305a2246c15f8c348b9315042f0453786960a5220dc3f90c650a8e15181a708362b5a151c291122e0a8c49281a709f6248c28089290a0a248429b841b123200240038bbe8a6f069c331882f1261106e0d38bfb038e247c060891505fe0a8c49281a7012613ec28089231252055c29b42a3834e0a4448b841b1242199c1518767034e0a4448b86670546030448a80930016001c00285c888370a8c1488917034e106c48c82dd16f22f0220dc1a7018224540e3891f0522245c04982ff08360b4463f441b818224540d3852f0836248c1518bd288370a8c1488917034e024c5bf841b12320b745e047cf992a20fa20dc1c7123e0a44060891505fe106a151c1a701260a8c49085110a2e31a2151c4f5038e247c1488917034e024c48982a305a20b7448d891917a20dd41b9805707ee2d7c27889230b4e143449442a389ea069c0498c1915960a4448b80c1122a024c5be892d16c6314448d891905da2b020e3c1a70522245c0e389210546249428282e317f50a8e15181a70522245c0e389210cce0b8c06089150126002c00380050ede172647788f50f961f3c44a888708220f845f784c98a4a2f52151c9130522071c0128921122e069c17180c1122a024c27a85110a2e248c49484ab09da314448c80890b92039a0e3c291122e069c0e3891905460b8c5e442a3834e132449281c712320a4448b82e30012001c27d8501124624a41518931177e20be0d389130c7e1974328892b125a178c1ec860b0c0e08745e644c9834e071c48c8291122e0b8c2648bc1105e248c04980c1122a14bc48881a6905f069c0e389190522245c1718c508993069c14889170c7e19743318651125624c449685e307f618cc37d892e838f0a4448b81a705c62fec0d38ac5124a1324148891705c6071c0608915012613ec28089231252022429b88c3029a2d441718913001200141518769126223d433a84a10f9e20bc0e682470e8a1c0c59a4b518522245c0d38093125a2d4448d82770572058c14b4ac58992069c148891705c6024c0058007158a2b044968b7d178a248a560c291122e069c3288ac0958b132406089150a5e069c148891705c6024c4898acb158224b45be83fb124613bc278850d0e9e24a42d385a90546015c4988703036e19d431a4ac18522245c0d38093001200145b18769123623d413b87cf17960ae2264c1a70522245c17184c917f5230e31f88c28993069c148891705c6030448a82ed12362b044928ac5124614044948bcf0992071c00480050546302c3b4893111da23d425087d50f9e240441781c9039a0a94123874517bf1bac3ce4bcf922618fc32e86630ca224ac498892d07b2178c3058607032a2f363698b578af20102560c1a701822454176891b0522245c1718093001200145608b790ede2d8c47a892d0f9e2d5c5e5c82f033207225bcc291122e069c0498b7f17a6248a560c0c1122a14bc0d382ed12360a4448b82e30126244c5658b63125a2df41fd892309de13c4286874f0546302c4948633158224c25b1c1a70522245c5a8c009000a067c0e48b45905e1f3c47a87689597030448a852f0522245c0d38093122618fc5bf865d0cc61944491892b126224b428685e307f624a431984f115831c0c3808bca8763055c5e6429181262b2c15f81a7193e2b2c15f829112420ec449281c716a22b0448f4537811214dc0744ac197be069c28280c1122a) (ReplayFast.packedGroup 6 0x18fc4c683e1009e186c200819f1a6d363e6ca87548c5b26042578369009e00e431687550502363c2b084450d821bec6cac1710d5918b6310862d1a412e6631f8b991a61364e69086fb132136364be89911302362625787cd8bda1f3266acc75132113764c084dd0f9715b44ce44dd8f9613d43898981126e01940318059009a244c0278979133a159c4c28d8d12d236243a4874d0eba13744c6870f0c92345c37688ef11ea23c447688ff11ce23cc4818895119e241c424899119aa1e742cc85970c2e186425b84b9077e01bc58e806b00e60aa44ae82bf01c933564c0835b06c225b44b88cb106761e2c66a4d899b1636226bfc5e9132103761ad896900ce01941b0896d12e20cec1d980dd1afd36264c084af1b121d541b48981095e13cc0498d8d12d226742b3898512f21f2c0338065009602cc29780dd12ea198469888ed120621244b6827912ca0b1c154835b06c225c419d83b29b230a044b64d89930226742b3898512f21f2c27a84af06d2013c01c83e11b120fec1ed89750cc2123c69888f50eaa239c140888708160f344c48d8f0ac2111436381670c19363e025803501e936264c0899d0ace26144bc898d1a2e23d447388cf131a19246c44d8d9302362c3b084af0f99362e2f689909b130f8462f47198e320e526c3c5eb0ea91f2e3e5899c9b0b0f3425e4d8384f61d526bec30907653356355855b06451f2e3e58981095e0da42b3856d130a25e469888f511ce233c66a84eb09da0f843ae8d7c99ab0da44c084af0ace26142b689790a1a1f2c69888f511ce233c4438cd50ec213a41f08c5f131a0fec4ba848f04fe102c59583cd131135f662f898c99ab024c4c08567130a15b44bc850d0f9634c44768903109223bc47f889500ce01944b48d7d0eba26346c182a906b60d844b6897106760ecc6bf830919aa0aaa6c1c06500c60afc169895d1a5734ac0774d7d92d226042b389850ada25e43e58d3111da240c424806700ca01340258d7d057e0b3416882c712e225844b2834b07660e0c6c0c1850fe935f64b48093055225a40498981095e019c032835b06c225b44b8833b076635fc6be82aa9aff012c0594d7d861225840cf898d0bd634923e5c6610f9625d26a1c75d1a8535ee1f58d79899e185c6bbcb1f114935d60348063009e35ce201843899ff01a4033804d009e348467f8746988b1d5c6224d7180d2019c37587430d822642658c06700ca32c2685c4ff1a1535be073895c9adb19b431a4d6b8a3a1dba6b4c68516f5359e37689948f9701a4031863f0c921f2c21c4b7b80d2018c5bd4d658e4a358e47388e49ac3192c6384d5f891e102a6aec0ef12b9356e33085111ab31d9c6abcbb1096d355669c84ce9aa71b4403480670f3e19fc3a34d51895613a25d6c5e3032619c4305489b91362eb41444d4f81360b2c668836119e20aa26a6c06700ca0c045ac4d4b86561e4a6a4c6710c0d33ee67d89648fdf1fbc0244d4797321d9a626cc4d0b7d30ee1738c3b12c135162e288b7917222da6a1c4ab15b9350621989749a7f024c1544d3d8286334469c85be9a7725845e1898c9a7332344574d378d1e25825ecc75917b134be13c83229a530224077436986d22672684c78705ea1eda67ac2fb01d90da61b4804f009615b42bb85b299cf145c3308d1f19c7123c28b85bc899302bc2644cdf8a36339a649c31301120c5a3eac17d0be91a9e649884886d333d467189790b1e00e401a8d09130a161425785530aaa0da44ca89911a5218fc360806900ce34bc3a186eb0d4e25c469a89010faa22f44768d3113321a2c346867f0f2625d44b0898906960f3466f89649a6b019c0328cb10f391a9e03380690d821d0c3758d291a6a1f54480879d06b60d844b6896904fa1d843aa86a7065134d631f88af117a23b469889990eb21a2c346867f12ea25844c4850b079a16fc2fb814302fa25744b28d338a621dd2698c50d0ecd31a63ea850d18d134be69486c10e6234b62f686aa9a5701bc25c4d298d8201a403380631a421bac37d8747131a1e3c3cf87a7133225c42868d2312021f5447687670ed632cc32882bf05b226244b08965032607a2691c79d06b60d844b6896904fa0c8a690c06900ce1d143c5874086d3338c6848985007200d42c284af06d225a43b08c7d932231f44b64b678bca1f3613f875486d325e42c78369133225b43e6899091931ad42f947cd8eb231da1b4c50d1a4225d41b48d171a461f2e1fd898c86d33484286896d1322131c49b805911da23bc47887d50f961f344648901112a22cc25b85bd0912349c4c686ed0c921e7430c861704560da41df83f116ce0122693c75d0bd2349614087549a4701a403187670ed618fc16984390a5e2572690c50d0cc2343468fcc470ecd347603480631a370fec33c852d0871346629687869a2f14345614d15860e0c044ae89710a1e344e0a185be9a2301f41454d0f833e1862686c50b1a17123c2de4d0999c616844c04d0791e62132682c9071a0723cc4664d018d8e1aaa67fc6c10e2133f605782f301d92fee28a807d17f61db267dc06700ca0afc1668b5912e133e605780ec99ef1454172876a99eb338c01c80350b1a16842c54cf387c2328a678c8a719db22e44284cd5833e25823e8c98d12f225f427b898919de25d42a28ced12ba1dfc348868b028625844ca82e104aa)))) (q (q (ReplayFast.packedGroup 6 0x2abc4c289991a62356447788f111da0f041e783cd079223fc4798903112a20fc459889f0972164c03789750176263449b806900ca018c02c8913099e13442de85bf07c2024c0358465022603e421a80e507e619f415f887910f6258447e88eb0fc21fec40c8033010205145f7c17917a70cb414348a381ba26042b68979098e02f42b38aaf130a26644c4893700b2244c32188a30a9602ec5e98cb31ab223bc47a88ed079223fc4738903112a233c44f84b90c2e2db430d84d3099e08b4592806b0b2a012405287f111b6201a5e9c9810ada02f42b38999130a2624321897917a631a444f4bd381ba0f844c0856d017a131c2b38999130a2abc45185470a962624321897900d2018c6598d5911de0f041e788ff086a225425c806f1332262465988f111e622cc47a88e7119e0fb41f786430c2224dc032806300b2244c2c984d10b7a024c03580e517a6265434a86ed05ee318430c4bd3880a24dc02c89130e2612443dd888c975712dc5d985f6914726244bc86430b2632cc6ac88ed0782240c6a08ca0817b33fc4ca8cd5131a228c4c48641017a03744c0899d0ada25e42b3898509ee00e42c986ed1af20f7c6a048a3817a33fc06e8981133a15b44bc8567130a13dc66a898d098e01a4031804f19da25d41f58cd30b26355244bcb21054d1f4632083cd08161a865d584b6817b037466a899d1302159c4c2856d12f233fc4c8899509ee013402780390e1e164c350878f0f161e8c3bc89710fa2241c4808bef11e6240c1e083db112e228c45784bd0a8a13442df80bd12b91f4666a898d19fe26543768981133a159c4c280dd0b26348c2ad8d2c8d4333544c68cff132a1bb44c0899d0ace261406e85930ada25e435089711a9a34d45e989648d4303744ce89810ada25e42b3898519fe2644350896517a61f444b64bd3920e24044798903112e22bc61b8cd312e91f4606e8cd5131a26744c0856d0ace261467f8991009e01343878593132a1bb4263879d06c225a43ad827d1a2a2f4c2f287d09a2b33544c0899d0ace261406e85930ada264426386c70fa11a8606e8cd5131a26744c0856d12f233fc2b389850b2626543768d150f3a0d6c1b0896d12d20d0413e83230eb61e4c19085590d41345627b806500c6241c48088f31206225c45188af097213442df8d1500de02f404980e512b933fe4c0899d0ada25e46a989890f3e03742b3898509ee33544c68cff0b261a2c67789749b1b09543934d4180d2018c1f083eb1a8133b63428d7299ab26444c085e9133a33543a985570ab233b44b64bef80d2018c483890111e6240c45188af099e342c1f08bee99db07f43588791064d33564c0899d0ada363469b898519da26442f4875701ba1d544c4897909ee17a43ab84c7009e00e41ef827f12d209ec4b28d8f12ea0ffc1e68633096e1bec66a4d8f80d2018c21d84350a8a30dc1f0895d1126026c481889f09a536364c88ced1a6e26142f489810eae03744ce856d0d8e25e4303860909ee0f0425b88931206227c2c984cf1ad30f846b3c1630c71350e29c8d689a6f33844c04d2191e6225a676c99d0cf225d433689890ce603744c085670ada26144bc84ff079a12dc66ac89511fe22c4669c9950b263432443c27d0ea918b647988c081bb26044be80dd133218b42988759095e362c3aa8369110e13cc025827f016531f614c8889868225b2443c97d01ba2664316852d009e221c6bf8400910f26044be84af01ba26643ac8d910ea918b64c0897d095e03744cc875918fa18b2406c8f3101918b61b4898112fa03744cc899d0ace2614257875909d213b42b6806500c6012c01a89691a4225c41b0862d0f161e7c4438cd5016603bc13d8090910f26544b480930eb212bc026804f057e1dec1548d8b110e1c3c6c78990910f362c1f08979007234744ba83db0a16123c443865719a5221e42788e7110e102c6c583cd19a518b64b48369130225f425780dd13321d644ce856d12f213b427483e11a4225c41b080930ace26143c28781057e18fc69b862d1a3a19b44ca89751312123c28583cd08160aa467688889a6f18fc15f896907c2024c025898d01660c3c4b0819f0552213c47388cf0c3a35c46b34d2180961e8c3c2830d016533ee12a8394910b23cc44240dd81ba2672658c5211a852d664c2856312f113761ad8d3e81bb25f426e8995009a012c06e874d0eba1d844b48cb1070226445ac878f12da2e660fe832096b332c44b883611302159c4c2856d12f214345ac876b11e223cc48388f511ce233c47788ff112a263449b805912262e62658c9810ace26142b689790a1a2d643b588f111e6241c47a88e7119e23bc47f8895131a24dc02c89130f4e32c45ccccff1ae233ec31f879d0b32165c30b8619097212dc1df806b16392d66033806516b103764c08567130a15b44bc850d12fa13744ca84af06d2019c0328d8d12d22e6427484f3012603745768b59857e0b34163897112ca1e9c5ac4aed95da1daa67dc9810ace26142b6897919fe18fc69888ed1206212415482c719f5214e4368852973313744ca862d131a0f844c08567130a15b44bc850d009a013c69086eb0e221b045cc8cff0f4e25c4166876b11de23d447f88e7112a233c30b84b70c860f044c485e50c0d2e664c683e1173134864c08567130a15b44bc8d210c7e34c447a88e7119e) (q (ReplayFast.packedGroup 6 0x2c721d0c427074220da654ca651222295a628c6c10f25230639f84770e8d1dce532856714ad109e6fd83a112f2109c1cc8a5714ca1dcc52f442794ba29842138a63157637ec37683a114ca0cec44f8a5b1bde1e4c46688f3118223c42fa8ad102ee366c6da48cd92f2238c390824714be0ef40858ae2913f37ec4bc836f06e220e402b442787420c2c2138de91481109e1d0830b1b5a296c6fd8979084e2964532833b1bda1e1468a85d504320ef2213cdef0c821bb4247842711e6233462f83eb14aa1c7c46f89031202227c2f68a5e913f25e41b7837100ae297c52b844117aa36746de442791c6381a1d0cda51bf6364c213897906de0dc402b83a10ce236c42f18a6114c616e43d9889f18a20fe41fe8a41155e19842478ddc98a3386c319489f8bc61bac6548a5f08f234021d0ca5b1b62364c5318a610caa37ec1cf842707420db44ff897906de0dc402b835b1b66290428b848f0ece23b4481889f18a237763b388f511ce239438f8a570d6a297c6e9c4410bd21c143554c519bf625e41b7837100ae109c6c98a631482145c62886eb035a297c6e0c5e90c7931461f083fd18a229526dec31f0d6536ce53183f90cfa32a46d9890711e623c456682d31ba626aa6d9c79d0b26297c52a85e90e0a313a213cdfb12f20dbc1b88057084e296c41cc97914be299452b85e50d8e11046fc86b0884f369452e8d9314c637ec1b689ff12f20dbc1b8805708c60d6c1c281bf12ee251c5308427148236c441ac6ed0c86145c247876711ea23c447388f311ca233c48387250e3e36543ce8205034210be2cc8834884f29746fd8a610dda0e7c6c98a6307420db44ff897906de0dc402b835b14ca1ea452c8427107223cc483879d085e163c2c98a5714aa12bc29783f7016613ca41cc643119a23c46ca8ad103320b4c6ee81e6885f1e742c7859314ae29541fb84af09d1109e3d48a5914ba37ec3768d9314c6190c1cf897906de0dc402b842709ea10bc3b38dbd14ae1ad452f82a3088207d457b442794ba37ec3768d9314c6190c1cf83a106da27fc1ad838512ee248c6d989e5058e1da447888ed107223cc4818427120e21243ce82a90b1e164c04984f114a936ce52e8d9314c6190c6fd839f07420db44ff838512ee248c3fa81d9107232cc6e08db29c3f26ac70ec2c51625386e3828a5e9c33007c0774e1783320f8431c4c4f8eba313a5f1c75717c5210647988409c2b0f5c23086069c271d743aa4e11832218225ccc2811731383e14081050645326664c87929c1b1b0c36280409c172b8c3c94e0983ea0c823f5c7eb0091381e6f7871e9c0b1854153422f845e08b41534dfb94ca0cec6fd47e7806622ac3f34e03983e1da22eec5dd0e8d380639f845b0e8937fe47288e7116937f604d82c5055633c426a483794ae25e44888a648f7f1efc00147c184ae00cc3e08836986730cc190487191d621c26cbcd950342365c62f4dfb94ae25e452f8df71bf307d41514df785020c826fac227044a0a9a6f9c1fb0641365e2fa85f30e421c7c0bf83bf04ae12246cb4df183fa368a6f7c6b514ca37b619d87929bd71a442a287889bd31a443c14de7820202426f2c01f01c9378e0b6816b0641378637583e10c65377e00f854501d9377600f89aa9bb70b4c1554b6b96d633426ecc5450f0d375e66c876699531bac6548a5e95ab1d743a78ad49bab10e421b845707bd374e33e801f1b852b9e2488ae7009137463a584ea9b9f058c0f44dcd84f20c8241cc6ed080a06fc47788f51b7a23fc47386b70d7222fc47288cf1b2a317c0cc81a107c2077c0bb85f707820efc1e8843310e2121c47587251072095a6e5c6910f0d372614083229a331d6468c4dc78eb21e1a6e2c1930fe9370e0f4816303cd370652f8c7914ad36fe2578d249b7b23bc47a88ff11ce22fc47288cf0bea1c8430c8177048e06640ef4dbb895e1d526d7c3e11b5d03fe09080ff02b536e663282b29b6f0fac2828c7b98f6186a614cc29019536c66d88a589b6b1fd44f24db3955e36c63d48a649b5f121c2194dad8d0e1e0a6d5c1ab056936a63d884a10e89369e1eb86069b4b1e9c5324da386520c840818afc9b430cd41d94d9f8d6a1c9a639c6c70d591b8636a8c728dbf1b7c01f86e09b3b1bac1ad879d14ca295c2b38a590b260a0452a8759095e31d26cdc2d9058e28b41b689fe9b3307f4194483584ae01243f588349b2f0fc441a887791f621da6cac6ed0c31364e3d18a649b2306cc15a4d8f8cb2333a59fc1b905790df601e803b0dc50dee0978133167d0aee1be805106f50ace15d874d056531563af8c5496eb17ac3af8b749aab026c28384d2912f225c30e474187fe11cc24087409a6b0de45984d2d964e0a1a691c5810afe010268ac57b0afa01021d4c5910b861194267439b87520e6c15a4cff82660dfa676c4f7096d3356321876919a72e5c30d4ca1852e0a4c086808e98d30dd405582b698c31a346624c37830e1822591c19f16452ffe3ac852d1845228e33f860e912b05f444a87d48fd723ec3f54895974a0a1a43dca810a72291241fc61717fe17ca40cc99d0fc302f44cc8989114626343f0863f0caa364c4ca47e1817a26644c08567130a03742b68979098e2abc03480631a6235643f088ed07820f342a5890312ea10cc44f83e118a11f8606e89810ada25e426380bd0ace) (ReplayFast.packedGroup 6 0x3a1e114822d03893a0e286876b11de2ea47414e858fd61f7c1e784bc9d071fac3f787df078a1f0c740c07719d10f161e284b69cff1d847264e7d8782183273dc50d0ed539e62968e1a9cef1bb451b4e75861a0bd44d14e738d0a1e0272cc30d0eb23962738c52d087520de03e883718820a22737c5ed03e61ab2736c13b072539ae03f82889cd31794365860c9ccf005c20a4e658bc619ac3044e638d6e123438f4e618d8e264272fc17d0bf1397655586ed1541396e37d86329cb314c43c2480f994a203a5d7c07d175e395e2878c349cab08943f548d98d7600cc46c4ad38ec22b4a729c5230eb21e02728c98b12a21fb2727c4ab0a4a393605784ec9c97067456d4e498cce1da2723c48b0b79391612a83909c8702bc15b4e4184aa236a71ece3d1a4538fe551848f149938f636e85e50f26084435686b108fa2cd2651cca311d938ee1e08177125138e62f286c70f26181c22e8e378222161271ac163167538ce7198a5909f2291a719c4f709fe2902718c30d0f112e163ad8b849c5f12041ff4e2d8bc6181a715c75b0f0938a612587249c4f19cc3c14e258eb6388a70dc7571c35388e17d87849c43024c15b4e1f891e104a70dc6790f01381e030805d0b8537ee2c0857f15c62dfc3c94df99302015a001c3d3000621d26f7c3c907e537b617d87829bd70d3c5714ddf828a37763e3881a9b8b0f3c25b4dbd9b7a0b8c16c89be9b7b271416e89e09b6b36d416882dd13b936d64df82c7138136ce53b8db18b26299a0f7c1ef0d5d369623a847f0871367624684890fd9365e0458349052936566ca89c105ce268a6cac2d305a2267a6c9c23d048205d26c8c1b70c7935360fe8e0d0d5916be2d784830b660144098870f0c4a13ba68cc0510b6916c62f68d828b5f16c402985ae8e6b1cc439a86aa99df04c405a4ca989a233c41554c99993232a428b851d136132a6523851b1351326654689bb0a322942634c6590cc62a5a62fc27b0eaa05a4149402580c6009262dc10f0989308610686ac981b1ab4601c1650c192fee331876896a3268417d89dc967f14e447ec6790f0d23ee0be828691e71a143c348eb8d56084c35948db82860b841cb48b998420e42455c17b0be922563238894914f1ea45a8487d89f233ba439c64118bd21b63af8b3e90bf0db460648498eae23ca410c2311091006e02d801a8033016c00c401d80b6007200dc00d003500660068018803b003400e403390be00ca001c85f0005012645580488fbb22ac3ee47e591b61f923e3c8db0f8d1f1646d87c4903f236c43e481d91b621ca3e1c8eb0f85204e475881e900b23ac40247fd91d61ff23edc8eb0fb5200647e881c8ff723f43fd47f791f620823f9c8fb100101b6436806c8fe321b440947e99172229a036c7f700d901263f980488fcb1fc402440338fd200ca3f1c7e300651f1e3f2803280071f1c00147c58f8a000a3e1c7c300052ce62f68b3897d319145f44b25801e2c9258ec01116392f860328c9897930b7c5fd49118f4e244203cc2d700f12df61878dea96c71a1c5f04b3f84fe2cfa5a5c30f1bbd20e63af8838966f1d7c6c84aed85e631a255dc27918051f5632387d4920717ac5b14901858e2f2247fc50118b5029e00780a684b3017c12c414580ba05120a3c05d028d020e003808284af017c12b418180120602054c00f0151029600780a4834b00440d241a38022068a1f8c01307e10fd600983f487e7004c1f943d380160f4a1e8c00b07a123ce2f58b368037001400d4019800a0062248c06109210076002801c8103001c04048f18d0a34621bdc75906f5239e3d18dec91cb0c043fa484980ce2122467c2fd1b8923363d18d4c917f1d745be44a980d212a2251c0690945129e03484a6894b01a4252426f80ce09ba136c06704d909ce033827284eb019c13a415980ca05620afc06502bd0586032816082b701940ad427180ce09c20aec06502b903fe03280fe913f1144222484d8d0e1e1a424c20d04e120e613e8d90906f050c16b8392906b04442c68773807e0d6204acdfb12f202543b9839f19511dce04a826b12f229943d3884c8743007c07640958ee6298c1d08dfb06da27fc4bc836f06e2015c1ad8835106e0afc1848399135629943c986b5012a1d7452a850901362bb204aca6108c625dc491894714ba2aec41c86ed15a2296c47788f511e223b447f88e711e6240c45f88cf120e21242f98c5f1b2a1e7415483bf012920de41a877314c637ec1b689ff12f20dbc1b8805714ca0cec41b879313ca0b1c5a586b514c2297455d86ed15a2307c46648359b6237ec4bc836f06e2015c5a58dfb0ee616e43d98a6314c20e843a4836d13fe25e41b7837100ae118c1ad8385037e25dc4a38a5d0ec62aec44f86ed098e296c41a8d9313ca0b1c56888ef11ea23fc47388bf11ca233c6cb86b51202297c52b81f51b3711043584d939bf60e7c3fa818f120325e41518a568ee725e4185877304d61eb4532884d867632641de4773909a1dcc52c484d94ca29846c98dfb06da27fc1ad83a10eae2974376875914aa164c3ce8901120622bc48388f3109a0c2c4bc883713ca342c5208deb1c3d34061fe863c87430e846fd897906de0dc402b8b4b94be295c213c5e90e0a109a41bc33b1b8a20dc3c987f506fa11840c78040906f09e45a5442788822ce204ac11d012a))) (q (ReplayFast.packedGroup 6 0x40463ae863ca01f16741b2879c95e30f3c1e48af0a017401c8078e872015403e4558af2a01b02642ce84d0a017392c56c81c5040a2bd2743c19d1d0e1862804c09909a2045c063434d8f520d32803c17b15e540160be828aa00713d43b5483985e20db441c500185e20aca7ffc09b018d3ff6345853f0f013fee29f8e1a976b01f45da4ff98d1a1e227fbc5e90e0e3e3a7fac12901693fce09480f69fe319dc62a4fef889a215a5dac3cd176a3eb27f6c32d02fe0a3a7f5c5ad09d9093e127817b03893fa63768724977b05f45de4fe78286031a7f2c7a30f053f8e37e86aa9e7319ec79c4fe1846a09c27efc2f31fbb02bc6004fdb815e14ac5c14fd784aa3f5a7ecc6ed0c393f5e37687209fab08ac11283909d8b17947624fd3975233327e8c5c508ce124238dc71b072d3f3e1a082989f9b13f46684fcb8f5631127e4c62d0bed3f1e12a8fc5891e1c927e1c32d050e3ad6100839080db01dc03645258a4a3ad277acef500313f0641281a49f7f090c1c0435f85820d7c05182a89cd70cbc7354fbd8b360f9c2674b8f81262e3a7ddc67b0f0d21a640888689f7308f41944fb78f0a1e0434383109f6b144c6c24d4b8d6a352a748c07d1d21327e0648c9f05553ece1f58dfc9f631d243c04faf8f5a1a2c3c44fad82fa197c5a34fab99ae134a42bc3310f8f1f1c42b44178f4e105a7d4c4fb0ed50e6614b839905313e9e05184d097e7067c1688bf317f53e961a582989f4708dc1374f2785be3c9a635c6f118d53e86378859b0f393e7e27d84b89f3b0e5407d83909f37112425b4f999f320e4c07c84b89f3303f425c4f9791ee22dc47a8d630e4a0e2c2e24f95849a08bc3904f93835e0dcc1594f9182fe2f4a7c7c1fb0d593e3637d8e949f1719740be8cbf997e1da27c4c0ad02b93a460be8e9105153e1e0f281e9046609c27c2c5311f070c3c3c24f8184aa07127bfc053080120f627e807d107a33427bec4fd1a9d3dee07780eb0246057269ccc071a7234327bcc4f71eef050c61a8f75982e16fa7b9c3cd02fa2eaa7b8c67907fd3dbe752817f00fe3db61e783c915e53dae27b8cd115f6395a7b4c6cb0d9201027b3c08905291b9e01e803b0dcd3d962698d770c350e361c684129ec7067c04d83eb0ca6005c6aa88a511522fac3f888530396032c1c582ac9ec31a2c21d4f5f88e6100a7aec3ed07de2b6a7adc35106a601025a4c79306a20d4c5a44aff8f2618240888afe8207086c0814f5989fa31fa7abc4a10871040e08183589eab13f461a4b0b9616212a7a9c74d06460ca410883589ea30c8c10883289e9f1c7c5c887689e9b064c3044f4b84aa198c3924f499b1e3d1e61888e09e8b064c36586c905260a5c08680409e872be450e4e5b8bd2396a7a0c2ef05693cfe17f87f49e7b04a40594f3b855208ac1554f3983660be40f2407180e20a2279bc689003e10da79ac65d0ed13cce37d86349e6313bc23f84009e5f19443b44f2d89021002795c06100b610544b94f2984d21d0a793c51500fa1ef4593cb2705113c9627d84d09e4719544e84f218a0a1d9a78fc4fb09a2335c3b54f1d80fa032278dc0770f853c663f888a89e2f1ebc0604f1588320f723e4c7c90b3d2dde3ab8b769e271aac23c83fe86d31ebc29f83691e110d362be834c9e230f0403784ba9e1f0034008894f02fa07225f2c06100be1c9236dc6db17c93c36744817d130d3c261a78ac514f90da61b48f089e17055c2958cfc869b382c1a68d149e13019403485e09e0f004c00784d29cbf00cc44848a7879e1adc72f434f96e20d3c4534ecb8bc63b2a782c2dd05aa28f256ec52715b93c0e3ab86730f0d3c06170814307293bfe2578efd8a5e39fa77dc6b90e413be62f486c70cde3b6676c86ac9def11441ee4eb78cde3ada77ac7db0fc53b96772840a9de71234226871e9cfb05dc73e43e387c6133a778c1410b7d3bbe03580a69037206c0a34eed8a8a23ca775c6090c1a1a141ed4ee98eb623ca773ce4f12f536760308d9c9dcb32344404ee38eae1d6c50443c3802e0f0a67ac679189d23f62a288fc87eb02bc2988cf48787399c20983c307e93b862968adc967f1d5c59f4edf8d7e181a76ec60d1db705943584ed982ca182276bc48d0b7913263b084c89dab19ac2f186d10c1137762df85bd022605142468ddc9da7005c2084ed1828a206e3f2881a9d9f06ec31e4ec99d921daa70fc013001a387c4a24ecd93f61e9c5064ecb8cde313a764c8f7116e381a763c3e108253b16363860c9d8723d458f861c9d8312bc73f4e298de638a275fc51b0ed53af6328819f1d772bbc3b4496592ca015a75cce4b0c313ade2f18c629d6b12ac2624eb3815e1d8415b4eb194ba1bb45304eaf8c8e17da756c51b0f792406480891a9c5701ac26840c185ea38aa003c007000a03040644eab87b2183a727c7611c9d3aa605780ea9d4f01dc1464e4d8eb612bc2988e4c9d4b01dc25c4ea38b361342750c46d099d3a7e3ab863c9d3b27cc37689ee95832b043c94e9b8286268274cc50d0fd62b6467484b7079e0f243ef80750f7d3a5e1e684109d2b19d462743c58a1a1fac56c8ce900f601cc3ef83c50f7d3a4e1fd84f29bdb1d6c6f64e91908a2ee42878ccc9d1f17943044e8d8ae62b8c4614e738a8a39ca44dc89b0971388e3ac85311c453a2e29783fb09dd3a2602d805f0399) (q (ReplayFast.packedGroup 6 0x1834869c99121a31f844c486c71339419669b8985131a43144be84ff0c7e1d9c476859320c9433e0c6860ca19b2bac15550cb84ee1d8405782ed057143263f089890da22672863c19f1975431626380dca18709dc65050c1919a25c285fc09101cd350628b906a926f1f844c48d8b0d8e3032489c04f009a012c4b28d37130a14344778ba91d4a23b4646899d186a33b44ae8d41132a22cc3f08d37130a24dc4898cc32066164c2479029000535064778ba91a6e261467683c1098e12cc3b287e11312362c36886070cd61a044c685471a8142f63f0898900ce018c3388bc2a177024c64b50b980fa0b1414450b78fc226240338063030e05b40f14c8b8fc22624343806700c6322a85ac08906060a5a645c193191542ce0c982fd052542c61b090348f8f19b43ab878686671f1c19950af96c210ca856c06f053542ae5d484b6a1530c0c29d80891c31429e1c98397044e0962852c04f080536861748da0985b0aac61681c8919b23344ce50a38cbe005c170814304aa123c2e188b3116a20b44428d63039a399c2f88cb4a1430f3c6ac509f840a082c1cb509d8896171284dc44d065e236284cc20304b1425e3ec801aa12b0bec05a50279b160134025804f204e1d52849c2771e81424613e908f895e1d843aa4c9789ee325a846c2e31e69422e35c87dea1130b243239087833e18644698853197535c637689950f3e35c2842c06700c6370a841c199197542064778ba9199931be1b088a9191e1f4c459890718dd221e3b088869b430db46d0507f80ca018c01a809101dd41f617d8786a0f70b34156502b849a40aa715c081028e045c7154d4191da32344778ba900ca018c27d8d410972134c037809301cd41e63368782a0ef0e0483ac16b065141ce6c580390dd6264435681651dd53a861788b369a77019c031863f0c92198c69d446f88de3a82607c665002e0b8460748ad806622b2838c753011e0a62837c46708de1c7a836c27b053141ae3308766959f19c4567506984aa0e5a830c36116253ef603e895c9e8f198c6674e6183fa1ab272fcdbb1bf135d609c85be99f705bc15c4ceb840a0e42670c05912f92ca63b38b290bed2d6667689789303260406e850109f62d6261dc0f9111f397c2484819911e1242125c48f079a1c7c7a385f2813330c445040599aea263402c84fb0a0a25e44ba88190cde2dea02ccd75131a35744ba8c3b0126338431f88190ce2258404c876f11ee1fa402c905d07c5016661d89371226092c03587c31aea263467088190c7e30ec049867112c202643b788ed0496417403580588497338431f8c3b012635d44c688190ce2258404c876f11de2ea473040599876024c6ba898d19c220643388961013224dc48987bf1006016204cc06500c633aa02ccd5d12ea35d44c68ce1103219ac4ca8d6f173e3ef433889610c7e30ec49b80590ede23d447c8beb0fa633ec04c80170fde1bcc125879d0456072a67dc96901260194031895d014a03b408d811305e633ec4b84fbd99c218fc6ba898d103219c44b082d10ede23bc5d48c3b0126018c032809b12ba039c0378e618cd626546ae897520c212e44bc4d7f86ce1bcc3ce4d6f991a3ef2670cd75131a35fc40c899d1cc235d44c68c3b012633843b588ef17520134025804f0c0e0f0483189651ade3ae44bc4d6f80ca018c25d806f00fa35ba831c18d0c113ae62b6898099c301940318eb8987735744ba8d75131a131c033806500c6012c83187cb12f233843b38fa90cce0afc61d896112ba079c07681b301713386026804b009e3382833c0b901d91f2e3e589808c771d2431d50638c7e0134025804f0ece33864768c8d192e37e46708984a0c326042b189850b26339a82fc75f0ea935766ae881899d70afc1738cea9abb35d44c6806900ca018c3378b7b087210ec4bc83e10782417c45087e9175223dc25d876b00de0afc61d8d5ca0bf35d44c6806500c6134c04984b7175223bc3b58eb9857e03b461d895c9aeb131c49b806900c60164489905f20ba418447788f511da2ea458f8b9f191a418c40c906512ea35d44bc8f25099e0f841f683ef1a8210e41e086890d0212ec4b089951c561bb43ce811b1d7141966468c069aeb18442638d750d020f644ca8d410dda2b92830d06120c713ec2808979130a158c4c05061898e1d9c82fc61100d2018c027863f0c9e35cc4ba505d8b2634dc4c247e1933a17bc3f0505b904e068a6d0c06700ca368282cc36d20b20404570505985d20a5282bc75b0d1a415617c8782a0a70d046e64ccd8a223332828c1fd0d61412e14b8293021a412a827c27905260cfe19e833f0081413613d85e7052e0a4c304860b021a117c825c21f0081412632a8766a08f1d341918329022208440205045860a0c1c0104e75860239d47aa89dca08711840888040a08315f468a8c2f06861e4a45fccb1117e40fe09880b2a07b1e9c13587468bf3002c00485f8a0771d7c0dc8634a07313dc03f8ef1182e12e281bc95d00ad40d616082a6a067123466150318ea61d2c15a82b9205f04bc05a4f5f88763d7c21b502d885a2b5a815c2530fd940a61df84cea04f12b46fc5025822204141924f6f9ede12e2811c455088940862288442a03f085c1384bf597ea219280ec6eb0c79406e08383b8a033041407b5017858e34b43b450158bd21d7c31e50138bd2) (ReplayFast.packedGroup 6 0x26642a5895c80c702f426e8d37130a143406e876a806b013c026804b006e25944b48067058221144cc803509ea1dac2a389750f9625e4031852f12fa307c489406380ce00dc422895d009e0134025896512d20b044cc803509ea1dac4778c3d0fc226246c5807d1a2205dc30583c1194d00d642289990a8e25d40348063087200d41fd8ce0806b21143f089890a8e25d45bd806900c610ec1e088cd00ce013c01b8439070a019401a8403121e0c5485f8d8b09c6139c85b8754919b019c027804d009600dc4b289690582266469b898512f214343b588ef070a0c4c653907f1f7921164b487e11312362c42281771cbd22263f8889c908b222469b898500ce1f844c4899d009e0134025803712ca151c4ba8d4312f20b046c58df9119a257403e81431a2221144b68811018e026c4be89378eb236fa466c067126e241c69b89850fc226242a389751a8600dc2a2907f061e2584466898d1a3a25f41b085930f3a26448689072926f013c026804b006e25943f089890a8e25d46a1897900ce0b0403280631082341c1458d1100de25742a28b8f01cd23363f089891aa626540338255009e0134025803712ca0b04326819f038a20a45758cba911334dc4c280670fc226244ce8d53132a151c4ba8d4312f2013c026804b006e2594160806900c613d427b850f087225f44ae83e107f623c44c6830f12c219340cf83611ae2225a2a5c54712ea1f844c4842d8eb60bec776406780ce02f605e899880cf151c4ba87e1131210b44b0868900ce13764bc90d30a95019e3f089890a8e25d421689610d1225c4027804d009600dc4b28d37130a019c031850d133a22244ca84dd057e0b1c0f38969033206cc69d898d119a1d9a26ec971085a258469b89850fc226242a389750d12267444489950a1a019c03184dd12d242f41788d3b131a079c3b78199119b23d43768bf089bb34dc4c287e11312151c4ba86890a1a013c026804b006e25946c5806700c61dac47788ed17522bac26e817703d2182c18483c118fe257226ecc3d009e0134025803712ca151c4ba806700ca2334145828712ba01bc19583091bca13741d9490f8fc226242a389750d124212216c42d1339233661e804f009a012c01b8d1112c9152e2a389750fc226246c58c62885b10b44b888890a96265206ecc1f006e244c06e488980d2019c86487a70e8d152e216804f009a012c01b896505ba198c3b488ef1752152c4c887e11312151c4ba8d37130a362c86886071d6e03741e08b588a971c4c21687e11312362c026804f0e1e26448688ed8885b013c026854712ea1f844c486810cde016638780dd0fc226242a389751b1601644c8842d21a2303201bc0370a9626644448961119a0b8c4b848cd8a96266401b888912c20b444b48da112d9222601b82bf0a8e25d43f0898900ce018c0c9868903d1152e8608c8b12c200dc87382c912d100de01b8971119a152c4cc87e11312151c4ba866f0d020134027870f1112264449b899c9113151c4ba8981085a357406e454b933200dc4b889810a8e25d43f089891a6e43144be805918fa0f644bc854b04f60bfc3b5818d176243a201cc06f052900de4c08889120e307c75c87e11312151c4ba8d8b006e00d401c890f1332350c13d8c6f0eb223c42968755060e1e040c6860921ca41c2637c90f13323ba44c090e70a8e25d44448907183e3ae4034806312fa429421c899d0a8a31ba774d0e70fc226242a389751a3a1d5c4be8f111dd131be637895c921f260448788889d73151c4ba87e1131218fc342876f1331222644480dc9cbf434c3044c7d8fc226246c590649113222475c89789113222472f89991302151c4ba806900c61dac4768c8d18fa10d41f0905d099d31f672f899913021dac4778ba9133a1f844c483c1097609ec037818d18f9222672f8999111225a44c087e11312151c4ba8d8b0c7e1a24340866f0ede25844ca898d11ea09540cf8beb038a434c0bb860d085a357272fc88912d21f844c4854712ea397c4be8f1121ae3ba67768ee8a1af34dc4c28757133a26342c983611ae21e72788c97d060e3ba64ae899d18df1f844c4854712ea350c4bc8969130234dc4c28d53132a026c0a1859318de325a72fcd8b009a012c027875904f6397a4c0c54712ea1f844c48d37130a26044cc8d4312f213dc287897d12ba0c1c47848898a8e25d43f08989111213d44c0899905de3ba2444c8891d731f844c4854712ea0f646c590d321ae1832444c99d0fc226242a389751e221a04869838511123ae2788c2771b160134025804f1e2225f43b08e5e9e23439c4cc89791a6e26142a3897500d2019403184c70ed623bc4768ba9191a35742c98c970a96133c04982ed07c210d478880e4a1d31f844c48d8b0c163c4414b50e784ee1f844c4854712ea350c3ad82ef1dda438a872d0c921a21e3437250e3831a3282870c361033e40d286fc6831e9943760b38754a1b70fac2058ae511013ae669b8793017a1ee22a3c99d0a8e101401c8eb907b5436638f90d597221dba2a3cd8b0fc226242a39065a1a6181a813c4d90f01151e3f089890c7e43144be8547133219fc3368995131a0fac69b89850b261bb457288af1a15151e69b90c512fa10143f089891b161d9483290d50c02264402c854702ce05943568623204d435e3f0818d131143563f089891b16))))) (q (q (q (ReplayFast.packedGroup 6 0x316c0465123835e0aca890c25f03bd447e05582b2a23b145428889a8a2370ff488cc37706f20132567c5e3159d445e3388638a22b2d943f1511386da0c8a3a1c2350e85056e083815aa223120c099910f84860132886c37506e60132885c7070e0a0132381c7010e060132884c7450e7a0864136481390261f8a883cbeb0395441613b82eb166d440e13b82eb1ba144063f587d7003943fe087808ea1fb079c0f2821504e143ee13b82eb12f943e631a81bb009d43de10a826ea1eb19f431b474184da1d02879c18d052d43c61fb84f0a1df05b40b381e2824311843d190ef07720ed4085830d0082084c19280ff0242159c07b50ef88c208647078040a1db0c2c1da83b704ca042c02050eb8cee40f27d5c4fb1f563d8a874c085052937460d9875f057113c66e884f0a1cf14543de50e586920d1c02050d786861d4c3c98213200d434e3a7816b0d6543460e887750a8a1a5a620c39118820a1a864c2fb05f20082862c7590a463542704c3431c114306348853905f21e1a85fd0bf134e0b344d150bf85ca0b4c4fd50bd936e0b9451c50b7835640c2852c7930afe3d6a371c34b0e9a0a4c3c9821d08c21b8a842c74f07b22e8a83fc7a31bf541ce12a8f009c5f18d47178638a0e312ac2568a6683f307e4026506b837206ac34d5065864e04ac07b506186720cdc020505d868a0d0c0204c738e9e31ca580c74f16721ab4580821f08aa1ba2820c7a5208141461b682b4a09f0fac5224ceb841633aa75ac2071d6937ae6f589d10ca22a426f5c6430cba274a01ac0351bd5410e01a9042a08b00d48225047806a411a825c0352095413601a904ea08300d48205019806a41321a6c03506992d2601a8b489eb700d47ad46db806a1b6a784c0351e113da601a8f689c1700d47054dfb806a37ea1a7c035069d3d1601a8f4495ff00d457f4ac1806a2b02746c0351d19230e01a88c29c7b00d471e4d4d806a35326f8c0351be1348e01a8d228dc300d43704d35806a34d268ac0351a29368e01a8da29c1b00d47064bcd806a2f32582c035160930be01a8c2e979f00d45e74ac5806a2b125bfc03516fd244601a8910854700d41514b3d806a2cf2010c0350041008e01a8022966300d45984041806a010257ec03515f92b8e01a8ae2960300d45805007864e0c8409590189ff30a1c14585f701fa11343f14fe78c8605fc2fa820b050d3f6e33a870107f218da7dec6430be533e617b8cf89f771b043574f93806a15bc2b580409f171d4c5644f7785b22b427b1c4fb0ecd390e17b8e4280e30b5c0384f5d806a3d6c3c98f11843a0a6277dc4e715e93ba601a8d230dc93b9601a81931e9a182c22f904a9da314448354eb986c228ea748c7490e9635c2252c5e108b2129219fc035067d3a2e10d811106ad397e10f821d05352d0e04282ff1685223e2de8ef1111d394601a8679086a10c42a28020960f00d457186ac92d300d45834855806a1d7c15c863912d218d207ac10501e90e1e161819f0c8e05f42fb88bd118e2d345758833108e186430d82a705563a1c0e28287051611b408d8203070e03f43f5885496af00d42ba8b569c9713fc6034e478f3a341430c4ddd86c21e726a7c5931a9d36fe01a8dbf0f222b8c0828ddd04f237e60fe8326997f195465f4ddd9b16286a6dfcd8b0f260d0450d4da1816e04d26c8c2531df51fee3fd88029b1700d42b885731eb6382a6afc03506da286c5148e8d1445354e01a87a31d1934ee1858d5d13de357c3ac89e71aa6278c3488d3b0f1135c601a83d90c0e182c62d8461043a01026afc30b1a761e126aec7571f75354e68e89f307d61bb43258617006a27dc6a189eb069a27c26a1c8d10fd213fc2c98c069a771e8c4fb4d37833e194c30d4d1d86161eb47fc4ce188f2110a5b4c67d16d1329e0c38d9281eb04a407a4c8b8cd618d2643c5110cb60f342054c7d81e20c9a637c3f709d12586347896098970b4c4ee4c0d82ae17825f9cd7303b700d40ed80208b9b00d42e681551c1a1d0a5f7c13b1b392ec60d681e4971f14a4274483f879a20fa5bdc1bb0c692d6623f804a962700d4250853f1f5e0c34185802115963d8241fc645107d2c2e229844495e3287c0be89c2933b0b0416a89c0933300ec2c649958cae0f342858d5e932319143208a4e931b01f44d249898c2e191c32089d6930b11c42b0810508b21632238c471089e129a4c0c50f1eed25f60d782b492f301f416b8fe682bf05740af8107003e03aa4bac4f70c820fac1e6848f1dca301a4b8cb0b162525b62018dd492d304bc5984965803e07a24b0c01f03cd2576120804c915702c4276470b85b63a42283c50711551c2625590708c770b2c83046378c7618da2c3c70900aa1c2a2c1c583007a161a489ce071bb90f0e28983c28497195c125490f8012401a47ec00915e123363288bf291570b247b148a780263d72422c0111c9520f62888c868fc30b747c547cb858a20f22a5c05d1da1151e4968e5089cf0b545f744dd8cb2229a20dc50b1c8d0c5632388aa81bb1d7474540bd8eae23f2034c5eb1b21019e2f6905080cb1d847ed406385e23e4a02cc4790801015e21b84730875013e20d804d806a015a025c035189500de5328c9714e900d63f089890a8e25d401a868513321a04337804f009a016201ac067009e0134025803712ca00d403182d905ae) (q (ReplayFast.packedGroup 6 0x17b40fc86aca40b17b40f986b098eb1d8463a520394ea2a846038a52a4030ad40da804ca3ff2a344dd850f14c547f655a8abd13b947ee0be89f6a3ef158c56551f395461bb454d489f9a1a28aa15dc5a3090909ce13982bb08ba47cc8fb889f0bfa180c3368eeb23de3e4a44fd1f708ba09cc8f982bb07be0f747c98679113d47de22e827323ee17f430191cf1dd547e613e875b0ea947de22e91cf07bd47ce33f868b07b947c611d82350441472e3ae84e8a05b281c16389ec863b07d435843199ab2297a139c2bb08ba0c742b68f9304e60c6481685fd0ce2465e8f78aa6a05b0c7422e827306320aec1ee867d0ada3e4c553889f8bda47ba18cc6830d1e0f72139c31d0ada0aec44f827306de0dc481683d906321a6a7bfca6f0b262a2218ccaa71ba60132139c89f063a3e4c2b684ad05763dfc81685fd0c060f6434d919703ea3fdc35682730c460c6462e5197a32e0e048d7c1332395469e3ae8d24a05b0aec18e8f930ada227c2568695154e07d42f486ad0c4634927bfc4ad04fa3dfc2fe83d90eaa1d7c34d4f7f84fa1a543af87551da717a4553489f863a15b47c982bb23e2180c44f833704d208846cdc1f5154d227e18e856d0576130c8f886030cd60f642fe85631f2615bc256902d078218fc3da91a71efe366c1c0876300a603cc09991f9113d366e012837902ba46bc6cd918d154a1d9c47a8ca51da53dfe84891f31efe0e028d3c055234e1d0a8f8c31d0ada3e4c26182bb08ba0f041ee867523ee0db48f8917ca3ef11741ee867508563c5418e8f930ada158c256902d05761ed43a191f323ee1d8c1c0813318ee472a8fcc1f50eaa1ab43998318a3ef0de46cd8aa6a3eb01348a684410d5d47ce8f98381025e04cc27851f386f2478c8c551f1831246fe13c91be863b40b415d845d0c7e2b2c56b85fd0c06106433786890d020c742b4804123d647be8c781f523db1ab435884410e1d47ae2b38aa6863b2b2c22e83c1063a1d4c2ac855700ce2a9c8e0c2a306860e0e0f88326863b47048c791eb07060c7422086b1063f0c7c2b0431da31e1c3c356831d18ba1d8c27891db825e01321c1c37906da09cc1c1858d01e21584220804ca3832a945448a5f1f6714346ac439985460d0c5604383854625a40fa822086330c7418c8220857711748ea85fd0c06288c8c7902d23b619b434386851dd60094256856309863e4c8e082bb070604bc092837b0732039c50e89f91386277c50a8a21143226940cf859309fe3eca8e0c4ad0cfe463c8e08d9aa3b7288c8ea85fd231e47b42b18f9323b604cc6cd51eda05a288c8ea85fd231e0f0431f8ad7083219bc34091eb23de0e0c09784f123d947be8c591ed942e289c8e18a18a3d7154c35584830e1d40b625f902ca3b7288c8ea85fd231e474c8ed43998b621d341cc51db878218fc56b902d083247ac1c1812f09e2476a8f5d18b23b547a61688ebca3cf1e8c56251e58ad201028f1c5ab0099478614c829305da023a8efc10f02220a628d6c2eb2359477650c809b1349476e5578a271ab2285a1cec39d073e17828c4c2772311476628a84fb1359475e1768292a3ab2b2c8e9c56d14514706029805104fe17b473791c10ea9366e0f9804d0bda366a8e8d0e505291d0e1218742a39f15b455351cd951e140453a51cb80a604ac44fc89f0ac147263d180c0a38f1e8c72c51c594ca29d455691c389f635628e0c6230e1d46fe19f8298a37b0b343b451bb8d1619e43874ed3949a275454d8a6f1da626da8dcc4f309d214c479e445188a20f6a8dbca210dda28928dad0e5053146ce6de87689da70fac76951b1800e24528d7c0e7056203ba8d6c277052d46ae57889dea3530c0c14a51a78856115c25151a5991a2be45268a9b1c9629ba8d1c50b14d12af655e8a0f058228f255ecab5157946867b185111485467e13b8536a33b29946988a8ea33729947b18a74a3333d8c52f51978bce180c140823f232b07dc0ba5193939642345175191944e285c79389a4a31f090c11d86aca31b2ae45288a7309fe2a328c5c4af0ec213a28c4d0e5230f0ba4149518582fa27528c1cdb50ed1460617f8f66a2ff0c14149517d953225644cd8aa113b628441c389f6a2f729d42c98a8ea2db45b4535517994e2164c54551778bd62cca8baca9d07d6293a8b9c1bd02e945c65398593151945be132822095632ac454b516d8b262a128b5c29305320c0c0475169a2d245ac4d5850314b145ae27b84fd136145a65348a550a1e26b28b3c34500814596214845707b5458e3ae84eea2c32c74153515f84f21ab43618e0d18fb0cfc63e515d825e04a4194515b847e0e028acc1290171455e077884d004945560be82d5039130363d88c0ca2a7190c30c8b970ed145463408c62a29f0d4436c87929f9f09e47e7514d8dfa452e37f804ca1d3010487290e8a29306145d8513188ba43922e4c4a10b9114ce2999130a22f178c0d69116a28f178c3389145830e2cea8a1c3c11759435633082e304aa43528a0d139011211746918f5b227f063c14d513d815a013289dc14102863bd289cc0890a492fbe5f78394a1ab145c86a8cb4a26f18f431b85e30d3944d62f186710c6939161718e44a1eb0fec87a513397a210d2898c5e30cde35c2897c0f3009944b61978396a25702bc894c2f3056531be2908c6ea24f20ec8535125898a) (ReplayFast.packedGroup 6 0x27543b3876909ea0b441738a0b136e3b048cc929914dd4a964768aeb11ea2c7c0cf861b055a0f8404984f0a547166474c52a18282171294fc7b102ae172294ec5fb0e2618fc553898f125e2a4c4f889d50fc205f416e876911de30c461e85f70ada113452f929b03fe0a8a94dc2dd0d76235c3f3807f05153c6e0be82dd0ed223bc61885f7079230f43f08fe71e353fe60be82dd0ed223bc61885f7079230f43f084e71e373fe478d828a851f01fc197828ea533164c2b18a88a52f27446878a06a52b14848c552938126032a88ed11d1356147452051a5a332297c2d08d3115112ae650a8511142d17ee7eb85fb15721b1c2f291a495732ae451152918ace1ee255cc5fb157215cc36d528f93aa282c6878a9aa51b1794867528b8b2628ba944c4af0b42149c2755287812e229a940c53b158d3d160c985e51e8a18328ccd19914dd180630086c9209547b6042829a958f12b456341b582d606d48f6527589e6108c2764b1b8d6a2c6a919c9e3058e27f290bc9e5058e27fa2fdc5fb145146ce16e82e71341444e4e182d113f13f5e2ff825c8bf718fc55c86b50bf6180493a8aa70d923da40789281242e444c9198689155a46cc47a8d631542276c51f8fd7155548ce078911321222ab49409232a22741848895233954227dc51f8aab0dda48cc7bb528184f2477a90bcab9154e1b2c93a92170d122ab455089db14222aac93dc6ed1199485e55686b50c7e479490b927aa4ff2aac5508a11147e1bb46ee527d8dda2aaa93dcaa114a62aac54786ed24f50cde19b8213064149ee2478f4ea4eb2ae435f8aa6a22709f48895235a46a0a8a930c43f00cd48d62f291ef24f92ae62f3827315724696306818b054509161408329048a44ba8d0c19505453dfe7bf91a495732ae455385e50502019c0fe90e9087e1104356818b00821c3c078918f1b3143a603381fd02ea110435682410e1d300e03289a695732ae455382731805405e17f90e8980717947c78fe318061ac42af804d0266366255ccaad154e179413990cf154e1a0434182730c7e405c93085e50c1a2ae491a91a0a4c317943b3860d246b059435686eb246723d458f9280a02f17943408273202e13d460184af1fc61ab420084e909e21d348ae914c9f1f1bfc7c74df3a31e37ca8f2c56523c9405e550863f0ece23b4575868304e617947f192330c1a36d40bb81650d5a276c4fb8a110dfe067c80b804d054e0cac079835b06493f8e2208fe2a2530db48944ab98ac62ae28d0c767246a1da48d082dd13c9496617389bca467179c84851d59ea23e4a4ccc03f133146ee930850d24b13ece10d83589b3748cc733427384e615b46cd4273945209cc6cd8f9324ea366c12e8f930bd649ea6cdcacb1b3609743378ad6971f255c4cb8a9f13b246ec54b425d88ba475412e83de8eef014c09184a484bb09747d947718eee1dc425240e5804a03922fec7530ab23d422a8ca59091e290212ec6030bfa475422e8eeb04b910ae19f8279247110663ac8b8e84bb4a1c30185fd23aa154422e827324fe0a8c2b9856706862b043dc825d07b61064215927d0b0e4a2c944527f88ba09cc93f804101e204446e4528ba4ea121293fc2730bfa49fa944c04d01e649b2943d1d508ba1a041ed52859392067c4ff52838c3a0fac526528194ea294c6388aa0a4ff2a9c93ed275063949ee18e8aa6a4ef164c53751d58ada09cc8ea8aa71f2607d42f69276a4f341845cc4d9b8ada09cc2fe91d51b362a9c93bcf930d6249d62ad926c9b3715b46cd8f92a4e7418419252719aca22d2461c7a3118546ee1c38a0e8aa309cc8ea845d0aaa411c2a8927107be0a048dd52718aaa49be7c9926d85023d42849c75b212549ae13c8754a4d309e419a830124cf0c8411883b484bb418412e8040a4cb13e427e89a8a4c71d3419052619482145c52c4ecf8ebe3b3a92fc9e106c2277292ec9e502fa272212ec1ed04b9496e5078361147949662888a46a4af350c63851bb8bfa1d528b9d1f922e53bde38791bb0cda3bda6ccc2811b3149560d582b503ae05d2929ca0b06c228e2928cff7249f0a040fe924d809a492e0798328a49311fc241863ca32b0a042f59195036e0132923c1f102e947ee8fd89da9d733ae45065245946e0d84504524389f62f9a834caa3147241a44ea524184f20cd48c05195a32a013290ac6ab242a1c3a8eacfb323a9346602a8d18a47f2a8454c8aab13b628fc508923d8dda42220ddc1bb05693ece514856d1f661a1456b523b937e343c4ee51a389ee2eaa719ce331486468c52a523985320a4c183808e9f6718fc5148a270ace15b41e08a171f66287291bc0ab009948d64e58f63139148ce5b988e8a46328142c98a00a45f0d84509425d84ba0882916ca1d0b26286273bce77147548ae13b82eb052548a65378cd1136d4886910804ca44f1c94102871ea44b26ac4e48e41145947668ec8a7314c613f44dd51d9a3b2295428489aaa44728dc83489d297032e0448c40e586260392910c7530e9606d415e501b821a406a90fce07130546468c889dea43b2ca42f986b91027204c0c0521b80d2013290cc1a10142229a593cb270ed1485e4fb82c714214856355823d0d61484e16382df134548460c181de98ff29944fb8c7f1379483e0c18174a41b063c149520b8b4a48262d1804ca40f284c1b089f883f3))) (q (ReplayFast.packedGroup 6 0x159c5438d310a1a23bc5d48c3d1b8a288478d89ef02fa0b743f08bc704164a6a0bdc17b0bf60c6434c84050e2618fc2cd87331256261c52d8567150a34c447b88b711ea2c7c4778ba90a1a35642de84491d7a30ea399c5710c7e159c39989c9139e34c428688ef175237144e18f1b137e402c48889c4a01734c447b88b711de30f4618850d12be24ec48b87131de20b647f387e711ae1aec7de85f51d0223f2399c5670ae21014389863f0e6625dc4918a171e36279492e91e11ff31f84171908d11de30c461e828709ce426c7574f1b9eb609e46df82a30e6207d46238fba8e673d0c3898d310a1a23bc47a88f718622ea458f88b718ce37143998c3b0b7a3af637a84650c2d30ee15184b90b7e16f40ff8c3a9cdb11942de4c478ab60c9a573c27d0b9b427470491668b3717ec54c89db02f618fc2cd85cd12ee260c3998c471a61173653285cd0b360c6431f8a291e86467451f850d11de2ea46e28ae705a20b7450889f7195f0db458ac33517312b9e4778c3d18621c4c57388c90d871b0c9304ae7926a27dc8fd87d51fce4a6a464cf1b20b20d6c75e8a108b9b166c0bd85fb0d3218fc84688f7116e1ccc532908d11ea2c7c0ce91cf11de30c463388f7116e2ea417184050e263d0c7fc850d1de237142e683650f2e185c2de846515cd1cce90f89770a1a260a2e6c8ed173e23e43e9879d25321bd4736459b8bf60c6434c85650b360b8c16882dd05ce1ccc2d285a30b991cce46488f5163e159451f873313ed232631f8767195e13d4464459b8632159431f859b0b4a168c4cd8b150b993c6e872827920162b822e6ca29147e01343d890610dfe098c1b785cd07712c56532876911ea2c7c8e788ef1862319c5148ff9009a27dc0fd833f04f24a941908ebd06ee28422cdc5fb0c7e1da447c87d311ea2fac18c869902f62c542cd8a650c7e1da447a8b1f239e23bc6188c670aca28fc3998f1b13ed4276191900b864203c494e4b158aca18fc8c491a48b37299431f876911ea2c7c8e788ef1862319c2b28b150b364a6258ac63f0ed223b45cf88f5163e06748e788ef1862319c47c87d3191a2ea42b28ff913ee4a943ce8ebd0dea28448058a75238a3c9427d8f9906662bd41c9811315b1166e9528ff913ed05ee2fd83190d3246642cd817b162a28820bdc17b162a270a0bdc5670c7e42740bd8768a13b0b8c16882e71222464a0bdc17b213a47864888a2ca13b42743608ebd142e27fc13e82a303ea0d0c704832706ee04ac8fa509d86b60d8450b89ff1e5309f481b431591ee22dc4778c310286146c84e85c508923ef20bdc8f7116e159c0bd806100ba260c28685c482f718fc47a8b1f033a473c4778c310ace1014794817b1d5e0f2418a91e10b26165c2cc87ef16ca0fc495551e1922228ca18ac8ef18620c5447a8b1f239e319c47c87d317d62ea47fc8ceb254e47844f54f298ace18fc7948f42a3c30d6c50e8279206f3824151459b9542166c4ed500b8a4e1d845c180b1229a40dc77fc6c523c9166e2c785fb0d3218fc2cd8eff0ece1da455782d105ce478469892a89dff166c8cc858f0bf61a6480582d105ce45ec5088eff13794aa62c78a5913fe26ac2c98eff14a947865028eff1361464e2c78a3313f6269c2c98eff145d402e31f88f5163e06748e788ef1862319c5f58ba9080a266c5328a8f0b2e16642868f290fd600bc018831502f608143eb85f7039a0f2400d900b00e612e281bd18b07ee07e2794c8f5163e06748e788ef1862319c5d485972545166e8cc858f0bf60c6434c863f0b3642343b3876909ea0b4417388c9195f28b46018f632325232625087b11e5230342f086fd0dfe053c81b459b8bf61a648cc858f063218fc47a88f917d62c7c3e991e10aca23240ce8733147e4a94171859a8e6718fc3d890e51e521bac39986fd0dfe343c0268a11029e32ba0cec19d0dee1862952c35b14520cfc5cc459b91ea2c7c8e788ef1862319c47c87d31752163c94c859b0a4e4ab49528a108b3729d42cd92a8a55b163c293918b07c24aae3ca8616a553299453a91c50b3a13ec7cc87eca53323e43e988ef18624aa28e2ca65079e4712464c4a123120b8c173896f1192256a8c4c05f00b618fc74481cb02ee067c4b39299231225ba94cc05f00ba4a641ca4c03980627ea794c4a10f6247943628f28a0b3439413b836d20b20c8494ec1f500814a6602f805d06b60e5c4b5832b1731478631f88f5163e473c4778c3118ce2fac8d289f71e3629928e7c0130022186a8d2c96305ba3c328ccc5fb06322a6474cca1f162b1b0415181f5068617b41408b991fc63e3c193812b009923262a08c0c863317ec31f929d162a473c18c425d8c7e0f04464825c8633275454d8a93125e254c4c7828314be3a6447788ed11ee23e46188b9f116e1f4c553856712222a2451c850d05c63bc451191990f3a1bd437b8319255239b218cc50d079e0c62736caf5066639b456c519984f20d041ad925320a62aec078816523c13a6652f87670ed246948cc84f50a2a0b4425789b71cfe282a58ac9d5153617ec549892f12a6263c34c84050c7e4a6447a88f711f22fac58f8aa7162a2ee43e9856712222a2451c85970b320b8c2b68a5f254e1e5430c819d1d324aa66758314a54f0b8c2cc859706c64a8c3f7831502f6081410587db039a236c00d52998b1e) (q (ReplayFast.packedGroup 6 0x28fc54786ed063e27dc16c8f7711de23d447688f7186230f46b18b1f173e2bac45b8e6310e628a41f08aa71fce13ac93f879d06b60d941b1859b14ea140442b87eb1de21f7a2cdc27d0ec217b40fe925489d7163c8bd87330f32148469f84f0863f2a3c51f863f09d61d9c3b491bd09ea146c28082bf14220c7c4de44eb95561bb451f88ef11ea23b46188b1f173e09744398c5714524a041f0819904f22a9c275858f24fe1e74175835b0b3633bc15944eb84f212b47c9803f1ff20cf40fa8f1b05d60c9c09580b324fe45ec29084ea863f29d4044801f1d5101d62fd8a990bf605ec34a8693155a042418f8aa10c7e29948ce88ef11ea23b46188ba9187a358c58f8b9f14522aac4398a8f0dda398c51f89f705b2266c4ac8935154e39ac7f387df00ea45ec53a879d10ae403c1b187ea80eb1014263807524fe17b484840758dda398c286859700e90c7e5508a990c7e29945558a3f233a2a3c37688ef11ea23b45d48d63163e2e7c646887318ae28a40cc8ab5006e45ec049927f0f3a0bac18f4ab584f2066455586ed1cc614344cd8959126a1014263859b0f3a31ac03ac599097235641e483f110f221fc43b8249049a1c843df86b900ea1f7a2cdc35b06c22844175859a8213158c0bd85fb155a1a5431f81090b1e16842d185a515422ad454c8a6514ea3d8c47788f511da30c461e8d63163e2e7c63391cf10ae2aac3768be5147e47144fb804d201e0b641118fe71cd61fb255acaad1532299453a8f6311ea23b458f8b9f191a49fc79282eb01262aac5148c57009a06641bb82b282132a842fd8a990212299431f85fb02f61a4c55691e503fe2ad453a8f6309f6470c47788f500160f3c1e48ba91ac62c7c7cf91cf15561bb45f289f71d4a01fc5794ab5955a46243b387690a2a2ad48fe8c0300ca0b644d051898a4e23d44768b1f173e2bac5558873147e27dc1f082d923164a2493f8a1101261e641544109a31228a2083c10702120a528c4c5fb02f61a5413c85690aca479419f818f22d5459e1f0861aa15b05a40b28fba9fa70a049234e9984760c8a64cc853055907b60f6832083df383437f81ee877341841b783b882f732640bd8aa483bb145c3b3417b83ba18fc2fd817b0d1e32642b3856d23761d9c54988ef237629347e98a5e9b5710fc59c4c99993207740bd82a3144e099c3608343030532662fd81dd02f63a6431f868f0ada32643b388ef175236ac50a8ccd142d3f76030805d0b8936ae36082a30686099c0c14c998ace15b48dd41dd954e0774556472984fe36aa18fc35b05650776514916702f61a3c31f9189063e07744838c1f0ece1da428b918d19320afc4f582d9058e28cc50281f98ec23f720eec1dd16c2366439480f303f107760ee90ad06b61e7437585ed2327353401d8f92863f42b418f817aa313158c856517180c2016c4bd83eb08250c7e18f8f92a2cf05ec3478a52a25f418484e50ada15a2ab2234c46d08d2321a856c5fb02f61a3c31f8a9914a629942889081a1021d9a0eec1dd15590c7e362831e83bb07745534ff9867a063c13c82929bf3047c3e441dd83ba28a20fcc5ed1fc607e4026488f82ee42b2110c3cd145907e637f81f88307060c0f982208b1b0c240ab83bc83bb17ec0bd868f0c7e077435a86c51f2647948dd876711de30c454c8a53183229920eec5fb153205ec0ee8aa11f260c7c0fa803f111d07760ee81fd0b1e3fe46fc858c9ff303c40888b029f7731f421f86b09e0b03c42b04df9887e1abc35886fd0dfe44bc3a7856098fb09e463e804083bb2a840bd81dd23ca15940fa888f84ce223c2f68183050239bc0ba86eb171f06640d591fd22a5223e830888e947b1d3c2ab831c911f060c11041dd8aca223c0ea81dd20990c7e19e8267063d223e13c833f063e010434cc0f11bf10c7e0fa818f044105ee0bd831f1ff21b04552431f82f62a947fc856d1ff224440bd8a270bf61a640bd8ff922ce15c4202871322e227d418f9041151a223c13e85cd02660ddc02684410dfa3eec0fa82a2863f05ec7fc85fb0d3215c48b889f522ce10143898567151a223c13e85cd063e0ddc1bc874f1fc60132447c9d91e0a2a5c0be8a3d14c62a7c4cb8933141e496c5c7819f211240d41e786f51096214461e88b70516139c25a888ea2e33d6c3c982a30e6239ba8b3c9110b1e159c8b884af144e0a8c1a181f517320a04737831f064e03cc7df4ff982f62ab26f8c07b018d0c7e1bc8377009a110437e831f0d5d2d862f682811be123260338b99087e418242bc6f507de185a2cdc76105690c661b78371009905ee0bd856d0bf62a640bd856d063205ec5b08aa1063205ec2b182730b3617ec34c856b0e2618fc7fc8385145224d44cd89db119227dc8fd82dd0fc21da44778c31187a3abc7f3828b050e113407e885691934a0492c88c8a1371d847ef505980360732805c51b12b53fe67a189351336276c51f900b13ee47ec7fc500b947e4a0466f89bc9e3709e419f909c8b3705ec2b58aa1063205ec2cd8b618d8a3e4a2cdc5fb0d320c640bd85630c7e28a43ca89db16c228fc2cd86fd0dfe01341b8927896c3423484488f50e662c7c5b04ebd83fe01022cdd0610502166a61dc05d00be0e52399c58f22f64a54508459b9f2607d462386ae82f70c642fd87130c7e05ec4c5892d13a62a4452e8aa10ae2) (ReplayFast.packedGroup 6 0x3f8a848ce0d1fc5423e4c5917112e53fe67fc8a48a00315548ea4ff99522301c5354ea9944228646038a1491fb297452a8c7114811abe2f884ba8bf7244c268422580ee23f20bdc113028d01d62fd8225152608942fd817b0d2a01d42b386af0f72287c217cea90e650896112842f1549357e5d48e56885f01d4754842e89d717d447e85f2844b18fc03a84eb044a3fe42b682a30d9e357a7fcc42f044a13ac03a863f0ada357e4f889b71792297a66dc51b0a2a29625c7c471094e11dc355482180fe12e2217c0750ae220845bf85fb02f610bc34a482182f613ac03a856d0ace1ee439982250f260cac8c847338ae241743c94225844a357c5524693920e1e72217cab50545097666d8872844b17ec0bd869500ea1ccc11286af153508966af825d0dda17ec0bd86950d2601d439985670c7e10bc11284f50a761d9c47788f511da30c46b18b1f173e32346338be518ae21cc7fc8199151229bc2c98c9710ae0fb43ce8093164a0d6c8008a0a844b357c12e85fb02f61a5434980750e66159c00f8224885f159c00f852f044b2a243768385037e18fc2b68571054607fc52f850d1a6223bc47a88f71862358c58f88b717ca473c62b8b8f090e129c39285bd08c6089421746af8d5e20827fcc095142d357e03a87330d5e17ec0bd869500ea1ccc410c2a30d9e2ad212ec5fb02f61a5434980750e66097455146af8ae22dfa12ec9311326159c31f882104ba13d4297876722f229c447a88ed1bae2b941f683ef163e024c512861903322c948948a0c84bb20842b38a8b0612007c31f86af0d9a2b8c0a880ef01da021c080809314c234c447788f511da30c458f8c8d04ba185c64b83e114e210cc5ea84a68d5f18fc1398a8b0ada15c41518a6104ca34c447a8b1f0c32185c0cc83e103be10cc0b28471094e11dc35748218dd60a8c3678e6e8e6720845528733104201d42b8905d14451cce4108a9b0bf605ec34a869309d6208455180750e661ee43c986b523e6007c15181ff13e228e47bb82d911da23dc6af9153197e2e7c45b84f50a5e00440048f5d951229bc2c98cc3201e3bc43ce8cad86c63672410c075104232b44b48a269d5315cc5714df98436085c0ef4daf8b2637726afc6ed0c7e23bc47a8c311ac62c7c38f8487171f18fc376825d215d2e0637685f5117a30c45a688e10c2e36bc38f482189d601d42fd817b0d261a5431f856d0546159c0ff8d5f195a0d0c10b8a25171e0afc17b876911de23d44768ba9187a358c58f8b9f170246dc4104b8f803e2e3c0ef4d81946e0b644f74b8fa36e2e3c5104cad82f601d42b387b90ae6382a410cbe51282288450e8a13142e27e430c83611bba0684656425b8d9e208412d8b070d6211f43874d5f82f601d42b387b9054615cc10d8e0a995b31ac95144eb80ea17ec0bd8695162a13aa601c4af216d13ae2758aa502f601d49488d8a97370bf41a582a3031e2e6a275c07509d617ec0bd8695162b0bf40c2834b17352bce0c78cac956b09940c147338ace01d2275c0750ace15b403a817b0f72362c2758a231e8609e44db8a5f217a146c2b882a319d201bc7ae44eb80ea05ec3dc8d8b0bf61a5418185710546063c8268a22878b423c175816919410c7e72f8f9280eb17ec54c831f00ea05ec2fd8aad0d2a18fc1e28aab09d647343b344eb91da2e7c47a8b1f15422a3c8bd8a750dda315c2808cd9156a1e721e2c17b063e1ecc03a85fb155a1a4c34a863f0e660f143b38a8f0a3626f21e2c63f078a2aac27588f511da2c7c5cf8aa1151e26f44fb8aa70dda315c16f851b0f3a0664514835b0bda2e640fe8281065605d40bb8bc689d72a8454789bd13ee0b7c75688f511da2c7c575887307c213ac5e48a648e6717ec0bd86950d262ab403a831f0f660f1431f852f13ee1ccc3b482c714223b0405785ab0b5a018c02647338bf605ec34a8693063e2aac31f8aa10dda007c29788ef11ea30c46b18b1f04ba21cc1f08aa7145210cc24384710e3e1ad403343c585fa0f143998c0314511cce555863f15421bb48ce88ed173e1e745538a2906b62c52235c27b08d50f163998aab15420bf414184c7080a06fc31f86ed126a25644cd8a8f137a165c2cc851b0ece23bc47a8c311752358c58f8e6310e6315c0cc8af314220f145148a6518073fe47c94af384ee1d846af82b4878b146c16981a1078a1fbc0178b65243a0f241f84733803e09ec2358aa10a5e163c257863f1556467447788f518622c7c12e8873130a336a235d1392262460218fc5fb15322a8403a817b0bf62ab434986950c7e11ac39987670ed20c7c2b1919a863f0c7c4de851515e51cce55586ed11ea23b458f8b9f191a21cc62b879d07c206645538a2906b61ccc53a8ab51e4a2bce2b18a64956b0d6c0cc8093054a40045084733895e168429384e90e921d340fe8b991192483c821446b8ac605ec03a85fb155a1a5431f8a6508d61d9c3b4919b0a2a26f418fc06514220b1c18f89f68b3706a4890446b82f6299455580750bf62ab4349869511de23d44768ba9163e2bac4398c5707c211ac18f89f70b3629d43998f5513791cce18481570a82007c077806f1f3d166e2c7899b12b216e426385272512462c0498a11021206846fc431f85fa36045144109858e0aa203ac17b0bf62ab43498695021201d454c8aa10c7e2aac49a89591336)))) (q (q (ReplayFast.packedGroup 6 0x27e4376859316d63772366ca2914460bbc3664f419452288c6a98bff0efe3d042f286c70c0e18241eb8177171e49d412d8545144a059435686b10dd611f42018439002a10b450e8a191426270c4fc859304aa37745cf8a2113be0b54326882903993d062028a291446354c5ff877f25c2096c50f8a251442284c4e186411e82483a970ca2925bf288c93acd5324e9495e92b89dea5bb1794363906284b70c3c2a287870e922df46a9857305461e3c3c5825b03054b6e0c3874f16754b664f589a113ba462604d8c969bdb26d44d189b30c82462430c4c9d8eb232725ffca290efe1e7c95689111446159c96c8bff1efa37b493a51658bca4b5a7bec6c10f3e1e4c15182110ace4b6410b873f0dfe086c7be8b7d0a8a06f43c087490e9a05d27bec79f0ace4b645ff89111ef92b063cf8ac10da20a8c10d8217114645943a352d98ae215cc1518c2f0f26085c251c7471182128a7beca17143a286450989a513f2164c7be52d78ae21b4457f46538ca6276a96ad2d50ca6192c4eb52d5949e19344e35019831a406294cc6ed0c964a624b8c07d058a25c2969c543259d326651b8a2f13f6269c5158c9913894b462a183070f1141f63ad854320f94b2630392c90c114b3e1878788a59b1d2c3a4856123ca114436a860697e74af416589a082a71eac29f84a10f021e242f0874917e6054c8f28b3d0dc208543a352cb831a2cea964c4511db54b1e1878782a58b36742e252c3861e3bb2960c75b0f0d17263d5853f0f1217245f94e318f5e150c71845d78bae47dc21d45c98f5612842e480e323ee3d825f9c7ab0942178408591e502b2014c0288bf3257f1d1c3a286c50e21370e1358dc2a57b0b0416289a6a5772a8429885450fa14ae6080808ea56b0c3c3c352b180fa3ed293ac9df1432285c50e8a13134a495e2c98f78a407118422c87469d1b45ec901477f945215b43bf4e5f843a1e4a3bfca290ace28a403a877f0d0a3f5c5c1875923fa1de456082a3043639a45114b83a3ce19fc34386850c7e289451086ed1432270c50a8a1d14260fac247825515e72b9446f8724931b288c363928c8f1b2b042b88f5a8eff28a42b38af3145201d43c6875917061a4434691fd054613d43bf87790a6226345124b838f1a12bc03a8759170628a472f868b24ea14b407a84e908f23a34811ca1f138627e45098a211e8348f45124e8d91861e8c74690229cbf01d43c6875915e647f429892b08f1b01d431f878d0d221a345108a2521b6287a3c6cb83145201d472f868b1e8228845118d530f193d0692b8a9c9cbf3d045104b839452159c03a8e5f05f21a445c1875b15e628a495a8e4d23fa13d43bc82a3131b287c4c68a20a56f0f346fcc48f00fa050c624498d942e28740118a150dda0f3412586b50f2637e40cc8c5711962ea425e898d13bd4ad650f80751cbe1a445c18a210c7e436e71986ed11fa4ad450a83cd091e436c50c52b5948e4a0453448fd9482295452c8d4311f9397e5c18713053a2bcc03a8a290c7e1a5c2028e5f0ace4aca72fc75b095e49d429680f509d211e413f8dbb0bda397a959ca1f1442483e50b8a231aa6277c48e896b1432270c8d58a1d14261bb412a82d509ee164c15191a31ef240e40ff83cf0fc61f6c402801b039a20ac4148ba9173e3234752900f014a325a712c5451c492e0e03a8b830d1a28925c1ca2100ea495c90780751c9a2bcc5c192b1943e277c50b89c3142a287438589a4a4af01d47a0920f8d1628927a0ca290ace3d0450f5031879a2eaa7a0ca19142e28549078a1c95e728a403a863f0ace40c47a0869115e6495c5104f419e82288292bc6ed1432285492b8a1c95e701d4182869114521d648fe85710ae60a8c2988f5b15e54abe2c98974a1a31bb45158a2f24ae28ca72fc57108891b8e95688c30f460c042b986e3054643440478e5e9e833d04511525b8f42496a94aca5f14de325c544503180ea28a49568a249e8301d451492ad252a362c6a9877b144a1b343c6ca1f138627e491e8a128d9b354c6c592ad04ee35543a78f410d9a2b8c3c6904b052a058c0429030a55b1e7c8a782a2a557095462052a985860b6c4d148b9917240d2590cb211c394a9e54c8a5314ea49f494052a58dda2a5285bd0b713794a8e23086e897032a648fd8b80a537179c6c14c5f84f6317c3aa816f1bf132661f5819f19310e361c68616a1c709ec87152999a0631c452a5295895e01d43ac85b0a5030f3427c8c712156232a92dc53f18853d0613b875b036a2d547a0812f231e0dfa3e8ca8f14ea13dc5558a5307d6123c3e850c38eb6355417790d1218535563ad85b09933355404d82cf193222a2923c5431c49430e92390c2a4b315a4048525582ae150c0769067025e0eda636c3cd052a0a4c037817718d9491e0b19030a43b09dc8869200a3fb12bc8fe84eca41f164c43e4b838eb214a42578b8323fb13a402c80f4981313ec6048f9ea3eb0b0c4fa40f581ea15828f0c2a30aae1b3c90251d5969a2182112c07f0449474636e818b0c19473651289c3199e284a8e2ca89028626da8d6c1932359469651c82cd1415467650289ff13ba395c4d1519b954627547a58a38a33315a47b45191832239a28c6c44111d546261f68b2486af2bf41088356a2e3049409780eca2630bf48e8512184ca0eca85bca6514ea3d544fb50af8bca) (q (ReplayFast.packedGroup 6 0x2a2c8bc903909ee2a744c98931037e23f44598aa31a2645d44c88a4f099e0f3420d88a1114a30c45d48ca50be62d1c7ac841104123bd2689c00122f22a2c96f825b1a2626e212dc69104b53a1e1ad8f291d7123f627b89931262341c6478e4b099e293c97683ef07da1a444dc92f5061e15149608a0c90eb00043b28b8314aa29744918977128e29645168a5b14c219042c986ed11fa101497b89c924ba0b5412a8f490d7221d443288e3120e1c94807877f1b3a050489648758dda3d2435c86b704aa0b54320862d105a340c2fb8e8710e6215c1df83d110de21d43f5803306ca0cbc6204f499e921f5297bca610dda164c3208a2d12ee248c34892f3120e20346838d0310e6215c62b83ed03324bd44ff875b04fa0be43c382b5057213d42a28377012626ac87e82d70286005406552f586c20b048b052f39bba1e744ff92f186b61d6c17c8728a203050c03e8d5f0b7e202c4bc80cd023a4402976cd211cad41a64ea82d520d14bae12687209ecb004c00780111ec94b7e4fb80010eca2e0c54787b714ea2a845328a3f126a25644cd927d15322aac8bd84f70c8240e43e88d791b220fbc1f68841191e340c01b8c5701262c940cc8a110eb609f47128eed057226f48fd82bf1a214ad62a286912569364627b86411af20fbc45988e3120e40cc3bf900f0fd636443ef521993324a8a000c765170600048a5c79f0ae215cc82e8c2f0f250006000876517062a9c22086fd167141d60998d99154d22363ad827d20ea0af2000c9f70eca2e0c53a8a8f1542299451f8a9922f62a9c0008a1122322d848a58d988003266c4ac89350e260002248c2c124310006160836109ee21f497588b3120e16f45ff877f0f3a1bd43f5888d09223e6c4498aeb25be00048b052eb9a42341c6478ea506be40d426781a1114d452e079914a9e0b1a2c6ec4225844a0a1a76fc4411e0a4242222c0f30ac2114c41a832703fa111268cc53f0d0a1e2267fc45124292fb63d5853f09421e248228d7291e714fc4794b839706289a5cdc5e51dbd2e0e5c18bed13be28a4371d1e71aa62e6c3714bed944203645c18a1913be285c50e92ed25d6289468c8cff0dda424c5f681990126325c4528b1f18ae18645148a1f0c7e4bbe96e8a22a5db286450b8a1d09ee284c4b5891d01b2163c4fc92eb144a1bb41b0879d120e323c6818c9719a23aa426789a507de0fb482a8b251386193430c52eba55a28a26f4c3051bd14b9e35a873e97072e0c51352df95d632341af88a7099d4b5e18586910f113226644804c97072e0c964c5671451406e3c087890eb60c4268ec53f094234740108d729f631ebc7188157061a150c6c5868d004a419c077804d0122098c1b9901a9b870c2c6e14c898f561a2c2508c889efb09849734b8394422e0c5148d5314453bb63ad8fb09b170c342a28fae97074b242c782831efa28645148a25142e287450984f725ae4b7c14e875b05f6362c5c18eed25672dac5114d8b943a289450b8a291432163c50f8d8b12ea190482a92b2a5bf1bb44b5891d13f20d841608ddd120e48666838c8f06be0a9c1549219099d4b5e514828325bd41562a2801f0d2236942da8131024e2d2a7d8c69120a93df6964858f143228a450b8a130f3e2b0450f8fb1134a3df443e8a149f63287450b8f7914313df63458e251efa288a560c79f0cfe2b047d892d6a58f1e7c34692c6a5d33a94275445b88b6129a973c68d0e7d4b96132819112c94b8e1eb8040a5c32b2c21d52c981b2289a940cdc524ea208457a52758d72499e0bf85f4a1a30a048684f6f89f63dba851c519214544ee02e913a824304844734b4386922d0a638c64518e142163449084a2830c0c8a051fd8e2647f265ec75f197938f62b68e3ca29f1e948a78d14a2c30aa405180a122c117ee27b85faa2e7195c94050d1a2ee45ca7b7c00b1edd34e632090d0906f0b5c41b48b9858222e22ebc50b1a71174e2e985d6a43b0ba490e4ef788fa3bda8abc36f24cd44ee002913a960307f458047919dda455a090c791024140ce27b90329ceb0bd473a526986de49a20cec647033946e63ac91b8976b144c5da49798a1e25e26a7c5031a9d38e671e8e3883df00ec0f7520f89f2301a8fec61123e506ee3af81ba95bb1d7456e4cbd8bd632f2637c4ab18dd4746321876c9dd311847744ca78bce329a721c7611c852da63ae8b689e131ea47844d4d8bda35325f9c38517e5467e2f391d0957b0a0c55e50f385d2467a567c75f159d430613d90f299df1d6c860434f8f520d3a270c4e119dd410e10f904292cb0c244b243d39de60f4a86dc725215f16ec1ca4fd580fe3e7a747c05d00be0e5a738c6c71d1d2ffe2ca813b0b7d2f463778fd50c311dfe1b186f70f391b3635f90ae81b328a451185670d9a1d6425785b10efe28a45ff8a230ace1b343ac8d5301b247f45b584f50a62287c5128a17143a284c4d289df256e28520edc14301eb01f41e68c4881b312bc3ac85671aa614b427687870f0203d4238843f21b62f4473890c901b20c440ed82a30f1e1e2c0c150db8eb217943638eeb1e83059c6dd46cd97fe28a451186cd0efe2dac5128a211b17287c4c890da96d7179436392c88d9b288c514877f1e82362c36683070a8a1e1c151878f0e9a062414946cd9452288c7a08d5317fe45a451286cd1442287450c8a13134a) (ReplayFast.packedGroup 6 0x452e801925322904516871b09b91f066328614851b25dc491828c89bb45a426e471b9a06341c52e89e512ee248c21689ff10ae185c1f692f489bb29642c98a2d1356050c2df88af173e4bca04cd1f905f2300a00cca6115822992000c7651706000400c8963127a24644f789e713ca27ac4f089ed13e6190427b8e9d0b2635e404c88b31de2364204cc3ed07de13dc48c8963191e340c64b8c570126066459289dd0eb609f430a82b9137e2d440ce900d250d006600092df0eca2e0c43a8019152224ac4c38a6b146a2a148b692a5152a02644e8864d04aa046447189070e4237743ce86b51526281c1ad828f84fa0a3a08cc2550c9a40e427b8d211082323c26781191212242c6b188b70e4240cc273828d8fce089e46b86bc823313dc807877f1d4a229a04cc099120e37743ce92f1140d026653584f7130e24ac5488d07191e3fe4267869107de0fb497a8a070eb60be43c385451ef226ca036d02b0fa60e5200cc8750002006451b8a2f1466247c4a1896f147639dc320859309ee02644e2817d071622cc471890720661e7411386b900da01fc41085bf113a03ec146406d82fa13dc2c98d7907da0fbc57a87e70fbe2164198806d15b206744658c3d1d4e1eea036c11b0232325c454806d0f75089e27b86410faa1c7c39088bd118a089c1288c8d1772325c410811b1b390e2e32084f70b2635e41f683ef0c5a34846478d0324ea13749408821192e06743f18ad9013e1f0a04cc019145e28dc0008a3b0c8221d451984f71cee164c6bc83ed07de34e44b7891f25be1d945c181bf013222cc471890720661e7451c835b04b6269c03e85cd07161c8435c87e710b20cc43e58f2913f50e2e113838b0f81173609f85be871719040bf92750406231c146c847051902664b7891f191e340c64b8c5701262c940cc861513f5006643a8001003224944bd894914da29a453886410dda0264247850b04961adc1c588b311c61c9403b85990b2e4a848154077920e238c45980770b850e2e28583cd034f348425b4099800200645388a6d0dda1904534887525be1d945c181a710ca238c483809914de272c16a825521123d243928a010d6a09f4147835b215e1e72147d2610b990266521828f013245a2147ca691486069c483828f0b2e06fc47188b310ca29c453686ed129225ec1c58141065e171424383e3135a0b5c38d8b4687c71a4400f854525c10e2e53485970b3229c453686410dda398c4a4897b124a40ac39287210b761ae47ae8d9d04b60d8c4d682d707290a3e5388a6d0dda37743ce92f11401069e5388a6d0c8225ec492862d105a210493a81a713960b540be825509ba07341478af50fb2344400d41a794da29c46818c570332290c34881a7003e0c3c0f281e7042a0a8a0d3ca6925da26b204cc25b14dd006643a800125be02640d3892d12a22a1c27b8593207200644e982550cb20e2c49088b311c60f8c8198cb50de61bc448a4921879a05f47e4438b93a6196412a817d05aa164c81c84f713162544496838b10ca22cc81983e30de61bc448a85f5117a23144638c8d177220444198847039a248400d807d20123fb4742492193a60b544c58951125a1f5c3ec87eb15ea04ec1969222922b1ae438a8547083704ec2e143e3920e238c32c82550b26403c3ce8725199e0d8c35c8d9c8717196412a817d05aa18b4416884109ba40140e6807d00363bec3ec4019950e164c81c84f712a224b40df841b091e195c00c88b311c6241c81985c3027601dc37986f10a8e094c35c8cb480ef1e741c5872480330f346908885191e3d6425d841507c601dc00c86478f761f5a20dca870b261d945c18a4b1536096c4da88950136024c47e8a08834f1d945c18af90132190443a8765170613dc7b281a70c8e164c376903912ea106c459921f1b21191e5fe8bb318cd106e320862d105a319c20d895f05aa3c3220dcd0318ae06646478c970126341c32084f70b261bb46bc83ed07de4bd420d92ed1382267c3ad827d05f60ae220dc2d504aa05f432084f70c5a34844168841200a4a040e6807d212d069e43a80990c8213dc7b287651706069c20d88b30b261bb481c8975243e24846c8441b89ee19043168885191e340c633908f16da106c64b887318ae024c1f68199164a18544fe441b87d626520d3c8750132190427b8f6500024b7c3b2841b1166191c12d85930dda40e490f8d91034e225448a4b4785ae1904390824d220123f60d58614912b13dc4bc8f1909a1191e471864109ee3d948fe8be50b2640e44978d90883719043b28b830c5a323c633841b04b6164c64b86ed0126323c27b86411a062db430b8619033218543238e071bfe2f92323cd0325da37b230ac75b04fa331a20dd1fd0b26263c64784f709a2340c320861707da18645b6862d18ce1a449768b25141626dc3ad82f91bb1026643a92df00021d945c18a9d22f2106c4eb817d0c8e18549078099168d185616a8a8b22f240e427b899312622a7447e88651166241c5518e870f3a185467588d90896330a30ac64702fa0b5427b87d5112a22f446288c7065a32345dc8833108e133c6e28d110c2a2bd484b915491fb191c0be82d509ee264c498862d1a4220b44208d07191e340c2fb8dc5200a325c42b83c900fa024c97a8efb137228343ec82fb0eb609f400d82b90332455220dc00110ea))) (q (q (ReplayFast.packedGroup 6 0x2e0c0388daf120e046405f89db0c9a007205fc5930f3a2a9c5558a11137a0d6c2f286bf0d9a3e3c44a804d012621d200ec90711c622cc00e88e317ca13dc48388b310ca164c807877f206601dc81c893513b625644de84892056367419688da80e3001c0018907003200043b28b8300e236bc27b88b310ca02fc3268915122e24ec4cf85930e3502fe48388e3116600742c98f79120e268c3ce827d136e0d6c81b401d97ca13dc2f780bb122a0b5466782550b26403c3bf90330e4a40e42448f6500921fac46b86bd005a139c3e78178800f0064001890700021d945c18007003a278c05289f70c9601c204cc35d049a0e5200ec0070006241c00087651706164c3ce89f713e20d8456085e504b602644ee40078002000c48387651706001c00e864b00e2025c202868714222a9c3ad827d25b63172038cac122f21e747438aa2803b001c00189071166219400c80010eca2e0c05f807102860b5c03e81bf09ee17bc3b28f551126227464687f11e0e0ea480480cd00b600743eb87dd0fd62354334824d09230d8c1ca40bf8002000c4838daf0eca2e0c08c8ac115ca1a1c3ad827d085a1eea003c019000e029627b85931af5001e00c81bf0006241c459800711262d3464684f71e0e02fa003c7651706000400c80031166241c00384f70b26403c3bf8e071af23d941f787ef10e2029467643d38eb609f415a4119942210b452940a58006164c00c84f71af20fb447180010bde0f041e980a51546293c12d8aaa817f36bc2c9900f099e381c3bf83ef0092416c30c4097a2f63772003c1bf09ee01c403e82d7028602fc449889d169a32343f8871d1e0e001c4bc80cd012e191c00e40bf9eaa01c2052cac1118a2a9a038c5931bba1372001c01900021d945c18d211a0e323c681800300e202fc4e2864d014a28ea05fc63f146629b451984f7145602fc9618545061e1d2c3a690550b26325c267809307c228e430a8b4b0d9a2b04222815e817f28cc4d385931f9a27ec3ad827d05f2300c62e8a3880e328cc27b896f123e27842c98c971c96133c51583e100e227147aa89a7085a27ec16180a3033e02841538367114d01c65158685012601c44d38615014b2b0451f40718126026c3e089fa8007323c00c80010eca2e0c0388713014a27ac27b8593192e392c267809313c60f8434280030c9a26fc30a88fd25b1000e64789eb0b26392c4f18919127a258c3898d030bde04644df8003134210b491d400384aa13dc6478593099e0fb41f78e4b192e20b4690814305c2025c80687d9108a000c0e580bf0975046664789eb0b26392c4f1868509ee133c1f08c970126340c30a87c125b102963b28b8315f201c4052864b0c9a00646478d071a4200042f784f717fa12444af8593099e0fbc1f692f5122a3d5408c44918032323c27b8071014a192c31f871300021d945c186130922164c64b84cf01260f8430a89fd0eb609f43ddd2db18ba293230ac30f003e15145a58f370872057c1eb8053094d184e00c80a51a4200043b28b8309223d5426ec9a30bce0262248c4f70582323c68385931976184c26740a5814a0a363b28af91705029600c8071191e00041468a6d0bde137408c8491014905e63eb87df003605e40e640a59a06245412a82d5191e13dc7838d2117fa20b42f784b71d4a1c74490886f0f761f14015813b0fae201c00d80a503963a8c422449189ee34845fe8d070582431c4af849089bb34847aa41199a4213dc5fe895b133e164c08c428d8032323c53687651706000400c88e90d0e340c647828d0eb609f421692db18ba325c941809309b90a36000801900e21c4c27b8d2117fa1d945c188e9051a1854572c9fd04b6282a248c59306c2124230acd03191e13dc7838d2117fa17bc25b8ea50e3a21bc02e861491d334847aa88e894db164c90748e99a4213dc5fe8d03191e341c4ad8593192e133c04983ef07da4bd43e089a290df1eec437800307a612346a288e894870f0420849218bde000a48ac9c7085a270238ec3ed0c2d18566818c8f1a0e0d7c30b861916da0fb458e44dd83321852038c0010e3a1d945c18af90032323c6838d21000213dc5fe807109ba0a32462c67f173501c600c84f71a4200040388ac11eaa26e2038cd21155631fc33f8070915f03c4194487581e6223238ec9f3158227da26ecac1132645e472584cf149e0fbc1f6842d25ea2832146cc8f1a0e266c8bd8e8d099e10b41f783ed25ea2842038c3c117362a9a00cc00114ba0064038886511c6241c3768a2d14b2006426e89c90c9a09543928551051a10b46d789fe851b296451689c904aa1c942468ccf13ca17bc912832d0519137626e8a5880e3000452e80190dda000400c8a2d14ca01c452e864d13924a64520871310ea1c748b4487594b2297432689c909ba24343e9890b116e4a6452085930e2627944a389230e3626ac38ec25b14bd1c6e16b81430b861c741cb8395065a0cbc1b28cac89bb164c979407180021d945c18a5d0032210494c8a4114ca1a1452c85931a0e28b44f285ef09ba272416a82550e3621d4216916900e121d64e482d513fe4a1465d407194b2164c5168977124626ac0a18071065a1f64146c32f05191f6624692710b7d01c6038839710c22e7c572900f0efe229a38dcccf11be297c5cf85e50d8e37743ce860713fe0d6c1eb8ae689bb) (ReplayFast.packedGroup 6 0xa8c12283e102e509168f98a9314722a6c4c88617184a2a248e28e3f0b8905ce2988759237213cc059812f24d903d63ac82f9078a05cc32380f482e7136c47e40f58eb20be41e284af110e09f429684f30162013407a843d20ba05cc62340f5890a15c4254401d84a21ce40008759095e007407a82390b1e16b405984ef07c2091454991f30c26241c68186d2848b47cc3098907121624346908d03116e1f4c1228ba708be297452d887314c1117e8f9845f0e3621cc54589f31cae26e238dca87136a395c4f7445f952224ac4a78a35150a2a544f689b30c2e143c38d42458c7e185c54d4239895e13b479e80b30ac2014c58540f5803a1ce4128858700021d64257827d110e03d4122864706ee1eec27280010c8e16ac010875904ea08e46ea877b0e66116c219845f07bd1eee0b782bc84730ddc13e878707a618fc0cc823920a60c841958a3923e62a6c4f891c50c32475483442758b1e28e45498a89154629344db90a313a90916257888704fa462c0b781730f760fdc88c82450642085c13a47bb8eb212bc276827d0d2e1e043c3878f05620c8207ac00104fa007439c82510eb20be43c3869114be03d451c46478b5616b402643c584fa0ddc4be40f5878a2a4c54489f1149a47144db8e3f0a1603d200ec2510e72000400e864714722a4c8f98a0b153642244ea46d393122a6a00ec001061e3274348801d0eb23e0c369875102d205cc3dd85ab0b5a013415185550f1e1e2c8f88f508f830b0415447bb895e13a42768401015a1e3c02a838106411ce62f386d28dfb01f464f46e393ba27ec50289791345184e92986128da724dc00046cb8ae60a8c36d8e108d87086c0cb46bd83fa06d403386ad07a61104121870e8d3308740cb469386ee43f210fc21f06b119a610f92a28ca702bc39c464784fa393417d8eb30b564462322c52d0c2b1a443c04251806e000204dc04b057100de3ac8c78803b14c43ac84af1c9a02bc2d5840109dd001e00e831c8003001c0008a751aa629ba003c001006e24445508001006e24445328001006e2444547809b00020c043b28b8304f20cd414a803711ca001c48884f702ca0c9c95c8d8b1532094452943e3a5720ed60b2832684a31914636409b800200dc4888aa7000200dc4888aa1006e00044888a650eca2e0c57c803704a2001c000891109ee1eb44fb8a9922f6026c6c58a531d1a0f3432288a122fa35ec618826b0d1a1bac97385f284a31d945c1800104fa0db4361912e806f00dc000876517061b8c5508251195e2a9a128c001006e1b8c0038a6506021d945c18279066a0a544728a9922f62aac508927d0c821f441da825102ca276c190819f06b6391a1dad2b9137a2b847e6835b191e1a4a19cc36d1731026e5088f6b137900de01b809b1512026c52f80010eca2e0c46182a30432026c19c812106b60c342c984f70c8e241c6908c8f245239d219cc4f70f460cec1da83bd06b604dc2c98c4d0c8d026e0008d53006f001c5328a8f00021d945c18aa113ee2a6449a917b13362564555927d12ea294c01b8a111ed626f4186809b13b609463488a650c2a41543c383e30e96261201bc75b06da0bd460083d30126066401b8d7718ad001e00087651706001c0c688e4800f000400391e70eca2e0c55385e50d9a1afc7c7804d06e22322003c00123ce2a9c00091e714ca00048f38007154105e63649260800f00048f38a8f0eca2e0c0038a1124fa2aac4ac899b22f624d44fb809b13b60a0419c409b89ee0b0c0cf864d195218646bd8d790136028c46588d111a62c7c1f78ba9116e20cc4848821206635fc3f5817904a21f7a19cc0010eca2e0c34386531ed20ce434c46538bca30da003c75b06da09f417a82b51bc6232419c8f688003001c55387651706000413c83410ae60a8c0c492388c8f164c309d1f30f39001e3b28b830002001c26ec2790bda07f426e915f0dfa013407983270d860cfa26ec6ff03f6457a04bca3f012e2842003c5ed000e1d945c1800104f207f426e87b70c2643a40ba8647218606f411f82411b45191e3b28b8304f2410c8bf4615a5762a62309c7651706000400384dd0f6e0614861923e89bb07f413c834120a60c9c0788ae3247247bc85643258da6369a146c03d05190a3e304860b08be10ac146c03b0dc901c601d81951679001e0388765170600040038aa680e300042f280710cfe1afc831407180021d940388b8284b71a1c1828ee4817f09e419f904d052a0654042804080e3179413c818d03fa43a436586c918f9001e13c83410ae6468491c40038c1a09cc3044001800629d400180010eca2e0c560800714dd00762ad83248033192c7e240038002006400189ef146e1d945c1801d00e22a8200eca8715422b0454e80bf14123b8c00e827d0b0e1b1c62e81198aae019a05fc593207213dc4c58951125a36bc1b082c1120e242c4868d211082341c64788b70fa60aa426790331f8602843f187c3077e33b200ec01d1535029681483f280071d945c18001000601c4375927d0cfe2a9c2f286bf1db101c63758ac123e600762f286c71cc1000e00087651706000c51f8ac11472001e363923480070a34001890700021d945c180070b261e746d789f713e20d6c4ee86c7051d001e0008007003200740388653014901c62028ac125aa029200ec019000e000c48380010eca)) (q (ReplayFast.packedGroup 6 0x2304109821d043e078c0b683208293141c34680010f56014c0a48711118a174439e874504324792462c0f30d1a41043d587810ad247943a682670e7e084c10f8326829300042838eff0002141c0a4835b01e61eac34692d320ae4104462874d23ca07d445048c58002141c3d5868d0f02231413391e4918b0004461c7ab0ba21d1a450c327065628442eaca7514ca27dc4b889bc829303cc3d5868d25a6415c82080b7026a05247a985d50f01221611a87448bb3141c00090410bb216942d1804d154e1afc2f28f8e8bb32284283867f00021eac46188c500aa0e0446485d90aca15a48f286e1110a2304188820d042e498c3c148c98cfe1eac2b491e50dc2099c46048c58002141c46188a1118a23242b28569110a4792464c5d90cfe41043d58311009a406c3c187490e9a4b3407886e1167a3ecc0b283210ba21d0a2ecc0250cfe41043d5854325a21e043a4874d259a03c48ac8de7167a039c7d9816506423efc1c082350bb21d12462c0010cfe1eac9698023009a09845e5856904c219fc37080411efa06444ae81e2918719fc00087ab00a6014407992cd0f02230c38885690ba21b8439e48c395ae2312450c0010a0e1eac33f88a1093215942b491e50dc21d1c10a88a787b6228a450c0010a0e1f643d5924722321f5e3ad87c3016a4882283c0010a0e4b222a9c7af061a4952283c0010ace1f5c000856723ca141c2b48553154e21d62f281f51ed21ac23b8c5431f061a5c3c0442f8f4210ba283c0010ace2a9c00085670fae000428381790bca15a48f28f6903ea47bc18e855b24e5141e00085670fae00042b387710eb6141c3a4874d10ea2a9a442c195085521d60008875070246648c7487582f2427478d8d9901e23da47d98eea8ee300042b387710fad0f4e13e832902d6223484a83d28ee300042b38771154d21c63a9920124420bec7fa4771800215a48f28f69147a1f0a283c0010ace014c07985070e921d2c2b0856523ca411c22881250ee221043eb486fa3de07d482183269083182c10e86068a0f00042b385070faf29945508a9913224a9c55045078002159c55380010ace1f643eb8841108a0d6c64c8a751542294c4de89db0a0e2842422c0f31b3121062f2868722891f5e0008543029a1f7401287d722e204bc18380e7107f043c04847d7800203cc3e187530fad1f76187884c8fb303cc13e83790faf3d448f240018002288c00e8d53000228a23e8c92f12a6263c3f642519256253c4c387ec80030004128477d88c21b9211cc4af0f8500063be801d00021d643d18d53024239641b8836f0fa214b48f182388fa31df4000801d0f4639640908371095e1d64059836f0fa20f848f184f28fa300746a98a5f003a244446186b523ce354c8f98a93153620fc52647cf858a34423e2c7590a5a372a3bec01d06da0bd400083d3095e05bc8fc409b8eb202bc17d809b1d6516b613081af03cd16ae0cf89c483df1a34369401d803a1df4511401d80021df406c85ad0b56007451482a30aa607bc02647c38bce34923ddce99064d1e3655089f7147e276c8708a108efb00748a5825184a22a9a399c7470e7a08dc13646cb94ca2a6452983cd22f9136e058804c890b1e7c82b443d80fa0332122c2451482143c4d442458a1614644d5401d89b610f4122801d2045091626d86cb087a000400e80d90b5a16ac2c787331212242c4868d63116e1f4c5128a21048a23c415f84848e7310e421b8457094d12163768a17009a287450982230909091621e801d01b2163c39984db04ea000436589091ac61ce451086ed048a1eec3e24245803a136c36580d90b1e10f43998a21048a1bb413a80011212358c39c85ab0efa1e348e686b5154e09d42f28cff0f851f163ac878125de1eda122c6cb0002007421e84db01b2163c39989091ac61ce413a890b116e1bb412287bb9fae1eec55387c3a51a1ad48e647bb9fae2632122c7591b8e1e0c27a87b725ba091239cca25142628741888a2111e24b54376845e8d97136c21e801d2046007436580010eb21a1473987b7144617947a08e708dc70c1c64e46cb887a007406c858f0e66285448588b7144a28746868a1689b710f400e80d90b1e00043ac84af09b614b43488c130e3628943998907101a341c68186cb143e1b8c15f87868d97007421e800109b614b43ac8c130e361a447db86cb0f6d1b8e50b8a2110e60f8427780930dc648bc15446cb944617943654733a36e481c3ce471b8d221b4e1878c9c89b7136c00e8a23003a287400e871b01b206fc21e858f142e287c5128a2113221b4c509471b8d0e2daa369c6ed142a287c4fc850b079a123c6ee80770496242c44286b70d7222dc20a913b0b85136e00e8a28890b24744a089c3134a193412a8ccf20e6050c28785cd0e4a427c1b28d9c88bf28547e389c2887b007451180010eb236221c6c2f91b950076128801d154d09d696a8a9d13a61994525417385f236b207acb0b0ac100761288739003a03d4000852d0a6213d40b9858f0c26242c45b824481eb094439c8001003a14b429884f50b0e03d452f8275105e000425791f315361d641c68a3923e62a245518a4d136e275471f83cd1b363f1a1c6c82f146a2a1454a89d11366292400b814305c2123c7e3838d11c60f84406929309e5091651c8a89238a38fc2e14173800214b429884f5095e) (ReplayFast.packedGroup 6 0x178c3eb903b00a22114386423b82de1edc01b875703da19b42f18de9133220d45cc877d186d07b601b866d0eae07862f183ff1ace2cea0bcc635090218e20b7c0370bc6054e3ab82a30bfa34920a4c7ab0d1a4b4a06cc2f9078900de0008567154e000405a85a1006e036205ac001259200040a4853f016a05bc7d78d8b0d16128468e85a316260e740a9416f800202d43d781490a7e4b5c0b7827911ca0cd4180926921ee0ef414a816502ae4ae4193416f800202d43d78567029214fc78b92d702f20dc41b781e1009a168c24a85e1073a47940ab87850f121d2431f816f0d6a465a0f0c36f06e21ebc29f8d1924120dbc1b8839d092a01320bcc0b502422a9c00080b50aca49e20b7c02115422aac8be83c11701054e29f87af0d0a1e043a687490aca4184823832101e2059402083371dd502d600081490a7e02d43d5868b09421e043ad815302f2169409285e082a700040a4853f016a1a2c3d5878102de1a2c0a985a30b4a172c64441799f7e22141c0416f8b9215942aa9046816b000405a816f23d6000421781e102f215940f686e882f317b40bc41e18bca46640bcd1ef03fa3eea0b7c1e102de02d40bc8261068248fa0bcc0b50002159c55381791e35078605a80010292496c0f09119154e09e46aa844100ce07f48218559064d078600082610aca0cfa0b7c0b504f200040a4853f0d22304c11e83050e921e2412d87a102de2a9c13c82690772090c11a823f04760784359818f087e1ba21dcc38101e621bc8f24269a3de47920b7c0b50002052429f8691060a1e243d08aa70aca3c6a05ac16f0002159c05a815595422aac508878d13b649f4427864d033e2fc205ac0010ace05240b780b506b605540da421f85021eea0daca75142227dc4de8e1d10962ea485b41558a7e007c1879171070201540aa416f816a00040a4853f047a159c0da8aa706f20ddc026827d0eb631dc220816f0e9e0abc03381fd0d3205d20dac001029206d42b3853f047a008405a837706f21d6c34288f3055e2a9c13e8f5f0bca013422081fd02ea181403341b58292000429f823d016a0ddc1bc842d248e0bec3d0804d154e05be3ad8c7708821d3c59c86bd0dd61ad45508a99155628fc4fb8f4913b5055629f8691003e4b4c1878d730bbe419a05ac00102aa159c05a828102de0c840f891e482df0cac5088a3f06c217520aac0b502aa05240008567247e0004348801f0ba64b4a05ac001029202d42b38aa700a2015413e875b03f60ca44388c76816b14fc11e827d0eb606d42b387d9016a223415e80f11bc6058c0b5835902de17f486841b584fa1d6c92382fb0f420ad43ec8de307a605bc078821f036a2a9a0aac00102921a142b38269093e0554000856702921a141f18507037a0ee2283c7d90eb61f0c05a855911190f8e1f18000893f00042b3849f154e0a046538b60893f052400085670d0a0f8c2f38c37030e0a34215860b1bc60f5c7e9804088570a3410f43e3908a0f8c026423d8eb60e320aac0010ace05243428155047a09a62f3828103ee0c84194826901e2087c304423d8d0a10b42b3823d037a10ac739874d077205e4026909d0882410c033442b885a06f434287a1047a01341dc83e3888215a443a91e48773179c1f1842b093e0f5c30283b8893f1764305442b8bb218221f1c3e30c16181c1468fb287c70f5c14082690c120ee67e986e484d305944578fb2847b03cc93691e482ab10b434280010a7e007c187815500a202e462c4155a1fa061c6f1901f03d1052600092c90002141c3d5814902aa09e4472833506020a5411e836d07c638c42a9868d004908f619a8ae1076e055c95c41558292141c000904102aa0dc41b6836f047a127c365423d80021eac33f804d04d2172c46041558a0e000482081490daa01540288fb102aa127c120415584c600043d5867f08562f2c11e906107720c840aa874d0dc217743c046d58a0e00048208149154e159489787510ea6482c76f924e893f1eac3468dc325a6008a215c0010f5619fc215849f20c2172c45385d982ca37da2e5c6d523c910ae3a2826984d247920a4c0010a0e052482084dd154d07b601d81ec84c309e4697832101e20982133cb61154d09860b2923883db087421541498a0e000482085d9029207b4120ca651532294c4fb89db176a26f20f6c1490a0e000482085d90f56491c36541498a0e00043d5868d25a6008c0a485a30b4a013413081ed060a1e240f385cb04821d120f6c507000241043d590570d1a4b4c0a485a30b4a013413080230bb207b41ad8fbf22b608ec7be87451c02078c2e5821d0f0201043a680f1114107b6130868d20821eac0f687810b961d14140826683db0984346874d04ce3df470081ed0e9a3d4c19481fb0dcd052600085070f561a3496980230292098437f83050352079a37fc5070292098402880010f561a34969802320ae1bfc7df915b1efa078c10e91e48dff141c0a480010f561a349698023208223143c088c301e21bfc7068aa68dff00043d58f7d0dfe2a9a461c8c323ca410c59648c384c21a3446148c584c21a343a682671efa380482381ed81e2010410f81ec84cf014402a823d12ba0ca419081e301e23eca0a4c0010a0e1eac34692d3029209e41828213830a32820a4c0010a0e1eac34692d30046415c8208149070201342b491e504ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9615f91231b791b563638e7104e61832365c9c323563e022aeca1d09ee28621f3c48f07ce32d42ae85c28d93306454a45518aa229822d1c5a31496198454e46bd8196256a351c67500e91a6617b801f0b5919a64b18f0d12bd185632e89d68c0b410c78845ff957a2adc4fa45fd8d122e8a2efd213189626822eec66f0bc621021d0c309074117561638a08827304e46ce45cb889216f22e4c9f30caa27b22dac1951cd116962f288408b4719243278a4e8ad3179c0c586088abf190c3278a488abb04ec8154559971610522aad0bf0ed5154e3308a488a0f195c54b44dd9556195454c42738bfe09ca24fc14b1af911160a08392867b09e48df833d041e0c9a217c143136505760ae9066884b09fc8bb43ff836643f21f1c27f16550f4e29e87dc82bb042c0ae43b98bca35c218fc089060e0c7c29e8307158e09cc3c343a787d6123c579439da08608745fc428f8a7a3e0a134c5390c29099e3428b6e84b71d5c770421f83660be442a8b3683db1e843c0416f942a289433289c282db286450b89f91f9a269209ac3070179041e182825a816f041c0ae4007806e17ac00380b7026603cc6cc816e816f00dc3ab8007016e19cc1208903009902de00380b701e604cc6cc813482a7305c6854135800e02dc0998152816f001c01b816f016e12bc09a84270b6904d62ae84af0ea600dc2d1821e816f02dc0b78d53000e00dc09a81ed0cda05b4213804c83db1d5c12091a70b6904d601b8d530eae168c09a866d02da013209ac5a3026a10ba0b7c007154e15540b740b7800e00dc3ab80b70ce6452c120890303da0132130c4cf1401090623f84830c6502de00380370eae02dc14091771b76157410f80510266366438683b91ee20e7210fc757009a07dc1948135048619e41ff806883db03cc83a416d9fee1c1c0fd86b30abe19a410f40b7800e00dc3ab9249016e05b43aa40b780aa014c3a9855d037241da003c0070ace00dc76980b683c7038c01040b7800e159c01b81e3016d06d693284b6816f00dc05b800723d61bec8f2811983ea1b1435640b7816e47ac00340b7806e1d5c05b8679051e12bc1ff849f006e001c05b828f095e19e433685670aa607f414080f3064e2c0431381ed02ea410c19e90ac816f00dc00385670aa607f41408757016e12bc09a837906e203cc193832b023206d48219261067d06d601b8757026a0494097835b03da14fc3c382bf036a2aac4ed89f7153228fc8fd92aa836b2d2c0da41ed824a04bc01b81ed004a09042a1925901cd04668cc8118816f0a048bb8036800f00dc2f580b72296001c5534161807a1dca003c0b7229600dc339800706b61d5c26e86fb1cb607f4213863507c21ab409a9119033206b435f837102c212bc53a8a8f14ca13dc8bd8a1113ee28fc2678cf1206902de01b85eb016d07864f8807d136d02de05b81e1006e078e2138aa683c300dc3ab82810eaa15640b7c281238102de1e98007063202dc553803702de19e4336867b050202dc3ab81fd02c212bc28380f3064e2c0431381750436065c8218fba82c30a0401b85d902c201348ca86991fed05be0038281016e00dc3ab813506e2058455380370eae04d4079837100a24464140835b03fa0c9c80f816f20861ac20b7c32b0f6e00dc3ab878109ea12bc21f833f02de2c0437581e107c20ffc2a282690b9609820f0c7570c7221240cc8aab1422276c51f83e313ed05be3ab87830f0207847398311109206b40c3842503c5058601b85d9088904d611c804b166218d205bc3d3000e00dc3ab828122ee36ec8f08121016e19e41ff921b1d3e03cc0b58969064d02de0038037050245dc8f081210eae18d4025837101e602da090c2430e1902de01b8007050245dc8f09119033206b40b5832706560d042d24007806e1724003914b006e17ac05b870104cd02de01b86730eae02dc3d68281120601340798323170a1e0c18683a71b4102de8a580370ce61d5c1408903009a03cc7a88323065205940b5863907fe04441ac909302420c1c05b8161026904867828ca0800f00dc0b7812107a6175400389990eae19b40bc85690efa058c30445d582de04842ea8aa68bb309e459945d5806e05bc09085d5243249422ead2510d923da489780f1204a1d4c35185608b9745ec53a8a11137a1f2c4fb416f806e05bc2e4c4af051f17ac147416f806e17ac0b745a593e2282c51c8aa324a627541f1c2551171001e0038aa682df0f8c0b78037000e054e0a98aa6800f374c00392188ad31c145b043e3806e17ac1f1816f006e1d5c90c85690cf249441408755077215647dc870c8ad30f8c55380370eae21142834553908a10be2178b608a0f0ffc24fd21b085f1c1c02643e382a60f4e2f5803682a7054c01b43b98c6a06dc0b5924c873b1d5c74f921b02d6492a147c7571a49001e2b8905d054615cc57181f5000d09a65168a2f146627844fd89a70b261f2a130ca5514b227fc11ec5930479096e3c3842503cd08f66488dae847729ac8b684ce847318e44ae863283db0ffc424416f806e1d5c11c80370cda178c3ab816f0f6e1e0c0f6805300aa05e411d83f91ce6013c42481b902c61c141478310847700dc33687570f062ddc2a48307106a378a0f6c0370cda1d5c0b787b70f06178c0f68e73047608f4188825b1c2a3c6a12dc66d0bc60634147423d8cda) (q (ReplayFast.packedGroup 6 0x399435f86d1154d0dee02980b284e331dc553412d8a461d6430987870da62e9c17c812d117e09c42bf852309560f7489242718c261b4c5c185230eb21e1c17c87a1025a22fc01187a316da12ac1bd8c2722c611fc0c385e30956182436e856d12ea16cc877805104e10dee05981870fb206b40288e710e1a44d2096c5230eb2184c5d386d30956449430986d30eb2148c3c382f916de2e0c3d083d5170a2d7c61383f70ada16cc1bd812d143641746e44ba3944a287c4398a20970b15b430986d30eb2148c3c382f9170616045b783d5207e431467080411e7a1e3c3c592050706288a5b7cb6f1701184e5c18b6d0d2219ec5c291410c2602bc5c046139a461e843d1852309561d645d184ef09d2024c056858f1766184c4838d0717712f2e75c8a3b13e61f045064bb993e2282c92987c114712ece2b6803b15c616cc23d9204974701642b6878b240a29f21c1c28107052e165c28d230a461a445a88b830ef612ac3ac802318bd2e869068040970b1a1c348857f07b92e0629184ab0eb22e025c1c52309561d641348e530f0a0a3c33d82f916de2e067988c2696df02cc0298131080243125b6c68d0f3e394a5a8c4ab22492d1e35b908a8d9f1b3c68a4b33815e316256dc19500810fa60d98b6887cb0f941f48ada90271eb46114201877e0fc20e0c5f50e4208040e08812964f0914523851313612c762d390f086871e4c1a18d1495e7410c85249658eae19ec3c1459b8bd2087e33d821e81b735740d98dd10cf6036c87e4457a5ca4b8a211c5e914450eae2f18c55159e0dd4598437380821b6c6d340018612007c5a3837315e6000429d845686e700042a28b33084601bc0c283730612379414d83ab12c9108e000859b08460f841849019030a151429d85410612007c0f28965033209ac5598a65155a2a3c6988cd315412bce1b98309010a05446f2459b86122cac00f80010a7615042a284f516660ebc599824704d62acc5328aad151e34c455088f517ce358c1e084351556121c93e8724875f0c2400f8af280030dcc184801f0742052c2cd8b1d06e643c45b783af003e0c241b980eb011201bc593829116da000403a8aaf16a22e041328041092610ec1e083d7155a2acc5f38a6497032dbc1b9801f05220c240758089000201d45794b6f964e007c33e83f90872124c020818f04ca25925b6c3af15052d46184801f04d62bca58ec3af06e6007c18480eb011201bc1488b1d1b4a11fc23a863f0d2210cc1e08aad14ca2a3c2868be6963b0dcc1d0814b003e0c242cdc1850b3601321d7c373003e0c240758089164e115a1b9cb1d06e611ac5938457075d2d2e2308584964f0c2404281511c310ebe1d78691164e2cce03a8a8286e70ebc348863f06122d2c055827716de2e040378085019e115c5b6837316a20f045328aad248629d21b9c495093601341b98b3296a3007c58e83af169609dc5b78b81010a115c348863f012610cc1f08b5096db2d2c13b8b6f164e0ebc34880750c7e024c5b64b8196962c9c1d7869100ea43cc5414b6f963a0c240448f8b098a11748984b4b969642a40a580b896972d2c05c4b6d955e29945568a751b661d9c66b8f2496970ebc5938b1d0612007c029814b1c3202142018b4a96a329945568fab14e92d2e0978b330d122b2c22c843295cf126c4b6cacb0865115e0c2827b069645aa1d7cb27163a0c2400f83af00a602b40a59019215225b21d7cb1d0612007c1d78457169601341fb8ae69697097c0c28964875f2c74184801f0112061480c83af009a2b9c1fb8dd4968f19f48a44b33a1ca448402041b18362097c0f34b2d87f2124c21a4b1d963a2c9e33e8309003e452258ec30901a62cac297853b0a8215140498b27030a0a6c1a58b1c96571a2480c4b27861222be135868f115e258258ecab314ea29945478aad1ec623b4589cc8d192d2c2e02a805104be079c02583b288af0c2400f8e19087210dc0a884571603439489f804095e722bc0f34ae781722b960c281ab03c92b863828aa6958f0cd45144ac18bc619bc3034abd88ee120c2f04a6d8d0a14e4748408b81160c1c29e810b01dd290644c8ba9194a22c420a913b0b8928f61a587a30f2526d63d087930af63d6a4ccd085077126363ab8caa931317947b490ce92fb15b450d49758bc6384a4b4cf4312bb143452f411580fe03ec5934113822a044c15449378eba1f0a49ac7e113a924b628d89b6924320f45264917a37a2e846ee49158d8a308439f481b8ce23d320cdc2550336206c1ca4903878218fc30748fd8c2e2e5c8de48f38cf63312474d1df247103d607980f491b7178c335863291ab0f0425e48c999b626ac28689b0918b09ec6dd4225975230f411284b69187067c0e548b98b761c92457c16312c9229e50082c713cd228650682c713e522367ce8bee8b230fbc2c8488597ca2ff4390871f1f3640aa438c1b32269134e009800f09a625222c8c591099d21be009800f1f56252241ac6610cc6271a3ecc5eb035a05e23ebc3cd17cd18563eb8aa90c2a2a523ebcc691e4627623e5c5071552154e54a865b149d141e2a9850714a11eee52e8a2d13fe296c32191bc8f1b285c2868a1c8efb178c645477393c626544f64745942e287450f89951429154e32a85528b2b16547d3447188e244ca37fc25520b11ba633685e304711b9e5128d171441) (ReplayFast.packedGroup 6 0x31246448b270c8a1d64036890911d236b453c8c2113d20f344d78a3100fa050c7ba84bc948f001c53b4173913e32240368d3d140a29a477682f902e6291c4b28a8510fa2a1a69ec89f191201b448480070b0623a46d08d3d0eae19ec4b28781061e15226d0cb7d1dda268c4fd89dd1ef2280269ec00714f6001c44f8c8900da2914533887d0bae36bc50681738eb605ca44fcc8900da001c2c18da1113e2df46248e3316fa312453b8a451a7a36bc1e684b711262ea464688b11b86301c53d4dc39a1a29c26d7ca6b152a175c5484d3d8d0e2bee6698a7c913f32240368909000e160c4748afb0c8a29dc4d789e914fe395c5d488b11302227a57dcc8900da2424003858311d245a457d8d3d135d36a66188ba925d134f669e89e7130228ba1bec37d0f2534f67b58d3d13c12bee4f58a6913623d5457d8fcc9b43001c2c18965061e3224036890911d2366e4f48a3114ee26044d74c89800e295a036c00700da295a624c7591f09308e2478c8880db001c2c1890911d201b2593c6450eb213d47c18b2680db36cc322875913d228c453b8a450a1601b482b8e2302e629fc4d792b714f101b653b85990b2e28c43ac8a030fb20b040368a7f258e26bc41b832b0f26076e3608a7c80db1f643228a450a1628c44a5897f124e123c0ed830f135e01f40a188371912312419788bb079601b2322c7590c89076e522850b14621d643c28dad0a6229e40ed89ae9213001c2c188e9012a0c2c19d88e70f461ad423090ed17c616141ad836d02160ef4123826b14f627a453b8a7f14061bb44848db30f8a1d645228dad049629e2484ca7f0dda329c4848d63003229143e28b7d14ce2c0e7b589ae95cf15bc01b433786460cdc082804092db0cec190403d807a05847f983228e5b07f458145fd87b217f218bd1631846472a094c4f523b236843ae8d9b1b921d3c6e781290cde063487191171d96182415f80210dd61ad421c84870e5a36a47a78663133e14544e4412989ea47646d08d9b119237246e784af0eba04a42788b1d0b52013490d87071b8504a627a91d91b42366c4648dc91b9e1d743a78dd50cfa00842578129037205ac31380b300a62b9c22186b31b5e26da094cdc909ea47646d08d9b1192373c3ae874f1baa19d433e80210c7e12bc3a99011025202cc18b921d092a25b218bd10b0dd600844b6848708ee0c5c0268121057e06ea6d4c9b90a2a298218bc76911ea358c8cd41298dd600844648d9b23b213d40298051016204bc094870d15ce36641ef84430866121c18b8dd91b510c5e6ca83170ed2328447a8edb1ac61ad438f8a249bab375431c81ad004137661a587a90f2643fc3028d149b9f12bc5404dc9919247643ae8da109ea13bc8e581310b42169c02685eb01663b3c3838a811b8726bc6d7c51514bd232646491fe9b5326f428a8a649b4f178c3378241848208e26d0d1d907f6366e88e89bb14c6144c5284d7b9af629e26cbc74d0525154e2a98766907320e451141d583aa0ef26c4cd43052935f627984ed07f6153a6bdc65514fd35de3d18bd69acf443488245538a0e154a6aac2fd1b2e43945d04d4384f2286a69cc75f036619dc6994ba582fa0b0c6888ba51f592f565ea8441020a1c142f48dd311d6424457192a29a6717a47994cf994f219644e64c6d94b619545304acf85da3aca2e7c541003e31b20afc6d121bd049e00f8e7f015e33e4093815e89b71d7443884db03662b3c598812f0b9d34be32d81dc9a4b003c00882ab127d30161848c049a3b14042df4d198686344e2be86da99ff19945f58ca519ba385c2084cf18602335e3d7878899a717943638cc78c0e117457f4cc58e2e0e5a657c52903d932b62be8e0a976f0c045db4cab80aa0e024d4c3cd135132a66a78a02994f1e743768a7e91d309e41a08c9f200e23a469181f514f9327e2b6800691d305944744c9984f20d0483290529923369439c4c8b84f20d043c986db031a477a644c1430a3217125e3c3510f25082e5e385f516520a2c07e820b1fdd172e2e584b698ff1b1c2f28edc98fb067c47a8b1f0ca2186263cc6710bc618e2367c6cf068531b6250868f087131a6135868f1b51204e29c881298cb14fc3458f5698bf00ec0fa8b0698a31e9c6284c4d860a1762625c36105521e74049858f11fa0f842784c4787d6350c4394ba78956469a39dcba7151d057629e801f16fa0c3c0ae80531ae61cec6e78960985f149c1fd84f0984f0b3473d4c2584ee3b92611c75d09ca04c411c4c218966305e50a800714890fd63ac8d32863f148c183808b01120c7c07580ef0f463e2205bc30704ee0fd47598125016d304e06e8e95015a1c0a26dc1b30ce21d742f1817910e209fc4368ca709b5300e1a586d10f4e1e4a5fec45d0532477c261858497f335cc0298da517e317845f7c10b02b12fb63ac87570a7e1a1425087ab17da346402a8301208a4424240843897731d6c17c884c97071ebc29f92d6863f1d64045831f227211742c4498da38a28e22ecc98d0bb22e0a5d9cfdb00992e9e53a8ba7137917664c685d915052e9e51f8d4f142117664c68a29095a17ac2ec4b858e9e06e47174b839506001c5144b6f800e2a0a5b6c27b095645da1dacb6d000e2a0c13c879f06821e4c61791df020a0ed25b6ca29255a286a45fc327064204ac7df47d994060d845184613831a))) (q (ReplayFast.packedGroup 6 0x1aaa098c4e909de04c42d785b308f61aaa0b8c79f0d8e1d6400e8523095631740b88b5118b626220b8c66d0bca2e0413f817101661ac435680511ded1e7e3ac8e7116d612ac0b38c5c8e6f179c8a246d780de46b2214cbf3257a27820e9c12d03a600dc34381871ce229f20e9c1d3109108864d28d1113bd074e1fd812d228d007600e8aff179a228c52b401d803a088457f879f03a60c3421441d383a60074346868b0e6e12cc36b8aff0e651cde11088e91942288a36bc01d0f3e088417a8aff085310a436b873716fe2f841de422195fe00743458a4515fe0884353c8e91435088657f81d314f21e7c11086a71c462bfc00e868d139a27a45da89ae8d4f088457f801d0ce61a340e9879f14f2299c4e68a7b13d20f345da817d135e3abc92388bd14ee36cc203cc8d1c950e9681f84ee84432bfc0e98a79044200743398aff14f508863cf81d3003a1a34339868b0d4e101c1d2894312de27144fd8a13070e228c11043a5874a101c4258aff1405212e00e868d133a2bfc00e868d06c22c3c4e6440795fe27a21d2caff13d21e7c0e9801d0c7e1a34339868b0d4e0e944278b1f17d6212c61889c513f6067c69b817d0586101c0e443a5909630f4618879f03a6007434686730d161a9c4ce89c713820e946a587d4938f2bfc00e868d0c7e27344278b1f17d6212c618819f1a6e05f48aa8407880e3aba353ca4913c6271c51589fd149605f4161819f06c232ec353884b0d6a30f46658792979b286c57fc01d0ce623ee2b680368e671ccc50148a38f3e160c5e6473394f229144e689e9135e2e9452b45d18f7e273218bca7b148a2fa452b401d803a076e36c82a303b500763cf8793003a00fc2bd85710afe116418b88e90ae2286a18bc79f062e10a64738a1a862f0444399806d06a9007618b879f0f262dfc82e801d083b159c50d401d803a286a1d2c9dd140e23ec4e0401d8eae15b400e43178f3e1e4c0888781062e01045bf905d042e1d1c2e884a30a72107464e801d1cb6288a18bc79f0f06044401f92030af615fc22c83a50e6601b4630835483a71e7c33f86d1062e10a43a487830f26044410b83a50082117422c88a303a61cca214c6d10cfe1e7c66343178da219fc3cf8747062e1b4433f879f0e8e1d243c087930ba2480c08884a3008210a410d88a2862f2de457f425b8a5a19e41fd825b09060c5a6e7c27906823f3c19381011931372608584a49b87055c3d883bc9b5f06e486543258d020c9219bc46120860cda6d6cdbd1b6a36b44e189db06762e644ea4dad86da270a4d4c9a913552ff62f4905e8dab179476286d517f90c0e18191ec827316fc09c85bc8e131c244434cab863a317c23e90209697432c655437d96961e4a1a9c35306f9368665690431369366e2c989e695bf1e849694a6994d22b7a69ec30d1fc9346e2f28c249923178c1828193103607a410c81931f0d0dee648873906f613c2689c52d0d0a346c1fd8ecb08ee1ce2680c5e7259532ae258929a98431e844da8c2106a61b6a650c6c11479327671b87928aa31c4c8dd855121b1322604282ed05292d263638b71169204444c44c219a261e4a5b1d2b905292c9e3328fc696071e8c5b14adb95b60a4a57dc7af17ad09be1db83bd046a09ba56fc5e50d8e2dc4088804104363baa369c67b0da529a6229845d18fd291e17b911e948317ac7174981a04211f4356490d83fa1794303884d2042019a041c0cb019a01ac041462782c6189c304490985aa2ef2482c0531955227e3ab8e268f7f0b0c35343c78f7e0f1c57a46a78faa1a9c587487d84f20c9a426c74f106f1ab423e86b08e371c1468046458e9e12bc22ac6ad0d66115422145d784aa19640e245838afe41721c6c53d060e0224075437f80a601541bf41078bb204d43ab869104ee440c88281b3194204bc0c7837f1fc2090c083863683832b7c6e840d98c8249d435c81c080db001c2c188e913d2001c53b8c8901b2001c2c1806d0f3e242447485d71b3629fc4d7807d14620b5c0a1850f1296249c2cc87590c8a2914296838d14061f6441b832f065a12e444e8ba90fa622c404c92c48c8b308c97688b28baf322406c8759000e160c036879f121206fc187871b0a6232744268d5d0c7e29e45188a7f148a29ec376850b091e0f3412586b907031adc52084b681b3001c2c1890911d2036452b81739b66366a06cc0070b0623a406c89e881b70c9c190812b07010366003858300da1e7c48481730eb609f406c92b514ae036c2eb80070b0601b43cf8a7e81b70c3c06d45d79b6629ec5338a770bae29120b9c00714ae001c0b98a02890b114c6704173800e242403685830f3e29dc1878db30f16249c4bf8a3114fe299c53e82c1207213dc1b08173175230f467683c1090a241c485890d1a0e323c45b87d3099e40a468590330b7a3f0c23292f5222a0fca242c30f06c205cc5d48ca714f619ec05e85e90c0e29145888a7882e729fc45889051a16329c52280bd14f501b60038a771912001c2c188e9121201b40b98645090a21f450180070b0623a444f8a4713ce26044d64a47800e160c4748a471a9e2682523c0071605227e51789e113f63dac4d3487d9912001c2c188e9121201b40b986450d1a0c3c5be8965148a299c53d887d15f629e2322ca571892366a0b9c007113e05cc17c8a0282e7291c003858302e6) (q (ReplayFast.packedGroup 6 0xf1e1e385f2911b196412a8c951f3a22343f58b471b19066e503865514190366164819a806300c406c49918c824a020aecd8b02b9041e677810682b30b040ac498984fe31d22a9c7650aa525962578b848b2313dc2c846e58dca2ada329c27f0ca5173628785cc9147190493a484f84ee3222425c277159d21266a98196905f0fdc29784f08f9b277c51089c3142628947228c1d1eed1de656887690ca2275a3bbc06f17cd1cde36386c315050ede3768d0e846b0ef411a83b68e671d7c3e647298ec21ca2374c4fb19463ea2361c68d0d8e28a2346cf6901e20444396466589f6355c7d444e1809a1c1402744658a4e2c72107c10f1a4615b41078c9886cf0d9c117879c871b14042678ced1a3a16f4814814508ca205443b83f2863f1d243a88cfa862f02148794235846a43da091c0fb1a3902de05782fb004a02dc62c40b9860e14f40128d29071a048c05c831f07e90c46555831109c20c5a2c1c5830b03160470544e18ada29fa188c4e10621138e5b5819689c328943ab8a7f032e137e2568c7689b31d5c5bb866d0bc639cc29e8e351c5d10ae3ab9078885319e42f581b6863f0c1c298831f0bb634a21e1c79f032d026e3ab82fb015e026c3a98c14813714c473f8ad3078614c456983fd1cfe04cc13f809a87871394436437f8cf20c8e1fd8b74862f00dc53f4311944a001c53f425b825a096a158c0891ef5096e29187591ca61e1c18587b6847f1c0c31b41ef8852268c4ee82d713f507ae29e830f1ab9075e2578531015a3faa0dbc25b189d06a64d28a1d13f2353c50c419794fa2a9c64f8a2282e30c3c4b2412b8f42346201ec4af00d200f48e384ab02561c4c0b88a3104ea27a453d89cd14061f644ce86ed164505e611f81bc82e316e43db81710cda2dac53e417194ae20bc53c89cd13d2291409fc17d0a1640c2034c03d0a621d640b8806903de3e0c54587a1155501a60b880690c2200f429884ab0eb2228c00e8a8b0f4204fc551412b807a1d4c3ac82fb0256194c0124171807a14c42578759114605c47c187a114ed05c645184ab0e2601a4308803d0a6212bc3ac8a770f421dc409f8d19144504fe3c08a690d2d01a601e84af00d21b4c53d4069895e04fc03488a3003a29fc01e85310eb21e843c282bf195e0094095817113f627744e08a0904aa19b4503817d14161b3c6569207065631020b8c4af139a12bc5188171007a14c43ac87a10f0a0afc65784af0f4205e468c866d144105e61b08179065632b468a90d7144505e612a8c4102fa46ac3678a9282e312bc4f4412b8a6212ac17d8b3280d304fc5438a8f007a00944e7806905f628144f58a3305aa12ac3a9874f0eb200745458255025619b43cf8b3b02ee058c0b28d6d02f20564090832b06422872095ca33003a2a2c12a8a0505aa2a140be812b02b30d84620412b86562874544872d173207f40958fbf120a1912034c9eb14660b5401e853109561d4c3ac8f0318b21f1c54580ad015e138c5428255140a05f41b08a891882442c50e832b00d2053e0fe80da827f00f472c91c70f5e2a3a01ec4af007a29dc25784ab14ae12bc255898913d209140a789af095e291453f848f12fe252c49384ab0e9e131c72b889311322ea45a68d63116216f42e285990b2e04fc0cb89cd061605640b88a7914f60c5c4c886ed18ae2d1c72a8724832f123c72b8ba91162171409f85bd0b2e166444c8ca51ac625fc4a589270cca0b6c5da8e6714f20f041e5819710fe0f0c376871f16362eba0cbc03304921bcc9134171909213646ae41598d0e1cda0a7c4af13d2262425584af029e091460b815914f2295c1e68a7f146237e44d7414f807a12bc53b4103848a395c25b89a9136500f62578161007a14a43ac87af0f0a0c2c78b8bdd11463c2434b814f0206169c158410382061d4c3a7804d036e05c20a7c1970d86397a081c053029e16a4252403d8eb21de401e85a70b52013429487530e9e1d6408181a911461e843c281d702e305d40f58d14820712bc0818161803a2a0a081c1030d2e05660b888a2820700f42d385a909c2137c3ac86e924364444436837e807b14a425584af0ea61d3c3ac81590e66292c34683110f0a1eac3d08697145200f427880590802014c02a8481120a06f459c816102ea040c06d416182ca05841918e0f01ed05860b0842a807b02cc79e812f22ba0c8c6cc803d02ca10ae2158eea8d1b292c39981590a521a3445187a1109613c43bb80b28e671d643998779995e228a399c159095612bc336867b0e650dfe25584af0e650ac6029877882b314a4257884f149605641bf911907fa0ac457fc7a11505056633981b90a521d4c3ac886d056a138c058877b197a05645f78abc86ff19cc0dc85290ea61d641bf8aff0ef60ae427180b1221e32f257fc159024a1292525c4af0eb2271e6578a82843f1d4c3a7821e909f213c3d088a28207040c194484f8a521d643c282f9109613c4058884f02b2262600e88a3895e2a0a0acc4a51b920562427c5290eb21e0425584af109e05642f0849908b21a5c0b8858a909f15f4541484b880211cc0298bf085631d6427882b10f091de61fe80b309e116be3ac867b204e21220b8c4af14fa04c63ac801d0bca1b1c3cf866d02e200dc53487790f4216bc098884b08a23b140b2884d1669212e56b8c7e8b5f1b1c2f280591e5a) (ReplayFast.packedGroup 6 0x1c03485290eb22bfc3ba40698eb216e403480d704e21e843b885eb234e005a095c12b150509c62dc8069002e1d6413840d78a521d643ee80d7195e41f420085e31506158c8f28ad7108110063ac8caf17ba0552095c563006d035e3ac85290fba00942dc806901ae1e843d7877b025602bc33681548257304427640d78cda1d6429485b900d2035c27684ef0b4e100206bc7590a521e142dc806901ae04ac2c784a50bc211cc20c412b9cb21d6429487dd0cda491c0498785002e04ac15f8a1124fe241c68382ab05520d842d592448487090c8ed4899935e01f452b488d8cf63152421c01f15c91e7e2d38c6e8e8b1d842d488aa8d430bb47b3462d85e2167e3b08652843f1d7410f41c7823a071c456859e8abb169c2d4804c847f0de411f44e38e7e2304388442385ee108a120c75d15aa458c27480ad0bd60902211c0af04fe37421bdc197154908e601b8a82843f147c1fe84e883af215415a41d18cfa01d20e1c67100e906a637a8b8c8037055c3d88c04802f28a459a801713f2006c05e89a5160a285c0d38a1d1436065c42485e9142647845fe81b704ee495c50c41a78f423fea05ec2fb017905be33c87571a12386a00dcb1d166a005c4fc801b043e109200dca1502de287c50e801b138505be5148b350cda2c14959413185ea335a00dcb4d144a196400b89f9160a285c59a83cd091e142c25b8899175232944588e671986269404d8a18802f006c5098b35002e19e450a8b05142e2d34512866d143e04c450e87470cf6270c48e896b1282237c0b78361059221944718b270de622320b7cb35002e04c433c8b05142e28543368a1f079a287428581a682632d345128b35002e19ec4e1801b142609541648b05142e19e450a866d143e0f3431f829d240e288c51487a1195a0cac1c888650c5a17dc2f991ab0d6a26d200dc01717e62cd433c8a15160a285c00d851309f2269472c8a1880372c1450b8b35002e19e450a866d143e0f3425b8b81166a005c3368b4d144a19e45828a1711322ea44588ca5142a287c1e6867b138618fc2478d0d1cce26942c98a29238e286200bcb350eae04c400b816f17ad005e5828a170036269400b8a1909fa477459a861112d625044ef807d058a3d54449889d15d632343f8884705563cec75180c920121f3c3f781c31f8105be5f98130802f04c400d829d169a2cd400b852d1cf20fec3d7837b00420c2c6ae4017802e287c098801b134a2c1450b8b350eae28540b789df174a270c18581d682df2cd43ab8d771451005e098801b134a2d345128b05142e2cd43ab8bdd143a143c0d48a15091e28a46bb8b03166a178c5828b3b02ee006c4d28a151386005c5a6816f142e1d5c4ef87cf02c6210c31c8ca51d8d06a64788d1306160082098ca291426006c4d28131170a2862098c1a900360a745a68b350eae32bc098852d07f60dec01081cf08462da2098c01b166a1d5c6578a1d0352284c5a68a25134a285461188bb0fa622cc690829d160a285c90390731446270c0988305143e4ac44ef41a98036269450982cb053a2d345128b350eae1e1c3c187a1143a481c0a181a90a5a28540118c23116622ec68387d320e60e544e182472106079a00dcb4d144a2c1450b8b350eae006c4ef86e303a20c1c09a8a190f0e285427a8543143a123c11c84e31986288c4598b6b1a422c4450f44e3969a1eda11ccb350eae075e7f28a2880372cd43ab8a291a7a006c59a81d7085212bc50d41d794522cd43ab8c17143a2d345128b05142e2854511850b0bd21e7c50f83cd1436075c5ea823907c21a843a2401b966a1d5c5148c17143a2d345128b05142e28642ae801b0a8a2854271848f143e0f34365c4b71752305200dcb05142e2cd43ab8a29182e157450c8a13143a02ec3c38781061e164c81c81970bd21b2c00d8e711df21bac6b4823c8037101459a891d14322c1450b855d143a164c50d81970bd22d3451289c304aa0b04141896b143e46ac32c815923460cb41e083cf0fc61f6c2b8878b00362e3c0e68e5119e620a2365cb350eae1e1c187878105062d3427186ca982f150c0f644e3960a138c5144c159162330a607c5351f952f6e29a8bda8d97277c50a816f144a28644e18b3514260b5412a8a290f42287424784ff0b26288c2de85e9116622d44168d630d96117c65a81990dd61ad47898e9e97e71e8c5144bef85de09dc3ab81b9056a40bc5aa4be18a72386a46fc9c30de2165c2028b350cae117c85188df134a2e7c6ee89f90136286427f8d6e8837166420d43e78cae3234247850b0b2635bc26780770b860f9c379813b0fd62d1a5e6c66d16d506de33c84af036d166e13f859a91130b8400b85e317d633fc71d8c0e897712ec44480c896a70fec25785a1239502de29880b68cff19fc5a94bb588b6179c63144a788b2129a599c6ed0c9a2cca133ca6d04cd2e166a78b81963a2872579c5231b8d16065798580969b00745144b3d8a7a1e1a59aca1b23a600da599c2d5210d2c8e0ab82f307752c7620e8a2896371bb46254b05a3a6286a567cc8d0b292ade0d9875f04fe0af2114c48f196e1c9c83782290fd51d1e2858657079a1ae412990ab11c232d236cc26b09421a3c3a386c10da21b64582434983223452181cb3d06920c0a543c5a9015a30ba525c6b902fe2ba24d4c5991ae9267633883ab1d41)))) (q (q (ReplayFast.packedGroup 6 0x94223cc0290056010c0228047004e000c12886010c7e06fc02f805b0cd2072c744819902ee11e4456876d11ea3294462899311be0a6419588c091bf09e44b548c58c7e17a402d80610df619d431e8ec712e52306315896f0696266a456c76504f60a6414b832b161221ac4b98675132618ac4b782ff12b604a428490708c572b3460e8e8e88f318fc00181bf0cd209ec037863f1d12016c00181bf0cd200a40158043008a011c01382510c020174315876d11de23dc6188ba9102203344ad808912ee1abc31f805f00c230644b9867508f2264a315c5e90c5625ec6dd897e8c57142427d88aa8c0300a40158043008a011c013800304a218fc2f481bf00be01843a687570ebe188c3ae899712ce25ec168862b12e619d44c9876911de23d447b88f91752358c5f588110fa62f9439386691d1217c40bb899b111a0a6403786011f3e1424455c9770112256a300c06f0c0212f44bb488d80ba0cac1a58cc512dd18ae16880290056010c0228047004e09440df805b00c214143b688f511ee2fac65288110cd23a2420a8177079a25dc30082992086477c314c6ab0d5a114c10880408c03017403780891ffe256a001c63f0cda19ac337899712e6000c3af875d12ce25ec16885050c51000e001866f0cd6264c33689970c7e17a402f805b0c02258c16e862b0eda23d46b18beb0396066480e8be48c5725cc4cb81bf00be016c27a85050a2e21ac4bd898309d216a48858769226e23d40cc91068c0319b44cb866f12e619ac31f85e90c0218a4435926b12d51806336899705ce18044ad46299326265c2f4805f00b601843b688f51ac62fac6528e89082a05dc1e08d9f0c191806001866d132e0b8c168896f12ce09dc57681b9081f17a4885863c800719bc4b9866d0cd618fc2f483e10c5218ac2078963132e09ec001440f87c2265c2f482dd081d000e31f800312c60b74300886b0ea9180602d806116ba104a001c63f00b601840c6929b10d6104c65288f50eda0afc17382d1218218044ad89670112000c5a5486b8a2214148388976881f264c4cb805f00b6018472488f51ac62fac65287271d12103c35a8e7c90b339bc8f2484184f635523edc5e91f191ec67e885be8f230dc4925478985fa1fd2221c5e50d86110c63147758f421e0a1dac757076a1edc479474b84d61ec459147438bca000a39bc68304d60bc40f4472f9c062192388c59312f51bfe5c5908e8dbf23d46528f2a8d67261c4ce898a8d171ea46fd426384c61ec40ab8dc30776410c3a146858a1a34c44778ba91d4a35644108f6c875f1a441d7467f9eb60a4c14c82bf00de2f122dbc0f31631162e3b08b5e8b0f1d746be44798ece2e4439344438cde01d221bccd31d8a1a2456b43dd82fa198c16e83dd06631f9c3f188590fb61bfc19841bb8ebe06ec91b82b6883b17b4070410d843604340204403895a43721d2c53f19e104ae0958a2916de04ae342812b032e0da62f28e710d8e059430389810d61015634287a106d201521cec8e9002d0d0e18380371f2602246428f66851b1acc418426787823b1211cc5e9174d08360a182e10195078e25585230eb20e9486241559c7a29a2070c6ad0d6211f4221405581c201541a1801680ab14fc3c0875b1ff60154541803704ce48fa085cd930e1d038602a80e10a7e1e2417d92d11ff6055400b85ab032d038e88c832081c3008407084950a7e01547fd878120361d640718403086d038e3a68ffb2086126c07185870e6e32b41ef839d2545038e7fd80e30aee308456540e3892a126c07182670e6e00dc146858a81c71d2436f92a323ee110c47540e18a7e042c01080e317e2014c070410b8216118429f805503c61d5c5bb8be1182e4a8c01d812b0b15078e02a853f0f120bec96881550216410c2be8e0b032d042e29f8789041a08e42f0810b0082078c21c878101c21d2423c848111d6065a11cc53f0f12038c82290c91ff608e41a1841c847301540aa40e38a7e038a106c57b0aca2a0a071cda501c314fc7fd87810eb235ca02ac53f00aa00747e5823880ab19fc29f868b0f561e242508ffd0e96015426280e11ec101563d58ffd0e921a2c7298c0f0cfe14fc3c484a107aa1dd463280e30ac62d5c2f0820d00aa01442db420da2122af422192bf0e221cbc10686b08eeb100c02a8481221119fe25087ab0d1614fc010843b08ba19fc1ef8c0f1ca62fe233fc7ab0d1614fc33f8bed20351886010840087ff1a141ec8af301c2149211bc621178208dc1ff47718eb232ba371c4f510f626bc4358a308d6722dc611469785f62cf2310c7571e7222340d982f917821d4415a82151fc114f62f18f4c85630c3459e408b860e14f404582b08bb723d458f8ba2863f09f40578eb3063e07f488c882f222211ec35945ab8f421b3a277c66d1c5912963ac85e9118911ce33e8bc0883302bc3a28e4f00c6169c026440187b21a1429c843b086e11cc5da43519a460d44691819520da348c261919e87bb1ae457442718eba037429780ad1b4e472a095c007002d035e66e90cd105101a625580690a52035c2ba8579011a04aa06bc4ab00d214a43ac80d71ca61e1462183050d2e09c43108d8284e312ac2948759083213bc2d480b282570f7426240d78f422db409540698a521d640348775060e1b8c06b91390112176c2e385750f223c5486240d7802e) (q (ReplayFast.packedGroup 6 0xb644ad896712c609dc2cf831792f613ec152c977030a42d20e5c4f5057e000c4af81cb12f60c5c4b9886b0a3a14444ad89770832259c1638963054a15e42ba8b00862f000c4af831712ce0b1c16989630002256a18bc1cb12f6000c4af831712b6007c78543178006257c16f851512c625dc2ba8840839713d415f800312be142427d850512b625dc4b98001003e055c4b180ef058e021c4b3813d835604f42ba8040827b099490840b996fe266a001c44f132e04f418b82dd05a20b8c173896312ce25bc4ad81cb12f6000c27d850112ee260c05c86a08007072c4bd844f132e010c0228029008e009c01580030a8e194402e80610a8a260c2c98d1f0b85151602180450052011c013802b0fa2113c4cb813d05c625bc242c34d133511e602f80611fd1072e2278997027a0b9c4ad82e312de0b444b382bf03f225aa09ec1cb027a266a1c7c27d20a1072e02180450052011c013802b0006151c22789970ca206fc4c986ed17ca238c60f8778827b0e3c4b1813d229e260a09ec043008a00a402380270056000c2a3844f132e19445a2844f132e0e3c4b18043008a00a402380270056000c2a38651027a010c0228029008e009c01580030a8e017c02d844f132e19440e5819f12ce09dc744817700ba0a4c14c82ed00de256c28d8c2b0edd0e6613b834b230d0e3e02180450052011c013802b0006151c22789970ca206fc02e8061050611e447a88f717d622dc334838f12ce0e643d289830b8a170428d850d0a02163c4ad8ee712ed0e664b5839912fd11e62278997008601140148047004e00ac0018f2f0a8d113e001844f006f00dc4bf444f9336100e2b6897e873716ac00b438f808601140148047004e00ac001854700be016c16188c28007011c02280430056009c01480030fa10da63d6889e862f0b74168896304ee259a183ca870e063b2a167c36118750a96288851d115504f6195834b12de1cbc74740038006266a05cc57521c9022e286851b0a0225dc045895a8007000c05c89871ce2334c0bb813d12de1e8c3d389971326198c0c6896305ba1da45c48e88827b0e1400180b9130e030466985e90d8e39c41b481650d5a1bec94840c19ce217a43ab8369080604ac5e640b9800617a409e89970eae02e44b780c1057e0b5417082c90f0e258c4ad89670a8a09dc3aa896512fd030609e8997018208e6474896a8183000c09e89970eae03044c986590bde17a40df805f00c219a441688e30e4e2f944b586b50dd6317c31986ab0546121209ec0c1132619642f781bf00be018409e896f04720a943b488f511f2358c5f587d30e4e2f9433486b5111a1e4a152c2e705a20b744ad896712c60c5c1a58e0a847304f44b785e90f5208e415f82e705a20b744ad896712c60c5c13b875f21e60d2c571875501120a4c8f081650b0a09b622986b0847304f44b787a913061d9406089930cb217bc00185e9037e017c02d80610ed223d447b88f91ac62fac45b87d30e4e2f943348e8903961ad4375888d02ee066435586350c6e114c6cb8ce11fba0bfc2b68128827b1d9406089930cb2000c2f4805f00b601841c282e3159a18ac47a832b1ac62fac3938be503961ad4375879303321aac31b845319c221643dc40c1800606fc00e89970cba03043d3896f05c6000c02f805b00ba1da447a88f917d61f4c0e5839503320d84699875f12cd03062f486fb0d821ab4355873f0e7a2454118844f04da2dfc6284003800603044cb40039336000c15f86010bd20b8c17382d105ba25bc4ad896712c60d2c5a1827705262bb40b281b9081e189458340c19336000c30085e90182258c09e896704ee1d548f0897e827b0b3c164895b12de2d0c5718a3c8183266c00182d512de02e6424897e811711ac4bd40038c0206fc23c89970cf225cc01280b90006266c27a8bb70182260c285851912ee022c4ad40c18f423682001c0b9037e11e44cb867912e619cc4c980030c7e17a4334882d11c6266c06080d300be01845f287270dd61ad435682111a2903064c1850b09fe25dc4bd823912d502e623c89970cf225cc3398993005200ac0218045008e009c00182510c7e06fc02f805d017219a44188beb105a2dcc45b886711c63cac1e68977133641fc4b7896b0b56030205cc479132e19e44b98673132600a40158043008a011c013800304a218fc02f805b017206640e5883117d620b45b988b710ce238c79583cd12ee266c02f805d20fe16044b787a101830e545f2879b243d02e623c89970cf225cc33989930c7e17a402d8061017220c44168b7311c6104c1f08e9f0dd62f9205cc479132e19e433989930c0200a40158043008a011c013800304a218fc0df805f00b6072c74480c111be05dc05c829881a71e8465640c18656237c31f867912e605dc06089670ce6264c02f805b00ba02e414b8301060e1dec4b7895b01a6222c3f887d301960a941c740d392e63cac1e689770b02266a05cc97302ee03042f4805f00b60174030806f01a63cac20983cd0be20f844bb8e9f01721bac4ad8723027a0332069c06f00b60174441888b17521fc4066895b011236144bb40c180be016c02e806104ee32e484982ef16aa0cac1ad812f052e024c20783e10826222c3f887d301960e3c4ad896f01a60e6c0604479915a23d45f58478915b00a40158043008a011c01380031e6a) (ReplayFast.packedGroup 6 0x2bc721858b1c9e11fc886408b916e017403087a70116256c1ba84170b85022e408808312c6018c02d805d0a36033403e840312ed020e001895f008e0114021802b004e00a40458083018a25bc000897302b609441528977248225aa0adc05b0116000c4af82eb010603144b7800112e602a447a8ca500c2056c20a83c104ee233c7a28a2282b7000c4af8083018a25bc000897304ee193c32d86b2818b000c4af82eb0116020c20c898300c6031402f805d00c223dc47c88b70fa6170c1ca835b10961c42062c08b0153018c3b540838006257c0418987043e018c4ad805d00b6022c001895f0106261c8d6806f019a204447b82eb008e0114021802b004e00a44b9815b09b630e42a3408392b6022c141829d00c6016c021805d004e03144b9815b0cb60a94263876d11ee204406680cb010601ac3fd80a8818b256c04582770006257c175829d00c6016c0238045008600ac02e80270052101406281cb0a8e4744321821311de23d447b897b18622c7c40880cd019601ac0c043178bd21f42109c28300c6000c02d80450056017401391d10c8623bc47a88f718622c7c40880cd010601bc3fc87ff052e1fdc40e81770bee0f441f681a30c350316062898312b6022c031800312be016c0238045008600ac02e80270052084c47788f511ee30c458f8811116e033406580730126440c2a38643030225ec2c98e068303010c0228029008e009c015800312be024c881854705060a74263876101522eec40188070332200440f861b07e20efc0c085f6842703144c180631cf5031613b800312be0bac0628212854b018c02d8061079a196c2ac876c818b256c04582770006257c175806300b6011c0228043005601740138029018a056c10f8251054a440c2a391d111ee2044066806f15910a96014802b0086011402380270006257c10f82510116018c02d805d0126072c0658547102223dc8e8421f85d62caa0e5c2770006257c17581b3220a19f40d7c5eb10a9056e4ad800312be056c882902f2205056e4b9808b00c6000c4af805b008e0114021802b00ba009c01485470c9e423c4458ca50fe223d406691d100de46b44c340c58116018c02d8047008a010c015805d004e018401487610a3e12ac3a280c50b4e1e7c6a884ed043e25cc1f080930a8e193c209880f0195031604580630006257c02d805d009a43ec0d7835b221a2eec4b78093187621a4065408b84ee000c4af82eb00c6016c02e84f50116256c28d85150a3a14244c1897712e625ec83887450ec21e7c02683c521f606bc1ad910d177625bc0498c3b10ca2034062806f0aee0a5c7458294811709dc001895f062e000c4af82eb0b3d018e001895f0396260c031896f05ca0b3416c895b12ce258c13b808b0a1a0a92045c08b1326018c4b782cd12ce072c4c18047008a010c015805d004e0184014815b12f6164c2e188b3183e138c2a387670c7e113a271c00312be011c02280430056009c0148d390fa1113e0e5898300c625bc02e806102b625ec2c985c31166307c16c8963059a259c15f800312be32cc4c78d1b130d056e031896f059a259c172844f12b5022e031896f05b2258c166896705ca256c001895f008e0114021802b004e00a4045815b12f6432c0d98ac30a8d056e031896f05b2258c16689670396260c15f800312be017403085930b8622d430086610caa25cc4c3898f0bca11e2045c1cb1306018c4b7805d00c223dc45b85c311ea0b344b382e512b6000c4af86010b2619244bd84231315018e001895f02b6264c4cd80630c56259c1638b1512c5018e0e589830006257c27a851b0a02022c28b850d12b625ec4b1897312ee12ac163801f12ce33f40578e7f15a6052c031847f0099113e001895f057e167a0adc1cb1306056c4b182df12b60b1c4b3899b0f4e0dd420b800312be09ac15f8047008a010c015805d004e018401485c31166307c3b3863f089e25cc00f869908e6151c65989870a7a1b44271453da2ca38e2227c63f0f4e000c4af826b13061014697864f130e262c36890eb0bc62de42514375808e0114021802b004e0184014858f0b260dd44bd897f12ee1d8405784af1d822b14279852f04a20f844b98c87171634ba20bc00312be1404316897a86eb163c2c98ee682b7000c4af82bf0396113c4ad82d312ce266c13590f306961e9c20b83bd06ea056a227c1cb1306113c4b544858006257c31f865b0c9e261c4c586e10a79113e001895f000225cc0458047008a010c01580270052233c920825112ee196c2278d2e8397072c4b382cd12de12144c741cb8396256c16f82e512c625bc001895f0cd2266a339c7011acd19a61cc85ab831e34520e5c1cb057e10644b182d912de16ac32cc9930c5717c43b388f50c03358c6528be50dd6000c4af805b00c21bb44c7898b03661d7c2f4863d18aa0f8433e841312e517c6001895f0caa19244c3898b0b8309fc4ce45ab857e072c20c896305b225bc001895f003615161b6896a88f31a2461244198006257c2cf897b04ee106423c8545130e34042c0c00312be18fc33886ff0ecd11e6001895f008e0114021802b004e00a42c0876711ea358c2d5868f0cfa264c23c85468b57000c421895e8b03000c4af863f108515164bb89730cb63c84227c3cd0dbd106685a818f16ad072e15f800312be072c4b782e5059a))) (q (q (ReplayFast.packedGroup 6 0x22e045899a815314841ec908518b5022e001895f0d061b4481e845916fe1e4a043c0c5130602e4043898f0d16266a043c0a9010e25cc04580630006257c02d8047008a010c015802700c200a44bb8511054a1dac4c388f50ce231e465283e1082619840e540b9818a260c043897300c625bc05c895b0a3a056c15a87bd1ad6258c3308579090a264a15ac8f90fa6084a0adc08712e625bc05c895b0a3a02a4045808300c6000c4af805b00ba01844bb8555054a23d447b8987194a204463c80cd07c201f4206914312c502e605482b5018a260c04389730116020c4b380630006257c02d8061017225dc28882a50ed6261c47a88f918f232943e983e11876104c1e88661132502e64bd808312ce41c41b0852b0106259c031805f00ba0e544328d071a7e0c5c27640a9810e25cc0238045008600ac01380290a8e193c0ad80a9010e25cc167851d12b614444bb8043008a00a402380270056151c06289830006257c1848181132609ac6e185750171056e0438973059e14744ad8043008a00a402380270056151c32780c51306020c4b3806300be01841e8815b13250f461ad800312be006c1b0896e859f010c0228029008e009c0158547059e264c062898308062c721e2ce050f390c5e2d0897e859f021c1e88972856b021c4b98505098e022c031800312be016c0238045008600ac013806100520ad4128865b0ed623d4652908f08260f84520867713261064375863d0bd2263a15ac08712e61414263808b00c6016c0238045008600ac013806100521dac2c088f5194a04f4209864f0cc2262c0e5c1cb132504f6001895f07c20fac63c898a818b021c4b985170189021e001895f027a262c15a8983010e25ec2f58b68810f140404342b5859e0c5c1e2805300a21c341678993062e1bac20c89870006257c09e898b0bd22da44bd82b50d8625fa15ac08312ce018c75b841712ee25bc7d48361056910660318655159a2e445f24417869e266a1e2c3170006257c09e898b0cfa022c4c785e90e0e138218bc00312be04f44c5867d0116011c02280430056009c01483170c690b3e01480470056011401380430006257c09e898b0cfa022c0e5cd330fa104f609e896f0396260c041896700c61d940238045008600ac013802906c230ec4328c1f1cf625dc4bf898f088611fa0e5c00312be072c347896f0106259c4cd87a506c20dd4321898719a6263a109c08312ce018c16741cb932619244b7808312ce0d841ba413d80c6017c030821300c6000c4af805d00c202cc4ad899b0f4e2f3c36c898319b61dac6a288f6816709ac227408b811625aa054c37512dd022e001895f008e0114021802b004e00a420c835b01660f144b7836f06e2013404589730152264c0c0898b0cfa0fe431b87050fa102a620c80b306b60f144b7899b122225fa045c35b078a25bc1b78371009a020c3b2813d0ec602a4471897f0116017c03086610e4e1ad46e9898e827b1d240238045008600ac01380290eba151c0c08993131e453408c8417133502ce0238045008600ac0138029016625dc28684fb130625ec3ae8547030204f2059c0b30eba072c4bd413d8806264a059c41906b6011c02280430056009c0148547016625bc27a813d12e6193c1ba413d8006257c0238045008600ac0138029027a11fe128864306eb020c4b3806306e902ce02180450052011c013802b0a8e13d420c80830eca0dbc1b8804d0ec606044c9847f1306169c24c8c0d12b614744b980b308c911fe001895f04d6145c28d897312b6113e18489608303018c02f8061030110663a6898f1336382420bc2a312fd02a660f80a88397140427d81cb1305100e820899a87a3018c02f80610c9e1dbc47a86ed1ac90cde19d874d066e1e4a1e2c06317ea30ea1bad1bd056b307461d415b8dda056a109c99303031bb4324815b97262b4209ec6891d21022e4c989111335020e031805f008e0114021802b00ba009c014808312de04f40ad876b11ea23dc47c88110fa60e541ad899b12d609f4109808b0ebe41042a381811325022e001895f00b6017415a82bd05ee022a109c3750426264a1bac96b1336410409e4213808601140148047004e00ac001895f0366151c031815b0ed623d40c0c6490c01056e0ad897b09f625dc0c0813c82b704f40ad895b0a2a072e4bb81818aee266a0adc13d00ca25fa09ec0830006257c4c180c509ea146c28b850d0a02256c4b9897712f60bdc2558126818b018c3b588f7116e3f72043c59300c63b22041c0831306021c13f80c4810f021c4cd408b81261af2043c0831306018c3b588f701161962041c99b1e12020c13e896a810700a40158043008a011c01382510006257c178815b1306020c27a8545030225ec28484fb0a0a256c4bb897302ae007c70c808702790606001872912bd020e014802b00860114023802704a2018c001895f01061db48e885f10cb6262c4c9897303663a847ed910c810700a40158043008a011c013825102b6260c2a288f71022266c041896300c61964001895f00b601743a5895b019a01f45e7897682b7018c062876b018a018c02d805d00c223dc40888b702b6024c065895b015e1cac4bd415b818a266c001895f05e2011c02280430056009c0148dd10a8e190c47b88f50c02022c4c940c58006257c28085170a1a25ec4b989772016) (ReplayFast.packedGroup 6 0x25240c082bf05c63acc886894281db016c4a4876101da04f44a6850d047104f6030805b12920196032894a81db13d402d894900c20044009894f01da251428b8511129a251c8388e4f0e8a169c10f8cd481db004c00886430c362c7c47a84f500c2016c4a4815b057e03b44a68d31128e393c26483f704fe3acc099813c81db0afc02d8949015e021c232821f029a16a407685e1084213c210fc05b129202bc043804d027a212c372912b04662c8a09ed10d0096250c865813c82b7004c0088cd480c324e40ad893b05ce01840c041cb8aee2a0a0c0c65103961db20adc93902b624f40af80618a361454030894c82bf0b7c008800d001e004c66a87bd129e23d447b8ca5163e204413080c912aa254c03e86830bca1afc4a39151128a2e6c3278a4282b7056c0af8181158632cc3b58955129e0b940d689428303004400988f511ee2c7c408826112aa06041728943035a096a0c0c011001a003c0098cd501921b5c4a7415f80b625243b080110026146c28e8515129a25144a3821f0f3e253c8868cd505ca250a0adc2eb00b61ca44a4408782be0ad40c0808712ae25340ad88f5163e09820adc18102be056c49e808712ae016c4a48d17128e11ac49c851b15850ad63d48958830306040af41ad85fa1a0c80c415f82b624f404389570022004c4a18959035a24fc1668cd5129e0ad431f86490c9e19444aa89451276057c36887a503261d44755860f129a251c1e083d70a1a19fa15ac943010e255c0d6893f059a0ad20d6c1ad129a021c4ab83171276194402d894902b624f44ac8305129e0b3c13b8011001a25041a08351128e14345ad81770daa254a0d6c3171276016c4a4808712b20b3c4a187a5035a255218bc305129e056c49e8959032648ac1a08940859f1d844a182cf12ad0c1602d89490ec2250c04389570022004c66a82cf857e0b9417189390ca624ea15ac0870426255a152c93f04e30d8483d425b929e190c30d41f9858e24fa0adc08712ae016c4a4815b1286096c15f82df058e24e449f81f91281098600880130c923f6212dc15b1286096c0c0c9550f4e25620adc08712ae0b640ad894d0302096e0438957048b004400986490dda3b0c568418192aa1e944ac415b810e255c16c83850b721ed40ad8d2510a623e473d81811295056e04380130022255c16c8cd5129e016c4a4876102b608e64a3907116ce254a11bc93b0ca2084e3b481cb91ea070658f91ce82b70e1404385b9002600444ab82d919aa253c3da805b1292003c73d88f511ee2c7c408897912a624e42f280cd127619444a0861d110e1bac0fe8c72819b1d8417b8652810f016c4a48011001a004c066894f02b6021c4aa864118ae256446888d30f461e845b9883310a6250c4a69155216224ec49f812d05f2251c3e289951289056e0ad893c835f2bf40fe8356819b03344ac41ad8022003400986ed0c9a06b2066c15b127a033449d8011001a004c00e87a312aa250c376864d05aa06b630e8b2f19b9056e4ac88e91281033602d894903a62562041ceab0322348a02dc94b001e004c066895702b62534280859309aa1fa447b8767019a255c0ad894d0a02004c007859309aa1fa447b8cb3129e229458f89530d86179404189550d9a016c3278651128a24ec7a6893d0ed63ab447f82bf058e24e44a1893f003e09ac88687370d3201340a580ab093e3794192810c830315b44a3415b8ace256209ec2d91279033630888fb12b1022e4aa8087803a2562041c01100261bb430f40638b26003c00984d680c3251c2b1894a80b7016c4ab805f8c22256447d894a80bb131c27c84d280b718443b280751295011e13b81b3220a0bac0d740459b3627aa021c05100a6038c06d40378f4e1b043c9801d0676289a015ca7f003a2a02014d23104c1009e2818dfc800b000c002800d0fd9000e4cd897f0ada000c0318037132d000e4cd8063132e000c11c89628007018c4cb801d00be000c4af867b0eae1dd47f2802912ee357427a896f1306264c02e8061004e0b5c160895b12ce4ad429881b312e625ec2c985c3116622d46478601099e195c09e8986805325bc4c1800312be018c4cb867b03d6096c59f895b12f6008c6a7823712cd009e001895f00c6265c02f8d5d09ea19ec3ab8fe512de1dd44c1805d00c2009c4bd85930b8622cc45d8c8f0fa6325c2678c3b01260f841b081c112cd009e001895f00c6265c6ae84f5003a264c02d8047008a010c015805d004e00a40e987c50da609444b9895b079a195c03e8f2b101e033202fc00312be018c4cb867b00be016c02e82bf060a0c3c18582f912c6256c4b7896706c20e54432880d1a0e18ec81a82a912f606640498771025a2d3c4c18977048a10f2031c0870006257c014802b008601140238027011609440318643035a262a031c0290056010c0228047004e1f444b5806312de020c4c9899b018b0cec6284063805200ac0218045008e009c045825100c6021c0cc80c50a8e454c375816b0106264c3b488f90fa63a3c1ba896b06560d6c61986c11335020e03180290056010c0228047004e022c128876911da2bac20c879700c6020c4b38bf7010d022e0458993008601140148047004e00ac06281810a8d03160438003035a257a05cc3fb04e1022e045896f010e0664041896700c6084c4328d071975022e04587a71335)) (q (ReplayFast.packedGroup 6 0x254403182d105ce0b7449f89391b5e24f2031c02312ae1da44a3805b12a2004400688f511ee2fac40881c902ee018c49f8065127a3c3c04389390116250c66e89551daa2562045c05b12a21d747ef8940810f008c4ab800d001e145478e40659282018c49f800d002223d45f581c902ee23dc408802300b625440078065109604a449c80c900de3f3c4ac406580b62544008800d06da0ddc1bc8943009a33741fe89550e0632f2031c01111da2bac04d405f87f619f456a8adc80bb19f41fd852f0481009e32d8e96804701744a68023191a017c03189488047016c4a88023128a19e402f89490eae0034007880900ca250c0138b83074a14fc5ed8e31127624f4098894712724aa403e84fd0191009e032894300b6254401189450cf21d5c013893d010e2f5a013c05f129225342c980651286016c4a88023128a19e43ab8013004e251c27b84cf1152214c4ac8fe5170e0afc692408780ca250c3d18958804f017c4a4894d0b26016c4a88023128a19e43ab801100262f84409853905621e8c0b78939004e24fa032c8090046251402f894900b62544008800f0026019449f805d129a021c49c8135127a0b0415588510fd2164c26b4087801a003c0a182cb0a06032a032c05b12a2008c4a286790eae019429f81ed12b101960328947070a202402d89510046251402f8949001a003c4a684f7010e24f409a82ef1272083449d83b511d2041a043c065128e2024011894500b625440078979017a24e2032c80900b6254401189450cf2017c4a48757001a003c6778697127624e402e894d0a06083202ec023128a016c4a881a712b1008e4ac80230ada252a011c05f12920034009894709f2008c49c8065129e0f34043894d00ba229465284110cbe195c49d814912a9021e4a38065129e017c4a4808b0026021c4ca4065804624e406b8943061a019206bc08b00b6254401189390cda1d5c06b894d182e256206bc71300b62544011893900be0e1426c8949128e13e400680130b72123c043840d078213bc3db86c712a5021e0078b131101019602d89510cda1d5c7f289588047101402f805b12a202ec0118065057e021c33687c7085615243d587af12860b8416b893b192224f2043c065080a017c02d89510eae253c043893d05b60b1449d893f0cf606cc5204087928e0f3403282bf00be252427c805b12a2003400985d9010d019602f8949128e13e4202805b12a20034007801300ca250c06b894f079a12ec03e893d06020da4043c9550cae1044043888081af02ec4a3805f1292016c4a887570cda035c49e830115f615243e34065880a02ec011805f1292251c27c805b12a21d5c1c28065129e19b406b893d0c2632444aa893b1112229478340d7801a003c03e80c91012021e6468f0680cb02ec02f8949128e13e402d8951001a003c00983cd097601f449e8065127631344aa865708222204646805c80cb251c1e6805f129213e4202800d0026197c2088883175206d202fc05b12a20044006800f0026017c4a780651cf22514043893901ae250c076893b0cbe0b8409389470a260f34208888b0fe220cc1068cdd129a25542948fca824f035c4a18087127203b449d82e100b625440328e79128a017c4a7865f002200342918c4512aa01a466e828d129903b606b80871272016c4a880651cf225143ab8011001a003c479867b0b5e109449e8e53127e07bc4a385130df9035e02d895100ca2f8c043893900b625440328e79128a017c4a7893b01ae14a4291894d128e1c2c49e8953094a252a06bc05b12a2019473c894500be253c32f808712721d5c61f893d05b63c3c4158c3101ae24fc17a8bd91f5a251a06bc05f00b625440328e79128a253c32f808712720b6c787882915d6004404dc00f0555021e02d895100ca39e44a2805f129e0044006800f013614c41fa893f127a035c49d82c3010d035e33d92ce810f197c0be8c2c80cb017c4a7805b12a20044006800f12b200743d189551286252c0cb85e9036e251432b806501361b4c49f893b0592035a032c959003a255402f894f00b625444a581970bd206dc4a28657095e1e8c4a18065129a003400789390a32050c70f888b0fe2032c1658425127d01963d0895880bf252c02d89510cda178c0db83c312b1016e02f805b12ad0186006800f0a36050c614876a80b7018449f805b12aa09841228b1f058e0b3416882d311ea24f44a1893b127200044a0894524823b444a3405b80c224fc032893905a6021c4a6823705a6056c4a782130c9e25144a9805b1292149c34186bf0bca266486f8947127a14540af406580c224fc008801300ca253404382c7059a0b4449e8943127600040d68945129e157c30d8b971a5d021e02d8011002633544a780871276060427a850d0a2e251c4a290710d020ee44a940878026004466a894f00c224fc00786830556004c0088cd5129e214c47c87690ed6254c327850d0d7e17944a28c63128d0196030893f010e019431f8643129e254c669895880cb021c0e088f512821da415f82c7059a0b4449e894312760cd41d8406180c2251432780ed0022004c63d406180b62524030806501da016c4a48061015e1d840938753019a24ec0c0813d057e0ae4417847b0906434c4a9412780c2016c4a4852f15a60fdc13f813d12760bdc721910d024d04f6076806100b6) (ReplayFast.packedGroup 6 0x3c01180390eca28a40a5808700ca191c026849700e1019619a8064810f0cd41fb804d00cb0dbc0fb8dcc8047052c01c84af001e11ac17f87650f66018c13d898500e20fdc0328023009901c6257852f239613c403a80d5087101960078a2880c700e4323800f0eca1ecc17f8a29066a09e48ab4023866a455a007c00f06960bfc13d8062801f0d2c01c846b013609ec011834b007214bc00082ff0eca14dc14980df019e003c1fb882f02c6369423a84830866180c34a85eb2021003e01182ff0a6e033c1a5829302960544000803908d614bc00785b309e20df41f083fb074606340b28deb20a6176c3b4402380ca000417f878b00450196000803908d60d2c17f876504f614dc14980850b0a00fc22c845d08a601940388169242a29f2038c34b00020bfc2f583fb0eba058c0b2863d0d623e8c09083b280cb14bc1fb8163086210cc068882f0906063434a81692021008e1a5826f00462f1a01cc08700723e4c1a3805a807301c400782ff00ca2b1c5328765155e00e206bc0f9071900e65148ce904f200e2032c00f00e2021c00080bb070a244403288ed11ee323445b82a303fe035c3b28aaf1e86247450c8a170b2633a42df80f90bf6289206bc1891e7d026e3d38b4306f9022e6df8a7c810f01c40078087068e016c045408780e2003c043808b85fe1d945578a83143609e429b806f011333a452b408785fe14ec044924104f6016c14b8537202e05941ea84c50e9e2d04511407180e2009e3d4802680e32a0c2b38a2902ae15040388001001e158c2b290e50ace021c026849523ca0bfc05f808b00de0e0c2ad809b07f22b8415d409b9bd629946048a74811709e414d80e902ca45641934087a1ca28a413c85b680e3159c17f81570aca43940308a2880cb01944e58bfb14e101967d487691392198c530406186de373411883b280b709ec8c040278696000417f8157004d003e00782d100b601845018a1105fe018e14981890545018600782d10696284202dc00104f2444a013d14f004d003e000800f04f2270a013c79300470ef410c826e8027128460682630ab9003e00082ff001e276c1498189054600044e6401185fe0634149400f80020cd44e1400d801a252c2b68958801b008c4ab805b12a20034007894700c624ec01389390a2a01944a182e500c21dac4a688f511da23dc6528c8d1022022c06480870eba01bc49e8011127e06cc8d69103220a253c0588013128a0fec02f90f5081e169c38181208023008c4ab80651286251c01389390a2a0b943b588ed15d60044007827080cb018c49d805b12a201944a7867100e101960328955128e008c4ab802712721454031893b00b62544008800f0caa1d9c43788f511da32945758013128a026c6ed893e81370fec33e8b7480cb251c0118957004e24e428a80631276016c4a8867700e2253c032894d0136439c3b58d2f127a0b4c4a2893f03663f6c6b3409b80b62544031893b0cee01c44a7894711ea23b46528c8d0026022c04d894480e3018c49d894700b6254406b88ed15d63234038808b05e2136a06bc05b12a2178c4a3802312ae009c49c851500c624ec873876b127a0afc16980ec80cb251c0118957004e24e428a80631276016c4a8894f00ca439c3b3876b127a196c1698945127e19cc634406580c624ec4a3805b12a223d44768ca5191a004c045894500be31a42d48702804f0194031893b128e008c4ab805b12a2004400788ed15d63234045802708460a944a14027928e23d4652805b12a2018c49d88ed191a022c02e89450026253c575830909b601c2009c02312ae14440068013004d01c649f80711a490196031893b128e008c4ab805b12a201944aa8ed1128a01744a4886f1f5219544a780d712861704038893e81af016c4a885e3057e008c4ab82d9059a24f423c893e80cb018c49d89470046255c02d89510cee01944a285110ed61d9c15f865b129e178c06b894305b20b3449e80ed984a24fa06bc05b12a2178c33b802312ae035c49f82c7127a064c18140d78bc619dc0d98ff10756291c381407180c624ec0118957058e2504467893c80cb016c4a88063127619dc4a3802312ae017400f89491f5201944a1800104d624f45e181f880cb016c4a886770046255c16c82cd127a24fc0d991030d323f6c91b4063928e008c4ab805b12a2018c31f86670cba198c4a2894f12aa019403880d711da39ec7d4894d060e252206bc02312ae018c33189550cce25144a3805b12a23234045809b8fb6254a038c02312ae01c44a180630c7e199c4a2865d129e198c4aa8065037e251c02d8951127200840308cf7129a23b42508c8d01160fec293843880e3018c31f802312ae199c4a2865d129e198c4aa8065128e01c449c85150ed6016c4a885e3064a008c4ab8515001a003c47688f7191a204404580c9010e1d741fd806f127a18e413d8163236901c602d895100c618fc01189570cce251432e894f0cc6255403285e30136349413f80708137016c4a8802312ae018c32e894f0bc6199c4a2863f128e21443f4808b07f63b2c04d875d0c4e18e204dc02312ae018c33189550cba253c36889588117008c4ab894909f6134a038c75f15da1c0c87c406580b625442f1802312ae0b4417382dd05c624fc49c893d128609dc1928071202d018e4a3802312ae21bc011895700b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44e68cf902fa0b545d789af1c4a388c7198f731489085e0cb86cf1435078e54081971b7e27a451882c10056249c53b8155143629e42c1806d139a33e40be825503c60cac196832f0f261ad42fa88bd118e30c457587d311c232547ca81191b19078e12a817d02b1073e07688250345070e5bf916e826704cc5ac418b87b23d7a0bac45d1e2a078a054c0b5044d0156096801d00aa10040ba802081071a2405486db0105061613d8d8682f3467c691417587fe1002085c75f0c6903d6101813481d327a48298a1a81cf1d7c43840e5830a1e22046caa513e20b1c505405181d2039c0e78312804b03cc072856d004a3e4c1408f5106e202340fa8043042e086c821856306f204bc2b5805100a603d43da818b0e921ab43758175033218c403a8763021605e495f84a30a4213c421081e9057e2ab455091531531062e26f808c81eb023401cc4ad007231da072c08d02662112046c4ad0502014c07a813320010096079808d004a49ba046c4ad00721f0a012c1331f2612b4118822500ea12b409980f31f2600941188225038613141bc8371031604bc0928563126e1774072808c84633e4c2568273235e1a342b4408d897e17742a6402581e60de41b881331f26062c25684c10986089403a866f011a070c012831322e102362b7808c844b014c2d280f4831715ac19e8195209a324c26185e70386182a069c6ef25d5018e6da89d923ea283a006c039150600743ac8039001a36cc031875b0eae065c7a18a1b11d229ec53389e914fe1bb4069907f14621f640c58ddd09fe241c5228d071a0629b43e08a79099621ca069c01d007229fc50d88e913d21d64533875714f600347a181971b66018c3ad8a5709ee062c3d180d311ce29a403686b50ba229e20c5c6ed124e28c43ec82c11bba08f448383ed07de341c0c5421f94f6301c5224149865e1112069c7a306b60cdc00b400d81a600341a6819681a7087c01c8a570462052401c80630eb21d6c3b28a3114ce1f6400687a1005608944f48b33139a2df44d789710656034c0cb4225807200343d0808a8293052401c821f044a28c452b8039135e018c1b08039047225c4541832b01a629f211cc039046f27a4119c01711d22a0a112c7590072299a0a4c7590072299c01c821f14ae00e452282250462052418886ed007208cc8b98a78846700e43438adf150508c601c875714f5089601c80630eb21d5c0b082248453037c0384225862209d453d8a3106c2299c4e686ed033e0b248278896843f15dc006c0391505000e00680030d0908660018dde8427000c1ee420d80060cc20e3c003038d082e0068003045107e6001800d07cd07de001800d078d07be006800310b900c6001803083db000c5a341c9801a000c6d44139801a04e20e0c00d00060f920dec003041506de00680031ed90366001800d01b106d6001800d0449069e00688848317000c8b04181800626420b7c00311b105a600680031b21057e00680030715057600680032055056e001800d09d50536001800d0f9104f6001800d070d04d6001833282630034001890e8253000c0068f6e824f00340018e82824300342a54119801a3672083c00d00062b62076c00d00061fba06fc003001a1faa06ac00d00060922068c00d00061f92024c00d0006012205ac0030fcd00ce00180328137000c3f1409780062bd2038c0030fbd01860018b24807301843ac8757007101863ac8757016a018404b856d0eb61d341a1873a80c3018404d80970eb201c403180d1151e1edc51f8a7516fa353c4de40d18eae1d6c3ac80b500e2025c04d869102ba1cea04dc0970eb21d5c05a807114da1d6c2b6923f0eb21d5c05a8f93032e15b400b81f515ce025c3ad874d0e92383408c8f8f117e06f47d98fd2812f065c3ac8757016a01c42b58097109229b404d801720c21d342db909d06de0134220835b00c61d247c9831d13ee1ad45508a990f7e276a04dc09710921d643ab80b500e214e42b5819700c61d343a48d3b14ea2a3c2c98f9304ca0ebc4de801720c216dc84e835b06de38740268d07231a241c5ef4097802e1d643ab80b511ca06247c94087a51628ca038c1970eb21d5c05a8f9300e21b0c0c5874280e31d24038819701361b14043831d002d021e0388197010e453437580610eb21d6c3ab874d0d52005c3c88aa114ea2a6452980971a0a31c204dc7590eae3e4c05a4087832e01c400b87590eae02d43a4919280e301845538061151e1d6453a8a530b261d643ab80b50eb61d342b58071002e49fc897835b1cba1e72038c90b116e342c18840618eb21d5c03040638eb628443ac8757140601862b680b48073158c05a402780ce114c20e401384f6063436a4011944e28643748a16801f00e4007852f00222d4c030401185fe00e40078013004e055c000876500c601d42b2827b21ca00440439289052a0a4c06885d30469018e0078061804e2a0a009c52f0025004613d801080470c9c514400f8046003c5414023801e00e42978765095e01c48728087004601d435180632395008e01c852f001e008c03890e5010e11ac17f827b20320f7c2188a29095e16dc0308647009a125c4c24087807209ec51485b7010d01c6011800f0eca000417f803f00e21ecc563826e80e300e429787650d461274514833504f216dc043845d086101962f58c128047) (q (ReplayFast.packedGroup 6 0x199c328865d148a29ec0108a78829f1c4c0068a811af6003454086630cc2273452282fd029d0836541834d14f906b60d689cc8003003454082cd05a628c400089ae83d7192458d405b801a2a04286851b14ae016c4d741e586420ca41a28ff283c729dc0068a8100d2146c06689ae83a71c9439082090896025a0e3c05d14f505e60068a810cba190c4e68d3914f5059e02f8a448047028c154811f1e3d00860ce866f0bc60f644948c6300421b44370816502ce008a010c66f0bc605e46b8853b00420f642ee892918c6058c0b281671dd219bc2f181791ae214e429983d918c6110c0e3863707f211520e3c7050eaa116c317843482f30f642ee866f1252178c63184ad02ca05e45ab84610b121d4c011d043020a008a0d7c1b903ad06762f385fc830f061c3388bb082eb09dc5fe41738d821d24356831b0f2505c60d0835d054d05866968ad082bf0d2473841598c8633ac75a8cc080d701ac154415382fa1f3a0a7cb9d175a0f5c872413f920a1152003c007001904b62dd8396825731f43b6411794760b34506410192fa03de6fd82790ada348c0fa8e091b9e0e7c1078536818332ac8c840bd8456046c0f740b79bf61e2c036c57f1a4615b40f9841c80ab0b7402a406980d214047a140698eca2abc53a856d14cd015632e817d177d010e0f2821503cd00f617b8e188057299c1b0800d15020b8c2dc8a830f4a29fc12a8bfb11ea23b447c8d6315d61f4c1ca8117161e29ec3ae802b0de61bc40a6402b85c609541b08f9d0cc6333c7a582a919d6112c23381c6803b0bb400e40278bda06ba006c00d00d1007613c82950526059443e8043020203da006c00d14ae2a0c50d81970b06348c3c581f5004d00363b28a830056007401e8cf9001a280c53c89cd124e065c50d88e900aa27a4518817d0586095491e8baf02b229ec19585e9027e291403684f714ce33d421487070ea6053a036c25502fa0564197832d05862eac1e7820d10562ea475281b680ab1d943d181e2801b2a0c1ce87650056007401e8cf9001a29e425989cd124e27a402a8a450a5a4724518806d135e226405b837f14f502de12a86ed12123d2440588631196238435c89791c8241cc0ce872502360cbc08c406d85f6286c18f8a7c80ab12cc2dc803d139a007453c84050e1626bc8e380b6801b007453c84b3001a1d945338055148a2a0c0158c4714f629f42f48a1b04fa12c43aa40558b7236cc53380bd15061d9402a8a7b0eca00ac01e89cd003a29e44938a3100da1bb481c815f02d102f653385b91b6612cc00e8a79007a273400687650cf202f44d7812d057e0bd41778a3113d204ac44c817d1506005c049802b04fa03041ad82bd0332175c5de882a818313dc01e89cd001a41cc4308a7d0bd20302096c0bd135e19e401e89cd003a29e400687650256024c541802b170e28c4170801711d209f44f482b9056e05f40cc835b0bae306c839412b8b7236cc54189af14ce00345c38a31112a2fbc4f440c1973e32343ce8de1099d01b61ce89e880d329dc57f8217150500f600e8a79001a00f452b823313d201b4134828f148a26bc0b08a7f018219ec53d812b14ee14d4034878514ce1bb418582f918e2280c3ec8b208257003401e8a5700da09a452280c10cf629ec0b08a7f0466007453c812b188e299a095c00d051e148c5ec8b5105f205d2060c03d14ae0034036828f135e394c3c0878314ce14d418582f914ee32a4518406d82c200f452b801d14f229fc54187a1025a1e8c53b8a67146203044d7830f03d601b46238a7a818300f452b801d14f2353c50182f900da311c53d859b14f901b60068765148a21ec6e5403d950601b453b803d135e007453c81bf001a1d9401592b5148a142c1e680c10f4628c40958a7b0da6299c25b8db302a504ae00e8a790e8e123c32b83cd0a161bb41c0824a818300f44d7800d256a29143b2802b00da29dc00e8a7902e2312453d92af14cd01b601e89af001a150c54187a11f0500f611b800d007a144c27e850f148a299c53b8691138d00f603e801d14f21d9401e8a451f6a2ea4458806d14622a0c0158c2314fa0e6c53b406d95061d9402ac7a303c6005a01ec00d0d222a0c01e830b1fc900f6541807d050602ec00e8a7914620b5c61a8893113a2ea457587f1108e1f4c4588fed007a299c02a8a031dda1e840b9405585ae01f47ff8e1d071242e201eca3105ae1d940158691124e1dc43e28a7713520be40a18a030fb202642e2814902310076036801d14621e8c541401d95061a9c03687650056003400e81d300aa00f43e1801680ab0154095401d803a29ec33680c1032d007603687a114ce27a453b801d0eca00ac376821f139a0954599864d074e280c522812b085a188210fc76500561bb4533806d0f4236cc53b801d070a003410f8a0305f22ee411289af044e22cc48386e3194e286c52b835b04fa388444a4227935e089c43d8f7914ad089e6818d60844b087c5018bb909ea1d9401586ed14ce01b43d08db314ee003421683d3148a295c325848f241e323c03b421f8eca00ac376861100da1e846d98a6714ee00346a78ddd135e241c3ee92c3191e13d410f406d844a1d940368a82844b1d9454080171506078e54081970676382c0aac1050e5901b65408197042e055453c8a771b7e27a40158a3103c6280c50d858314ae) (ReplayFast.packedGroup 6 0x36cc653406194ce017c52b801d14ee00345408d1711ea2c7c324838511da323408d86ed0e3a16444938c970c3208ac03081ee80db0f3428b8d571a81016e913825680032a0c000839900b6058c039405b800202841748a7d010a29fc00e8a770696016c5338db300da23b4646808914f61d7c26880931802286a044c8ed173e23d458f86ed194e33641ad80931b71000600080e51435000653e800101ee286a000c00d15020e1453e834b003a29dc02d808514fe280c000814f139a0b443b788ef175217a4308828314ae02243ae8d43097201bc7d2816302ca1c6c10b80e88113295c0068a810ede23dc45b88ed191a23bc5d4801d14ee299c6d98c09159e334467380d71a3900065018a7d010a29fc00e8a770696016c0068a8114f6026c3768001139a0b440954001800229e44678a1a8003030403782fd14fa280c00e8a770696016c0068a81143603dc3fa8a5702ee20f452280010111030617e834b1b11028604d814f14fe18fc0068a81008e273432e8c0314f101b613b800d15023d8c0368a57230226ba04dca7b001a2a0404d864914fd026e0068a8114f6190c32881ad14f102161a58c5080e71d84174838f143501b600e8a77001a2a0428d876680bf29f401eca83001a286c2c1801d007a02dc3dc403d8d8201b2015c01d14ee0034540851700d232c4522401d803a021453d401d80be00ac5018073001a2a040e5801d13d200f41128c2f015e026a042c03d00be00ac5018073001a2a041068a31044e072c00e89e905b21da447a8b1f14360894376808501372f244d740858a4e09f43b080af08ca13c488c83e119020af202fca83148a00345408227143600ac501827d007a1d840e5871314fa021453c86c718ba07f4486884d20d644640f282bc805701cc0068a81041a28c4113801d13d20b643b488ed15d62e7c47a8b1f007a131c38985b9053a0d84154802b139a017c53d81eb02e2329c293811d148a06a40a6405f801a2a0411381cb007a12cc112805f148a02148a38a78805700f40068a81041a28c400e89e905b20d8403982270ed223b45758b3314f629f42f4875d2162066438d8a1b15062e7c26387130d9e00ac48b86eb03fa08ca00ec00d150208345188227018227341718bfb11da2bac00e8a031436026c53d87d9161d026e53e803d003a280c06089cd00e6131c0068a81041a28c42f48a8306821b3c015891703fa2e64375813e803b2a0c106803d14360d0400e80a114f215f468a819501361c22050ca1b068200f40508a7b14fa030e3b082770bd206e40fe871b01c5028606089cd14360d0413b800d1502083451882e3044e2fec47a8d63007a1bb46c786b5014229f4071884d1311030650d8a830b56373c050ca7d03ea345204dc5e514f902161e68d5a80e700f41138225001a2a0433186490cc227340b38a7a807b089c0068a81150600f44f4807314f202143318649139a29ec04d85e30dba206a04dcd151505021601e89e9150601cc53c800d1502072c5338a7d1a2a02848e1407380e6003454081cb14ce13ec11386550d6e0f3c60540738182003454081cb14ce13ec1068a31044e1c4c0428d7b0ece23e43e988ed191a23d45f588ef175229e401e8a83047216e44938f991a2a19947cf81ff0792025c04d88170ffa03644e68255072a38ac03980c30262073206cc8ef1752072c0068a8114ce3e7c0378a83007a27a468a857b031e46fc50d40c1801a2a041068a31007a27a4166823114050216541803d13d2003454081cb14ce13ec1068a3101820afc16682e305ca280c4e689af235a064c2f3806f010a309436d863f0c1a0f045f340c1807a27a4541800d1502072c5338a7d1a2a1994050c3c10b6900f6541803d14f215ec060403d81b20284501820d1462003454082d9039608e41138a6709f63ea44778ba911f21f4c7cc88ed191a2e7c47a8beb187a30c425989270cca3e7c7aa8129079a01bc44c8287148a084c2a089cd1f420bdc01e801f01d604dc04983951e4a16740ae40d9801a2a040e5822714ce13ec3898447018229e46bd90a08183286c5418a7d0d8e17942be80e081430834518800d15020b640e58239044e299c27d8fa911de2ea447c87d31f3223b45758b9f11ea358c61e8c31150616e43e0835f1c3a40d40508fc3023e3e6c060817b102a205c0a38fa101b2037c53e89cd049a1bcc0af863f0e4903060068a81041a28c41138a1b1506047c0e58a6705b23ea44778c3d11f21f4c11c8fc311da2bac3e080a106be13ec5d48f99173e30c41ca809904aa27347d0810714fa051c36385e5018234520a3c713001a2a044938a791af61adc0fb411f83960034540820d1462089c53382d91f5223bc61e88f90fa608e47e188ed15d638741af84fb17523e645cf85b9124e025c40b8147072a3e840ae411b8236047c792423184ee08c450d4239950634541ad820d0fb2286c13e8e0914f908de05884f2844f089c53f41eb801a2a045188a03059a2b444768aeb173e19243ec86ed122e23f415481eb099a299a0e5c1cb14ad08ce6538a7d14f617a422a4231841a28c40068a81057e0b8c16c8a83139a27a41a085ab0525089e54190411435089650d8a830b8e1b3c53e421f94fe003454086630cc219246bd89cd148a29ec2f18b6881c34a7407042178632286a10aca790c8629ea107c00d1502))) (q (ReplayFast.packedGroup 6 0x57e00387b882b7001c507414f800e2aa20a6c00714a1051e0038a72827f001c5574131800e153a095c00714c5049600389f48247001c4dd411f800e1a6a08ec007153d043e0038a968213001c34e40f5800e2aca072c76b19660b644f640e385ca3afa012c025154d014606a88dc808f0b3457791bc804b2a0c0718024804f001c556402594521cb40138025145236ac8304027804a0444013402594520a04072843f08821a94354869f06520c9c8c7831904860cac19f804d004a04941bc8111008e3ecc51480911fa6001c0cc85ff155a28fc4fb8a65142232ec7938853137a23e4801805081cb28a40fe8af720861cb2071c0070ab628a407980f1155a0a040fe85ed16722bdc375914d0d6a118482186c31556010484e8a9909ba08747e98b310332012c2138477154201d462b88cb163e340c61888f511c617cc3b3871f078213d4204843114a5026613e8a12810314ec0c5405f89ce046200bc42f1469001e00380168073075411a4007832e001c01c8000808f04441ac403d82760d941c9401d82ba0b041cb8099065a08a2006c017144d00060068a81003a29dc53e80010a1a00f452b400194fa286c02f8a7903fa2a0c53e86c70bca011c4f4808111de30f40068a81000228c416c801d0d621ab423e90211d8a181c0bb828706562dc439887b880bf007453b800114620034540804713d22a0c04088ef187a29f450d89270bde03ac02f87b91af6000c2c18a5681b737cc35886ad01b611f4071405f801a2a040008a31008e27a4541808111de30f40758ba901ca371402f40eb85b23e42072c71301ca291400e8a77000228c40068a81008e27a416c8a83010223dc45b88f90fa603a44768c8d124e05bc03880b500661f8441d8891139a03ac08789af01ea04241b287d90712037c06683a914cd043e0a187b08213007453b800114620034540804713d20b64541808111ee22dc47c87d301d2249c0388713148a03d408480e10836037a084ca83008e27a404088ed191a2e7c00e8a770b2e1e7423786f5038e299a07aca7d1506011c4f4808111da2e7c00e8001146203d45018d39019a29ec6d9877e81eb2a0c02389e9010223b45758b9f001a2a040008a3105b200741b38171038e36ca075c9cd0d1e1c4c541804713d2020447c87d311da2bac4778c3d001a2a040008a3105b2007453b8287214e05dc0a189af003e03ac1c8824704b207a46fa82f7140503ae0008a31003a29dc0a189af027629f4541804713d2020447a8b1f0fb20d8c69c8179019a037c53d885714cd03a60a487991de103960068a81008e27a4541808111de2ea4666805f80be295a045c17d0fc2015414380fd03d9011e023800d1502007453b805f14ae143454180011462249c50d808b04f20d047e787b9052a1c4c15f8e7b11de23dc47c8ce9175222dc3e980e50fb203a48d48193135e29e40a1807b19be33346e285c507260e542cb820301c103a600087d914062a0c53e86c11436003454089cd23d229ec7fb816501b503960068a81003a29dc02f8a570a1a2a0c50d80011462011c1a08279052a0afc73d88ef175212dc47c87d311ee22dc6748283124e0bac17689cd135e050c03d8cdf0b8a1e642248f0101ea0e4a023c00d1502007453b805f14ae14340008a3100de286c53e8279021e33a425c8585057e0b341718ba908ba280c4e688ef1e8a011c53c40e1812e206206cc5ed1cc1035e2f58886818b02bc436911b1979020e057875d09e6446c4364081801a2a040008a3105b2007453b8e7b11fe3ab43b5876914ae299c4d78517041e29144e6805d01060852035c0c50ff201ac04080fd088903163f980df1dde08b415640c18a1a33a2023c00d150200740f18767196618fc0238a7a814309dc7ad884f1741026e17682771eb6213c56d40858276046c1c940738a1a3bc40ad400180022a0a030c75d0c650006000801d143629f403085b3090611ec59c406194fa286c19d83711731000604d800080570cec19c402182fa06f2000c08514ce018453d802b01420034540800113d2280c163876b143623b45758021179e1e9c0398a5706b60dc437482a70e060f8453e819902e63702010c00113d20034540806114f600ac050808514ce007453b892714fe03040108a791af60b1c3b588ed173e2bac1b388f7116e2b3c4778c3d1862330c2df848901be031408c81ed24cd031609180f905110086050806114f60034540801d14ee00846738a44818302840068a81000227a40308a7b00560b1c3b588ed11ee22dc0428a67003a29dc5678c8d11de2ea41c28a571f9a3f54673838c814f046410c85c280e7007450d8bcf00e50216042809b94360db419d809a810b280c50d808514f9028653e80a1143500ae00e8a77001a2a04286802b14ad028600e8a771b620cec04283391405021619d806114f60034540800113d20b1c5cc875d0bd20d6c18c870507fa1c6c31981990c7e3aea030c00d150200044f4801d14ee2a0c50d805f14ae143403084c7010a0d6c1b683191406118c163876b11de23b45d48b9f15d604241538a7d03320684050859901da2014062821f1d4a2f2405340a186b60cec6288ca681372e6453e408594fa2a0c50d833b173101ce3d3833b1c1e0df2030ca831436018419d8c5114f9018602f8a57003a29dc0068a8114fe345c4768b9f00c2) (q (ReplayFast.packedGroup 6 0x14c0a88a0900ae0794324852f098e007c1fb8081086611d427880cf0a4a00cc0ea4081838e284409781c702b6177c02981510072015c1ef83f70bbe14bc031801f0926117421940578bbe14bc031801f038e083434481b70082116421d4039838e056c2ef805302a2052c031801f057e015c1068689036e010401c808080af056c00d923100d2014c09b804b114228140f28ce52091014e0ad804b1142006c0e3838500a6282432486ed00ae07940488069028e48c45618dd711ea23b458f8b9f18ae215c05e879c81232844086815b0bbe018c00f82bf0a5e03bc04881c7025f02dc003405780a604340ad85df00c6007c0e382bf0d1206dc58580810a5e0e8402b913c8103018c344815b0096228450486ed0c92177c00d8a05003e01a40a39231010209cc6648d7880a7056c2ef8063003e0afc0c3815b0bbe006c031805d00d2012c45081e5209223b4646805307c200a2029c15b0bbe018c02e867d0096006c00f82bf025e14ec83380530e7104be0ad85df0036018c02e80690096228450281e5209223b4646819b028e19f400f82bf03aa09cc64b843501260f043bb8de4821b000450840b3843e1aaa025c1c700c6056c2ef82bf115d00e60d8823c8037056c2ef801b0072018c0e382bf02ae012c1328d151421012e1dd87a9142100e62a082bf00c6007c0e3815701de0a4409780b30266018c0e382bf09361254026825f0096079c0ef810d14221ea401c41338a82007c21c843309861a2456540b380c6007c2a082bf038e055c148812f20ce0fdc272804d0096097c0f3841f14221ea42f0401b8bbe018c0e3801b253e173c09980b28067177c0a3852f00c6007c202891b13ba0afc698850d11de23d447b8c3117522c7c45b88a3051a0a1c2e2848708ce123412e807f050a07240198b290e2a21fc1e483f10c2d097625e83c104b90a1e69888ef175214342ef82bf050d0a3628685bf050f04dc69540a58bbe018c45081d50a021d9c47b88b704ea053400f88ed191a133c1f082730dda11bc37980a50b2a282433e84350782470a052c4cf01da2d940528d5884eb164c68542738b7209cc22c84a884e7075424388a10a02330c4598c1f1a2e1d9c32a81e504e617544f7427380c6177c00f82bf030d083e14182dd0155013e33585e30ebe1c0c7f888db041e013c3a0427185da02fa091c2c5024509be341826284d31e4c113905c84c7179c61b42618bc619c47084255a572095212dc16912e90966225844d0d950416082818904af089c020425582ca21f2125c3410493414c55d92b902ca0a620c2c1690eba0612123c07d05ae1abc6884245832e024c4bc40b18162065a121c793044e2dfa114c3930283050409d8228848320d44eb8667149d08f6596804c8037177c00d8062847706640e541af8ebe17ac0d742398e42112c39241f98cb61f5a018c8e303f100be2c98030805b00bc016403b807621d2000c573000108d62ad800081e303c400040f381e60002119c557000108c62b68000844f15c400042258ace000210fc4410001074e21f800082d312bc00040318dda05a2016c02d006106d60da889a801300240e942198f9a0032081c4b30205085e2a8812a82f305e411d41d18f7604aa0e1c1d11d5100fe01f81c2836f1a2422b400b801606da10ac6e70019028617680a0841f1d7c5bd420d8d124b92101c90102c5045e08b814e8337066c0ad41f798da04aa0f7c5c90249051e453814683d71e3400641e9a34a0dea0a6d23302990796816810e83ab485c09541d1957200320e6d0bd06f506ae5ca816281cf2afc09240ab9b5a05ca04ccdbf004901d664d8162808736f40e382bf01ce0b6416f8a33134e010c51b80751476022451585171a8223b464680cd010e033451781b31472026404980ab221613541f09014813302646e84089803e19f40ea4075838e36f407382d9008628dc69c8a388087039c16c8043145e039c16c80748087022407382d91466010c0e88a2a8113039c16c808700eb071c16f89a7019a36f2021c61101ce0b6416f89a71b7a071c15f80cd00d228bc04380430c7e01d43478a3b01121d9a021cdbd038e06ac07382d905be269c15f8dbd003e010c51f81a985460002073cdbd038e0afc4f082e5134207ac03489e7008a07a40f280e713c6007c0f78d81039a27cc55f8ac31bae022404981a913be1a4c15941ef8cfa07542d68bb281cf07ac4f381e901cd07ae6de81c713c20b9406689a083c7191c00040e793d6145c4f08dbd038e131c02281e503a227bc0f188ed1a5e35044f689f30e06039a0f1cdbd038e0afc64684d10126078a0e8c1d1080e23b20f4cdbd038e06640d98d8103d2278c3278db683d336f40e381b31b0206644f082e51342131c03481cd13e62afc56188f5163e3a7430c41e5838e0b6417289a101560afc15982d9038e0de44ef41e39ba209f44ef41dd8ac200020e6c1cd13e2071c6de868f0d32277c00085ed0d823f8c0268379108907560d9827f08e6010c7f08b3683a3193c0ee41cd93ee009c16c8a3e8397192430c408da376154a030c5e900c1001e003808c838f001c2ff4063800e018a0d6c0070c2906a600381d0832f001c2c34011800e00420c9c0070f95063e0038b0c8317001c464417b800e141a03ac00700e905e60038ab082e7001c4ec4167800e2a320b1c0071265) (ReplayFast.packedGroup 6 0x45c0a58199045a18f409983e1149e321c23481090916014467585991de205ba0a5ca0d005e289485880bd13e5042661886c881db1bac0a6823114c21434498802f0bd21844112815f22f229c4512815102aa03b408488f511da23dc35a825917d6323445b814b099e3bc402183e102de40541048205033206cc0e289d682ab18fc62a81ac82131d7c3758a610a1a2a5449885e90c2203b447788f511da23dc6188ba917d6323445b8dc5099e11bc77883e1202a18cc0cc81b313ae04241718405049e025c43c8b1707e505465068117184e1ba4476846d15d6008a0a6c2251e8500be017837a81f33bc476b8070805f00bc112815f028e288a02ec225151100be02e8225046200bc07c410d945a143451940f981ea2a246988a5e81db2a2c6988a60805f28e4511822500ba2a8c01791f311ea2c7c54d81cb033203b402181e921960732076c22500ba47cc07a88ef1862320c551802f098e2a244768b9f026e143454988f51ac62a6c58f81cb005a351c61e8ba9183e03b44f88e6b00da060443c80f906ca0d8c3cc811900ed03e66358201096d03b6112815f04f2052c1a98461008233a40378604805f089402e8aa301ea23bc6188c8311ee22dc60f8069026e2a245378a931536164c778802e80bb017451140638ece1dac2a9863f0646045a02ec22502be09a40a280ed044a057c11880f90296010c52f805d151227c4549850d147239ec47c87d311ee22dc47a8beb11de30f45d48c3115461adc497810d136e03a466681b5149a084c03140f981da089411886b5030a017607c8a5f029a062c02e91ba829b010c3b58a9313e223bc5d48a89199a395c526805d136d052e1a0879281db08940af80ed028f09a40a2c0010db503b6112815f0002089c82e8793026e089403482310d6a03b4020821d20ba09e414c904b00de0afc67441378462297a099c3fb202504be1ca9099072504a62f4875f0cfa06cc13f81d682470d8c1268bd11f3a08e409a408b959a23bc61e808a80af015c0cd410d8a2a091a07cc37b152624d44f840ef84620d6c929808184f20202076c37b14de2a8c549865514be27c427d8f6311de30c45d48cc1025217ca061d053049605948eb40bd8eba17a413c8341018602f40fe88be81870d04061408b81be022c0e740e781be05740f68720819f037c0f681a6817b49ac5b0890503fa1912059c34502a9028e2ce80a31e3d006e571801a814b0ddc6d140918dd6285c2f4808998be2ce40e9905d02aa0102011c023045e014602886f88103212c125406784fa457415e406380ba2752030ce9b13c1006600c80f32299015e17b808880a7074c033403384c2348a013ca39125e1c4c675816e803303c46a640078032009c0e38063044e0004020826516fe00cc0c18006809707d418e8319046a49ca01cc5e31a9100d62f487050165006e00d86aa803f0f843b9401b83a6010200cc01900360b1c11889f68033018c00d82c7006a071c15f81d50072228400c8ed1029a007c698876713d613d40ab883f1c31007e01a8063003e006c16382bf01ce061c0f7401980360b1c4fb8039114207540318033006a23d4652801900a627ac02b86eb13e23a742f486ab0102012c02e806108a20f84303877280af006c163801913ee00e402b80818002020202bc01b058e27dc0e380391142277c19d81d5003223d458f88ef1752012c113805702aa001a02bc0630066098c02081e5038e006c1638063006a0afc1328057199a0532040c8a100360b1c01a8063038e198407381ef029a178c106837280af007c02e81e7047627ba029c01b058e08944fb401980360b1c4fb803903aa18fc02584c71142006c163822513d6015c74e801b058e015c4f7850d0c7e23b45cf88f5163e358c03181bf038e0e140298c6b0f3a16640e58617034203b40248b651076006402dc3f1077e356200cc48f00b6006202bc50d0c7e018c338867d03ca42040a6405380360b1c031829f039627bc33e80530299012e4768c8d173e006c16389f7007207544f3822513d6011464b80a505421e7201cc033038e00943d38242806b006c2ef8123024900ce0e38033004a0dec0068ae3006a0552019c025000e006c16381c715c600d40aa89de80372844019801b141a071c1c28ecd0da2090a00dc01b029a056c0258a0519ce00cc0e3838513ba056c16f801b029a00e40258a05142235044768b9f000e23dc45b88f51ac623bc5d4848f0a2e17bc48d8063016e075400082270b8a015c02080f911aa464202bc59918d6123c28b86610b8a051409088150de6082c91380a9089a356a025c025038e00cc1a78006807300cc0e380251e12006c0a6815b00a62812019c15b0bbe071c01c803300c600943d4858d04ca345201cc02502b6006c0a6804b114228146a088ef175200e40f240538f32339a025c1e502b6006c0a685df057e00cc0e3806304d6370c5028d2f11de2ea40ad801b029a009401cc231199a075200dc01b0067071c508833b13f1006e0ad804b1142177c00d8a0500c6007c01c805d0a5e282432486ed0066014c1e0805703aa14346a383e1094e10ca02bc1c7025e2842029c1c71422014c09789fe80a7056c2ef806300720174504801b140a012c45081c700a6054402b81e50c9227742868b29050a2f9a019c04b02b6177c031803900ba006c50288a1038e)))) (q (q (ReplayFast.packedGroup 6 0x1da447a8d63002e1bac0a38a2508be284a00bc6c70d5a1aac0b284511d89002e0a6802f0bd208940af82310016247c5168a3b146a143432a8d3111de30c45d48c3d003e005c6df804313c2015c66681bd145605f41f489c480af195469888ed191a2e7c4778c3d1862143448f8087145e1e7464b81bd06b6024c0be8ab71389007e0a682250462002c5168a3b146a00bc2f4815f13f6005c6df8a130086278400f816901121c1c382804d03c603cc0ee82270d3e1aa482e828101b5007e32a8d3111ea358c73188f7116e23b45cf88ef187a2ea4618850d123e021c5178d7f1ed62b3c7ea81bd02fe029a00bc00b005e17a437580891425002e0a6802f044a08c402b800b120e307c04680171a6239ec05881ad057e04a200bca5b03ee2b3484691bd057e272409489fe8017015c0a6802f0bd2089411880910016005c02f8a1f017a010c73d88ed15d6007c0bd81ad07d22da48418a06803f39ec47b881113da287c2f48169003e09f404181e303f61c1c0524083810609144d9401f9cf623d46b1892b0a1a281c1b08ddd003e3bcc6ac405f802e002c0a680910a1a015c017822502be08c432a8d3111de23d447b8c1f1b7e30c46b188b71cc60264633805f00c31e7403b8ef106ca0d8c24480e680bf195469888f51ac6398c02188f90fa623dc40888ef175214340b487990b32165c02f85990b2e163c4ef8083134201840cb8395012637c40ae40998caa34c447b88b711de30c460f850d003a02646ee879d00ee3bc44ee836506c6292c08c40998caa34c447a8d631cc6010c3cc801f8b32165c2c78d3111f21f4c4768aeb11ea32946b188ef175214340b4801f00bf208404c401f8eba27741548093032e13cc06e801e802f0894005814d0122143402b802f02be005c3af8029125629ac8b68a1f201e1e7413e8dbf06b60d8c02189ed1cf63c7c81c88ef183e024c61e82bd036606b44e8805f00ed00a6286802f044a057c32a8d31183e36fc02180290caa34c447a8d631cc623bc5d4803111ee22dc28680cf0f3a3bc41b2836301cd033e32a8d3111ea358c73188ef175200c447c87d311ee22dc28685991b36031607487990133057486d4017844a02c447788f511ee23e460f8ba91ac622dc3e98017140e45b46ee40178a1a00bc112815f0caa36fc02180170053165c2448076802f398c01880170f3a3bc41b28363019d005e2cc92311b360d8408b400b829a02442868057005e17a4112815f0dd6002c0aa8d3111ee23e445b87d30132010c0718029125627b43ca8a1f021203e4129832d072e031400b41098de61bc406f879702761c6420d40299a6223dc45b88ef18621bcc378850d00521ae435b871518ce01d2014cd3111de30c42fc802881c717a437581551a6223b464680e302f203b61f08cbc81c734c44778ba9006223dc45b86f30de214343ca80ed0d72038a076cd3111de2ea401880298f2a1e5c69888f90fa623dc45b86f30de214348508cbf1d6a03b2005c057044a1bcc37886eb029a0244286802f0bd2057c05888ef11ea23b447b88f9005230f46528aeb116e1f4c0058a0706c20b346df89ed21623f0c0a48199026640440c98a4907c2123c205841308360f2c002400b9862089437986f1029a1434017815f0caa002c48d809d0086277452587950f2e4284076c14118a50276017822502be36fa005c6f30de214341b082cd1b7e002c35c86b70e2e0e540a0801d84062462005c2cd06c2195461886f30de21bac28686110bf203b43ca8ef12142011c65f85f30552066475a800b0266050404e801d13c502c66988c27033500a602b82250de61bc40a680910a1a00bc0af88ef11da23dc47c8ba9187a22dc3e98029140e29ac1b082cd159e40cc7cc8dbf04a23f0c4f6402991de2ea401888f7116e1bcc378814d0a1a00a435c86b70e2a01d60a085c4806301d449240298caa23dc45b88ed191a23bc6188c1f044a1bc40a6850d0c2200bc0af85f901622804014923120663bc40188dbf13ba292c07c85f310ee37ba058c8ef186219542fc88f90fa623dc45b88ed15d61bcc378850d06c20b343ca8ef1197e17cc1548eb5001603e404e80de8123015c0a6802f0bd208940af823114b607dc0488a17029627fc0a880bd00862b3447a81691ac6042435a8ff7006a078c0268083016104267a38109042d0546491806914aa1d9c2c9900f11de23d447b88f9183e1e746188d63116e1f4c03b809906c6398c244804313ca041c52580e9012d052e4918361059a245c8de8c6b0b3223d447c80991ac61f4c4f28e63022f052400e815d117104261f489c8812308c4048802e81db0b3437986f1091e145c86a841b0092209c0d28cba81c71adc38a80638282170a02bc14d044a08c45308063120e307c0718d31184e02344dc80570359018e0a6823114c2143454a802f044a03b4512810900c602f447788ed17522bac0a58117199a293a08bc75d07f6045c383870503c601340b4823682971d7475c8bcb0f3a024c66681690b1e3a4c5274109944a2984286893102be45e4538879d01320d6c75c804313e61d7c13e8e7b1e3e40e44778093175230f415e8dc501d606cc0b787e113ad03b601780ed021205a43994117837204ca084c231029a2984286806311f21f4c47b88b711da2bac47a8ca511de1d743758a95126200bc2f486111d72) (q (ReplayFast.packedGroup 6 0x19ac3af81b90ad205945ba810b009e34d4033402f8da209ba016c75d0ef9002e005837a804f078c05684f28047357c477401f826a02d4893400b9472007c112823114be002c5448d311536190c549400b952608c4112800b003e297c544850d11ee22dc77888ef187a2ea461880050e26008c4978a9b0c86009c850802d13e203ac0b787d513aa395c06689b6805b0894118800b003e297c00287130046288c5448a9b0c861434850802702d224bc47b88b71de223e43e988f5163e0a0c077808106ee078c01e81cd131a056409a8392804f08944768b9f0016007c11880050e26297c5448a9b0efe190c497850d11ee22dc7788c8d11de30f45d48c3114de4a542c88dc5004e27c4075816f0fa2027c03940278462089400287130016007c01188ef11da2e7c47b88b71512297c2868a2315361dfc646929514de2ea46e280930c863bc413e88f90fa623d458f80270f3a18641ad819904960bb4159402785062a6c3cb802705c607344ea8029844e0282013c591125e14340ac87d1026a0212011ca5f00462a240178c27140d008e47788ed11ee23e45d48b9f15d622dc3e98a2315f21434778892f152607a49298a0b153637143ce815906ce1bd48f480b500ad007e51c8a93026e053400582250046007c73d8d31057e010c31f8277035d007e005814d026e008c0138169003d009e286800b044a23dc45b8ef111da32344778c3d175200143898231006229bc5119295099e024c6e283e1004e27c466680eb149a05bc33a87e113aa06cc11f8ab6804f14344778ba9001637144768c8d044a08c494a8093144609f447b88b71de223e43e98c31000a440c014834113aa0d6c1bb83790cba0b8c013804d183217d452681771fb60abc14940238a1a00140118169005a34bc613855500ca27f2016c0230a1a001438988ef11da23dc5d48c3d173e2bac45b8ef1125e07a49298a0b0f3a061437589f11b8a03ac65d8ccd02de066452687e121ea2752011c611000a1c4c01181e91cf5008e28688ed173e2bac6468a6f03d2494c50584cf0f3a11b4011402984fa0d04061400b94722a4c1188225000a1c4c02e80290016010c52f8e7b11f21f4c47b88b711de164c3ca892f13e22a6c321806280172a4c02e85970b3200a411882250b1e002c0b48a5f000a1c4c016805f0f321d842868283125e2a6c3218cb31a8e23d447b88f907c22c7c40887d309e600f404981cd136e263485080c702b20e4c03d813480bf001438992531526143401788ef11da23e45d48aeb0fa624bc0f48a0b1536056484481711b8a016e0248057828220ec097402f8a1a32cc6138a08805b143414185990b2e163c549879b005a2a6c37b8643196623d458f803d039a00ba01ec761219602bc0cc916709e500be2868cb311f21f4c0ac88f7116e23bc5d480d5112226dc4c6831507261ec43e880fd1f6900b63cd85990b2e164c0f48a0b153639ec37b88ed11f22bac3e9802d017601ac060402d8a1a39ec47c87d302b2165c2cc80d51122012446b88f7116e26dc4c683150f621aec5f440299526002c0b4805d0b1e00141128231030a010c09b8e7b11de23b45d48aeb003e494c50582a9199a024c5268065032d007e06b8a22801749dc02e4005800a0034017822502be015a002c22502be001400581471425002e112815f005e001400f86eb19a618fc1188b4900861da447c87d311de2ea43638b7102220cac2f2800b1e8600f40a38a17144a07ac48e89df06aa20840ff8211043620dc21b870f0432088c08c8f96803f1b1c5b881110bca18a2002c00b005e08940af823101ea001448f8a2d146628ec51a8a371b7e2784004cd3111de30c44518002800b002c07a802f044a057c118809d00861da447788f511da307c6188ba91ac62e7c6418f4300be007c002850d00522a444f68821005a1e7403b877f06ca016c244810702320574004832d02c100b63b488ef175230f4286882111f21f4c47a8d630b2e16643cc8fc3005a09340698239015100b60168ef3096d016e2468f96805b09440ae9227065a04b2014c231044a00bc005809d00863d0c0af80f500be007c002850d0ed223bc6188c8311ee22dc4768b9f11ea358c60f8e630052131c030876911ea358c731850d11de30c464188f90fa623dc45b85970b3203142cc85970ed223d46b18e630a1a23bc6188c8311f21f4c47b88b7163e27bc8a98873005a048c06a807510fe123c02d400580861da44778c31190623e43e988f7102223b45cf88f5163e358c60f8a5b14ba27940a88a170296398c525915310e605a44ff819907c21d8413e80050efe1e741ad836501160af424480af031601da002c7610b1e165c2cc84f3031e024c05789ab028601e4065815d0922001200fcf4301ea1da44778c31190623e43e988f7116e23b45cf8c3d14c22a5454e89f30a1a454c00f84c700c63bc43bf879d21420d847f38083816a05bc41387e10345018e2868d47187a2ea46188597214233340748fe7012e05bc43c82011f79007e530876911da2e7c47a8b1f22f229c43bf8857003d017e112802f0016057c02f86ed00ae288202fc225005e057c51280578002089c82e8e0a803f14343b488f7116e23b464688ef187a2ea4618917914e2392c7788dc51fce0384031400b805e08940af82310bd205340058b4919a6010c31f866f0ce2) (ReplayFast.packedGroup 6 0x1d9c4778c3d007a365447b8811236223d458f8ba9186200141c28057005e018402d8021934200844cf406195221bb494b405b80b6054c02fce9d119a27ba02dce57137d015e3b388f7102246c44778c3d186200141c28a5b13ca49740de403d950a281452c89b113d6054c4e740198032015c5118057046208940c580070ed623dc45b88ed15d62e7c4778c3d000a0254544805b0b262a8c53782250462062c003876b11de30f44768b9f15d623dc45b8057000a0254544805b0b1e00f4408801d13e22a4c02f86551526002454d405f82d2001c0c5867d07f6065c0498f3d03ba11c400a89b703c2032202dcaa300b300740038a0b136e27c41b38f271a221734103813880af00c411882250316001c3b588ef17522874028c9df142e395c4d2403d8462001401e805105fa288c029c005069609e43fa82550a6d014601e8a23000a0894118803d0316154c47789f115122ea40818094809f1d746c1404da45a05b2024c031245a32340b6404782d213a4276805900873cf40ee403d844a08c40188a1d143e289450b806d142900c6002833b0002089c5718ab5008100be0b48d26805b26e428d8a8a805346cc055401b800a0d2c8594019962a0012008c34d0009002e4ff8a5d1d62233450b8095139100160058005005e003411880050016006c00c802f00520894021827f006201a43b588f7116e23b46468b9f11de30f45d48a13143a277c9168a1900222ffc510877f005900c60b4876118b900b650b88211442247450c81c30b96164434081071ce2025c0bb8bd2803300640068231000a002c00d801900520894021920700160014389823113f207ac48e8a13142e28744ef8c2711de23b447b88f9175230f45cf8aeb191a22dc3e98fc31cd632ec154804f033228640168a2123d205c44e180310d061e745b586f5080a172c09380e1083500c661388f90fa60122016c6fb005900a62f28b4925ba1a0439a81d308a216d400f401b8036003400cc00500161b04029800b000a006401e401b801600140178a13000a002c00d802f053a1c4c11282310062287450f836303d6247450b80290086277c3b5801111de28845d48c3d0c8620843cb90a101d6011a014c02f142e07ac02682e305ca00a2026c02f009a288465988f5163e190c1b2836300b61e5c30b8cb311ee22dc7788e6d0002089c75e806080630014005802f0e260894018814d00ae017c021850d01ca23e43e988ef143e277c48e864302b20524850805080bf015c018814d000a002c00d822500be0b8c172802f0053270c01489a480bf1434017805f0ed5018606f850d0356190c850807080bf23e43e988f7116e23b45cf82830a1a287c48e864302b2428402d877f0f3a3bc437a81350451016e91681690ec216c202bc0050016006c01782250462015c0218a21002300bc37d827f17fa05a491680ed0021015e002800b003600bc510804d8d821bec2f4817504661aaa018c005001600bc1188a16805f1b0400c80530079007e000804080370894118801b021a07ac11882250036008c1b0801e804727fc2868a04803f089400d801f0a1a3d0a00fc225000a002c01780430d820064118801b237604fc3ed87131246296452d89ff14ba07444f288ef11da30c461e8b9f15d605c45878fe70061006e11282310036007c0119207142e284c021876b11f21f4c00e8f43143e277c510864302b2000a011c01f0462089400d80430ed623bc61e8c31003a008c5168a33146a278451b86431fce000a011c01f0462089400d80430ed623dc45b88ef187a2ea4618801d000a1c4c57c80230f2e1e64922836306c2497c4ff8a0710423f9c2e580478106454a011c22515f2001400f801b00861dac47c87d311de2ea400e8713009a008c0238a0713ba190c6e28159104201460b781c8808f002c00286c10ed623e43e988ed191a2bac5cf8713009e2c3c1548171008e01262cb859901a20124403883b025e050c02840238ed623e43e988ed191a2bac5cf88ef187a2ea400e8a91141227bc6e2804f054e0aa44108fc3012e05bc40188230fc2008c02b83670349015e2cc80519dde33a2026c22515f2002c00286c10032007c118801b00861dac47c87d311da2bac5cf801d0e26296c4ff8a5d161e05640b880318062011e3ce86eb01b100c647c87d30062111c01ed05d0e59007e11882250036010c3b588ed191a2bac5cf88ef17520014005801f142e481c3898f4313f2287c0278ccd14321f6c50a401f8016001436086fb01b1006e0058005005e284c002800b005e481c11882250e26006c50b82831e8627e450f891d14420b3461391e90c8623b447b88f9008e2e7c45b87d3034242840ac80310f3a3bc437a8141003d00c62cb859900b500be00c834110fa0004113929c8037001400586c10df617a4356800103e6006a005c37b046208944b48a23005e002c01e802f044a2a241188a5f147224bc002800b14de00c42c98a9b00a2010c4f8876b0dd240e447788ed11ee0fbc1f58c3d173e22dc526877f17fe01344ea84e7024d01461138cdf04e226da017ca23044a0014389823114be2a249298a0b03d228e461388ed173e2bac646804f14de002c0288a9b005e47a44ea40518502096a027c59301461e74374846f045e0f1402840318da200c476a404d8d021b44131403d82d21d841f140318bc6))) (q (q (ReplayFast.packedGroup 6 0x1c1c3128623221605a4013402b8d8e00140d48227005d006600283090032008610681a8803300c400286c7048617948dd8b6b0ed623d46528a15143a123c0108019156a06a2010c63f002a07641338414802700840098023144900860098003000a00840c683988043004c01080299446008e13e802303e206a2010c2310026000c0048021142e277c4d289c30cc62f22010c0210d1200ac73840218352089c1ed9190803300145bf83ad04da074c0b58edb03bd004e0098aa30462004c112802d141a26e4169876b11de30f45d48a61000600644f980571449006603e80210f9d004e00182310032004c51180050696322c0298279073e0922009c00500320d2c1128013000500661128231003200a40018a23028e1e2c52f89f1031636543b588ef187a2ea48ce89b700fa1f3c5e484bd02ee240a014c0190462089400280030d8e062c6ca876b11de30f40d48227005e270c4fc88f5163e2ea40148a210dda067c0e5402f8bca012c10f803a8053062c0008a1713be2694688807d004305dc46a8ec48003000401040198006006400dc27b00350066112801900d200a40178f4324ee00e2017c029044a00640348007000606743b588ed14463dfc00180330dba3ba2014c225003201a4003801f0ed601244764019800600ac1128019005208c40c580390b1e00bc0018a23028e0104344878b04c5010609880470f16089c3a483db0c1900e6003876b11ee22dc4768aeb173e23bc61e80051446016404a402f800619c401585e3028a1822014c05d0033000c00c8029005706440d440298006007c2f286c7044a3b1473886890262114490a86ab0906120427881690085007e05b800480331b1c01c826108ba007a001c019154600640018009144900660148003003209dc002839902ca008c5114029803200a40018005073209dc1a5884f15c605940c48af708a6405a014c003000a006487982310002023a011c00506da25b200cc0231526195401180190006089400280291446426c034876711de30c461e89f1041e00ba014c023000a000c41c8a230046195400c8003044a001484d80690ece23d44768b1f191a08c454d929518ae024c0cc91288047008c01482250006006432a814d001200141798385123a277c50b81eb1a6223bc6188c3d0056083c8d581bc8057195450b8d3111ee22dc4768c8d173e23d458f88ef175230c40f5891d053a00ac51086ed18ae060442d80cd245a28643ce811b04560daa015c0cd0252286413a8a148053000c0048b048033000c00c8a1f00122a4a00cc2250032062c32a876711de30c461e802b008200a40174041844a00ac0018a23000a0bc419d836d10be03fc078912104ad00ae1128019031619543b388ef187a000c0028041005600a48d58221142d01061128019031619543b388ef17523d0c01880508033006454980190047000c0048a1e80332c140018225000a217c07f8023003200a2011c2250006001442f8009151203fc00c892d159a23bc61e8c310caa00ba00cc00506da0cec17891211a4500260158004800700245128009143e001400c800305fe003c1a58009044a2c148dd8a17142a20f444781f8800708940048007159a23bc32a8c31187a319c7a18023000a0e144ef81eb0006285a011cb05001300245518009152a00640028023001e03dc79f8a4f14c205dc41e402380122a541128a8b126200141c2800713e608c40188a61035a460c4eb850d11de05f46188c3d037900260048a93001200641128005004601040078f3f248205dc526883d14bd010632a8007230623bc6188c3d151208c452f850d005f319c002838513e246140de4023801200640028023001e3cfc920817712420252011c009000e089456688ef18622a240028655187a319c11880950a1a0e144f88003837a05fc0014009803200bc0048031035a460c47a8b1f016600840304009803200240178006801300c432a8019044a00141c28acd11de30c461e802f18ce00244e089dd02fa08c401181bc805f0014005c33b1e7e0594082887c801308940188f43159a23bc6188655000a319c11880b30042002c004805f137d00262868acd11de30f46188655000a0e140de817d0012274a010cae3000a17a401a82270096010200cc021144600845128021143e00844fc80191b2a089456688ed191a06b4010802f008a01346ca8acd11ea2c7c0d689c3009e0edc510404f82d217a4027404580422c12017cd95000a0e148c188ef143a287c48e89df134a2bc46188c3d0a3606f2010c021154600845058021152600bc01080191b2a089456688f511da2c7c646823114be2a244db8045030a46245374045835a00f68f9928e805f00845058019035a460c010823114be2a4c4f888ef187a27540a989b6804308c402b8019035a0894118818b0ece23bc61e805b003208c402a8021044a006411881ad03161d9c4778c3d007a164c017804522da29544e581531359008600c81ad044a08c40c5876711de30f402b802100b72a5450689d714c227cc0a989b880af001419d82791b7e0004113804103ea382443e839f16c500861128231031600646ca81ad0ece23dc40891b111da32344778c3d186200141c2805500ae00bc02d80211365016e7e689cb13ce054c5354055940e27fc4ee89a3138201f402a402f844a006411881ad0316) (ReplayFast.packedGroup 4 0x4c0018225000a005c011801d142e277c4e1820f17f623d44768b1f191a00640138a2314421b1c01040198b1e006491640278dda0bcc3ce835b0396066489582b321762862010c2f3006a443413f81ba803b000c00b80130042001200cc1691df9005e0a680150462004c00182252376006401182410ece23dc45b80171445006600a800300520014363824303521e3c55a401580322a8c0038231002a009c00e8907183e2fec3b5850d1391007601680270462005400c8013000606a44ae81ff000e1dac47b88b711da2bac47a8b1f003a282c4f889d514be198c017859314de05a405c803c805f16f42df83670226045408c402d800e08c411291bb0ed623dc45b88f51ac623bc61e80150482009c00c8013017600141c2802d0b32165c00389f113aa297c71f8e290b8a048403f80fb051100b66718a4c802b004c0028003004200645118007046208948dd801d004e001400983090032000c0a3809503521e2c130819104ca00fc0b581df002a27c474085a323e61dac4768aeb11ea32946b18a0b149a38fc54d8ce70e4a104c2cc8df50381009e02e8019800600ac512800300561b1c00382310026089400c8a17143a270c0f589f90cc62fec47b88b7002e009c93d8a20804f2b041e08d58802f00ac2f28017142a2dac13a811f1432)) (q (ReplayFast.packedGroup 3 0x90a000c0010006004a000c00100060022000c003024a003c0b9810f02fa059c0a78163000a0e14003815b003e04ac000811d033e04f462b88cb11a2234c6188c3d116e214c451815305162c3c155807f096a1e64489400180060004006400980120032009c02b0019003e00180310019000e0018013002a003c113809a801f000c0098015001e288c00282ff044e02fa007c013000a005400782ff0696000c11283512376006c120876711de2ea401581a90b6a06541e0829b00de12f450b401580060054551802b144900560018013046200540a68017120e307c01480050d8e00ac0108215142d005e0a680150462) (ReplayFast.packedGroup 1 0x4a001c00880010006001408080068007000c00680070002001400580568003000c0028007006e0002003c37b0007000c00287a703b6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h81 h110 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1795 u67 67) u97 97),Z2580⟩,⟨⟨Z442,Z3652,Z442,Z442⟩,⟨(R u121 (R u81 Z1260 81) 121),(R Z4137 u45 45),(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,(R u71 Z2003 71),Z2685⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2229,Z2838⟩,⟨⟨(R Z866 u17 17),(R Z3998 u45 45),(R Z866 u17 17),(R Z866 u17 17)⟩,(R Z1585 u127 127),(R u110 Z2374 110),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3498,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1105,(R Z4084 u29 29),Z1105,Z1105⟩,Z1832,Z2623⟩,⟨⟨Z490,Z3718,Z490,Z490⟩,⟨Z1328,(R Z4156 u62 62),Z1328,Z1328⟩,Z2054,Z2733⟩,⟨⟨(R u71 Z714 71),Z3915,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2251,(R Z2881 u64 64)⟩,⟨⟨Z916,Z4016,Z916,Z916⟩,Z1622,Z2409,Z3302⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3566,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2648⟩,⟨⟨Z537,Z3778,Z537,Z537⟩,Z1376,(R u110 Z2156 110),Z2781⟩,⟨⟨Z755,(R Z3951 u29 29),Z755,Z755⟩,Z1514,Z2267,Z2908⟩,⟨⟨Z952,Z4033,Z952,Z952⟩,Z1693,(R (R Z2459 u46 46) u64 64),Z3320⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3614,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,(R u110 (R u70 Z1951 70) 110),Z2664⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,Z1392,Z2209,Z2801⟩,⟨⟨Z791,Z3982,Z791,Z791⟩,(R u63 Z1541 63),(R Z2328 u125 125),(R u121 Z3041 121)⟩,⟨⟨Z999,Z4050,Z999,Z999⟩,Z1746,Z2486,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3432,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1076 6),Z4071,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1810,(R Z2589 u122 122)⟩,⟨⟨Z463,Z3658,Z463,Z463⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4142 u53 53),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2019,Z2689⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,Z2233,(R Z2853 u127 127)⟩,⟨⟨(R u81 Z876 81),Z4002,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1590,(R u110 Z2379 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3508,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1120 7),(R (R Z4088 u29 29) u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,Z2628⟩,⟨⟨Z500,Z3724,Z500,Z500⟩,⟨(R (R Z1345 u25 25) u59 59),Z4162,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2063,Z2742⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2255,Z2886⟩,⟨⟨(R u81 Z925 81),Z4020,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1626,Z2415,Z3306⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,(R u6 Z1918 6),Z2652⟩,⟨⟨Z551,Z3784,Z551,Z551⟩,Z1380,Z2177,Z2785⟩,⟨⟨Z769,Z3959,Z769,Z769⟩,Z1519,Z2271,(R u121 Z2936 121)⟩,⟨⟨Z975,Z4037,Z975,Z975⟩,Z1701,(R u110 Z2465 110),Z3328⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3618,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1204,Z4124,Z1204,Z1204⟩,(R u7 Z1968 7),Z2673⟩,⟨⟨Z576,Z3831,Z576,Z576⟩,Z1402,Z2217,Z2805⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3986,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u63 Z1553 63),(R u110 Z2359 110),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1003,(R Z4054 u45 45),Z1003,Z1003⟩,Z1752,(R u121 Z2525 121),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3437,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1091 70),(R Z4075 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1823,Z2594⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3696,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,Z2034,Z2693⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3899,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1422,Z2237,(R Z2858 u127 127)⟩,⟨⟨Z884,(R Z4006 u53 53),Z884,Z884⟩,(R Z1609 u64 64),Z2387,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1139 71),(R Z4093 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2638⟩,⟨⟨Z519,Z3759,Z519,Z519⟩,Z1354,(R (R Z2112 u73 73) u97 97),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3931,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1505 u29 29) u62 62),Z2259,Z2890⟩,⟨⟨Z931,Z4024,Z931,Z931⟩,Z1633,(R Z2431 u127 127),Z3310⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3578,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1176,Z4110,Z1176,Z1176⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z555,Z3791,Z555,Z555⟩,Z1384,(R (R Z2193 u41 41) u59 59),Z2790⟩,⟨⟨Z777,Z3967,Z777,Z777⟩,Z1525,(R u110 Z2303 110),(R u121 Z2943 121)⟩,⟨⟨Z987,Z4041,Z987,Z987⟩,Z1715,(R u110 Z2472 110),Z3337⟩⟩,⟨⟨⟨Z424,Z3635,Z424,Z424⟩,⟨Z1213,Z4128,Z1213,Z1213⟩,(R u71 Z1988 71),Z2677⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1406,Z2221,(R u63 Z2814 63)⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3990,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1563,(R u110 Z2363 110),Z3083⟩,⟨⟨(R u81 Z1035 81),(R Z4058 u53 53),(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1768,Z2560,Z3386⟩⟩⟩,⟨⟨⟨⟨Z162,Z3471,Z162,Z162⟩,⟨(R u70 Z1099 70),(R Z4080 u29 29),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z481,Z3712,Z481,Z481⟩,⟨(R Z1320 u122 122),(R Z4151 u62 62),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2045,Z2697⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1455,Z2241,Z2869⟩,⟨⟨Z898,Z4010,Z898,Z898⟩,Z1614,(R u63 Z2392 63),(R u63 (R u61 Z3227 61) 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3547,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1148 71),(R Z4097 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,Z2644⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3763,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1372,(R (R (R Z2140 u41 41) u46 46) u58 58),Z2766⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1510,Z2263,Z2899⟩,⟨⟨(R u81 Z939 81),Z4028,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1637,Z2435,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z315,Z3603,Z315,Z315⟩,⟨Z1186,Z4115,Z1186,Z1186⟩,(R u110 (R u70 Z1946 70) 110),Z2660⟩,⟨⟨Z561,Z3817,Z561,Z561⟩,Z1388,Z2198,Z2794⟩,⟨⟨Z786,(R Z3975 u62 62),Z786,Z786⟩,Z1533,(R u110 Z2309 110),(R u121 Z3028 121)⟩,⟨⟨Z993,Z4045,Z993,Z993⟩,Z1733,(R u110 Z2476 110),Z3352⟩⟩,⟨⟨⟨Z433,Z3644,Z433,Z433⟩,⟨(R u121 Z1249 121),(R Z4133 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2681⟩,⟨⟨(R u6 Z644 6),Z3864,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,Z2225,(R Z2829 u53 53)⟩,⟨⟨Z856,Z3994,Z856,Z856⟩,Z1572,(R u110 Z2368 110),Z3095⟩,⟨⟨(R u81 Z1043 81),(R Z4063 u29 29),(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1778,(R Z2567 u58 58),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3424,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u6 Z1071 6),(R Z4068 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1798 u67 67) u97 97),Z2583⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨Z1269,(R (R Z4138 u45 45) u62 62),Z1269,Z1269⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2230,Z2839⟩,⟨⟨(R u81 Z872 81),Z3999,(R u81 Z872 81),(R u81 Z872 81)⟩,(R Z1586 u127 127),(R u110 Z2376 110),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3500,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1110,(R (R Z4085 u29 29) u53 53),Z1110,Z1110⟩,Z1833,Z2625⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨Z1330,(R Z4158 u53 53),Z1330,Z1330⟩,Z2059,Z2736⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2252,Z2882⟩,⟨⟨(R Z919 u17 17),Z4017,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1623,Z2410,Z3303⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3568,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1900 u69 69) u97 97),Z2649⟩,⟨⟨Z538,Z3780,Z538,Z538⟩,Z1377,(R u110 Z2161 110),Z2782⟩,⟨⟨Z758,Z3953,Z758,Z758⟩,Z1516,Z2268,Z2909⟩,⟨⟨Z954,(R Z4034 u29 29),Z954,Z954⟩,Z1695,(R Z2460 u64 64),Z3321⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1198,Z4120,Z1198,Z1198⟩,Z1958,Z2665⟩,⟨⟨Z570,Z3828,Z570,Z570⟩,Z1393,Z2211,Z2802⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3983,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u63 Z1543 63),(R u110 Z2356 110),(R Z3050 u127 127)⟩,⟨⟨Z1000,Z4051,Z1000,Z1000⟩,Z1748,(R u121 Z2516 121),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1077 6),(R Z4072 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1820,(R Z2591 u122 122)⟩,⟨⟨Z466,Z3660,Z466,Z466⟩,⟨(R (R Z1293 u25 25) u58 58),Z4143,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2022,Z2690⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3885,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1419,Z2234,(R Z2854 u127 127)⟩,⟨⟨(R u81 Z878 81),Z4003,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1595,(R u110 Z2380 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3509,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1127 7),Z4090,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2630⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4163 u62 62),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u121 Z2093 121),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3925,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2256,Z2887⟩,⟨⟨(R u81 Z926 81),Z4021,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1627,Z2419,Z3307⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,(R u6 Z1921 6),Z2653⟩,⟨⟨Z552,Z3786,Z552,Z552⟩,Z1381,Z2179,Z2786⟩,⟨⟨Z771,(R Z3961 u45 45),Z771,Z771⟩,Z1520,Z2272,(R u121 Z2937 121)⟩,⟨⟨Z976,Z4038,Z976,Z976⟩,Z1704,Z2466,Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1207,Z4125,Z1207,Z1207⟩,(R u7 Z1976 7),Z2674⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,Z1403,Z2218,Z2806⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z3987 u29 29),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R Z1555 u29 29),(R u110 Z2360 110),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u81 Z1031 81),Z4055,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1754,(R u121 (R u81 Z2529 81) 121),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1093 70),(R Z4077 u29 29),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1824,Z2604⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨(R Z1317 u122 122),(R Z4148 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2038,Z2694⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1423,Z2238,Z2859⟩,⟨⟨Z886,Z4007,Z886,Z886⟩,(R Z1610 u64 64),(R u63 Z2388 63),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1142 71),Z4094,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2641⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3760,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1369,Z2117,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1506 u29 29) u62 62),Z2260,Z2892⟩,⟨⟨Z933,Z4025,Z933,Z933⟩,Z1634,(R Z2432 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1178,(R Z4111 u62 62),Z1178,Z1178⟩,(R u110 (R u70 Z1940 70) 110),Z2657⟩,⟨⟨Z557,Z3792,Z557,Z557⟩,Z1385,(R (R Z2194 u41 41) u59 59),Z2791⟩,⟨⟨Z778,(R Z3969 u53 53),Z778,Z778⟩,Z1526,(R u110 Z2304 110),(R u121 Z2944 121)⟩,⟨⟨Z988,Z4042,Z988,Z988⟩,Z1716,(R u110 Z2473 110),Z3339⟩⟩,⟨⟨⟨Z425,Z3637,Z425,Z425⟩,⟨Z1214,Z4129,Z1214,Z1214⟩,(R u71 Z1991 71),Z2678⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,Z1407,Z2222,(R u63 Z2815 63)⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3991,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1565,(R u110 Z2365 110),Z3084⟩,⟨⟨(R u81 Z1037 81),Z4059,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1769,(R (R Z2562 u49 49) u58 58),Z3388⟩⟩⟩,⟨⟨⟨⟨Z163,Z3472,Z163,Z163⟩,⟨(R u70 Z1100 70),(R (R Z4081 u29 29) u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨(R Z1321 u122 122),(R Z4153 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2048,Z2698⟩,⟨⟨(R u7 Z703 7),Z3909,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,Z2242,Z2875⟩,⟨⟨Z903,(R Z4011 u62 62),Z903,Z903⟩,Z1617,(R u63 Z2399 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),Z4098,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,Z2645⟩,⟨⟨Z527,Z3764,Z527,Z527⟩,Z1373,(R (R Z2141 u41 41) u58 58),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z749,Z3945,Z749,Z749⟩,Z1511,Z2264,Z2905⟩,⟨⟨Z942,Z4029,Z942,Z942⟩,Z1638,Z2444,Z3317⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3608,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,(R u70 Z1947 70),Z2661⟩,⟨⟨Z562,Z3823,Z562,Z562⟩,Z1389,Z2205,Z2796⟩,⟨⟨Z787,Z3979,Z787,Z787⟩,Z1534,(R u110 Z2311 110),(R u121 Z3029 121)⟩,⟨⟨Z994,(R Z4046 u62 62),Z994,Z994⟩,(R (R Z1741 u66 66) u97 97),(R u110 Z2477 110),Z3353⟩⟩,⟨⟨⟨Z434,Z3645,Z434,Z434⟩,⟨(R u121 (R u81 Z1251 81) 121),(R Z4134 u45 45),(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u71 Z1999 71),Z2682⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,Z2226,Z2833⟩,⟨⟨Z858,Z3995,Z858,Z858⟩,(R Z1582 u127 127),(R u110 Z2369 110),Z3096⟩,⟨⟨Z1045,Z4064,Z1045,Z1045⟩,Z1780,Z2568,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3425,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1073 6),Z4069,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2586⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,⟨Z1283,Z4140,Z1283,Z1283⟩,Z2005,Z2687⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3882,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1416,Z2231,Z2844⟩,⟨⟨(R u81 Z873 81),Z4000,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1587,(R u110 Z2377 110),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3501,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u7 Z1116 7),(R Z4086 u29 29),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2626⟩,⟨⟨Z495,Z3721,Z495,Z495⟩,⟨Z1339,(R Z4159 u53 53),Z1339,Z1339⟩,Z2060,Z2738⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2253,(R Z2884 u64 64)⟩,⟨⟨(R Z921 u17 17),(R Z4018 u29 29),(R Z921 u17 17),(R Z921 u17 17)⟩,Z1624,Z2412,Z3304⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3569,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1158,(R Z4104 u45 45),Z1158,Z1158⟩,(R (R Z1901 u69 69) u97 97),Z2650⟩,⟨⟨Z548,Z3782,Z548,Z548⟩,Z1378,(R Z2167 u122 122),Z2783⟩,⟨⟨Z760,Z3955,Z760,Z760⟩,Z1517,Z2269,Z2910⟩,⟨⟨Z973,Z4035,Z973,Z973⟩,Z1698,(R (R Z2461 u46 46) u64 64),Z3323⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3616,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1200,(R Z4121 u62 62),Z1200,Z1200⟩,(R u7 Z1965 7),Z2666⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,Z1394,Z2214,Z2803⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3984,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u63 Z1544 63),(R u110 Z2357 110),Z3052⟩,⟨⟨Z1001,Z4052,Z1001,Z1001⟩,Z1749,(R u121 Z2519 121),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1821,(R Z2592 u122 122)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3689,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4144,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2025,Z2691⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,Z2235,(R Z2856 u127 127)⟩,⟨⟨(R u81 Z880 81),Z4004,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1601,(R u110 Z2381 110),Z3199⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3510,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1129 7),Z4091,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,Z2632⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,⟨(R Z1347 u59 59),(R Z4165 u62 62),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u121 Z2096 121),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,Z2257,Z2888⟩,⟨⟨(R u81 Z928 81),Z4022,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1628,Z2421,Z3308⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1172,(R Z4108 u53 53),Z1172,Z1172⟩,(R u6 Z1924 6),Z2654⟩,⟨⟨Z553,Z3787,Z553,Z553⟩,Z1382,Z2188,Z2787⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,Z1522,Z2274,(R u121 Z2938 121)⟩,⟨⟨Z977,(R Z4039 u45 45),Z977,Z977⟩,Z1707,Z2470,Z3333⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3620,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1210,Z4126,Z1210,Z1210⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨Z578,Z3858,Z578,Z578⟩,Z1404,Z2219,(R u63 Z2811 63)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),(R Z3988 u29 29),(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1561,(R u110 Z2361 110),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z1032,Z4056,Z1032,Z1032⟩,Z1760,(R u121 (R u81 Z2532 81) 121),Z3384⟩⟩⟩,⟨⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨(R u70 Z1095 70),(R Z4078 u29 29),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1825,Z2613⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨(R Z1318 u122 122),Z4149,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2042,Z2695⟩,⟨⟨(R u7 Z694 7),Z3903,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1424,Z2239,Z2862⟩,⟨⟨Z889,Z4008,Z889,Z889⟩,(R Z1612 u64 64),Z2389,(R u63 (R u61 Z3225 61) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2642⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3761,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1370,Z2132,Z2753⟩,⟨⟨Z735,(R Z3935 u62 62),Z735,Z735⟩,Z1508,Z2261,Z2896⟩,⟨⟨(R u81 Z935 81),Z4026,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1635,(R Z2433 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3598,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1181,Z4113,Z1181,Z1181⟩,(R u70 Z1941 70),Z2658⟩,⟨⟨Z558,Z3799,Z558,Z558⟩,Z1386,(R Z2195 u59 59),Z2792⟩,⟨⟨Z781,Z3971,Z781,Z781⟩,Z1528,(R u110 Z2306 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z990,(R Z4043 u53 53),Z990,Z990⟩,Z1730,(R u110 Z2474 110),Z3341⟩⟩,⟨⟨⟨Z428,Z3641,Z428,Z428⟩,⟨Z1215,(R Z4130 u62 62),Z1215,Z1215⟩,(R u71 Z1993 71),Z2679⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3862,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1408,Z2223,(R u63 Z2823 63)⟩,⟨⟨(R u81 Z840 81),Z3992,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1566,(R u110 Z2366 110),Z3085⟩,⟨⟨Z1039,Z4060,Z1039,Z1039⟩,Z1772,(R (R Z2563 u49 49) u58 58),Z3390⟩⟩⟩,⟨⟨⟨⟨Z164,Z3489,Z164,Z164⟩,⟨(R u70 Z1102 70),(R Z4082 u29 29),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,(R Z2619 u59 59)⟩,⟨⟨Z486,Z3715,Z486,Z486⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,Z2049,Z2699⟩,⟨⟨(R u7 Z704 7),(R Z3911 u29 29),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,Z2243,Z2878⟩,⟨⟨Z905,(R Z4012 u62 62),Z905,Z905⟩,Z1619,(R u63 Z2401 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3563,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),Z4099,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,Z2646⟩,⟨⟨Z528,Z3775,Z528,Z528⟩,Z1374,(R (R Z2143 u46 46) u58 58),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,Z1512,Z2265,Z2906⟩,⟨⟨(R Z949 u67 67),(R Z4030 u62 62),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1639,(R (R Z2456 u46 46) u64 64),Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,(R u110 (R u70 Z1949 70) 110),Z2662⟩,⟨⟨Z563,Z3825,Z563,Z563⟩,Z1390,Z2206,Z2797⟩,⟨⟨Z789,Z3980,Z789,Z789⟩,Z1539,Z2315,(R u121 Z3039 121)⟩,⟨⟨Z995,Z4048,Z995,Z995⟩,(R (R Z1742 u66 66) u97 97),Z2479,Z3357⟩⟩,⟨⟨⟨Z437,Z3647,Z437,Z437⟩,⟨(R u121 Z1255 121),(R (R Z4135 u45 45) u53 53),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z2000 71),Z2683⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,Z2227,Z2835⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,(R Z1583 u127 127),(R u110 Z2371 110),Z3097⟩,⟨⟨(R u81 Z1048 81),Z4065,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1789,Z2570,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3427,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1074 6),Z4070,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,(R Z2588 u122 122)⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨(R (R Z1291 u25 25) u58 58),Z4141,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2011,Z2688⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2232,Z2845⟩,⟨⟨(R u81 Z875 81),Z4001,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1589,(R u110 Z2378 110),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1118 7),(R Z4087 u29 29),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2627⟩,⟨⟨Z496,Z3722,Z496,Z496⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z4160 u53 53) u62 62),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2061,Z2739⟩,⟨⟨(R u71 Z721 71),(R Z3921 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2254,(R Z2885 u64 64)⟩,⟨⟨(R Z924 u17 17),Z4019,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1625,Z2413,Z3305⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3570,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,Z1905,Z2651⟩,⟨⟨Z550,Z3783,Z550,Z550⟩,Z1379,Z2170,Z2784⟩,⟨⟨Z761,Z3957,Z761,Z761⟩,Z1518,Z2270,Z2911⟩,⟨⟨Z974,Z4036,Z974,Z974⟩,Z1699,(R u110 Z2464 110),Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3617,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1202,(R Z4123 u45 45),Z1202,Z1202⟩,(R u7 Z1967 7),Z2667⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,Z1395,Z2216,Z2804⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3985,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u63 Z1552 63),(R u110 Z2358 110),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z1002,Z4053,Z1002,Z1002⟩,Z1751,(R u121 (R u81 Z2523 81) 121),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3436,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1822,(R Z2593 u122 122)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3690,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R Z1295 u58 58),(R Z4145 u62 62),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2028,Z2692⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3895,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1421,Z2236,(R Z2857 u127 127)⟩,⟨⟨Z882,(R Z4005 u53 53),Z882,Z882⟩,Z1608,Z2382,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1845,Z2637⟩,⟨⟨Z510,Z3758,Z510,Z510⟩,Z1353,(R u121 Z2102 121),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3929 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,Z2258,Z2889⟩,⟨⟨Z929,(R Z4023 u45 45),Z929,Z929⟩,Z1629,(R Z2429 u127 127),Z3309⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,(R u70 Z1935 70),Z2655⟩,⟨⟨Z554,Z3789,Z554,Z554⟩,Z1383,(R (R Z2191 u41 41) u59 59),Z2788⟩,⟨⟨Z775,Z3965,Z775,Z775⟩,Z1523,Z2275,(R u121 Z2942 121)⟩,⟨⟨Z985,Z4040,Z985,Z985⟩,Z1710,Z2471,Z3335⟩⟩,⟨⟨⟨Z421,Z3632,Z421,Z421⟩,⟨Z1212,(R Z4127 u53 53),Z1212,Z1212⟩,(R u7 Z1978 7),Z2676⟩,⟨⟨Z579,Z3859,Z579,Z579⟩,Z1405,Z2220,Z2813⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3989,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1562,(R u110 Z2362 110),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z1034,Z4057,Z1034,Z1034⟩,Z1763,Z2541,Z3385⟩⟩⟩,⟨⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨(R u70 Z1097 70),(R Z4079 u29 29),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨(R Z1319 u122 122),Z4150,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2043,Z2696⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1426,Z2240,Z2863⟩,⟨⟨(R Z897 u66 66),Z4009,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1613 u64 64),(R u63 Z2390 63),(R u63 (R u61 Z3226 61) 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1146 71),Z4096,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2643⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3762,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1371,(R (R (R Z2138 u41 41) u46 46) u58 58),Z2765⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1509,Z2262,Z2898⟩,⟨⟨(R u81 Z937 81),(R Z4027 u53 53),(R u81 Z937 81),(R u81 Z937 81)⟩,Z1636,(R Z2434 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3602,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1184,(R Z4114 u45 45),Z1184,Z1184⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨Z559,Z3816,Z559,Z559⟩,Z1387,(R (R Z2196 u41 41) u59 59),Z2793⟩,⟨⟨Z784,Z3973,Z784,Z784⟩,Z1531,(R u110 Z2307 110),(R u121 Z3027 121)⟩,⟨⟨Z992,Z4044,Z992,Z992⟩,Z1731,(R u110 Z2475 110),Z3351⟩⟩,⟨⟨⟨Z431,Z3642,Z431,Z431⟩,⟨(R u121 Z1246 121),(R Z4132 u45 45),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1994 71),Z2680⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3863,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1409,Z2224,(R u63 Z2824 63)⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,Z1571,(R u110 Z2367 110),Z3086⟩,⟨⟨(R u81 Z1041 81),(R Z4061 u62 62),(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1777,(R (R Z2565 u49 49) u58 58),Z3410⟩⟩⟩,⟨⟨⟨⟨Z187,Z3491,Z187,Z187⟩,⟨(R u70 Z1103 70),(R Z4083 u29 29),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z487,Z3716,Z487,Z487⟩,⟨Z1327,Z4155,Z1327,Z1327⟩,Z2051,Z2729⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2250,(R Z2880 u64 64)⟩,⟨⟨Z907,Z4015,Z907,Z907⟩,Z1620,(R Z2404 u45 45),Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3564,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),(R Z4100 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,Z2647⟩,⟨⟨Z529,Z3776,Z529,Z529⟩,Z1375,(R u110 Z2154 110),Z2780⟩,⟨⟨Z752,Z3949,Z752,Z752⟩,Z1513,Z2266,Z2907⟩,⟨⟨Z951,Z4032,Z951,Z951⟩,(R u1 Z1644 1),(R (R Z2458 u46 46) u64 64),Z3319⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1194,(R Z4118 u53 53),Z1194,Z1194⟩,(R u70 Z1950 70),Z2663⟩,⟨⟨Z564,Z3826,Z564,Z564⟩,Z1391,Z2207,Z2800⟩,⟨⟨Z790,Z3981,Z790,Z790⟩,Z1540,Z2317,(R u121 Z3040 121)⟩,⟨⟨Z998,(R Z4049 u29 29),Z998,Z998⟩,(R (R Z1744 u66 66) u97 97),Z2481,Z3372⟩⟩,⟨⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u121 (R u81 Z1257 81) 121),(R Z4136 u45 45),(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,Z2228,Z2836⟩,⟨⟨Z863,(R Z3997 u45 45),Z863,Z863⟩,(R Z1584 u127 127),(R u110 Z2372 110),Z3098⟩,⟨⟨Z1057,Z4066,Z1057,Z1057⟩,(R (R Z1794 u67 67) u97 97),Z2579,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
