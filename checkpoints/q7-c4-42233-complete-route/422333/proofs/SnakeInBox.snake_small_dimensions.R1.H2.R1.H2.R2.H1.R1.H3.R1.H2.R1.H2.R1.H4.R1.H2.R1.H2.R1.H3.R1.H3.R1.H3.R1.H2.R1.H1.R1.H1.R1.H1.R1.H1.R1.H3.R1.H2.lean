import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614280873) (lf 62129454227497) (lf 16107044871)) (node (lf 954862087049461892) (lf 1441185969646010400) (lf 62129856929871) (lf 12214517814)) (node (lf 95119098552483) (lf 62128917192777) (lf 1720444884026638398) (lf 136354743648356)) (node (lf 15906218149) (lf 139103053717661) (lf 3424613) (lf 15906218149))) (node (node (lf 1220741) (lf 855787295844221098) (lf 1117024664621465768) (lf 15704342545)) (node (lf 120409073868947) (lf 954875284410613892) (lf 140203773452495) (lf 131953878499386)) (node (lf 127005338443943) (lf 8120967255) (lf 141304224751841) (lf 139654620758136)) (node (lf 7583703081) (lf 141302345490653) (lf 3416479) (lf 7583703081))) (node (node (lf 1302663) (lf 103916399665325) (lf 1062978719843958954) (lf 16912449560)) (node (lf 12819112095) (lf 129206509478091) (lf 141303419347153) (lf 123159530176596)) (node (lf 8560081976655523119240) (lf 1558297154291458074) (lf 3293453) (lf 8560081976655523119240)) (node (lf 1387141674337476644) (lf 1876069) (lf 14228168788) (lf 1387141674337476644))) (node (node (lf 10403094675) (lf 4228309023) (lf 130307900350669) (lf 100067638165556)) (node (lf 2885984291) (lf 15906513101) (lf 141303956185273) (lf 17046683734)) (node (lf 129205167055019) (lf 105180088500219139439820828) (lf 3391803) (lf 129205167055019)) (node (lf 105015777091751) (lf 1062977070777794724) (lf 11274616839) (lf 105015777091751)))) (node (node (node (lf 1204359) (lf 1414164371881811994) (lf 136904835916005) (lf 17046757502)) (node (lf 100066162565254) (lf 13624713411) (lf 69826572574767) (lf 128655075131446)) (node (lf 99517413531813) (lf 1744981) (lf 140203773386943) (lf 131956831289446)) (node (lf 11879702695) (lf 1826911) (lf 3391851) (lf 11879702695))) (node (node (lf 1237127) (lf 855786745484361882) (lf 1630362445917274154) (lf 12214255640)) (node (lf 6241624093) (lf 1026937276964839556) (lf 9372026984762097385646) (lf 704584)) (node (lf 6715398561535624495238) (lf 8120885273) (lf 3162371) (lf 6715398561535624495238)) (node (lf 1080961229026295952) (lf 1153045214564843680) (lf 3359103) (lf 1080961229026295952))) (node (node (lf 1695903) (lf 139100906021021) (lf 68727060930667) (lf 102265856147496)) (node (lf 14966579355) (lf 120410416439491) (lf 9445818464107209818288) (lf 131955623329876)) (node (lf 1400875) (lf 122060556427466) (lf 3162395) (lf 1400875)) (node (lf 101716973740197) (lf 130307766132963) (lf 15301910628) (lf 101716973740197))) (node (node (lf 12013756563) (lf 105015911309471) (lf 139104396091597) (lf 12080300084)) (node (lf 11476983971) (lf 14966989007) (lf 16712007864) (lf 131956025983066)) (node (lf 1053944579064422562) (lf 123709890977949) (lf 3375425) (lf 1053944579064422562)) (node (lf 855785096552431766) (lf 1071984270166999238) (lf 12483354682) (lf 855785096552431766)))) (node (node (node (lf 1597587) (lf 105016045559963) (lf 136904835915945) (lf 12080783412)) (node (lf 10404368998033204142098) (lf 1017924579749298371) (lf 140203907735783) (lf 139650191573046)) (node (lf 6641602578041397330052) (lf 14295793812) (lf 1153061708313116862) (lf 131957099724906)) (node (lf 12819226795) (lf 140202833862863) (lf 3408241) (lf 12819226795))) (node (node (lf 79174032212100) (lf 68723570860085) (lf 130307900137643) (lf 704536)) (node (lf 14832345243) (lf 126457193447558) (lf 13577312605488510992464) (lf 15435874376)) (node (lf 1384489) (lf 8120868937) (lf 3482023) (lf 1384489)) (node (lf 12148170899) (lf 15369789635) (lf 1089560) (lf 12148170899))) (node (node (lf 401425) (lf 1135011022429913260) (lf 68726792429645) (lf 119858042454056)) (node (lf 8191210140627843104918) (lf 1053955576194228418) (lf 1040505) (lf 14630469718)) (node (lf 10994736874783114616866) (lf 122060489179290) (lf 3506473) (lf 10994736874783114616866)) (node (lf 846777897163571364) (lf 125909316706469) (lf 16107044869) (lf 846777897163571364))) (node (node (lf 29139004497941) (lf 140200551833775) (lf 9298240007368016167116) (lf 126455917625396)) (node (lf 8338730055520019054755) (lf 16040714443) (lf 208915598639164) (lf 128657893703776)) (node (lf 4094042157) (lf 139103053766861) (lf 3522881) (lf 4094042157)) (node (lf 3825655849) (lf 1071983720075411622) (lf 704519) (lf 3825655849)))) (node (node (node (lf 172037) (lf 105015911276715) (lf 136905372803241) (lf 704529)) (node (lf 120409073885339) (lf 55531042054213) (lf 131407411994831) (lf 123157785346106)) (node (lf 1368103) (lf 5839167561) (lf 141304359002337) (lf 136355548954736)) (node (lf 16040583343) (lf 1144037465621479630) (lf 3449251) (lf 16040583343))) (node (node (lf 1679533) (lf 8389107757) (lf 129207851638955) (lf 15435874328)) (node (lf 12684861589) (lf 1663051) (lf 141303419363561) (lf 16912449608)) (node (lf 128104447402149) (lf 8120770585) (lf 3178765) (lf 128104447402149)) (node (lf 12550824099) (lf 15504007331) (lf 12214902838) (lf 12550824099))) (node (node (lf 1712273) (lf 1564735) (lf 139104396091627) (lf 128654135607336)) (node (lf 6509830169) (lf 14832738507) (lf 1040439) (lf 15704342614)) (node (lf 129204227498147) (lf 68725718605909) (lf 3424565) (lf 129204227498147)) (node (lf 846777897163456660) (lf 1062977070778040516) (lf 17046741118) (lf 846777897163456660))) (node (node (lf 117110136283283) (lf 1144019321196298398) (lf 9298240007367613317292) (lf 139650057355316)) (node (lf 55528357437477) (lf 8781650092566125297862) (lf 140754468831420) (lf 139653010145376)) (node (lf 15906218155) (lf 123709890928797) (lf 3277149) (lf 15906218155)) (node (lf 31339638497305) (lf 62129454243913) (lf 15301927012) (lf 31339638497305))))) (node (node (node (node (lf 1204357) (lf 101717040857256) (lf 57731139051561) (lf 16107233392)) (node (lf 47830433718291) (lf 1441185969377509408) (lf 62129856929839) (lf 123157516910646)) (node (lf 99517145063587) (lf 1008921229322190992) (lf 141304358887647) (lf 138553766936676)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 3457381) (lf 15906349229))) (node (node (lf 1351813) (lf 855787295844221082) (lf 1925227) (lf 16107044881)) (node (lf 837756402579759250) (lf 1026932878448541828) (lf 140203773452463) (lf 138550948364346)) (node (lf 127005875314855) (lf 6510272537) (lf 141304224686305) (lf 139654889193596)) (node (lf 97318524526761) (lf 1153045214564942032) (lf 3441021) (lf 97318524526761))) (node (node (lf 1433735) (lf 103916399665309) (lf 1071985919098699946) (lf 17046683672)) (node (lf 14966595743) (lf 120410282221763) (lf 141303419314353) (lf 125358553464916)) (node (lf 8560118005452542083208) (lf 122610379350219) (lf 3211535) (lf 8560118005452542083208)) (node (lf 1387141674337476628) (lf 1603340847951945796) (lf 1089622) (lf 1387141674337476628))) (node (node (lf 12013707411) (lf 8523341879) (lf 130307900350637) (lf 102266661453876)) (node (lf 11476967587) (lf 14832738501) (lf 17181909224) (lf 123159932829786)) (node (lf 129205167022243) (lf 123709890978005) (lf 3440955) (lf 129205167022243)) (node (lf 855785096552530086) (lf 1892455) (lf 11275395112) (lf 855785096552530086)))) (node (node (node (lf 1335431) (lf 1414163272302936090) (lf 128108608659625) (lf 196625)) (node (lf 1269787) (lf 15235326147) (lf 69826438324327) (lf 131953610063926)) (node (lf 125905692598437) (lf 121510330671253) (lf 140754603065566) (lf 136354877866086)) (node (lf 12819243183) (lf 123710025195727) (lf 3457387) (lf 12819243183))) (node (node (lf 1368199) (lf 1548349) (lf 131407546245323) (lf 12482723864)) (node (lf 10805813403) (lf 1630279) (lf 1974385) (lf 14630469704)) (node (lf 8486285992611741450374) (lf 6510256201) (lf 3187075) (lf 8486285992611741450374)) (node (lf 12282405043) (lf 1153045214430625952) (lf 3383707) (lf 12282405043))) (node (node (lf 1695919) (lf 139100905971885) (lf 68726792478821) (lf 11274879016)) (node (lf 12819095703) (lf 129207314800843) (lf 9445818464106941382832) (lf 136353669906516)) (node (lf 58827831877675) (lf 122060556427418) (lf 3227941) (lf 58827831877675)) (node (lf 101716973740181) (lf 128108474425541) (lf 15436128358) (lf 101716973740181))) (node (node (lf 801725406134829203) (lf 140200551866551) (lf 139104396091565) (lf 119858847760436)) (node (lf 12013854883) (lf 16040730831) (lf 2072701) (lf 138553095848026)) (node (lf 1417261) (lf 121510733455565) (lf 3408193) (lf 1417261)) (node (lf 855784546461073558) (lf 1071984270166999206) (lf 589831) (lf 855784546461073558)))) (node (node (node (lf 1597603) (lf 103916399648939) (lf 136905372803301) (lf 12215001142)) (node (lf 120407194837147) (lf 1613893) (lf 140203907735759) (lf 12482838586)) (node (lf 8412490009117514285188) (lf 120960574849172) (lf 140203706269886) (lf 136355146301546)) (node (lf 16040452267) (lf 140202833862815) (lf 3457393) (lf 16040452267))) (node (node (lf 9887797121271134814212) (lf 68723570860077) (lf 131407411962059) (lf 14630469656)) (node (lf 10805813397) (lf 126457663250566) (lf 13577312605488510992432) (lf 15704342600)) (node (lf 89464347826477860678582280) (lf 5704851481) (lf 3514795) (lf 89464347826477860678582280)) (node (lf 12550856883) (lf 15369789603) (lf 11274616837) (lf 12550856883))) (node (node (lf 663569) (lf 1135011022429913244) (lf 68726792429613) (lf 123156577386536)) (node (lf 2214846489) (lf 7315628109) (lf 991319) (lf 15033172054)) (node (lf 102816082665643) (lf 1810525) (lf 3244331) (lf 102816082665643)) (node (lf 846777897163571348) (lf 130307766132933) (lf 16107217008) (lf 846777897163571348))) (node (node (lf 46732801155093) (lf 140200551833759) (lf 9298240007368016167084) (lf 128654940913716)) (node (lf 1351717) (lf 14966972615) (lf 1711436585126035516) (lf 131956428636256)) (node (lf 11879686315) (lf 139103053766813) (lf 3547567) (lf 11879686315)) (node (lf 3825655833) (lf 1908841) (lf 1106006) (lf 3825655833)))) (node (node (node (lf 303109) (lf 105015911276699) (lf 1117024664621465828) (lf 1187926)) (node (lf 102815008776339) (lf 117111747289283) (lf 131407411994799) (lf 125356808634426)) (node (lf 96218610196643) (lf 8120885333) (lf 141304358969585) (lf 138554572243056)) (node (lf 8781505959783715651750) (lf 1008928926708908190) (lf 3187075) (lf 8781505959783715651750))) (node (node (lf 918828892453732484) (lf 8389107741) (lf 1071986469458690250) (lf 15704342552)) (node (lf 14832345237) (lf 58829979623499) (lf 132507192074449) (lf 17046683720)) (node (lf 101716705222823) (lf 1794139) (lf 3195149) (lf 101716705222823)) (node (lf 12550824083) (lf 15772442819) (lf 12483338298) (lf 12550824083))) (node (node (lf 1812111379) (lf 4228341815) (lf 132507057873101) (lf 131952670539816)) (node (lf 88521290514576) (lf 15906480331) (lf 843863) (lf 16107044950)) (node (lf 129205167038635) (lf 68725718605901) (lf 3473717) (lf 129205167038635)) (node (lf 1499191) (lf 1062977070778040484) (lf 1105937) (lf 1499191))) (node (node (lf 117110136348821) (lf 1144019321196232862) (lf 1957999) (lf 102266795671606)) (node (lf 55528894308389) (lf 62128917192783) (lf 140754468700348) (lf 126459138850916)) (node (lf 11879686309) (lf 139103322218701) (lf 3318163) (lf 11879686309)) (node (lf 3825541145) (lf 62129454243881) (lf 15436144742) (lf 3825541145))))) (node (node (node (node (lf 1335429) (lf 1531963) (lf 62129453998121) (lf 16644104312)) (node (lf 86871553228934) (lf 1441184869865881632) (lf 69826572574823) (lf 125356540198966)) (node (lf 125905692565667) (lf 1080978823360118928) (lf 141304358887615) (lf 139653278580836)) (node (lf 8707709976289488486564) (lf 9298167940976811278492) (lf 3539301) (lf 8707709976289488486564))) (node (node (lf 1613957) (lf 855787295844155546) (lf 1630363545496281162) (lf 11274616856)) (node (lf 981871590655615122) (lf 1026937276495052932) (lf 8855513644349823500462) (lf 139650460008506)) (node (lf 127005338427555) (lf 8120885321) (lf 141303956250849) (lf 127005338427555)) (node (lf 132503030849705) (lf 1153045214564941984) (lf 3473789) (lf 132503030849705))) (node (node (lf 1695879) (lf 139100906021045) (lf 1941613) (lf 98967321215016)) (node (lf 10671579287) (lf 129206375243971) (lf 9445818464107210014928) (lf 126458065109076)) (node (lf 8560118009301034123400) (lf 122610379350171) (lf 3490067) (lf 8560118009301034123400)) (node (lf 1387139475112755220) (lf 1603340847951945764) (lf 15033171973) (lf 1387139475112755220))) (node (node (lf 10403111059) (lf 8523341855) (lf 139104127639757) (lf 12080185396)) (node (lf 12013838499) (lf 15906480325) (lf 140754200363192) (lf 125358956118106)) (node (lf 837765199746654370) (lf 123709890977997) (lf 3473723) (lf 837765199746654370)) (node (lf 855785096552530070) (lf 128108608643239) (lf 12080701492) (lf 855785096552530070)))) (node (node (node (lf 1597575) (lf 105016045559987) (lf 136905372803303) (lf 1187864)) (node (lf 50031738724379) (lf 13624729795) (lf 132507192090855) (lf 136351656640566)) (node (lf 125906229469349) (lf 14765695172) (lf 140754603065534) (lf 138553901154406)) (node (lf 16040468655) (lf 140202833862875) (lf 3309933) (lf 16040468655))) (node (node (lf 1630343) (lf 4094124085) (lf 131407546245291) (lf 589848)) (node (lf 10537361557) (lf 127007486173379) (lf 62129856946281) (lf 15033172040)) (node (lf 8486322024707362447494) (lf 8120967253) (lf 3219847) (lf 8486322024707362447494)) (node (lf 12550840499) (lf 15504023779) (lf 1105925) (lf 12550840499))) (node (node (lf 927837191354318982) (lf 139100905971869) (lf 59930565189677) (lf 116559507521576)) (node (lf 14966579351) (lf 129207314768067) (lf 1859763) (lf 138552693194836)) (node (lf 58827831861283) (lf 999920078253801626) (lf 3309861) (lf 58827831861283)) (node (lf 103916265447573) (lf 128108474425509) (lf 15704342533) (lf 103916265447573))) (node (node (lf 1220629) (lf 140200551866543) (lf 139104127590605) (lf 123157382692916)) (node (lf 15235080355) (lf 13893198023) (lf 208915598770268) (lf 125359358771296)) (node (lf 3020251173) (lf 139103053766869) (lf 3440961) (lf 3020251173)) (node (lf 1515577) (lf 1044962122311188646) (lf 1105992) (lf 1515577)))) (node (node (node (lf 873787397950718084) (lf 103916399648923) (lf 132506789388457) (lf 589841)) (node (lf 102814874558611) (lf 55530236715075) (lf 140203907735727) (lf 116560715481146)) (node (lf 8412526037914533249156) (lf 120960574849172) (lf 141304359002361) (lf 138554169589866)) (node (lf 12819226791) (lf 140202699612367) (lf 3482023) (lf 12819226791))) (node (node (lf 1417373) (lf 4094074925) (lf 131407411962027) (lf 15033171992)) (node (lf 12684894365) (lf 5436416069) (lf 13577312604388730732592) (lf 16107044936)) (node (lf 89464347826477860678565896) (lf 8120967241) (lf 3547567) (lf 89464347826477860678565896)) (node (lf 12282388643) (lf 15772475619) (lf 11275378728) (lf 12282388643))) (node (node (lf 1319057) (lf 1135011022429847708) (lf 110016382146554406048989228) (lf 125355600674856)) (node (lf 2214830105) (lf 14027432139) (lf 1040487) (lf 15301640278)) (node (lf 129204361732267) (lf 53332555817045) (lf 3309867) (lf 129204361732267)) (node (lf 828761849185206420) (lf 128108474179749) (lf 16644087928) (lf 828761849185206420))) (node (node (lf 83418980732527781374738436) (lf 860289795624386718) (lf 8855504637150434525356) (lf 131953475846196)) (node (lf 55528894275619) (lf 16040714439) (lf 141304224653533) (lf 136354475212896)) (node (lf 11611234469) (lf 123709890928845) (lf 3490121) (lf 11611234469)) (node (lf 3825639465) (lf 62129454243941) (lf 15033171975) (lf 3825639465)))) (node (node (node (lf 565253) (lf 105015911211163) (lf 1080992019110461608) (lf 15033171985)) (node (lf 120407194820755) (lf 125908377182403) (lf 140203773485263) (lf 126456320278586)) (node (lf 127004935774371) (lf 5839167513) (lf 141304358969569) (lf 139654083887216)) (node (lf 1450033) (lf 1144037465621479582) (lf 3375485) (lf 1450033))) (node (node (lf 385055) (lf 68723570810925) (lf 1071986469458690218) (lf 16107044888)) (node (lf 14832607389) (lf 58829979607107) (lf 132507192074417) (lf 14227783764)) (node (lf 128105521160357) (lf 52233044189211) (lf 3244301) (lf 128105521160357)) (node (lf 6863008549520194945170) (lf 15772442787) (lf 589829) (lf 6863008549520194945170))) (node (node (lf 1234000593027235859) (lf 4228341807) (lf 132507057873069) (lf 138549740404776)) (node (lf 123156108132496) (lf 14027432133) (lf 843831) (lf 16643981398)) (node (lf 102816082649251) (lf 68725718605853) (lf 3506485) (lf 102816082649251)) (node (lf 105015777091763) (lf 1044961022799544484) (lf 196615) (lf 105015777091763))) (node (node (lf 810733704834072708) (lf 1144019320927797406) (lf 62129856929895) (lf 12214403126)) (node (lf 55528894341157) (lf 62127843418185) (lf 139104060407996) (lf 128658162139236)) (node (lf 15906250925) (lf 139103322218653) (lf 3514795) (lf 15906250925)) (node (lf 136901614297269) (lf 57731273269289) (lf 15704342535) (lf 136901614297269))))) (node (node (node (node (lf 1597573) (lf 1414164371881812010) (lf 132506789404901) (lf 16912539772)) (node (lf 100065692762246) (lf 13356277955) (lf 69826572574799) (lf 126456051843126)) (node (lf 125906229436579) (lf 1080987069898653840) (lf 141304358756543) (lf 128658296356966)) (node (lf 11879702699) (lf 9298167940976408625308) (lf 3359083) (lf 11879702699))) (node (node (lf 1122439) (lf 846779546229620890) (lf 1630363545496281130) (lf 12080021528)) (node (lf 6241361947) (lf 8412670172895966150788) (lf 9372026984762365821102) (lf 14227767368)) (node (lf 127005875364007) (lf 5839069209) (lf 1157564759124345056) (lf 127005875364007)) (node (lf 797232803100295312) (lf 9445746397716005126304) (lf 3539325) (lf 797232803100295312))) (node (node (lf 1433759) (lf 139100906021037) (lf 62129722712165) (lf 100066832859176)) (node (lf 12819095707) (lf 129207314784459) (lf 8892402629997261095088) (lf 128657088397396)) (node (lf 8560118009301034107016) (lf 122610245001371) (lf 3227925) (lf 8560118009301034107016)) (node (lf 1387141674136010772) (lf 1603338648727093284) (lf 15033475168) (lf 1387141674136010772))) (node (node (lf 12013723795) (lf 105015911309487) (lf 139104127639725) (lf 116560312827956)) (node (lf 15235063971) (lf 15906611405) (lf 17181909176) (lf 128657491050586)) (node (lf 1053937981860438178) (lf 139103322218715) (lf 3522875) (lf 1053937981860438178)) (node (lf 828762948696850582) (lf 131407277777063) (lf 12214919222) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 105016045559979) (lf 132506789404841) (lf 11274616849)) (node (lf 50031738707987) (lf 15235375299) (lf 140203907735787) (lf 138550679928886)) (node (lf 125906229502117) (lf 14765695124) (lf 140754602934462) (lf 139653412798566)) (node (lf 11745452199) (lf 123710025195679) (lf 3285391) (lf 11745452199))) (node (node (lf 40134926082057) (lf 8389107771) (lf 130307900334283) (lf 14227767320)) (node (lf 12684861595) (lf 113263053914246) (lf 62129856946257) (lf 15301640264)) (node (lf 8486322024707295297670) (lf 6510256153) (lf 3449251) (lf 8486322024707295297670)) (node (lf 12148170915) (lf 15772459235) (lf 1089553) (lf 12148170915))) (node (node (lf 270353) (lf 851282596235411612) (lf 68727060930661) (lf 11274993704)) (node (lf 14966841503) (lf 981897982156300482) (lf 1851570) (lf 139652204838996)) (node (lf 10994520702001000833058) (lf 120960977551514) (lf 3424553) (lf 10994520702001000833058)) (node (lf 103915996881045) (lf 130307497681093) (lf 15704563818) (lf 103915996881045))) (node (node (lf 29138736029715) (lf 140200551866527) (lf 139104127590573) (lf 125356405981236)) (node (lf 15235113123) (lf 14966972619) (lf 208915598770236) (lf 126458870415456)) (node (lf 7315234859) (lf 121510733455517) (lf 3473729) (lf 7315234859)) (node (lf 3825655861) (lf 1071984270166769830) (lf 14228185172) (lf 3825655861)))) (node (node (node (lf 1089541) (lf 103916399583387) (lf 136904835899561) (lf 1187912)) (node (lf 120407060603027) (lf 55530505183301) (lf 140203773485287) (lf 12482953274)) (node (lf 8412526040113556504708) (lf 6510272597) (lf 141304359002353) (lf 139653681234026)) (node (lf 16040452263) (lf 140202699612319) (lf 3252619) (lf 16040452263))) (node (node (lf 1679517) (lf 8389107765) (lf 131407411765419) (lf 15301640216)) (node (lf 14832378013) (lf 99135754491495030974873608) (lf 132507192107241) (lf 16643981384)) (node (lf 101716168335525) (lf 6510157849) (lf 3383707) (lf 101716168335525)) (node (lf 12282388627) (lf 15504007363) (lf 12080685108) (lf 12282388627))) (node (node (lf 1450129) (lf 1135011022027194524) (lf 132507057873125) (lf 126455112319016)) (node (lf 6509830173) (lf 13758980293) (lf 1040471) (lf 15435874390)) (node (lf 102815948431523) (lf 68725987057755) (lf 3391797) (lf 102815948431523)) (node (lf 846776247694688404) (lf 130307497435301) (lf 16912523388) (lf 846776247694688404))) (node (node (lf 117108525670547) (lf 1144019321196298414) (lf 9298240007368015970476) (lf 138550545711156)) (node (lf 29140078370853) (lf 16040845519) (lf 140754468831452) (lf 138553498501216)) (node (lf 12684992683) (lf 139103322218709) (lf 3440987) (lf 12684992683)) (node (lf 3825639449) (lf 57731273498665) (lf 15033491552) (lf 3825639449)))) (node (node (node (lf 1122437) (lf 102816351084699) (lf 1117020816129425576) (lf 15033573472)) (node (lf 120409073901723) (lf 125908377247941) (lf 140203773485231) (lf 128655343566906)) (node (lf 100617059377319) (lf 6510272585) (lf 141304224751857) (lf 138555109113976)) (node (lf 7583703085) (lf 1144037465621381278) (lf 3391869) (lf 7583703085))) (node (node (lf 9961593105864873607174) (lf 68723570810909) (lf 1071986469458493610) (lf 16643981336)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 132507057856721) (lf 119860995244116)) (node (lf 6789194545579406164104) (lf 1558297154291458122) (lf 3260685) (lf 6789194545579406164104)) (node (lf 1482805) (lf 8634112179769926238370) (lf 1089608) (lf 1482805))) (node (node (lf 10134659219) (lf 8523341883) (lf 139104127639781) (lf 139649252048936)) (node (lf 123156108116112) (lf 14832771277) (lf 712759) (lf 16912449622)) (node (lf 129204361715875) (lf 68725987057749) (lf 3359035) (lf 129204361715875)) (node (lf 101717107957927) (lf 1062975421309026468) (lf 1105944) (lf 101717107957927))) (node (node (lf 954848892909928580) (lf 1441185969646010416) (lf 69826572574827) (lf 116560447045686)) (node (lf 88255274378863047984037892) (lf 62128917192781) (lf 2089087) (lf 131956697071716)) (node (lf 12684992677) (lf 139103053717709) (lf 3391845) (lf 12684992677)) (node (lf 136901614297257) (lf 62129454227529) (lf 15704580202) (lf 136901614297257))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17b618880bb0619176630b836b0bb117a62d783210b7111e6144829b08f1175e00781b10bad179e37a86dd064618fa2f2c231089e176c3b584ee8bc700dc05145df805a00ac1f844798876170423c45db81f61d522ecc34306de170401d45d780f217560ea81d302fe044a2e9c2cd058e0d0c151830c8b9f07d407d81c08b97096c0f8827e8b9319f40da81b70b1d171e16682908b8310ec0bc84428b7703640fd8284802b174c00a45b98b8617ba2dbc5c10bd916d62dc85e68b63175c2f445af8b8e17922d6c5d50bc516862ec85de8b2f173c2ed458f8b7e16b22bec5b70b4115ce2d885968acf172c2c745618b9215f22a5c5b50ae501362dd8566804f16bc2b04017802e152a00fc01f004d0036006804c8017002c02640098012013200ac603002917be2f980148bdb17bc00a45e78bce00522f4c607002917962fb80148bc7181400a45df8c1200522edc5ff002916b62f680148b43179400a45978bbe00522c7c5fb002915f62fc80148ae7178c00a45678bd200522b0c5db0029010e02180148083010400a402d805a0052015c02b0029152e2d68014808b011400a4029805200521fbc58f07ed151e2cb854a8a8b165c2a3453f8b42158229ec5730acd01762be854500b900ce29e803287ef14fc0194307889e1ec2182c3f90f510c0e1fb879080eb006403a40ff803603fa159c3b90ea10096012877c856300943bd42af805a0aba152c02d056106a601682b2834f0094152405980b20c1a06fc059060501f602c83048043008403e40818042020203fc02100fd015e02b81a681b7015c0d4405580aa036a06ec05501b900c602a80de804f009c01842a9805a1d32042c029010902260148088810f00a4043412d805604b2094c02b02510a8601282a0825f00ac097412b805604aa151c0250545045e01282a88047008c08b41138046044a08ac0230229044601181108f770b5c3dd4253804a094a3fec0d903ee0a023fdc0bd070e1fe601c82568fef0b2c1da849908751fd635387f3863e1af22cac41709d1162e2ca858a8b3310c41a745598b3215622c4c5a10b111fc6064822288b7116c22e803a8fdf056c110457b82f2059a11fc071047e070a2a0c0330af615023f6c44909dd1afe1ab86be8fd70c9c31747718ee208823f4c0eb01d208823f3c35709d91f960ba82208fc7058c11047e188921b1a3efc6bd0c5e0c9c35347dd8d7a0c9435347db896613bc29dc5750b2111ce1148221015e14ea238c471007211ca3ecc4010f0d1f563ea87d789b2137c37047d58d02135c34847d38e1e135c36b47d1806e00d423a427986da13ec1a58349030602bc3a3803a84ef09e402382768f9f0e041bf803a86f70dec1be803a8f9b00dc01c824e8f97146c27147c9860211f41fc844909611f1e0ea81d1017201fa3e2c22f0d3d1d9601587648f8712543e0c26d0a191efe139850e8f7b181402647bb85120b423dcc021017211aa3dbc021004a0c4a3dac26b03d51ece22584ec896b068425a43f587ea0f0a3d8c3ff09da14bc1e245818b3216023d7c06901451eb61d687ab8356133a3d4c44f02991e9e2c9856e8f4b10241f547a3846e13c23d0c3cd099d164e2ca85928f3f06c4267479d888e0f123cdc44909d91e6600880a10ae1186e11884f08c2f186c30683270c2d1e5e254843a8f2b06b4111479380f2075a3c8c0fb078910d621a82288f1f1024254478d888a0f0a3c5c3b508751e260078011077d1e1e0d084b28f0b0804272478386ce13ea2b8c2d106a114d629a85708a5f14bc2c0478183fa06ac0e84539860212c2296c301096914ae14b83c28683112c277403f8a5a00fa19fc5390065053614c83c2800314ac000414b80e6070a046c14b029a0d0419f808d011e0af415d87388a03156c1e242a784be1402129c28905ae0a9a128c253006a09423bfc4fb09f20e042354145824605123bec2e305411dee17182a68ef31de43bd864b08021aba3bdc40507fe19523bcc6ff0d6a100c32d473d86e61cf23bbc48f0e9504d60d081348eeb0ebc2674773846208223b8c4cd08791dbe0fe84e88edb0284114454f8b32153a235c46908d51dae29785588ed306cc13582228ecf12842854765832a01323b1c40d09c51d860fe84e68b3715ac2abc5a10aad15fe2d0857e88d711ac01d45498b3615223afc29f00751d760d581fd03c916ae11784f08b530b2c1a8459f88de00ea2bac5a10b3d157e10084e88ab714c42ad45518b5616a229bc5370abd14ce2a885330ae91d6e22f84f88eb306ac0fe81e68eaf14942714755846207023a3c2d90e8d1d3617a874c8ea7111c2134751823a10441f6474f889610922c3c44b0e5e10942ce85ab0b0d1d360cc804c8e97146c285474988fa1bba3a3c2db09ed1d1610a834a8e870ecc26747418926145c285458381420d2a298c5310b051cfe1da84ce8e7b0dc401d45438492119a29dc43d0886060c16d803a8a5b150c294c0330a5a14ea000c52900011cee1dd82cd08811ce600080330a52166c29c47378a2a142a39ac5150a191cce144830c88cf119c232803a8e63113c397c23709dd1cb6179839e8e57150c01f452f8a5e168a394c28b051210ea393c29d06210cd639386d3066a1aa2393c321064a1ab2392c6d506421bb2196c725065a1af419086c0865b0cb418d86d28e4b1b2c36e83170de9) (q (ReplayFast.packedGroup 6 0x219247cc53504fd23de0f388b703c923d60b1844091db07540e880b911d923ce0d681d111e30904121803a91df06bc1d981d503a20f6c1ee80b905ca23b60c1803a91d706e40dd85b48abf10442af414d888e05321bec2e7017a00ea1bdc52b06fa0dec235824709f114ae27d84f7049211aa228c4510a55184e309800b001200342da4895912a0d2a306c60d00160034004857291d302e401048e788fa19ca472c6db10321a5a471c50f0bce07aa3e7c6170f9d238626f889291bf19c426e86609127137436b40038006224a125c00304951ade00186b68b3f000c2cf424d80060932413c003104d1d7e001875e86ef000c1bb483b800620ea417c003105d0bfe00182fe8087000c021445b8006116a2ecc0030bb1010600180408053000c014404580060112015c003005500b6001802c8bbf000c2ef47cf80061f3a1bdc00306f51f1e00187c68eff000c3bf446b800611aa39ec0030e7900ee001803a88cf000c23345438006150a46ec0bd0162089246dc2e5054523662d788d7863e16e244fc5af113e16e2301c0030c05235605780a291a7168426b85b891a3136c2b348c980062322467c0b10149233603d830e91970ed41f848c988f612142ef85668227074c0eb820102250cbe1878573065e16da463c58f0b720c9c2b948c5846e13ca194c3290b591dae3b5875491370ed424d889a9187125c28645178a2e1432460c0c5010922fe28e84e6917b145c28748858822221245dc34905ee10ea45cc49d072a144a25cc5130972143a45bc195025522d60d082370fb522ce13f84ef116315d42b547638a361d8a457c24503ad0ca61948572846b14943b140f7846a03dc0e0440f881e0faa456c56b0aea1e8a455c19904f922a60b0826d0451229e0b382268b87104427445bf8832080a003c4e709c6105c1014005889e13ca001c007000a000c2b985c3064e16fa452c85d09dd228e09483f091430ce42b94329865216e244fc3230ae5146628c850a913b0e34287489b82c210f244cc0cf019208923a0c3910e81172e0d085ca912f0abc1f8489585de0d3a07ec0fd0789093623184610075092e125824d0075224e13c836d09f613dc123824905ca00ea448c6e10c860c9c35d488f81f6197a446c22302ee08a22bdc795044e06442bd488b81f621c243dc87b078521e6200847f07860eae3ec823b8afe164206ac23b01aa0a121bbc37709ee13ec0c1887900760b84061c3a30756030c02a4879816a02e443c461f8c3e002c00485ae904709cc0424453876a208a11ec23d08a613ba444c1fd03c5221e1db83b90b2d221609181ff0285220e03781c28e7308dc0fb855903810a5614a87388ebf0c3c18880bd0ebd1dee266877a8d6f002c00680288c7f1adc316863f064a18c235bc6b711030ce419386dc8d6f1adc43fc3290d5121f6366864106661ae243dc29306190cc635b83330c7d0c6e198831b0d510546070816d02a114f622784b08a6714f42d342b78a660ada0a5c1f7029521e62908377062a0eac1d282e905ba01f243bc183049d21d614382a290e70d8c187479d880203ec3ce459f88da167a438c581078921be22383c290db1034274486b88120f6a434c1fb01b20a0a433c28910cb0b5c1514863908e0c4a430c6350d5a0c9c369485f85420f7a3b5c76b0c3521763b581c290b7102427442fb86ae186a029c05305f501ce0fb807290b3097c40cc22d1031212e425834890af06dc267485584be214e11687fc90a306d4427c3bd099d2136423830e909703241a74849824e0fc2423c0ad00c2008235fc0ad062508ce0a4843c82df08cc277816f040d0b5616a80de8c2308bc06c82808af31844004800d001615f21fbc35f0d7d0d861b083f70af12116005854a9087002c2d64841863e19f241fc29d061920f6339847f0ce920ee27d84f908de1cf241cc6f308fe1bc241bc3af07b501ce1168072906b06d40db85a090671b6c23f86d890631bfc23f86fc80e701cc3fe859b038520be0068009005520b61d7846307bd101e1d6840707b520ae05c830e905301b4187482788ce13e23dbc2ef0f7509e61b684fb09ee060c3db8279104a02e401d8747069e01843a6482586da0c3a411c48d07d1205e180847f096104461ee83d9030204422bbc1a10b75071600c801b0389158e2048413102e0c04384408d8ac615dc0468206904302f41c148058dee201436f481f8df21b8418f86ba903b19b4401c8030cd1206e20484e2903306840fa827e902f1024358481585ea0aba409c3ad08120fa2408c1a10a59203e14e8290901b0eb41ec480b8dda202636a83230c6d201e20684e4900b0c7c35c4803863e1992400c4d70cd11ffe38287f589ae1b523d8c7b10fea1b023d8c7b10da60cbc31847b1863a0c5c31a45cf845a173a3d4c155087d11ce12d822f04fd0bfe0b1847285f70bfc17d803e884f1b6436d86d708fa109a3c8c12507e1116e22d843a8efb012c177877b888617040b247518de20d5c37347498e921c5c22587048e9b0324051474987861c1237ac44b078518261e185608be717cc388844b0dfd181e023839e8c0b0ef41cec1af099d0e661ce80490731180e0228041073d17fe1dd84ce8bcf03340424335866a179a2fdc3b707d117e63a486f08bef07c432381f30c4907c60fd81f10c5117ce224844f0df917be2f683850619) (ReplayFast.packedGroup 6 0x269615f89a513a6002c0c8819913860ecc21e89be93af22d432449d58cf61a24323822f034211f422487da93a7033c063834a937f003c4df84c4827b04f427349cd8be62734381468d8672136434649c393860ef44e449c3808e004c00784c5014600dc15149a5857e004c4e189a507660f544e9800b013e033c1a687bb058e0a824e9c1b9032a27460ae80f0939f09b4137800a939b1c54223871a93970ce439049c98332064421e49c789aa1364343470b8e161c824e1c013054200dc16b89c3138b033c063834c9387003c051834e938309cc138800a908702b405146998d261a5c18f8698857f0afc4218049001e22544dfc0a3015a0c3a4dec67109b619a24d4c3f101d6133a15fc01313520afc15049bb8cae1a7440c8670935326941ea83b310860124009800f10be00dc05188a193520d32421c1b90e862284009884305460b5c4d989b88d231c3c26e8690937310344d343c7878e1bd433980fb0cb1269e4d389b78fa61b82421c843136b0e2c19a470b89aa1c2a190c6df06421bda4d9c395069122860dc8743037226ac44a821109fa2284149884305de0e2c46583f3136320144d787d30df21aec38b870f0e9208ec3e449af8fa61c724d6c70d09ba1a3a4d5c3b9099d26a61c587b0825b04b407847d389aa1f4a4d3c4db0fa5269600981a6934714d42c249a191c21a0426d8686914306e43a188a0919319f434586890d0e1f2434148a1872a210e1a48013057e0a8a1b0c8c9090a11fc443856685fb0114450884282e306b442340a9896612c427784ed05fa02a40b88360933f026405c8226929f23c44a7498980162622457c1ad115d131644a87bb069d10561b6883b09ee117c2cf80af0172061e44a834f0f760c4a0b9c4c9098a061c0b9841500ad267624b851293370ee41db85b49333112445a49978f3a111c1d547f1819206cc11487f102ee059a4cac8b11031264e01581ea932306d40204517892a145a4c7c27104e600324c6c3110bda008228cc3910a31103e248840e931708dc1404987930e033c17b81991313002400685a0930f0bdc06781990015261626584c502fa015a4c1c2cd02c92606117844912ff06843ed497d801a002400585b889a700ec14f830c8673134c35484d3067218c24bdc12704e2078a476c10f11da0f7a4bcc26b0a2525461c78950828303ac072814092ef0d2c1a48099058e00ea3f7c2470fdd25d60ff84e888d31dfc23484f909ee0dfc12545db8f3a156c2ed4869834221a2234c469049525ce36989718c620cdc354496f80aa0ea20afc15f001525b6251850c814b089c06380a484930924123803a8a47091c3e7437b8a460dea40ac3eb102a0fb230bc15704410df630b837c91db185c47648f38c2e23ca1bdc61706f514ae30b852a91df185c47740038c2e000a125c6170495167e30b859e849b185c12648278c2e209a3afc6170ebd0dde30b83769077185c41d42798c2e09e217fc61705fd002e30b800a8013185c004400d8c2e00323dcc6170f711dfe30b877e88d7185c235473d8c2e1cf200fc617003d0aa630b82a88077185c01d44678c2e119a2a1c6170a85233e1138221018e233a4b5c617105e0024006800b005a0fba4b4c61706de0dac01d49678c2e092c27c818103ad210e30b800d10851ef630b8395072e1ef207bc0f70a51153e286887903d50e9617282e7062504ce0d081330a9e15b449242df874a0ea416f807c91e3185c4784965830606040ec4963916224424b0c61708ce10f2422c617001a21124afc53b0961257605880648fe3033c3f84129899a0fb42fd819702510dd630b837506f200ea4adc1b7001e1d640fe805f0ba9256630b8009001a231a0b2c4410876064c0b249578c2e002c004800d0099255621d8955087d116e30b848f08b610fc2868955877a06440b2495385da0a3416749518c2e0b1c01d836901260d2a062c4a30a2501960628064929f0264113494d84e609c42bc419f8472067c13f494b8926142a4a4c07d0745251e16c82d0928b1a6c07d8648928707bc0fa864692830d441a480b1014524fe01a838680cb0194051493d8cc2189c33181f304b6184235bc61700121ada473c67511ce19c21fbc3f70d820d64371493b82ba088249cc0b904ad24d61388934926f12742854935893e1432499c199094924c630b800b001a00242d8492f8dbe190419386b890f3065c417c617105d1136223887881fb113407e48f58c2e02b401d4479851611e207bc1f501ed1df617b877c8f230ee43c848cb877a23d2407c497119514061d8880e879f0f3c2804887876a221a496c61700160024006856691830194460492b8c2e0024006800b0bbd1d9630b8764905f002c4174929846e07bc0e0490b8372133a3e3c1ab0f8e242c00788f6902f101440b492784622292492c22f0b95248e11884ee924303ac094491f848a13f248ec4190f95246e10084e69233004401049178356222222cc45909ed11e614e8478922b12a421e49138eb209f209ac405005e07ec09a4911845e13ba487c07f03ad24361668348850b0684142490b83aa017c3e349098142089a483c44b0789241611b81c29203113c48083c2829b0ffc0a6490381420d3a480c5310b4a13b247fc28b054523f6100841c8a030a2c46d406780ce133a201c40301f614042e748fb848a06b411048658e52))) (q (ReplayFast.packedGroup 6 0x25544e2829d07aa009441a871905160a240b282e3065a0da401d84cf043608341a887bd071600323dec19103160612390c7bd0e4121be13381b3114d21961a880b1070d20d6145828908822724394821d06a2033c4f144b3878614c42bf85a50b2212cc38d87b30e211ef6136839500191c8639083508efb056c2204719819e219233dc1b90229102e0d688c8864311f445a4277843208340c2402582ca0c841e58277139200942058955081226fc20484cf0fa620d2205c01304121df4067800c804b09dc19083cb13920f540b282e306a6102c10480250826102420b885f06da25a4267871904f6096412880db030a052446f867b0f7a26b233dc8e10cf51ef611789d30c3509ee13d82748e33096413987ab0e3206d40db8957126208bc2be80150a96206445884f088170d0c284843a804b09dc0b28209066a0d8c01243a187961fdc205873f092e27a449083f084f7133c30281b10081082600882cd041109de19083d502ca0b8c43780cf0f7a279c4fe827b07160da41d08367001a00ec0c8818b030a09443b0827693fb279c19c49f986d200ea4f3c3210f7a0a74437838d0f611ef619087bd0b0a25560b288fd13cd1ef60b289e706420d8c43783cb0a0e0cd420b84e7099e077406787bd04e9094e4fc825309d921be0b2895510dd27e630d86750f3619ca0ebc0bb017a075a437c32102ca279c437858511f921be0b289e706de0c841e5886510de133c3d789f906a127de36f84db0e1921be138886e93cf00940b2498781e2010a437c86f0e32133a190c1650642261c067834304221c9439489e385ee00324e9c533040d1e3e2d5869a864305943c783630642261c13dc0cf073e012c13d49c582ca1e3c47ec36306690c860b2878f06da0d8c171835305260fcc4c380cf0a0e14241ca89e90eca278c19088fd001a0a8a47ec4e7031609c426482a30022004c14584cf07e223f40de42a1939a13b415085a30ad616041e1869b0d0a1bfc49286548f7b133c3de879f04051ef602181af04050c861ca85090a0e033c19085e98f7a003400580090bd10c860c584c90641261e0b2872512ab004414482088e4b059417182a28e3306d40db80448643273438c8725078614c42d284ed06410a864e682a090df21943dd8009041308241a848658092031c3dd83508e331c0438f89010e311e3e0b282bf85c6045a150c57f0aea13b443742098162031c0514165857e08240b2886507962724150829d13a6261c3c787dd008a163c17e8413081212a44aa49878f1e14244aac43d0432133a3c7c34b04361dd2150c955019e05941048865079627243ee8987057e224c15082f7001a163c3c782fc930f21941e5816504122554284843d04321dd24aac8930691232647881d690cb21940b289e1119208244e9886705420d3c17b8987043a11041da84d5125921960b289e10412142443248c982ca08240cc886590ce0a8621f821d069d05960b289d304120f2c4e482a104f50bf600482fc85430a844e9820902ca0f2c4e482bf053a21943be80090b1e0e342dc831f0c3d21964f3834a8f1f104c3c742a1841205941e589c9057e2194067877d001a0a82432c20902ca0f2c15f890d0543224c46482a082cb271410489d313c20594008800905ee21920b2c2bf0412274c433834f014600dc01a88ff02c92196432895505452716104819910ca08424aac03912a9232601c8164842306643d489548413084410483cb0e4213123eec00905de240a3c9c58313ee0d22365c1b10f250cc619886ca80b3016417c431b86361f7241ec83d0cf1224e16b828905411ff64498680882b01e403b8251030a00ea104c209042210542c2c409134d159635983190db11056104833884a71a7c22486a08413271410883cb057e09642b2829d098a022c1298507072a0e3420a84cf00d2010c2d8804d0b5e09d411787ab0412253429f860d0ad61ff22b2c9c504220f541e582590b0a141c1ca8509071a13dc3dd876513d20fc44fe8413099e0d3c034808b0e9a00dc42f898f125e1594315c6970d260c9c3154565845e08242b2859311c223224fec585071a0cb24e2c0490f7627124fdc22d041127e63dd89b3809609d22c2c21107960afc129c4cf06960d2403489f68423094c15f84c5014227dc1a4821109fa086c4e9829313f21f541a4825907e609b44d9838d001a24c42d785970ac2112c1e185850a6a133c1df85e90f7a1034208860d002a21a442249f984ce09ac4fc838b1312135c4be49f9899e0a2c30149f78f760a2402249f5835607524a2c9450cc527ce35786fd0caa1bb440b86fe93e3207c26b897293df1b4c19b863093db012c1cf49eb8d66228c37849e9850e0aba129c253098a031c4f3c843061d279635786d5064e18da4f1c2dd01bd2786433834893bf1acc451c31f0db1228620888a28bc706cc26742538bc6094c0d3828b069e1c8610d84ce8dc31b8426d870e8bc71c8406385e28e431c84129834d019e069c450800c93bb1ab418c86d28e43094c36ec0470bc60d3a19cc3390dba1c82421c06110851b7626b86dc93b71b3c35d83190dc127660ff84e690df1c0c38a886f0e35272e2f984ee934b14bc48847498e921c8a2f1c1a7022e00442f142bf934a0afc4e9800b04da06e413389ab137d270e11b866e937f271c348470b86721c2a346c68d1395) (q (ReplayFast.packedGroup 6 0x219c1a78217087e123c1ea432981e2237c06180250652106c20f858306920d2c4bb8043008a02640ad8771095222742d78021065d12a6254840910cd107e01288df065203c420f8101913a040444f441f804a237c194841f10ce240c1a78155076a1086220821f099d107e20d802511be0ca407883cb081222ec2f18797068e088c11281bb02c2010420f441b804a237c19480f107aa146c247850c87ab03c420988df10ce0dee481840d02a90cd6465834702050ca60dc87e282c706ec1098043122903c607881630e421c2a17ec82b00750a161a782170881040e0dc810282030e5c0dd80a111521f72078c93d050a237c4bb815b0b0600941e583d5066a03c411081b9065103c61a482cb0696027c4bb815b087a21e42c1874501e2040417e433591be0a144bb815b079610f41ea8163066a061425e8420866b0a1446f87450ee90a1620d88df066a237c2d687b710960a140dc802506f608840ae89b500150dee261829307e608ac43f837a8b5b130c49e441b8986058c20d437b8e261c7c37a8700866b0dec19a44c391be0f2c485828487430d241a582d7013200ea142c8df0f261edc261416391be009414287f711360e840dc81630016027c11444d18376133a1d0c3a111be219c261c90306510e8614288df11360ed42f183a10d19107e4f18988850b237c01284c5013e028420f8285089b0ee4485441f94060e544f4841f0772002c2518a0a883f0e3402185e888170ee44e8812500150a162d684d10b41073e20481a6827304e40cd41cd906a19720d2c2370fd904fe38882850cb1040e0b182288187237c01281ad1422030c171830b12d223c43f2840a8187030c46f8a11035a0c3c03c81031356227a081c8df1422283c0618025127a219c08189a6823706b4267410390960c3c03c81ad072a133c44f891f035a0fcc46580ef0986088449789cd0456279443d85310b4a272a061c8df1422040c50781ad004a0a4c439889d00f2030c2068411099e26ac2a588870ac2005422685a081872844081887300f201ec012889d11be283c43382a3127a212c16e838b02aa007c48f81ad07e6232c005815d044208ac0e781cd01861494267841d125e2734076813f135e067437081650fb5040e19a8a11061e01e446f8025020628541944103861e283c03c8a1710ce107c00f893d10960e2c19481ad0206002c0ae811b034a08840e6813e942f283c20d4a119422069a50ac1ad13551bd637a852f0681284e23e897e93a327440054a1191be283e0d68a018796133a303c04b0c0d237e50089ad11bd0556021804500820552502ca0911ed28064d681a693ef13dc4eac5210f6126ee4e984c50f76012442149ad8c7e096c2c249558d1213743834797940e22ec3cb48d78d92217e35a83190db50ac63d784ce84b718fc158825b0812219c15188d7034d0ac631f851504f213dc27c82e305621cf40bf83cb10bd096e507825b11bd239621984ce91bf219c15188d785c6279a420c6fb0cae173c33845d58a5e0f0a073c1ab03fa27d426780e70ba91a6619386348c371ad4379831f0db5172e37785b5863e1b5a12dc63f141e0f2c267841708260f54012889d07e616d412885cb06a625a4500869904b625544d6425b908227dc46b88df0c36169c29a88e504b626ea472c9d5037a01a41a88397072a002450288e493ab0564472c9d51422137c472864e91af076c0da81b711ad28061a185131402127c21b80db0309172e31f8a0f0796104c20b84cf004a22742da85ca942318ac508825b84b61a1a508c25b13a9172e187869900c6172c2d881b51359172e2e588418e12136c36d45cb845e018c03688410cae159c33881f5036a070c34385570ad6172a420c9f71422210426e8680908313744204a1180c6076c0da88d791ae17224fbc6ef13ee06d40db85ae8b6b1eac3cf81af0b6a13742b34a0f804a18fc44e87b093ef137434147af869e212c3d7489d8a3a22724aac1b5036e16c2440c4f1045e1e8c33147c5845e08dc33145ab93ee13c427687c5089216ac350487f92aa220443f4987905e1adc0f442fd85fa163a0b9c173087922ee16588ba82bf057c4c34a0d85960e2c1a44987887a21e44c384a886630d2c1a783950f75083610686b486370c6c1984a0b92561e442ef4a0980be00a2503c43b032611020aac92d09aa2622078c15501e2010a3d4c49f0f5103c608d80f0820304040784a05893e055421e409d813a01024c8c1b71321230e4ce83b50fee230c1cb8503101e10f40c7892a9407144c50083488193278426280c9061d280617887ba93ff2784262830f072e210a4fec8671095279e4e9830e841708c41054159877a056422049e389b2184a4e9c34901920d3a4e2c4d70db10326064884292ab18c4192862c824f049c0f547498e0a1c5c39187490a5e1eca49ec86705460b8c1a448e184be1a7a41ac0fb0ced17a61ca83970bd11c9600480a289870efc077800b01da125428684c303351c861c683348e331e3c27887b30f89122e49e866c890b1ad413bc6db041b0c9c31e416582ca121423f870682cb1c242458710804b00940b288350e320a2c14485e30e421f520b2c16505c6083419680250e4a0f2c1ea841710be25a413b88a69193193c18f864a914f10243dec5e3137d09de13680db04ee133a33dc1ad0cf50cb620982a2841b) (ReplayFast.packedGroup 6 0x187a1afc78909a108f61b6830c81fb03f4297823c8213090408481ad03a10d0e00983bb13050cee05a83a6866b06b44a7803a85ff0ef40dc82fe833b06ec0ce405192d225da027c04f00a20a0a198c00910890cbe1dd85c6800b0fcc149878d000902ae0558054834716242ba87b303461d3a196c32d007223b2196c96906190ca603c831286370d44058824c857f08bc4bf41d583560f7c0ea83b107662812150c21512d2218a142c79f0acd073603d81cc84b708c4103424787a6001210ac969069507e61ca894a83e30c9c30641d9848e1cf20e7c1bb121107364b4831283470d4c15c8348833b02842c1888d04460d444b48177017a0b641c3417f836623aa0bbc36513f104ce1b1830c822f22344b440c9807224fa032c795044e06440b3402587620ecc0144017802e0b8c00281330812032408b836d06de1044433840d06a6009414983f306a205dc0328285133a143c28984e108f60f9c0f4817e833724943d384b482ff2734150865d0e361c0c0d084b282ef0014099801705c6045c20488ff099e219c06483510546004c1b1836d12d221d4208840d06a60a4c1f984210bc605fc33d8215043e27344508155030a11ec250819d0e9205dc27684b30e0505de2d185a50b02164c1e189f282ab003404f83508267005c47e831a800b001409982bf002d04ce00b813306ce00143d84133826605544d68289000a032400b82e3004a269c44e8864820304040954155800a032400b82e3004a0554099889d0a1e224c28a886482ab0f2c3de415386ce1ec2099c31b000b032400b8353004a0a4c1f9836f061625a41b68363039e269c28784b90a261384099815304b6004414483510116028c0248047094a1cec0a4817702ea0764402819b000a136c48086da800b1c24338869d046e0554002419b8cde1a6c3c781558a66082a0a9c01705c604cc47f85e3134104ce00b8363053a280446f81b90659045e20481168233196c38d86ff0d4219d431e80fb03f21daa064c63f002e0094142889d0652009431f8285113a1ec4142839513d20e5c012863f113a073400b834505c60d4c14983f30192054c20888c3054623fc4e6800d09460fc44248119031e0554099819b078504ce34d86550e061abc37f86850c6e07c40178132833714c42d284ed100905564e68225045605541e1880a82ab14c42d284f31009054e0e682850192005c4b4830b0c7e0e5c1ca8025113a0d141a182e306a60a4c1f9815304b60044009828b001a133c20e87a9034605541008109065e07620aac9cd037a07fc08f84e70b56140c2d185a5033616042c58149078605542134153911a13343be829307e60a8c0068153044a0cbe11589cd125e27942ea84f28193005c4b480250c7e22741a28a01053a237c064832d8376227a194c36d0f610a164f88285002e0b8c1b18116850b161431f41cd8c7e005c1718025065a0a1428d81cc850b26e431f4101831e04020e7c8fd002d03c644585a2819306e40ab8228802f005c0088289051603c4064834881e313f41a7884b099e085446a40c9802e0a2414580270c7e004401280f10192073c198874d006e27fc08b41cf913a0a743d840c981e2005c144828b004e18fc06481cf0512161436e41cf827a1ec4064c29d0191058e17b84a6827b0e2c1c7800c81e3073c00b8289069e026442581630c7e00941428395001a1ec41458287053a0a6c267803b042a087c0bf81a301e20614281813c850b073c00b82891096058c14580270c7e27b4144884b001a0bdc3d8828b050e004c14983f3053a178c45089b0839f005c012863f113a0a2c0d3c5e30fa905fe0a9841d099e085433d8185031a06241f84163802e0a240b1863f082600440d3817e839b0e541cb850d092a00320d3c63f002e0a24145802702c6104c064417f822e00dc3a6834e82c7005c144828b0c7e178c425817f081a058c348417f872a02a40064163881a271a09cc13902bf0c640aec31d0c5904e635483330c6104b635786c3066618da080c189030903c60a981390309030e0e68702804f212c45d8a070019005e07888df0202005c061834906961e4c1d087450f76085c4d5817f009624f41e58417004d030e00b810111be030c3db8903069e08540968a01034e23a441241558d5e0c7c376412d91be005c08087b7069e085404c80c314021fe415140a98a361f0a013c5e30259005e08080f111be030c01284fd002e1e4c1d081b90c2d005e14987b712060d3c4258099002e22741ca8027037224ec005402787e615f42d885af0b72009c00a80a90ac224041af85b700420c3a054c597002a11241f98409082e159c190854a804f103446840178f6e0d3c04c884b05260fcc0af801703721fa4110815702ba03bc00582f305ee0e2c1f889b100760a7c3d840178f6e240c14983f30676165c00b80270b6200542d0847f0892058c0aa86090822073c298857f0b1e152c18485a50b22205c05441638796229a0afc7b7081a0dec0dc822101de1ef2080c0f111be009419481010b060d241a589770e8a027c10b817f02be2394289415f85ae0cb416588df02c60ef4205815e82c70b5c19682cb008612a41ea843c8203009446f8335065e0ca40788101004a237c19a816312060a141eac3b502a9058e433802511be0cd407883cb081222ec0b18774865f0ca407888df0826)))) (q (q (ReplayFast.packedGroup 6 0x143a1bec51510760dc4124430387560c0a0ecc4f703b213e20c4c18903760284454429984da273c137800d053105ce023839702e60cee16681548313127c0b0837d0776050e1668442825f09b420f410d821a0cec0a38143031204ba254c395072e10844ab44598b3213ca210c27108410fe6004800d07f1108628d84950a19106e004800d0016163a1fec60d126a18ea1fcc00b0b6d0f8e0da84ce86ef14841bb43bf819e0efa13dc4ab04f50f3624b851d0a160e341da83910a1a033c3b283f11256064422189c905b6254a19ac3350075027639d809c80cb06b403243c9877226a21dfc0470fe10e9e01c8966873b06b42bd430b861626ea094c01302510df624f842084f70f8c13d436f8fba160a104c20912190d8e27f87d2869b060c1be424f8a42138a0cdc2db08e902d61b3819b0f0613dc0c180b5049d0d0e1a183fd07f2196a1a1c6b507f6192a19dc10711dd0cbe4d3832f0f6102ae1d380ab06990cbe002831b8a3a138a0f9c1ef03e6189a18cc4bd0a250c161d883d8850b001427140ad800a13a203ec6ef09aa1be2002c00500fa0db4187834b061a02b400b84671375092e36a86690c9e265c36c42118cde111c33941d58406139a0d4c01109860d4203ec63f000a01f43d8852106ce1e0c27b859f016b02bc1a5407d8c7e00140d487b10a420d9c3c184f70676060c3e6824f08ea02bc05a834d074e0b2c03e40738d3619bc38286c30dda18dc12f80728353001431f87b1033714841b3878309ee092c16d841a820b06044b281a903a1001631f80050d3a1c340828211048e105c32b819b065e19c20cdc2110c7e0014082824702661bbc2b1870d06de1c2420b86570d3a0fcc1428707089207540cd868683ab105c0fe81d50f550a161ce831b075e0a12108c005020a12dc1b189e1026506a6031807e825b0c043584105863200160028247025a04cc40281a9042218fc0028247025a0dbc20b83f3020a26f42428955077e112423e89d6820b001410881a9048e04b41d784cf061a0c444b48063105a04140de4211800a091c0968133100a18fc0028247025a0dbc20b81a907e60c1410883bf0d4219241a1869e877f0fcc108832f070f136c327432f846207d4186831106a601b442e8880842319d44738210860b0ebc18d84cf036a06dc4c8854b009a15f41c381f506a625a43b580f3105904b61b7863f000a269c20b824703521ec44d0812d09b61b7a096c51d0a1611ec1f988d7025a084426d864f13321b62154c7e10acd08463318645130219ca096c51d0a16227413982a903321274197897d13820024306831d0b6d00160968211100a04b4108880b13420efc227812d060a08441f984db0d2e1aa436989110602168c2d285810b2600143e484b10db211ec289827104e60c444be88430b510efe096821106de186a182c12d095208461b1813313fa12e2096c12d1341030606082de825b04b431f83f30f62227428e850b10fa09cc138821109b61b5214cc0090ac108460f5821109b61a5a108c22f09b625f4354849d05321bd436c41eb89b61af2096c36f10fa150c46b830502590406080821103d50e761d9839c835306a44d0432d80820114021845884f7059423e8716835306a431f81fd035609ec1238417065a07561e683c903a909ee0d5863f03520dbc4d384cf04f611c43c48017039a13441df80ed0eb2208c44444d18356133c164828f131e13443ae427b835618142ff893d062201e4504802b0eb106a64d3863f06de16ac0d487b1113a147428584bd126506a62d589a70c7e162412383af0f62227428e850b093e12740d4832f04f516ae31f8589082e07f40d587a10f8d0226044806a8b330ebc3d545898f620dbc2c4863f0a3a246c20e458989aa1b82182c44f09aa1b3c18286ba8ae3257c2764567857e19322a1c4d50d49116e004845a860b2694182436f8c7e0dbc3bb89a686331ac436283190dad14ce19386248a630c643f543178d4e0c5c35444f383fa18140d580e7099e23dc1dd8a08896f1bbc2da86b08953135440f436f86de269a0aec15d0d4d0dbe31f851b0a1e07e42858495096e005c27984a906d60dbc22c8273134113ce3d8863f0a36142c24a81f90a1e13cc139852f925a136c4be44f38976125428d827508db03041d4437188da0dc427b44d1869225741a844c98d421e1c32444c385e20b4206cc6f101b218ea25ec04913650b2602480110592028c1a844a5845a19d21a1c47d133105660248047094902761a8815901390c6e18d8463105a05d439d431b859a243418d8342897327841c3441b85ce0d220b9c26f033a010206fc3af091e115c20d80df02e512ce16c835089530d2c18980c710850e1e1a58843062508ce1658386840f08bc2ba853f1222081c222823288b7002c0068560822f0d1408b44598e4a00342b8442784e21432210c26d05fe010a06fc421072a037a20dc0370072106a210c48f0a15009e1dd82cd004d073601a81cc8837106c01d441f84de273c00680090b6d106e163845a88170db427d84f7048a092c17282db07cf274c18943df8a8613ea1eac30f061a0f4e42384c48797056c0e743bd814201121d0c2cd00850cd604c859906690e1e2e08050821304244b442d589920b5421f433b897e0cec235437b8322088a0c3c36d0efe116427b846b0f7202bc0c34365801a) (q (ReplayFast.packedGroup 6 0xe3406f839701ba09e409f8251003e06342848275030e06440c583af099e176421e8443021a09341a38063017d061e0c68509072e09d40c8813f071a09e427385d303da10fc2228303061a0c441a9806d100a0d9c2d185a70ab214d4482848a827f246c06fc18d1342076c49a80df075609ac45c817e81bf06344d0893501be09e409f850f11720b2209fc459126a09cc09f850b000a1274272800903ba23944a0413f84e609641ca838d0a12255c498800906ca0cc4006857913821834429801503f615ac2f28207075e116a06fc91d031a1ddc1c6839703f2037c054813f08360c7c1b240df831a123c28682590eee0e341cb81f9030e108c06f819304e213cc25483fd12620d94198845b129a07dc30880fb0e7215b20c9c18d0eee0e3406f848f0a1a07e40c9819103160b5422e896906060c321b3c911118a198a181c867079e110a0c6c18d072a143c181826b13410c0e0c68395050906360c689a1055a143c164c39703e10ab613981f083c30e5c29741938e9614341cb8274831b063421089a0831b06342868271134106361b384cf008e11ec0cc8879031a064c15682c90a1e179c4d081b307c61d740f4804304a207b40ff834303c205044e684710606045448889bd045e06142d18927079625a42c0806d078e0a4c1894141853a2632086c417021a05040de4367808e066443c82ad099a238c4d042c986da102c27d800311d20c4a156c2ad10ae2682156c789099a26842a7805f09c6091c1884299872a1d9a133c60d06ca0c8c4be424388e2005a10bc2af065d02d629080b483c31a84324869f0d46266433141d98b560a3419741a7882225d20b3c2cd128103a624d844281930d441a480b10591030e055805701860e5c137809f0756267444e8515033a03240dc8223045217540748243122e16da064c09f04de0e5c02382ed035a0d2c2ea80c902cd030e02b80ab0186103428d80a903f212444b5418f8026002c15784a30f21058e136896c818b09b406240c381861ec2097c53b0969048e25082ad07d1030e02b80ab079a14741c6889d0a161d9c0ec826d08f6273c0978931001a00242cb80150892030c208840906620a6420d87d904760532061c31b00af02ac06181a7076e0ee41da8057013e033c25b405783c2063c0b18373015610340d383b507720edc26680c3073e181c30182f305d20bdc050836f07de0bb4064812300ae21bc1a684c6831f078405581a7076a0ee426680c3042e02840c7421787720edc4cd84d90b410786055823502c7058c3d8418f8c0e09f417641638156069c0b183e508220eb41da83b7099a030c1c587d503c20284004818f06f507861dc83b711a5063e050800912b6063c13385c706d2223410b418f8a420d9c12487471205058e061818f0e5a02ac0d383b507720edc26680c302c6012c17b804501420bb40f0827c831f02ac0d383b507720edc061838b055e058e0b187650b720fba0b1c16312d60fbc021818f06d1058e0b1819306d2010a25bc047008206ec17644b38aca16ba1f8c2f305ee0fa21e2c18f03260fc21b0c4f1089e270a176c4b70451068e0c7819307d5030e05587b1046a02ac0d383b5075a1ec40ec89cd07720edc06184b3110e010c02080150b6216842b084a706c225ac0d183f3082216443c3833081871ec40ec80ab034e0ed41d689cd07720edc024804b008a02840ce858306a209f41a982b905e20bb40f083f308220f944ad83c50bd2161c27680c28bd30f1441e85e90c2e223a2c3c5a50b2627342c343c5878a158e36f84d70e450f162b1883d139a1cbc2d185810789158e125861f0ac61c0a30fc9cd09ae1c7433c88b50cbd092e12586da8b5f16bc36443c5878a1ffa30bc4d71065161e30b84d70b0d185e38e865f0fb21c12309c15b08ba10f2304c6b508fe1aca2f4c8310e0912ce05084b30b0517563fd834a8b8f00dc3fc41e187de078427444b389661e622dcc199094d16de043803101a100b6015802d07d916be23f86c68b5b20e437c432f87da21e41f442b388220abc159832e8b570bc417683e885eb0fac17a83ec865f0abc01583ec81571ec44d3838d065e147444e838d0a1609bc2d482f105d602aa2d4c26f04da05fc26f897c86071c34381871b0cee0c0c32e45438972150a10bc17705a2085a1b4c1bb0ed9085e10b834e815702ac1b4896e8b0f1b6433486d50b0e1b7a0afc68102be19fa2c4c4130ead095e0d985e3004a0ec40508257120507c64be81f1083515ee0d6877484af0b4444682568a571a0433e83270c5100961d981b30bc60ec4012899283030f740c083d888d707bc23242e1808e012419d4257806e095a0ecc52106ce1e0c0ec824905c20e8a1e5c9cd07961bfa01fc5cd0bfa188401f43b38766242a1bdc37b044d0dce28f81d90a560dcc235432b8372213a18bc31706561fca086c417040204322bbc7590eca1d721a1c3430e12195c20286b082cf059c112456786a2251c1a545638e2a19dc38d89970cb9084610886748a87060c12b4029805200ac0f3446590ba13c209fc0a90a3607e41d5897c81b3036409f43cb8df6195438186fd07f6284a19ac1ad048a0cd41e587ef0056010c020802912250cd639e891f08ca0cd225cc037006a11da0bfc82f001a1adc309817f0f6912de4468166896308dc2bb441f83fe16521d5c39704de) (ReplayFast.packedGroup 6 0x7400a8029000a000c01282c9127a004400983b7099e04a410081bc804b00740158867000a0e541cb89e9004a279a015c0050ec600744338015000a000c01580c5127a0edc09181548057005400e8003000a11344338395072e27a401289030055000e2708017000611c2015c4e3065e140c1db802b07dd00961b5836d11fe11c400b832e803b00143b1830d06d60c442f6801d002a00a4002802501b201344c688470022159a026c1cb00f2133c4d583b7065900961868353047a00740998015005200141ca8397004a104410084e3131a140c0088009055e04841f7402581be27343bc8024803b001400e851b03f2103424883ab017d007609980ad061a25a40b5831100da0d4c11e89cd002a07b4014800501da08044c68847033a0d4412c82b9100a0b540808109009e01341ff801c809b0134336404f809a19ba00ec3010ae2120c10287b303ba240418385a50ad6007414b858b009e10a40a480e1029e073c2aa822b0a82035c1404109809a19ca080c04d0cc903b62268203023601e41db889e815b0054014830d068a25a41888005026602b4208820109c6263428381bb022d02b610181cb04820dec05640bf8f8225aa00ac00510b6005400280c909ce13a428a8242802b00140648015017e0eb4204818107b213944b48515062611dc16d89d281b70a342fd40bf800a032405f40d989420c62064c51b100d02fe00285c3002a22fc0148779047a0c344e6835301be00964028719027e16942d385930a6a00940d0852d0cfa2494349409d876e133a00ac00510b6027400a40ad872e0e54133409d89ce0c342838117037606b44c6405f89221d2a00ac8bf000a21b42e1823d061a0d4c1b5805f023623cc2eb83b7077203cc00a858f0b620c1c2b0405f862201b41868353047a2734014898d033a096402f82d50e35017e02f86f70cba1c5438186410cee21a44d1879c80bf17dc40e804d846e081a014c005011600a41da84970e7e215c2f185df059a1dec2e08935084225a428a847907cd00a6002808b005207f402683ad0812215c0a0802c809b00a4002804d10ce017c04e839513d202b41b589e6815b0a8c47f81970946212204ec867059224f41db80c9131e133c28781df09c20fb202fc867000a022c0ed85e3076e23fc49e836b072a0e5c481804302fd01360fe81ff009a00140458115047a0c34188898d06d6211c0db805f013a0e541cb800904e2049a04ec0110ace06a4025874b02d2036c2388414809b07f413581b3047a0c344c68117033900a6002808b003e00a41d684090f5a215c01684e5053a044408f810a805300140268029061621b42748825048500a6002804d00510216138896c805300142748311005202141ca83970bce15dc4c6408b836a26aa014c00509d217b41888085131a06ac26889ab005102160db885700be0f940f3404d84d6178c0d983b903ca25ec46082ec804b23243294005817e145428e88051342076c05f851d004a21440028599075e133c42b814111b21722002c9a1004a214405f8515010a146c28e800503da07fc0fe8343022a09440458395072e140c2e989e706a625a41b585d9099a0eec47f804d06220024036805f0202111440e8927118a1a6c0788648811702fc28a89a103fa21440ff81150a360d0c0f68085030e02b4149893d10ce004423c890d06a2059c23d83530116046404e89010cdd02760b58423046e13c42d1859d0b02156429b81c1128a21044fd820b04ba05240708151013a154c2228547116a0fd407f40ad830e02fc28a89a1010a094428d8311131a211c42b8351086610bc21c8513030a09c406d4005804a268405f8515010a146c00284e8809b00542a585610ae615f402681fb0bc9001620e811f000902160ed826b03120cac45c8172804b268405f8515010a009405680d9035607f43d583b1005201e44fa81d3021e0f440e6825481b3268404280bf004a146c28e89bd046e051c0f681ff01da0c2c187835304a616942d385930a6a042406c4147846e1654274824701da07dc095c1f50c49042e150810b028e05f41f041098c3611241a181090dde1ac4180828482130c841c340ed861a0c441a9806d08c902b60da8742804b268405f851504d606cc01280a1033a1da41ca811704ae1314194402584d60092042c0bf0a3a146c4d0851501da26f408481ff023e02b44bc826b03660d7c0ac808503c902b605f89a10a3a145428d80ed137a04240ff80ad023f0e541cb8507130e047c0f481e3036e179a084c9cd03c21cbc1a185a30b4a222c2c9865b0ca6192c32b87c90cb103b64d081ab03fa133c3c4833101da00ac147812b023e0a2c0e6819709a204241a44197872a0e5c006412b8256065c45b88f70bce144a198c1fd03561d6441181e285ab1a2c33a82cb846e11aa164c28712790a163848343096a195a13cc44913bd09d6191862c84671b6c18f86b4840f217446241e193860f2a0eec57f0aea21ec1a987b283270e5424e82cb04660d441dd83bc82e705cc0bf41918c5a0c8c354418d8c721b5c19386b0831710044804187842a25a4426413f8da6137c341410d863e18b206fc68b09be1b6a05fc18d01be043405f893503fe1394002839503c104360c6832b03120eac086850b093a2562086c395071a099a05fc285031a0e541cb80bf0a1a037624f81f0817f))) (q (q (ReplayFast.packedGroup 6 0x36e433847911b610ea06bc4fb0702209a062c71d015f135c36d409d80062242039c003134d008e20881ff004501960f9862903ee198202bc0030b8607fc3ea404780061f52011c885028a05ec0114021804201940a9402b89ae04a2010c0210a4200aa010c0210022019405584f7008e10241d683710b3e0394057404781b20194055800300ae009406b84f709f6060c0cd89d301ce1f52010c065015601cc010800300ae0ac40328021008e02ac2048073013902be03280ab081202761a7884b069202bc1f8883b0a420312023c0d90042011c3e884fd015e0d3a039c3b70772231a023c02100ca02ac00180570f5e011c04e88c6808f019405580210006015c3d789aa805701943d84021804201944fb402181b20194055800305b60084208840908ea1f440c184fb0a42138408280650006015c03989db01d6061a010c02b01b60084072402b85e2129c261804700560762032c065047a0c2c412406580ca0db41ea40e38a1e1d9c076826f03e1013e20281a1088e013c3ce40c18e6203ec2d140a381460bac0714055818201520b9c56b10b104ae0b9812b0c4d05ce0fb81fb0c89015616f817300a9037627185bf09cd02d624e80dc815b009405a80ac82f30ddc06cc1950a3e06240c2840d134e03640bc85cb09b627ba0bcc741055a05e20cbc31f0d3106560c2840d0d62136c3544189830a10340c681890a3e11a409c81ea8327192c299864e815b13e43e680ac831f1aac19386328313061420c82030a3e139a08fc11f0251061e33386c10c9a1a5431785cf0b3621520c2c51f09c505fe312864d063a193a0bec4d70c9d01ae03588c682f3145c0b588bc82eb1434067850a82e70b7c01b80b7129102b627b882109f1021604280ad02d70e441c981f082d306ec463416780260ee440a4111875e0cac3ba811103760a74463415d803a0442025c049009505660d6822682af142c28687c3019e07c20aac2e30621053e26a86b0829b0534187883f00ef01dc463414d86ea134a0a3c64308fe18ea049c093069d05062d582ae825318c4354812786661af208fc53102b9043e36f81150c6219a432787a3116212c2083c0111319038e08f83a2816325a41f340a583e20e4449b407f8cb207fc34440418cfa137c3544039848a06b4020800f0022029403f8079022600e415183108097012c13e40a580fe010412280790d96043c3e7830e80cb0104008800f00ca145402b81070b06240c19483350f6d0106020807f93aa0192020c041123e01fc2cf807b115e0f5c18a407f80fe0104032891f0a3e029423a82e5061902964668466811f0c3418782e511e901fe020891f035a00e401a817908de023c11e88ff099d01060328515035a091427a8107119e01043e7817502ae074446381fd099e0edc4df40418082038c0ba88c700fe02c41d884ce80ff231c03f803b03a6044c17184e10609019612284fb00ca0294001810786da015a032c24509f213ec1738065035a003c058882700760e7403083a6816300d405d8112814b091427c84fb05ce01940d688cf02f21f3c01d80410176038c089408f835a091405288fa80cb06b412284f909f61d6c2cf846f0162075c083806481070574354406f889e1f9a02ec08f010601bc441805d0ab902d63e880b48243258c239411f816e015208cc3370d65011627f87d480430ee4010802b008a25aa08ac6d30dbe0d5c368410b8bda00ea084c88d1272088a07dc0fb0802113c438410187ee1bac37b83550d9903ae18b89dc81cb16ac16840df899a0a42062c39b00060e7a05ac2e70705028e17582f7075101a61d6840905ea01a2026c237034222b413f400b81d6133417a83eb093610ac425800a801b140c28280d080131a34001c63f009a0e3428e800301560a6407680c3079a00340728008801b0034026831b0c7d0036026863f00060e34055805f01be000c026863f01560f34061838d016a017c28e850b08f6003405183f30822102406289cd12220afc2d186590caa192c2c0814c818b031436440a38c7e000c05580c3009a0e3402f851d0a1611ec34a83cd0d3e1a8422484e30d420fcc2088409099208ec051400d809a18fc1c68003018602d434784df0dbd0026026838d001a002c00440ed8946142a072c3970f7d036624a842681af10443c240c585521b32020c1d7121d002600485671282002402082d0817f027c2b340ad8ece143c13983f881471a4c0a6869a80d30eb444b404f847614b2026c0030f61009627d802509ed010e2278674808300dc1618041014500b61d684ce80570edc1dc80428053136c3694003800618fa012c7d110ed00861db83b9008100761d6829d0766133c0dd802c802b1c4c380844b0e3d00162e7855b0f39000e002802900060ed424b801500420e541cb801d125627a41e28813060610f2010c497076a267406c8209055e203c1f483c9032a228200ec003002a001439f8497076a0e541cb85d9031e24ac18989d300c60e8200ac0050e7e125c1da832b031206ec0c985df032e0cea001c029000a005400183ad0812133c00e8021053a009406c856713d2085c03483ed008e0acc4904025872a0e5c10b402183020f744b481c901ca0c4c03181bc803b00141d684cf081211341be811b037600b414e818107ba0f640888969026e0c4c20784b90041000e00287630056) (ReplayFast.packedGroup 6 0x21ca012c47f00121c5411b8165000a11ec39789cb088a12bc2568813075a005415587a507b61824149813701e6196409a802f056d005e27f814708fe0462004c00508fe093c27f85ad0232051a002c0050c12002423f82768013005c00489df02f21bc2010c6e908fe1b9a00bc0050b5e217c23f8564800b00140208891000e065c0038972800b2244004851513b2001c0028017090a01a402e40178812202a002c00908f60f0439b85150e6a09ac31582590712001c010841d002e00b4012835313d6013c35a864b000a1992027c9eb009e0f0402a8447042218042e886230dd212942e785590119015602a84030ce901560028627066e001433640178a2a001c01087610159002600480031122005c23f86db002e11fc106401780aa1024004800308e21c5c03786f1002e12ca038c3330d6501be00486b30e22000c19b8146809f01cc3294009890a0024027847f00a7001c448404f800e271438b400980aa10244e6841107e6002438887150dfa1acc32c86e70de201bc180812e8013015420489cd08220fcc30d805300121bdc32986ed018219b2004c8c9001201c405883570dca013c335400983420024038c7030d72013c33b4009816200243cd405380aa10244e6841107e6120424180530dee1ab431a84110ca6068420486ed0dc617d42e2861d07e602141ae835b014201c41a0862b047206b4294872b014615b403d856e8147034c208865303f603b4141868304b2029448b40a18b46169403dc5810b2601ec1e1408583161ecc2d2859300f70ad425a405380a62322039c3370c49014e4e68805034201ec0fd83370bd61aac2de86af00de168c2d285a70b02164c29a8907096a21a42dd80d501e603e411580530f020984039407b8c6e18cc316806f060214ec06140698bf216d423e88a280ab015402e816500d201ec23e863a80f7059402e863900d301ec034870e80f709ec034c007066e17e202ec6b108fa1aca02ac1650c7a1c7435a8007066e1bca016c0eb01cd0056204880c801f0314003861a801703940164007802a147440d858900aa003c005807b000e0ebc25e89c90219015628e80151036063400a831b082e064c00a851d1036162426d86d90db601a402e80550cd101a631886a90dbe05e4093405d8892028202ac7611341005600a851d00aa124425184a1021a041202ac0150a3a0c6c02e850f0332015424984bb08da07c202ac51d002a015402480a280bb00540b584950a3a139c18d841d03fe268200ac51d00ba1d84295851d09ba063400a84df0d5218c436f81790666021200ac51d01c60174273820103da13740c68235079a18ac00a84df0c9e01a436d4071889e244202ec07100ba2682038c51d00e1038e286850b04da05aa038c50b084e05aa02ec3cd13ca1474090805d046a01c407d80e30ce61c54060871081f714640ba842703e1038e090851d09ce07b411a89e500ba0f344e680e30c5603ec00284030d6903ee071862b0a3a19d433b80fb03421f1448885110b4e096447c40718a3a048427381ed046a279402e80e30c560f3433086890d16176c347817902bd01761e6851d0636139c11a83f3082207b403f865b0c96193c071862b0c8a08b43128447000619442f0860f0b6601740bf81790cba24442d188a501fa160443880710786114407a82948243048418d841109be193a090c13103b614740ea40fb81f619da087c995034904360b58054810b021435e84df0cfd041628e896d02d6143a07dc51d10360c6c2088645079a084427381ed01c618ac0b5896d0cea09c4034866081c71474071816302d502c6357864b0162199200bc017026503c628d80e305d2055a00ac0fb01e217cc11a84eb002903c6082831f01e1008e01180fb064e03c200ac015064a03c2082c6ed08961bc207dc6d908961b52078c6b308961aba011c63b089618da00fc01f004503b613080d3050503ae0d5808b099e0edc03c40e98c0a01e2061c405096901ee03d800a816303c439740a587ca133a026c1f5009902861fd83208133026425b409b892e1e2a043c1b5010d01e603c88c6812b025446340998136231a04bc0a1118d018e03188c680c301844634087836e231a008c011010d020e0728774800f001c20f89a0810321844b883230219001e00389a680e7191c408867c801314ec2964007800e01cc004845f08ae0204041406780ce021a041c6db021e1b4a040c19704ea1ab2003c51d0016001c03dc93504e60292003c0730a3a001a039c463049a1dd40d581af00e601ec1bc814c80f7020c29887fc80e71dd40d781b1118e09343d8807b0e4d01a60d08120801f1474005826f04da0292005c51d0a1e143424f816a8013002c1d7806908c60264007800910ae2144463400b88be002c001845700e6149c40d40698f62002e005863e801f0b3414e80b08017118c0bb824d075e002c0078011012e0d2c506814d071e02ac20482168017118c0bb83af0016231c48682cd027a05340558409034603a2005c00b00d206bc3ba400b88c605dc23083af11ea21cc05584090016133a034c46302ee0d3c5068951085607c403480ab010221ca034c013024a01a2040c46302ee28340018081026627a440989a6813303ac04c80c28113022446340eb80060ce204cc24d0132118c4b4834f059a10c40728227133e1d7a072c1b902d1)) (q (ReplayFast.packedGroup 6 0x56c06f829b0076058401881f1043e084c266804505fe004c01681790e6a018c1cc806701a202cc1874031808a00b4295803105e6144c3eb4031809610c401080e5035a133402282ff002600b428080df053600c427580db00e6013428d850c809b0e6417c84c1097e138a018c92f0056036439a839900b1009618685ef05ce0b6421d4021808a0bfc2ff84cf0eea0084111804d004a0c3447f85c7008a0bfc26783b5009a17fc02582a5061e282403b8775061a23fc16e80210872004c0b081790e6a0e6401882f901a207c2026c0450042088c025815b017a00ec1718311009601140ad87cf004217fc026405187320342026c0e902110086025804505fe17fc0ad809500c200ec0aa804505fe17fc030830e802705840ad801300a225a40f882ef112a008410f85fe8097011417f804b009a13340a180e4809b17fc04b82288097011417f804b009a17fc0308228809b013426680e50e66110a026c04b008a2374026803b00ba060c11081710449017617f8771087a23c412484cd07760184084404b861e012c026c2e705b210fa025c045061e237401d804b002e258430984790621012e022803b099a0ed43f7830f00d20e12022c02d008a086c10e80c70bfe0cac04b8061012a01fc187806b009a119c1bf804b00b901ae022821d0656086c2ff8061005a031c03f830f012a025c035804b000e0e1416083a5087d01ae01680450436133c1da85a9137d011619580450bfe08641dd802d00d601ec221406b808a01ac144810680db2464188404581ca01ac0228019005a020c003826f009a24bc0368357027d01b649780070a560224036813f0596200a026c5150099020e0168017076a26fa03dc07f04de1f52035c1ad0bfe00b4195811b0af603a403580cb00f601fc041815b041e044a041c159087e0e94478407f816a22aa03dc43902b223c416c82d706250116001803d91220114016c03d005a00ac04040718aea1f9a019c7e709de08dc336402d8102224401680690fea047c11a81a7112210243b78111000a03140be807109ae00ca038c17d00e211244e24071916a2002016c02d134e08d4062402d805a069c4d3402d912201a41e0811f005a135c03840798de61bb433686f1132e194a000c2bd05760002031c04d09ea1dc40ad87ce806f00dc14f83131232211c0318222801f003c33440278026009c0728097045222540b081f080eb1c9c041400f801e05ca039c52501b901c633486d50182193a021c7e709e21e8c02189c280df001c3eb402b925e05e4003802b112101a600389a680bb0b3c21f405b889a0eb4204815c80ab136c377404989ae2242023c7870a72192a014c0290ddd00fe22781a11165007e045801e807b001c04040338d52101436d400984661014004402f823a059a012c079061d004e0178025002600cc1df80468067027c0128351051e178c023402f804a0b8416683bb109625a40ad877d03062262012c09f005e085400180e5004a2232017c03301ca033c0668117005e212a019c0e5013e012405f80cf0452026407784ce805f027c111888d058e040c01f803a804b09a43ea4021812e0d3a00cc18f0da1000601080190001008602a833e80370c7c0a740198be2177419385ea801f00642ba88910006001c007841300361bcc17d86e88037006c2ba8231003222442788353000e13ac0018101107e1fb43a883af005d003e00c8891000e000c2ab8575046213a43e581ed001e248c27887550fda111407988370ea1006e00c85570aea08c4275801b09c613a40f6892309e21d540e1844506a603cc03683db075a0ebc18780ab0042040422480070a4a1c7200dc0190aae15d4118841711220274003801b1286070a00dc4f109d604041a98828803300642ba872f088a14fc12f825b0292006c1e0802306c610341da848d08a610fc1468140803715d43978019095614fc12f816f0f460b4c02a8773014e155c00d81c50a82163422a8423004611143aa80f3080e0d8a00dc1bf025607dc0f78629083e18da00cc5750f4614fc12f8773014e1cbc169825b02de01542ab82310036006402d8541067e15342aa8549004a00f43988033038207dc027c4d70c6100ce070803301fd00f6364814b0c7900ce3d180a704be02bc0d2881902a215a401e84890aa2024419e82a6804b15d439787a305a614fc12f8773014e05bc02a82310aae096c00d8019006615142a0854d00b6111427f84eb037e0814184807503ee1d5407980e1009e04c42e780250fea269c1d7886a809f03fc22780c48037070c0e381f503ee006c070863d0a821cc402740558c2a1864193860a80a70f640c08476809f153407f404d809a148c06b404d87be13da01fc0bd0172024c166806a805f021c2674025912218ac2b180af04be135c334864f021e1b62010c6e706b21b1a00bc0e5099d0016040800500a500260c886ac800b121423f84ff028e001403885ae800b11fc00284e90012136403f400988fe002438a84ff000a05942748021107a005c09880c1009a080c41888e1075a178a010c00508fe00842744017800a11fc2748017004307f426c8688802f0d4c002847f002e1bc427481ed09fe051c00487150c4217342fe8487091220f401285a30b4e156429a802f00420d6c027835d007e1cac0cf826301ee01fa027c26501a6262a017c13307a6) (ReplayFast.packedGroup 5 0x31f8081000208d403440018002000c20f801280070004001800500d2007c0094005800e157c4db4003800e0122000c0071122135c0028007018a193c000862b0056001c448800f000500160038003002616143b74003890a000c000862b0056001c448825f045e135c327803f0da9000e003889102fa001c44881fb009d00060088005023e000c000805a800b00b42958005002e1f5a002c00900060004006802d000a01e4125831f00810026003803c800700b4295806f005a14ac3eb8001007224bc0018019002e21840068005046609e411980710b22232400480468003157c20884e3005a004c02b800b00360034016852b125e006401180330b4a162c2d1855900ca00f400b80050c3620740e284df0db21b5431884250ea608dc494823f110605b407a8000801700b42958411005e002c28d87d680170eb400d8411023e0034293800b003a048c00a80530b520b9c2a18036803700b400d85150fa9006e20884e2802f1034248805f0a3602a40ab80f1130a032426582f302760fba006c1390fbe003400b83b5002300b44d0400d801a01142ff83bb043e004422082890036237435f401b801a17fc10f83bb0022110414481ad00d9004600685ff043e0114016801111ba0b9c233852b00260e1426c809c802317fc0d6801112320c3a008c00d043e0114012400d80420114025800d085a08940c1834d061a0a6c17e400d808a008402585ff001a0044188829b006200ea008c0450042012c00685ff035a2462006c0450042012c2ff81ad07760cac0168011017202ec0598225004e13f403384370bda0a4c14e800d0027001c3ea400d925e00643ea809b001a0d5c02a811480230114010804b00220a2421b88dd0625004619580450042012c1dd84410026281c01a85ff035a17b4187807505260d4c3e78375016e00440068891073203440f88499136e006c03e400d925e006423d809b016a123c00684e307e6186c02180290b450046016801080870d8401940298b0200a402185a50b26202429e844f07ea04b2025c0e5086a005a018c4cd01ca0a243be4025806a237404740218096008407284cd02b6009421d8729058a042a012c04b0042087c10980e5099a011417f801302c200b401881f1009a0a1c01281790e6a018c2338399062602cc03380d0804b0084072804d050e0c3401080e5009a0a1c02584cd008a0bfc009815b06ea0092026c04b02c200c40f884310042087c07281ad099a011417f801302b600b428080df053600ec02680db00a20dd405b806701ba034428d839880a3019c06e8073061e146c0598050809b0084072804b0862)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h59 h61 h64 h76 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1416,Z2660,Z3971⟩,⟨(R Z471 u76 76),(R (R u32 Z1610 32) u64 64),Z2809,(R Z4067 u107 107)⟩,⟨Z872,Z2028,(R (R Z3235 u61 61) u64 64),Z4150⟩,⟨(R u70 Z1102 70),Z2374,Z3778,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1476 u125 125),(R Z2698 u100 100),Z4005⟩,⟨Z625,(R Z1741 u100 100),Z2849,Z4086⟩,⟨Z931,(R u44 Z2229 44),Z3302,Z4166⟩,⟨(R u32 Z1181 32),Z2464,Z3875,(R u32 Z1181 32)⟩⟩,⟨⟨(R u71 Z308 71),Z1512,(R Z2751 u125 125),(R Z4030 u76 76)⟩,⟨(R u71 Z720 71),Z1881,Z2899,Z4115⟩,⟨Z1000,(R (R Z2299 u41 41) u61 61),Z3378,Z1000⟩,⟨(R (R Z1291 u25 25) u58 58),Z2541,Z3918,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1540 32),Z2785,Z4048⟩,⟨(R u1 Z798 1),(R u70 Z1947 70),Z3096,(R Z4131 u107 107)⟩,⟨Z1045,Z2351,Z3591,Z1045⟩,⟨Z1353,(R Z2593 u122 122),Z3945,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1451 u25 25) u61 61),Z2675,Z3978⟩,⟨(R (R Z525 u76 76) u107 107),(R u65 Z1673 65),Z2815,Z4072⟩,⟨Z882,Z2117,Z3257,Z4154⟩,⟨(R u71 Z1142 71),Z2382,Z3803,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1480 u125 125),(R (R Z2725 u49 49) u61 61),(R Z4017 u76 76)⟩,⟨(R u6 Z653 6),(R Z1745 u100 100),Z2857,(R (R Z4103 u100 100) u107 107)⟩,⟨Z945,(R u44 Z2233 44),Z3317,Z945⟩,⟨(R Z1214 u96 96),(R Z2486 u108 108),Z3880,(R Z1214 u96 96)⟩⟩,⟨⟨(R u71 Z312 71),Z1517,Z2755,Z4034⟩,⟨(R u71 Z727 71),Z1889,Z2909,Z4119⟩,⟨Z1004,(R (R Z2323 u105 105) u125 125),Z3441,Z1004⟩,⟨Z1297,Z2568,Z3926,Z1297⟩⟩,⟨⟨(R u65 Z411 65),Z1572,Z2793,(R Z4053 u107 107)⟩,⟨(R u65 Z830 65),(R u71 Z1993 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4136⟩,⟨(R Z1056 u69 69),Z2359,Z3614,(R Z1056 u69 69)⟩,⟨(R Z1373 u123 123),(R Z2641 u123 123),Z3952,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1457,Z2682,Z3984⟩,⟨(R Z602 u5 5),(R Z1687 u105 105),Z2837,Z4076⟩,⟨Z892,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3261 u125 125),Z4158⟩,⟨(R u71 Z1150 71),Z2416,Z3827,(R u71 Z1150 71)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1488,Z2736,(R (R Z4022 u76 76) u107 107)⟩,⟨(R u70 Z668 70),(R (R Z1796 u100 100) u107 107),(R Z2880 u64 64),(R Z4107 u100 100)⟩,⟨Z951,(R u44 Z2237 44),Z3335,Z951⟩,⟨(R u121 Z1252 121),(R u121 Z2522 121),(R Z3904 u76 76),(R u121 Z1252 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1529 u96 96),Z2770,Z4039⟩,⟨Z735,(R Z1901 u69 69),(R u59 (R u57 Z3000 57) 59),(R Z4123 u107 107)⟩,⟨(R Z1027 u5 5),(R (R Z2328 u105 105) u125 125),Z3514,(R Z1027 u5 5)⟩,⟨(R Z1317 u122 122),Z2577,Z3931,(R Z1317 u122 122)⟩⟩,⟨⟨Z433,Z1578,Z2800,Z4057⟩,⟨Z840,(R u71 Z2000 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4142⟩,⟨(R u6 Z1071 6),Z2363,Z3619,(R u6 Z1071 6)⟩,⟨(R u32 Z1380 32),(R Z2646 u123 123),(R Z3959 u107 107),(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1465,Z2691,(R Z3995 u107 107)⟩,⟨Z616,Z1707,Z2844,Z4082⟩,⟨Z898,(R u44 Z2225 44),Z3293,Z4162⟩,⟨(R u71 Z1156 71),(R Z2429 u107 107),Z3861,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1496 32),Z2745,(R Z4026 u76 76)⟩,⟨(R u70 Z676 70),Z1852,Z2890,(R Z4111 u100 100)⟩,⟨Z981,(R u44 Z2243 44),Z3372,Z981⟩,⟨(R u121 Z1260 121),(R u121 Z2529 121),Z3910,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,Z2781,Z4043⟩,⟨(R u32 Z758 32),(R u70 Z1940 70),(R u59 (R u57 Z3012 57) 59),(R Z4127 u107 107)⟩,⟨Z1037,Z2335,Z3566,Z1037⟩,⟨(R Z1321 u122 122),(R Z2588 u122 122),Z3938,(R Z1321 u122 122)⟩⟩,⟨⟨Z457,(R Z1583 u96 96),Z2805,Z4062⟩,⟨Z858,Z2005,(R (R Z3206 u122 122) u125 125),Z4146⟩,⟨(R u70 Z1093 70),Z2368,Z3746,(R u70 Z1093 70)⟩,⟨Z1389,Z2653,Z3966,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1422 u76 76) u96 96),Z2663,Z3972⟩,⟨Z478,(R (R u32 Z1612 32) u64 64),Z2810,Z4069⟩,⟨Z873,(R Z2059 u100 100),Z3245,Z4151⟩,⟨(R u70 Z1103 70),Z2377,Z3780,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1477 u125 125),Z2700,Z4007⟩,⟨(R Z627 u69 69),(R Z1742 u100 100),Z2850,Z4088⟩,⟨Z933,(R u44 Z2230 44),Z3304,Z4167⟩,⟨Z1190,(R Z2482 u108 108),Z3876,Z1190⟩⟩,⟨⟨(R u71 Z309 71),Z1513,(R Z2752 u125 125),(R Z4031 u76 76)⟩,⟨(R u71 Z721 71),Z1883,Z2903,Z4116⟩,⟨Z1001,Z2304,Z3384,Z1001⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2562 u49 49) u58 58),(R Z3920 u107 107),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z402 65),(R u32 Z1541 32),Z2786,Z4049⟩,⟨(R u65 Z824 65),(R u70 Z1949 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4132⟩,⟨Z1048,Z2356,Z3593,Z1048⟩,⟨(R Z1370 u123 123),Z2594,Z3946,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1453 u25 25) u61 61),Z2677,(R Z3979 u76 76)⟩,⟨Z580,(R u65 Z1676 65),Z2817,Z4073⟩,⟨Z884,Z2161,(R (R Z3258 u123 123) u125 125),Z4155⟩,⟨(R u71 Z1144 71),Z2410,Z3806,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1481,Z2729,(R Z4018 u76 76)⟩,⟨(R u70 Z661 70),Z1746,Z2859,(R Z4104 u100 100)⟩,⟨Z947,(R u44 Z2234 44),Z3318,Z947⟩,⟨(R u121 Z1246 121),(R Z2487 u108 108),Z3881,(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 Z313 71),Z1525,Z2758,(R Z4036 u100 100)⟩,⟨(R u71 Z729 71),Z1892,Z2910,Z4120⟩,⟨Z1013,(R (R Z2325 u105 105) u125 125),Z3491,Z1013⟩,⟨Z1298,Z2570,Z3928,Z1298⟩⟩,⟨⟨(R Z417 u105 105),Z1573,Z2794,Z4054⟩,⟨(R u65 Z832 65),(R u71 Z1994 71),Z3158,Z4138⟩,⟨Z1057,Z2360,Z3615,Z1057⟩,⟨(R Z1374 u123 123),(R Z2642 u123 123),(R Z3955 u100 100),(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1459,Z2684,Z3986⟩,⟨Z610,Z1693,Z2840,(R Z4078 u100 100)⟩,⟨Z894,(R (R Z2168 u105 105) u122 122),(R (R Z3263 u123 123) u125 125),Z4159⟩,⟨(R u71 Z1152 71),Z2418,Z3829,(R u71 Z1152 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1490,Z2738,(R Z4023 u76 76)⟩,⟨(R u70 Z670 70),(R (R Z1797 u100 100) u107 107),(R Z2881 u64 64),(R Z4108 u100 100)⟩,⟨Z976,(R u44 Z2238 44),Z3337,Z976⟩,⟨(R u121 Z1255 121),(R u121 Z2523 121),Z3905,(R u121 Z1255 121)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1530 u96 96),Z2771,Z4040⟩,⟨(R u32 Z745 32),(R u6 Z1925 6),(R u59 (R u57 Z3002 57) 59),(R Z4124 u107 107)⟩,⟨Z1032,Z2329,Z3521,Z1032⟩,⟨(R Z1318 u122 122),Z2579,Z3932,(R Z1318 u122 122)⟩⟩,⟨⟨Z437,Z1579,Z2801,Z4058⟩,⟨Z845,(R u71 Z2002 71),(R (R Z3184 u58 58) u64 64),Z4143⟩,⟨(R u70 Z1086 70),Z2365,Z3620,(R u70 Z1086 70)⟩,⟨(R u32 Z1381 32),Z2647,(R Z3960 u107 107),(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1466,(R Z2694 u100 100),(R Z3996 u107 107)⟩,⟨Z618,Z1724,Z2845,Z4083⟩,⟨Z925,(R u44 Z2226 44),Z3295,Z4163⟩,⟨Z1158,(R Z2430 u107 107),Z3866,Z1158⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1497 32),(R Z2747 u125 125),(R Z4027 u76 76)⟩,⟨(R u70 Z677 70),Z1860,Z2891,(R Z4112 u100 100)⟩,⟨Z982,Z2276,Z3373,Z982⟩,⟨(R u121 Z1261 121),(R u121 Z2531 121),Z3912,(R u121 Z1261 121)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1535 32),Z2782,Z4044⟩,⟨(R (R Z786 u76 76) u96 96),(R u70 Z1941 70),(R u59 (R u57 Z3013 57) 59),(R Z4128 u107 107)⟩,⟨Z1039,Z2337,Z3568,Z1039⟩,⟨Z1322,(R Z2589 u122 122),Z3941,Z1322⟩⟩,⟨⟨Z466,(R Z1584 u96 96),Z2806,Z4063⟩,⟨Z860,Z2019,(R (R Z3207 u122 122) u125 125),Z4147⟩,⟨(R u70 Z1095 70),Z2369,Z3756,(R u70 Z1095 70)⟩,⟨(R u32 Z1392 32),Z2654,Z3968,(R u32 Z1392 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1428,Z2666,Z3974⟩,⟨(R (R Z522 u76 76) u107 107),(R (R u32 Z1613 32) u64 64),Z2811,Z4070⟩,⟨Z878,(R Z2060 u100 100),Z3246,Z4152⟩,⟨Z1105,Z2379,Z3783,Z1105⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1478 u125 125),(R (R Z2721 u49 49) u61 61),(R Z4015 u76 76)⟩,⟨(R Z628 u69 69),(R Z1743 u100 100),Z2855,Z4089⟩,⟨Z937,(R u44 Z2231 44),Z3307,Z937⟩,⟨Z1196,(R Z2484 u108 108),Z3877,Z1196⟩⟩,⟨⟨(R u71 Z310 71),Z1514,Z2753,Z4032⟩,⟨(R u71 Z723 71),Z1884,Z2906,Z4117⟩,⟨Z1002,Z2306,Z3408,Z1002⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2563 u49 49) u58 58),Z3923,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1544 32),Z2787,(R Z4051 u100 100)⟩,⟨(R u65 Z826 65),(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),Z4133⟩,⟨(R Z1051 u69 69),Z2357,Z3594,(R Z1051 u69 69)⟩,⟨(R Z1371 u123 123),Z2624,Z3948,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1455,Z2678,(R Z3980 u76 76)⟩,⟨Z590,(R u65 Z1679 65),Z2833,Z4074⟩,⟨Z886,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3259 u123 123) u125 125),Z4156⟩,⟨(R u71 Z1146 71),Z2411,Z3816,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1482 32),Z2730,(R (R Z4020 u76 76) u100 100)⟩,⟨(R u70 Z664 70),Z1784,Z2860,(R Z4105 u100 100)⟩,⟨Z949,(R u44 Z2235 44),Z3320,Z949⟩,⟨(R u121 Z1249 121),(R u121 Z2516 121),Z3896,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1526,Z2760,Z4037⟩,⟨(R u71 Z730 71),Z1895,(R u121 Z2943 121),Z4121⟩,⟨Z1022,(R Z2326 u125 125),Z3495,Z1022⟩,⟨Z1307,Z2571,Z3929,Z1307⟩⟩,⟨⟨Z421,Z1575,Z2796,Z4055⟩,⟨(R u65 Z834 65),(R u71 Z1997 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4140⟩,⟨(R u6 Z1063 6),Z2361,Z3616,(R u6 Z1063 6)⟩,⟨Z1375,(R Z2644 u123 123),(R Z3956 u100 100),Z1375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1460,Z2686,(R Z3991 u100 100)⟩,⟨Z612,Z1696,Z2841,Z4079⟩,⟨Z895,(R (R Z2169 u108 108) u122 122),Z3291,Z4160⟩,⟨(R u71 Z1153 71),Z2422,Z3830,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1492 32),Z2739,(R Z4024 u76 76)⟩,⟨(R u70 Z673 70),(R u44 Z1810 44),(R Z2885 u64 64),(R Z4109 u100 100)⟩,⟨Z977,(R u44 Z2240 44),Z3339,Z977⟩,⟨(R u121 Z1257 121),(R u121 Z2525 121),Z3906,(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1531 u96 96),Z2776,Z4041⟩,⟨(R u32 Z751 32),(R u70 Z1935 70),(R u59 (R u57 Z3010 57) 59),(R Z4125 u107 107)⟩,⟨Z1034,Z2330,Z3524,Z1034⟩,⟨(R Z1319 u122 122),Z2583,Z3934,(R Z1319 u122 122)⟩⟩,⟨⟨Z443,(R Z1581 u96 96),Z2802,Z4059⟩,⟨Z854,(R u71 Z2003 71),Z3198,Z4144⟩,⟨(R u70 Z1089 70),Z2366,Z3658,(R u70 Z1089 70)⟩,⟨(R u32 Z1386 32),Z2648,Z3963,(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1468,(R Z2696 u100 100),Z3999⟩,⟨Z619,Z1727,Z2846,Z4084⟩,⟨Z928,(R u44 Z2227 44),Z3296,Z4164⟩,⟨Z1163,(R Z2431 u107 107),Z3873,Z1163⟩⟩,⟨⟨(R u7 Z295 7),Z1499,(R Z2748 u125 125),(R Z4028 u76 76)⟩,⟨(R u70 Z679 70),Z1869,Z2892,(R Z4113 u107 107)⟩,⟨Z992,Z2280,Z3375,Z992⟩,⟨Z1263,(R u121 Z2532 121),(R Z3915 u100 100),Z1263⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u32 Z1536 32),Z2783,Z4046⟩,⟨(R (R Z790 u76 76) u96 96),(R u70 Z1944 70),(R u59 (R u57 Z3014 57) 59),(R Z4129 u107 107)⟩,⟨Z1041,Z2339,Z3569,Z1041⟩,⟨Z1349,(R Z2591 u122 122),(R Z3943 u76 76),Z1349⟩⟩,⟨⟨(R Z468 u76 76),(R Z1585 u96 96),Z2807,(R Z4065 u100 100)⟩,⟨Z863,Z2023,(R (R Z3209 u122 122) u125 125),Z4148⟩,⟨(R u70 Z1099 70),Z2371,Z3763,(R u70 Z1099 70)⟩,⟨Z1405,Z2657,Z3969,Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1450 u25 25) u61 61),Z2674,Z3976⟩,⟨(R (R Z524 u76 76) u107 107),(R u65 Z1670 65),Z2814,Z4071⟩,⟨Z880,(R Z2063 u100 100),Z3247,Z4153⟩,⟨(R u71 Z1139 71),Z2381,Z3801,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1479 u125 125),(R (R Z2722 u49 49) u61 61),(R Z4016 u76 76)⟩,⟨(R u6 Z642 6),Z1744,Z2856,(R Z4102 u100 100)⟩,⟨Z942,(R u44 Z2232 44),(R Z3314 u96 96),Z942⟩,⟨(R Z1210 u96 96),Z2485,Z3879,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 Z311 71),Z1516,Z2754,Z4033⟩,⟨(R u71 Z726 71),Z1886,Z2908,Z4118⟩,⟨Z1003,Z2317,Z3415,Z1003⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R Z2565 u49 49) u58 58),Z3924,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z408 65),Z1571,Z2788,Z4052⟩,⟨(R u65 Z828 65),(R u70 Z1951 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4135⟩,⟨(R Z1053 u69 69),Z2358,Z3596,(R Z1053 u69 69)⟩,⟨(R Z1372 u123 123),Z2627,Z3950,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1456,Z2680,Z3981⟩,⟨Z599,(R u65 Z1685 65),Z2834,Z4075⟩,⟨Z889,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3260 u123 123) u125 125),Z4157⟩,⟨(R u71 Z1148 71),Z2412,Z3823,(R u71 Z1148 71)⟩⟩,⟨⟨Z161,(R u32 Z1485 32),Z2732,(R Z4021 u76 76)⟩,⟨(R u70 Z667 70),(R (R Z1794 u100 100) u107 107),Z2862,(R Z4106 u100 100)⟩,⟨Z950,(R u44 Z2236 44),Z3333,Z950⟩,⟨(R u121 Z1251 121),(R u121 Z2519 121),Z3901,(R u121 Z1251 121)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1528 u96 96),Z2764,(R Z4038 u107 107)⟩,⟨(R u71 Z732 71),(R Z1900 u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4122⟩,⟨(R Z1025 u5 5),(R (R Z2327 u105 105) u125 125),Z3510,(R Z1025 u5 5)⟩,⟨Z1312,Z2573,Z3930,Z1312⟩⟩,⟨⟨Z424,Z1576,Z2797,Z4056⟩,⟨(R u65 Z837 65),(R u71 Z1999 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4141⟩,⟨(R u6 Z1067 6),Z2362,Z3617,(R u6 Z1067 6)⟩,⟨(R u32 Z1376 32),(R Z2645 u123 123),Z3958,(R u32 Z1376 32)⟩⟩⟩,⟨⟨⟨Z35,Z1462,Z2688,(R Z3992 u100 100)⟩,⟨Z613,Z1705,Z2843,(R Z4080 u107 107)⟩,⟨Z896,(R u44 Z2224 44),Z3292,Z4161⟩,⟨(R u71 Z1155 71),Z2424,Z3854,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1494 32),Z2742,(R Z4025 u76 76)⟩,⟨(R u70 Z674 70),Z1822,Z2886,(R Z4110 u100 100)⟩,⟨Z979,(R u44 Z2241 44),Z3341,Z979⟩,⟨(R u121 Z1258 121),(R u121 Z2528 121),Z3908,(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1533 u96 96),Z2780,Z4042⟩,⟨(R u32 Z755 32),(R u70 Z1938 70),(R u59 (R u57 Z3011 57) 59),(R Z4126 u107 107)⟩,⟨Z1035,Z2332,Z3564,Z1035⟩,⟨(R Z1320 u122 122),Z2586,Z3936,(R Z1320 u122 122)⟩⟩,⟨⟨Z454,(R Z1582 u96 96),Z2803,Z4061⟩,⟨Z856,(R u71 Z2004 71),(R (R Z3205 u122 122) u125 125),Z4145⟩,⟨(R u70 Z1091 70),Z2367,Z3737,(R u70 Z1091 70)⟩,⟨(R u32 Z1387 32),Z2651,Z3964,(R u32 Z1387 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1471,(R Z2697 u100 100),Z4000⟩,⟨Z622,Z1736,Z2847,Z4085⟩,⟨Z929,(R u44 Z2228 44),Z3301,Z4165⟩,⟨(R u32 Z1178 32),(R Z2433 u107 107),Z3874,(R u32 Z1178 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1500,(R Z2750 u125 125),(R Z4029 u76 76)⟩,⟨Z682,Z1880,Z2897,Z4114⟩,⟨Z998,(R (R Z2297 u41 41) u61 61),Z3376,Z998⟩,⟨Z1269,Z2537,(R Z3916 u100 100),Z1269⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1538 32),Z2784,Z4047⟩,⟨(R (R Z791 u76 76) u96 96),(R u70 Z1946 70),(R u59 (R u57 Z3015 57) 59),(R Z4130 u107 107)⟩,⟨Z1043,Z2341,Z3589,Z1043⟩,⟨Z1350,(R Z2592 u122 122),(R Z3944 u76 76),Z1350⟩⟩,⟨⟨(R Z469 u76 76),(R (R u32 Z1609 32) u64 64),Z2808,Z4066⟩,⟨Z868,Z2025,Z3211,Z4149⟩,⟨(R u70 Z1100 70),Z2372,Z3776,(R u70 Z1100 70)⟩,⟨Z1410,Z2659,Z3970,Z1410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
