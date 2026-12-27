import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2320918 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 1794139) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703129) (lf 123710025195727) (lf 3383707)) (node (lf 53330676293661) (lf 140200686117039) (lf 1630370142700273771) (lf 3408193)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 1080995317913600174) (lf 3506553))) (node (node (node (lf 1695903) (lf 136351925076026) (lf 1695903) (lf 1695903)) (lf 1499299) (lf 53332555817037) (lf 14093884496544902529118)) (node (lf 120407194820755) (lf 11584834534455803985946) (lf 12986944728738600517664) (lf 3277077)) (node (lf 1008911880453062808) (lf 35738222010401) (lf 59930565189709) (lf 3539287)) (node (lf 3020251173) (lf 184724396580940) (lf 141303419347177) (lf 3506559))) (node (node (node (lf 99516071190675) (lf 1736788) (lf 99516071190675) (lf 99516071190675)) (lf 11437512784544570728470) (lf 105181121531399715726917660) (lf 141304359002353)) (node (lf 10537361557) (lf 35738221977645) (lf 1603340847951945764) (lf 3375401)) (node (lf 125906229436579) (lf 1153027620231053472) (lf 139104127639781) (lf 3375461)) (node (lf 3288719403) (lf 119311307415701) (lf 991351) (lf 139648178307096))) (node (node (node (lf 1252030385236410391) (lf 128657893703776) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 66524816023605) (lf 139103053717661) (lf 141303956250817)) (node (lf 6375858207) (lf 69823350956079) (lf 66528037642281) (lf 3522869)) (node (lf 95668787273890) (lf 118761216049288) (lf 9298226494919463764140) (lf 3457393)) (node (lf 12819226791) (lf 66526963769429) (lf 140754200363192) (lf 102266661453876)))) (node (node (node (node (lf 11342651529) (lf 131953610063926) (lf 11342651529) (lf 11342651529)) (lf 106114751766697) (lf 1558312547588464666) (lf 14020088513050138345532)) (node (node (lf 7969822190145161576596) (lf 136355548954736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 140202833862815) (lf 3244301)) (node (lf 106113677910173) (lf 140200551866543) (lf 131407411765419) (lf 3178833)) (node (lf 96218878664867) (lf 15906480325) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 68725718605909) (lf 14093884494345342271550)) (node (lf 981871590655615122) (lf 12819325099) (lf 123710025113761) (lf 3490073)) (node (lf 1368227) (lf 11806208974138999439392) (lf 68727060930661) (lf 3440987)) (node (lf 7315267629) (lf 16174948559) (lf 132507057660081) (lf 100065759117336))) (node (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 123709890977949) (lf 141304358969569)) (node (lf 14832345237) (lf 68723839311901) (lf 130307766132933) (lf 3162411)) (node (lf 810742502202319010) (lf 15369609413) (lf 139104127639725) (lf 3506533)) (node (lf 4228243499) (lf 120960776315028) (lf 974903) (lf 105564391079976))) (node (node (node (lf 100066162565266) (lf 139653010145376) (lf 100066162565266) (lf 100066162565266)) (lf 35737953443865) (lf 9298167940976408625308) (lf 9482770506747171700928)) (node (lf 14966595743) (lf 69823216705583) (lf 132506789388457) (lf 3506487)) (node (lf 31339370061861) (lf 1044953874766004360) (lf 62129856929839) (lf 3359091)) (node (lf 1450033) (lf 12691900407449987481624) (lf 8523849851) (lf 123157382692916)))) (node (node (node (node (lf 147339658756124) (lf 105565599039546) (lf 147339658756124) (lf 147339658756124)) (lf 864788446912544936) (lf 122610245001371) (lf 17181941996)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 1008928926708908190) (lf 3162383)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 129758144315562) (lf 3391829)) (node (lf 129205167038635) (lf 14966989007) (lf 13577312605488242360368) (lf 3473789))) (node (node (node (lf 1269907) (lf 128655746220096) (lf 1269907) (lf 1269907)) (lf 1387141674337476628) (lf 53332555767885) (lf 141304358756543)) (node (lf 6241361947) (lf 35738222026797) (lf 9445746397716005191888) (lf 3244315)) (node (lf 55528894308389) (lf 106115691323553) (lf 68727060930605) (lf 3342685)) (node (lf 11879686315) (lf 16175079633) (lf 9445818464107210014896) (lf 119856968712216))) (node (node (node (lf 810733705035423890) (lf 1785946) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737953558569) (lf 139103053766861) (lf 141304358772929)) (node (lf 2214846487) (lf 1564735) (lf 129757943210148) (lf 3309867)) (node (lf 1368103) (lf 14564335813) (lf 139104396091597) (lf 3457387)) (node (lf 7449600047) (lf 1540295950055702550) (lf 1693419988264353848) (lf 125355600674856))) (node (node (node (lf 18143619751945) (lf 136354743648356) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297269) (lf 53332690034719) (lf 9482761497348356702400)) (node (lf 12819095703) (lf 96111964126363120197550110) (lf 16712081641) (lf 3440955)) (node (lf 89464347826477860678582280) (lf 128656686547147) (lf 1648386740300103726) (lf 3506547)) (node (lf 62125695672361) (lf 16711885013) (lf 8523833451) (lf 131953475846196)))) (node (node (node (node (lf 13691617436) (lf 125356808634426) (lf 13691617436) (lf 13691617436)) (lf 1532085) (lf 120960977551514) (lf 2089087)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 53332690051153) (lf 3293455)) (node (lf 864779649745649816) (lf 9371810785588483047582) (lf 68727060930667) (lf 3359063)) (node (lf 837765199746654370) (lf 16040845519) (lf 141303419363561) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (lf 12416622741) (lf 68725987057693) (lf 140754602934462)) (node (lf 4093878293) (lf 33539064504349) (lf 9445746397715736690848) (lf 3277089)) (node (lf 99517145063587) (lf 141300197695649) (lf 132507057873125) (lf 3440993)) (node (lf 15906250925) (lf 186923151458389) (lf 9445818463007429755056) (lf 128653061865496))) (node (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 123709890928797) (lf 141304224686305)) (node (lf 4228112411) (lf 69823350956091) (lf 1908841) (lf 3391797)) (node (lf 96218610196643) (lf 15637979273) (lf 9298240007368016167116) (lf 3342703)) (node (lf 16040468655) (lf 5973385241) (lf 141303956185273) (lf 136350717116456))) (node (node (node (lf 88520954912905) (lf 1966192) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 8523604059) (lf 3449251)) (node (lf 1318945) (lf 140200686117051) (lf 1117024664621449384) (lf 3309885)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 140203907735759) (lf 3408249)) (node (lf 11216124826914795126824) (lf 15101272217) (lf 8255266875) (lf 102266795671606))))) (node (node (node (node (node (lf 1327250) (lf 125356540198966) (lf 1327250) (lf 1327250)) (lf 106114751783081) (lf 52233044189211) (lf 1711436586065690716)) (node (node (lf 119309428072601) (lf 136355146301546) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184565) (lf 140202833862875) (lf 3227913)) (node (lf 53330676293657) (lf 140200686117023) (lf 13355992209000642732074) (lf 3440961)) (node (lf 1400875) (lf 14832771277) (lf 1144046262788145326) (lf 3539321))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 1499283) (lf 68725987057755) (lf 14093884496544902529086)) (node (lf 120409073901723) (lf 11585104751533025091626) (lf 12986944728738332016672) (lf 3227927)) (node (lf 11208532131) (lf 11806208975238779568176) (lf 59930565189677) (lf 3227993)) (node (lf 7315234859) (lf 184725470322764) (lf 132507057856721) (lf 3539327))) (node (node (node (lf 117108257235091) (lf 128657088397396) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091735) (lf 123709890978005) (lf 141304359002337)) (node (lf 14832345243) (lf 35738221977629) (lf 1603340847951945764) (lf 3408169)) (node (lf 125905692598437) (lf 9445602264933327044768) (lf 130307900350669) (lf 3391845)) (node (lf 3288719399) (lf 121510330671253) (lf 8121147447) (lf 98967321215016))) (node (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 31339638497305) (lf 9298167940976811344076) (lf 141303956119745)) (node (lf 10805829787) (lf 69823350956063) (lf 1621361844068098148) (lf 3359031)) (node (lf 100067236438178) (lf 127557309071496) (lf 9298240007367613317292) (lf 3482023)) (node (lf 16040452263) (lf 53332287332377) (lf 140754200232120) (lf 105565196386356)))) (node (node (node (node (lf 11275534473) (lf 136351656640566) (lf 11275534473) (lf 11275534473)) (lf 132503030833321) (lf 122610379350219) (lf 1711436585126035516)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 140202699612367) (lf 3260685)) (node (lf 106113677910169) (lf 140200551866527) (lf 130857723322570) (lf 3211601)) (node (lf 102816082665643) (lf 15906611405) (lf 13577312605488510992464) (lf 3391869))) (node (node (node (lf 1220755) (lf 123158187999296) (lf 1220755) (lf 1220755)) (lf 33538930286613) (lf 51133398294557) (lf 115457101795695841518534718)) (node (lf 1286173) (lf 12819325083) (lf 141302345490593) (lf 3522841)) (node (lf 1400995) (lf 106115691389105) (lf 62129722662989) (lf 3490139)) (node (lf 4094009381) (lf 132506252353743) (lf 141303419314385) (lf 102264782405656))) (node (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813353) (lf 121510733455565) (lf 141304358969537)) (node (lf 990879889489084564) (lf 68723570810925) (lf 130307766132901) (lf 3195179)) (node (lf 1026915284316102818) (lf 15369674949) (lf 139104396091621) (lf 3309929)) (node (lf 7449468971) (lf 118761551593620) (lf 2039929) (lf 116559507521576))) (node (node (node (lf 1253401) (lf 1867876) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 1826911) (lf 9482770506747171569856)) (node (lf 10671579287) (lf 69823216705567) (lf 16712016101) (lf 3522871)) (node (lf 57727649128485) (lf 129207314784459) (lf 69826572574767) (lf 3391859)) (node (lf 35737416622121) (lf 15101272277) (lf 8389615723) (lf 125356405981236)))) (node (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 1080961229026328744) (lf 122060556427466) (lf 17181941980)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 1144037465621479582) (lf 3211535)) (node (lf 123705863938201) (lf 9371810785588751548590) (lf 130857655943338) (lf 3424597)) (node (lf 129204361715875) (lf 16040730831) (lf 13577312604388730732592) (lf 3506557))) (node (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 68725987057749) (lf 140203773386943)) (node (lf 2214830101) (lf 35738222026781) (lf 8302034753247350751392) (lf 3277083)) (node (lf 55528894341157) (lf 141300197744817) (lf 68726792429645) (lf 3318163)) (node (lf 11611234469) (lf 1080987069898670284) (lf 8892402629997261095088) (lf 123155503644696))) (node (node (node (lf 954848893111279762) (lf 128657491050586) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558553) (lf 139103053766813) (lf 141304224751857)) (node (lf 4228128799) (lf 35738356244535) (lf 127558718357668) (lf 3178801)) (node (lf 30239724216359) (lf 15638077637) (lf 139104396091565) (lf 3309933)) (node (lf 11879702699) (lf 1777753) (lf 13872496543862660726840) (lf 1376296))) (node (node (node (lf 84628054252200188107210772) (lf 138553766936676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719529) (lf 8523620447) (lf 3219847)) (node (lf 14966579351) (lf 106115691405495) (lf 136905372803241) (lf 3506491)) (node (lf 89464347826477860678565896) (lf 6241787981) (lf 140203907735787) (lf 3539315)) (node (lf 62126769446957) (lf 14564368537) (lf 8523833435) (lf 136351522422836)))) (node (node (node (node (lf 385055) (lf 1523770) (lf 385055) (lf 385055)) (lf 1482915) (lf 122060489179290) (lf 69827243663455)) (node (lf 120407194837147) (lf 1531963) (lf 53332555800657) (lf 3326223)) (node (lf 1008894837821505688) (lf 9371806279240076607646) (lf 62129722712141) (lf 3408215)) (node (lf 1053937981860438178) (lf 1071978771065200842) (lf 132507192074449) (lf 3408255))) (node (node (node (lf 1243022086335823893) (lf 119860995244116) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 101167217803412) (lf 68725718556749) (lf 1153061708313116862)) (node (lf 6241361941) (lf 68723570860085) (lf 9445746396616225063072) (lf 3227941)) (node (lf 125905424130211) (lf 869299194036617376) (lf 139104396091627) (lf 3490145)) (node (lf 15906218149) (lf 1531274456747122708) (lf 1007735) (lf 131951596797976))) (node (node (node (lf 2080579607) (lf 139652607492186) (lf 2080579607) (lf 2080579607)) (lf 66524279136281) (lf 139103322218701) (lf 141304224686273)) (node (lf 6375596059) (lf 35738356211759) (lf 66528037642341) (lf 3424565)) (node (lf 100616656707747) (lf 15638143185) (lf 9298240007368016167084) (lf 3375473)) (node (lf 11745452199) (lf 8120967257) (lf 141303956054201) (lf 138549740404776))) (node (node (node (lf 101715631349909) (lf 2031736) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297257) (lf 6376087583) (lf 3482023)) (node (lf 53328528793625) (lf 106115691372719) (lf 1925227) (lf 3277119)) (node (lf 8560118009301034123428) (lf 13758980293) (lf 140203907735727) (lf 3424633)) (node (lf 11216124835161333678124) (lf 136904298930329) (lf 8255135803) (lf 105565330604086))))) (node (node (node (node (node (lf 17716936713) (lf 1490998) (lf 17716936713) (lf 17716936713)) (lf 132503030849705) (lf 1558312547588472923) (lf 1711436586065690684)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 123710025195679) (lf 3178765)) (node (lf 10625612834976808796184) (lf 105015911309471) (lf 1630370142566047786) (lf 3522881)) (node (lf 1342104577880981547) (lf 15906513101) (lf 1974385) (lf 3187075))) (node (node (node (lf 13825851550) (lf 139650460008506) (lf 13825851550) (lf 13825851550)) (lf 1532067) (lf 53332555816989) (lf 14093884496544902398014)) (node (lf 120409073868947) (lf 11585104751533025091610) (lf 12986944727638820388896) (lf 3277079)) (node (lf 11476967587) (lf 11806208975238779568160) (lf 68726792478797) (lf 3359067)) (node (lf 3288703013) (lf 14027448525) (lf 132507057856689) (lf 92369177608216))) (node (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 123709890977997) (lf 141304359002305)) (node (lf 10805813397) (lf 68723839311925) (lf 195720049893412) (lf 3424553)) (node (lf 125906229469349) (lf 1153027619828400288) (lf 130307900350637) (lf 3424613)) (node (lf 4228259887) (lf 120960776315076) (lf 1040503) (lf 100066832859176))) (node (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119913) (lf 8265136760400524181660) (lf 141303419248833)) (node (lf 10805829783) (lf 34638576148511) (lf 136905372803301) (lf 3408183)) (node (lf 1384489) (lf 127557845942408) (lf 1957999) (lf 3506545)) (node (lf 16040583343) (lf 66526426865689) (lf 136904768684216) (lf 116560312827956)))) (node (node (node (node (lf 630813) (lf 138550679928886) (lf 630813) (lf 630813)) (lf 132504104607917) (lf 122610379350171) (lf 141304224653533)) (node (node (lf 7969822190145161576584) (lf 139654083887216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 140202699612319) (lf 3293453)) (node (lf 123705863954585) (lf 140200551833775) (lf 130857723322538) (lf 3342673)) (node (lf 129204361732267) (lf 8707854109071898132676) (lf 13577312605488510992432) (lf 3416479))) (node (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 31339638464533) (lf 68725718605901) (lf 141304358887647)) (node (lf 2214830107) (lf 104466155389082) (lf 141302345474257) (lf 3162395)) (node (lf 1351717) (lf 106115691389089) (lf 62129722662957) (lf 3178845)) (node (lf 7315234853) (lf 15101206733) (lf 141303419314353) (lf 105563317338136))) (node (node (node (lf 117110136316053) (lf 123159932829786) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813337) (lf 139103053766869) (lf 141304358904033)) (node (lf 1302559) (lf 68723570810909) (lf 128108474179749) (lf 3244331)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 132507057823949) (lf 3359083)) (node (lf 4228243495) (lf 120960574849172) (lf 1693419988264484952) (lf 119858042454056))) (node (node (node (lf 18143619768341) (lf 128658162139236) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 6510338139) (lf 9482770506746634698944)) (node (lf 12819095707) (lf 69823216672815) (lf 136904835899561) (lf 3359035)) (node (lf 57728185999397) (lf 129207314800843) (lf 69826438324271) (lf 3424627)) (node (lf 62126769446959) (lf 136904298930389) (lf 8389615707) (lf 1474612)))) (node (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 1080969475564880044) (lf 122060556427418) (lf 140754468831452)) (node (lf 1270046982769180699) (lf 9150449853405433594024) (lf 1144037465621381278) (lf 3244303)) (node (lf 123708011454621) (lf 9371810785588751548574) (lf 1941613) (lf 3490133)) (node (lf 129205167055019) (lf 14966972619) (lf 132507192107241) (lf 3539325))) (node (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 53332555767837) (lf 140754603065566)) (node (lf 4093911069) (lf 68723839311931) (lf 9445746397716005191840) (lf 3178785)) (node (lf 1315106069726691365) (lf 141300197744801) (lf 68726792429613) (lf 3375457)) (node (lf 15906218155) (lf 1744981) (lf 9445818464107209818288) (lf 125354526933016))) (node (node (node (lf 954862087250813074) (lf 131956025983066) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 123709890928845) (lf 141304224751841)) (node (lf 6375612447) (lf 35738356244527) (lf 129757741613220) (lf 3309873)) (node (lf 161631296618535) (lf 14027366537) (lf 139104127590605) (lf 3285391)) (node (lf 11879702695) (lf 6510288981) (lf 1693419987324829752) (lf 128654135607336))) (node (node (node (lf 84628054252196339615170568) (lf 139653278580836) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719513) (lf 6510338079) (lf 3350935)) (node (lf 14966841503) (lf 106115691405487) (lf 16175145129) (lf 3522875)) (node (lf 128104447402149) (lf 7315529805) (lf 132507192090831) (lf 3252619)) (node (lf 62126769446953) (lf 136903762026649) (lf 8523833403) (lf 138550545711156)))) (node (node (node (node (lf 18119770142) (lf 128655343566906) (lf 18119770142) (lf 18119770142)) (lf 1482899) (lf 1810525) (lf 69827243663423)) (node (lf 120407060603027) (lf 34638710399019) (lf 53332555735073) (lf 3195157)) (node (lf 1008911880453079196) (lf 1581121) (lf 62129722712109) (lf 3424599)) (node (lf 1053944579064422562) (lf 1712209) (lf 132507192074417) (lf 3441023))) (node (node (node (lf 1243039678521868309) (lf 123159530176596) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1499191) (lf 68725718556701) (lf 140203706269886)) (node (lf 6241624093) (lf 68723570860077) (lf 59930430971941) (lf 3227943)) (node (lf 99517413499043) (lf 1153027620231119024) (lf 132507057873101) (lf 3514795)) (node (lf 1062946280693907620) (lf 186922882998292) (lf 24831279222) (lf 136349643374616))) (node (node (node (lf 3691192343) (lf 125359358771296) (lf 3691192343) (lf 3691192343)) (lf 35737953542185) (lf 139103322218653) (lf 141304224555201)) (node (lf 4228112407) (lf 35738356211743) (lf 62129454227497) (lf 3473717)) (node (lf 100617059377319) (lf 15638143113) (lf 8855504637150434525356) (lf 3408241)) (node (lf 12819226795) (lf 6510288921) (lf 136904835801273) (lf 139649252048936))) (node (node (node (lf 101715094446217) (lf 2064508) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 69825364451359) (lf 3514795)) (node (lf 53330676293663) (lf 106115691372703) (lf 67627415085163) (lf 3350935)) (node (lf 8560118005452542083208) (lf 14832738507) (lf 140203773485263) (lf 3449251)) (node (lf 97318524526761) (lf 16711884953) (lf 2072701) (lf 116560447045686))))) (node (node (node (node (node (lf 17717067785) (lf 128655075131446) (lf 17717067785) (lf 17717067785)) (lf 132504104607919) (lf 12765696389844770185242) (lf 1711436586065559612)) (node (node (lf 7969714099905612644488) (lf 139653681234026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 140202833862863) (lf 3195149)) (node (lf 10625756950164884652056) (lf 140200551866551) (lf 131407546245323) (lf 3547567)) (node (lf 1342130966160048171) (lf 14832738501) (lf 62129856946281) (lf 3219847))) (node (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 1532051) (lf 51133398294605) (lf 14093884496544365527102)) (node (lf 837756402579759250) (lf 11585104750433446215706) (lf 123710025179297) (lf 3375385)) (node (lf 1351843) (lf 11806208975238511067168) (lf 68726792478765) (lf 3391835)) (node (lf 4094042157) (lf 15101206735) (lf 141303419347121) (lf 98966247473176))) (node (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 139103322218715) (lf 141304358969585)) (node (lf 14832378013) (lf 68723839311917) (lf 195720318328868) (lf 3457321)) (node (lf 125906229502117) (lf 14295867589) (lf 139104127639757) (lf 3457381)) (node (lf 7449485359) (lf 990910679573102740) (lf 8523800631) (lf 102265856147496))) (node (node (node (lf 86871620378770) (lf 138553498501216) (lf 86871620378770) (lf 86871620378770)) (lf 66524279119897) (lf 9298167940976811344028) (lf 9482770506747171700960)) (node (lf 12819112095) (lf 69823216705591) (lf 16175145189) (lf 3424567)) (node (lf 26940786663461) (lf 127557846040712) (lf 69826572574827) (lf 3539313)) (node (lf 8781505959783715651750) (lf 66526963769369) (lf 1153058409375531192) (lf 119858847760436)))) (node (node (node (node (lf 630829) (lf 139650191573046) (lf 630829) (lf 630829)) (lf 132504104607913) (lf 121510733373595) (lf 140754468831452)) (node (node (lf 7969822190145161560200) (lf 138555109113976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 1144037465621479630) (lf 3326221)) (node (lf 123708011454623) (lf 140200551833759) (lf 1071986469458493610) (lf 3375445)) (node (lf 129204227498147) (lf 14027448523) (lf 13577312605488510795824) (lf 3441021))) (node (node (node (lf 1237139) (lf 1572928) (lf 1237139) (lf 1237139)) (lf 1387141674337476644) (lf 68725718605853) (lf 141304358887615)) (node (lf 1946378261) (lf 35738222026805) (lf 141302345441441) (lf 3195163)) (node (lf 29140078370853) (lf 141300197744825) (lf 68727060930637) (lf 3277149)) (node (lf 7315365933) (lf 16174948557) (lf 9445818464107210014928) (lf 116558433779736))) (node (node (node (lf 117110136348821) (lf 125358956118106) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 121510733455517) (lf 141304358904001)) (node (lf 2214846491) (lf 95509714830349899919622172) (lf 129757943210180) (lf 3260715)) (node (lf 1026919682631049378) (lf 125358554316997) (lf 132507057823917) (lf 3391851)) (node (lf 7449468967) (lf 990910679573102740) (lf 1693419988264484920) (lf 123156577386536))) (node (node (node (lf 18143619768329) (lf 131956697071716) (lf 18143619768329) (lf 18143619768329)) (lf 66524279021593) (lf 69825498701915) (lf 9482770504547611443392)) (node (lf 14966579355) (lf 69823216672799) (lf 15638241449) (lf 3391803)) (node (lf 89464347826477860678582308) (lf 119860593524939) (lf 1648379043718709294) (lf 3473779)) (node (lf 35737416605737) (lf 123709622493337) (lf 8389615675) (lf 128654940913716)))) (node (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 1499317) (lf 999920078253801626) (lf 16980476124)) (node (lf 1270064574955225115) (lf 9150449853405433594008) (lf 1843297) (lf 3260687)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 62129722712165) (lf 3539285)) (node (lf 129205167022243) (lf 16040714443) (lf 132507192107185) (lf 3359103))) (node (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608667668) (lf 68725987057741) (lf 140754603065534)) (node (lf 6241394717) (lf 33539064504365) (lf 9445746397716005126304) (lf 3211553)) (node (lf 95119098552483) (lf 106115288670369) (lf 110016382146554406048989228) (lf 3408225)) (node (lf 11879686309) (lf 51133264076821) (lf 9445818464106941382832) (lf 1245208))) (node (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 139103322218709) (lf 141304224751809)) (node (lf 2080595991) (lf 35738356244511) (lf 1062977070777794724) (lf 3375413)) (node (lf 161631833538599) (lf 15638143173) (lf 139104127590573) (lf 3309935)) (node (lf 12819243183) (lf 8120901717) (lf 141303956185305) (lf 131952670539816))) (node (node (node (lf 101715094462613) (lf 1917034) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184567) (lf 69825498701855) (lf 3416479)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 16712016041) (lf 3277117)) (node (lf 128105521225897) (lf 7315628109) (lf 132507192090799) (lf 3375481)) (node (lf 11215908654132681343016) (lf 16711950553) (lf 8255266907) (lf 139650057355316)))) (node (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 1532087) (lf 53332555817045) (lf 69826438225983)) (node (lf 120409073885339) (lf 34638710399003) (lf 12986944728738600517712) (lf 3227925)) (node (lf 1008911880453079192) (lf 35738356260913) (lf 68726792478821) (lf 3490135)) (node (lf 1417261) (lf 62128917192781) (lf 132507191877809) (lf 3473791))) (node (node (node (lf 86321931657363) (lf 125358553464916) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544570728486) (lf 105180088500219139439820828) (lf 141304359002361)) (node (lf 10805813403) (lf 68723570860061) (lf 195720318353509) (lf 3309863)) (node (lf 125905692565667) (lf 1153027620231119008) (lf 132507057873069) (lf 3539297)) (node (lf 1433647) (lf 121510599237829) (lf 8523817079) (lf 138548666662936))) (node (node (node (lf 3691241495) (lf 1835104) (lf 3691241495) (lf 3691241495)) (lf 35737953542169) (lf 139103053717709) (lf 141303956250849)) (node (lf 6375596055) (lf 69823350956087) (lf 66527500738601) (lf 3506485)) (node (lf 100617059360931) (lf 127557846040772) (lf 9298240007368015970476) (lf 3441009)) (node (lf 16040452267) (lf 8120901657) (lf 140754200363224) (lf 100067638165556))) (node (node (node (lf 119309428007061) (lf 2080894) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 8523603999) (lf 3547567)) (node (lf 53328528777241) (lf 140200686117047) (lf 61030211084331) (lf 3375425)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 140203773485231) (lf 3473785)) (node (lf 106114751783085) (lf 1117015867454554264) (lf 68727732019293) (lf 119858981978166))))))
set_option maxRecDepth 524288 in
private def p2320918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29be02e82530e320b7c37482408d2b1a5400e48bb91761732536c5dd068529ae2a58a1294d31de4533c78d0e4e1012532c5650b6925fe4bf84a094c719144db473b8e7a1cea530c5eb0a32180a52fc3db0ba1297628b84c094b714a425f4a5980ba01ca340c1030d021c6252bc5ef0576181a363c5ef0d8d286650c878894ab22d429488ba94a7267c3034a51933e1882527c4a10c0e29364a8873692fb0f9c4be4299852a013414c4a4b87c21732512c5f11449292628a84be946b0f8c51a4a47806e08ca522c2df132a290e11f8a418f3a1b9e3be86e6947f1e8451ec67d077128ee1f2803713ae174a50bc5f3142d28e61f2826d0ba11ba638f873d0dd128de38d878d0ed528c6478895e92fb09b408185d1094225f43bd47198b9228c2340c7190d021cd42504a3582061282519c8f307a11c4637d87768cef0eec38886770ef21742518c05d07a128be38785c900ba1a0438c83d0944f289c1184a2d83ea1632515c5650b6528a620e84b6944f1bec36b4a258ace18823cbc7970d021c3c1de49878a2e159c4c384c0942317c45084a238b82277e4ef85cc94430a1c2f049b19362130250fc90109812876223861294371c3c50cc681142f1c942024a1586e2106a509c6410c211c16320860e8db31b6433b89ec8cff19fc3824a118ace17144fe48b991721d12507c2d30481283632c860e8dc7145430b46a78dc61e643534a0b8bd6147c3024a098bf216f2503c51709b612fa502c10111b3236400e4a0381fa0b741934a01806a08c24ffc261055e08ba4fec4730c4127ee20f83b893f30dc420c49f78a2e12fa4fac5d313e71ddc3b4c6810ed216f2342c685002127c62e085d28e9b1d343bb49ef84ce257a4f4c26113d227524f6c77912bd27ae4e7860693d3254c4af48bb91761dea4f3c0370775279613385d093c7147c25f49e1806e0ef24efc7790cee1c441de49dd85a20d024edc51f0c0527661dc87110cee1de42e649d78f0219f41dd49d5858a181a4e9c037046127462f585190c06273e3c786798cf21c4c1dc49cd803a15bc34c87330ead272e1bd834e9393196c4e3c6130c2211842a849c5938a116c2aa860e938b256430849c38716006422e856093830e1c1a749bb8c22155c4dd49bf8c2226f62a989bb8c26239e22988e68e9b1a043a68500937315e41d485b6936f0bfc31c499387f212e21e7c04b08b20f3a370c6e11326173a4dac20f067926ce130895e936324042e649af8be626524d6c79d12d617324d5c34b079d26a61738980934f24f43bc49a58512178a4d1c2890bc12686301899f926a1e224cec5731219266e28a858e93331a043cb8980932f11cc4cac5c705be189238ec77d0e391bee3cc871885e3007417886970eaa1bea4a4c27f1291264e33f87828d3709fc107833a8ceb007433a869a930f261c310499188da101a4c7c0a508352636388878d0e6d262e13885e49313153400c46c58efa1b124c3c9350e8125c61a584ce8aa315444b8498591721b6a4c1c8b90e25260623985c50c4925fe49a873483c30784012497d8cf21ce2474c8e90f2d25ee13885e292f325d438049778506178a4bac78d0db125ce3c6874292e3154c00c46c191aa1b02354c73d0d5125be27885de92db1b8c3cc86fe92d719e43bd49698da61ab63c286ac92cf1dec3be8702927713dc49d49658b8617424b1c01d012e1a4c357c7870d5d25861f885e492bf17042e846c7856a181a33dc67b0d8d25762de86d70f321da24adc36d083525662ab801892af0a342f049558c0e254e3bc89518f1a1e2a4a7c9350dad253646a86d6929711bc3124949841e0d124a3c4430829251633f86e08cfb19f438a49438cae178a4a0c2330e2a24fe39e86de927b1e34388493b850e179236ec7470db924e613f814502f524de3bb89358f321e5a499c77b0efa1d7a498c4230c0d24be3ba86bc925b195c495c2770bc124a615186ed8d021bb2493c4e706960da2492c5410c21248e1f885de92431c743be879c923f0a0c33085e091ff23fc36c491d8cbe177a367c6b30eaa1b3a48dc2bb045d246632483fb0bc5245e3cb879d0d0219e436b86ff0dce08c4192806d0481245626984d10712153c00c4197832e144a281c5170a05244e2df86229223147c280490f8f321d32486c6470c69242e1bf84189213028c012418b83160ab2483c30b06120092482c0a50005240e2bc86410c6924063a188ff8f1a1de247ec7b3006e1fa247dc12d09a923e620e83b891ef029420a47478cf61d1a47ac05d048123ce474871891e31de4477c6770e220ee2476c48d11d7122c01248e98d021c3a473c4510031239611288e3844e000a470c37f0031237e1b5801891bb15fc46dc57d004923663498673802219cc34348d783c6009246ac7990dc5234e26d84c091a318fc31a48cf8ef2233633b8743097d232e112800291930dfc1b845478a92151c00c48c786da231624584129187171c1738622918314a445fc2c50c0922f6349801c9177180c45cc6790f1d22de13c808c916b136c2e748b38696134a458c5c10b9d22be02683ca915b22542e848ab84aa2012454c14509a5229e13087fa914b1fec451c26b0f8922861e98895113f0d2c1e2489d91361fec13087de9137093c12a87e2913321ec43584db10f1225e1ed885c912b22541eb83db1079225642383d510c9) (ReplayFast.packedGroup 6 0x2ec62e0884d109e1f3439384df0ef2292a5d7c5fb10a12eb63f48bab88da1f9a5d4c83d08da20ea5d3c5c1083e27625d2c6b502092e8e20f84a1003a1ae408280ad0166101c1dd87130e51253e16c877d129e1892534c4df083e29a45254ba18d5e22f25cfc6970f392e7620f8404973727cc2e84b99894210c446c4b97972e09ac13087c2972f1f2413287e2972b2e5412c82650fbd2e563e1824f0f891df6157877c972717d42f98814972317d455b4b5b96b611cc23c884c96b721a4236885a956f2adc5ad4b8f831a143a5c6c8650846215a5c5c39106cd2e2616982b506452e1e2e885cf112e137c5c2c3db0f9d2e0e43288890f7a2e06250849f01fe03ee07d8b7f873e23625bec35106ae16ca5bdcb7b0f8a09bc3d44b7b84b609643d24b79900e147c4014b7790d2108c42d4b7581d2046a5b9cb050a152dc601183950edf144c3b7819896df17bc2f5881c96db17042e64b6b8f562d643d44b6990c2108c4294b6796b62d965ac880496c70b6417387fa956f18945ac8ab696bb2d74443851f10e92d865ac8809144a201a5afc0ef014d2d7625f887496b720444ca87f8969b2d34440851f10dd2d662e382e70c49124e1cc8583003e1252247c4930042123a5abc5990b42142a5aac5ef0bd2209259ccb41167101a6079806896a71374270887096a308ec10d814a92c313644b04b4f969e1f1412987a4969f09a412887a8969b1464294886c96971f6441087f3138a21c25a1cb3b168614a442e8423109d2d2640187870fbd2d1e3d8805d0ffd2d061ed83df0f651cf659f873d1682180a5a2c3cb01920f123c2c44b0f092d0e59d8b418c0a0aec3f484230fcd2cfe2f685ef10292cf60268088967717bc52b86030a521faa59cc86507ba1ef259bc7e907b61fca4e2c2bb0bde14a43c389850c091e66285876f0ac51d5609287548f1b138445847878262246a3c2c40b089e1dbc00c473d8e7a20542f686028efb0974098822e8eeb0b4c12883228ee70fc43b8c4eb0bc91dbe28581b50a251dae081826906511d560d981488e7b205c21188148dfb19744e240118dfa004200ec75500391a2e3aa868a8e471dd439146bb8eea1aea351c7750d451a7e3ba869e8d071dd434146cb8f0e1b2a34ec7870d391b263c286c88d2f1df434b47278f1a1daa392c78d0e4d1bbe3c686ee8e0f1e6439246f58e0e1bd2355c7070d551cae39e872a8e3f1cf438f45bd8ee616f23b6c7710b791a5e3b685bc8d1f1dbc2de401d8d2e0072008c68f00211a2634480108d171a2c0084b3587160062599c5f90809261e2f88986922f093448b4a6f8b9229ba522c5c714892cc6456886494ff16fc53f4a3b84ce28ea597c65b137d22862e588a095eb171c57a4aad8b8e2ab2548c5c5152126a62fa89a8965b16fc2e74ae385222b8a4abc4ed12ad2b4e1488ad293670f6c4d9496584aa2592461c5f511852cae2f488be965317a448949118bd6244256cc1b315b12c9e32b8610964b0dec1b84b2389da1792590c3df0e312c7e1e9846d0e320ff43d74b1d8206097c1924b1b8012023258cc36d08252c5e1b68510962b11e43124b138a761842588c36d0a152c3e0888344961b0e641c885b6961724dc4af4b09912a17323b1c00906cd0e6e1b6839a8ea31d8c3a8478b8f16174257cc009011d1dee11786db8efa1b6a3a7c78d0e9d1a4e3c7877d0ef622b2343c5e915fa007434987870d0e2be4293852500212c1e2a1850b06f6133a3c5c78b0ef12c1629e853f00312c0e0da819a96030e742514aff81f2129257ec43915f70b343034af98c0a180c16682cb086e004257bc1d1039e08fa57ac2ef15e711dc3124035806a0b341184733817608c2346c0110e661a32578c5eb15df14643024aed884620ea575c5b1070a16da574c0e906852afe55f858a95cf28944cf8a6095cb17a430246bd8eea1af40aa4ae389ee2b861fe85e695bf13dc2f04add8052030402b4adb8d6a1a463c2869100392b66092814e95af002404246998e661a6400e4ad5873a0d9a569c00907fa0232568c5ed0846180a567c05d0f5d2b362e687790e871e343a184c49597248438c478b8f1a1e2c3024ac987fa179253fc46f14fd2b1e07180bf02352b1620e8a60958719941d885b6958311cc1e84abf8c0a25443ae4abd8692133a4c4c0590489156e2a789888ab3156400b855a957713745164ab99186188c55bc2d90ff52ad62e485c5101d2ace2e2887e95630054009855c862b11343094313862a007c1894aaf8f1e1ce421c8607016a1282556c2ef155711fc3124aa98b76174447f822e88bf118422f8018954f116c22e8018954b191c2ef4aa387aa0ee2550c81d056a20c254fc2d3047d1dae3b585bc953b04ec2684a9b8af60c2431b4a99840a15ec2db4a97861e18e251bc371082d28262e48a09146e1c6254ac3f110ad2a4e1eb89d88d4b007403086970eaa1a92013c08d011e009c03449db8bd6276a548c5e913f92a3e2f48602951b07d42c947138efa1c4a45cc8b909811d163be87449517192c2f14a8993aa0924543c78f0dce0902375c7070dd52a160168a14950717c43114a818062029a53fc5f30b9a29f649b862094e729cc3124a7b9432180a53cc9530b9d29de2b2862294eb299c3cd4a73926e173a50bc777127f1e6450b47618ec61d8238ac715127e08c2538c2d90c45)) (q (ReplayFast.packedGroup 6 0x1ac44c04bcb8ada2f2a60bc13109be1b86370822e982b04c4261494f80de253c43e46b18f4619fc3cd86ef0f3a1b6c16c82af0d61253e4a78987862a212a4a7c3150f9611cc4a749638396258a4a7c94f137620fa4a7c131129e209c597884509ba261c4218c138c26304622984c6981f0e545924c0998120a92606c44d18170fc41e44c098dea1e8a603c435086219ca602c26517e5250613180371282300a5f0c5e317c220ba601c3e313cd29ce16c826b14e529f653e85ce980303e41a04bff93fe05ac1914bfd84ca17425fdc4d3099e06ec0a44bf983ea0c8a5f9c2b717db04bc1174bd982ae05c25dbc1f50ed52e8e2ab861080df2edc5ad806f17b22fb4424885910ce1fd43ed8893083e0f545cf862516b20bac17482d9101a20dc5f9888f04ca17443bc8781127a1cec1dd803717452fce275892a97db2edc5f6889517e622443ee8bb30fed2fce3f68bb716b62fb444a8bf3124a214442f8bb7173e2edc310856510ee289443d88410fa621e4132841f0a9616bc2e8839d0f022fde39d849e97e71fb426c8bf717e62f0c4324bf789b22f0c42b4bf3973e136431282eb05d20b645f94bf5908628944224bf390f621042e6841f0f0228ec39d8ba297db2fb443f4bf187761da43874bed89d62d6c5db8bec97df2e7c3104bed973e18945ac82d9100a24ac4174beb924218825eccbd910f92fa64c08b1d17cf19fc3d14bd990fe2f6442f4be585b22f5a5f1c1f504ba0c8a5f0c28f0f6d2f7e14785e697b32d6c5db8bd88d6308c41528b1d064a02b40678097007a1a7c3584bdd85ce09025eccbd905b22eb25edc71910112f66393879b17b219e443b4bd9944a21e44e4882e970f13842b38a7e96cb0f6c5cd44218a3a19ca14fc3db10bd01be435848f053601bc1da8b5b176e10845b2885910ce1fd444787db11260f6c5c38131129e0a7a5e5c4c1117a14843394b65976e2d943e187f3166e137c5e1c9f30b992d965ad8bb716c92f0617582e911b12d963b4877716ca22445c387dc96cb1f4c393879b0c4a0b643b48777170e20d45b28a25139222225c3c265170d0a7e3bc87770f0225d439286fb126a1cec1e8829f0c492d9633c888288432d6c42884210fda0f4c5db885f07ba2f043ee87270f3618945b282d9163d2f0643f8bb7129e2c7c5cf8b65976e2d9258fc5e304ee09f43d64421976e108458f4bb9883a10125d8c3f50e5709f42f144218fda2edc21087dd0fb61c9c3cd862505b21f2433c87d5139228943eb4421976e1cac2108bbe975b2e7c4c04421876a1da43b687270e821b5c38f879b0c4a108239ac3f517b11cae09883b5176e1da43b687410e6a1b5c38f872b0efa0f4414f84050843224c3be8839026210742128421175a203c1258719045e08cc01e82b70d3e1a225d6c2770bc213645e184c0853f0374174801d0d221a8435c8bad080e1284049829e975b10942108685056e08d4117826300790a7e14f810504c608ba58fc8690f9e1fa44a7882b0e4e1e6c58f8b5910012c7e13b8a6987e2178a33cc61308c2131e2a3861080df01bc1688679098e206a50dc27d1771131e50d8ba914d22ebc2634a6990ba11b442744c7975a2f2c263846d17621f32263c867098e1f3a50dcbaf1436225453488710fa22ecc3f54a69912a29a43e587e51766211a534cb1f17821f0c3f98a690fcd2e765ce877897832f043e68bb310ad2c7e3e7886517661fa250dca1b163e20fc1ea885c963f0f4c5e587cb107a1f941ee87af0bc60a3c3b488270dae1df250dca1b107e21745ed884e9437286c3e5883d10761f943b4876d0dae1c7c3be882705fe1ff438c87af051e2c7c2f14a1b94361f343f38bb190b2131e09887690e821c3c26383b89437286c5d84bdb883e28f651e876c9763219c3e787e902621db4347872b0e8e1014263c41d0c1e14542634679976219e25cec725173919e65ad867897632d6c5db8bb117ae212a5d8cb5b17612f6614785e297632edc5d8885b17af2e7c3124bd5883e28fa5d8cb9f0c4a2f04434406f976218e40374bd38e0e2cca037cb5b00de19e640b8813104a205420f83d511de19e25e7cba1012919e6409881707aa171440a8b93083e1c6c39b879b07a21284312862101a2074400e86b3179a101c33c8728979b0344056809480df2d6c5db806f179e2f345e8c5c510952f365e685c507aa21a25e7c5c510b52f362e288691437107c50d83b8978f09f42f0406f976e2d6c03787f70fca1fa43f3841f07aa23bc3f287e907aa107c38d87370f360f44250862516b2016407c82d90fbe2f343f14bb78bea17ec42d406f90822d6c5db87d110ba21d4427872700dd1b0e17486a480df0f5420f86c30e361cdc3cd83d1094218945ac805901f2034417482d9100620b45d182770686098c03785e1048a07a426c815102e12ede5e38bb6979b09dc1a1824503aa0586110816097970f5442f4bc9973e2d625e3cb5b178221a4393879b16b220045e2c2210446000a5e1c5150c1d2f0620f8bbf8d2e1ca42024bbd820a2eee34586b8976f2d6c42d884d0f9a2edc12382630f622ee61fe85e2976f253c414813107aa1c9c361871b0f360f445ac80590ffe09dc2f0824509b205440b781e906792ed621883b8976321ec44a881b175e17045d887cb0fca2ece1328b9a97632ec442f841f10d617043e984df13b1) (ReplayFast.packedGroup 6 0x20fc27585e099132bf44c2803498ff11dc15d8c7f0f121bb449a82a50546258c3114c7f88ee0aec52b8605086e24a4339868d117a1d4c63f86230f3a1e6c36d86ef18ea0a9263fc2bb0ada072c2b582a30a6e1bc436d878698f70aec4c0879d0f361b6c4a88c7e915b10044238265115a0aec3bc877712a225d4377893514ae2bf41528625086e11dc63a474b8e961f4a58fc7930e7612820d6c2e905d60f6c15d85d10ef225444ba8a5715fa18141178437035a23623a5cc59053601bc5aa874b18f621041738263100a0b641f88b1e990f00f411a4c838a6a14c441f884509ca24aa63dc06f05362d5462c874b04ca21ea5ecc12f04692e86423887118f6012c02183c50a1a000c1a6818f00312d2613b85e28e972f643a58ba107ba0aec36d823100660f4c16c82e718420f2c58f834b1691308658f87fc8e9710045d08c2109c70aec36d8231006a1e1c5f986c50b960ba41758c830f221e243c987510dda1cec64388d905b20ba417382eb086e128424f869900e22dfc35f86d50e96138a643c2e905d60aec30f88bd0ce6308c292850099071b6c01a8bf305d20bac52b8c81886e2362610c6db057608c464187930e76308417482eb05761b6c640823099070aec36d8c7f84622fcc52b8afd086e1a2c63f4ba18f1e2e8263ec78f18ed2f6615d8c7d0f1e1b6c11880330f0e1e4c39d8789126a1bb44b586c517b20f6c6414c858696135a641c3d3108e21c41a583ca9903007463fc6a100792f6615d823117b2308621c80b308e612825ecc5d105761e1c1188bf308022f6421b8c2097b30b9c16c82e905d60aec00e8699117a1ae435f86d50e96308c23984a1144a041403884e383f6138c5ec4c7d94ae2bf421b8ba10db6308263dc3c9108d31e617482eb117931de52b843715fa308617482eb18ed2e8652b84370576181457e84010de20ba41758ba1117a19cc0d18c2098ef2fcc46c415782ae05ba63acbf30d161acc04b4c73980a318647f85d098b301bc62c8c6110d13166037829b16aa3164636885e98e3035c1e84c6f8d5a1a12635c2bb003a1a443598c6b14ae181421d843d0d0a24a65f981a312521b5a635c78f0f121b6c3768c6b054931b62198a57133326643c44c6b984e025a634c0390775319e21989cf14ad316614d806f16aa0bac1748c5918ce1f3c63582630f660aec14d8b5514662174632843b087a318c634860498d70aec63587b3006e25741184c6b8f9e0aec519885d0f0e25143ca8a570c0a10ec21e8c698a6a2362633c43318cb295c631c7690f1131862198a570f1e317e3898aa298b72c7c3d44c5985b20b4462c87cf0fb21f2421983e114ae1e3c3c9896b0e7617441238c5a98b30ed462c886504ca27cc5984c5d830e0a9a62dc473094203e419f4c598866295c3c78713175a0ee262bc3e10ba101be03787ec986f2dfc24f4bef883a184a5cdc3e117dd01be037885e8d871b0c3bb494f90c6159c43046c38bea1da2037c06f10f908b66038c02815b0bac361406f929e01bc05685f510fd02b611687dd015a097461b883883df0abc61840ad97361f742008c3710720f540568c2717e607ba519c3fd187907be15786970ed21bc4381870f054a30ac51940ad87aa0abc36b86df12ea1bb433e8701054a30ac1928323015a07bc519ca33012d315641c82d3101d2e6e3ee8b9b0f8200dc4dd887518a704c44ae823297371f745cd8891186e20e41698a1b101d314638a83ba986f1f744dd861110ea14540988c37189f1da43a084c09873025c1524b9b84ca2e6a519c6b3176a1a2a116c22d146630e43ec8b9713761f441f08b2f0fae313626d8bc2987328cc116826504ba20d42398b9f18721882624c3d118831c9c38d4c3998762cbc30888890a8e159c4414bad876a2252519c22d18722e6c5194b9987c22b6c0828b9894670ed45d682eb05ce0ba444a8c41173e11cc31086950d4625741198c49006e01845198aa29897071c0e7816e989310745f98c07117a18542b6856b110614ec4444c4182622e6c6204c4387c217443bc893d17dd31064dd887098731f645cdc3e1173530d604882a497df22f460383b897cb25ac378422d97ca30d4125825d04c631045f28bef045a18446218c3917e31da43a0422d826208b4621860f07aa10745f84c398a2a30e2620cc4b0ff530d65f28bef189230d423986111886184c5f28611188218941688b59083a0f544a08c3f067e03e425087270e6d310628a879d0e8a30e261acbef08e62f946248611186a1e7431282d9187615442a38c40986b1d1436d822f055e30d43094c4b8f5a0ff458f4c4982623124621861098932e7c2398c488d9f025c367818698931894623c2d9105d311611886df0cfa300a621cc3b13762cbc2a3886f0ace21b2620c8310ace20ca5f7c47317dd30fe14782770f5130f627585de9877114c3094c39898230de26e8b2f10f130d628a845311ce15442ab8833105a30ce09884dd09812f962398be4986300dc58e8979046130a60c7850c97cb2fbc6148be50f9130a659787d70ace30a2617c6c9030d30b602f824098570abc07e83249853304c3ea4c278572261e01c8230929f01bc4a785f5130e224a612c0e90681130e29584c28eaf08c405782a48adf1d5c2c2856e98471abc36581871843025c1534c1f854e061c60ec6cb1179306e1a583cc9833))) (q (q (ReplayFast.packedGroup 6 0x1bc3308bff0bea2d6431283dd17ee202451286f30db632aa5fbc2771403098c65446f384c62fcc15d82e905d617d46448c7916fe2804611843717ee1bca655c2e905d617d41318c8905761e3c52b86050d2210dc298868499530fc43b88879194f271443541ef84be07ba5ffc01d00de2ffc43e4ca385b217d45eb4bff8cae2ffc6514ca58bea1a5a651c5f5188e2602500c26314022fcc3394ca185b22f8e1578be2993f0b643124c9d86960d925ecc2b717b1302e0198c0a99370fc444f4c378442000a52fcc3708251ad629c84ce803b007443d41ad8a6a2f0200ec85f003a041613287d2801b127c25086910d6a1c24082800d0745007600e8a5f0f39007600e85f5035a260264cc43318ae325e4a98a5698d310d4634401d97fe007264ac4a1093e0344082839f17752ffe2fa8b9e97670b645ccc2af16392d961578bfe8d6317d412e86b0803b00745b2886710ca325443387cf0bea2ecc1e98b98992b21943e782650bea01bc31282d91056196c43184e1189327cc2e74b6590f62d943e94c3781de1062602c4a115b72b6c0824b6584ca17d45b24bf5818200a40284bad8dde1c025ccc46b05362d6c22683c50792105420980c10052029c1bd802106e2258e2a38616803b00744b18864970717d439349638f9e20f44a0c5f50d730f5c5d9422d854a0a8c06d8962803b01bc11684730fa617d431282d905d20bac20e801d04c61ae44248847104e0f9c4f28c730cb61de44228bf512e625d42708a01117a19cc1bb86df182a20fa36fc5410c2d1ae613185f50c4a0ba417583e3006e22f46038bf30dbe02b633e83bc803b17d431282d905d20bac0568849108e209c132865b108a1384596801d0ef21e0435c89750e76225460289410e670ae43994941820a2dfc25140ad8bea18945ac8bad015a312239cc3770ce5138e3658186845b17d40378b9908e6189417582e905b208b43ed87d90f961f2413383e113ca00dc32d87790f021f5c4ba873b184e08c424f82b716fd08b62fa862505b20ba41758263045a2124423882707ce2794639865b0ef21e0442289750e76280461b422d8bea189416c82e905d6138c44788350cb631e4116812f128108b61f1806b17061ce4389822c9927150426a4a0185722802271c3e313ca31cc2714b998fa611cc4208bad173221ea648c2a718fb060c2864b998bea189416c82e905d631cc63e8bfd0f021cec5cc4c7d84ca174447f8c2698e7099463941a3857a18140d182a298ef0b645c6406f80de1fb262fc0450195316631282e905d6181c301849f057a0dd446c4b9b87e6227a5c6c2b502060c925bbc06d07752a5662f879c8d2702b41e844e38ef224f45cd41a188660ee2037c06f0342138c5bb8a570f120a6c5aa885b0e0e2d6c20244e383420a6c0378b5509c61f3c62c87cc89c7138c13182650496068414d806f16aa2a54426880110ca1ecc5d88692952b138c131824b03420a6c0378b5518ee2e3454a87ff17621ec25c6c4e304ca01bc0d0829b16aa2e3263bc29b16aa3194576c43315d92e365c68c6489c70684037829b16aa138c3e787cd152b108c6324757894201b41e844e389c6217a349c83d08523192271c1a1053601bc5aa84e319161d5c63f8bd689c71a4c17382d918ee172c27189450f2a295c21187ff105209dc54a85e289c71a4c63b8c5909c52e96250869101662e92271c2d905ce1ffc4148c7d176209dc3d885e307a6138a63bcc7718b3108c52b8c590f11323e063808e98ef215c63b878f14bf25ac52f4c7798ee25143c18a5e8d270aec3498c8b107610cc52b87890dda24d415186230c4a072c23b8c6a9917108c2378a5718cf267c312469385ce0b643498c6710761ff4413842314ae1e3c36d8c8a98cf0aec2198a570f1e1b6c11880370866295c3c7871305b20ee41e98be08d27319c41d884708461a4c52b4c678866319c52b83e10f12215c62cc70708de101206bc0d7012d06860d0887e9333038445e48ad81b231d20d0c1a110bd1d2e15d8a570c0a0ddc494872f016202ec15282310db61bc2397c43f0d161cba0d0cc59080201bc15d829b16aa1d2c45687cb0342091c23986250f3a1e6c36d896b12a21bbc52b8afd0c0a0a8c21b81a30d121a7c35d899914d21f624ccc2671332320e1ed85cc9333068c01e8235097a04d20d0c2bb0eae11cc312879d0f361b6c4a886ef045e295c15282a3034210dc344868d0d161aec36886b3026a025c505801b8036061a456c2bb05362d544568999048e099413184730c4a1e743cd86db0e3a1bbc15282a312a2100415d829b16aa295c57e8605083a10dc0d18c830bc632361e98c718d161acc6384c8388021a24345869f0d6631c41e9889f10e204c46434999915a10044cc8c218eae0aec52b8605083a10dc49484730c4a1e743cd87a10db61bbc39d8231054a0a8c01983c907a619cc3468c750e161b4400d80cf030e1464610475785761d5a63dc3e713c930861d184a2915b100415d88ad18f6092c12e82630ffa209c23989810f3a1e6c38e89510dde295c57e8605054a10dc64186850d5a31c41e98c2098e331c404b4c7b857631ec3fe8c8d0eaf2bf43c787890db61bb43ab4c8d88020aec23986250f3a1e6c36d86e712a21bbc1208a57054a035c21b8c7498f7100463d8c8918fe18943ce86b10db6209c645c78704ee) (ReplayFast.packedGroup 6 0x1ac65b28888876f2fcc15d85f518fe1de44a88a570c0a1ccc2978bc0806b2d0c5fc88790bea00d413282630f7a045c5eb803504ca098c3de82bb0bea0edc36b89450d6224d43ca8621144a295c30285651106107428a852917410ede01a8265076e211c5ecc5f518c61c8e2fa8a57188e0fa621e843b17810ede01a826504c61ef412382bb092e0ed41db885705d20bac2fa86950e462f64019808900b20fa41e8871b12a2295c6238b4a97b317d45ec8c65169710b42178bc0876f09946698033046a04c46438870806b0aec2fa809304622fcc01a86930c4a1e743cd871d12d625443778c7f14ae0a94423843d08760edc2148c708d271a4c2fa86c318fe211c2148a1914ad1a4e1748bf3057617d4349879d0f3625ac4a886ef18fe295c3028847087a10ec28c85d88d2717d451282e905d62fcc15d8c7916961c6c3bc8c7f108e309c3498c2314ae323637a879496970aec4a886ef14ae1ccc6114093857617d436b89450dda24d43ca87830c4a18845128a570c0a311c63f8565110614542978bc10162324201ac2bb0bea08c40198cd317ae0aec1188033053600d43ce879b12d6254463f8a57169610744d5403585d22fcc15d8231076a17d45128035191a31e434e86cb030e024c15386970de1024e049803c991b2fcc15d8857191a31fc3998c96806b17d45128bf3057600d46468cb10f121c1c5e08cc5885a1012658c03505d20bac5f98a57085a2362646c2e905d617d442b8c7f18f21de43778c2297f32d0c6588bf90fb6323432a8a1d08f21f32659c1170969274e12f89d2991b1f5c32a85f5198232ca5fcccb10bea2d0c6628ccf17f2222c41b82d9055e09746464bf999aa195450e85f508fe11e441482d9055e09745fc87030e021bfc36d86ef126a08c45f982a5197a188c05788bd0ace308a66ac655143a3332667cccf10f9334e22183c8999f21e41fb86631692333a668c4dd14b9333e2fa8479199e2e7c23c88c30ace330450e8852999f28743ff4ccd88f22152662ccc510f220bc654c25d195133166588b4310f2331443e4a5d82622972665c80719931c643dc4cc58cc63314435813109ba3304663879d0e8a130428b8876998f289443b4cc58cc61bf637e8cc388ba184a658ccb10fa53306309845d098d32fe01983bc996732cc3ea4c8d991a2fe265ec5f505d225662b586228aab15544ac4cbb8f5e32e608b8275067d2d9665285f510660b6453986250f3a1e8c36d8b64996f115c3094cb190f232c443d4cb5874200443864cb38e4e1e6c5124cb184ca1b0c63f4caf806e0f641de4ca98bea0b645fc8be70c493296132825d1069323638187010dfe1b6c377816d926a2fcc152816d05452fe61578bf899172ff423c83d710aa321c4224b658cfe2d92644c3eb190f110c44f4b6591122d944194c7f89c2173a261c131098531de1348c7698db311c15f8685086e14bc30142bf88720afc3034c47857a14c6298860496ef1c743898b7707a130fe2198aa28eaf1c4c38e873b0eae0eea351c26902060c9a030c6950d4601841e84b4396861fb2610c7451829306658f8a56933319cc4cc4bff8d061a225fbc09108352e962fc87689687006c43f4a0182621d0a4c2c44d07912586226889e91671b6c1184693857622b4173843b087a2f045ec83b70d251dc61fe87708bb31a3436882bb0bb11ac615d85f5128a1e5452b8605087610f4459401b8036217a271c3c9008630da0b6c62301b6072c45e856709c501be4a886e4803b07dc2c9401b8fa62ffc00e85f500de05b4358801b0cc231b42fa8c8b104e097460c401b803611cc15d85f50c4a1e743cd86db12a21bbc52b8afd0c0a068c21b84330a2a1a24422869f0a5220fc45c812d190d22e627584d0803717d4645801b0c4a098c2fa8c89191631fa00dc26319120aec3ce879b0db6254437788ad17e6295c30282a50546211421b85190d1a31d4368801a8d630aec17582e905b21ac4413843314ae1e3c3c987130db61cec45683d5077611cc5d248ad84c6274a358c6610d611cf64c282308d631ac4379cca50f1d1ac615d85f514ae2bf43028437086622cc42245d9915a31720b6cbff0bfa0074037816d0cda11cc1da82bb0bea17646238c8b0c4a1e743cd86b10db625443d68a5707ea107461083c9048e00cc11a81310bca139441645d98bea098c6238c8b0c4a1e6c4a88c2082db11cc0b6449b89b217920b6cbff003a17d4037816d09361764379873d0f3625443b98b428e7b17642fa862517fe05b463185f50536295c57e873d086e22ce2988bc08de717d461f828f05ce322c3d845d980de0074330887889371984131849b138a176450045db94ae293424f45d98576176c2ec82770de61e743cd86db12a208c452b8033083a0f22379c5f516b21ffc401842314ae1e3c36d891b025a22ca24dc5f504c6215464582e7101209dc654416d803a01bc3308bff08021bcc4b0879d0f361e7c36d871d12a21bbc3b0887917ee17d415d86050a62146452b8437083a2bf420088b918420a941518c8d079200cc11a816d02d210046568591093631c2656c56b030e1a343684bf78bea091c61f82e7184125862fa8b59187e198443c862511730ba417585f507e21a443b8896110d604c429488b917ed32ae3a284c097ef0aec52b8afd0c0a10dc29a86848de717d45cf8401003a)) (q (ReplayFast.packedGroup 6 0x7d43ba4a2787b200dc513871894bb172447a40e5811e022c072811c92bb0f5408189e7131a12824a0c2f90c9618e2499c4f70bc924a61ea871911e6300a253c395083104860908119094e039c31c492781d2047247fc1bb1669213e2a2854300311d7637585bc8ea70f6401b871507791d2e2c589330b9d1cce07184b28e470b7c5438b2a8de713742b384bf0de32aec4b9875c8d872fc452e46b18c0a180c16482c706e632d22e8c0e9023113fe16585350c09126e15d842918a1100e004836487d3137c2e741ad88060aec11a85f516860fa40d686b105b20b9c16886f3093506b61f4840305760b6417382d1046a2d0c27f81ad0d86174424d46c3905a199437841ad857617d413181cb115a21c44a2879514ae181421d843d035913fe1f482d905ce0b4411a8b4309fe250424dc8350cca1cca1f4cb4309360fa22e8c265182d126e1e983eb0d86211a1f4c40305760b6411a8b4307d2329441a8827182e20b4273834b113e107422c8a570ab61e3c26b86db025a246a1f4c2351686199420182bb05b20b9c16883e909361bc43918c170e65126e5a182350806126c2e8841d0f1e295a2e8c2630db625ac3c3887107be174224dc3b104c6199415d85f5096211ac24d86d7128a24d43ca87830c4218142b285150b5e1364596887a8937098c3c3886a87d308d45a1866505ce0b4427f83e909351cce4058cb90f791c8e1238265067e045c3de449b99761ff21f4c4e70762199424d800b07d2045c2dc84bb041a115622c8455003113fe5a1823500d6002c27f43e98ab611641f444ff8762139c1b34403846a2d0c20183f705b220bc32f82e716922012201c235168613fc20146b192ba22b227fc3d305b20b9c16886b1111e13fc5fe8779127a0fac4f088488d630b6417382d10bea1bcc41a83eb0d62211a379c3d30d871b0c5fe440385b20b9c16882350bea2d0c2018941111e20d4358c80b0cb232e43de803704c61ac462988708de320b44018cb90f690fa6332855b022a0fa235cc479109d1ac632c85a98a96184229bc20d0681100e16c82350806223c42389c91069100e11a8b431082099416c82e705a216a420188730a6e13fa2d4c13109be1d0c3bc85ce8a6f01ac005849a89ff203441b87bf0cca32e2271c20d0b69126e1d889268807196465b43e9868216a425d43b78cb2184a11ac0350fa5072e1f2803713ca05b647f823082d30f5c1e840db89b61f42049c3d70b9900d65fc8b43006a0fa406d809307ee17d4631816904ba092c131816d0bea295c623843b087a19cc23f88bd173e32f20b6c3b7108213fc4174169857617d40b4816d046a1b5c0e5423594ae10a435841cb82da295c21e843b08521ae20b6c2bb0bea125c37981698f1e1e2436d86ed02d9024e1fb80db17b2036c1f4840305b20b9c13182470c3e11ac15d83b70396126c29b878f0f221b6c3b084790126334c2218033046a05a42c8839d09c6198c258453785ce0b640e5846b14ae107427186631965138e2718b6288070fa416c82e701b60aec0e584030f1e1b6c118803319a611e4049c82901261ffa27fc6630e690ede3d6866318b5072e41380930ff9036e1f483b703960fec1f687bb108a098c06d41cb88d617d439180db04ba098c41987bb0cc6045c25a841d18c9036e2fa8c63057617d452b8605087610f4494868d0ce61d4c27f85370f0e1b5c376893505460a9431180db039622f227fc5f50d2e17d4378879d09fd1c8e422872304ba098c12588330f7620243318bb08e4717d424b8c630de717d423c874a876f0fdc1db43e987ee0fa2349c6ab0e410fa62fa8bd70d260fa2365c5290f1e1d1461946938d2632a41318be10cc620ba349c2e905d60aec2fa84030f1e1e2436d86ed0e0e24d41188bf3144a22f43658187054e02bc3398cc51845100e2fa82bb0c0a14642978a57188e2f0417482eb0bea1ccc05886d70dda307a1f4c5f517ae0ede17382d9101220cc049c663169100d65fc8b43006a024c1db83e908f231c41db86930de61e2435884028de70edc379869385761c8c3c786db07d6211c45686928e471c8c201c3eb108d0fa61f4847901260edc2fa847f18c6215c15d85f514ae1814623852f0a5221c4201843d0d1619cc35988bd197a1e6c3778c388de70aec2fa849714ae18143a5852f087a1ac436b86b988fe0aec2fa8c6b18ea302465e46b1857617d43768935054a32f406d8c6a87d3024c1db86f307d11766294858a87d30aec2fa8a570c0a311c29485d907d221c22eccb4b10ad0fa61f48403990e211a1dbc2bb0bea099463f87790eee25444ba86ef126a295c3028c47197a1ccc2978519076e0a8c6568622876f1ccc15d85f50d0a1764364840318b9024e15d85f51112099460b809307a62ff463987790eee25444ba86ef126a295c302873306ee1a343a98537076e13fe15184ff0c450ede3bc895114ae17d415d860506ee25d413287331781024e44482650576305c4378093128a1e0c64540938bea024c35c88448127099415d82310066334c666403597f217d45a186b1006a0f4c5d08bd7076e024c638c2630d270fe43de409381260fac34943b78bea099463f8093076d2e8615d85f5111209945fe8c730ef21ddc4a88975126a295c30286250e662d961bb8bc08d6317d465286b11952024c41a8c7f076f1ddc49a83b70c49) (q (ReplayFast.packedGroup 6 0x269c2e94a4d8b6e16c41ce8515149a127a528c5e9151e171c5284dc78bd22a3c4cf8994895312a408a8b050b693716538899f1aa5370e24080249b83267c64f4dbf89e20ec41fb8c75051e0a3400583669b7b0df41b84dbb8492283a6dccc630c0536de40c81310f8d36d607883109b67106c20980c3014d36c600984689b5f207c29488189b5b00b40534dab8fc61f7c3d387e11b53094c1698b8c9b4f21046d2c7ed10be338c3db4aed95da20f4214884c86f30e3c1bc83b29b47272c20d841301860e1c2344da1861a36726cfc57d0c6936762bf86369b3707942c04d9984920f5402e8037020629743538072929b253452e4d9786ca0d9c1c0834e9b2b0c040124d93801206026c8c00902fd06b611481ac806b059401a46f38a2e1bca11ac6190469006e114801a9aa3094c6a841678b8e059a391c5c70e45363e1268a5c88cf030400c446388c6005423341ad82ca06b201ac6190069352e2e48d4a97c317bc5f04b7787b22dda11ac2290469068e2f781a28037186400d4b618bea2d826a8c5c51aa1319e2e28c668e4709243914a1f84ca287a513c24d144d2e4614d8b90957317d455c4d818b7e188202dc5c500b5327e2fa8c9e98b7170c62d4c4584be31125f6c25d17d90afe2f782be898713742614c478bde311a5b8c39916e134262f78d80962b171458a4ce58b8a33920b4c5c102d12d662fa8b5897b309cc5ec4125824a34226c6cc3f10bd33ee67d878e9b1709744e24d8984fa1dc26c3c2e7047d3616124822e940b03f45024aa984c20b1455489d48eaf1e3c3ab8792932f17a44cb4d83825a134a639c5ef057631ca543c2b5150d360615d86048e6b192c39a4d7f856a354c6628a869afb0f6c66d4d7b87e60f226bcc13118421e3c26088bf0e8e16ec3bf85ce9aef0a141f9804d15f135d62b9864f1ae70be431b46758c8a184a1ffc3ff06c115c633a85709ae3147c4664d6f8aca2a426b6c433151d29365268a8e86eb0ddc1ba84a495830f545604d6b84d60fa26b4c52d0d09359e3c48935132d053e0c0817f0246053a4d7c46f135d359629d860e9ac702dc1924d618c4a037606e83d08b0f16fc2f4870f127a1c4c49a87790f1e18842e68587151d357e1648d5d887a181a6adc27d0bc934760f68d1c82c305841224d5984a600dc162894d1aa1355e2b582ed165135560d3859280b7016c23f83d0917714a426d88ba9aa717bc15a86049aa30b7c47a4d4f83ea0ca26a6c12d1599352e46a88f49a93190c3094d478a3e13026a2c2bb046135062948d41097d350e2198a60814b029420c4d418e8e1e443014d3f973e2c5269ec28b011934ee02683c89a73083c2d84d3789e634d613d85e09a67145c280477585a61dd45d682a29a63086c3acc21d000519d633a87589a5f07144ac4bcf850e0a2400549e787b2279a22ec61308ba154430844098812101406c80b1179d34b61d883eb096134ae3308d2b067e042400c4d2b8cc2083419e4d29860618e2693c62301aa071c45e4d258762199425d45ff92a227542ff860a9a4733a445a44a7894e10524c6c3d5007204044c683ba9a43092411f4101820210d42504d1f8b92090402e87b69a3b07cc46c4d1b8aca14021dec037077a24f44f64d1981860ab268bc5f308f2188268ac3f300a1344e4678b6c9a2317045e14d0f87e6021a686c37b06dd342e22b8a0c9a1306cc0cc4d0793e622d2682c0c70c25340e2a986109a0303141a04cff818e046a370c24f0b861b8267ec79d19f71d1425f4cf987c20ee267bc47307aa29ba67ac47f05c618a2679c473093d182e162860a99e319746604cef89e233b61fb85de94ab170452a4ceb8c8218da674c77912e6281a673c47914492bfe1ce8afe96032c041b04ce588f20f422ffc5bb0bfe2762671c4331805338616081ed16fd337e17188d8962b17cc58a4cdd8c8218e266dc46d07a12b062e28ac099b315f4245863c81ab034c06a86248b3318f42cc863899af1e3c66ac96b199f0f5c4af4ccd86461814662c9510e0132ee2f7860499670b142f586069963193c17f8636838707340e18322995b0f6438c4ca9885217b43034bed85822fb2652c2c1045e06960d28322993310cc52b4c978ae619c2648c4331669322e380895113a9059e16282df04921e743d186db0dce19fc117823f02ce30b2633c5e9085211e46338b34985b0b1419142dd8b92092416e8c2c930f0b0c4c3496792be259c19246bd8d7a1a52643c567150531fe4a98964951301745444c45858a00dc2198c448e2b00dc1ec871513cd31e62f185df09da0a4a517c3d913ce11e45174c758cc213c42f34c738e7a1812177c5c705de090406f862498e314cc60a4531859614c200ec373003902b6056876c98db11341e646f7859e1a2c37b49b58cb626d2635c7270dca23d262ec43b0c0525364a6823098b7093c64c4c538c9618da627c32d096930e602f83d0986712342094c2b8bde31b2361c4dd0d85308e16b8c2a85d717d41758af28397099c0e54c1f87ae0eea60bc6430c6930261b983b897fb2fe419280b701660eea5fcc0bd01720eea5f9c4830c712fc632e861297c30aec3c54bd982ba0bec1224bd785da2bdc4894ba1832a1432538c5f514e12d2e2fb8726966b17a44ea4b2d8262313a50fc4df0262287c2e749778cc625da349c2910bc501d63498074950f) (ReplayFast.packedGroup 6 0x17d42f8881c9dd720942fc88869dd321d4443888d140e2242773c5c10b8a2242771c8c51dc53b6e1978eda9d5f00a47574ee59d2621c2771c9cb1dc33b7420c4edf96de208c2fc88849dbb00c40014e5b912a396c4474edb865a12ea76cc873110a27dc4454ed7804612525aecb5d11253b5641187f5106e1df43ed45bf8b7e20fa769c0931085231611288c49da320b416287ea9d9f04f40de4ecd92d6173a716c79d12d63a4a462c8c51baa38b40124ecb822a0062764c5191a113b1e5f38c769d632d3475888729d8b181440c82bb0fd53b0e2e085c7101538b6750801f1c5a00047208eaf1d453b0618580249c5b08947164eb1910a145c4454e8f9c2e173a738ce711d1d38b646284d91d6213bc27584e71c5a2c94750802501ea3a846e980249d7f2e542ea4ebd96863a4c4104ebb96aa17d44114eb99042204c0e587aa9d4307940ee850c9c5b0b44209846b1c5a142c10d82210c2e3a8475c8ab310fe18943ce896b1d261f6441080350fe53a862418ea09d630d3c4e580151d613ae65aa8e8f9d1e224a75bc5c710093ad61eb884a8e831d043a389350efe18942e788909d633ac4759c0f501da105a758c001014e1062462c225118a0d5c0108001094e3abc1e4401b8036208c3e388191d162072757c0c1014d3ab643d85c11d572d0c40d4ea386ae0f2274cc8731116281c44248c5844a008c01082d109b23a6426688c506da0e5c1c7839511720d5c2738ea3062e185c73684b1066a12ca751cea30962194411083109d531f4c40d882f17c61fb2751c6171d453a9e42f881b105e1fb45cc87b69d4b207c41987f110c607bc3dd4ea3895e3a8643e8b6f1d3f394c44a8bc31cb53a7642287f113c21eea257c2ff095d2316112802100462314110831a9d37170443d4e5f9cbe20fa74cc225004200041a78015014e272c20c4e9790d63a5626289e30fde04c43ea4e93972a173a748c88310e2278c4474e8f8bd217c44424e8d865e0cac2da4e8b8a3e287a744c87b172e3a143bc896b12e621f443589e3106206a43f74e679cf21892480c8911126399c2e085cd12022d72743c64d09613a165cb85d49d07173443d4e8190f61f4c4358131159939fe108866b0b6939f62e08a1e9cf7224c23988669cf311cc42f4e77911a11cc4314e7590fe20bc42f87d310ee1edc5088be70d451bce43c886b105e1f4c37988769ce71d1425f886a9ce317a42f588869cb7396c4444e6d90fa225443c8ab31cb617343bc8777127a24d473685e91cdf260442f4e6d90d230fc4254e5b9106211c72d88649cd711cc4324e69912e21c2733c86907b62242732c9ad0c49398e219885e9cc311cc42e4e5f8866217272ece5d0f5e0f7441e4e5d87aa0f643d94e5b8866274272cc5c91009395e372877916da202c6c787bc9cab22fc3018827086620aa729c5c10b92202a727ce4f0fe539462e0888b106e221443982611a45393e2e087df0fe21fbc3f5889b1a453936547858b06e61cba725c01906d62dca724c87d08522142723c4e712e1315e2e08c569c8b051413f823a9c87080c17d83429c83129c592841898c317041e683c500660f4c630823094f3098453c88c09c7f007c010858093270ec44c94e3d8c82271a378ccd10a2e1bc271dc7cf09c2218a71ccc8d054938de20f8c0299d715ec6754e3587962d140284e33890e305a24dc0371022126c41b4e31858a0c92717c1d70b6938b61cc80f51c5707940124e29873a16da713c55b0b652e3615a8b8d0e0225444984e2582fe05f40db82149c4715f431e4d2780320d341e24d1992a61b1a257c6710c69074e0458085017e04742578634836b08142d9419b8436000a054c38b0cae066c1a0833d018e0a3c00c81b5055a2b1c0718227088e02a20cdc38b0372006468c81d3044a084c29d819a985b0a3419e833f0412031c00c49e5860618da46fca9b0c6e15e401245bf8b7e024a1f2c3e513c916b62d685a103791ce620a8413013e237a0d4c2c50bd21c0c3c7879d185a0c9459589d50352349c05b873892cf09b408189669c430ff44d24e1f864625e41174e1d84fa09ec0054e1b88ae352270cc4f707e209ec2f24e179c2e1eb412a87a89c2f09b412d87fa9c2b1ee413688308ba312ec2e884b0902b17e42fb88149c270fc42788aa49c230abc707c21f10351e1e66886dd0f0d383609d84d29c17195c33c46a383ea1a8a704c1930049381e248863c9c0b155430b4e038b5612d2700c6410c25117632c845c9bff273448941a5835606926fec5750aee0092498c401167e24c26fdc0431af537e643584df0fa537de4f98cce9beb113c22580189be7223416f88329be306ec11d4def998a354a6f6c43313b5170e2e1896505a602c26f5c5470a1937a61e9882f12ca20144af82611bcf085c3f64de5818636b2537c47314dd378e6f188930bda216a6f1c5e90be621626f0c2191036184c6088bae9bbf07740cc4ddd8cae304a47fc34b113e133c2698b4511fd36b60758dac9bb714643f74dd988522a3a6c8c4f51b21375e12d87de9bab03d46e9c0ed0829370e07a8dc29ba324d458a4dcf861e0c340124c2f858e07cc191423f822e12e2058c7830cfe1ddc46a87790dde25442f782b50d8e354c623823f054a0a8c1bb80b10a321a140e18c2e9b9b15e431a4dcb89ea16e26e4c00906c1269e1818d948ba7))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5e3f88a610fdd3c5641087f30576211c3ec87bd0fe600dc1318c509e271e3c4b58eff812621020cec31306960672777c0211ddd32363f6887914ae298440e419d8626133405284d906ae22e41a984ef09ce06746464ebd912a3c445a18e8d93b2204a72bc83517c61fca6a5c02b03350cbe196832f0971323674d8d311d852d76409884b046a1f924b3ca571035067645c841d033a111c74d889510f6276442049058c8a26ea2e9c5d30771067645c819c847f194411f462f90922a4c447419d870e18bc2248019178a3c3c46283110ca212e419881bd02560672475c3df07ae1eba462c1dd03ae06f2317cedf083a396c44a887d16da1de449e89510c0e34c41dc87ed0576204a189cb5d014a0c4c205890501ea3c4c07a88ea86272d74052835706b20d4c4e08443078637d43178313178a2ad44b384f7191a008400f88c51852000c10e8eaa92cf110c2268df5083a0b4426c8c8d0042007c07880e7010e2ce44b38003043a2ad47418ab50eee24d46a5882310ce20344d488929a971ddc49a877912a22d543018e671b5e2cec4464c8d9d420c6a58bc87310ce0f6c56649678b0630a20c7c18f162e0092189c44305a2136427884f5178a0c4c2bb831b01e2039c0438d311dce2d0c75e87f90f5620843bb825b1a950c4e18984431dce37d461484e31d1a0cd40478b390006087477f462f814a2d744e083c306a60d641ab8f170c5e0c0c1808f1a8c5f136478e896709ee32340f2862f062236d42f180e7010e34c41494c8d9bea113420e82d11852000c10e850d030621f43f6881b0576295c2f78c8d0545259e2268443083a0b44338863503ca0c446da80e7010e34c459c8e571046219c41b888f0fea1efc15789669caf2ce472b881710221eac41087e1058a259a72bcb391ca617bc78f86071e2a254472b87f29e3f0aec15a87e29e3b0c3c1868f1b91b60e6c0124f17814a2d741a9835906ae0e1c2b9834f08860f0c6fa839b18523c5c32784e29e2f15cc48684f505a213646e78ea1062236d407380870006087478b8f19972e2d3c41a4f179d3635343818ea69dbb2064363882c9a9b25ac2e7887a96bb029476e844316ba353407a849500463c4e5e2831a9c5f0794717413d847604f40014d4d96ba35345e28f0f063526c67738b371686207440c8823104236dc28f89b09a9b029476e844306a60efc5ae8df5089a10741ac8d4d09ee075c0ee81bd1e1204f43ac4f0995663aaa6a6c1dd03ca007c76f84d91e120c4c77384d9112e138c746887b10d60cd401385ad16723532784cee703ae079417d866b0b6a225a777c02306352d760528edd089a3b7c221841d09b23bbc07a86310c66122c1a98f09004a075c18683010b6a136427b887d1d623b7c3018b5d0f1e1c043a284bf1032200c416886f150e1f42784c48b0c6618c407a802503ae0c342da8e53112d3bbe76e8f0f014a37d4226844f08860d4c7848f131e323c5c3258635072e3bba78ccedf083a136478b82ff1ca63c6444bceb11dc62d743bc85cd112e12fc3a387910c060f6c4334b5d9d622d7278cc64f0af2138a78bcbc506213c562e6877912a2181c433883712ce1efa789c0251e1f00840768b2508353c260528edd089e008c00f8b251ddf2a0420d4ee390e2223c6a088889dbb27040524edb8cae2d22739c83f13b221c23a4c7490e8e19f43bf85cd0772211a6e9c60316e339cc3c74b5d92e625443018ed8862f030c07680a6814b375418b8ee316ba029476d48c589e2160a18bc3171d42231477180f516e2009258ccdd31632009276dc8c500053ace46380249d233bbc20a4b5d9d420c5a482c1e50a150c5e462831716ba3acc4828e9096bb008c5928b5c920b000c052c025072a029218bc617120a0d2c18b4ec99042220c44788891d921fca18bc90509d60c5a761c87f1c5b1fb411a881a9b873b7c3bc877712a224d4312882511261fdc7848d08862f3c3c6e18edf120a231416884d91dba11ac18b84ef1cda21fc43d8e2d0c490c5e4628905062e3c3c6e18edd1d660c6c0118b25099a0d5c1a984951db608ec75784189cdb170476188909b872414275831705f63c3c26c8ee31e260b446e18e6c9e27139c4824c4f865e313a01ac8231126223c3ed87f50b8200d2788c821112208d43f94f0f862e23141808eb311d63b72785cb970b9d3b861528820862f3acc770831700462c9446281d703ba24142668f0b069a000c20c809d037a0062785c90509d63c2a786c823112608d43fa4f0b9e1611ac7708eeb05a213647868ee710fe21ec312879d12d6173c3f6809304c2209a786cee1042e0c4a785ceb31dc20c5c0118ef29e13221c28c888c9dc33b8c2458b25118a3b82783cb210f553ace0108b251d653c1615782a48487021c121808e9e07008c1884ee3918a3b7676e8414920b3b8c46289051c8136de6db87e09e032acc43d89011cce1e743a2896b1db217345a684bf112d3bfe5a1881910421f846db8acc9dfb0f2477dc04700053be61e48eaf1c813bde7208eaf19a53bd61e985cc9d8f206441688750fa221743da8ec7193d3bce59284129de3207440c88211a46207a771cee31c8203b4777ceaf1d453bb60a681bc9d2323dc0014b5d920a1062453c8a71016092441a48a79136229a3a0ce710e822d74312879d12d6173c74849f7910627dc4444eeb9dd6) (ReplayFast.packedGroup 6 0xdac4e584f506ae3a5c2ce85091dca3ab476783c89dcb043c6924ecf809e011c00c8ecf00053a5e00d8ecb14be0d5c1b584f513962d5c74b4ed78a1e3b5c0cc4ecb803637f400d835306ae0a645ab8ef7068e3a441e48e2f06da12543328d2509c63b2a766ce090a190a665ab82991cff27dc27a8d311d590a6627a82989b57026c0508daa85332d5c74d835906ae13645e28ecd1cfe159452f89cb07920a6477c846b090a34c47724ef9882a03040148dad01c6023469880509cff3b3400d835306ae2d5c73f83471d2f3a5c1e44e7f803e0d3c4e580170826121473f4ecd803637f400d83571dee0d1c1e48e2f06da3b3277bc9cb0a153bb65cf8ab69dcb2d0c4108823104a2e5c5aa8a7c93fb20e44158ebb13f93a5e74d8467090a3a5c7554ecd8a1a3824750818d00493a863a080189d2f013c0238dab9b560062717c413048a1062077c34f13960054209841901de2a025abc01b16ae0d4c1cd8573138237d47178e51811e1662717c48d08162e3c0124467882a119c0148dab9852000a5abc357011e006c2b9863716ae14344e5812b07922de6015800294cb219442384331e2924061e48741808a000a382c90114c916fe17387fc8037006c2daca890c2d09160778eae80371c1404784d91b5611ac00d89f7090a0d5c1ac835309ea091443d887f1dce3bac74b8e511c5e3b941238027022e2d9c43e879d0e8a2de42df424590f627dc2428ef713ee1214240887f1dce2c941a78419002e00542358eeb16be36b475780250002052c3a08665040e16d42b288d70c423a8412247418e82091c11d8b969d431e741238ecc9203081c01247418e82173c3a489010ef225cc7504e519dda38bc72883ef16f53bb641088711106223c405851f19fa2d62728ce2f16f634ec5ca4e2f8e82173c728877912e638ba5bccb7913c609643ea4ee59d363bac43d8e9716f6173a750c9e310f9226e44d88a70fbd3a5e3bc877712e624d443e8e2f0c493a2643e8e7393c621da728c82305ce2032717cb7905ce38ba727c35706a612c2717ce2f10312de65bc88029c5f278c40e4b7996f212fa6e9caa110ed36ae00d89f71363104c45c89ca9203206416c882c80371c1426c84f5178a2ad4480887b003634c44d84d4d90460b6441b4aa193c621aa3a4c81d05b220c2382c7490e0a2a2622689c08e930d5c1a98bc509ea023c3a4864f0b3223b42bd8a07840e16d24fbc44313811d2626c8599091a21f476f8e9b0e923be420e83870f1e1d144b58d311d2a3b9245cc4131d220084592474993820d3c4e58c33099b106400a8a80870f3b7430389db154103c66d587e8814b21e42b38876811f023c05284cd117102963a480a5070e023c27880f1069e37d41a989f71d41263e4c7800293ef0c241858a888e93023c27580a5070e023c27880f1083a13641a7844d1d6208643a482f910fa2dc43018f170bd6182c41847499d6239c46e9887c8cd71d24335883f108e2114466ca07108519ae3a48e73152627da182c803049e1faa0c7c1910a21023e6a6834b014a3534221808f089a063c27a8df501e20b4426c8ea106090c6643a888d14b6224a182ce711e01063e6a6834b031d067607a8f0e831f13e46a6834b014a35342268df501e213640ce82f505ee0bcc106821910fa0c140c8818f1dd90c1674d887b1d2e3a4a0cec0a506a60d640478d4d1bea11341e1844f08860d5c07884d90cd638bc10c8305063203d4787819d044a05320cec1910a1a16740ce430585a20c1408e8243167223340c880251bfa0db428748cd9d363a24480408f9a9a0d2c0528d4d088603c417c844f061604746fa844d07860d5c20e835906a60c1c18582f906120b4426c8219011e2334544c0250737122c2be839a811f136427a887d052a023c59c8a89032215cc78e850e919b394c72788a7112e233444185eb111d23367588e510b9e17ac3bc88cd10d93af62b9850c9513394c75e8883101620d43f987bd0bd62a2275ec5cd1d2f1de44b98e969a9b029426c8d4c9d433a840c8850d0a220db42c14d4d883a3a6c43d831395262102154c8070a3220220cec2a9037903c618984eb014a03c4221819c81e302940788313083a136427784e71d3634c45ae8a931e2111a6205850b0732160a0cec0f1062602941a5841d09b213bc2738e9b1a623af2078c19d0626029423484eb01e111a620586330a1503c60ce8313014a107426c84690892110c223835706b213bc74d8d31178a3c8407880e706060a540468f1910fa35343c78f231e4a0f5c4098a570fc93c964108a570fe53c8e74d8f191a9a1e3c78a8e931d1a23c436388269e433a8472b446986260d2c2344e5795023c82234c19d0626029426c835706b213bc2738d311d420e1c20e8bc51cae0c0c48284690187030c790c41b1e3b0db40124e5785a20a541888db501ce023478c8e9b112a35343818e5710261f2c422882717c61f9272bce9b1e3235343818ea511e23afc4108e570fb13c6e32b89ba9b872d0c412431b90d2212c3fb883912ba1f020eec44900310676189834b033a03d40528313099a107426c88b909de139c78d8e9b1b86239c2238ebd0c2219bc10b8333063607740de4dc39d3611ac16884d91a62370c5ae80931e213c6e20e86310c22120c44a8e9b1cb63a342e68779127a25446988f1b10922a8c4334f1b94ae)) (q (ReplayFast.packedGroup 6 0x2a2c123828310fa206c43c886b0fa627143f64d7f90fa006c7888d7e9b1721ac3e9882f0efa1fb26bfc4f709e235fc40d887910d61f4c4178d8b0fd93c7612389c49aff21f427b881b042e21e443587d3105e20142948d7e9df7086c77d4f17905e3c56169880481df3c444e080ee9e2313ac00d4f0f87722102731c08f10812fce445843310c5023e731887c806b19245f9401b806a006c26c8e9b10f6113420e83128037006c273808e9b8337043634ee796aa181a047c08f10f502c6363899f14e1023e04780350036107426c834b09de3a6c69880b09d1b01040cd4d199a323a32549ca9310253a362e7826b1dcd272e549882681632a4c5ae408f806a006c047834b0161211e3038f1f0fc2275440844cd9e3e272c3f040b1883a136444a8e9b0162223c423886515461c4c3c78d311e4902c620e8e8d0b9a3c3c3bc893d12a2295c69884cc811f00d400d808f09b213bc273887b090618e4221865101613c3e54988489e0f207c363883281633a6c20e8d31172e173c5e2887d152602c2780c5cf1dce09ac4174ee781261f2a01ac61700693ae664f882e98ef2074442886110621f5463b87b89d3f0fbc69d4e9d94ca18924fecb6113fa2072736c8c3100939ae40f82350fe1394640e82350fdd376e6ed87f098ab31544124c339046205c2198812985739ac44849fd944a207a1bdc9fd14e2208c5488816806b006c273803480af012c1e4403580360d2c2778057178a39b46988b5d006a2d547888e6d06f52c46239881694cb20bc2e9c2d910350dee5ca8df6854f0db4240841280af185c02b41a18e321eda075c83d0fd227843d940d991d6211c1ec87bc810f20bc6a787d280af036424684150142026c619801b1622394407580e309f634c45e2834b06f600640cf84150122136402b835706b20d4c2778e9b010e12cc59c85d31672299459c8ebf172a1de449e89510dde0a9c26682bb102e068440944cd8fca06843f442a7967213342f782a7054a1e2c30381c9030e0ddc36886c91d3a1a34615843d1079394624680211de52c462468e5081b3006c1a580d894bf2b3400c49cb858a2042399c5730c750e6e2e0851917c1036606c8483082a0d5c1a984b3017e2a02058c813108a1ff4413817501610666766839b013a000a06cc01b0e66231c1a484ef06b20d5c2738e9b112a136420089cb0ce22f1452f846b0c5a3b34285850d000610440c1802b004a08740178acd0032066406c85d3911e21243fa87bf006e277a06cc199112a036453241998222021a06cc0ab1d7e2e543bc8777127a254437786fb019604440cc80d905761f943f484330ba503662f782a705461e2c30380d9012e0ddc3598e9d188e1a2a52fc8c7011e22e431e49cb918e023c31b88b98afe0092399c08f09b23b7c3998b5709162c9420c80310006088474f887c8e67139c00d44cd9d721f820bac1750ff911a64ef80bb13b105b60b685ce867321fc5b1881a83333c1c3fc417585a6209a00dc5b502ea27dc00d8485082a0d5c1a987328037006c45c81750332023c26c833908d6120427c835706b20d4c01289f703be272c01281df06d621ec77383c908d215940f181d914be173c1238179099a006409b8b78899b031425d833b0cd111a60ef836b1d9a14340c68ea083bf142c0ef8510867305d44fb84131d22272a18cc24f04ce1ea20ccc9f70906104c20a835706a6272c25980e31d2105d645c801b011e13641ab833902ea13345888021003e03a42c18ef90006066474d887b10fa199c23584690a1a06c41a083c9008e010c59c83188333007c0cc850c9df304ac28643198b9a1de43bb897312a224d418c882f193e1f846d78b2a9623006c45c833902ea124c58884949daf206c73fcb591009297e3bc877712e624d418c8ebb0c4113364e0834f1396005400b841914be2d7c00084931dad0e6e00c8acd004905d645c833906a60e6c266848d02ea368e6fa81fd881600942bf8b8e82eb22e473f835706a60e6c19c848d099a0d1c1e48da30032023c012857f03fa06340f3817503793b964018ee50fd53bde40487f11dcb093c1184da3808a00942bf8a5b9d9a000a266c48d13820d3c4e584cc92cf21243fa89e10f7d0ce600d88b91cfe0ce46d1834706ae023c26c8467083a37d46988e9b10f621f43338a5b166e259c3bc85cf048e09844178ee384120cf272bc3db100134f6687808b05160472233c41306da0f247488467003e160a19cc01b117239fc6d18359011e136469e841d089e0ce46fa496792a2259a52dc5cd0ef225cc4a88b171676296c40c4b17903e295c3f84acd8afe063428643398c7219c4104863d0afe21ec74d8d311dc6395c0018bc5005e00c40b180f70672042c0bc8b39025a17343bc8951162e2b3440c8b3b10dd3b8e104812b026e06f276cc86b10fa1de44a8881b10f21fb4767c5291a1134f620a8e7f00360d5c6d18359011e0f2474880eb01c634c431c8bf51a7a19c244bceb1112d3b167588edf0b9a1de44b989511d3212fc7624b578c7a3ab420948b980363b7c26c8b5701de0d5c45c4ecb9a121fa272dc3d71081225e44a8e5b112e17343bc89731db212fc72f48b99172390412283c89d5b0e5c5924e978b8229f273fc01b09f12d5e20e89f71dc6170444b401b8b6a2d5c73f801a853330a43ac401b85322d5c00d8ecb14be) (q (ReplayFast.packedGroup 6 0x12a44ee457589b23bfa1d1c665076217a43bb8171126a121424087050c410afe2f4831d1ad629cc3bb881b126a189410f8c7683d70dac1d7838c839f0afc5e041cd8d22128c38483a2838b2c1462a40718a4601c46b28e7880e33a2c2918e9b09b21f4c43e81cf00e239e20b7cc4b165207140e6816e839f173c50f8f4e80e311ac0b8882f04d601c20b8c777126a0ec40b886651e7215942ce85750aee2ca401282d1021e0d020b8c53d0036358a038c49709b21de44a882c7108217a46af87830cfe1ddc49a877f0cf624f423f83d7062619cc21e86b703d60b841938b29020e073c0b8807113bd0c4e420843b06250b1e29a82c715c93d861bb84be9e730ec43328f390a7e138a79cc019022a3d0a6b1c53d06d611141c642c98f0619fc3bc89510592358c3034e8b835a21aa6b2c4470cb235926aec2cd1ab91c3600886730e1a22f41d180d5094535c61f58f3894931364524801a97f3357c66f45238a4621da21ec47f07ae22f4339843d17f2181a291c5f10a4606b474d84d90fa621ac7458f611ae221f45e58b2f0c4a20bc3ce896b1ad53d8626c87790b9e09647afc21710093a2e43584d9143e1de46b8887d1cf2111c1db4bcb965e085c63b4a1f8b9e09bc3db8eff1d3e39e2506c665022e264a291c877035a3a2c74d84d90fa61fb44358a1f0a2a148c53e8841165e1fb43e9826510d604c45064a7d889a185a506c82f0b9e1ddc49a877912ea25cc2f88a7d141a18941718bcb00720b0c11b4a0d8b9e1e0c33f8779127a25cc30f8a0d17960f5c5fe4a0d88ee217c2238a0c94fb17c453e845d1cf13d4e1e683f317e93a2e43e81ad1d153d462218d2c9d1721dc74d87d30fda3a2c4354f4192a23bd2780c74f1221380e4a383b107d6110c6968e030b42038c05f801b02320d8403c83c69deb1fb4417886b058a282a47dc2650b9e23ec3bc4e6d94e2206a728c96b1e0106b60d6887e92c3011c1e641ad89de132473681ad0a8213542738f411d3625847288e6b828e3d2a728ccf11d5525862a08f52835b21ec0d6821709de139c7a08e6d09b23a6c7a889bb0cba39443ce896b1cd63bd44b04e6b96ba2d0c52588169ca33d444dd865d1d3639447358b431422205a7a8ceeb1d363c2c3bb893514ca3d420d6c87b09de06b27a9c6171376111c33741ad835a139c7a08e6d09923a6c26c8f5f0aaa132c7ab881b1ea6173a7abc2471eae2dea7afc61711ce3d760a384d4835b139c7a084ef014a3bac74d84d91d26206c3bb893503593d0610c84ef1cda3d042aa8453013e139c2a084d910f63a6c10f8b951cea029453e846b082939b643f8e6d10f53d161f988ae9cdb3d1410b8e6c80c7018c0014f5b87a622544578b389eb3146443b4f5591ca206a736cf4511ca139c2648e9b09b213bc40d8e6d09b23d527abc049047539b675d8f5710fa1ddc49a8e6d1dae187c402877711aa24d43bc86ef12a2068c7ac8515109e151454780ab122621e42b587d31082096421d82ef11b13d6626a81410eb13d5e40d8f531eab173c40282590fa53d4e0528e6d8eee24d47364f4591ca139c74d84ef1c5923ee4ba89511a12246c28a88fa9227013c7a241ad9226230c3e281ad0fbd3a7e2218e9e8993132400d4f499e923cb27a8c0a512253d3e13287ec9e9b1de44a88f2b8c0621f2448cf2b112137362458dcc9e97239c36f4f498bd221f27a3c9a10c453d0610c8f409e8b37d41e64f4189de3cfc7a08225029134561e68d1507893d0e0ee8f3c9e8304fc4714f3f8036135279ec4b706b612d25d0c5771741077622281dc9e770db42ba850a9e73110c1e24db18596181a68cc0171b6131562718018952720d416287f293972d8c62a45378a6e0062317c62f152634644e54f378f96210c41f88270de21f9279ac5c516853cce40084330ff93cc65598e4a9c07380c2594f2f8fca04c43e54f2d98ee1892783c6251e0e28946a74f2b90160b7c41a4f1d82ba079a788c2c5105d2296452825504b21f22783c831132a201a5f9c7f110c621145f9880912521eea77dc2031df5006e472801a9df705640f34ec782621f4a743c86b0a3e21da740ce810fd939d62f888769c9702943104a078af6193c5034df3900e0b7c4184d7f90fe21e463b8e749a9f37cc4044c77905e0b7c4024bf397e62112577c5eb105e21e455bc2c515dd2a8608187b693a322044188d4f0fa916d642f84331085160e01989de892721f443c884110ee023c4e8446789063a1a1bdc5731c950d5e28581df0b05006e78885b5003503be55a8eaa8037006c27880ee827b38bc1e440ef9df635fc00d84f71e120dec077801b050608741ab83c3027a37d21abc0ef06ae0f242338f2886f7006c27b83571afe3bec788866d06f621f42f1881b10f221ac3e98f1d0fd90dee6bf8efb00363c441bd841d09ee0d5c336897b10fa136443f8e7910fe3aec55a8ab70f3625443368e211d8e3504783437b9afe3bec00d84f706ae19b44bd887f156a03bc78884d91a76119c052837b10fa1e743d187450cfe2a8463b446781de0d1c1ab83c9009e00640238efb1afe119c001849318513bee00d84f11afe006c27b8f2b003603bc1f68efb19a53cae43f8ab31c593b0e55a8ec29e5338bc7208b251e4f00847574f23846a1fb2790ca2d105d35fe6bf801b0c7e18426bfc01b1e2213c41ab84f71afe) (ReplayFast.packedGroup 6 0x15cc1a9c1eb0c6e37346ca434f89ea1364007858306a6052c29e853f160a168c28a8219069e12641ffc00b07fd126602485c1112a17343bc895116a221f412382810e0a30ca220c34f06c10a062e085cf0ef2254424c414b801e15cc317864f03d6169427a814a83d70c0c246863a8297003c1a9862f003607ac0a5800b1aea004c2b9850d1bbe16aa0a5c01305020124088814a83d718bc00d844103d6003c3278573038a0ea432789e50e5b365431b462f89ea18ba2d5c00f0c6e16ac1ff462f9082086426c800f06a6160c3174709811e148a317c5c1011e18ba2e8c00f0ae630a4471444186a6003c2c185730882346432782190a1a142c205863b0ba2377a0a5c64f129208ec19f814b0ba30c0c2d245838c82304a220c353083a1364220877912a2086424cc52310f911062e08b0886a7003c0d6c64d0ae6120c31a400f801e21fa083c04b1af501c60688106801f06b4435887b001e3a6c69880710a2a1fb43db826709b20d4a007c0711a62003c74d84d90fda185c3db841d089a28ec420407180e221ea163c8e70c1a3b8a038c1ad00e213e400782c708823a6c26c849910ee17c473c829f135a392a24cc44110be21e4145831d00d613642e883d307e617344208e790ef21ddc3c0893d0df61cec1e8849900b2185c2a381110b062b5a2e8c44110be0a2c00484d91cf20a7c2e687790eee1e044b986fb0e7629241e88059011a03e45804499883a11344738841033e11cc5608c1f094202cc64a444185160024223865d022e0fe479e8481090a009c7218024858f0b1c43d443f87e60f12189c2e116fd0b1e03882c7014a34c474d84d910f220bc3f6887704c217c428b874d0b9d0b1e43d82c7001e01c4189866f0c250c4e1638d31001e06b403884f91d3613644b181130c2e0c4c41787ed14ca206c13082af0bea173c0b6877900661bbc61a80ca887b012c66943138a2a044c00983f90012136439c84850626091c1a9c8cf0b9d0c4e10f802685f720bc13087ec858f01c400784470cde3042153c65d1439071e73c8cc6801f003c43f41739be237d2007c1ad10d6003c038887b1d36136443c8173038e073e14f85cc838f1de43bb887d12a224d437d85e90a52217c3f68e790c4218945478afd09fe0f6c2b5843701ba23620b9c00f058e01c40d6887b09f23a6c26c827f02e6173444a8b4102f330940268f4517f237d20b9c1ad00e2136474d887b001e21e43bc877712a224d443e85e90a5205e442f81730c4a2a3c21b81cf034f086440d41798a521744547841d184905ce43e885f0f6e17a4294847707ce173445d87790efe126421b843912a21d842c9858b15ca071c0d388d8801f06b44358497058e01c40d6887b09f23a6c26c840110f221f429485e9001e05cc3f682fb0b9a173c77f809307a60f7c123824f08861edc40281170012023403281791b021e6c3cf89510ec2180c57284ff017a39320bcc565014a0a9c0bc802485f71fb443e88790a521de44a88d091ea905ce74d887b09b205cc2e68eff07be110c61287b682e706b403884f9058e3a6c43d8173001f21f443c8497063a059426c840108d6003c2e68eff07a60f7c22187b7022e007625983531ae1003e23f85e90a521de43bf877712a21d8449a860315ca02f417d856b0d221b4c3968313076a10fc007801c862711fc294877f0ec21ddc49a85e90ef225443018ae505f615ac3488709127a2104189843d0742355217dc0bd0bd216342c58b29034e34bc1b9899880230044398844082f30bec0ae820303ce2b640bc431f849e0902163c071035a21ec74d831f058e21aa334c437151d0b1e26c887910fa20bc42f8e79190617a429487790eee254449a82c7151e36043128437087215ac66f45d190f221ac43e884110be023c2f483e111750c7e0388669035a21ec74d84d9063e29e41f584431d3e334c1e2804f06a6174253cc87910d621f43f6882f0bd229e218fc49700e206b443d8e9b09b221e4435887d108220bc2f48d5f087617a429488411dfe1de43bf8777127a25443b08935058e2b94358858b0b2615ac18f843d0c49357e1eb88ba98ab1eac3d686c70f7d01c6038887e984b0fcc69d4bf99be2006a5e5c6170b42184a5c7cb050b4915de07a8c248953081c2bb84a894e72c142bb8b8e943f0bd41a049df81223c1215ec2af04c20c8a0e7c2bd039d1c3621b8533151d0af629a82bd15c91c166a9882e8b4b3cec2d246b78006169601285771d99167652b87ec8b2b205c52b87e88aeb0a2c08b83448a47206c363882e80e313d4038887a874717a43c781a9071b0b845fc41719bea1ce2062c53b0c2d01c629180711d3605c429f85a10b462c146fa80c5074609be6fa8913009e3a8a062c3eb09760314669417182e201c474d838d0fa609bc1d1cb431ea909be00d8e9b09b23d143db826f0b9e05ce3bb89350432085c76b4005800a05ca1c6c01b1ae105c6038846b02e239e215fc53d06d60ebc1a3844b071905c62218d2d0cca380a038c523035a3a6c26c80710fa621ac42081711aca217c52583e10eee24d415f86250bea206c10c8e80857f2f2c5a1881b043e2cbc63b417190fa17a4420858509b20afc41781711612217c3bc87770f0225ac1f08951126a1cec5578d6d0c421894299853503a21c320b8c5e90cca15d43bb8171074624d42d285950c4a)))) (q (q (ReplayFast.packedGroup 6 0x30c00e872d0e72160400f818d1d623b7c2e084d9083a180c3c7896b039d1ce60618671001e1ce4181863c893317042e684990b9d1ce606186710e5a003c01283010c7912667ad8b37049e395a00ec49907d6251c221873901c6007239cc4430319126643e800f018613e439686710b82136439c887910d60a7c40d85290b9a17bc3bc88bb12a21074684841508261fb41b5827f184a1264563820906751ce64d386708e5b003c0618799074e194439c872d0ab2006c7588edf09f2170426c887d112e17343bc89510c0a20bc15a881a912f0f4c6e480d88f331ce4061872d1dbe170426c88968e73030c3968559003600843988edf0b82071420e887910d621f414f88ba8e63110c4a383eb1d5e0f1a396c0c3001e15f41b6872d0f320e2c209472d86da003c2be850a8e13113c54045ff8af60c0431d45b58e1221022d5c0e30049030e27380c28b431f4c3f688fb1035166e20a8dbd083508fe20a83cd01da3aba0fec5f90e4d05e629d8a128187030c43d4121856a17bc4a886ef1aa60a8c28a8c7c818721ac0bc800f0242193c06185c109b216842418b2f0b560be431d859b10ee08fc0fe87788b57003c09085a1090605e406185c109b23b7c2d183b10b5608fe2e683d3047e03622d5c64f0ef21d3c43e84831222159431a45a38b8227cc76945a182422cbc2e0817909b222542e6877912e6030c74441fd8c9e07f443e4389860600920bcc86b001e04843278389001e048432785c109b213d40bc85a10ef2173c10c8b95136e12342d145a18242003c2d0864f138e1ce20fecf010aca18ea0bcc4f5001e04842e084d903fa1de42e685cf1682091c0bc864f0b823a4c4db8cb11b9a12342bd802483fb003c090864f138e21f400781210c9e25cc52489510b42276c2d5841d09161234012800f0c9e0c0410381fd067a0d045ba807b079916ae4a889db083a3c042b281eb03890e262418f5082430e2410c81208b470c1c46f45a1818621da090c5a3001e168406185c109b213d478587790e5a16d4090841d0b561fbc4188843110a0f5c2ff45b589ea1cb42d180c309b222542da88768e5b003c35bce0111ce154c50945ad9e8221da2d1c4d909ea16844e380c30b4516861c48219001e190432680c30b8213642d088950b9a1de427a85ad0b6b21f42e085cd0ef225444b985eb0d6e17042e687791cbe1cb22d6c8850fde20c442185b50bfd168600786410b42006c32680c30b5a1de44a8873110ed1d3600a83708e7321f44b984d913c51ade28f8d471caa3cbc6f687e88b4721ac43e85c11e16168c3bc45ab8b823c2c3bc89510b561ada2dac5b511091cc677a887c8e5b21cc41f882d0bfe1faa382c83710ce20341a987be8b5725442d546b790e620b465987ea8b57276c43e43898b560e245e58d0311cd160e6c5881a88cf17e46fb43898b56030c00784d91dbe0e242c184f50242107443e85c1070e39443c741218762120c79e846707f237340908015017e28da2c1c00f0712120c2d58f508713030c2e084d90712160a317c30d0c6d17461878024871321f406185c109b213d42e885cd0b9e16b41c48f0a8ba3030c3bc897310d6136473943899682091c00d8389009a37c42b04583912a160c2e645ab801e19042d5887c8b5b170426c85cd168213d47a28f0a8b57003c06186410b42006c32685c109b216ac7ad85cd0ef225cc6e945ab9dbe170426c84f513e63c2a2d1c9731d29160e3bc895110fa0dee76f83871866397c2da851f1aa6209c6f6882a86b720c443087b9100e0d4e0818a58829b170426c8b0882970abc1308c608187003c2b9814d0b422c14061814a869f045425b40c3801e07ac061848b0e5909be180863683fb340475183cc818707ac31d830101863aca0a5c00f029a16840a58a9b0ae623b431a414b829a14ec28a814b0b82136427a8f0b0ef2254440d887d032b3c7c65d418d9d2207120a6c00f0ae6053432781eb032a006c0c688c7004a281c1ad83c4838b0d4c20a418d801e193c137857303d6113c6fa81c5075207f40f58d950c750536007814b032a06342d1834f091a120c245801b09ea00942d2814d000616ac2c1837a8b5715cc46286368b47003c0c685998ae618d2140c09712d207e20c6c00f029619340ca801b09ea0a04245848d0b4a05341a78025057e000c0c680190b07027402283c701960fcc08f418d831a16b21a7c48d0916368a140c195057e0a0400d800f0ae60d3c20a8dab06a73abc1e6434f801e19040a5828109ea107426c85c11e161de44a8864d10fa160c1ed85948503065400785d11bea1ce411388c7091a1ada0cac4f5032909be00a801706f506b648d80f0832b003c0ca85730c9e0d4a0cac14b001e06b413785c102961364785877912a225d40ca800f0ae60a0431a8483112a0d3a140c4d9001e052c0ca864d05010d3e43e834f0b07211c2f78db70fc22aa440842818b823c2c3bc897505020d3e6c58c3285032e5c140426f8c82239c30a4195829606b4007837b013e003c137848d091615cc2868195004909be007859912b6241a0d6c00f1426003c2b98c29029a06b46e686350c6e12344628024835b003c0d68d190ae630a40a685ad031a23b458c85988297052c1a78b050a7e09ba29ec01312250d3e0a582bf069e12661378018869f003c2b982988297003c0a585a1069e) (ReplayFast.packedGroup 6 0xd141fe811a87ff0ffc20d48c58e56003c44d863f0f32304c02982170d3d22ee1a28eef01ce078244dc00f09ee226c007872b112e3c2244dc217156a003c3958897103621fc40285f505ce21fc5cf8e66912f195450e4053964e195c1418c3b0c26239c71080531be1173632a85cc8f33194c4df472b8e5613ac007472b899621f440d800f09b221ac698872b0fd91d6e125825d100a1684417474d90d61fb43e98d8b138a1684125880480a700ac02947398c9618e431a87318afa0e22395c4f710f214a4684878f0e8a30543e946d38496098c3d446d18c7218d46d0830f11b51b3612589c48d770e2c2b1469f8c7218d43678d9a8bab0a0c54545cf88860fb41e245cd87ee25ea2dfc3f712ed168632589b68a470ee44c185228a130fec39544f98b7e204a265c4f1001d0d7671f81ea831b092c3f941358826379420d400f801e21ea066c90f0eb500b62198db8803b17bc15a8d5305a638e2007c01d001e030c0168187019a132426c818d0aca38fc09a835d09f2142444a86170a2a155426582171eae206c2ea87790e9e21dc2fc85008a13030c016818d1c7e003c27c801d030e033420a835d099204d42b289050b821364785877f0ec2225428485a10a2a1f4c790887889f3030c1ae800f003a00b40c380cd0992063471f813509b2239c2ab889509f23d74284c81b1d7e1ddc43b85c1174913e610b800f003a030c0168187019a13240c68e3f026a24141ae88e70aae225426c8e850ef225d426a812d0d3e206a1ffc39706e1063600e800f005a061c066818d178a105420989050c7a3754367874d15010d76007801d030e13bc06642b394ba1ee20e9c86102061ee20c6c01d001e061c06684c911ce155c7ae818c80830104001418d801e030c00e802d030e03342778bc5089a114c2288905052a1324007863d0d9e0ecc0c6831714290636007863d06fa0dc420d83ff15ba03b40e9811d06ba022209ac44d03890336061802d019a38fc00e82b30da21052066c0c3005a00742e0800f09b2033409a82b31362105435d8f5b0b9a1de40c6881b09f207f44188255100d13e640d85c110ee17e46fb8840831b104c0c680211192185a1a9c81710221fe41a987aa826b191431a40cd818613e40b2802d003a170400784d9056626c430984150c8a024428486bb1136033440d86cd026a0abc2fc8df7104d03362e0889b1de217042e787790dde04d42fc80cc826b1b342e085cf0f0619fc3bc86ef12ea25cc418880705a604d235dc6bb0da300c40538ab10c2d1b3e0108f028d9b17043f784670fc91b26186863c8d770c3c31e42b3803a113420e80c3005a170426c88950cd500b600e80c3005a13e400789050a82132426a812d1cd613642e08f0b103620bc3bc8975056500b600e800f005a061e2238d48805b007400781f90059035e63780d6805b00b400e81870826141c30b40cd819a0a92284cf530789061e6988186857b0b4c52e42a186460c940e080cf0d9d061e00e88e70a92113420e802d0b82136420088950b9a206c5e2889b105e0a8416b8186854317042e6877912ea1e0c33f86ef0fda0af415789ff03d204b40de81830a122fdc150429990021ff43ef8c030f5100b600e800f005a07e63228c12829b170439340cd9e2e206a016c01d005a1cc40a6402d803a059401680cd03f2105430b8547013a066a0fccc1311ce183414c40cd801e007439884d9019904d615782bd026a070415041878b8220bc0fc89d902e9033644a877912ea226c20084fb10361e0c33f86ef12e618d431e82d1030e0c440668dd511ce183441781f98ef225d4159812d0fda1e0c33f819f0ef21bbc49e85c1057a0abc0f4832502da06f405981830542025c359868b10822ed442f418785a206fc39c8415012220bc09ac2b30fda06942e082bd055e0c940b682a10166061c36886cd0d921a3435d86d3026a07e429584be8e73239c30688c5025a1a7e41782b393fe1fb2016c00f003a1cc406184d9042e18f4187830d10363acc44a863d061e0c341688635083a239c3068ef9033e00943bc86ef0b820db4001841b0a1e00b4014809103060a8439c82b3104e1f8c51d87ad001209e40e942b38f0619fc3bc893d0b820abc15987e90fca2ed41dd86890ce61a7c01d810312fa09b4193847503da22f239cc833055e1fc2398c44d082a0634209809b06d6151c6d545a38a3214022d0c4d504422a040098148895f19444db44998ca234a21bec02d150a106c1be84148283180c28a84d50282323200ec87d003a132427784d90b8234c42d0423b895e18f200ec87d001e030c00e823b093213e42e084d90e621e6477f8565093213643bc874f0e720e242d1857f004a043c7a182090681168e76f8eb10a02168a1c4c1e507111e6624c85c109b215f41c983971dbe1564758801b112e17343bc89510c0610742094731801e007431a44998886251c7278f3d01c61cc211dc87d001e030c00e86390c6a079426c823b1b36009418180ed061e105420d841d0a0e006c24c877912a2148a11dc3970836104c0188316803b21f4007823b0ca2007406184d90e73170443c886b105e206c2948f131aa51cb676e86030c0e36bc29482b5106508ee43e80c3003a1cb40a6413984fe04e411d472d8ef225440e7c87910d6206c73185290bde180a00ec0c3003a156400d8d7110fa)) (q (ReplayFast.packedGroup 6 0x20bc3f682d50f6d17762ee881e8ea70e2443f47318a8239ac268450785222b22163c2c7001e1d4c28346ff9cba1eec73b8bda858f1bfc10b80c1058e19541c48ab30cae3bac1bd87311222397440b881f0f561fe440e847315962842488c37b07123bac06082c70cae2acc39880a50caa397455c88bb8f3a1c7473c81a183422012398c8250f8220e4407875d05791bfe1c480c1058e195432b8eeb06f61bfc052881b15661cc437f47998c2e0dfc2ae46ff90961bfc412475384fa2b22398c82f173e29c22eec83305b2177237fc7c10fee20e443482d51119141e06082c70cae0dec1c486fe858f0e24060800f143a0b1c45985e104f63c22163c0c10c2603041bd8389001e141c4d18ab50dfe0b1c75546ff956a3bac43f80a510362e7c55c450781820dec1c4800f0a0e28840298d7e8a0f10741c4837b0182003c2838ec3058f239c59381b903760a3416388bb02f5141e1c48eeb156a3974283891b13961c9c3b4879b0e1e399c1dd87c1006e1fda368c6530c21141e4098817102220943d58cf70ff10e26060863f07121b44060863f0c7223441c4800f0bc238741bd8d9b07260d8c4dd88d1072e27042094389818218fc468863903ca0e246ee85068d3f21e4464881a8a472e644b68d8e87130304007863f06f6178431c88d10d3e366c4dd828d051e0e4c005861315120d8a1bdc7990181048636b8d8a8183003c09080c105060e24331837a871321f406082170712210437f885e8713003c09080c1050621fc16bc64b0bc1030643e80c105ae36243f6881b0242003c16b892b0cc6210473187b7065b295c194c98313cd0b5e09080c1071221f41948e59065a206c007866305ae255c79142d792260b5a196c329001e244c33180350c6a178419682470e62206c6cd87ed072628a415d88410e2a1eda194c81b001e244c194887f10821fb440287b705760b9c01b824d12990e2643e852307111bfe1ea843308e628fc76b438996aa206c72c83888a470484007864b0bc21fb429182bb1035148e147824710821d4c3db438990be21fc4028b9f13510b5e42587f7101e24443e0412190fa148c10b881b105e0b5c291899907122acc5aa89b1135a21fc5b1880510f21f4c54387010dfe048449a8a76935b0fdc49d472b87b21c4c4f04523978a148a2d0c3fb1ab5148e29189ad05ae03044df881b105e2acc0078f1f10821fb443f88050e56299411a82490f6e16840d483fb0522016436d8d85046204b401984d10112044c42749bf903620bc29189ad13632acc43f887710f2029428c8dc4935b0b5c4ccc00f11371924676452385ae003c32f85231566226c5e3881b108220bc3f6887f0e561eda44dc52315662d5440d882f0fda21fc40282d30492226a395c2d90e55260607782530f4d148e007832987ee2a9216bc52310f90b5615783d5020600dc12f81ef13a6314416b82d512ea1c0419488bd03e6301a291c8411cc6217c1ea852292f3077c092851092d30a442f0491b907a209c42587e50f5e0b645d98be71301243e14487708eb70a443b8474d92da0af2060c0c110f91686124875a818303043a685a1121d244e33183fb17bd244615d824d0ea5243e331800f07ee243c2f38ab310fe0a0c1468e2c921f198c1fb85e7051e0a340058035189e27dc1b2474d90d61d3440d48b384e217823a6c5a10182003c1fb874d10f220bc6ad85291aa61e3c2f78e590d2d1d3606083f70bde21042d0800f10f220bc3db8529056a18143c786db0dce0af4402874d0c922acc43f8a651bce1cae15a872a8e9b179c4bd827b1b150af612982bc8b4303041c4c65f001e33b21bdc3f70bcd03be124824d0f59030643e80ef071216841bd80c1048e0a0c146828f103623ec731881b11662cec3c786db0e9923ee41f87e5108a27143e540c181de0e2432580c0871321f41bd838911f609c4144881b10be20bc0e787b7100a1e5433f8da891f7217c00785e507fa0e241bd881b105e073c3db87950cfe36a47af438986f60e24123881b10f221ac3f688df138a0a443e948df9082217c41787ed188a1eda1c4c85f001e210441787ed188a2b243db437b81de191c48686391b9a0e2443e80ef0c8e003c2f0899d06f609c472c8edf10d6398c43b851f1b710dee0778647001e17844ce8edf06f61e3c63187131cb209f46d340ef90be03bc43c887d108221ac5aa8529156600b2459c7f110121eec58b82bb049a00dc39e489b8d2e06a23adc1a90dce36ea395c25f006e046e45981a881df03bc5598e63023503be395875b051a09dc077475b90be2acc00786610bce0f4c395887d10fe398c7558e7916aa083c3938a4d0f3635ba395c00f123d175e14885e48997260c671411b903621f443f8e791b8220ba060c5e1001f003c395811b062a11342eb83c9082a0f14060801b0a8e3ca208dc00f0236226c395863f1375046e007872b113618fc50e800f09ee1cac007889b11a218fc31c81e50996046c3ad869f0a0f0c440768c110c7e23443078507082d232675488c592f2362a3adc8c502361d6c3f68e11105d1d6e395800f113623442b2863f118a132c08d8a1b0da218e416885dd1e6e1f4c3f6885f105e1edc3ad8c308bbb3a94422411b8996226c395800f0c7e18e44688b271876304c1818d9b072e0e4c20988e70372046c2ee828f001627041b0411b8bc6) (q (ReplayFast.packedGroup 6 0x192c63783ff094e0c5410d80011c261cd418080350c6e07645368d0100a1129e4c480250916367a1ffcc6f0c96000c018895b18fa122c253863508960ffa63ec64b18de000c018895b062a00ac7098735004a166c18084830c6e0764536c92314da132463dc559003529b61e683cb19fe29b24adc989004a122c4ad4c7585fe09dc0b04c6f8c9612346944c658caa177a62cc8130ff232b43d54aef95de209a628c515099e3ac21c1c3830765294e2f48a530c41313e41b82df101914fe0c8853f0a19059e0b3862298933ccc14c4b838cae184a4a7c94f10d124662a4861681fb0a2448c40c19706172c47280fd018130f633183f718792bbe3fd8cad0f5912de3f68aef10ed0eae54e800286630eac24085b7041a0cc40ee84b6988b060c0f34acf8bd218944cf8ae48e472b3c3914c4383fe287a620c191109e1442470cc3111c2133a61dc5e91e8d30d605286229863134c0dd84ce982b0a445914b3b85f218e258bcb3b162d304e1c5855e98230a3433084f30bc102a632b80a90c250576102815d02fd16d62da887c980f147c3f744cb88661f7c3d484cb16690e061b3836507020eca0e7c1cf10f92fe613d893297ef20ac431886710c228743f44be7849209443e14a439486188a016c85f10d621dc43e851f00592f8657b89cc93a30a3c3b841d39062074c4e84bdf8e1e2f7637d81a0921717a443f46bb8ac61aec48549158026051c48a454d8a9a2af25edcd891cb9266e20e8327093a266c30b4bcb883a185a5e4cd8910192ece171831281ff10d407f84a0971b2b8c3db4b838b9623940294b7187fa175e27b85d696833b0431c40c190361fb4060848310fe17d4559846b16812d962f785f51125014e029887a96c717d45e44b4d927a30fa545c14503ab086c0ea47318a8239ac79f87308d4f239c20a41d5830205f40ea8162873f040c12982bd0d4e2962029c8df073e0304235885f1082206c3f6805310fa17bc5458ab310fe2d0610b8ac896331984278892a95932e7c76b4a8b8bde122c246864b004a085c56483011cb221e431b857f1eb200b21cfc0c108d6237c40d882f073e210442f87ed105e206c060846b042e0f543f6880515722a2c3db887d161318fc7104adf850e2b7a55cc7190dd20af2545c4330d8e274e3c789a78e2630fa033c22300cd2636620871891bf03f443d42a7851a13dc2f340fd951603f42418ab308d6206c43f8b830f363ae446f82a710f9237e4208ab31b7e206c15d887f0bea1da43c48b830f3621e46848ee71aba14c45b28624915b1ba46c740fd951611ac42f884110360f5407e88ad10fe2acc2fa8b830d2e1db439b879b0f1e19f463488df011e316443e48df9bba2cbc43b8a1110f122b607e848b091a192c01283010c6e07644568e5904ee0cf2456c48b091a009407e864b060218dc2bf8877159221e4420881b10be22b43a98b0910fa3c6c43540fd903611ac41780fd073f21fc5598ca284fb1e6c64f40fd905e206c420846b0916123401281bf134e39641868ab910f2237c13e80fd0c7e286a07ec85f131a0f54047887d0d8e176c60c878f073e03e407e87130db623641dd8bed07fa00cc57c87d291bf206c41782af1082217c11488df0f6e21f412f810313a618fc4ba8aa90e02021a4d3c48d0916009440d882f1082217c3a9887d134e18fc43c82d50f6e28cc40d882f05aa1edc3a9887d0c7e0094114886b161221dc6d0880505a62b8c4644b098bf21b0c57187d2934f210455c82d1061a20146cc8aa50f6d26261808d9c915b192c246848b08d622b461d8b75004a192c180863703b20d02456ce5d0c9622b401289a70f7e18dc46b857f1dbe22143938a090e3620341e88277131122b615d85ef0e4e16f438d894507a201643a987b3004a1c64456880117b21f3a580c28f07fa31d256ec7c10e32203a564c3011573191c2bd8636956f2fbc4944aa989ee34d24b4c65309e625a2552c4f107fa2a92545c0c110f52a2610481430bb92a162e08c428d0f15b43434a4b8012292a53cc29b1719292612e8a48947317cc51c40a981522c9a4a5c5c1129529de55386128dfb197437e438d8bd20e32539c6191e0d29be5a68b7094970fcc69e4a4989be35e251dc6191e6103ae72e80ea870f2dbc1c345c384aa170a51cc5c51a7d28de2e08c488e9717043a54a298b823c2a50ec5eb156d28562e08e8e94271704749416d8b8205b2234c5c108d127de2e08df6931b10d44c649e58b9235624ecc5c117c11e2e2e0878a8cef170433b44ab8b822762254c4ab0951278e7ab8b9493c30f0c794494b8be6252a4edc3dd14dd272e2e08d22938f171467a41cb8b82072a4dfc5c1147525f62e0897c887b0fbc21e4107889e041a4ddc01314e50c7e2e0831e8933122424c43e58b820f92049c5c1012526c62e38bdc87d317041f449ad8b8235aa19ac3351a09268e2e08c7a9333170452549818b8228e245ac5c11169255e14d89ca929b0c744c045ff8c9e17fa48dc44d0789229e11488a69223186475d48bb8c322aca3a9c4330bde31922eec28b1b25141e01c8435183d0dee2a084d0858f240c6e78cdc8183030444b800f06f60b1c1c4c28915910b1e06082c706f61d4c1c48ddd042e206c72e8ab30bea272c45d8e6686f70e24559800f06f6141c755437b8ea603041638ddd06f6177440d884110be) (ReplayFast.packedGroup 6 0x19c446588731c69232e1e988ca966f3ac469e8d471cd12c6e0a0843e91432264691487385162c6a21fc43f19bd1df6442888b10e61fd4406824f13950f1e081825314b1050601a887b0efa0d2c01a83c7083a37d422681411eb6086476f81471862135426c85151e9a2db20a0c3c71bea067c226841d091a122c23580351142050459b8b3919fe00940df830103fe2e044af824706752e063bc878112a21cec646888b10ce2e043df48cb91962db259bc8a1006a0f1c226841d0efa0fcc47f84d909de232c5b688b1166e09945c24141914200d41e3844d1bea10743be8bdd167205041118bf69aab25f441b4bf7919631ba0a0cedf069630c426c84ef1d0a1de40018951028221f25eec8a1078e113420e877d07e62f7447f84d909de28a43bc895107b62fda5eec3f311fe13642778e8511971de44a88c8d10f922861e3848d0916103401243c78efa0d2c235889f079a22841f983c70a7a232c717821711c213645b68bdd0eed232e3be83c70696258446543c78efa0d2c1e6848b00560f1a6a4c88b0fe20aec40f4cbb9976206a1e3c34b079a227c1f98bf5078e106269fc95f0fda093c40243c7878e0dc20a5c7ed105e052c40d4b2196421f7a3bec77d006a21ea3bec77d043a34fa5afceb116bd34fe0cd877c96bf25cc4a886031d311df65af844d1d621564245844b0766107401a8d490002238c76f877d17860f4c59c82231a7d3526246848b004a2d7c2268eb10ab2122c22583b3083a00d42068edf1a921df61df801b11322f0c1b38b391cd200243be8d411905352620e8d4916722f0e44c8bc29a930fcc61b8d3f9dbe34fc7348dc91a8f3ac45ca877d14aa320a69fcedf1d6234f4004836909b22f0a69ecb9512be34ee3bc89510c06320a206c3090819344e26d8d1296bf2d7c10e819b16bd34d626d8d33919e22d2697c49f10cd06b61ed81ac9a473b645b64bc38b823b7c5e14d0587b628b25afcb5f1a0a00c60188e409a33226425f4d0580560f3267bc95103292d7e47285c1006a33d44f08e411af62d7c59c8ab10c2e22647624cf589160f1c4728ce3879a0dc471743c7802a0d1c68a419780860fcc1e341718a7e05c204dc413082a0dac04d8b051b5505ce2be836d032e05ca66fc41517ea0f322e1c8791036170c4024919889a2462663c671198d33463228678803b20bc43e881b003a20120d8c50f036216ca617cc47198a30ba663c879103600942e18da110090e6e1cd8878980f20bc43c87b7056a1464136878a975b1fcc7708bad163924566fa841d122a0e1a515c39d14552f9617d895e80ff193c20a863b0af216ac1e683c517ea01fc19f49c5906e20343fa882305a625b64338837138a2f944d9460192ea254443e8a69032a18044b6413f827e13424b6c89d12da08c460345c3905e170c43e439b8fda21f4127839a99771fb415d887c9967191418a4ca390ce208c41b8b990fe9320e43987f51cfa1f6a63ec0a10b3531ee41a801d101531be70b895e982b20dc15e880c950f18d4180867094db190c18a4a6992ea25441c38ed510e506560ca881110321f1c52487e08d9b21c444787d91042202c36687f2945b3b2c40b49c590463c1441b440d9bea062e206818a931f220c438851f111d25b64398ed11dc9256e162816c8efb222443787f11cfa1f5a0d6c8650fd239f43e740f18f2a1b6c078867f035a204236ec77d0dba3342464c13506e2166c00a8dac847308e43f440cd945a0334699474d849a31ca11cc2c504711cf60fa8131055e387a2ebc3f106c900d65e280348993010c001438384ba1e921b0c3f5182908e639e860a806b239401a417389160db44c7403586c2175c00783f50bca0a4411c80350c8e05cc1c188c9105d0d8611c863f10fa00d441782390c920d8442f438387e2175c00788fe86c308e432485d7001e0fc42f28247070618cc1b08f1510350d8672c84c906c10e0e11c86470c7e00d41c143618ff21eac3f0805d02060d822ebc2390c8e18fc32480350916256c1fa817310fa25b441988110ff61f8c2eb87c9049627143a6882c92db05cc1fa85d711921d36275874c919321e440d880505a62322457c043079505ce1fa8d3b009a0a240b983f5051222bc00d85e492b700d411c86490c7e11ac417895b1046219c40687bf07ba2ae24adc81b0993217c3db84c910091d361f88c9b0696112c34fc3b306bd01be03782bc8c670fc449d44c98e9a36a21c1c87d105e21e43db87d3103620143a68a8681e31e3c3ca86db0cfe0e0c0784239924608e21ffc823106e219c40687bf0a461fd211cc8e50472132401a83ff1c260b44028869e87ff08e41ff84c98c7218dc66c848d11710ffe11c821b07e2177c00786330f0a3bf2155c4c9105d08e611c848b0c7218d41cb841b05560ffa349c3f50d250ffe11c848b07fd0d86120896d1c6108e61b08e130471173e42e87b510060e7c40c44c98f6e217c40d839f1009129e36d858286c3110c2e784831de508e611c831507ea129c2f1807d0bbe28cc2ac8360894f177c4c283cb094e31ea11cc4c9062a0fc402885df0bc6156400d8e3504720f2a1c1c2c5045d0d8600d836107060f12264c035043a088c264892387e213dc2ef44c9852629a2253c5df09920f2a1ffc00f124501462758922806b31bc32583ff0002089401a8025091618d41cb8db2806b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x942bd800108d638f400b841d089e37d4471855b04023b7c26b85b30b62050c1ce815f0c9e01145cb895e808b1de43c089510e76211c6974017802a139c2bd8001044e0f340228e2f0ab60dc426b8017075e06d40a4407b802a122c246801d004a051c2278df5040201ec327830106821aec5ba415f90ca1fcc41085db111d056611d887a80f7005400e81470002238c20e846b1c7a00d435d8b39044601ea0a3c0150916123400e80250af600d411381470c9e081c0618aeb19c5051e00e8227006a00740cb8b39002a38f41e68033044601a200ec19b0039050659c807a826f051c26b40e38ab6391a03dc07b00df2084447883510161ef4037838680f731bc3bc895118aa0e1c6aa886680d3394c0d681411dbe31bc70b87790eee1e044a8874f11aa1aa41ad870506a6147c5058d530a0a1fec3d6829d11e90076476801d069600d400a8e3d0af6000c03d841d089e37d41e182010312057c1128edf00d2193c1808efb018616c428a887b1bf234ec5094069924e01a459c8297026e29a4372877918de208441a80e3101504de10084f502b204dc0bd415f861a057c0f3407b802a15ec03d80a78c9e09ba03dc01d1c8202440018015069600d471e807b1672089411080a7027b2084447898f18f5029e76f89c518de020e2d6877880f700740018c0f07e6089409e406987e601a4014c0891a1e002414a401d91da122c00a801d09ce23fc2a68c3107e637d41e68bf513f1007600a8cf5089e37d4100801d0c9e0c0419e834116ea020c03d83ca803b005467a8035018637d471e817310f610742bd823b00520c3400e8189000500a674d8029014d08ee6fc8a2914d21de20aec27900120572102ca4b052a0222014c3f300520f2a0b9c40d19e9038e15e87bc814f2ce476f89f318dd00ae0bd8ad903cd00a60198365001218046fc8779145100761028f1c802b00ac241894707d600540148cd2802b066c00a401b8a2a007200ac01b0056120c4a38c8914da110c4638015004a000c015848314da110c47283eb128e038c25a8651006a322443d88990442227476c88b0802b007c2bf8015014d00ae015821d033600ae015834b02e600d411d419389be1f5a0b9c01b02e623940158035089a33446fd83c103263a6c1a58899167218b21e0c22302e5064e43287f310421ef4405883505a6148a0b9c01b03260f040b9869e878300d4015856311ca21ec1e08b39069622821e0c02b07e600d41a5856303262264472800f0781158e0c9844d1966105401583470696006c01a8563013e041c44c8e9b167230dc43d862d96da1ddc46a87b70fda2014417881b00ba36ea2b1c91900310f061c08003001208842b18ed91425064e01580350696064c11dc8e510f6226414f8d22832700d400d802b091a122c66888e5047630dc45c844d07820f240c9854714b50f0659c82ab80660aaa0c9c3c1004a047c00181930a261044065423b889a006c246848b020e151c307862d14b500ae015821d0475173e60a88228477066c015c02b047637d4472800f186200d411d85cf0d761134472887b11322ce469146bb87e622ba2e7c02b047637d4472800f186208ec2e78e3507a6239401a844d1132348c43d45cf805608ec00d844b07e623942e7869f80420db46d945cf801e1a7a2b1c6cd11110f1e2bf8305950e18f211dc1270475029e00f88e5014d08ee21f802b847600aa172c8a7113a1fca11dc01b11da15fc3c2402b8056049e4b0819a802b0054009856314b500ae01588ec817f13bc706402b803615fc47283cd00660f141f98035017e1234245846b047600ac68a80031c123b341108129024e145426984d909de0c1405581bf078a0f4c5b689e30ef21dfc3bb878112a225d43b088d50df61aa403c830103ce07a41728b210f4d0b961e283d318c208cc6a481ab0b260f1c172880d13b21fe2172c2e5145a2dfc52c80d314b90b96433882316fe0b9452e43c78f7e27643d5439f90fa1fb44ec881a8477006c2bf83cd017e1234245802b04750de618c8dd70f4d08ee1e283f3079a2fd468a823b00050c163f98821111e202c3a687bc80f3227403c83531a8a1c1211dc0130d763b3205fc01b006a113448d8c6d07a60fcc47280bf0a7a258a05fc03319a202fc0a5814190ca208441a880b073e1ef205fc22116f101e63f487a70fbe0f1c3f1401b8282110c24183eb128e322453684130ab208ec592801b00420e9c25884b306ce194405f811900f2334a11dcd71028334c40a041ad8b9e20b20a0c8e5006a06b41a5814111062224438851706f23b243c787451a3105060d6834b11ca050401a83790f22107444c83050476088c71f8ead1b650c1676f8b5f0ef222c4758877d060a33ec646479191ca0de40d6834b1d6217040a0803508263ab411d877d113229bc6828ec486f306b41a588e50282113420a8413164a1e640108013150106b60a081ad087e37d4472800f18610c5e4b687f4835b00d40d68883163611344728ec90f221d4476f8eb102820c5c68d823a862f00d40d68883163611344728ec90f1220847298ba4835b00d458d844d083a23940a08899001e06b41bc88cb06bd06b658d844d1d62113c4728141006a106c09a8317014200a45e18b391cd2292c0d6431791ca050409a841b006a226458d844d1dbe10746d983171c7e038c11d863b166e) (ReplayFast.packedGroup 6 0x2254235804510f21364270882f0fa6085c0a2880504aa257c3bb86fb03420a1400481d4808b006c10b8e9b006a005444a846b003606fc40280930f021cec114885f105e040401dc0930eee1bec1e8805f0e3222f434e803b1445010e43b887910d6226400a88950039006e43d8e9b11ca217c3f68877105e006c40d4035802a2102015c1e9188900a643b802190d600766748b6c803726cc5d28776802f062c4734015802a005c241864d1ea1005e00a80170ae600d40618045089e37d4582801b0c9e00aa00dc0451bea005400b8573089e2c146148759008a37d400a80170ae6113c5828c29083a006c00e80351c7a011c0348003004218f416880e7061e36d401481468043170431e82d101ce0c3c6da889d00522ce41ff8c6f0ef200844a88c55108e01742f787f880530fcc021802880d3005c01a80150186006c02285731bea113c582802507520db40d84047802a15cc0b840458036007400a80170ae6231c04d80248037005400b82bf0036113c0344031853e257a010c7790eee254446a8241101a1f7c52b87f88037008400a8e3d003a105400b85730d9217fc472801f1d5e024415f83c9008a0274001801b0b490086472801f038a007600b848b091a008400e402b841a16c2010c015006a030c01280150c9e0afc2b98207060200ac2db844f1a020f341a883c8803b12342458025002e0054018848d003a309408f8017002a0afc2b9821b024e000c02383c900420116582801904022df200ec017002a23b400e80319bea102c4dd401d802a00d40618017057e15cc00e802b020e005400b8573057e00d4061801d00563684472848d09162ce408f80210006382428984110556032a015cb05003208042d8401d806a21ec2468015002e0074022811f1c7a23940188631069600d4061857300de00840018221005501be00a8017057e01a65828a5e808b37ec0838b8f000500c615f85a70402169400c8003020e047c010401d802a005c00e8df5081626ec476402b852e2ce45f287790f0225444ba86a900f200cc06584110a26077c0ed85150056065443e4021813a317a00ec8e5006a052c43d4017802a38f401a80c3002e00842ff864f003a0d2c1a38044803b005c00a80210c9e17fc01a80c3003a37d410689b91a52009200ec017002a0084327801d1e8a14f401a80c3082610545638031047e14dc1d7837f0b720d8c107800a80633d1400a864f05f21a6c31d83410016167c1b14021803a085c00e80210062086401a80151c7a0d2c20e8069002e00740108031043200d400a8e3d06960efc061806f1d5a15ec2bc841b026a16ac59e8d77048e21f448a878f12d621ec03dcdf9116101be00b801d043201bc367863c80df005c00e80210432166c03780a1033501be384859a806300846fa844f003a00d400a80c30062156c09b4031803a085c01a80151c7a00c400e8f4500421074034cb3900f601ba010c01d002e104c0348b250042008c0188b57042e0c42034c01d184a005c20a8413006a00540618e3d0a7a0f141e683d3006601fc2bd85791212238410b806880ff005c018823f0c7900c610c801d802e00d400a80c31c7a00741a58347006217fc3278045808a104c20d8df5041a26e401285ab033a0d02022c64f1d5a2c941d489b90b5e08342b04031803a0d2c00b80151c7a00d447289e100623ab42bd85790826106c09a85ab083a05640a480091a1d00c6472801d069600d400a8e3d002e00c420e8045027a18f2022c01d00620efc227841d11ca27841a58017006a005471e863d033a0474022824300120562022c6cf11920502018c01d11ca005471e8edf069600d400b8415012200c459c8b5705a2011403f808317c901fe0788864808b0c5c4474031803a23944f08d7a803b005c01a8015018638f401888e5003a193c4db80450af201fc20e8df5041a00941818edf018603b459c887b10fa04fc1bc895e827f1de43c089510e76180c2ca85150b722bfc1a040ed82160d0203fc015082a01fc07681c4808b005432781eb038a37d410689b9004900760188017006a0054061801d089e37d4022855b027e135c0db800302be15e41d485b282bf31f40124045808a007420e88e50293005471e803516723a6c0a488831042223c7928ba50f1105265f2877912a20e1c43e413d85a22ce409e8be5028f21943f98821111e20d43de8f25198a2e6209ec7790f06254433f8c55070e328a022c01d1bea113c01a8015018601142ad813f0d76000a022c01d083a239401a8015018638f4022815881e320d45498bad0f79029e185863c806300d400a8e3d002e030c011801f0af617fc00e841d089e37d40188edf0d92029c1be859b01223abc0a08b39027a156c26b812d02863c6443e884701e21e3a09ec07b0279050608e83f30409029e018801d0896007c011801706e236ca03dcc6f0ef21ddc4a888d518aa0e1c2e7404587e6100a018c015002e15ec184863c803b10fc00bc01d043a0054245848d004a15ec0538035002a007400b803104460004471841d069611ac71e81410062113c49380151c7a0074000848b091a0094471801707860efc2bd8035005e0d1c00c82010696343c0448a4b06b20d5412385b30a2a21ec6fc8c83008a22c2018c01d0062005a022ccf70ef1005e00e821d006a007403d86bb16720054273848b091a)) (q (ReplayFast.packedGroup 6 0x22544728035100a2db43bc885f0b821ddc37d80f10f0619fc46a877f0ec2170442f882f103621e44028f1704aa24f45fe8bb501da0522010c87b005200540108017005a26dc327811e805b005c041800f004200a400a8895008e026c01a887d005a029c050895e820f177406bc12302c5028642f88051036316c12c87ed01421f4a053c779127a3632016c5c11dbe00b2050c20f1272086c0b1409b908221e444a887d10be026c0508877112a350c3c7896b12be2014123825904b61f4c09387b68107005400b80210052210417c887d014e035c10c888110121fc4127808281af193c31c40a7802a225401088410432028669f8585020d026e21985850b82226433540838bd627da037c5c1189900a643d8029006a00540108895002a398c4e785b48053087c00a8021112a00a404d4069902605d406b4029802a22540108029101a1fec4038f330bd627a410c87de8053008401a882f04aa01a46674021802a225400b8021120a020c0298029165e3a6c440889900de04d2014c015112a005c01089050b0a2264041802900a5020e3228b3a804321ec0418021103621dc2fc8de7105e005405088408107087c010c87b00421adc43c402190ee00540108841103620bc0418804808b07cc28e858c80430864417889d002e3a6c00a889512be1dfc3bb88d5004200d442f86fb0ef224f43c1867f0ec225d42c28047008a136427087ed100a1f4c07880a7028204fc1688ca5150a07b40a3413f8c7a0e5c47c88f7027e105a0a0c0170aca15a431e869505a224bc0a04045913a3a6c00a889512be1dfc3bb803510be1bec3bc893d0ec201140a2895f0ef224f43c1867f0efe1d843bb86fb100a2ff4078813d0a36052668e814793360ee20a2c805028a31a43f6414581e20b6c45e813d0a36108209ec58d0b16302468e4045802e005444a8e9b113a257c3bc893d0efe1d843bb88d5006a217c4ba85650ad21fb440282dd0a0e1a54497813d008a18f4168814182aa3482022cbed008904fe1d5809f0aa904f627e89f68043005444a858511320082053c581014e009200ec4db003904de28e81f10b19020e2fc808281db0b4c57b80ec826b1de45b6410181b622240c9886e81b72d4c06d87d8808f0054060804681af3b7c2e088491026210c41387fd056a259412a87790eee0b243c586ef11aa149429382a501ae0902023c87b002a011c44a801711ca04d4080412780122a2a080c015002e011c4728841024e003c1e388791d36225400f802302021e3c4b58e8312be138412387d3060a235c0ec817b02fe051400487ed07ca1eda093c01711ca00540238895024e04d62bd85ff0d92026a093c8e5002a011c44a889916da1de44a881ce823f225424941078ef22544080c85f10f221f46a1887681e311d461c40c384aa228a023c0170186041c0238905105d011e00a88951d3603c400b80c31132041c02381f9105d011e43b801500a62db4023877881e3005c0618107105e0c243228638818715ec0618641020203c2083c01711ca003c083811f003e008c2bf8541160e2b340cc86a6823f005474d803511ca014c43b881b023e085c402825508cd047e18e82fb08cd041e43c81bf002a225474d803511ca005c0298899020e15fc364885f16da1ddc3c1867f11aa1de449e881b100a2ed412a82d30482017c076c0ed1179041e43c8015112a23940298899005104060eb89bd0b6103c62bd86410c7503b65fe8d1d0ce60ac4191400583ea001200bc48d0916005c01240a184c227da041c25513ed005e00b807f802a030200bc07f006a239474d885f002e085c3f6801b8ea6206a00bc017003607e443e407f806a005c472801500a6006c0fc8301112a15fc235885f00fe193c10380c30b6e0cf41ce824700621e0439d849f086621f203fc31d037e21f4219881b0bde01b45b6895f100a136444c824704b62d34583871b0e6e05a4250805f01f22b6c19d80ab03fe0062036c4330ef21ddc3c0896b127a1bec39d8aaf077605a403f84a08037005400d848b091a005c472805300da030c01a88950b6a1e3c4b5808312bd026e41785b518fe201203cc2a305420a92036c895198d006e00b8179002e006c44c8541159a3d2a01dc6d9045d006e01a80151d3622547aa882f0036085c00a846b11ca014c42f8b6d0eee1bec0b4823d0f0619fc0df887905f61fb416a8c230d49006e417801511ca014c40d885f16da1e0439d846b02021ddc37d81690ef21e0c33f8975037e201412a82d300be00ec6528a84802f0054060887b002a225400d830108d6005c2bd864f040e030c2db839d067a091c4af885f0f021cec60084a2802f005444a846b006a005c43c887700f2138442f887d011e1f4c6a1878f0f261c4c38e896b0e760eec0b48ccf094200cc0368059048e03e456b87b680f3024c3bc895110be350c43e406f83fa207a00bc01b002a2254482889916da1de443b801b002e3a6c023c1fd1035005e3228301002e184a00dc0150182005402380530036030c037884100f2333c041c82f1302095413587b7100a05743e9407f81a201b456d40798ef225442da406f8d6e006a023c87b043200544208047199e087c44e404780360054023884100d31de442f893d187e21f2023c309002e380200dc0150182006a022cb7f1519010e1ea8816803721ec021801b002a) (ReplayFast.packedGroup 6 0x21e403980df163a129419382c319c10bce0608463043221045938657071630b416882f305f22ad442f88510fda21fc23785f30c4a1e743898e3717190f0e2378a50873f0fb4480839e878303044208851145e10745c18e4880eb0f6403a83d0877f39c4725434f8cca0d3a05fc34b017d0eae1ef87ba873f115469342f785ee00921cdc7b5195a200a1c3c6fb0dfd0df621488ee86e30bdc1a0436f822e0fe4439435d8c322d6c5c98eec86b7206c4178805057a1eda1acc64b12550d5642a87f10f76218c44583dd08da040c21185ed163e27521a9cb0b16b10d461f5889e82330464258433b87de07f2198cdd10eed0cb658a892119c90c5e41c801510510c16142800909de2a2a16ac62103a21892164c3db09410afe27682d6856313bc4b842ab893219244c482a7804a121c6cf42a58c22330c2aa42a1901e2ad468b429d8506198c2f3429789d61dcc1a58051179e0da42568c9a852b0f7c4af426f8faa09ec403426b8a2214341cb836e84b31b3c31b83990c71094e141894284871edc43f880513b6217a120c6290b76189a11fc63f05062c9c2ea867516120fdc11f833f0c72031c5ba423f86060c0467f83450372084a11dc52915a1089e2378c9e8447149c1658ae4835f149454740b9846608bc05c81af0ded088623c8408843b170413081a8840b083c27a8ac284071714672847917d508062148a3e833b11cc0ce41ff87e205ca08dc2df0492046a0fec457079107e61f58457113d07ce00981911bd507c632d8b128333219c0a2819881af035c0c041498292333a0f6c25518ad07ae42584331125079e2e38b9f1329078633a8b27156205620efcdef1711076e2a5865b0c210756407884b0f8220e441283d9157104660638118839f09ec59141c58cc60fdc15341bf92aa22c20dac47308da203c00a87fe83630fb4669419d87ba06720d6c0c116b50676565899683371e7437389b083331efc41b880d1092224c42c810307c611bc4bf89ae832f11e43ff82df1051065641b8429104d064e41381030f5d062e15a86088313108c20241878be217cc429417b80ba17241ee8cda82eb14ac6b441738cc225ba08dc2c5023503ce079815e82e300642aa8abc82733a3409c875882c711b4428410785160024083817e82bf124400a849482b30e2c232414b82222be20a4c71102d1051e011801f040605fc0f0833a828b2bb443e414187260e6425c412b8caa1842091c49710b62d6c2118680823f0b140fa8c8b064503c612f82c508521c52076c7f91a121f7a069c0150a2604ac3b78ddf0046007c70340b58fa6352c7224039807202d40b640d181a6034412040a1999e2102041c79d12d6024c420407f802a21fa03cc3d7104d01a666a879c806b145c67e8a24802b01fc00a887a802f094c3de4015806a005c24180691b3e00d40348015002e120c2cc8878808306e41a04015806a01a42008015002e239407880790082262408f40799b42020a034c01700d22394328881b014200544208079199e029e10b82fa80f317bc09f4069802e193401a8879002e194432188e5002a1004020c4fb10fa2014417884104aa333c3c1867f0ef21bbc40d85ef056a0b4c61782c900f100d643d887711ca005c24180ed006a003c03480410af20cc431d404180d2048c2fe88e51dbe005c24184af0bfa0054420881b100a21e41eb839b13ee01bc12c825b10d61f4c3db821b00823912034c8e5002e120c0768035001e048c2fe8edf002a18d46e68393108220bc40d887907ae0ad428c8c0715e21e2c3c7826b12d61f4c6f48762806b029c472812301da01a401a413f8b8227ca01ac083105e00d400b8025021e0d741818805027e091c12c8343041e1f4a09fc5fd1dbe27da08fc499004901a609188e501da029c034808381060092034c015002e120c2fe831d023e1004034880507ae17044b287790bfa3b7c3934069804a01a4475810d1325047e2c0863481db21dc07680170c9a21e2076c8e5002e19443268015024617f40768217023d04d6358858e824f14bc62e40a7802e120c0538135024e21ea09ac30d0c71049e00a80170906029c0918127001e04d45b78841103621e440283d70af617fc31d882f03ae095415a85b10a2a1e2a09ac0a7002e120c09185fd002a049c2c280ed060218e2093c0a7002e120c1848638824721f4078c187002d029e00a80170c86194432680a701e2085c09188df0fe5048e00a887d10f221dc08fc51910820f5c04e40f1843e029e43d8015002e190c328864d014e03b642083d70b85029e00a80170c9a194442083d7043222744af877912a212dc050c0170c8621f2041c48d152d005e00a80c1002d014e47d8812808f172463540298b3a21f2010cf171d4d005e00a88e500a6239401080170052011c2be8cd90c6a028417f80830ce1027617d839e81070db42be869f083602745b94047802a00a44728021008e005c050808305fe00b444a884110be21f4731881b004a21e42f78b4d0ef2257c5b6824709c21f4c6988cbb0fda181c196878f0f6e1c4c032810b077600cc56b4083802e011c01080830143005447280291082217c43e881b100a316c04dcd310fd9020e01485d10c7a325c31c402d8c9e1cca014cbc50042005444a8029120a1cc444e895f0ef224f442083b9083a1b7a014c02103f200840bc8899002a))) (q (q (ReplayFast.packedGroup 6 0x1f6c3e787cd05a629e43d2440b969e1eb43e482570ff50ece0fa81de861719241c8830b06120a9a1c8c6490c7218dc2bf842086bb1c4c3c785b484c70ecc1c886cf1c45086e43e8805105e2104724851d1b8d02d605a888c83bb392442041b1828a2d6c6f180ed1dae28fc0eb40ed9cde05144d040b5908a102c42a405580aa086c3ac8054809f06c40ee804f0ff203b45a1878f0e2602d20eec82510961f043ee87f704c600dc639404f8b8e2d0c5ae804f18661f841ae8d6c8363224c78685c7101902d62e38c48813b217c4d187b680ab150400088e50a2a0054559881b10fa21fc65d8e79159e0b9c5e288048003322429c8879000221ec05a82470002005474d854111ca015442780ab0a2a206c420887d10fe0f5c0d88e8309c21f4c69887ed013a342413381150f1e1edc38983f9197e2be20d8c7790eee254449a8cbd024e311c0d840b58a7221e4000887b1082335c00a854110fa239440d800110f63a6c02a884f0156145430281271aa6311c65d882f03ba1ddc3c680b483bb005443f8935197a06c646c8bc1155501565b28b551045013e3d382350f5500062a281dd009e00041cf80c0809f213c02a80c1009e06c202ac84f018210f40d8854503ba326c02a454d87ae28c229ec11707f212ca28fc46f1c95124e24b84928a37170426f89f48a030bb457b824080db0f6c2e0877700da24d416a44f9924a0e0a1e1c4230785097e128825e86ab012c4b1425f8262097a18ac4730e1e24f438989350e6e2abc55682d51809097e0d482c50ef503961aa8832809b013407241b598ee3c4456740ef81de1ea43ef825f0ff504760da880080ff0d1419e80e719fd00d6060803500fe2784606407f87e2246a01ac44d170620bc43b807310f20fc403f83150caa11345c1821900e60f144c28e41013e028c5fa811d1c0a00d456986f2806b086403f844d078a390404f8e050fda159c01a80778de221aa01ac985043211341e28e4117ea01dc18a865500fe027c70285e51176136427b87d10f9e11cc01a43838706005443b85f110fd126e41885f110710c5618a80c0870721dc2fb885086e32e8c22f43638d9623021aec983180503363f187f1019a1faa08cc14107260462195c701194109a613487ad07061e9a134c26904c6097c3e442698fc609a43e142fd904e20ac60187ac84f709ec43042b3904e1eb43f1849b105109ee13d884281df253407787e284f71ee44298e370fdd08463db885110be38dc3f64161804a019417e816083af13e442541d58a461c9a039c4f10ca601cc30941878b7a25142c140738da2154c29d851b0ca6270c22f81d50b2e061c31b863501ea178419581d702be08440398d3704b1061e368853b0aa6239c22f8653083a177c559818710b6221c2fb827a830f061c13dc84107a628f20eac6d10aa6117c473851b0a76270c32985e106c625a4039827b18220acc5ad8ab506ba0752159c6d10a76154c473845f0a36270c1b180730a4634c432985e104f630444b485df07a6091c20e851506e214dc07a85651cb21c9c34786970eda1b9438d87510e5219f414c851f08d618e416885010565147e5778c591992283c5998b4681eb18dc07a863486c734c432985e10a361b4429d855313860d8c1b88aa50a3e14de012815f0af6243228fc5530a76154406388e7083a0f94149821f061e3374235885110ee206c2c18bd30dad0f96181834086e32c3448143638da234c41f28ab50a76146c32985df0bc2154c22f8551018e239c4e183fd16b6002c149851f143e0dc401283a906c50f96368853b0a3634c4329855308be239c4e1841d12562f1c3f68b5b07ca2102292c0f50c6d148e40a881d0bf6214a1e0c3c10f6d147e775876d0ed21c7c36b851f1602160a28fce5d0341147623c88508a37152c36845178c9635ca066c5f109ba145c066451388ea18da282c3f9022e3492243c9b7093214120ecc2ff14c6126431b848703b20092283c11707f212ea07dc4a101f6127a0acc61302b21842225c6570c262c9c263854908951416243802489fb1c6426bca670e3512de5d58473002a1fda256c63f1465080e02e82028093012464744a58f3a1256373835a8927124c23688548927005473b449189da2882246c643054910862438420891718fc244c6390c6e120e71f84758732057a233c6490bbd1196374817a88c70cfc1a281d70425112e064828315be2d42210c4890049106e1f888fe872f34341cb850c82470f7409144118caa1422206c3f70cd9102e3dd880900ba0f6419644038fce1f8c3fb87df0fca11e42148dc687ff24dc45843cd8f1e25ac458431b851e250a179cb71146a1e9a039c0c108c601cc31f82f3043210745ad8b711cba0c6c1e683ff104e20f43d78681043e1ff21ffcb5b07cb217c1e8c82f12ba1eda1e6c7a70fd21f8c4ed821f0fbd06b63f187fb12521eb2039c3cd00e62aa44004073879a06b403982f3043210745718aa90f521fec4ae87de879b2b8c0d680730432107416187ed078f24a43db438b956218421b1c9c106c50b0e3f487b313ce23cc65641ad80e60bcc413883d083a2b8c55487af1cba1a043fe407381822ea423582f30182118c10c841d035a18d431c81e505a20c2c012890310be2eac0398b8c81bf11b43d8407387c613dc2f08247006e300c4178717127a040c355867f0e6e) (ReplayFast.packedGroup 6 0x1ce42f18cef0c720cbc1d38d9a810304840ea81e50c920054677859b01ce04ac040881b0232139472c8baf030d04661fb86491b3638fc3678509023102060ea812103ca039c09583f70b36192467785e306160c1c2a48d9b05260e9c0a084b10102116c22040e787ee119c26c864919de075443580e70616241c1c183a70962107443c8d4110f9039e32483f70bc6091c23384d90b3633bc09081d503ca159443580150612139418880e709720e7443e8b3f05560fec43c84cd0a522afa184c81b1b3616944bd86ce83ab192431c41218c920c241fb812101fb25dc4bd85e3050e33bc07e8e5910d6091c155801506b621f43728cc103a90aae40d8f17105e0aac43c85291aa50aae15a878f0f2a1b9c33f8879064607d43e28a5d0f49048632485a70612206c2cd82ab061e38cc07a80250602396418683830ed20482186c64919820aae2cd83f708ce13c432485e3048e0c2440d886b0b560e4431a842110f20c343e982ab0c920c2400a887d167e0d8c417430d8fea1f0c294830c8b571924184859b07ee119c27886490bc6091c40d85a510d5169e32485a08b4b1fb443c887710fa1e1c3e943098c6e18d418484208b4318d431784208b03091c2f145498c9232da095c2190c920fdc4bb897b04b204ac03984210c6a29dc2a485808b3f32bc3db459d8da61e9c12b87de87671ec401b883a861b1fc4180830d0fc60ecc3ef459b87ee13dc233459981821f946ec87e6809b0a14026459585c62bca045c4c90115162e332820f0b15163622a8d2c8b170ec46e54583885e2bea2b4c64d1536108431a43db87b62c2c5484563926e08422b0ca411351154e23f8d6087cb108431d410f821e0f922a5c24f05dd15162e08bd688fb11f417186248a770b14654452383ea040c3b287670e7619fc251876b0d460b045d943fb87f62692280c4eb12e1139615383908917139448e448788da10a43ab823a86370ff418d43f587ea179221ec3b107290d0e08b827506850e5627a8a9884db0e5429140559ec212aa000c5f5103e18647758b931222113402a88170c2e33c440885150002151c40c843d09b61eac1368d3280ab2e4c48885f5103e1864775848714fa145402a8d131031121e22683d307ce26141aa87aa88f7083c1a7c64f05fe09cc19e4115841e0ec427a82050b7214ec2a585530aa2270c1a78115073215dc7158340887710ec2a644598a5a04cc469441b85c62aaa170c56b05c2188a205c261116a254c4604403934e1e721e7c23b103d0efe23b80d509410e5600a8eea86bf200c26d880886bb29843c4893504250c3e31f8636845b309c11640218042206a17ec5c913190bce2e38500857f01cc24542638c320efa08dc5c7023508e675b8f2c833b171c5214123833a048a10dc073047d047e12e811e842b171c5b142138b8a339a0c5c5ef031503fe1f180fe8423171468b403f9bba00d2001c03f000500be017800283bf1ebc3d88ca90f7d07163e684290f9506560ca88288233190c08c8c1682d319446d0848681e3012c22c89aa81bf002445b40d788f6017c0b4401f80aa213c2a285410a721454698804301a6037c0eb887d09da03c41fd8291122616840898009003d009e23c8a50803f009c00f821501ae3892078c3f7038a073c20181df0436216c3e080f11071077e42587fd0e46209a0ebc5150a820154698804301a6037c276889a81bf037c072c8510bda21f206fc841028a03940eb86030f1e1c4c3ad8e5d077623f425b8c0301bd075e42c846d10cd03960a28f2b01ca21f20d8c78f0e260842072c1b1028a03943c7871317b60ee2072c85f0f261cec3c7871d028a1d6c57780e505e506c60a2828d057e378c43e86031082217c3c78713028a2a8a072c0ef03be0394109878f0e263692072c0e51051034e02184ed0835010e021840b01a503b675c881a81a7150443e8d310fda034c02180550a8214546c4884110a207743db83291bb1034e069887e8087034c11c826310fe145402a854101a6378c11c804310fa30f4076404f8cc633b2021c2fd0472034c55a8d3100aa150429c851509d623940eb804f12262d0c6e18f0d008606c2027cd3111ca0bf406980550a82145402783f7061d013e17e823901a62ad4698804e861f2ad472e830f1b85013e27585410a7214542ef8663168623940278816861f06c443e42fd8472098e27583f1069627441af423981a6098c11c42b3989e224a131cc7710fd08e629c85411a62034c427823910f201546f1851510fa086c201885b0fba203c41c884b08522f9c08f423986961dcc02883f105260f3c33641df8fd21ecc415803704710396568898305f9034e27580d304c60c3c69880550a8214542ef864b03be20a441380e51055077e0a2887d10be077c109c60b15a21f9a0efc78f0e262a8c42040e5906e274c56840d3861e151429c80e50c96262410981df0e7226242bb802508ea0e5406941df8c96250428b857708e9039613183fd07a62f142a08055061e34c429c851501ca2394134814506ba0acc0ef829884c7102c13145438c962d22205cd8906cb13ac1f8834b06bf002c1b24263861e34c42a1853900a2192c27583f106962fec112826306bd0c3e324839108160a9e6d0830f054d102e3248a331a620aac32483f718f10e7e22c839e83bf102c2b0887d03ea077c40d45618f8e)) (q (ReplayFast.packedGroup 6 0x29cc3ce871d0f3625445778183032607143cf87610016031c1fb80a503ea146456a858e8327214c21488428307180c15482df016a29844218cad0f71031e0528383028a066455a8b5b14e61e743cd87130e3a254406386ff14c22182021c4eb006a02c40214125875a0d241b440b1916610344c5404384322ad40548035008613ac26781830182002c43f881b024a21f441780b10a1e0e3c1b383f715da2d6c6e040b18aca0e4c058836707ee2bb20c1c0c11a1a0d5a092c81b0182060c10b887d105e21e46f182b50fa607d43ba8804815300d427580fd0152010c06084d1099e0d2410c826b12f2008e09280231a1902a601a80fd09d6010c060805b8532134201ac87f09d634c406082a1014a0e0c13880a916b600d472e819300b6213441e88fd0f2e084202dc05b083e215442987e707661e5c508405b84d2211441388430f961f943d7883b17a228940fa810300b610943d087a30a461cec33f84a3176e266c1608312806b03041388b5b10fe13ac69882a1014a0e0c0548d8910f22ad4539879f0f461d8433f8287051e00d441387fd0f961f9416f824b03ea266a01ac41f006a214a147c861006a20f2143c271015213ac69880c105420e0c6c48b5b10fe2ad4539879b0e4a0a3c143803510c10a861bd854105331d5426783970a210a3e6c48ab5018209c45ad80a910fe0e0c539879d0f361c4c3928aa3050f101441d419396b6064c426883d0f661fa410888e913cd064e2e2862111d2031e72e86210f421cec25083b9032502a61438271018234c4275887f0cae2c9c0548b83124a13e449585570aaa0b4420e80c7014a2d6c55a862b08c61e7414787130dce397414c83b90fca363c3d74291858620f2143cd31103609c479a887e84e313ac32a8cec83df0dec2a081e192f2133c686834900460494135417b9066211442a82c5085211e452941678cbe33ba090c0c11bc503f60b383b501fa07840b380fd10fe04841da84eb12260304426847302f5048643c8167076a3624060812083c3030442c416790fa13ac0f081ef122621fc0148d8907fa0e0c13882970ee60a441438807106237cc3f787d50b8e059a143cc8907fa0a5c43c84eb122600a46c482870ffe1fec3ef8a1d0f1224d4150428790fe00a4143882f0567171c16f8a1d133e2a0a143c2970fd909c643c80291b120e0c3fe8843104e171c28c82df15061e6c4a888bf121e16620f7c1191079078643f88790052362424b811901821ff4424883b108614641e140fd90fe03f4237887d02f7362475b840304c503f643f887901fa05ec214835c82f721fc07e80291b1213ac1c18bc910ce171c48982b303dd03f643c8d8909d621844428807122610a42e380fc806b00d44288d8903c2195c0bd887f00520e0c4158d891002171c16f81ef973e2a0a0f0c85f09d600d44288bc702f721fc014838308de107c75b8a750c410466028811913a219b208cc0510ee619b4146836481eb0a3c1fa4029814a21fc014887d03c218fc2ef83fd014a21fc01481e110fa18fc2b288d10bc203d4040885f023205ec10c8271050d05ee3db80a510fe00544288565005221f418782d10102217c3f6817b043e0e44402417b8fda029443f80810aca078442f802910fa18fc2f08119105e1edc2ef830f05a2206c0f783f1108104663db801510a2091c18782d1125a20142328d1e8053029443f808110be00540f085650bfa0c5c42881190a2e0c1c188881b100a00a43c7871d061a05ec3db430d814a21fc0f081190317192c08fc28f15c104664178879014a21fc040885f002a0c5c1c1887710a2146408f87b702060f7423684a10e6e25440c5830d0232206a08fc32f16e2047a197c1e107121fb208fc7d310f220bc052887f0102005418b85650706275408f878905a21c1c00a88510c7a11ac202431790be108c428430d93aa28745b4430785060b5a143c25902bd016e2e2841b1242016a10dc4730b8a33cc250858916ee1e3c6b641e1814a0c342b2838310fe020431f88d1061e03d4183815f1cb221e443b81e10d9e08643f684f7062e1b0c3e941e1861a0c1c402887f0102217c2b2830f05a207843f682870e421bac6c7821a850f00d4428817b04370c6c3db41e18c7e020401a821b050e12440f08675164e1a4c1974391915a05ea1b1c7e70f4e1f7c1adc17b0dd22972197c45f037201fa183c87f061a18fc50d830d0c7e2aa4183831789d621aa183c30d0aca0c3c183881b05fe0b4410b87ed04d20c5c44087d50e7a20c218bc8790fa61b74417430d861a21e2188c2ff18a50c36275887d014a13641c1887f10d60054040885110be108c6a0425f905e3adc4028c7704bd0c2e32a8cc086132004434894f11850aae17f8cb883cb2c0c15641dd88da11cc18b41d5869613ac2eb4187884636c20a0c421168104ae1b187d282432ad443f81dd01fb31dc0528f59187502061fb808109d6119a040c0810fda048432483f701f90486040811984321fb2040c01510a2050439482290c920fdc2f182470b36048404084210afe0e0c2bd846b10d6046440d85a51772184a08cc1190c920fdc23384d902420204210857f070615ec435821f1cb204ac596414190d619241fb846709b2166c0908081084215fc2bd8ec70e8a1304095c5150c223ac208cc59b0fa5039e28a8610810304841fb86490102) (q (ReplayFast.packedGroup 6 0x17f41da812110362dac5ac8809090e200a02dc3b50f3a1e6c38e895100b61bfa10dc85f10fe21442378b710bfa0ed40908433156a090c3d683650ff5048e42f887f076a1d6c10d8c11035a048c0608851057634c43ef42bb8eb610cc23789af0f421cec51a8d310f4d048e608885f10fe0ed43d687fb07c6030409141ad845217f41da812110fe217c21982790359086e3ad85fd076a048443f885f0866086c3368adf04f20cbc0d6c1ad13aa359c265421b8eb6217c43f85fd08660c7402783d304f2086c51f82bb04323b5a10dc3b5156a21fc2fe8121043621e215dc7a70fbe2d3438d8cac843710cc15d87a9152a2d3410d8a90857710cc18a4293939e32a2066c2bb1c1d01de43e865507ee319427584f700ee0fec2088081156a225c1c1807306160f0203bc87d07ee319427b87d310fa01cc43c830b04a621dc1fb8edb0b9a3194275808110fe01cc03b8567019901de040887f0ace0fdc76d8c6509d601dc417425387ee319427b84eb0102225c1c18073156a0a4c1298cf1078321ac3e988790fda1b0c43b429381022ad432a83f70bc6319427b88970706214443f8073052608646608339005211e4252862a833b11f416a88bc82a715ac0a9819c8327087c48841738ac226c208cc3f11265013e275804f02e6064c08c407d8ee20ff41a58c9d00fa0f2a0cbc3c1032e1ce21e0c2ff0c96020424443b38926218a1d2c1d709a10dee239846d069b21fc142c01510a109e642f816308e621fa0b1c85f002a058a135c83304aa2022026c04b009906ce2a0837b099e0d3453e826b0dbe06cc22f41b7836e0a7c22b861684d30b6451c41b7853e115c1e983c5053e09a432c851502fe06dc2a3804b06de34d41d541b7853e09a432c865d0a2a05fc70d85cb036e0a144f088990b82172c13688b10ef21ddc4b9893504f23ba2142c225099109e625f86b91d3909a665b829e836f0dbc1d589cb07be1ee20bfc1f9053d056e09884df04ca052e262874704d10136145814a8093002414280490099019603280de8117002413c83a5003205fc0ad8063011505fe0be81b702fd0e961a383a506d10e7e29481f519990e0e1c1830b1bc50c56494831484f709ec546421b8e6e086a1cdc2ed12b1065e4c4808105fe065a1cbc46b082e2d6a1c9c3ed0cbe25ea186c4ef08c2155418640578c1a015c2a341bd8c2e06f422f432f8fc60cbc3ef439190f213743e9438f87da122a1c5c4e719090b2e09782cb0dc10e261ef87b686df0f7c3da4319817a1cba05cc521017100ee18c803a865b2194615846d002a215a0c6cb950fb20634405412380ba048c63b832c82472134091882886cb01741ee84d719b50d761ea8a2f062b0c541dc41198232007a1abc8790087010c435434985be01744f2832d0fcd079e2f981e6862f0c5c4354345960220ba197c9db0f4d095e12b87d283bb077441543178fda1f4c12f887c854f15cc6d082a707c9036e2e589f101b61f5c143886e86273a1c301431188521532036c5e900d9010e21485e900850c3e30883450372118a155c65105550c36642814308bd0b3e1eb87fc855312dc3f442a189b2133c44c429d89ea34e202dc23b00b50476461811d0c41001e5ff800685331ddc49a89dd1651043e27a83b1153208141078579021e00920a0c64d0ad22a6c2bc8140824b083c1458d908193045c13983f909de0dbc0048af91512019409280190192051c01283a7171614f2147c41f13ad0a1e26f89f084f730843af427186f639ac0f742698efe0fa2126c86907c2212a09dc4cf09a20d3409d8143073e0062125c3eb1a49080e32889890ca2077c24c88da838b16840e241df8c6e18d41808420838b394c393419b8762281a0ccc46d0809065e31b8c750afa03ca0cacbc50bde39643934193851a2c8a0c1c2290b3a1f1412687a482f709340cd8b5882b30d2c1f583ca826b197433c40fd879a180a063c4db095502d62678c310abd02a62948a48800b1a3434486f90d060014167405b8d720e6a01ac121003e030401a8879108221f4724885110d6010e2948a7a806b21fc060851c804f16fc00f80c1004e195c225838b02b1009e5e280c110fe04845ad88bb04322b2200fc87f09d600d4021801f070603f401380c100b6085c5ad814510fa397451d879d0f361c744a886ff14c2332a02dc3f70539009e0608035003e03f443f80c7006a010c0138663028a007c07e887f07062d6c51d879d0f361c4c4a8827b14c221e2013c035003e03f443f80a5008613ac49580c700b61f943f38ddb0fbe10a4013405b8782201200fc0c11a62007a021c0a9008600d443f80b50706029406085c5018e016c3f887e50fce376c3f78213133e3762063c859111621243df888504260f643ce871312cd016e0bd805b032a20a441387ad1062279c474821280b70b1406388431076146402d8212818f031c3c78789126a1cac10887b0818f0b1450e8ca910a502d60608043003f13ac00f405b8f3a1e6c4a8860503be1cac424401f803e016a021c0c1008502c63dd8833057a2022021c87f008602941c184eb006a02c405480b510b2203442487bf07b2080a05ac035015213ac05880b5156a21fc02180c7092e02941c18183032e188c3cd879f12a21d8423c87cd10a6146441481f5026902d66a780b48307010c43f8035015213ac0588383156a) (ReplayFast.packedGroup 6 0x6be20f81ae830b30740c241b1904e107c41541af90821fb442f8005078d016e02d87ec83131c940c441ad90be2b0442041a5808621f20a5c45f0295065e1ba8668806325ac01841518cb60be466e863708ea15dc2cb8610827319141b88674821713040d28cb480e32eec038401180aa12ac262813300210226277808880571e0c33f877711aa1de437782d3056a2a7c5c482a302a200aa069c2f505ed02de107827f0679022e05b872e80cb0eb4283404982720fcc0248c24809b0fcc026806501a60024045838081a70fcc27a80d280cb042c0324193842e0c120b5c3730631033e27788fe816705d425f4085855e09843ce879b0f461b6c4b586ef0cfe27fc11888b105463c141928ca5064605ac05981c1019e0a02001c28b000602120c1c46b16b637d421f414b878a0f241a38ea081cf02bc17840a98a2626da04bc5fb177d01f63578094809f107433b4029809e00a443d404f82ca37e4435813104ba052a014c04f04ba21ac18e802900e6217c43e8423086e10e4428801510fe097c0c9807d0dae25d436d86ed0e021e3c27f868b043e1acc40d8a651e0a308c04b407d90d6013c039887d063a00a40478841058a04c412e841d181608da027c86b10f201f4027887b1cfa14540548bcb10f9013e43c81650722107418e802910be039c43f804f093a07d4098825d02ca0c740c180bd05823084381875f064e2aec0e882e316fd060e0438cab0e05039e18e802910be107400a8851084621f431f861280fb21e44358165072209ec20e804f8a521b8c43e4029809e01da002c06b00a221ac41788790102217c420801f10fa18fc5718a1b0fa60e4471088051cb207d43f6824902620014381875f140600a40738aba8053186401484fb0ae22bdc3608c4a800b1fb43e9886b026220bc3a286c50db6130c6c58d8517da261c0024051905e0144420801f10fa01f425687b680fb020442f83e30206005400f887d0c7e2494428841f10f209e424484a112ba0b4439f87ed0cfe124435187d280a320bc03e87b7030618fc02841838102217c00a885110fa108c0c1407d89d601f20c1c08110be21f41ee808110be040c0c182790941060e43c801510a217b400f88410e6e1d3c0c188770052168a0c1c1d70a01059e23682c882bb050c0ae864d0681057632682070b2e0f920a1c30106060094326857903bd04ee273834b07d60ec409183690286002a025c55500960f2a095c0fd0bd217b41a6412387d6115444f412190fa217c568878f12d6268a08dc85f07ba1eda069c08b02ba0092066c28b161d02be3c0873b0eee24d41df4099841e15d2044c1431909018621b81ae80b720bc027c04307da020443f82290bfa013c4358061062e2ad4402805b023621e4019852919a614740da4061809e21ac02183ed010221fc2f48bf90256059c43c405b8cbe13cc2ef404f858a020443f804307da17a41c7804f02ca0d840e78b23156a0184052805b10f20acc402406189da034c09d405b84de37cc3dc89171869013e0278043071e020443f88790fa6383c0ca832a809f010c1c7808110fe2ad411a8f548087007c42040358b3a060c3e1401f876a02642fe805b07ee0204021804f09160ed401a801f17f221fc5b8840100c21f8c3d387df07b20d22030c0610f5a1ea416f8c6680c310a403083290a75018651787fa8087016c1da808102ce0304428887f10f214740214035927600d202dc3b5011239740d6885f00b600544288061024209e40918879103639640cb80cd09d6075c0f083a4811306b442f805b002a21442f68061015e048413c81231cb210cc14483fd0ee21cb43c7879307aa1c4c38e873b011106b6057805b0baa0ff4057805b0baa0f4c183885f002a2144030812110f2396427581978f6e121c435408999b60eec2508059006603e40444123843202ba090c0af043202bc02d827909e20c1c1da8aa51cba018442f881b019a26742b9864704b2149429b40cd886612543c786c70ff61eb45048830815f016c00a885110be048405789d3047621aa057c0af019a0d1443c40af8fda217c02d8015015e2142090c0cd00b60054428885f0fda02bc4e8882e815f0f5405740cd8fda1edc1da8e5d00c209e402d801510a2217c5ef8e36815f0b14057406180c20ff4066805b00c20f4c13c801510a217b442f843301ee20bc5508a4e81ef09dc32582d7155213c40cb40cd842e03343f640af88660a4a030c06100b6150c10b821f0999018602d801510a217b413c885f08662864654405b90be016c13c80af076a0304428887f117608f42fe81210fda0f5420182d501ee1e3c389871d1c6e154c03040f79932383a057c21700b502660608850812b02bc04a405b835a0ed4060848f10be016c09184f110fe21442378ab50bfa0484219891f0cc22c045a18e5d1036080431086250aca0b44526820d040e06c454785150b5e02641d783a9066e34ac0124099951e145411285af075e0ea400c8025013200bc07b41ad90be21fc1da80c110a211bc2fe812108662a5411c412390fe0ed4060885108de007c1ab405b956a217c43f83b50182214402d85fd024210cc091831d06ba2012091c05b024613dc0d683fd00120ed46cb405b876a03045b8812310be21fc2fe83b510a211bc10d8c111cba2ad402d824304322fcc3d384870fd5090e55a887f08de))))) (q (q (q (ReplayFast.packedGroup 6 0x7862e2855283b309b474e41d79d6e29ca0eacef700e102a617f80a8830f17b40c3416184ea05820d0c18b0341071675b89fc83873adc5b041898bda06220e0c5f308f906d62e2841a813b027401341af84c2256a0a8c45d02a106962e38d86821f193c08740f187e603c208ac65d0229068e32181d8833713bc544402b86de00aa0c6c26b00e1062e1c4802682f70b3c039417986be01ca03cc079010105ce17d802682bb38ec04b41459c2a01d20a1cde100410506723834b07e62d142ad4005800a0b9208fc0050319040600281008233001419640f7800a0a8207ac005112103be0028ee081b3001406c40e5800a3a6a060c0050fb1025e00288648103001441a4077800a19ba03ac005110501ce002880a80e30014444405b800a199a029c005111d01260028894808f0014598403f800a1fca016c0050f7900ae00288708047001444c401584aa0d4a007c005001e05e4015802310f600540a2802110a221f400288951082217c236837d0e6e1de4250895f064227aa011c179001e00ac011801510a20014010885f10f621f44358423053e11b44f4897d0fda1edc02487d3027e26b2015c00502f221ec007885f105e0054428887d08da003c14f85730c9e008c01085c1002a2144211872700561cdc26c8df9093e083c714402b80423442007c0230ae600fc0168047001e0504002864d07ca0084729887b10fa2014417881b04aa00ac21e807a808f1934660400f828200b4007882e808727cc4b2400f8ae61934007846b0c69003e00285730c9a00fc43d880504aa206c43e801510a200841688e53092e07142de8769012e003c02387010dea1e24217842d0085014627a876280870ad419281a300e1005e0028e171016005c41a402d828619342b983e5005a12a40ae819a804723942b985390a16005402184e70a72134401186b4808714e475e403f8c9a0a9a01ac421095d009e002887a8043039400a890b10f9007e1f98c9c801f1d74507400780fe1852002c021000e201407b8004800f0014010864b0102001c01f84f709e2003c11f85d51c4221f41e98026801f001c0108043007e13c427b80050c9602040ef8035003e0c6c72e805b00e6020472e805b001e0014325805300a21eca029cab710bd00d611e803507fa160200fc8e5003e21f201fc0050c9601d401f401f803e014a01fc05b007d01d608f8004807f00140408307007e21f472e80750c96184c007841d05860146028800480eb0014183808103be0aa43f287e903160f54039c2fd0f4d010e00280210102005400388e5103627442758359060e3974402803f10fa070402d80430f4e28243f7405b810209e2021c081000a0c1c1ac8805007e21f433a841d0522010c028c64b156e1eda021c00501020d64402803f10fa19d420e8e5d002a21440ef87af175213f201fce5d004f239440d801f04f21ebc03a87188043001c010803f1566009c472881b034a17f403b8b42804f001401f8b19004d00fe00284f7125a0692010c007000a069418d825301822d6c02d887e801f077c17e87ae800f001c007808110bd003e00281ff07e2003c13b88e505060a34761400f800a178c331885e800f125c003800507e209dc472881b0232150c55982171685001e40285c9000e001407a8735092e239427b8d311d55001e4028497000a239440d800f07e2008401f8e0b1286091c02182d105ce001a021c851100a0d6c3db402187e200140ff800b100a1724472881b03be21f40ea8021002a21442ea842318c62c5a010c8e5103621fc3db805d04ae05ca007c1b50009001e15f887e800b239440d800f008634c4002880500a2059401087e303ba172403980ef0f5a01741ee8007104e248c0bd887f002a214431f8cdb10fa01d60ca871a800f01742e48a27125200dc21882b70572001c03a407396e20142010c005100a00842e481df0d2d00864728d31000a003c3818021038621fc472804300e6206c157801510a21e3c498887d0c7e014434981ae83870014402804300e60924472881b00a205940ef837b148a26a43d1867f04920abc0e1817300be1af2039c051000a201469881d700e5077e472881b0bf617d41a641d796e22532039cd31000a2014472881b05a60144021807310fe00545b8836280e70014698805100862dc4197405183ae01cc69888e51036001443c87ed105e3c5c3e98be300a223120d7c01510a2001440280731a62010c0078279035e2102002c07303c2077c0f78005156507be0ef807303c234c400788e5103600145b88b4283c3077c04d80c110a2010c420841f06f60f420efce1900e634c4472881b03be2ec443c882f03ae18fc43e87ed0fa6014412e8ca683bf20bc69887ed0fa6002c03981d50f6e21e402188e510360abc6988bb7094e1c0a0ebc8e5103621fc0078d311e6901ce03981d71566003c43f887d04f2239440d882f032a09f20ebce1300e606920e7c46f0429070647284eb03dd016e472881b042a2012021c85f001f010c472881b010221fc1f681c10cbe177c2f1824700b60e4c1448339156a073c373879d001e2e420e7cd1f100907060e0863300b5070602d81c1105e1f4c1288f5e801f11ac007851c838301dc040887f038220bc472881b10f20ad416c85ef0fa60e7c435405b80b601da0e0c3ed00ee0a5c02d41b5851a0462021c04300ed) (ReplayFast.packedGroup 6 0xa7c127402d804e20bc698800b05f600b4015828500ae003c01188b10ef201642fd814c80b300b440d405784da217c09f89b30fd900fe4af8b4b0ef100b6013886b043e02340158e3d004634c4005829f05f6257c3bc87770df60a1401687ed10be1e0439d867901e201640d083f300ae01745008743083a117c01f87d2811b00ac091828500eb17dc43b403f825a059c24f8191001203e41ce81bd011a05dc1b3402d8016058c015c87f1a62026c01f808100ea206c15782d90bea002c04b8ab302322d0c64f8be90f3a1e6c01686db0dde03bc048802b07e634c401f808110360abc12b824504de09841e4822102be03cc01980e901be04ea04dcd3100160bec2e0829f12be1de404d85f30e4d026e698800b05f60a7c4af8777126a1de437785c100ea095c058809b018a000204dcd3100160bec14f895f0ef201d42e08777126a1bbc12b8e9d162217d404d40b184ae002c698826d03b2026e23582a903ba2c4413082d913bd01d643f802700ea002c69882fb053e02c44af40758016044c03a809b01ea087c698800b05f60a7c4af877711aa24d4091849b0be2201c6f982dd05e609040f186990add048e005829f1a620bec09f895e8227095c33c80c500ed03d6005885e80eb095c2358261013e0822038c82b132a2002015c081024621fa005cbc50015004e23c80ec8017386c22b800b07de004c32c83b10976044c2a88d0a8027004c015800a8027004c038887f01ea2ad40b88074802721fc00580130057115c015405d8cf2015c30b402b86aa0cea009c00b07de2ad4698810708ae2394122821b0f3a25ac4af81b70791002e22b83b7156a34c4083800b010201cc07a887f00e200fc01683eb08ae354437286e712ea1e74643807503fa00cc00981c90461002e0fc887f00561ddc02e893500160fac22b81cd0027258c11280130295017646a893507d6115c69881fd17ea098423588e504b200045b3400b87d634c40e881d700a6002c64e84d902fe3afc3bb88e500b9075e0158777126a075c43a87c1111a221c26d85f707be3442015cc6f142a00ac26d83aa83a3115c1e281fd17ea091a058c777126a1de439280b0839b0ce458a40b1962a0a6c10881d10401017619c8ab5126a235412c80b1190e01720c2c1850a0501763f787b9100e221c02e8df3063d040e08181cc84c72c54446425990721f0412c880e848b09141e44259857a20920ccc7250bee0662127cb0b0421091e1378c0f04c108261048616848b091413483c48437086c41882131065086e23c8b15193e1d24109881e816302c440f41d78be611e40eb42098c26154403b40c18182229404040dd81c203720fbc5f308de3a5a0f1c5c108e618944728000831f06440c780d304b20ab20e3c43508621bda04ec22104ee02720ddc39b15ea22f20dcc65d0aea18541048aa68033142c29f821b003101fe03f829c8307197413d416b926a2ab445e414f8c4228ac24f40cd841e154432d80cc826f002427a814f03760602090c56b03ed016e08b85590cba04842ae838500b504964cc83e1051d04861048574820f20143f6824f004d02fe04f8260816b14bc339409d846a0884121826a811311ac0e2407f824a13d410781e3020d016e32e8aa7097500860298027020a008428a805b0236257c3bb893500fe21fc2f88e79147501fe4af8777126a221c43080a504220f6c43e82570c2d016e0108053004e041400583eb0dfa327426c88b10eee24d402d8887014a0844114835080b721e428c887c8043014c013810500160ed402d849707d61bf464e802109b222c43bf87770ec224d443b887f031621e43e9887d014a1e2c09b874b042205ac07e405b823604144af8777126a039443f81c710f1014e029830d183602fc3a08e0480a7007c144805318362fd4090835110fe046c01084ef06960ac462880b506fe0e5c51d887d0f3a1e6c4b589510c06016c04b842304dd014e277805311fd016e3f689ef0f6d014e1448121003e0d2c1e983eb00a6022402d887f01ca1ddc49a818304c5016e04e87ec80a7039420e887f00a6016c28a8c1303720a344af82fb048e01fa029c07500e2014c08c8ae6851b21fc07287790eee254449a8a8f1cf6098a144c4ef069622a2090c2850fda21f41448027003e21dc0c588790f6e257c28c87790242254456283508513007c01387ed0507099c3db401f89de002400f4235846a08fc00c42818476185a13ec2ed0d2109ee11d860e83930abc40d4171990e1e742f88696800705c40888002830b07240c2425384ba094c00c424584d609141374269981e2c947938260827700fc0028230824709a440d40f18b8235f2071c12301e2038a091c13b0246153c1c54251899e13542778754831306243bc40c398c632a2060c0c300e6094406042798b8239920e9c113047e12ca0a2c14503a501b6239806c823b17d408e427780263102137c41910a109ae209885084c31054428425f889e214212ec45310a109662078850813f027c42840a38146214212bc44d10a1094e22888508493121442842438902214211fc44910a108ee2238850846b1114428422988862142110c36d10a1086e1b58850842b17f40108afc841b17f40108a54840f17f401089d4840317cc11041ff8bd61c9a0facab51e9107be1278544833b17cc0ce415385da054a08ece590239)) (q (ReplayFast.packedGroup 6 0x20f441387fd04aa257c0cc8778802f0054008848d002d005610b8014802f0a140058841083e217a00ac0150022005c00782850016007400b8011001e02fc016803f018e20ca01fc0bf0022005c007802d007e23c4049403f802a217a016c0bf002e004400a800f09f60a1430c800b083a107c0d8842b084e185c43188010a2a136c5b687830cfe1ddc37d877f0ec21de449e897309b6035c09e8d1d0b2615c412a82db0215005e10b8017043209b42e0802d106227cc01f402d80221904309841d005a20bc478803f9156257a016c011050a17dc2e0800b104e010c3fe4017802a0044142800b002e0076416885d107e02cc0494017801600441428015002e136c016801d174e218200ec00b00220a1400a801d002d00b6005801500220a1400b84db16da1de44b988cc802f218c41988450162202200ac0110c86330410b80110b820a1400a882d10da200c12a803e802b005422e821904da005c518806f0319005e008864317dd0056008845d050a002c4218845107e17dc03740118022005c00a802d01022acc43f85f3012e087c40d8b9f044d00b643f882f0022002c024801700ee13ec016858500162104022841f147e11bc2f985c103820b544e6862080bf107c2378a16802b005c008800b00e2069c00a809710fe073c039401592ae2ad443f80a3002a017c12a8068802b028c14d80150182029c41540c18bf60954400846f083e29d411340a380920236060895e80e301c4040809710fe01cc23781e680e321fc0838479009217cc4af8777126a028c0468070818317cc4f94017804e20bc43f8017043e174c05f804507c2005c10f85c101820bec4af87790eee25d437789350fda206c15785f501be327a060c217002f00440058049002d017e3fe83e11001005e43f8c770022217c03b802d002e0bec27d8585017e257c3bb88d5126a017c4024017905e08640488011005a01dc10c800b0b0a210419c885f09f6201440d807d04aa0d4c3bb8477126a235400b40b3883e23c204ac93d012902c620f88f103d9029e5ea894a802b20f441387fd102611bc00a40a3907a209c4d787fc8137210c1f0886080bf1704239805f17c2090203bc02700ee21fa04ac72507760254203408d883e24fa03bc82f00ee004400588410136023442f83e1042e2f92046c00b002201dc420885f005a161404d88770f021cec3bb8779047a24d42e085f10b2a0b541f086fb127a02340d6409b9082026c03e885e81371ddc49a8e75047102365da81030d49020e3ce896b0092257a03ec1ed100901de239804480bb184c6818252805b009c0088077005a2494417886b0016004442f805d10f2020c420405d8016004443f807d05f6217c01188b10eee24d4420887900ba21aa03ec023005a004403b887f0016011442089990eee24d403e408387c200b4008807710fe136c53f808c80bb26643bc87810e7615ac1f0805d013614b4041409b919e266203ec9990ef21c942e086130286023420e8595044e11bc092840700fa0672049c99903da05e202ec61b00ba12da046c61304ba131a041c52b0b122814251402d804e20bc0058011005a217c42081ed18ae029c402402d8eee24d4016801110fe170403b804500aa17cc28f40458022217a016c011001600b40224069904e0f844154045804601a2016c82f002221fc43c80230eee24d4052802d142221da016c5c10eee24d4538877f0ec21de43a7886110ba0114016406980922db202ec97308b21704170859515090156309861104ba155200bc5451bfd004e051824904c1004622e80170022029c0134011804e21fc559800b00d200444208ccf0eee24d400940118022017402a406980220154005805d012615944208563199d015602a809100162acc4208ccf0eee24d40624055956600440058069104e126c4188833199e1ddc49a821300a901a614d8ab3017e21e40468011156602fc6678777126a39d402ac23b1c9611ac02c8280802f004402a8107002e064c0604055804e21fc005805500d2210202ac0830672004402a8b1500b9020e041887e812707cc55386de810720bc02a801100ba0a6c559800b1082020c046c5f3199e11e43bc87770e4a24d431282e10811020e6a7806904c5015643f8ab300160294420887718ee01a4541401190fe009c0088ab300aa20bc011800b010639b202ac86b105e00445598023001621040498777126a002c42080930ef225cc1eb808d10f215ac234869101650046013882f10d6086405f801110f203bc3bc877f0eee1d8449a8975127a25cc26d83d7138e015417d84970fda0f5c26d89870135004643c8219017e21ac24b85fd09b603bc3bc87770f0625cc49e89350cfe02c42f9861d0fda05cc1eb8bfd002103be26d80928163136c2b583d7036a02c4348846902e903861988cce81bf08b453840c594ca30d205fc00b108100b62f8802c81630f5c689409b827a34742968cb50b2102462fa881a811b11fc64f881a80bf11fc02f814880bb15041404059817e1552016ca25190e159c07081848057210c10988448017009c4178d3100561fb417d802d11ca0d2c535800b0a82324c07b812d11621de44ba89ff1035002e0168d3100160bec01582850fda239453580530696170414f895f0ef21e0c4ba867f10360abc118803307960fcc5a5814480970d2c1f9804a80af) (q (ReplayFast.packedGroup 6 0x2400580010006298c32282ff0c6e0e643f68101050a05a46688da10023058442f88410f6e107c4df40038006396c008400980160004322800905fe005401a81a309322f641a18066802b002c531864505fe18dc241800b0c8a09cc17f8a630c6e2374074833e8013000c004803f008a00460008009007e008c08382850b82005a004c85f0096000442f8023050a2e9c42040038002002c66888e504da008c0838a36800321fc69885c1002200040108009002a1e74001821f04da1a5a001c54111ca000c75540158012170410f8e2d00020024015821f00fa0084005819b04a61b7c052826d08e63602004c02d0056008403580010022002c18e8107005e002443187f1108a202444083e10be2257c3bc87770f0225d449a88d50e762bd40f78039002a10741d9800c802b218c4048af500d6002c18e8617002a15540558adb0766128201cc8091352207a00ac7f110c6041c005831d0bfa0a6c30b85550222027c065803303aa01c41194009820e00b4004807d002a1e744b5878d12be0f843e54015802217040048b43005e005458881c4802b01f40168011001200bc0158015083a094c024819f1422041c4af87810e761ddc46a88070fde1f5442184e108e6170424f84a105e6034401c8b7e802b002c03e802d002217040048b43005e041c015802100020c742fe86170aaa0104088809f0fde1f54421809b019613843c680330ef205b44ba8233025e071c33b4009805e041c0168011002a00240418068801300ac010800b0002066c129800909de0054145802f020e00b42e080551082185c1f0855512be044404f87790eee051c0658975126a00cc02087ef046604b40c0817d066604a40f24015805e041c016802b0042000400885c1001621840cd825300861ddc49a80150082185a021c5c1008d010602a8a2508d60162017c0010056239401080110b823aac005819b008500b601580210002095c5cd402b90f200442e0802d1686383c01580110b8200b45a18107005e0104025c3e110810106037895e805f041c008802d0f9e1e343bc85f3029900b601585f3002200b4052885f08de36043ce871300920102001c00b033613bc0048a9d00c6000a016c0010a82002c010819b09de002454e802f000500ae43c8011009e00ac016804b020a1f4c3f7829f170d00b64a787e902ba084408283fe8057000402780110a8206cc015829f09b21d5428685650059012e010800100960d2c05280f703ed013e000807300a5010e12986de808327ec4204021978a0082015c34b19250086008802110121eec021825b0056257c1c38776805734c4010801110c61eec3f889a30eee24d44728040804334c400880211cba016c5bd895f0f021cec3bb88d5126a1de44ba85c11686013c03284730055019600880210101013e010805b002217045a18e5d16f6257c3bb86fb0002002c2a0804f0dbe094c032818f044209da027c0010a82008402d80110b822d0c72e8b7b12be013c037c80500ee2102027c0111cba1ecc3f4883d006e013c30b40219a620004005806f00421fb2037c05b000200442a081b309b20a7c75f8777126a0d2c128850d0aca084412b86de80b734c4008829f00b601d4040847300dd0166306805881030a7c083895f0ef224f4075407580b6014c000405b80220a7c083800100e6257c3bb89350df6239402d806480e71504158406f820e257c3c0873b0eee235449a877912ea070c015c073108100065e28d31000223940088107053e00aa000cd310002200c47288190022041c14f8e6106a50006698801111ca041c45a87790eee24d44ba885f0b82000403787f90fbe1ff465e82eb150a0adc099822e80df004447285c11d5623940838165012222d43bb88d5126a17041cd82ef0d2a24bc03a881a800323940088001053e01ba03bc5c107c21ddc49a877908de01da03ec01110bd01de2f9841f15ea06ec357809480eb05540d24073820e1704005831d0bfa289440387b90fde0bcc0e58a4701fe06ac0e380fa80e306ac0e3406988e60712032cb1118b1016e2fa811d1cfe187c73740438f760f9c43140419012218c40f82e703c500ae40483b306a6207a00ac309102d004600a804300223ad200ac015007e00ac00880410086002c32e80d9022e09d41874041808a010a015c043001600ac09a8e5a8057010c0158011008900ae080804307a6002c32e801101b2045c6988a130eee24d4015823b0082022425a402b87ae00aa020c00b022e197411d818300ca141c2ae83a701a60102022c3d30016011406c404380161bf401f804310fd011602d81b880870294011802d001608ec5f8403f99e2002a016c56316d9005637e800a8023002c32e8cb68017009c0168027002a004417d800b12be1de449e828513f602fa005c85f0022190c152800a803b11c406884a08017009c00a801d0022002c02482fb050a21044af8779127a27ec42f401d804e0074016c00b1cb50076008801d002a0044142845d05f61704011801793e21ddc03a8768802b009c10b80150022002c00b8049003b190c6604017802a0044005804902f601e422e848d04aa086413683d70b8220fc6838844802b085c0088285017e005400b848d043209c426c8ba710bd005e417802d003a005c478807c805b004400a848d10bd007600b8011002a1234142800b1086) (ReplayFast.packedGroup 6 0xb6409806d0029002e013887f000e217c3f680730696139c35a800b16860a7c4af881b0eee24d43bc8951043e085443b880504460184016868480171fb414f895f0ef2002c0398007105e254402085151c8d002e3f6800710fe01cc14f895f0ef225d4274820f00f60a7c4af800b10bd01ee1a584e912e2134c2ad812d04be08cc0198c1a80ef1de403ac195103501ce0018026805b00c4343827d005901c60ef899080df077c2c1406983be030a033c1df010901960ef815280c7077c527405f83be06fa02ec1df05a9000600081ea80b7077c093405983be27a202bc00103e90156000808e80a7077c737405180023532027c1df01a9011e0ef8530808b077c3c5404183be22fa01ec1df045900e60ef8b9e8063077c57a402f83be1882016c1df0c4500a60008836804300043fa40198002212200bc0011125005600088228007000c435400b88de00c2001c00103be000c005828510fa217c211820d10f2003c017400b800e000c3f6887f03be217c2e08e79053e257c3bc877712d6254449a8aaf0e1a13fc16a81df0df624d40f088d88007002400187ed0002077c2e0887d0016008c43c88b108161de441781ff040621da005c00103be21f4007864d1d0e002c41782c5117e01143c5878f07a625ac45884d907620e54210858d0972082c4dc8025021a062a005c10f0002077c007887d1d0e17046fc8b2d0fa5000e004800700061fb40ef83b5092e008c458877912e6254443c8529041a18140058879008221fa001c003000e21fc00a877912be00841d883d300a2062a00ac1df0fda20bc162849700120ed44a88195141613fc5958b35103621dc28a8533083a00543978013015637f400c40158fda20bc2c28009076a077c4a884ff165614cc2c1868b0d4219cc4ba82c51416170423c8017097a08dc01e83df052a00543bb40178b8222c43bb89350339000e003887f005200840018016805300840038877002e00a43bc401792be005c0c540298b8207fa010c87f000e1fb403d877912a237e44b98975008e125c00483b50052077c27f88790fa608340988c71004200e4397402980f61de44a88009005a20bc3e98029166900b66fc807b0ef21ddc49a877f0cf60c742c281950fa6206c098816f009e00b473e404f8cca08a40098d2d0496090c2548024808f001c3f680459d0e170403d8e7d0ef207fc3ea402f805e0c4a021c1df0a5e10b407e4041892e00e201fc1df08f21de43bb8951126a160c2988605016a067201cc4db03be22c43bc89510a62160c3bf876112e6102c294820d085a1a3433986d50e160e8426085d90b2604c409040379056200416f81a8806b06244af403183be1e0439d8777126a1de44a88ad1084614540a7401583be1bec49a84790422078400a402f80621e3a016c1df0a6a22c43bc89510b0614cc34686d50d7e19cc3bb88d5126a1dfc33d802d0a9622f2016c13102de07ec0ab4021817602f411b401585aa2732005c0bd09823d840d5872e8013009c420800b00460f5c004400b804e2104005802105f6041c3f68105041e01241a7800710fe008400587ed05f60414133885f0b82077c219820f09ea1edc73c80150e4e1cdc3cd814e80430084420402b992220ba010c00b009200044af8779127a023c1dc400b8016009a00bc58b002b083c14581368017002c420401183be0b340df80bb02d9002e43587ed0016056c1fc83b100a21f4a005c7ed01b21edc13383bc8013077c6884007800221f2001c6650b16083c1028b050aca37f4084829880030394001845d1a62009c00580010cb616a400580011392000400b80010022041c003800b053e00240a8800f04da37e44fa400990fe217c14f80010022002c004829b03e2041c4af801500be210a00ac10712be1de44ba800700160c742fe80150fca20fc3e58f2f017239f200ac46f0be62e744af4011842e000c00881db0015004610f8021002a009c0058003047a001c01582ff19d6272465887ed0af237e4008402b800e00b4015887e805b09b414f885d0f9e1fa4132851a805709b414f800700160c742368b4310321f843e3881d020a0a1c26f80570eee09e42b686fb01ba0bc200ac00b03e2000a004c29f000e002c18e8b430fc2204c082802a800f0394001800b022a000c016800700060054016802f001600dc0a8826d0fda2724013829f006a002442040358016196c01a4037804e0a7c0168003002a0084017800b0cb621a4443846d0bee1db438f8add006b033403f402f801e21fa016c0150006002c107827310fe002c32d82c705fe2ba405440158006002c08a8014805711e42f9841f199e03840578b0b0ef21ddc16a809501ce1abc0b54015800600540038107004e0a7c0468021802e000a003c00b0cb609fc4a480b7066a1544005820f0cb601fc00340158016000c08a8003002a002c1398027002e217c420841f136a0b4454a894a802f002c32d805c802b000c4e4800a8007000c01340098f6e00dc05640039a62000600087ed0016000c37e8009020a0a7c4af8779127a04e433a841d10be33e442040098002000c00586750dfa005409c829f020e10744af8779127a3c3a001c00100161fb42e08009020a000c00b821f04da0084155802b01b21c9c3bc80da805700040058645196e008600b800b0002191400182ff0c6e38fc23a8a62802f)))) (q (q (ReplayFast.packedGroup 5 0x85456888790a5e1a1435685c100e2336c5e68166801b1fb400482830012046c0158e0e8013001c42f831d00d6002400680130fda0a1408f85c10846003c40287d30f1a138400887770f02010c16588d50e760a7c00e8bbd02cd004e43f885f0fda047c00788050fa61e34270806500221ddc16589350062236429784370255003610f8009001a1fb40828285053e004a006c21f1e120026003885f001a1fb41428009020e01ac18e8423001e0a7c4af87790eee1e044a886fb0e7601bc0c3846d192a03c2007c00110f1003600387ed10be0024000887f063a01ac083800d10f2257c3bc8951042a1e0439d8777126a011c4028d5700622b6c0cb88d8801b000c1e983e10017033c420400980120a143f6821f000e0a7c000800b10be170400f801b1081002e0118b6d0ef225440ca8819079e205a004c7ed10be001c006800b001221fc11e829f053600042e0831d003e210421988791cf200e42c3805300ba307c178822b009e018a006c00b10fe08f4035801f10be170440d81950e361e6c175805305d21a940d6400b8002008c14f8b6d0ef2001c0ca8e0e801301cc43f8007043e0c74277804d009200344af4001800205cc00080090fda002c08280268017000423d81068013009c3f680090002099c08282fb0f6e199404c4009804e1fb400082670f6e21fc0038001020e00240a0821f0002099c17d831d053e03942c2885f108239e440d805500720174005400d8ef20654016881680130004082826705f6041c00487b709ea0132005c1950f361cdc60c804f001900060728027000e00041428015001600040078007053e257c3bc82851696005a009c01312bd005e14f886108da00d2009c779032a205c236818880032acc0138007000201cc00980e3002b0c444204013804e21fc3f680170032004c0038877105e2104162843b07ae333c022877912d6149c4a8838d0439004e00c8015002e00040398539013a2e840128007105e21041eb8059083a004a00cc015002e00044208ccf0ef224f42cf8665141a045c2828243049208d46218024802b21fc0138017000201cc2c283b109ce00bc02580210052006400a8051199e0abc0338779193e29c44ba86ef0079012e26680731036065438087790f36257c1e980d900f20b6464f8a71064611ac2b281e903a6389a017c00700e601d433283b10ef21e6c4af80d9141a1414235823f046a00bc2ad856509c500ae0ca89ec802f0004005c0e300e5000655980270016012c015801710d200043fb824d00b220e2015c85f001600ac025c87f10be001c005884107c2257c18e806c8057012c420800712be1fb43bc89510055) (ReplayFast.packedGroup 3 0x20ba004c027000e21fc00082fb00121fb4072829f12be1ddc4b58037126a11cc02b400990fe039442f800105f60a7c4af8777126a11cc10f80ec8003009c00380090016041c3f6810504ce1edc064800b020e087c007886b0a521fb40008023103633ec767400b91ca002a009c21f0017003c00580770021002e001881b032a1de44af8ccf07a6002a008c78d0fa500361f580ce8013001c42f80130fda0a14004800d06f20042009c7ed10fe0024006885f06f2046c4af87810e761ddc49a877912a208540078047100a1edc73c8d570062320407d40118002108c08d895f0ef21ddc3c089510e4a065437d873b030e)) (q (ReplayFast.packedGroup 2 0x6bc211803302b2217a006c027000e000417d80128013009c43f8007000205cc00480a101ca1fb400780010ef225ac4a88047105e210402d83a28013001c3f683b50012125c072800105f6003400582c5001e00443bc878312a219fc023820700820ddc043803f0115003600082fb00060034004400b8002) (q (ReplayFast.packedGroup 1 0x2102000c00700020034002800300161fb4162800f00221364270834b0fa6033c00f83d31b0600ea008c0090fda003400582c500020014001828500be) (ReplayFast.packedGroup 0 0x6988027000e000400580e500121fb414282c500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2320918 : (runProg 6 (evenMask 217) (s2320918,get4 s2320918 0) p2320918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h89 h94 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u100 := (R (R (R Z4107 u36 36) u51 51) u115 115)
  have good : Claims4 f s2320918 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,Z2276,Z3178⟩,⟨⟨Z570,Z4158,Z570,Z570⟩,Z1413,Z2410,Z3341⟩,⟨Z755,Z1569,(R (R Z2721 u37 37) u49 49),Z3615⟩,⟨Z1003,(R u70 Z1944 70),(R Z2855 u115 115),Z3863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4087,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1257 89) 121),Z2331,(R Z3232 u64 64)⟩,⟨Z619,(R Z1449 u25 25),(R Z2458 u64 64),Z3417⟩,⟨(R Z791 u72 72),Z1599,Z2759,Z3724⟩,⟨(R u6 Z1063 6),(R (R (R Z2033 u8 8) u36 36) u39 39),Z2896,Z3885⟩⟩,⟨⟨⟨Z450,(R (R Z4117 u51 51) u115 115),Z450,Z450⟩,(R Z1345 u25 25),Z2353,Z3292⟩,⟨(R u70 Z664 70),Z1492,(R (R Z2563 u49 49) u58 58),Z3508⟩,⟨Z880,(R Z1637 u94 94),Z2784,Z3775⟩,⟨(R u7 Z1113 7),Z2158,(R u57 (R u43 Z3002 43) 57),Z4031⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z4142,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1388,Z2374,Z3308⟩,⟨(R u7 Z706 7),Z1543,Z2665,Z3570⟩,⟨(R (R Z947 u67 67) u115 115),(R u100 (R Z1847 u99 99) 100),Z2804,Z3829⟩,⟨(R u71 Z1153 71),Z2235,(R (R Z3100 u122 122) u123 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4073,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1200,(R (R Z2302 u37 37) u41 41),(R Z3182 u64 64)⟩,⟨⟨Z576,Z4162,Z576,Z576⟩,Z1417,Z2418,Z3375⟩,⟨Z768,Z1575,Z2742,Z3689⟩,⟨Z1031,(R u70 Z1950 70),Z2862,Z3873⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4093,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2335,(R Z3236 u64 64)⟩,⟨(R Z628 u69 69),(R u89 Z1465 89),Z2470,Z3437⟩,⟨(R u89 (R u65 Z832 65) 89),(R Z1613 u64 64),Z2764,Z3737⟩,⟨(R u6 Z1073 6),(R u100 Z2043 100),Z2901,Z4017⟩⟩,⟨⟨⟨Z459,Z4121,Z459,Z459⟩,Z1376,Z2359,Z3296⟩,⟨(R u70 Z677 70),Z1497,Z2579,Z3517⟩,⟨(R Z892 u66 66),(R u100 Z1731 100),Z2788,Z3782⟩,⟨(R u7 Z1124 7),(R (R Z2166 u105 105) u122 122),(R u57 (R u43 Z3015 43) 57),Z4035⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z4146,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1392,Z2381,Z3312⟩,⟨(R u71 Z721 71),Z1549,Z2686,Z3578⟩,⟨Z962,(R u100 Z1851 100),Z2810,Z3833⟩,⟨Z1163,(R Z2249 u36 36),(R u57 Z3106 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4077,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1210 u72 72),Z2317,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,Z1421,(R Z2430 u107 107),Z3382⟩,⟨Z777,Z1581,(R (R Z2751 u113 113) u125 125),Z3708⟩,⟨Z1039,(R u71 Z1993 71),(R Z2884 u64 64),Z3877⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4097,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1292 u25 25) u58 58),Z2340,Z3247⟩,⟨(R u6 Z642 6),Z1483,Z2482,Z3445⟩,⟨Z860,Z1621,Z2768,Z3749⟩,⟨(R u70 Z1086 70),(R u100 Z2054 100),Z2907,Z4023⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4134 u51 51) u115 115),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1380,Z2363,Z3300⟩,⟨(R u7 Z691 7),Z1534,(R (R Z2589 u113 113) u122 122),Z3524⟩,⟨Z898,(R u100 Z1836 100),Z2793,Z3806⟩,⟨(R u7 Z1130 7),(R u43 (R Z2193 u41 41) 43),(R (R Z3075 u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨Z538,Z4150,Z538,Z538⟩,Z1405,Z2386,Z3316⟩,⟨(R u71 Z729 71),Z1555,(R u100 Z2690 100),Z3593⟩,⟨Z976,(R (R Z1901 u69 69) u97 97),(R (R Z2832 u39 39) u51 51),Z3840⟩,⟨Z1176,(R u100 Z2263 100),(R u57 Z3116 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4083,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2327 u105 105) u125 125),Z3211⟩,⟨Z609,Z1426,Z2437,Z3388⟩,⟨(R Z786 u72 72),Z1585,Z2755,Z3716⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),Z2890,Z3881⟩⟩,⟨⟨⟨Z440,Z4101,Z440,Z440⟩,(R u89 Z1298 89),Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z650 6),Z1487,Z2486,Z3472⟩,⟨Z873,Z1632,Z2780,Z3760⟩,⟨(R u70 Z1099 70),(R (R (R Z2138 u34 34) u41 41) u58 58),Z2911,Z4027⟩⟩,⟨⟨⟨Z474,Z4138,Z474,Z474⟩,Z1384,Z2368,Z3304⟩,⟨(R u7 Z700 7),Z1538,Z2647,Z3564⟩,⟨Z925,(R u100 Z1841 100),Z2800,Z3825⟩,⟨(R u71 Z1146 71),(R u43 Z2227 43),Z3096,Z4045⟩⟩,⟨⟨⟨Z564,(R (R Z4154 u51 51) u115 115),Z564,Z564⟩,Z1409,(R u43 Z2394 43),Z3333⟩,⟨Z739,Z1564,(R Z2695 u115 115),Z3603⟩,⟨Z998,(R u70 Z1935 70),Z2840,Z3859⟩,⟨(R Z1186 u8 8),(R u100 Z2267 100),(R u57 Z3123 57),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4070,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1194,Z2280,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z572,Z4159,Z572,Z572⟩,Z1414,Z2411,Z3353⟩,⟨Z758,Z1570,(R Z2722 u49 49),Z3616⟩,⟨Z1004,(R u70 Z1946 70),(R Z2857 u115 115),Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4088,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1258 89) 121),Z2332,(R Z3233 u64 64)⟩,⟨Z622,(R Z1450 u25 25),(R Z2460 u64 64),Z3425⟩,⟨(R u65 Z821 65),(R Z1609 u64 64),Z2760,Z3727⟩,⟨(R u6 Z1067 6),(R (R (R Z2034 u8 8) u36 36) u39 39),Z2897,Z3886⟩⟩,⟨⟨⟨Z451,Z4118,Z451,Z451⟩,Z1354,Z2356,Z3293⟩,⟨(R u70 Z668 70),Z1493,(R (R Z2564 u34 34) u49 49),Z3509⟩,⟨Z884,Z1638,Z2785,Z3776⟩,⟨(R u7 Z1116 7),Z2161,(R u57 Z3003 57),Z4032⟩⟩,⟨⟨⟨Z503,Z4143,Z503,Z503⟩,Z1389,Z2376,Z3309⟩,⟨(R u71 Z714 71),Z1544,(R (R Z2668 u36 36) u51 51),Z3572⟩,⟨(R (R Z950 u67 67) u115 115),(R u100 (R Z1848 u99 99) 100),Z2805,Z3830⟩,⟨(R u71 Z1155 71),Z2236,(R (R Z3101 u122 122) u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4074,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1202,Z2304,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,Z1418,Z2422,Z3376⟩,⟨Z771,Z1576,(R (R Z2747 u113 113) u125 125),Z3690⟩,⟨Z1032,(R u70 Z1951 70),(R Z2880 u64 64),Z3874⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4094,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1281,Z2336,Z3237⟩,⟨Z633,(R u89 Z1466 89),Z2471,Z3439⟩,⟨(R u89 (R u65 Z835 65) 89),Z1618,Z2765,Z3739⟩,⟨(R u6 Z1074 6),Z2045,Z2902,Z4018⟩⟩,⟨⟨⟨Z460,Z4122,Z460,Z460⟩,Z1377,Z2360,Z3297⟩,⟨(R Z682 u94 94),Z1499,Z2580,Z3519⟩,⟨(R Z894 u66 66),(R u100 Z1733 100),Z2790,Z3799⟩,⟨(R u7 Z1126 7),(R (R Z2167 u105 105) u122 122),Z3052,Z4037⟩⟩,⟨⟨⟨Z527,(R (R Z4147 u51 51) u115 115),Z527,Z527⟩,Z1393,Z2382,Z3313⟩,⟨(R u71 Z723 71),Z1550,(R u100 Z2687 100),Z3579⟩,⟨Z964,Z1886,Z2815,Z3835⟩,⟨Z1168,(R u100 Z2260 100),(R u57 Z3110 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1212 u72 72),(R (R Z2323 u105 105) u125 125),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z590,Z4167,Z590,Z590⟩,Z1422,(R Z2431 u107 107),Z3384⟩,⟨Z778,Z1582,(R (R Z2752 u113 113) u125 125),Z3710⟩,⟨Z1043,(R u71 Z1994 71),(R Z2885 u64 64),Z3878⟩⟩,⟨⟨⟨Z421,Z4098,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),Z2341,Z3257⟩,⟨(R u6 Z644 6),Z1484,Z2483,Z3446⟩,⟨Z863,Z1622,Z2770,Z3756⟩,⟨(R u70 Z1089 70),(R Z2061 u72 72),Z2908,Z4024⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4135,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1381,Z2365,Z3301⟩,⟨(R u7 Z694 7),Z1535,(R (R Z2591 u113 113) u122 122),Z3545⟩,⟨Z903,(R u100 Z1837 100),Z2794,Z3816⟩,⟨(R u71 Z1139 71),Z2223,(R Z3076 u58 58),(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨⟨Z550,Z4151,Z550,Z550⟩,Z1406,(R u43 Z2388 43),Z3320⟩,⟨(R u71 Z730 71),Z1561,Z2691,Z3595⟩,⟨Z977,(R u6 Z1920 6),Z2834,Z3841⟩,⟨Z1178,(R u100 Z2264 100),(R u57 Z3117 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),(R (R Z4084 u51 51) u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 (R u89 Z1251 89) 121),(R (R Z2328 u105 105) u125 125),Z3225⟩,⟨Z610,Z1428,Z2446,Z3390⟩,⟨(R Z787 u72 72),Z1586,Z2756,Z3718⟩,⟨(R Z1053 u69 69),(R Z2005 u99 99),Z2891,Z3882⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4114,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R (R Z1321 u94 94) u122 122),Z2346,(R Z3261 u125 125)⟩,⟨(R u6 Z651 6),Z1488,Z2487,Z3491⟩,⟨Z875,(R Z1634 u94 94),Z2781,Z3762⟩,⟨(R u70 Z1102 70),(R (R Z2140 u41 41) u58 58),(R u57 Z2919 57),Z4028⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4139,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1385,Z2369,Z3305⟩,⟨(R u7 Z701 7),Z1539,Z2658,Z3566⟩,⟨Z926,(R u100 Z1842 100),Z2801,Z3826⟩,⟨(R u71 Z1148 71),(R u43 Z2229 43),Z3097,Z4046⟩⟩,⟨⟨⟨Z565,(R (R Z4155 u51 51) u115 115),Z565,Z565⟩,Z1410,(R u43 Z2395 43),Z3335⟩,⟨Z746,Z1565,Z2700,Z3610⟩,⟨Z999,(R u70 Z1938 70),Z2841,Z3860⟩,⟨(R Z1187 u8 8),Z2268,(R u57 Z3124 57),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4071 u51 51) u115 115),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1196,(R (R Z2297 u37 37) u41 41),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,Z1415,Z2412,Z3372⟩,⟨(R Z760 u8 8),Z1572,(R (R Z2725 u37 37) u49 49),Z3619⟩,⟨(R (R Z1025 u5 5) u17 17),(R u70 Z1947 70),Z2859,Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4089,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 (R u89 Z1260 89) 121),Z2333,(R Z3234 u64 64)⟩,⟨Z625,(R Z1451 u25 25),(R Z2461 u64 64),Z3427⟩,⟨(R u65 Z824 65),(R Z1610 u64 64),Z2761,Z3733⟩,⟨(R u6 Z1069 6),(R u100 Z2038 100),Z2898,Z4015⟩⟩,⟨⟨⟨Z454,Z4119,Z454,Z454⟩,(R Z1373 u123 123),Z2357,Z3294⟩,⟨(R u70 Z670 70),Z1494,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3510⟩,⟨Z886,(R Z1639 u94 94),Z2786,Z3778⟩,⟨(R u7 Z1118 7),(R (R Z2164 u105 105) u122 122),(R u57 (R u43 Z3011 43) 57),Z4033⟩⟩,⟨⟨⟨Z506,Z4144,Z506,Z506⟩,Z1390,Z2377,Z3310⟩,⟨(R u71 Z717 71),Z1546,Z2684,Z3574⟩,⟨Z951,(R u100 (R Z1849 u99 99) 100),Z2806,Z3831⟩,⟨(R u71 Z1156 71),Z2239,(R (R Z3102 u122 122) u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4075,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1204,Z2306,Z3198⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,Z1419,Z2424,Z3378⟩,⟨Z772,Z1578,(R (R Z2748 u113 113) u125 125),Z3696⟩,⟨Z1034,Z1952,(R Z2881 u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4095,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1283,Z2337,Z3245⟩,⟨(R u6 Z635 6),(R (R Z1478 u94 94) u125 125),Z2475,Z3441⟩,⟨Z845,Z1619,Z2766,Z3742⟩,⟨(R u6 Z1076 6),(R u100 Z2048 100),Z2903,Z4019⟩⟩,⟨⟨⟨Z463,Z4132,Z463,Z463⟩,Z1378,Z2361,Z3298⟩,⟨Z686,Z1500,Z2583,Z3521⟩,⟨(R Z895 u66 66),Z1736,Z2791,Z3801⟩,⟨(R u7 Z1127 7),(R (R Z2168 u105 105) u122 122),(R (R Z3073 u58 58) u64 64),Z4039⟩⟩,⟨⟨⟨Z528,Z4148,Z528,Z528⟩,Z1394,(R u43 Z2383 43),Z3314⟩,⟨(R u71 Z726 71),Z1552,Z2688,Z3589⟩,⟨Z966,Z1892,Z2821,Z3837⟩,⟨Z1172,Z2261,(R u57 Z3111 57),(R (R Z4057 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1213 u72 72),(R (R Z2325 u105 105) u125 125),(R (R Z3208 u94 94) u125 125)⟩,⟨(R (R Z601 u5 5) u9 9),Z1423,(R Z2433 u107 107),Z3385⟩,⟨Z781,Z1583,Z2753,Z3713⟩,⟨Z1045,(R u71 Z1999 71),Z2886,Z3879⟩⟩,⟨⟨⟨Z433,Z4099,Z433,Z433⟩,(R (R Z1294 u25 25) u58 58),Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z647 6),Z1485,Z2484,Z3469⟩,⟨(R (R Z868 u2 2) u17 17),Z1623,Z2771,Z3758⟩,⟨(R u70 Z1093 70),Z2117,Z2909,Z4025⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4136,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1382,Z2366,Z3302⟩,⟨(R u7 Z695 7),Z1536,(R (R Z2592 u113 113) u122 122),Z3550⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u100 Z1838 100),Z2796,Z3823⟩,⟨(R u71 Z1142 71),(R u43 Z2224 43),(R (R Z3078 u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨Z551,Z4152,Z551,Z551⟩,Z1407,(R u43 Z2389 43),Z3328⟩,⟨(R u71 Z732 71),Z1562,(R u100 Z2692 100),Z3596⟩,⟨Z981,(R u6 Z1921 6),Z2835,Z3854⟩,⟨Z1181,Z2265,(R u57 Z3118 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z4085,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,(R u121 (R u89 Z1252 89) 121),Z2329,Z3226⟩,⟨Z613,Z1430,Z2450,Z3413⟩,⟨(R Z789 u72 72),Z1587,Z2757,Z3719⟩,⟨(R Z1056 u69 69),Z2011,Z2892,Z3883⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4115,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1322,Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z653 6),Z1490,Z2554,Z3501⟩,⟨Z876,(R Z1635 u94 94),Z2782,Z3763⟩,⟨(R Z1105 u94 94),(R (R (R Z2141 u34 34) u41 41) u58 58),(R (R u57 (R (R (R Z2929 u25 25) u41 41) u49 49) 57) u58 58),Z4029⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4140,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1386,Z2371,Z3306⟩,⟨(R u7 Z703 7),Z1540,Z2660,Z3568⟩,⟨Z929,(R u100 Z1845 100),Z2802,Z3827⟩,⟨(R u71 Z1150 71),(R u43 Z2230 43),Z3098,Z4047⟩⟩,⟨⟨⟨Z567,(R (R Z4156 u51 51) u115 115),Z567,Z567⟩,Z1411,Z2398,Z3337⟩,⟨Z749,Z1566,Z2702,Z3613⟩,⟨Z1001,(R u70 Z1940 70),Z2846,Z3861⟩,⟨Z1190,(R u100 Z2269 100),Z3158,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4072,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1198,(R Z2299 u41 41),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,Z1416,Z2416,Z3373⟩,⟨(R Z761 u8 8),Z1573,Z2729,Z3620⟩,⟨(R (R Z1027 u5 5) u17 17),(R u70 Z1949 70),Z2860,Z3868⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4091,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u89 Z1261 89) 121),Z2334,(R Z3235 u64 64)⟩,⟨(R Z627 u69 69),(R Z1453 u25 25),Z2468,Z3432⟩,⟨(R u89 (R u65 Z826 65) 89),(R Z1612 u64 64),Z2762,Z3735⟩,⟨(R u6 Z1071 6),(R u100 Z2042 100),Z2900,Z4016⟩⟩,⟨⟨⟨Z457,Z4120,Z457,Z457⟩,Z1375,Z2358,Z3295⟩,⟨(R u70 Z674 70),Z1496,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3512⟩,⟨Z889,(R u100 Z1730 100),Z2787,Z3780⟩,⟨(R u7 Z1120 7),(R Z2165 u105 105),(R u57 Z3012 57),Z4034⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4145,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1391,Z2378,Z3311⟩,⟨(R u71 Z720 71),Z1547,(R u100 Z2685 100),Z3575⟩,⟨Z952,(R u100 (R Z1850 u99 99) 100),Z2808,Z3832⟩,⟨Z1158,Z2242,(R Z3104 u122 122),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4076,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1207,Z2311,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,Z1420,(R Z2429 u107 107),Z3380⟩,⟨Z775,Z1579,(R Z2750 u125 125),Z3707⟩,⟨Z1037,(R u71 Z1988 71),(R Z2883 u64 64),Z3876⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z4096 u51 51) u115 115),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R Z1291 u25 25) u58 58),Z2339,Z3246⟩,⟨(R u6 Z638 6),Z1482,Z2480,Z3443⟩,⟨Z856,Z1620,Z2767,Z3746⟩,⟨(R u6 Z1077 6),(R u100 Z2049 100),Z2906,Z4021⟩⟩,⟨⟨⟨Z466,Z4133,Z466,Z466⟩,Z1379,Z2362,Z3299⟩,⟨(R u7 Z688 7),Z1505,(R (R Z2588 u113 113) u122 122),Z3522⟩,⟨(R Z896 u66 66),(R (R Z1744 u66 66) u97 97),Z2792,Z3803⟩,⟨(R u7 Z1129 7),(R Z2169 u122 122),(R (R Z3074 u58 58) u64 64),Z4040⟩⟩,⟨⟨⟨Z532,Z4149,Z532,Z532⟩,Z1395,Z2385,Z3315⟩,⟨(R u71 Z727 71),Z1553,(R u100 Z2689 100),Z3591⟩,⟨Z973,(R (R Z1900 u69 69) u97 97),(R (R Z2829 u39 39) u51 51),Z3839⟩,⟨Z1174,Z2262,(R u57 Z3112 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u89 Z1246 89) 121),(R Z2326 u125 125),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R (R Z602 u5 5) u9 9),Z1424,Z2435,Z3386⟩,⟨Z784,Z1584,Z2754,Z3715⟩,⟨Z1048,(R u71 Z2000 71),Z2889,Z3880⟩⟩,⟨⟨⟨Z437,Z4100,Z437,Z437⟩,(R Z1295 u58 58),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z648 6),Z1486,Z2485,Z3470⟩,⟨Z872,Z1630,Z2776,Z3759⟩,⟨(R u70 Z1095 70),Z2130,Z2910,(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4137,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1383,Z2367,Z3303⟩,⟨(R u7 Z697 7),Z1537,(R Z2593 u122 122),Z3563⟩,⟨(R (R (R Z924 u3 3) u17 17) u51 51),(R u100 Z1839 100),Z2797,Z3824⟩,⟨(R u71 Z1144 71),(R u43 Z2226 43),Z3095,Z4044⟩⟩,⟨⟨⟨Z556,(R (R Z4153 u51 51) u115 115),Z556,Z556⟩,Z1408,Z2392,Z3331⟩,⟨Z735,Z1563,(R u100 Z2693 100),Z3602⟩,⟨Z995,(R u6 Z1925 6),Z2836,Z3858⟩,⟨(R Z1184 u8 8),(R u100 Z2266 100),(R u57 Z3122 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4086,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u89 Z1255 89) 121),Z2330,Z3231⟩,⟨Z616,Z1431,(R Z2456 u64 64),Z3415⟩,⟨(R Z790 u72 72),Z1589,Z2758,Z3722⟩,⟨Z1057,Z2025,Z2895,Z3884⟩⟩,⟨⟨⟨Z448,Z4116,Z448,Z448⟩,(R Z1344 u25 25),Z2351,Z3291⟩,⟨(R u70 Z661 70),Z1491,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3505⟩,⟨Z878,(R Z1636 u94 94),Z2783,Z3764⟩,⟨Z1110,Z2154,(R u57 Z3000 57),Z4030⟩⟩,⟨⟨⟨(R u43 Z493 43),(R (R Z4141 u51 51) u115 115),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1387,Z2372,Z3307⟩,⟨(R u7 Z704 7),Z1541,Z2662,Z3569⟩,⟨Z935,(R u100 (R Z1846 u99 99) 100),Z2803,Z3828⟩,⟨(R u71 Z1152 71),(R u43 Z2233 43),(R (R Z3099 u122 122) u123 123),Z4048⟩⟩,⟨⟨⟨Z569,(R (R Z4157 u51 51) u115 115),Z569,Z569⟩,Z1412,(R u43 Z2401 43),Z3339⟩,⟨Z752,Z1567,Z2704,Z3614⟩,⟨Z1002,(R u70 Z1941 70),Z2847,Z3862⟩,⟨Z1191,(R Z2272 u107 107),Z3166,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2320918 ok2320918)
