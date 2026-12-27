import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2281256 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 1450129) (lf 15704563818) (lf 1450129) (lf 1450129)) (lf 132504104607913) (lf 16040714439) (lf 132507192090831)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 8523604031)) (node (node (lf 7084274890716363292816) (lf 16107995248) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194036617376) (lf 1843297) (lf 3277083))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 58829979607107) (lf 109412288176133265261609034)) (node (node (lf 1677893651) (lf 15033491552) (lf 1677893651) (lf 1677893651)) (lf 1387141674337337364) (lf 680003) (lf 132507057856721)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (lf 8389140541) (lf 122610379350171) (lf 8389533793)) (node (node (lf 3020234789) (lf 138555109113976) (lf 3020234789) (lf 3020234789)) (lf 5167947843) (lf 6913024067) (lf 3309873))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 6241755211) (lf 13429734148749316948012)) (node (node (lf 47832447000599) (lf 1867793) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 12617996333166656897094) (lf 2072825)) (node (node (lf 12684861589) (lf 123158724870216) (lf 12684861589) (lf 12684861589)) (lf 34638576148527) (lf 8389369885) (lf 3416479)) (node (lf 56628540203047) (lf 56630151028807) (lf 13208364209366475784230) (lf 3506491))) (node (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 12819226795) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 7895918115861830975622) (lf 128653061865496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 5973401673) (lf 8523833451)) (node (node (lf 10671579287) (lf 14362329174) (lf 10671579287) (lf 10671579287)) (lf 864796144030826654) (lf 52232909938719) (lf 3162383)) (node (lf 1384489) (lf 7896134315035445444742) (lf 136904835916005) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 128106595131529) (lf 8855486620552901755048)) (node (node (lf 1812111379) (lf 16912449541) (lf 1812111379) (lf 1812111379)) (lf 417827) (lf 101553901350691461298487312) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 126456051843126) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 136904298930329) (lf 8523849841)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (lf 5033730115) (lf 123710025113761) (lf 3277089))) (node (node (node (lf 1613957) (lf 3178861) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 129206509478091) (lf 109412288176132714901618730)) (node (node (lf 1946361877) (lf 15704580202) (lf 1946361877) (lf 1946361877)) (lf 11437260579666835947542) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 981871590655615122) (lf 12483280954) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 999920078253801626) (lf 8121098305)) (node (lf 125905692598437) (lf 125907571876035) (lf 15638241477) (lf 3473717))) (node (node (node (lf 7379454313395251101828) (lf 3473785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 6241755205) (lf 132507057873069)) (node (node (lf 84022336846697872777953286) (lf 16912449553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639543) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 2214846491) (lf 131954818023496) (lf 2214846491) (lf 2214846491)) (lf 69823216705567) (lf 123709890977949) (lf 3547567)) (node (lf 100616656707747) (lf 98530627489893313900199942) (lf 130857454854310) (lf 3547567))) (node (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 6375989323) (lf 9298240007367613317292)) (node (node (lf 84628054252196339615170568) (lf 10201579544) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 48934106505241) (lf 8255266875)) (node (node (lf 14966579351) (lf 136354072559706) (lf 14966579351) (lf 14966579351)) (lf 106115691421873) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 57727112224777) (lf 40136939708425) (lf 132506789404873) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 8560226109437932765320) (lf 61030211084363)) (node (node (lf 3422773267) (lf 10201653272) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 132505178579145) (lf 1080995317645164718)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366643761306) (lf 1117015867454455960) (lf 8523817057)) (node (node (lf 3422871587) (lf 15436071014) (lf 3422871587) (lf 3422871587)) (lf 6644359235) (lf 123709622460577) (lf 3162407))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 12684992683) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 85771907383428) (lf 16912449543) (lf 85771907383428) (lf 85771907383428)) (lf 105015777091735) (lf 6241853461) (lf 1085498367650955440)) (node (node (lf 6241361941) (lf 15302393920) (lf 6241361941) (lf 6241361941)) (lf 139101174472861) (lf 1810525) (lf 3187075)) (node (lf 1026915284316102788) (lf 8412634141899923931268) (lf 130307497435301) (lf 3408183))) (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 7449468967) (lf 14832738507) (lf 139104127639757)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 122609976533143) (lf 16712016057)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 106115691405495) (lf 139103322218653) (lf 3227913)) (node (lf 127005875314855) (lf 127007083520195) (lf 130857387475110) (lf 3342663))) (node (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 14027448523) (lf 69826438324327)) (node (node (lf 101715094462601) (lf 15302197288) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184537) (lf 8120901705) (lf 8389500989)) (node (node (lf 87046201075363972919820304) (lf 126458870415456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557171377) (lf 123710025195679) (lf 3227927)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877828) (lf 128108608430249) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 1663051) (lf 59930564976683)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 1387141674337452068) (lf 8855378520966094717072) (lf 132507192107185)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 4094124061) (lf 104576584825608357357961290) (lf 8523620417)) (node (node (lf 11476983971) (lf 15704506474) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 1013431976714698912) (lf 3195179))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 981897982156300482) (lf 1941613)) (node (node (lf 30238247673875) (lf 10201735192) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 1531274456344330260) (lf 811091)) (node (node (lf 14832345243) (lf 136352327729216) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 68725718605901) (lf 3260675)) (node (lf 30239724216359) (lf 1630279) (lf 13208364209916567371846) (lf 3522871))) (node (node (node (lf 1679533) (lf 3473789) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 15906513101) (lf 132507057823917)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (lf 3825541145) (lf 999917878962077846) (lf 8523849851)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 53332690034775) (lf 3244301)) (node (lf 6715398561535624495238) (lf 118211393151171) (lf 57731273269289) (lf 3457353))) (node (node (node (lf 401425) (lf 1867909) (lf 401425) (lf 401425)) (lf 132504104607919) (lf 13893198023) (lf 69826438324271)) (node (node (lf 6789122479188201341064) (lf 138549740404776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120665752) (lf 123709622509769) (lf 16980484285)) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3490073)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 136904835899593) (lf 3490135))))) (node (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (lf 1400875) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 1712273) (lf 16107217008) (lf 1712273) (lf 1712273)) (lf 7084346957107568115856) (lf 16040845519) (lf 132507192090799)) (node (node (lf 7969822190145161560200) (lf 117659958689846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124557991190806554) (lf 136903762043033) (lf 69826438225983)) (node (node (lf 8264866511433774596240) (lf 16644866168) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869298094524989600) (lf 123710025212113) (lf 3178785))) (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 12175256455500821782594) (lf 109412288176133265261609002)) (node (node (lf 1677893651) (lf 1867783) (lf 1677893651) (lf 1677893651)) (lf 1499191) (lf 679955) (lf 132507057856689)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 121510733373595) (lf 8389533761)) (node (node (lf 10773096719422698307588) (lf 16644030584) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5167980613) (lf 6913024035) (lf 3375413))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 7315497035) (lf 132507057873125)) (node (node (lf 30238650327059) (lf 1867921) (lf 30238650327059) (lf 30238650327059)) (lf 4362543159) (lf 12617996333166656897046) (lf 2040037)) (node (node (lf 14832345237) (lf 15302459464) (lf 14832345237) (lf 14832345237)) (lf 34638576148511) (lf 105181121531399715726917660) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 128108608413863) (lf 3522875))) (node (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (lf 16040452267) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 7896026205551422750854) (lf 131951596797976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 8120901719) (lf 8523833435)) (node (node (lf 12819095707) (lf 15302606938) (lf 12819095707) (lf 12819095707)) (lf 860289795624386718) (lf 69825364451407) (lf 3211535)) (node (lf 31338833174565) (lf 8486430125394151096454) (lf 128108608659657) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 128107668971721) (lf 9150634525732254580904)) (node (node (lf 3422724115) (lf 16912523388) (lf 3422724115) (lf 3422724115)) (lf 417811) (lf 123709085573321) (lf 1080995317913796814)) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 136903761928345) (lf 8523849825)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (lf 5570601027) (lf 123709890961617) (lf 3178789))) (node (node (node (lf 73735) (lf 3244397) (lf 73735) (lf 73735)) (lf 4094009381) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 204821) (lf 16107233392) (lf 204821) (lf 204821)) (lf 11437233557518980268054) (lf 6107586627) (lf 1085498367919587504)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 122060556427418) (lf 8120967233)) (node (lf 774711505958748292) (lf 125907840311491) (lf 15638241445) (lf 3506485))) (node (node (node (lf 237585) (lf 3506553) (lf 237585) (lf 237585)) (lf 3154468903) (lf 7315497029) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 16912621692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558569) (lf 122610110881991) (lf 8121032793)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 139103053766861) (lf 3383707)) (node (lf 127004935774371) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3457347))) (node (node (node (lf 1695879) (lf 12483338298) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 6375989319) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 100066832859176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 66526426882073) (lf 8255135803)) (node (node (lf 14966841503) (lf 138553095848026) (lf 14966841503) (lf 14966841503)) (lf 106115691421857) (lf 105785658228184424664121374) (lf 3326223)) (node (lf 89464347826477860678582308) (lf 57729259986953) (lf 132506789404841) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 8560262138234951729288) (lf 61030211084331)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 132506252353741) (lf 1076488969238724782)) (node (node (lf 87421711769747) (lf 12214845494) (lf 87421711769747) (lf 87421711769747)) (lf 104466155389082) (lf 1794139) (lf 8523817025)) (node (node (lf 6644129827) (lf 131957099724906) (lf 6644129827) (lf 6644129827)) (lf 97322144410151951708749891) (lf 1013431976714764496) (lf 3309863))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 85772108734596) (lf 16912539772) (lf 85772108734596) (lf 85772108734596)) (lf 101717107859607) (lf 1531274456747098180) (lf 1085497268139327664)) (node (node (lf 10805813403) (lf 126456722931776) (lf 10805813403) (lf 10805813403)) (lf 864795044787617948) (lf 6241869901) (lf 3195139)) (node (lf 1368103) (lf 1026930679425286276) (lf 15369543845) (lf 3424567))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 15906480331) (lf 139104127639725)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 4362543145) (lf 122060287959238) (lf 16711884985)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 106115691405487) (lf 1135028616763637916) (lf 3326217)) (node (lf 127005338427555) (lf 118211393167559) (lf 1908841) (lf 3375433))) (node (node (node (lf 927837191354318982) (lf 14630821978) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 14027448519) (lf 61030076833871)) (node (node (lf 101715094446217) (lf 126455112319016) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 5973286937) (lf 8389369917)) (node (node (lf 106113677910169) (lf 128657893703776) (lf 106113677910169) (lf 106113677910169)) (lf 106115557171361) (lf 123710025162959) (lf 3375385)) (node (lf 128104984289445) (lf 99135754527523827993837576) (lf 136905372803301) (lf 3408215)))) (node (node (node (node (lf 73733) (lf 3539303) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 58829174317131) (lf 61030076801099)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 1387141674337452052) (lf 8855446076609906933904) (lf 132507192074449)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 8389107771) (lf 104576584825608357357961242) (lf 8389599345)) (node (node (lf 93469629776035) (lf 136355548954736) (lf 93469629776035) (lf 93469629776035)) (lf 111063963566275) (lf 1013431976446263456) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3473779) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 12215001142) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 1531274456746983444) (lf 811059)) (node (node (lf 10805813397) (lf 138551351017536) (lf 10805813397) (lf 10805813397)) (lf 35738356244535) (lf 68725718605853) (lf 3293443)) (node (lf 56628003282983) (lf 47833655337027) (lf 13208364209916567371814) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 3506557) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 14832738501) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 123155503644696) (lf 118209782145171) (lf 118209782145171)) (lf 8120639529) (lf 122060220711062) (lf 8389615723)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 69825498701911) (lf 3260685)) (node (lf 8486285992611741450374) (lf 127007486173379) (lf 66527500509225) (lf 3490121))) (node (node (node (lf 663569) (lf 15435874309) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 14966972619) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 11275321384) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 136904298930391) (lf 139104060407996)) (node (node (lf 123705863938201) (lf 15033417824) (lf 123705863938201) (lf 123705863938201)) (lf 869299194305118384) (lf 1008928926708908190) (lf 3522841)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 128108474212521) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827026571307) (lf 114912455598217) (lf 9150666052579048063176)) (node (node (lf 1204243) (lf 16643981317) (lf 1204243) (lf 1204243)) (lf 450611) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 136904298930377) (lf 14093884496544365527102)) (node (node (lf 8265006124671624773776) (lf 16913301628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 123710025212065) (lf 3211553))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 12175328513094859710530) (lf 109411845445267746617638954)) (node (node (lf 172051) (lf 1867911) (lf 172051) (lf 172051)) (lf 34638307581975) (lf 6107619411) (lf 132507057660081)) (node (node (lf 120409073868947) (lf 136351925076026) (lf 120409073868947) (lf 120409073868947)) (lf 8389107741) (lf 122610245001371) (lf 8389402689)) (node (node (lf 95119098552483) (lf 16912466044) (lf 95119098552483) (lf 95119098552483)) (lf 11953832472922519257092) (lf 7181459523) (lf 3391797))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 5436448837) (lf 139104396091627)) (node (node (lf 47832446984211) (lf 16643981329) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 12617969311018801217558) (lf 2072805)) (node (node (lf 14832607389) (lf 126457259802696) (lf 14832607389) (lf 14832607389)) (lf 69823216705591) (lf 123709890977997) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 131407143297191) (lf 3277119))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 6376005711) (lf 9298240007368016167084)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 5973401625) (lf 8523833403)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 69825364418639) (lf 3244303)) (node (lf 57727112241189) (lf 8486466157489704943750) (lf 128108608659625) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 1812127763) (lf 1032197) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 132506252353743) (lf 1080995317913796782)) (node (node (lf 50031738707987) (lf 131953610063926) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 1008925627905540248) (lf 8523849793)) (node (node (lf 6644080675) (lf 136354877866086) (lf 6644080675) (lf 6644080675)) (lf 6644342851) (lf 123709890961569) (lf 3227941))) (node (node (node (lf 188423) (lf 3309933) (lf 188423) (lf 188423)) (lf 11879686315) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 237589) (lf 16643981319) (lf 237589) (lf 237589)) (lf 11437260579666835849238) (lf 6107586579) (lf 8892402629997261095088)) (node (node (lf 2214830107) (lf 117660629778496) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 120960977551514) (lf 7584096321)) (node (lf 1026913085091496068) (lf 125907840344261) (lf 128108474179749) (lf 3522869))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (lf 4228243499) (lf 14027432139) (lf 130307900350669)) (node (node (lf 84023517546408279781031942) (lf 1032209) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 122610110881943) (lf 1693419987324829752)) (node (node (lf 6375612447) (lf 138551887888456) (lf 6375612447) (lf 6375612447)) (lf 69823216672799) (lf 139103053766813) (lf 3178761)) (node (lf 100617059377319) (lf 113812943986883) (lf 127558852591782) (lf 3342661))) (node (node (node (lf 1433759) (lf 12885991488) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 7449731143) (lf 69826572574827)) (node (node (lf 84628054252200188107194376) (lf 102265856147496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288604825) (lf 6510288969) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 14630764634) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691389105) (lf 123710025195735) (lf 3490067)) (node (lf 89464347826474012186542088) (lf 57730333745221) (lf 136904835915977) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 8560262142083443769480) (lf 59930565173323)) (node (node (lf 82814444134824463330082835) (lf 12214919222) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094058533) (lf 132506252353737) (lf 1974385)) (node (node (lf 102815008792731) (lf 105565599039546) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 52233044189211) (lf 8523751521)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 8302034753247350751392) (lf 3408169))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 1237015) (lf 1032199) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1531274456747098132) (lf 1007715)) (node (node (lf 10537361557) (lf 128655746220096) (lf 10537361557) (lf 10537361557)) (lf 1135011022429847708) (lf 8389369947) (lf 3219847)) (node (lf 30239321546787) (lf 1026932878448541828) (lf 1062977070777794724) (lf 3473719))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 91277957943850287122169894) (lf 14027432133) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 102264782405656) (lf 118208171548823) (lf 118208171548823)) (lf 4362543129) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 6375596055) (lf 15302574166) (lf 6375596055) (lf 6375596055)) (lf 106115691405471) (lf 1135030266232406172) (lf 3178765)) (node (lf 127005875298467) (lf 127007486189767) (lf 66527500755017) (lf 3408201))) (node (node (node (lf 139273) (lf 15033475168) (lf 139273) (lf 139273)) (lf 106114751783081) (lf 14966989007) (lf 61030076833839)) (node (node (lf 119307280490633) (lf 128654135607336) (lf 119307280490633) (lf 119307280490633)) (lf 1116998273120780440) (lf 8120901657) (lf 14020088513050138345532)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 106115557105825) (lf 123710025162911) (lf 3408153)) (node (lf 128104984289417) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3424599)))) (node (node (node (node (lf 172037) (lf 3228009) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 84672462880915) (lf 14362402902) (lf 84672462880915) (lf 84672462880915)) (lf 1387139474911428628) (lf 712787) (lf 132507192074417)) (node (node (lf 120409073885339) (lf 15302344762) (lf 120409073885339) (lf 120409073885339)) (lf 4362575917) (lf 104576584816600607743361050) (lf 8389599329)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 1013430876934635680) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3506547) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 1053962173398212802) (lf 68726792478797)) (node (node (lf 30238650343447) (lf 14630920282) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 1761367) (lf 679987)) (node (node (lf 12684894365) (lf 12885934144) (lf 12684894365) (lf 12684894365)) (lf 69823350956091) (lf 8389402717) (lf 3326211)) (node (lf 56628540153895) (lf 56629748359235) (lf 13208337187768711561254) (lf 3391803))) (node (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (lf 16040468655) (lf 15906480325) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 15302066200) (lf 118209782210711) (lf 118209782210711)) (lf 8120639513) (lf 1777753) (lf 8389615707)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 52232909938767) (lf 3293453)) (node (lf 8486322024707362447494) (lf 127008023044291) (lf 13282196226605860044872) (lf 3162443))) (node (node (node (lf 1187977) (lf 15436128358) (lf 1187977) (lf 1187977)) (lf 132503030833321) (lf 16040714443) (lf 69826438291503)) (node (node (lf 7969822190145161576596) (lf 102266795671606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665770) (lf 123709622509721) (lf 8523735135)) (node (node (lf 123708011454621) (lf 15436906598) (lf 123708011454621) (lf 123708011454621)) (lf 869299194305118368) (lf 1008928926440472734) (lf 3162395)) (node (lf 8560118005452542083208) (lf 119311039013063) (lf 136905372803273) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 128107668906181) (lf 9150666052579048063144)) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (lf 483379) (lf 1712209) (lf 132507192058031)) (node (node (lf 32437539397651) (lf 15302311990) (lf 32437539397651) (lf 32437539397651)) (lf 103916399583387) (lf 123709622395033) (lf 8523849849)) (node (node (lf 1335331) (lf 1867902) (lf 1335331) (lf 1335331)) (lf 4765294659) (lf 123710025179297) (lf 3244321))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 120410416455883) (lf 109412288176133265261412394)) (node (node (lf 1946361877) (lf 15436144742) (lf 1946361877) (lf 1946361877)) (lf 11437260579666835947558) (lf 5839151171) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 122060556427466) (lf 8121098337)) (node (lf 125905424130211) (lf 112713432342723) (lf 7181459491) (lf 3424565))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 6241787981) (lf 132507057873101)) (node (node (lf 47832447049751) (lf 16644186232) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 12617996333166656798742) (lf 16913465572)) (node (node (lf 1302559) (lf 128656283091016) (lf 1302559) (lf 1302559)) (lf 69823216705583) (lf 139103322218715) (lf 3514795)) (node (lf 96218610196643) (lf 56630687948871) (lf 130857454854342) (lf 3350935))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 5302214727) (lf 9298226494919463764140)) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 66526426882121) (lf 8255266907)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 106115691421881) (lf 69825364418591) (lf 3260687)) (node (lf 31338833174537) (lf 1646665) (lf 136905372803303) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 7969930299079227113608) (lf 61030211084387)) (node (node (lf 3422740499) (lf 1089662) (lf 3422740499) (lf 3422740499)) (lf 3691405347) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 10404224882845128286226) (lf 136351656640566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 1117012018962432152) (lf 8523817073)) (node (node (lf 2886000675) (lf 138553901154406) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 123709890896033) (lf 3309861))) (node (node (node (lf 319495) (lf 3342701) (lf 319495) (lf 319495)) (lf 11611234469) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 86321931657363) (lf 16644104312) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 6241804309) (lf 1085498367919390896)) (node (node (lf 1946378261) (lf 123158187999296) (lf 1946378261) (lf 1946378261)) (lf 139101174472877) (lf 122060489179290) (lf 3162371)) (node (lf 1026915284114751620) (lf 918844288368394372) (lf 15906676901) (lf 3359031))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 4228243495) (lf 13758980293) (lf 130307900350637)) (node (node (lf 100615582834835) (lf 1187966) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 119311441649815) (lf 16712016089)) (node (node (lf 2080595991) (lf 13422805064) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 139103322218701) (lf 3211529)) (node (lf 127005338443943) (lf 118210990497987) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 1695903) (lf 13422862408) (lf 1695903) (lf 1695903)) (lf 91882494649641645491191824) (lf 7449862223) (lf 69826572574823)) (node (node (lf 101715631349911) (lf 117659019165736) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 8120967257) (lf 8389501021)) (node (node (lf 1318945) (lf 15302656096) (lf 1318945) (lf 1318945)) (lf 106115691323553) (lf 123710025195727) (lf 3162391)) (node (lf 89464347826477860678582280) (lf 57729259970569) (lf 136904835915945) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (lf 4094058517) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 4094124077) (lf 52232909905995) (lf 8523751489)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 1013431976714764448) (lf 3457321))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 17044108140563) (lf 1106046) (lf 17044108140563) (lf 17044108140563)) (lf 104465954168998) (lf 1531272257321074708) (lf 1007667)) (node (node (lf 12684861595) (lf 131954281152576) (lf 12684861595) (lf 12684861595)) (lf 1135012671898615964) (lf 6241869853) (lf 3227907)) (node (lf 56627600613411) (lf 1026932878649892996) (lf 1892455) (lf 3506487))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 14832771277) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 8120705081) (lf 118761685827734) (lf 136904768684216)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 1826911) (lf 3195149)) (node (lf 127005875364007) (lf 127008023060679) (lf 66527500754985) (lf 3424585))) (node (node (node (lf 270353) (lf 1867781) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 16040730831) (lf 69826438324303)) (node (node (lf 101715631349897) (lf 136350717116456) (lf 101715631349897) (lf 101715631349897)) (lf 1116994424628641944) (lf 66526426767385) (lf 16980484317)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 106115288670369) (lf 122610245099727) (lf 3473689)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 132506789388457) (lf 3473751)))) (node (node (node (node (lf 303109) (lf 3309929) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 58829979639883) (lf 58830516477995)) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (lf 1387141673934684180) (lf 745555) (lf 132507191877809)) (node (node (lf 102815008776339) (lf 126456320278586) (lf 102815008776339) (lf 102815008776339)) (lf 4362575901) (lf 104576584825607806998102042) (lf 8389599297)) (node (node (lf 2751766563) (lf 16107159664) (lf 2751766563) (lf 2751766563)) (lf 4899512387) (lf 7181492323) (lf 3457327))) (node (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 1679437) (lf 68726792478765)) (node (node (lf 47830836387863) (lf 15033573472) (lf 47830836387863) (lf 47830836387863)) (lf 104465886920854) (lf 47834326425623) (lf 1666398938913718322)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (lf 69823350956087) (lf 8389369933) (lf 3350935)) (node (lf 56628540137507) (lf 47834058006599) (lf 13208364209916567142438) (lf 3440955))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 11745452199) (lf 15906611405) (lf 139104127590605)) (node (node (lf 6715326495144419672198) (lf 126454038577176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 6510288983) (lf 8389615675)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 864796144299262110) (lf 69825364451415) (lf 3326221)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 132506789404901) (lf 3244363))) (node (node (node (lf 1319057) (lf 15704342533) (lf 1319057) (lf 1319057)) (lf 132504104607917) (lf 14966972615) (lf 132507192090855)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 8523735103)) (node (node (lf 123708011454617) (lf 15705342058) (lf 123708011454617) (lf 123708011454617)) (lf 869299194305052832) (lf 1004422578034032798) (lf 3244315)) (node (lf 8560118009301034123400) (lf 114912455614601) (lf 136905372803241) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p2281256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3820eec03703b9076601b81d881c700d407143af80520eba059c025016506c601381b0830b01fc0c241df806e077a0edc03703b50ed601483b4876300a41d843b780520eda0d7c027035d06b601381ac8357009c0d54099804a0262557c44f155d298e0148a62960b05142aa8b0380b20cda580c043020127c62cc859302fe143a41bc855106e27c257fc17907052bf624184750d612bee35584770d652be616389cc904f20cc4134af787ae13e42064af58086040a579c1a904011e9e42387a6904721544114af182660df2577c15906192bb60b2830c95d7124c2cc4ae98c8e192402d4ae7842a0c2a3b0c76100c92b96214863095c708cc1104a9587862a52129c25304a20a9a098c13105351d76029880b0eb92b862af8adf894a13022c8c5910d65116635584590d612b760af838095b705f41bf47338e66001256cc247048a0a9a56bc32902f20df209ac09f0535026604c813501612b560cb81ae95a7066418541bf837e168c2dd4ad1843a0c2a567c177024605b2565cacb0b712b3630186d695971ae42624a2d892a1ac24e1c313061604dc4e146658cb228b2331c66300b21992564c1d1056d2b1e146834505fd2b160ea82be9587030427484c49583277c14c4abf8a9e154402d433380ae01641994abd89be29ea55dc35901a60ae255cc459092d0b2e165828d06760a9a55bc8370d7d276e2cf89da956b06f455585b8944700dc5114ab3850e0a1447e4ab182ce136a3b0c84d0ec12abe1cb843a950b1afc54284c0955b0a1c14c4aab93b20a9a3f4c8470fd11f5e42387d69553167c3388a8e8f731f243dc4aa7877202d426d4aa587862a8e26085b91543205c3fb4a01877213023f6c7ed14020a6a3f3c7e710aa2a7e42286cc953b17d435942a5854a16fa4eec2a913ba0a9a3b2c76500c92a6e1e184c494e700540928a72953306641104a978d2218c254ac59f0b712a4e0ce8a9181560a72547c1bd0b752a361428741837a1afc2dd8741106d2a2e43187b3908e1eca40ac84710292a2606b82e30201233e27a80ab119e1b32543c7f9101e1eda542c7f310aa20da51dca3b14ed2a0e16f8a7c9503130c53fca39108529f62ed86cc8fe30304261474b8fca03043a587f1098529e653c829a94f712742594a7994721e8a53bc49d096926be35f89af0d9929d60ea85cc94e710ec2974a718ce216e23a1c7430de929be1e185bc94db19c42dd47af8942128c4dd47738f5e217c3b943e9898a0fa40744733909e1cca3abc75700c929ae14282a8884718a431184430845230e053829a8f2f02ac3cb47318e621b1446147558eaa014a465c5570b31231e24e80ab09691cc646588c70d86230a397c7310e5d29a61e184c0919f29a442548cb919e232a534c7470969233e38388ce94cf02ac14d4a65840e082c28d851902120434210841d13751f7642687dc94c70e5c22783b49457124c5154a6185c2297e0e881fe940b0cc45024a5d8d0e074c2e44a5b85c20ada52cc17d0aa2165a51ec3df1479295e22f805b0aa2199a52ac45b075d294e1ee8a530b8e136c343868501ba01ca529c01707ba171c2e6868703b129464b784fb12a9293e22d83b4949b1a1c3584a4b85b2292601d80ec87fb13541fe84da938b056c0b3837e904315344e245178dea21443a58821106a188428b86be948f141c2cd4a4587aa171a503c17f140d290e140837a94831acc12e86a88fb320cc3ec4a3f8ae60f4c26c4a3d8d0a171a3fac8470fe928ee4e384c09473217c3f84a37878616e23b5c80d0e7f019439f876a946b0c6c17f48119022217c3e94a33872a0f8a518c3b909b528be0928312945b195c02d4a2b8cae1aca50bc65b142d1d0e3a187e894530d4415c4a2783a21722512c3d70b8d288e13280729443158c33b87048f4b21543d24a1f89f2135250ec5d50d99286e2b684d49433125430082810d61285e32e805a942b212c3bcc80f0ef1284e33885c08efb21343be4797893a12da3a2c7450f2d284635f87a310be20d2507c32b06191986330805a941b0a041c0485390aa214a505c1d105751d063a08812941315e426d4a0785020e0a3d6c4370a5d1d263a487ac940b0cbc02d47478e8e1fb2501c7ed1403203c3d549ff90aa1f9a42ec85f10b927f642287410fce12da4fdc9eb108527e61e085b893ef12342cc47bb8e961eea3edc7470fb527d61e384c108de16e24f9c3d70b991f3e42087ce93e3167c35f49ef894a15741e384c093bf277c3d249ed850e0c6c14c49eb90be20424f0c48113c127a610e863693cf072c2f785cc93cb19fc31b49e390be20824f0c26900e5114e229852c93bf215442249dd818e03144eb49db854e16ec4ecc7b5102f20cc40b49d7837e07044d9c9b30009275608a830c93a70c340b5852a93a3049429549cf86aa0c324e6c0c10551272e0de82a6938f271c3f849c98e821e9414d49c78e961f924e2c54b00b5270e3198637047e114c02d476384ca066a3abc7630e6b014c39a875693831cc4052872f8e5e00124dfc4370c6926f605689bb800a014c397884d0ea926e642f87ae8ca3194c328805a936f0f5c26949b58e121c3c4bc86c112ed26ce0328733109e1d8a4d8c76300c91d0e3a18856935f20d442f8842935b0e5c31849ab81ae135a4d4c1d10b99269e16b88fe89df269c27784e312a5269e4ae84df12ed) (q (ReplayFast.packedGroup 6 0x3c0088034970b05fc0814b8382820cd25c0c14506692dfe1d785b496fb19fc2e44b7b86e228aa5bcc55f12a92dde249859c96eb05fc171810296e70dfc2c786b296e309fc1bf4b6f893e146a5b6c27f0d5d277e4ef829a96d7138c5894b69831608941074b67815603a252ac77b0ff512c60bf8a548193127405284b1019129561718a5496cb1d1c3b64b6382fe165a1d8c3f9072a0ec23b5c76b0ad12d862d3873696bf1e1403b4a898aea15cc58546618cbe19821f8c3a307e11d360bf84fd1511025624f8287014a043404a42458e9a006a0f6c1f103da091403c4b5d8ada165a28fc51f0a320434084853313752ca6143831916512d163ce808d16892d6e05584b6936f13e44db4b598b721ae42604249849209440f740c98192130a0dbc5a3036e16ea5abc5a50e6d021e1dd8b52805b021c0164247848e07ba500c49d14012d5616c8a6696a7129c2604b51893a13021d2c39107492d3e16c88c312361cd25a6c47908752d265a48526969700ec1f94b4982ca14b25a3c0b501d104c61438130944b178c5124131863204c25a2c20f06052d0e0cf829c91870a1c18c88c296830d241a389b0967f057c2be48ab851a22aa59ec44d05052cee17189409673053c046811080eb003c03a4b37801e20ca59ac09f053d2cce13f86b2966319c44c64b2f955a246c596c19f13752cae254808d09852ca6056829e964f128c05284b4964b205c3af446d88da1302591c5e9144925ce3388972964312842518732819b02340664b1f8332087a58ec2f10a061b5c06580d709aa135c15c82bb0aee170c1ab800f03b52c6e24e8960867724f419d891296331fb453b4b1789660e361c687fc874312841d084b289ff13fc20b4b15894216943b44b13893a130a588c49d0ed12c3e1438319015a0a6a586c15f06fd2c2e008800d006d2c2601d81ee960f11ec5574ad58b42168c4d94ab98cfe171a55bc2db12370a1c48d4a6d833e06843d74a658942128c3974a5581ae03f2529c4ad0e6d293e23f80cb0af528ce2ed89429427035c26a4a0f8b4a275e25587fc936b06ec0db89b29283035c15c491b862e068414c48d1895a12ac08589b2917b1efc40088cf05f922de26f84e1128122ce2cf8aa4915f0d144e548ab868a0aa2454c4730505229e1a483470ead229608689ba8ab325bc4aa855912c5012645e8011001a003c02448a1807e00143e6489f8f720a9a44ec2870ff9226e0188467074a00143e847df8e6e1f7a44cc4a50985225e16d82c911d5225637286e31235224e14682a6912311d423f8414911708744e142d185a223ac16f88d285a30b4416788d08307057c0c1488784c6099c0cd488383a61742440c21d15d218ca43ecae90c6121d62f485c690e700e401a84d690e311fc1f2486f8b3e29b2436c33d068a23fa435c165024d219e433898090d31b7c36c892880fb05a4070404780fa011a433c63b12fd219606d82b890bf08b4319485580ae049a427c039006e174225fc4bf0555213631888470cd121060cb8840908f18c41198636908308bc0d540199106006241fc871109920f64368846907721a44204839911620fa41ac875107920ce443883a9063223c41c481d910220d2407c86f1065202e4328830900b21f440e47c790f2203a03ac867101501ce4358804809321cc3e3403386a2283a011c0230065009e01389b4808f008c024404580460112020c023008d006e03a801a807b01d401e402b80ea010200dc02b003500f6015803c808300ac0204011802201ca007c00f00e500360068072803322ac00c484d913a0062423c8990031210644a8018907f22cc00c483d9142006241dc8af003120e645b8018906b22a400c483391360062418c891003120764538018901f229400c480b91260062402c89700311f1e44f801880d301a400c406780ce006201cc039003100de01b8018806700cc00c406b80d6006201ac0350031014e3e38052800b1f1c00247538f8e1d4a032c80b00c91cee405873a8eb720c43ad473d90621cf239cc8310e711cde42087368fff210440e478d90821e323b8c8410ee11d4642087508f33213c3cc4791909a1e423b7c84d0edd1da642387688ffb215455b47f990aa1ffa3dec8550f791d9e42f87668f93217c3fe47c38f921f0a3bdc7c90ef5025640780948f97203c402479f901e1fe21c9c8330725095641982548d7f20fc35f476d907a1afa3b4c8390d7d1d9e41a86be8ebf20ec35f43938f960e4a12ac79f04a902563b6809480cb1da4032475b8ece0192029c75f00a51d663ac80528e7b1d6c02940058e7a001239dc73b00091ce639c80048e6f1cdc00245178db6145a467c6e914c912260088a52879700bc4eb426f85ba233a0b8c59f1425032e1718aba805b00b4065407980f209ba03bc07702e1068e00f81a2819b00b406640c9805a03220e2c02f0389070e01781c2879300c41e443a580620f2a01fc0210749006e00d803e807b006c01e407b80f61222020c01b008126d61178ad48107020c55c449b807228ca014c02914a912660148a4e892f020c24d43e580720f921f0c03907c10f8e01c83e2876700a41d9404980660122141c083092d02c60418498804b0094058408181020a0a0c0c715136901fe03f8180808b00cc02240478066011a0c1c07f0305278601c89e081bf00d406f40e1806a) (ReplayFast.packedGroup 6 0x72c0fe4c6389f6134a630c1d70b91317e3fe88610e09317611d830a8c571cc421b842f023a049402d862b00d1316e21a843707c1316639885fd092a14145e4859305e20bbc0228ba1082a0e5424c4c578bfa14142064c5588a210ea629c0550aa9314604d812687ff1cc40068b8687f70fec1ff8460989f298c29785270272116c2aa4c4d81aa1352625c7310436270a4eec49d09be2a1435f83c7078a1ee44ee4c4987a6134a612c285093a030405584e5058e27343d887b713fe1de43cf84b50a62232a4e4c9c91399306e398800f0022003441c4bbd82ce27825cfc04304012e3602181fe9617099c3754a6d81ba1352375c7311615147e375851e9137127c536468d850a226a345c68b00e21a3228fc49f0a3d032605580c8806300c45cf4a6d850e2e324dac01f14d900be01789b494f3175460d4811850e2ef2274c4e91021226e1638a78871f0e3c44d4a0f8dce283a538c59f14e130563438c14958f1b9456340cd829e033258fc25f163d303e23c8c24832f065c6074b8981362e22623c39d08193116398800f001a00444024c438e62003c0068011107929165228c4097f7026c5fd4c418e620034008800f109d30fe48886c1121d288e3988a229617003c5854c3d8ef61fba61dc19d073a16d261cc28d055530de1a28892957b14f455e4c35802a049a619c501082d08a605582c7053507ae115822903d512fe25f87f098631de40764c2f843a18ca0e4c1c9056d30b6009802498570a141554af9850a2be2614c0e11511309e0d8819a984b0e641f14c23894a157c5344ac987862b2a406c53f074612ca2b5c73f101a15aa05fc0bf0ace130a237c2e1159111b6237846c984310dc29349a98bca26a260fc2d91735307609283109837139c5524c19824a14b25a1c28916852f960818101012e038a1f2c41507ca105a5d2c2810d552d661988650897f1af425f4a8985762f9415c4763843a18d2315c62b047a1d8c4e144c193d628e452984c1098e19ec35c84a709522e92529c9eb14722d6245dc4e91549173e22f814500b512ae2558a528b2b12542f488bb07ae13e457b8c1918362a241da8a6308ba173c60e8c130aea16540ad84d8983b1a142b984848b9f1a1c2e782590d59306e60c88bb0bd20f5c27c849515ee2a2424c4c19917617a41eb84f9092a2a2420a8a25147a17343438c130aea136406a80d9008a072c0114a89802e171c26985cd0d0e2a2260bc49f09e226ba60ac5eb039e1722609c8bb001e0034008883a971f0a043594b53917224ec38989a491731c1c38f893c905f014c4178640901722e40078011001a202a1c3c38716a5001e0038b8e9513001c5444b87800e2e1a330c0070cc11936003864c9617001c5854881800e2202445c007111501a6003806890fb001c43e4067800e019a01ac007006901ae003806a806f001c01b4873800e21ca01cc0070071213e003884e8ccb001c3324abf800e2afa4e1c00713852ba60038ae894af001c52b4a17800e285a502c00714092086003882080b7001c02d4651800e1942608c137024d303e117821e981b04ec1bf4c0b892a17a42084c09898a11ac2614c07817e130c0a680e69197130c46580e6980b0064387883098070b8415e4c018a0a2f225ffc0dd05712ff62ff86d697671a245d94bfb82c203825fcc6970b312fde2f58a2697eb0f8c26d4bf3817e15845894bf1894a157c2614bef891a1aa2174c5ef05d12fb629384830c612fae0558bd497d30b8c06b8a2897cf035c27e8a1a97cb09940ed4be385c605fc1bc4be183b60afa5efc0a101d106260c8818905312f7614884a30ff92f6e1cf89ba919705bc4654bd98db620da5ebc4e50fe12f5624f853509692f4e3ac878d8f1a068a44fc1bd113d2f4627e84d4979f086c31b4b2d84d20d82463c1a116590efe2b283bf09810fa624e84e501562e6c14d87a30f5628e43bc83e88fdb02ac27287ed118d1d2e24f84e5118e157c3a54bcd89f613525e5c0e90ee60aaa5e4c5fd0dad2f1e0ec85c8978b07642e8488f8cee1d8243cc089021d002e2fb85b480130414186400780160024003888f10f220e25e0c70f003121e63628878911f223c0058009000e2f045e1c70710652f063618878970b14245c24bbd893e2ef25dfc1230a5e18bc1894bbd81562e325ddc76710852ee624f84b4976f138c53b4447888a111c53d4bb5893e09ba5d9c21b0c652c8e33f8b22976305ac0b2830e975f171c2e6868703b12eb6384801894ab29540744bab878600ec2e980ab09ca12743d487a30f561f6451c87470ef20fd453484b51496121c2ab853102de166253cc49d09ca02ac53c87f0975319143184ba787862ad25d2c5bd017e26d2326c64f0c9a016a5d1c1bd0b420aac06287368ccf015c02a86669543131455085bc90230f0c2ec803b0b7a20441fa4ba18bfa105a5cfc3c5078e26ca5cec7b90d7d2d6e24e84e516b52e6e24e84e501561fb425b4b99892a10521f2c39507c92e5e24a859c972b04e41884b9389ca231a5c8c2a9139327243d848bf861a08c4189420d8496063c106415f82be01fa41ac8bf001e003441a4b8f8a5614bc0a2845100b502f64dc876705520a9c2d080b9017a0f2a5c6c31b0a6a2e2e14d8a0309692e260b080de849f0aa412782aa8777129c1dd84c485d3074417481fc882717ec0218412970f))) (q (q (ReplayFast.packedGroup 6 0x1b040c0c7270302266c38889748e4f267c4bd87271345353e35783690df535365318d291a3a34dc42a85271a9715bc68d85fd0e412156008800d10aa0ed26a4c3c31979351668d8011001a34ee6678bc318350d9e699899d14c604ec036826904ca096c2968d37081234ec6a286af0d820d9a6a3c6fb06d616721b3c5d10c0e1bec653836703ed35160368a630a5a0ccc69d4c35986a1b943708920986b24a4374899886671bec1998137186a0ed269dcd3b1a87261c6a0c9851a7f1c244c04d3d8f861afa681cd030e371c6c4d18709133534ee134825b1a661aba69cc4f1128d34de1d983b7002a2152699c40308aa0eda685c4550d5d26761fc839507651c8e391899d13491c8e68587228e371c1c38d4d1f90ce2612348c25b04d21aba09dc13b002e347c69985ad1a6e003c091816b0a522abc217821d075e18cc2f185f50d2134de1328d35842e066a699cd1f0276005c1da8a6307660164293816b001e288c10b8d330c06309a64cc9871a16267664c899c9a171c246854d3382d6003c1a98b531a5714b418286fa9a1334246954d1f8b52347a698c8690dca249a697c26904c218ca68fc017076a298c02b8d1e8e4724f4391899e9a5b21a4695c6d91349347e68f8d2982d6058c2944d1f8026347a693c709124529be4b0899114de253a692c987193f1c2c4b74a35850e28d209dc5a9193d03fe07f81010276009264dc59f0b751c863908c9a9a47127448c4d21880e0fe42694c9f993e01bc5318013002e0ed402b8d1f824e14b268eca630a59346e2b78d168db31b64370899696632cc44ca4d1992fe19c44be4d158bfa17cc1d94c9f8b52327a5a9cce916a5327e64f8017076a298c1d9805908aa17a430080710a5a149c18484831a2a309a68bcd171a27344c4d0871112f1345e4bd89a30e3a269268ac1dd06a23442686cd0d1a271c1c38589769a2302043574d0d92f61c744d14d05934a257c2ad8978993f327c3618c9f002e0ed453183b300b211541fc85ed0c0634346824d0f92fe167c4be4d0d8ade14b418481b100e23432390c721133e1c2c4ba4d0d833607741a886c11a1a326e64d899c9a1b342c390c1810e4225ea685c99f0e1a24da684c6d90db6266264fc5a9193d341e34688e69a0b1d8c3458484993f298c293852d0ade0c1464f453d8a7a25ba64fc6fb193d340e4ce89a50e1e2682680c285054d327e64f899d13421c9c4bc4cff8b520ed267ec455075d2b5616082c90576304a05ec0bd0ece0d2c56a4cfb87960a9a43ec05b085e21f21a1c05700b20cd21a0c341068626c250ec2dd143919d60dd86750b7533e62ba8573199f003c6674cf784ea33d61ab838099e70a042f581fe99e30b5c49e4cef85b6268a25fc7f30f6212fa676c6810d060ffa675c6af0d52095c11685f7010133a645c89390e1a268a523c495148d0a4e149876699cf17942e448a582122292672c2e30579338e06982bc99c30f7401c4cdf89ea13c446b4cdd9616173266dc6c51349336606e8359057d335e1a8830c99a3074417085eb19a133563bd8b47057d334e50286fa99a32ef4237471b8e36267a667c00d002220c2666c48302d609a40074ccb81b6136a394c93d0e52267a664c6b10d5208e40404cc787ba0f7c006803880ff04f403f4cc580220034007883e942b28540744cc38b92075c5224cc188e60f82645c571191532fe176817f01f932f624e8a84911f0bbc1bd837d04f604fc02d44478cf2223a1f8c44707e12e3e2f58b8e997719c42cf8a78997314d428e4cb78a56149c08e842f00b52b9e1968ae682bf16740af8592996b034c0b6440f808a103a10cc219001d32ce194832700b532c620e8756995f0d4415b4cad8d021a0c0064b5991e2175c4be47318e622d622e7c7310b9d001e3988006970f1cc45c346618e621982326c7310c992c763988b1c91031cc4440488b8e62222a43ec73110f9003e398800e801b1cc400640118e620042332c7310cc92afe3988abe93871cc44e14ae98e622ba2244c7310911295e3988a56942f1cc450b4a058e622812410c73110410116398804480831cc402049e18e62278202dc73100b519463988650995732a44c286c1130532a636286c31341172e39886eb001a004400780390b952a6e2738a9a994f08ec0d74b378e62004459b4ca593d626e464986bb0555328e2cb859b08ae02c203ac731002201d25dec731057617345de85c8994304e46284c9f993e1c6c38e8974993f25dc390899a95db05ac5764c9d84ce076264dc9a50e2a25e264cc7171275325e64b89a50dba25b264bc6d90dc625aa10fc6350c62098c10f40738e62003c006801100e524d649a871313292d4e5a989a0992b24543898924992706f42ec85bc97fb0bbc5fe4c9188f20e6421c4c8f8a9214aa646c01708660882645c731085e016c2a481170a5527ce2f889f29913036c15f4c87834e221a628c16118a132162ef85c8990704741884b8d8c022e32640c28115f931fe0bf859a90f3147428c815110f131f630086b295030adc15f82c1016a2a043664c7b84fe0e0a63cc16b0b3131de39886f716da2afa63ac7310d561aa413f8493157e281437d40d981b2019a639c7e914f531c60b3809c967b11c459e4c6f85ca31b60b4816b057131ae368838098d31cc42c4817d15d21aba633c1cd14b50246048810e98cb) (ReplayFast.packedGroup 6 0x368e15c8c510a592a5e6c78bed152d2eae5d588b786362d52276c8b709da24fa199c5a9066536864ff8a7a9b3f134c1dc8a70859706f41654d9d81a60ffa6cdc56d0a4d366606088aa97c3268c4cc899111f6253c48989610b3e0b3c27383c317c1365e3838d6697c32f843664d958d4e0e02402c00f001a20126c9c929134626644d2899111f6253c6ab8b1b050e0b6c5ec884514f9364637583ff057934862b68d208137026c01a433b867624a26c4c16902c214a269dc5711b1214a2656c683195a34ea675cceb0c6536260ac85989b0709ec1bf4bed886a2fb26b9c2710481086610c819a980700d401b8c029adf10d42b785269aa7255c3f888de98831684597424d9ae6257427288e4841f0c0417f824d041d303636f8d8295e304dc5784be19092205c6494aaf920229a448449a782823032441c7b30f7d2156146890e8cdb3104441884e866712641998a6316910fe6062803086670ccc24c83b514c6015c02c852d024e004c10f4097812e00d2199cd8909321bb41fc813b0ba6269c6c8856f0ada30d4557852d076634cc42a84070c0e343c3368ab30b3a0ccc0bf8be1108a35bc4698d5297c31ff424e895490ab041437685d3076a0ecc699885500ae101c2f88c510cde1bec2ce8333062a05fc5f08d6f924a30fc6b789a297c3225c6b986cd108a2f844c34d9187f206026c7c63104c618d2469c2c905ba234a5d6c00d1836003c5d68cce8f2f257c3cb88e682430484033466d8cda073415b82bf05ce34a26c6c7091219362e13a837a9b13340c1fcc49907f20ed453180570a4e14b45a48631195a21aa47ec915067e23f26c3c177172d36162b88d169b070c6c1804d3b801e34ea6c0c2190c65353e4af898f14d225321fcc13b0ba6353c24c89a70766101c2018601076a298c02b852d18a204140b283f90ada167437d833302fe0c541b982b9130e3604492890f1adf0d146b74d81912e2f844228d539ae61b325f0c7bd123a2776563890687f312644d383b3080e0ed4531852d00ae17a4687860107f2155c61a813b17c2261c6a98d6d110a22b4462892511ee25dc487898d12ba2acc162834513b935b6388896e9aa7314426b4be18932298c29683b500ae21ac009816518a2135c2be807117c1353e4c389831a371c1c4c24b87801e351255ac687132709e4357466f83ae0afa336c00d170e1bac15f435f924e0d1448842f9880e100c2c9413b8b5204ea0c2c1850cde19b44c44185931619c44c9413b86be360417c8d4b072a0e5c0c2813b08b60edc69985fd0bda1a2c55a80550d8215543918353002230a62b78484956b208402d85490e4110261428ab4830b16a40c2430984c2096c12042f9872e18d469789ad061214bc0b58d6c830b04ec0c282f90a8e060217cc1851a050b461648906830b36041cb835f02760b4441081850563085431a418585a20d7c09d8821065a15342a3845b076e18042f48409080e34cc6c08395072e005c6a5818506a62db40088483035a14bc1848d52830b1a446a78361002e00541ae8185004a0ac417c8c2885a304ec22d83b706be36041ca8d330c02101c298839d0ba6346c62784d316a60d4463f898305a236143838d8312bd36164b08d839ae635c26a9c2410d221a7424280109a373604699816b1a36354c0084d4b82d6352a6a7cd4f06c2059c0b584d89a9f0d742698577001e353a6c0c13b12eb16a424c493782ce0ffa396c2f707050d7e2d4835e8e2b1cb438a89750e2e24ba38ac7150e3224da396c97b133e1cb449e4d7f91f62d544744d7d8e261c3c49b4d7b8a92016a6bcc49d12bd35de4ae894b09c224944ca895d131a127453d859f050e2d926bac70712c223ec16d8d7093bf1c1c494899111d2253c05582dd13be28726b4c06f1ad135ce27a84e311b135c63f38a7a9adf25744878c2511c935b624180109ad7116c1db49799ad625e438c893a9ad71c34385892e9ad301c41b14d4b80de058c557852e86bf04ec5318d33093200546b48d4b0a5e1b040b58547104235ac008835f09062db40c04d6b8a8e09a412d86af0301352e09d845b076e12646998d6b02d635b46a580109adb354c2fe8d429ad704ec5318499002a14bc6b4c13902c6049a4efc28713bd354e12d82690d5e340a41fc9d11aa6149a402c831107e20744078d63100904ee2d4813a9acf265c488898f155223e255ac2c515693596383899712be263c4a68d63893a32ea6b0c68f1881357e2b68d169abb177c6814d5b889e0e5c1d74d59924a0a1c17f4d57929e13844b042b181f60ac40814d558ce21c126a9caaf072e01aa545c9971222257c4c788e70ce22be454587049aa30b244894d4f8aee004400688729a8f041451a4d2b92621c344c34d29813603825e1c70713050d9e4cb8671131d04ee53183671a5604ea182c49d154504ee1828a631a5204ec5e189a71a8e353a5e2c5ef1789353e4c38721130a15bc3848d4d801a00626a3c0111a6f15bc39044ed89da254a68ec839175a20c25e1c3051786298c69485fd07660044293856f193334944c24bc394c634a44d38d1b199e003460d8707166d269e53185268e4f20e45e18830860b0d9c531826906a6096c29683050df61c9a161c9a7121e0b0c49c49a78592269a393cd330d5e32621b3ca631a5234cc1b38d4d06be347469b8855080e351c29384831a9e)) (q (ReplayFast.packedGroup 6 0x116c1da80ef074e14bc2a3854d1042005409d83b1024e05641cb86070e3228146c143978b52298c01e845b076a03bc1d3852f002a15341d8812702b201b40378547104204ec20389ad137e1a741188396880f34cc3498b6d0e310ec62d4803d08b603bc1d38821065a151c1db8407076214c409d839d0ba6134c18584ef045a1c641bd82c11306261c3888d7112a50e9e1d3803d08b616a41db83b5002a101c6998a6301de313c297854912f10e9e01e845b0b520edc435860307560ed46998a63076203bc627852f0a92048c02d82b10d16121400883a70e4521ae01e845b0b520ed40778c4f0a92298c2978015076e101c699886b12f3049c0ac859a90d7340c4bc803d08b616a40778c4f0a92016c1db84071a6614c409d839d0ba618045a98cb318fe09fc126837b0582260c6ba886a92f300f422d85a901de0edc20383b109a5060e0c181da90db21b419d49598a9216345b8805a91df23bc4ab8959120606f464d49758a8e1b5247ac58f06fd21ae6b8895e907b09fc659837f06f605fc17b424184fe32cc12047db8bc217b41db40ef807a116c07783ab02761b542a385490b0a1c8c02d85a9076a1c9c1388c6a8dab1b0439043ab8be617f41db42f999660c3a077c03d0756151c077818084e7098c12f85d08307097c3ed40ef807a0eac2a3854d10420be41ca845b02761b544bc82730e321b140778407076d03be502837f06f6060c07784d68dab00f41d585471042116c09d8719140a09fc1bf8475167d0eae2d486c6872f0dfc38c42f992ea00f601e839705f21b0429383ab107a00f417c813b0e420e5c00a85a91a661c8c296886b11ea04cc36a859c92f315dc2bc80108e4f15bc2b88010875720f44bc8720874f0eac00b81ad0c120e9c3934979807a0e5c296811d169220f417c813b0ade15b400887230756261c39183ab1a66155c36480150d9e1b442ce85ad02fe0c5403e8a2912661c244af8d07187d24ce4ad890d0d1a238a2d6c30b04ae0dea1d5c5ad07561c9e659872700b524ae13c837e91eb2bc4435483d85f21b0441e472592f226944bd8725127920f617c85f3130e0be42f9883d193e261241ec2f90d8200f41cb85710ade00446c7856d05f2179c2fe85f30aae174c47a892b130e343c4798997129a263c41e895e92571624684855704f205fc357866b1a1e24ac35e893291b324d449f84f311b124d627084e511ad24ce4a1895512fa22ec46e492b925624be4a184f311b924ae687894312aa35244be48f58be634cc367859c91e71c3449842f9807a0e5c17c8526860f0a04170837885f300f41cb801505f20c1c2968b4918221bea443cd65132a26344a5895d0b3e20f63388304860f340c17c803d072e005409d852d169221ac60881331a2e0c1c5a94729893a2572183c56f06fe09e400842f9807a0e541cb852d169204740c382f90b5234cc37d832d0656016c1d383070e52268c4cd871712711ca66be8728860f20f42f58306907b1c642e98d0f107a182a38cc72b134624e438c89768e571cac3898711125d1cae4bd872b127920f62ab856f0ada004413b86af0cd620f44c6894b12ba0c161e184e1060920f641e89350e2624ac4968d6312650c1e18386870d5e09642e8483d929e26444b08b1b14f11816302894685f300f41cb81870a5a04745a480170276340c68b8b531a8a09e417c8ab508aa1624659837e85f320f468b856d002e155c17c83a7130e35944c142f99a0635145a9827905f204ec41fccb3061520f600b85ad0756016c5a98d4519661c9a418c0c118551f6e12c82408e9f0c9c393c2111ae51c56487833f127118164c489591a72100e24e8a68860f0044040847485f308441318d0b00b5061e5a48bed1b1e004201ec03d0d82061c2d48d42838f34fc4c341879a2a00f609d82f9007a071c1838a63030d0c1e09d82f9007a071c362818716a6113c65941c795a21bec0e389d10e4d071e56881c718322d2469a41c78a4a0c320c3c52d060e18d201ec2f90b5220c40e38403160e2d2401e86fb065a0cac1d98d330c0206c444380710906344201ec2f908062c1c296811d1692155c0e3899d1062061c2d4813b073a174c68b8b530ade15b4007821704f20c2c193805b08aa1abc3358b0b184e0784300898713061c1c44488b1131e257c4a689971976139c54a83c30952129c40c88170e661f6c424874f07e6287401e44038a4e113c67f41f391e619c447a41c785f220c42d4899d0276181c302868b0806340c37d832d0656369c38a8a631a7615bc296800f060e071c13581f3033520c617c883f160e30645a4883300d220c46a287130df60cac41e447588ea120c3574da78a4e14ac227811d00b530160918312933b16a44ce85e9076526762d482f902760ed41d98a63133a01642f88c191692149c0d88c05066615bc2418d030ba22b4c195871486670ccc0e9800e9b4b084c0cd483b8d1a20ea4c5c98b0e1226426d1c06900d6019c6b04d898426016a6aec21d0625301660288329a6b01a46a24d218bc23572443c00f0666221c12c86ae866734d400742f986661b0417c4a979b1203820ebc1d7056d0be62d48333076617f439083330b520ecc2f685fd080e0ed402b8a631a66126409d8da51a420be42ce817f1b46261c54b8d310aae34fc1af8a8a9b470b946d14da5866616a41d985fd0e45) (ReplayFast.packedGroup 6 0x33b44c9407b8e7e1f8c03d43f387720f041de84d309b62d0426e80b517be1cca0a7c9251a2e160414389a1063623dc4c688ad110a34c41db8513121e06f41a282c511261ec43da87b30f4a1ef440b886313da0a6c6ac82fd033e022410189bf0c6619ac65685bf0e0a051c1e183c1077a15a439c880881430f0c3eb87a70fd20a1c18d88c5115a221414d8b0f09c212741f880a518821da203ccbe716aa2392032c1591a6203bc32183b70c1a17d42fb86950ba6345c38887130e0e222445888c9131e249c47c894d050e0b6c27886cd108a212442187a50f7a205c4dc8a39123625d403c895f0786019433586ff0dfa19ec3198d4f098e021c10186b909520c0c2de814f005d01961e18a3914a606dc51b8ac90b7e1c042b385650b4206ec0328b45005d01e616d86cd108a1e9448d894d131e232445888890ada2f9c47388c3014219ac33d867d0c6201e421b8c0f028e136c665889e814300ec25e82db0d9a212c3bc884310ba212440b87d9119222c4444851301421c141f984450ed60f04232c46507e911160aa888687e7090c0dd8c1b0b7e03741dc8a0881430b6c3668849102e06dc42287a5118600ec48d884b0ef21f641a3834900f20f041f983f50b7211142d08b4f0eb21cdc3c280a100ee03b203cc03b05b61b34425877910921d1439f80650ec21f8c3d08783103601e403b83bd03de292c050802e92eb24441af89ca92b30c6c14382fc9257168c5d1489f9b0200d2123c1bb048d221e0a680ea90370b7c01d86cd10921f6403dc3f307ea111403d43ab83660ada1cbc5670e0903be2e981590bee17d468b80ef134623ec4a782db072e0eac42286cd09ee139c4748be712c10eae4d2892906360a1c3d28d9317ce35fa1cbc9a512520c6c4a789a30ba62d4c68b888717c215b41cb88e909ee277a077c81b01de26844cb88f9129a0b6c1d586cd09ee139c4738be712bd0eae4c78671129a212440b8a71152a0ee44af856d17ce136c26980b509ba0eaa443c531110e345c44f89a3125226944a78d93063613c45f389de913f34b40778889116223244c789a1124e265c47c894d050e19c42cf82db09e229f44228849108627fc3fe881710ba2c9c250849d14e219d40db873312be0f045a089b117ce1c140aa83aa81df1c1c4c6899511ee252c492867106360a1c44f8775102603bc54a83b912ba15b45f384d309b6239426e80b5007602ac16c80e8913f1e945ec8b55093a23945f3895c910f14c46968ab31036233444688b51322268c49489a5133223ec4a789131aa2167c18d84f114fa211442987a517b22f7437a8b0f094218f4597481b9566221c44b8d970e0e206c4c788f912220d7c44f4887956626344ca88f7121e24941628aa9037a0d14555415982b2340a43eccb319ad21ae15f82b705c62a5a119c32704660c2a0acc1590c8617dc2fa86590cae199408e8b53196621ac66b85570ba6345c2b6888717c121ae08e852b107b181c68b47158e2a268a3edc94d0786257a1adc35d06b6003a0acc6c502b2340a38cc52b0a4e0474215805a8a2304944e888bf061a14bc303814508a21552003c8bf000d13be303818288170c9c5698da4800f001c18641838b32102c2cb415982b20edc2d58183199e36141db85ab199e048c2778bbf0a560c3445f814510f913be1aa8b528307060c0ac83b70b5636145c3418382b217d42fb8719076e16ac396812309de14ac297842f1a2e2d4c3038355030513be1db85ab0e5a048c2978c0f0a222ac4277472d801a2cda38cc1590b560edc2fa85f71a2e2d4c383898f11f2253460d82db02460d540bb816d016a13c453e83ab1086035451c895f093a2a6a303c5451af5180e27e8c7e8a230edc2d58431024614bc60784d309b6035428845ab9a5e12122d4cc5d0355153660784da89df12142188123177e323c45f887c890b1a0c625443180220ffc5fa43b7886a1a0431841598bea17dc2e981590aae0edc4c88999134623ec2cf8d1716a615bc2b68571199e09e458d8991129e25841e184e714d229e43fb879f0cd61f6440b884b0d5e29bc366848703ce0fd2204c35119c9101e1a9892a876f0edc0ac85570bea174c44343d989c22a921dbcd5f02b10ec63388aa2874f10c4008421380b2314a0accd170bea17dc2e9815916a60e9c4f884930a560474109805a874f2d4c0ac8d090bea17dc17d85d31b360e5c20c8c0f09b6134c05a84dd076226444d188fb129e0e9c47443b187562214456898d11ee252c4d0899511ca19c42cf82d9007602ac07487750eee27fc41188170c4218a4077886f036e1bbc31f820d077a2c9c39b879a87571c1c4c788f9129a239c1d3c2db007628740558a14872f13f45b1422f84760cda0acc5f50bee174c2a2854900b62d4c0ac821396a6060c19c835117c2221c37e82130e0e225c4c7899711f22534488895f0b3e0a145d34213931a23dc4a5899512ba243c2cf83c30811060e13f8cb3107a0dfc5f18177117e0c2c6948213045e060c15f41598a8a152402d85f50bee05642698c0f024e16ac12041598a8a152402d827f196625642c684fd06a21cb2093c52f024a084c108803907b204ea077c98d14e2265201ec0ef024e00f422d87da82770044091852e824f03bc01e845b10d6151c2d483b70bd20602077c3a701de00f422d83ab12e903be2d48a63007a)))) (q (q (ReplayFast.packedGroup 6 0x272605582c713912cde28482f385e61b5a0cbcd8f032e18d2260c9850982071a50dc50905e21b5a260cb3709820b0469582e518b20bc450d8ab3123a241c4aa88dd1286030418d83e88983247459b82ad0dae142428280410b0234ac2c8897d06360a1c36f84dd10ee228c4608a5111ba250c4c388f10786176416c8b550fda1e8c29887bb098214ac3808d468b230a040ff8201032a329c0d78383047a16425a2cd3d158d2cfe5c4852a966f25bc4c386c90e1632aa59acb25166a1552592c45f16492cd60a2813f07052c9622b86b29623026407c4b0d8bb223c2156c0650d820ab2544c0db15112c1e5b284b2855b019436182ac95a3167c564cb25146d0ab64c282ad038d282650488e69587117c3344aab92c21fb44744aa1801e35324c9c00d13250ab615680650be625f2156c0650be6261c03285f3130a01942f98aa10e1a24c403285fd143617fc2f98943123a23c44aa849d055a2aac46e828717550ab62fe85f3128625541e185ff11e2241c5608345037a0ab446e48b7850e22da3fdcaab15810ab656180c1059a0ab43fd4ac18bfa17fc02382f102fe1424080859b17ca059c6ca4aab85ca17f42ff804702fe142408081030b2e033c2a48024954301942f98c9e81bf005406f43ab87562a8250dc4fb1436134c6078a80928f251c338894e954b34644c34235846a08ec1bf47e789c61f9c5db4a97892615144f84a818a4e32842974a7981820b3415547df964e1f7a537c0c5014a2e42535cb1112b9298e23e843a94b7181c6458526942b05740b3810094132e4c4af49df88a214ba4acc6df12b126fe57483b6881f1ba4207499d89c6257a4c9c00f00221f1a4bcc94312fa100c4aa497582fa166248dc2ed0701061e21b818691df034401a406580ca060c4c348d5850e24a20c1c18300ca260438789828ea71d4c3e6489f862a1bea44ec2dd11a9221e10a8c1c9077097c0cc81de903b049403548078dca22722a1c053100e150a40dc2c914d520562a2848f0b2520264ad870912bd060e0328183130d0a4e53282930e5d060e0328183130520161a487048c1705ac586458799060474277c2610619103e143876687eb09e43418c68855b1ee415641838e2201944b788150306155c40d80650ba615b42b7857112360fd427783150656281437c8493007a1184215881d081e182c40282810d221abc5858a5b1566161c0bf83730082234c0fb819d15821b322c3c28116ee0e04176850e881f15b4249803d08c210ac43885710ade155c300840f16ee141c40e8493007a118421580650ba6161c357889f07022c2c4048955093a2a022c3c31504f20da41b8800d001e202c6628d911075103e2c3817f081d207626e824d02fe2dda277c81b102a246c1fa81830ada01942e986fb0d461a8450b817d0b3a0e0c1bf84dd05821b34421885d09de202430587d30a1d2026300850705ed13be19c85710ade155c1a88357186a1c9c622800d001e1c14338881c87eb0fd43228cd283070194388896f102a206c032891b0a56149c49088871a1e060c4048c0f0df60cac502833118a2124c26d89f083072484443852b0ba6180424a818309de164c0bf81770cb6137427c86fb1a520cac1ba837306d630d435782b90cd62acc44b86cd108a21243fe8817093a23ba490c65d065e1bea48dc0650e271c4c49848098d42202450b488787ea191402d88870df5227e249803d08c21abc34884270d25221e09b852a906b004441a484799660d4c1bf481b80ca1c4440a854712dd20560328d1a83930b840e48865180512a665984a887eb124c1fa47af897612cc05687ae9013181c2cc81330a551f8e1db87d7801e1a0c6c047d385da1ed60bf83828f0710dc42345b98a2231c40064569823a14ba2a6c67b078e16e203ac00d00e912a6186830b023a12a21fac647007a0fd2277c05b02fa13ba254c21500b50fd6323842f0a8a11821f9c17f148d0a9619586fa83c7125427c859282b3124c02d414f923e19c449040658d8a019468140ef819e00d2050c5a10b7101e627383c3054a2b22032c15900ca269449486df0bea253c2fb88fb1346264445a888d119a174c68b828706360b6c03c84f10d9a21144ff87a505362c3c6bf80a517ce2c6c3fe880d188101e647d82db12520c6c143894f132222d444688cd008e244c0de84f10d9a2114424884313fe1e9440b89b9156e27b414d8b0f1afe30ac449819f013e02d419d817f01f613f44b08b1b14de2e8c406875880cb056469880ef0c8617d42fb80470ba601944c689a111ee252c492831b1a2e0a1c5a9814f07e601e44ae83c309c20fd43d387f5102a028416c88e502fe078c37e8b5083c70b041e18ac90b7e02d40f18b3501f10fd64928287076e1efc4318d5905fa041410186330cd61a6c34187050e5a155c1ac817702da166c069850e80f32494143894b11ee15b45f3807911ca1e8c3d5803b05b213cc3dd87791ab202ac08280e90a5e02d42a643f3924a268418d88f70c860edc19c87010dfe0fcc4ae84e107ea0b0416c88e502fe0e041be827904fe0cd439681370ae232d21fac3c3050e0c6c46288ad110a294c3f287a30fa60a6c58780a5197a0fc462043f386720a1c47b88c5115a221432183b70ada2f9c03c88e50f521eac01d82d90fb2205c3bc81b707e616fc0d984f307ea121c66c82bf0e5a) (q (ReplayFast.packedGroup 6 0x88422882f8904b035c1758825128109de13b81cd03fd13be277831093171acc354825d0101256e06e83fe926b134c26a8c0f12690b2e4988907059623c24a4c52f18aa14aa49acb890a5d24b611d81b09233134c6078526866f08fc19b4453847e114a412ca2305751dc636086c3130919a624e8a3a88a719a456184528ea722fc11040a1878a0282015c02b0ea600fa2b4c2850ed1153621b813a87f310d42b489be8487363448841e5818e0fe20c1c50917c9032636f86e51349014602880cf131a249448c85710ade1cb44d18183125a03242cf8983132a1b1468181c384f2190c34186aa8193268c3728183050e25744c68a6b104a215c60189a30ae215bc39685571342340c18d849d100e1fcc201894b050e1b943b387a310c2204c12188ad118a221413c8495145a1acc33586830c721c144ca86f50c460d141a4853f0a82081c105875d0eb2229c3c98771078e153406485c1053e07940e1492d819e260c3628b529233033c60641c78dda32aa067c051101e071c06789158d862472067c56f0ae2155c1d586c1122a263c18d898b188a255c2ab80cf04f2237c346890905ca1b0c1ab8d0f07ea0e0248ac6c10d7620cc48c8915019e1b0c020898512aa250c46e831b08061fcc3d28b55125a23c248cc33d122b1b0c6a048ed85de2b321d5c6c110661b0c4798984838f071c361897c85e717fc17941c780a2203c2b785710aae071c49489150d8201cc69189191a6224d448b83c309c232f455982e506ae0ae415b80b5039a0eac2ec88ec926b249c19e8d26922b24a436085f9922a1c3449341c78d82071a2f9c505172d071e028880f038e32aa19ec0cf0bfa296a0e3c5710ade155c19e82870dbe17cc4ad849d0eda1e7c20181c7150a25220e3c6df050e0c6c28289350bf2071a49aca1b126a1b5a542c709129d24d617782e512661c2454245f38dbe0cf414380cf152e17cc2fe893512a92a5e36f828714b624d43618954926b127449a876d0f3e1b0c4bc4a85963628446bf4a5b8a0a12545fe8a41808a0f92067ca1b02fe0bc428484050bfe011c5f281030202033c1ff802504f20d5c4d3492d8bfe1646177859117f90cf619e8961125a1c344af433d893a1c8c520893b134a2614372833d100e1fcc43084030e0a25343358367092a2fd2520c833137b1c34361893090671b0c4c3482b8bfa1254520480f8d821b0c64c47e385de0a0457e857d02d62b72041c6b101061aaa202c2f10a162f221e5cb9311d10ab647487f11225046e0068011001e203a046c4a7078a2a12028c2ad098226346088c270796260c3628d031306167c36289a1132a168c2d086b512ba127449288ad118a221432189a300a21e8c3d5874702360fcc4a584e1011a203408289bd0a55046e3dd831b12ba23945c985310a5604145fd808d158e28d44a5890f0672125415c859906ee1aca028c9951306190c49286c513420c6c143895d093a22b44628885080a0fcc4a58a97078613845e98051184214ac1d781050b6a0674594829f014a1cdc04687e5101a1d64111805b14b6046c3f18832811b1eec51c8a350e02100a028c4e1132a260c32183b70d2a144c36289a106360a1c24e88ad118a221429886070dea088c13f86ab0d061cb4065890f00a21f9440689bc80a31eec51c8ac7098a023439b882b183601443204bd389c2127442b88510fd21fd43dd880d080626f4625440591ca02ac5aa829b053e23dc160819d050216d410086b3080a01024dec5310c0e12d4593822313790f2e26089830d8a13044d08d0309822494143895d093a1b7c3fe87f30d7e1f0c3b387a30fca0c6c4c18c27182226341568bd30c86268c1e58c4711ca0fcc4a5840318971c0429581051469311e0558b5b188330ec14f43cb9346190c1db8925050e12743fe87f30ebe205c3b387e5118a22142988607172609fc47286ab07e619ac341894b0e5a0f0c27083bf028e170453d8b2701960e7c1e5890e97a7304461384c1124a0a1c4ae849d0dbe1ff43f98769104a1afc3e187670f461f944c1898d115a23144428995134619c46208bd311ca05fc1f985970b32252c54b84dd091a0f0c20183bf098a1c042b38a3512b20414046820b041214a43b2843b070a1cda5e9c31b0dbe0a1c0558b9316aa0a7c377853f0a82188c112820b17a531066088c270982257415685310a92181c5c9866504fe239457d86ab02fe0fcc3498d7704d20e741bf823b0b6930fe413875e984f309c2608c02984f13045a94c1d875a016a60dc77f0f362ce41074c198d8a345a608c4c1181b345c601c6c513052a2e05684b48db31b6454540798baa01e25fac64319d52b561ff8ad493930a144e44a8980262a225f1c49f17c52fb615480c7018a33ea45ec6e7117916e609285b887e313841f84ad58dd62b52560cac1143516b61a985ac975b138c6b8462d80222eb2315c62d0c552f9e0de8ca4848301641204a7d89e229f233ac59f0ce9287627b8a1c97c71b7465c440389c2100a5f0c65d16d92f7e1438c0c946b1b7c51a4bbf85c233da258c4fd09612eae24a8c5696870b6c5a1486d85f621b25d3c0711919173e11f85ce973f0bb45cf43b78c860eda5d1cd531211130636084c097231acc57d8282970f0a6c20787a289831b0c26044238416108a5b2c3b9188d2d8e3cb84490a85256e4ad870912c1) (ReplayFast.packedGroup 6 0x1a2410d8637145e10dc01c423d8ae21c9c00680368167097412c85c88107097c13185c8800f020c01380070b0e179c342848d024e1ac43548239016508de4b0891315f223a2117c3df18c504ee50d8505082a23b402240e387962582059c6070a4d001e04180270166179c1178007002e297400781231291001e0138083016608bc2f380e3006e130438c8545000e32cc13f823d00220d544e28ace800f020c01380b30bce08bc07180370e32001c11e813b073208da11ec5e700da0844109830a846f001c01380b30bce020c11780e3067a1b0428985c703ea173434381230d86160411e830c800f009c05985e7010608bc07184c1006e1c6419e86c10b02144c11b85cf0d561a1c008813b0d86048c1cc80070b9a08f619c835d03b20c7c18e422f8cfe2b3410bc2150c9218ca059c23d002e020c36080b3004e1b0c4a48123001e0ccc10b85ef0da206c411d85ad0e45085e00b89490246003c0e9821706661b0c36083ab0426090c12e830b045e08ec50d81b105de07fc36b8401008108be00b86090876149c2978549024608ba11ec0830d8202cc013823d0bc2198c2f780e3035a368c205871900b21d3c1938d61024621f4184433d99c2318a184c0e31b4617bc2f081ad0d82198c297852b0732181c19e821106120c3a11ec0b301061b0401383ab01c600e426083990a8a181c09d806d04261b0c331840b0e9e32cc44781ac8167020c01380b3067e17b43608485159a1b3c651815d001e0ccc11e8bb2867f009c36080b3067e121656183a6867f084c1aa87228167009c19f85ed0bc2020c360848b159a02c405984a9090a1a244c944a993a2221c00685cf176512164278437109902ce56680550d8201b42a68bcb00ce16e40ae80b30a12166a19fc0830d82009c2458acd067e2f2c1aa840a867f084c288833f006e193c21b80110d122132071c125090a2742041c0270daa179c04185550026005c52e84a900de1a1451e80cf148a171c0e581d503323304023836101c61ac41b7836d06d21b5c1888b110a1917162e286ac8c13015c5814555804e1b542f384a90d0a049c2e3852f07b62072254c6d50d82020c01385e704260d54392448593be29ca109c1f5144627842e440838daa1b0428880270bce020c34280cf024e171c1ed847300d62b4c3928cb30d52117c2934083804e179c24285550d82144401385e7095200dc2608213137e07d400883d104f21a1c0414485804e179c242855594ba003c0918006890b1b0428880270bce12a401b84c1090a0e6409d852f0d0e04742e4855504b2117c22b86ac806f00dc01c85cc8983149c295812303ea0e6401c44a98a220cfc33f8ae9109e04743d644858d82084c01385e70b9a171c3438b0b0442048c582830e88f334144af8d07122110c6008800f14b508be117833287f30a14483433f8a222b0c5d98011001e00e419f43ab8b9a171c133868e874f222c344800e867f3374336433d8d1e2f12121c5c903a6066460285ca83eb173458585c680eb17bc1f089e700e9049e23e84790b8d033e2e484810b9902666ad863480eb0f8401b85cc804f203c3648027019e15b426040278d861b0440780750ada13ec63184d501320eac0938c4918b220541ff8353004d049e2b684d50132246460785450c0e32cc093830b06a20d4c49a843102fe11cc2cd40998246059c00340758d82203c1d5809900ea155c2b7857103ea141419e82430c5a0e9c1e686d10b5a0c5465985450b3a05fc19f41f58d8607d41a9899283eb1b0c36081f50b22264c24287fa83eb261412189870c5a182440488e30d1a0c541858add04361fea03ac3ab101e1b0c360807518b2350a013ccb3000e1444254830b024604743458663004d01d61d580990d861b0440781f5008e161c56087fb07f22b3432484a90b560d5403a47fb961a34244c38d1917a512a624584a88b0f1b0c3608d4283eb203c1d586c10d8616446a14099901e0d441728a29056e07d404c856f0ae2364204cc2e506a2203c2c3809902fe141c40a8cb306f907d612f825906260e040bf8bfa81330b941a8880f0d86001c2c38099143605fc28487fb03ea040a2ffc9471289161e0038bfb05710c7e2ff8b36863b0c74479831e891701642a28cb688171b0439143cd8a0a23b450d8a40874f123c2c48cb304e2161c02d4027804e016c205874f1a3a0e9c316433f9652202434688e311cd0cde33383370615096e596825b06c10c862cf8622863f258449e891311d20c844e4431d92be22244d288c912762444473833f15f2139418f831d0f6227fc5b18a08867f24ec19f8bc8874f122c1e683a718512f5e24e8bd6979715c456140759016331408d8c45182601d406084e501560b1c01d8285037a2f2a586cb0d12852f4e687894312aa12744aa897d120e0a145644ac1958215c40c145918bfe164459b8040961b2c344be47198c0e1c625e4c95f1392239a12dc25b0d612ca64b089130d1a23a2138c271108d182650d82f102fe14245f281f58c1207d41c04add85de362a0c1c2f102fe060a326c2150c9a18d2114c2850451238e38488e2959b181c65b42438486244a561c54d024614446ae80668a9b01b4037854c952f02ac14f4a8584ce18da3abc877114623043ab4a5b807200d426d4a3b92220a1448888e7145b0b1c54849bf80de01b409180670276))) (q (q (ReplayFast.packedGroup 6 0xf5443a40498a0e010c024467d818227345438bf089bf2aa44ec8244898f185428c448585da28321ffc7990e66043410743d9893e157c1ec43b18abe0ec2165c7b305950aae01d807a801f06f4680400d801a004400782ab10721b143e342ab8da2333a123c6430c65091616781bd186d046e35d828905161cdc01787650cfa16ea03cc351057d00e637388368063210c4dc81bd059e212440b85d70b761aec15582a702a616842df81b714721d1403c80c1018a00c43978245048d008e1ce8c0a80331a2c3968019106a1c446674019803233141ff811b0d161cb401c8c450baa131c242828109be0044007800d00461bac4c985f703fe0b0436688450f4a1a3a2d9ca1d015627f201cc4c7090a003c008800d00721bac2f585cc898f1b5466743ff8d161cb40078011001a00e401183ff09f2136467c8bc10093125430084148033333c345872d09be0044007800d00461bac2d9811b0d6a311400c85d507860a0402481ff05820b8417686cd1826202c42488430182205c4dc8a3910362b2c38184c6809316cc08d868b0e5a1ad462285d509be01940248c230f3e212c56a86cc8d6b1a2c396800f0022003401c86eb0b9a17ac5e045b3801e0044006803900461bac00c8281092a18040fd84110d6616cc35a40198022003c00680190dab1a2c387872c8da31a2c383872c8d6b11741da468f8022003c00680230dd607fc0fd82c105c20bb40ce8c1310160a14548468d88ba01644c5468b8d86264a344c5050d19137e34484dd001e0044006803900460ffc3458cc509be138427288350236202c34680190d6a04040bf868f18851ad6344800f002200343458cc509ca202c1788c43004600e426e84df106a138408d868d00321a3e38b8cce8d1b17f45cc468b80221374006800f10e51a2639684dd001e004400684e310e63312253c4a70b4a1ff2337c0b509a911560a2855281a3115422d8598806b035406881ad006919b6268816903e90ece64e85cc819f205c6cf403793520f740e885e5019e0ecc6448037158a321c4ad466390c61c12327c481082918b628288ec8c4f082417e4625872a2eba19dc33b10da23f2304cbd5130902ce0598a4c8bc315d45e645cb97aa171661e80ec8b871b8437189668b73244c4c881bd1855161e0ce82a087830ef41e089b28afb169432045558b4e1ff22a6c3990a4b049c21d450d963e2a12248ca2713520d644f0445387a20ea420841af80860bb4286828119e62e7c3758173035e08ec1c141af80860a041768cf3173e072c0d7817300b6114c1c18167028203e20d7c05700b212440d783ad0cca1714208440b85da010c20581fe8a23127c24e89508a1b073c13a81fe898311dc241859a8953127c4b6442b89aa03542154497867205fc48d448b8c92217c355448580222a8223cc63d0c7e1d62229c17312350f861cc83e08863177c2e3442b801a10c20ecc19903b1102e5cf819503bd1006164890c87f71d642d28b6087571d643aa87370756031412743cb8e5e1cdc3aa877f040e0c5c08883008767074467343ab8ec21cbc0628c08874f06a402d41e5893a211442187fd1472168c5a881e516d50d761bd8381196608fc09e8334847b08f44be42f584fe1aaa165c2cb123907f602183e4834b06940fd81fd04f60bd219ec95f11ce244416e8830866f06a40fc433385da2c020e9c1d30c4d0c761cc8870861301142084273858a243a046c5a10119090e13d8af2847b17544a141d38d6a1892041cb8909b500f6540843b1292015c6284007800e020c2b88027007a179c19b85790fc605ac091806d18de074c33f8d5d178d074e0138337007a020c03680070ae215e4091816b0bce1f8c63781d3067e1b042ab822d15da0c4c18a81990b9a0f842028b2908f21c2c4a989050d1a236a116c06d04b9074e2f3801703b2172433f825c8107009c003803d0bce0cfc04181ad94ba003a041c337004e00f42f38007067e07d4041857d0d860f74109830906ba1f1a041c33f0106003c11e40838d0e09e452684590b12211a03ac22d044100f6003803d0d8215c4390403d800e00f43608721004e1b042b780750bc20cf44c940758ade084c0fa83a70ade090c11e403d8d82009c03a85e10bde0cdc003803d0da234dc6b08333125a16b201ec721004e01d42f785e1035a198c2f68337000e15b42b78d6106a61d3c01e8da307c209cc517403d8c0e0cdc01380070ade358403a85e10cc600f400a80830b860e6419b8027000e15bc6b083530ada01d42f085ed0bde011c2ab886b0da2060c4c085ad130a0c543848b2881070d4c139839b0a4a10ac17c4075804e001c19f82131ac2020c51780b303ea0cdc18e80170666074c189830b0d8614842928cb30cc624b417781ff07f601d41d9856d092e118218ec027000e0cfc1098d61010628bc0fa831d19c20c2c0138083145e001c19b8a1b00fa155c18a86c30cde2ca4499870913090cde00380270816179c360833f066e29741d5800e866f009c003840b0bce0cfc36083370cfe2ae41d582130486172a19bc027000e102c19b86c1075715c439243378bce0cfc3608213066e00dc006835d810628ba19bc5e7067e084c0088687010602cc36183370d550cfe23f84830b8d0cf65d98689043618dc292845309dd0c762be8ce103e90c262be8cc703e909763a983128487) (ReplayFast.packedGroup 6 0x1c82267c57305e715d4006408b930e25e404588f285a715e42bb800c83231aac57d86928117349443386390116179c2678554811725fc36d88671a1e022c46e802712c621c429a80ab03220fe43b387e517aa12e426e892f073a2ff424a80451741064643382e5032230042c88b0c83231bb401389630a6a21c404588dd12fa343c2c0886705ca30044a1892f130e2a941ec8a5117fa0b4c47880ab102200ec25a89150fde28a43bd8b4681ff00ec2e2408b8d92219c04580ff05e6264a07fcd2b154a261c175802712c6022c4be8d0f10ce2ff42028b0d128603fc1ec895481ff022c43380d701fe0c7c268408b92fa343c4bf863d0c7e1b6c46088a309ba1424281850b12de14f44aa80271286156c24e83c312c6156427686690fe61fdc04589ff0ff2205c55e8519109e18440c885c09327261c4be89071306009c4388d0f11e225fc36d88671a3223cc2028b0d151e204c4c2c3f90ff9156e2ad898692e71e9436d831b050e129c4e0829a8aab1a1c5f78554899f133c4338639143623744c289430c5a3164600849512e61acc48a837115d9261643380ab12aa1bb41f3859105a623c401d8973122a001c4c38963109a14d4272874b016a241c1728a2892e71bb4169895506360a1c37787ec899f219c376863912f626141ef83dd07ae15540bb899301aa059c26788dd0b36165c249897313061b5c160892f007a02ac4b1855308aa226c42f89149327261c2f08bc2930b18e4433897b18c625e24bdc5730aea1556343800d04f21aaa22bc28f0aa90a0e22b8282806b0f741ef803492f3260c4b9c707130d259e2838b9689db13b4288876d0f3e1562169c8f105a6259c68f8639058a0b6c483898312e6179c06586870d5231842e38473001925ce4b382d31a3e23c416d8983058a241c2028943008e1b54586802712c614444bf895512fa13841e183b1130d15662ac89788dab1d3458e86d492e30d5c1ac800c85a723c4169893092cf237416c88f092b709fc02d495392a605840094953813605840944951977a0ada4a3c5e500c919ee33d89f8928b19fc5be848b163d25062f58ba480331be400c493582fe1212495c3d71255249e3838895912a249a499c49501661a1c5224923912a249c49489150e0e249244ac6c5123911be0e8846f05c22ef2404c2e50dad1e4e51c8b508cbb059c0704195832a06aa2fcc7e509690cbe0bf82e3070101ce0648c35125217e432e8929112a151c6b786fb140a0cbc21788091b1e01ca32ec6c1124a19143c989228af70b841bd4019850212543008a190d66191432a865d142e295c4ba817d0906182c1bf82690031134617584d10a06035c4a0802709ae284c23f816b0af512462f2849108dd1e4e38789288bf317e43608c948c4f1e4c0e2434182a2055c6ac428d851a1cdc39987650682189a495c4f90e9d219627e8a128b8b171425a43cb8dd20f2a427c01d10c9079627181e4898712f426145b389ea16ca1d8c59f07611896370884e89bf005c312422d850a29ba092c5d709bd046608f822c80cf046403341138226019a08fc11f00cd036e06d8066815f02bc0334085824a019a012c08500cd005600a8024825300540944013802604a2070c01301c115862b080c716d504f609e81330f31246e29a874a90d3086c13544c397462abc2618a690182235a404c607101103260648869124d192e325864312331b0c68148fd9aba33344f448f989f228fa476ca7f0d9908e622f837d06f604fc11c805a91c70a7425b8387118d11b61678849108600c440b89b914722f9c64980c70d721aec495846d04a61d9207fc047151203fa432c51b0a3204bc1c489ba904b1b0c4c044d185d6140c50989ab104a219426848258a0626ac1ef8a1302d62092268cce109a22b1246dc16b0425223e5018b928bdf17bc36b488b92e225cc4bd403d800e1b4c01e84d4910f0f742e34265862a0c3a0eec26503b9220e20f8cb080fb0ae415b807d0026076a43ac54f140921ce55d800c90e3127c4b1486d90161aba435c06f00da1a4a04ec09d00cd217e09c830c909f0d146aa484d96f2258a165c2cb12f9096613382590d5508ce22f85cf046520de41b8abe907323ec3838835906a23e241bc32f18f520d636288f0906309e467a481d82fe141c2ce45bd8b461ff40c885bc87670ecc2e347c186061f0428e43f787ee33f23e0c7cb0f8120560b4800c901f0b9c671480b8d021a0c006480999162d223fdc28d173a224a3f1c16b001908ce18682330272016a3e3c32b06151ece1428a2c89cb139452a8b128147127c2798bd50966203405480a317b51e6610e831086d716844eb407f86d601fa3a9c3dd0e9f134c2b984d70cda134a3a1ccdf11ca13cc4a5472d97aa14d43a1472782d22f92392c35500191c8e38789808e2f05ac558406b82ee31e41be40698bd60a040fc406780ce01ac034800c8c8f19fc32386ad089a18c2381c88305f9116632384930d51073e3818d030cfe17ac2e487031a062d4c68b867f0bd62e94574864905021164358848d039e003438b85c68e4332cc1aa837e8e2f1c5c4f28b1f19660d544ea471799163242381c6c5130d1bae0bf850706651b5628180d709ae293c26a46d19636258407189c705591ad629a896c8d1f14d44b446878d0e1a14006468b8b32165c24a850e872f2d041cb89b087ab)) (q (ReplayFast.packedGroup 6 0x1bb414382fb11ca02ac5aa8871053623dc48782c1050208040fc86b30082074431c85f30dea0ad434788f900a10a7e09a87a506360a1c556829f0cce1b543958891026a0a1c36f831b0f4a2ab414f809f0cce1b544d188ad0dda345c674801d05820e343fc885313fe05fc25788f7109a0b1448784b11062034c4ae800d08c612743fe817b082e17d42ef89690d1e252c4c685050abe146437a84e10b42168c22187df084905ee36f895d093a1ff424688ad10a627fc412827f0b5e252c270880d02f627c429886070dea25a431c83010d521a044ca417b891a15bc241868f02f516be24683f3103a120c298817b82f61aa2257c6ed026a345c674817f11220a1c36f831b0f4a2ab414f809f0cce1b5400e82c1071a1ef414085f7090a209419c8959146a04bc0448193001a288c13481f90b5e1aaa113c01d0a7e12bc32c87588327080c0bf8485115a214c4ff814702d6059c1f98cbf1296137427e895d093a1ff44068193044e1cdc2d084a7131a2654123c67f048d089e3bf87590222089c45cc5350de9224609a831b0f4a2ab433386d51305213607c80fd0a0e011a412c17f0d621ed2395c0ab11c91c6e1408971070217cc0bb850b001a010413b46d58dda345c67482c105b60b7438388391aa223a414086c98d1205fc3da89710d6217dc4c346b1891a2bec3588afd0b9e2fe2346c2db10720b2448288ff126a234a344c281065d19be40586328ccf04d438d4663826a1bb434a8d028cb32d5c3fe43018dbe169c31f83008be70dec1a1835c8a0b25a4282895c8bdb22b444289b28b7317dc5d24505931a12945ec43018f7a283c30b88a5060104d609a8832867f0cfc46d4135826a0ba638586c312dd04d64de8135004e1e942dc86c305d2179c69f42e98d860c6c1438a1b0dae23742828871152e2d540208907033a0ba447845b986360a1c16082f1053602ac36188dc826b04d4286c6c312c504d638687090e16209418d82870d8625bc49887a513fe04d448382e51802250c2c888f1008e2d5446e85090daa2dd44aa809f09c22f5209ac22911ba0bc4202831f008e23c45c282c502690e36281838d1189140e030805f00ba013c025804d0d861d5a1c6c70711990e2e1c5838c8897112c22486f4893709e40bf87b50702173c348445f80b201542a9427d8d861b146818c190c0e140c4d1849b0d8a269422f865904fa22e457d86b305c225c42c783808a071b1468b86c50a92140c3328d028a07181c24d86c5134a117c281892911aa0c6c6748d0304fe2bec4b888fb134626946748d0304fe0cbc35988e91afe125427a87a5129e211454145038c0e126c362845f134a1c6c674827f06a20c9c5b9449b8d8a348424d445f87f6126c22f8cda893720cc0324499846a16d222fc6ed12320fec36189a30dda264422f8531119a126468b860704fe196457d86b30d5612542c1858b0cd6253c27885d50d9a21144ff850311f606a42da839d093629ec26989608a07210c4dc89911226223445a80310b7219bc4b0449987f6009c67443fb87f61b0c4d1872b07f61b0c2a38b5287f7126448986c50d86340c36189a30d8a2694142845f0a62105c286860707f609fc32c86b311f61aac28185550b1606a426885b5125200a418d8753155514363618c188933244c142850d106623ec4d186c50932105c68b83fb934a117c298888d116a2334303822304fe196435586b30aaa19fc268849513323424494894f063613c453e884513fe214c3d28b270dea27b458783fb0c7a26d2286c6c30d8a269438d86c30bca0bb40e782811a2e181c0bf81a90cb20e042da8d4b0a19117e36286c3134633c422a84df05020b044a38d5105ba23a4065845f166a14361408607066e2e9457d8b0a89bf1b0c24cc6c51a05117e36189a30d8a117c30386591a05117e3648d1688ab20cc67788fa882f177c03243fb93fe12cc3fe844b07f50ed62f5806486771e3c0d142eb8e7a1d643c08737071221e20ebc1d71b3a0ae2165c23b0282016a12dc84d11ba241c5eb89548433325c00380c88363123c1d6841682f718e437a415f82ee1c8207bc5ed0a0a03c424a84050d8604ec022893307a2105c24c8d8681e7141420b8415072a26a2078c5fd092a03cc34680f302be14142fe86d7092a03c42f9859301ee05d40bd88910d1200341ca882b0cca0ed2078c0f30a0a17f436b815f05d6125436086c30932137c1ca80270d12325c22a80f101ee135c2cd82cb00e2130466440f382be14142fe86d7092a1b045d58ba101ee16742cd847f0d860cec07980b31992003433f85710aa60154333898a81e717f424a85050dae057c5d080f70b3a0cec3618bab0b3611fc07880f305d61b040138c97192211542a980550272262c0d8866705960f3c2ba809d001a096c6ae850d04310b2e2ab857f00da2bb466489870cd60b2a19dc05908be262a165c33b0596198a0afc4950bfa14140228689082e0e540af89a98d860ed24c9c709104925e65a88da10fe524de3f28a3917e1237e5fd8cd691832a1c4e64871863608a2433c86709de14ac296847b0019219e09189d2909f15cc00646db8bae00e454f469f862a0c6c18589148c9f09a449b455b8156237a051c5350145156632786928a7b15d4536415f80ae124c22d815e8a170a04281c49518f913b61428a11045113460bb869f0926) (ReplayFast.packedGroup 6 0x1d6a18fc04b0eb9014e02580528613012c3ac430180961cd2179c04b0ea900be025802e858b05ec02588ce81e30c7c20280f085770f0c2708668856b176451b429f946623c213ec5070611095e15d865d056d08d642a8924844f180420641a182fe14040d08b96843f05cc06a80fc841f1f9c4af4201802e087a0d5c7111225068624a8c7f0936133a0c9c17f12cd062e1eb84f9082905ee0bd88ad0d86228a0bdc8a302f61b14458417b8e0e22d2088c4e309e224fa083c21d042a047c08a842d00b503d63008ba481272c9c062893680cf123457e859280c30a0403040198032142a030c2ed1719017e033805a80bb17dc515404f815613cc525404d846a06aa025c503118a024c0268061009e017c025805d0d8a1d5a04ccaf112a5020633f86450c6618c435586a90916095c238844d01020034502805b0df604e44e789448127233438388c880c705dc2c7886c80a31e94028806308aa2c3c04987a506360a1c0288063026a268c47d829f033e2adc3768d170cc6267c45a801f071a1fe442989ff0dbe026407a875909561ff445c8301105d03d6289844b0a721bd422184a91afe1464259855709e20fcc4a7409981261e9418d828700a2018c09a89870dda345c331899f053e067442986df12da105c04c80f50a7e1bd207ac43f04fa18e431e85b51332070c1db8187001a0ebc2b883f31afd026602887a5026a268c03188fb0cc60c6c143845505360a7c55b88b5071a214c36f80990dea007c3ae882d0eaa067c53280a50ffa15f44634099853e007c3d2813500a2268c03188fb156e0e3439e87810eba1e743aa89870cc6267c4b6841701261bb468b831b050e115414d819f116a1ef436f8a65014a1ff446382270b42266410789910c9604440a38554812704d46744063826a024c0318ce8812704d468640638cc601444cf8281026a268c03182c105ba354436488e880c701443d2831b050e0a6c049866300a2267c4c385f706360a7c0ce87a5050e0a6c04c894f013e0a0403181e1003e0e343de89ff02fe0bb449a882503f20ce4511895902ce062c11280fd0346137427e878f163620343ae4099850218045cf8093815623a2031c66300a2267c09a87bd0f4a1b7c18d86ed050e33a468b828100c60a6c461812f11d2125c17f40638cc601444cf813519d20a043768d1713461ef416082dd1aa223a4344833912e228d44128109076a25b2028c13519d20a7c00f819d0cc604d41c687bd10a627fc36f831b0dda0a1c17d80510e0e266c68b817f00c623dc14082ed090a1ed419c834312b228d40c582250132260c0d185f70f161e3c5cf81070eba112c07a80930a7e12e207ac17f090a0a0417685f703f22094511816b028e1df410087b50dda064c088814101ea144c2a98596820f22b409581070cca1cbc2da8385075d043627e872881330a7c3de81350cc6266c0bf88f7090a0ce44ac8a35033a007c1c686df06360a1c4c18089025e027c0bf848505da0a042fb8193104a288c0fc40638dda04d468b86630e0e22b4028829f003e0e343fc87bd0f4a214c4ff86df06360a1c0d0819f021a0b04171829b121e2b1c1a2812f011225640bd894b0132137427e895d093a203439e875d0eaa231c3c0879d12e60e2c5b482b500c614d4088409983c20c6c42987f9071a04d4331829f003e014438386ed1a2e06843d28287021a0b0414d809f0f7a0b8c4878ac7025e0d144ac817b008e252c10180891336260c0bf89ff0dbe03ec16289950c8602644b4868f0dea0bcc41740999306266c32184af0c66026440542f3893e2034270895d01aa19ba162c19f034222b442982c5044e1bd2162c8ad0c7a185c4da87fc8133078402380fb1296260c0ce885301aa05a44ae85970a621bd431c85b5073a0ad431e809913290ad60cf81a1115a007c4ff84e10f5d05ee4c1817f133622b436f849507e6141c2fa85af172e155c29886f50c721acc13c827f001a181c2ba89690a2214644678443105d043609a829f00a2198c383899b0dda345c0f0898302fe0e343de87a510a627fc36f831b050e04344878ac7058a0a6c04f812f0112213405a88ab0f6e1e7c0bd849507e6141c2fa85af172e126c40a417b83c2213405a88ad003e252c023810309ba13f44ae849d07762034463410d826a0a7c02886630e0e266c3768d1703c2260c0cf81a102fe22b400f838d0ff21ef442986df06360a1c17d8831056a25740bd84af0bea177c4b48047131a1414252855f09620dac1ff84631682043451a86f50a32110c452417b86361b7c4298051026a198c383899b0dda345c0f0829f130605fc41882b5003e0e3414382fb05e6011c0bd84b182fe20c44b8800d065e0df4069827f170603e2179c17f0dda141c2d78b9712e20cbc1be827f17010ad63a6804707e617d42d782f280a304d43768d03026a1bb468981350e0e239425881350e0e239415a80510dda0bec47b85f3121e0b1c29d45f385c21c6a29dc707026a23943d2831b050e299a258c7a5116d12be20b8982821b04d4456829f003e0e343de86df06360a1c29d8539021a0bfc5ef8225114d043629c853b026a0a7c1c686df050e043425788f70bee260a257c8ad003e231c4c185df06d62632028c051056b1c1c09a88e50f4a0c6c14389830bee2d5447b40518e0e123414f819d026a1e9442986df0636))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec63a86af0b320c5419585d300ca0a042ab814f0a2207cc14382db0d9a211442187a5100e28e4556829b156e063430285a50c4d03ee0c280f799a6195455240f385021f4a078c1850d822cc450b855101331c44445403d80ca0bd44104027830a19ac68485c3186a0194195802710421bdc17a40278df6219c08e8a16800f20cc38686c312621b0c07d88330e1203c40c180fb004e142407886c3106600f408180990d9e1374079808b0dda08644aa80f71002215c43186f5062a0c6c48a80070a1a04ec2af8b6f02b204140ec410381f6142426e80f30d8603c437682191066160429a85410a7e1bcc2868007122a04d414387750fe608bc4aa8877128625fc47888dd183e02ac01d8b55017e0b641cf80e90f4602ec3dd87670b4e0f2a04cc0fb004e142401e80f30d86022c3768219013214340038102845f127452840f78fd203dc4aa409981f6009c284803d01e61b0c04586ed0432144c04c810392aa245418d86f510ae1fa407bcb9311b9009e07986c301f620cc38480f10dda08644c080270a1a03dc687810281ef009c2868535007a1bb407d88330e121b0c4c080f3011608642f38a1b101225542af80f71002215c4318b6f0dea041418a831b02b224540ecc30d06220d544f081d90b91056637682191066171c1d985cd0cd6066438283390d3d03de3fa825a804f1bb407d883301e21c243618981007a03cc0458219004e001c2f389151436202409a831b0fe605642e386850766005c04581f502ee15c44a485970a4603da0acc8d906360ee40ee80f70aae2d444aa40f78a5e149c08285310dea21443dd89dc807b1b0c07980fb10661c2427d8159004e15b407b898109a6179c1ee803d0dad056628680fb01e213ec07986c310661c24376821902b203dc11789810bce1b5c50d88090582098424f825e84c31bb407d883301e21c2436189810a6a127c35d894311e224bc46e803b015620442e28609171624540b787ef062a101c3bd800d01d202d42f0425f925e23741fc80ab0ece1f94304422f85de17ba0acc159030716444c041599a1e143410c89810207040c0ac83f9050e026448a4159893e23743b380ab0fca24bc304413b8a22157c26187f30fee27fc40b8bd50e7605642ad83c30275056605588e0827729c401c85d9050a23aa079c6c302b203ec419870d0e1203c4376898101e608bc49881038a12009c02382f1170a05fc080810302d2060c09d884e845f03ec41980f102b21bb4384898101e6009c286897d0b02250c49788dd11e202ac01d82d90c1220443f287ef122a28e43bd8c2301d2255452880b509ae13542f08c0f0ae6202c5e7800c81e703cc07880fb106619fc2f38b7d0b8e1b5c1dc848b09ba142427d81dd13ca2c7c003850d0a6a25542af8669015623720eec12707c103ce419870913020adc172815901e203ec33f85e716fa11642e381d901e632444f240f38cfe179c1728b7d03b218cc574817d0c92001c30380f30da62d720acc0fb10661c34078825f0b2224c2081c1030b2e166c22f814302b1060e2848a1b02fe0bc408081dd030628540b483810d4e31fa0c1c2f102fe1c6c0c141dd8a1205fc1788101170a01bc246818318fe167423d847f1ad6050c1cd8c2d01dd066e006848d0ae6180a09dc17f01ae09e43da8381125a05040ee82610336005447740f78ae608ba079c67f0e5d03c636180fb02760adc2fe849501e218b462c80f7008a15cc2ba80f309fd04ee4c9883281ef17f424a80f718b204ec23f83cc81e703cc006845d10550ade479883284bf34fc419409985ca0d4404c82b9056e0c9c19489530626097c54c473d8f922dba347c68f007d1cee05588d68e730224097810e8e6f0aa43b980e88e6b0eec3cd40f78c5a03da399c11f06191cbe4a28ab918b618da0ecc25f03b1189e05280ad0b5d0ba622186268267343407dc2e9106500c62eb80310d99027607d81330139077e0ef883b0d0618ca395c70712d9057e357848d0926057c006409985ca28a41a8809919ad16a642085a88e530edc32c44718c8617dc31884710d511c6e418800c8dbf0f0c1d846d58412081c2be415b82b60ae22f9c1b90be51b26037806d07c6005c0ef468f80a61f32344c0b5115519be51e868718c20032333c88d10f619c443f4663932a0b24485465d810a14b232cc63f0c7a0bca139c89704e623da325c8ef09a917ce1dd83ae8bdb10b43c045af876e0bca025c04b0bd90bae025882e82f705ec02582ea851b05ec025828c8afb012c0bd888288db05ec025846c8ad705ec02588e2872f012c0bd83968a87012c0bd88c6878305ec02583c0814705ec02580a2806305ec02580308237012c0bd811a855705ec02582aa8797012c0bd83ca83cb012c0f243ab82f6012c1d5453b82f6012c2b54479809611e229cc04b17d9147e0bd88a0852705ec14945058096150a281c04b02f61daa03dc04b02f601ea280c17b00962292223c17b0096111a05ec17b009602f2279c17b0096147a258c17b164112be0258b4e8957012c0bd8b2e893705ec0258b40892f05ec02589b48897012c0bd88a6888705ec39d400582f60012216c17b0e71105e0bd8732880b012c0bd88bc87ff05ec02588d0877705ec39b43b782f61cba1dac17b009626c21d7c17b00961d921c6c04b02f61d821c2c17b00961cfa1b5c17b0096) (q (ReplayFast.packedGroup 6 0x167c33989f881231fe4373845700720a4417880908bfb169c2d289ff0ff229dc53d803d16de0224010457f85da0e0c0a080fc8af30a1c5c3457783aa25422b8c5110d8a24c22b7c4cf10c915ae24e856a83071b9c0c140918d7a0242236c3c308d911c6340847080bf30bc02f403d8dce00f22a9c0550c99144e289857e8a4f144c2a940138a26004a094c513025110e62898438887b144c21e41358a4e04d2295c52b026904860908134810b021409a45238a4604d208bc1170269047608e81348247048c09a454b8a9604d22b6c579026915262b881348a8f15bc09a45458ada04d2255c549026910de2a38134886b151409a442f886a04d2213c57702690f5e2138134876710dc09a417b885e04d200bc01707ba0eca00ec01d02f5060e00e818287970a1c1e5428d8dd20a32150c2a109550b3e37383d681231adc0484031859e00c2236c4e708d917c625286de841f083c22e45ef85c621ca1d8c14510bd0e5e3728396867b12941d842ef867a117201ec49f007903ee2ed80fa85bf0b7c1774543803a189a28fc2d70d1909f613e840c803f007c2a141af8be206ba010c0210a3d178e1ab8c6685cb25c4172459589ee2a0a11cc5cf04710f5634283d488a7178c229427180b209c2173c0f70b29035e17380d68bcf22741a743f7933a1172168c2d107c90e566a882f482bb0e541fb407f82ba01fa2f0c8390a1d104e1d484128b8f1a1c5fb40d781ae282a294c529026914be297813488e7117416b893a87fb136c23983fd07c5001e0038ce88b87001c59840f1800e03c22d7c0070cc509ce0038272846b001c11a404b800e012a086c00702190d0600383408b53001c34541cf800e073a2c8c0070e85069600381a48abb001c535455b800e1c52296c00713e10b0e00382c28a43001c6ac4181800e0602126c007049914760038d128a23001c5a9450f800e23da286c00712ed1426003888489ff001c49c44fb800e265217bc00705ed12a6003890e8917001c4cd445f800e1b1a22ec00713411166003894a885b001c4ae4429800e143a20ec00711c90fee003898c87cb001c4c1436183f60bb4020435b800e345a048c5190a3a0544048408f913212940478b2b0eda1f2c28d41dd83ba171a0fec60103f90c4630080430a0e0f9211fc48f0821061e14582f0819316a42da40118022342202fc63300be18c2008cc97019200440918187010a087411f8637138630bc315843504be0d6c1b0423f800e03241fd8010830f03240088123030e001c68b8d030e32202c10b4187800e0324008811d0a42061c5748d028023032411f83110f5a10dc0084311800e08fc21b883d0a5908fe00380c9047e0c4410a883d10cd08fe00380c9047e2d4c0038cb3085e345c4f485450cb908fe00380c9047e10d4317831304be2d4a11fc52f000e032411f88fd107a197211fc215062208fc31a40118f06120c10a82b1047e0c3c5d8826900210fee091880b1a050f866818007800e1dc21ebc6230daa18821e6c70d05e90db63be82f286d72b9402d42a1803a007c150434f922a249217ac83313450bc6210841d0b5d055e14583ba82a7054c0ab8b6a85df13dc52442e585c6075a169c6970d32196c50b8a050aa205f41bf859904d205ac241800c856f2bac669405d8502017211bc4950bea1aa209ac135046e25aa156c2ad140a153c249865b0b320dd435742ad820e0ab450b86a515b50ab62498c7519a61a9c47a410798ee1bec4ba8a1680bf086c10a8107001a10a45d3805e84bf0d4c392425b8a621182127c42d0f1108de286872b12d1019612782371636019211bc3fb0bc628941eb85cd04ce0b4c59f84da80cb144c474891312c21b144d2826100ca097c3d84065922623a44b080c11066268c469823700ca096a130c7f304bf27fc3d28b930de608a212dc91311d220cc4d180c109ea0ab460481570e3a14ea127c6c50bc612a441989a311d213d44698913050a02ac4b6824f134a096c35a871f17aa226c5c5893d0fca1fbc49483151a2e28e43bd849504be0f5c57b8a3d03ea17341d4835515a62c8c08c425f91d202ac41989a309ea234c4898961046e1b440608c070aba01941a7836b0f89096e4198d02849f1ec44ff8bd519b508be0e581a703e60db40fd421986ae0dfa0f9c1a70bca31920ecc67f0d59063610d800c830b175454a41838a3614640448421083a150a0acc6e70ed210120a7c66516d9000e24f80388003000c000868e82771e3418441358d8a258a07bc4f901ed03ee16f8b0881ef0f5c2f48a750ea6036c26b40f18a1624d4287409984fe1c82032c285049d00f620e85330a31009e1768afe801f061433586c11662009c07b853101e200f404c813502fe01940798c75157e20dc08181f30ba6088c13f82c105c617fc1bf800f121229f419c828501f502663608b31140a153c04c40f7830a03dc0c286c116621c44445817f00ca2dda09ac6c101322cc2007c1850d822cc4335817f00ca040c2ff8a7d108626e40078b7701ed003e0bf81850ce2153c55f8837140a09fc171837f12160ce40074103892a31dc5cb40fb8cce211442189b90206259427880fb182d040e33889cb121503ee4ff86b9096612d41c583a30c4e169c2d1898880cb06143358065157e162c5f0406589fa141c26e818502fe1b0459886670cd603ec21f865b0926) (ReplayFast.packedGroup 6 0x1dbc051802d01531274086842d0a8a165a016c285053608a43b386bf18be1f943dc8557054e0aa42cb818902aa1bbc26e8543005a0e7c53d40a38b4a179204cc2f50dc20bec28487a90f46209c42e89b90e0a0a9c1548557016a02443b3859f07f6177c2aa812302ee0d540b640918d72128c2508135083218a4106818f0e69022e38684fe800f001c655408986561bec55f827f18ea1acc57d84d10b1e020e203800c800f127c02b82fb095218ac27d85090c72022c245863f0a6a0bd4041850f000e026432c877d015202240be81770aaa0fec0de8091102621bc0b885d90772116424a86b304fa09fc60e408989f612a402b82fb093e022c245863f0a6a0bd4041850f0132142432c877d0152001c08586e70c5618e411a8555028e02244ff87f908ae028c20e81ef085a157c28d8519021e18545ee41ef8aaa1bb44bd828e8147142411f80a308b1022631585810132001c1b284fb0c7a142431f83010f0a122c254805705f6127c045853505ea020c28786590efa02a431c810b046a15540a380770dda1b9c3ba87950fe62184044845903de10b44bd828f009e1072166c11f02d90a3e1aa860309fa124c2cb83b10a4d07be24f855f09c21c141df834b07190226003862b091613ec254805705f6127c045863f0a6a0bd4041850f0132142432c877d015218e408582350aaa051c2db84790ffe1d4431d86e707ce125413985dd0d6609b411f841d00360fcc0f7855703720a142be80890a3108fe29a84a912561d2c216423589f612a417d849f0a6a0bd428780a90a120fec11f81bd012232cc409840710de05c42ec845904e608dc349848309820fcc26e84f9083a10b42af84be815314242ef860907f60244409409985ea001c085848b0c56020c287853509f618fc04586ed093e1b9c02b84a90c7204ac04c83fb0b3e08d402d80a9047e174c546423f892613ec1fd859f0a1e0bd424f86e70a121acc354827910d60034241848101a209f422c85d907b21d04554842d051e204c30189ff01461072054c4930a1e05bc0bb817f083a011416680a901fe17d41d682370d6608fc13c8481001908d6095849f00b209fc293823502de05fc20e82cd015203fc1d3c495153903fe20e84590b2203fa11ac8470e4206440af800d0d3611d42cc40998256122c31580070116015c31c85df0aaa05dc11a809900b508d6003862b0916022c2ef86390aaa05dc041853509f6127c37384a9092609cc1428325015a2e2c14d84dd0f46166c3e487670aae131a085c48b0c56022c27d85090c7219ac2e185df0aaa1aac354814704fe124c223805b02561962041c083085a122c04585f70dda015c315810b182a28f4006851102a317dc140817714561c82085c48b011617dc02b862b0c72001c140850b1456064465984070a4a05f41d340838916022c17a84fb0dce12a4315855f0106042c1fd859f0abe14d424f82850e1a1d2c62f84ff083a04be19c893482170bd42af8535093e1b9c25482850e96107404485190c2a317c19c89350ab5022629a863d0c7e127c373863910021fa43d38b150ed2169c2a186f1025d020e29a849f09f61b9c254860f0c2214642b4880080af13ec0e3845d0c7a18fc11a834f186a12a428482f5068a015c29a85cd0de2042a02bc2f5038e11741f2862f05fe08d41a78c35095218ac27d863900ae05442ef8555010616942d386170c7218f431f80890f7e1bc437787e90f4e150c097c5df188212e2041c3450d7e1f0c04486130106317a044c3450de20bf2041c76910c61afc3e187670fca152431e863f0a12184c10582090de21bbc5638083136e11641c98b07096a0e7c09780890e510e4e26e8c4d0b21054602b834f09520bd41a284fb038e117431e863f0c5e0bfc11a8c350c56160431c83fb0b86167c5ec8c5f0ece1d7c35f86f10dde204c43087e50f862b1c17e81510c32082c1048083097a140c23585c114e206f4287850b08b20e4c1cf83ed0a8612d21c9c4b90726150a041c5570a1210b42b28397060204bc25a84e1049a0fcc22c40578c5612a417a81c708ba18bc17f82350c720f7c24e842d0a8a015c297852b086a12ac02d839904fe136c26989c509fa162c06f8a6316d9015e24e842d0a8a12a421d805702fa12ac2cb813509fa0e64041443b869e0d1421d43df869e0d141ef464d8c12143a324c2c708390f7e24e842d0a8a11741a7834300a21ec41ef8145087614bc1cc863789a6136c27e80b5083a0b1c154439987322d3221dc34f020a314451a84d50f7e13f43d3887108390f7e2a281350a5604dc6288a1f09b60e6460783df087518be1f2848b195117962d385428b9b127c58a87690b4e185c30a85010f81042e3df886302150bfe0e3851082170bfc17e810b0212184c10482f30e0a158c1c643cd879a13fa2b6c33906fe0dec0bf82f68a4b03cc2fb82810b7201040c8826703f51146297852b08a2149200bc017091215b4337436190221072034c28106c201a206cc5e50b9a0f744f9803501b201040d381fa884717dc0c886ab04d2098c1854385870a012c3f084228c5b06f453c46098ba6177c304462b838e0d6a313c73d0fc901d61a8830b195e16b41bd8ad300e9182655483fa801300245b7460782460c32141c32b12822e3c37d8685050518162b68427001917fe16c841c891713ec31d848a8523))) (q (q (ReplayFast.packedGroup 6 0xcbc3598a2b0122107424a8cd3069e02ac16c845908ba0a1c14d85d900a21e8c08588610f760d04402407f80fa029c003862b0c72003459d801300fd08461f2807d062a18ac00385d30bbe17dc2fa850f008e11643a6841d0026164401d8c35069e0a1c05582d916aa1eac3bc8161809e03a40a5810b8a1e0a1c5aa87a9104e205c27d83fb0b3e116404d849f09461284148867505ea170c1c2407f869e107427d83fb0b3e143c18a848d12ea166403f837306ea0ae43578c5108fa14a424f809b81560b642bc407d814e18ac31c807d091a026c08583e4813718e4315807d00de026c17a842d028a032c1fd85c303de05841f241ef891a2bec354828104fe1204287805b086a116c2af827d08b217641824161893a174c2fb85f50a1e116415a83d9102610d46598807069d032e315848d0c721a1435485df07c9026e27d83e50b3e06241fd407d862a029c003862b09f618e403e86bb07ca167c2d285a707f605842988cab0bbe11bc287842d0c7218fc31e85550136032c2a1841d05b22c620b0c5df0aaa05dc06585a880fb10b424e807c821716642968375153901f617a842d062a029c003862b09f618e40b0834f19660cac1f2845d00ba042c28781ef083a093400980ab05b214c421a845b1726157c3f7807d0e92161c2da41ef89260b940bf8a4707f6166422c85d907b210d20b0c42d062a001c4b880a70c5613ec31c82fb050e103c3f287a302c20f940f7841d02fe0b8c197883104fe003419a80d315e205b20f7cc4716aa06f62fb850e82c30c5450284930a9e16642c9817f01e210745aa850e814f029c1f241298df62afc2c2858318ee09fc24180e192e20dfa053c6c50c56001c22e80a70ba617d42ef83fb02520d5c13c832f0b2218ac22e80a70ba617d42ef83fb0bee143c09481610a8a001c1ab8279065e107431c81ef01c2160c16c81bc83df001c22e80a70ba617d42ef83fb0bee143c09481610c56151422c835704f20cbc20e803b05b206f429880ab093e12d466a87ee837b10740098811069d058617a810b08b213ec2cf8557060a10b2094c4fb0b3e11642ab862b099e0bd4216810b0609029e22e862b000e13ec31c812907f6029c33882f4814f001c31c862b033225c427d845d02520fec2cf863d0c7e00442ab850902c2003413c832f0d66107424a85830b1211640098bbf10620dfc17a834f0a1e0b0418a80510bb2204c4308c9b056a29c41488705085a0ef41a4844b0a8a00bc05384ad0af1066624684830d51058627d83fb00de01b42a4857510d60bd421685b9046e143c22c85d90be217bc46c41298aaa0cfc4bd806d0a9205940b48ac518da026c12e80cb058203ae1b0834e8137032c126407d8ba6177c2fa83fb11661162016c48d12e9004e31580070c720d441f2801300fa181c66b830b023a026c02d827f0422057c00684830059026e1a8807d0616181c2498129001a151c1eb813480fb0d44659849301360c4c091807d17f61514048813501c20f5c006407d89260ae415f837106e603840b08598802718e4152845d000e0bd408583e50c56004c03e84910bee0a042f1819080fb32cc24982a508ba107428782d900fa024407084cf0b32164c0b784dd09f2116401d80ab0b95038613c82670d5d0246659849306a232bc15f837316ee13342cc407d9966124c17a841d09f610b4252855f00fa09e455a8a2b07f6174c2fa859f01d501f620e850f05b232cc249807d0b3205bc0bb837306ea02440708a2880fb32cc1a8816106e228a403e81690313177c2aa4161892628ac35784750bbe1a4a04dccb309260c9c1a881290442026c0cc8257057e0dcc07081690b3104a613c82630d5d026e1938221099e06642cc8373195d004e31580070c720f941a8841d09f6335c185801304fe09e41108ad300ea0afc1bb816117f6003426789f680270d441bf817d02ee004c04d40eb9176116204dc35106f60b8428782c106fe05dc0be816f0122026c357849300b60844187826b025206cc15985890d56121c2ef85f507f611642cf84e907fa10b204dc0711616098c15f830f0252026a048c50f054a11741a8815f001a1a1423b848315f6076c2c985f5057e137422c80b5007603ac3ba89ff17d5015e21a84ab12b60242016c47d0269001e17f862b00ae001c1f286c508ba122c17a810b095213ec31c8285013200b421a84ab1966016c13f80910ba6177c2fb83fb0a1e06f42b689da81232bec359825f11e900b62548285000e0bd417f862b00ae0f94362845d021613ec31f848b0dc20bec2848639005a0ce40c481ef083a08a43d48817104e083411a855507f6167c276849d085a15142958091171228c40b842358bee1932106c1230a9214aa0f7c2f50dc205fc0c781ef001a15243038599092632ca0f7c19308b205fc13c884709262ddc5158ab5021a13f42e983fb15a210b20c7c48d0a8e16620c4c00705ea12a4016834d06960ce417f862b00ae0f94362845d091613ec2848639062a0c9432c838d08c606240bf84070c0e00320c4c189001a05440bb82f706f9062613c837b05ee3054211402d8c7218ac02b82ff07ca001c362845d0916026425482f5021613ec378802c813312a413982c70bee0a0420e8afb04be24d2016c2850d8a117431e863f05ea1b842848639013208a414d841d015a05fc0c9865908b2) (ReplayFast.packedGroup 6 0x3cc18a85cf026e02a437a80b10aae14d429540b18c7201ac32a845d072a0b04161827302e6038414282c70cca195c3218011050210740bc81610b5e1474079831501521bd4242825f069e014443087b1025617dc28481e10e0a189433585c30cee19e4058810d12b21efc3b48b150b4e172424281b314460abc0a3816702d6012c5e880c50859043633c8207041618745a285350a7e0bcc3be87911672071415740b1872a01ac32a82c304e605cc07082c70cca0a0420e81790a3a03cc2e785f7021a165c2bf866d030102a6035865508ba05cc161827301c20b1c20e866502f20b0414283950cae190c008828102c216bc242825f069e0144430851d01e6173c18a812b0a12215c42887e90f7614844ac82070416082405887050cee18743b483ff0151060624e842c8163014443087f305860384163841d04e603cc2e7819308b214242ab86fd0b2e137427e810d101a10b41df8301072d01ae1f080e1058e10740b9827305860b04330865f066206540c085510fa609d4006806b02ce1bac058419585860384163841d0cc205e419882c106f9064602185fb186505ce26f80e104e60b0c16082810bee19540b981890a1a0b1c412841c83130b240704173872a160428e416186720d141bc8cb3069d042e0a28101885e151c09a40f789fa1d4a070c4a901c2244c25488d3058203dc161827305021ed4388890481ff05ec09a40f78952234c16180f7121a0404482851f02fe0e5407f8109940a0cc41958a1710ea124c6b486910fc60ada080c1ab095103fe383891081ef12a4387891281c310043878394819f0404393859680c30184300828104ce102c34281ae819705cc34340a78cb6285c502802681370b6c2f0408f84be0c32009c0130c5d01fe29b81090c4e12ca03ec437026901662988bb9086d015600084b8806f157c201402980b20154293401387ca1b1400385108013177c3374007814e18ac0038639006e002437d845d005216642cb8493091a13744b8837f06fa09fc13c82c105c6016c006841d002616a41a780dd1022045c0b64029806e18e431580090df60f94053800702ee05fc20e8013069e0624014835706de06442e985f70bea1644085402989f60fec2cf817f083a05f40b786fb08ba014418d87750052164c03f850f009e116403e842d093a026a03fc09101e100a60bf841d02fa05bc24a849308b2016c027827f0af6143a004c037014e18ac00384fb0c7214c40048437157e127c13f802900fe05bc0bf858d0b1e1074083808f06f60b04170850f015603fc2fa83e4811f05dc34383fb0b3e19ac17a833906a227841a7849f0dce0a1c62f855f09a610b203fc62b00122afc13f8437093e001c2988037014e13ec1bf838306a225c4171834f091a032c20e859b07f602ac26e859f081e17e2014c6b315f6163c07040098a6200dc053862b000e18e400883e508ba01fc06585df0aaa25c417a8177060e0dfc1be827f05820b8c0a2841d005210b4126855f172620443f2834f0f920022014c1770bbe03dc06e8489158a00a402685b480ff11741f28037014e18ac003863900fe116404780cf02c21acc0c8858f0431058617a845907f614c4136828104fe143c02381450bb21d3420e859102c1033e17a85310ba617dc023874d083a1644067826d04fe05140b0c49f0a1e116401d84fb07f6167c22e801101560b64085834f06a22f542e287e50fd605bc3b3874506fa07c414a8194819f17dc2878459008e1d3420e803b0b22174c1fd84fb01560b64085834f06a20dfc0b7858d01da033c3bb410b8a1e0b64055845900761174008805106361dd40b0408f89f60fec2cf8531085a1384085808f0ba617dc28781ef0cd61a7415a881313fe08441a88051069d08461978b93083907be5b682f50be2051621a84ab00b5042e249848d0b1e25c4183837f0a1e09fc2ec805b095617c417a408f87f610b427084fb0b3e1acc354828104f219ac28785d90d260bd40f785f1095501fe1fd83e5014e18ac27d8639092a17d411b83f30d6609e403e842d049a1a4c1f9841d0cd618e428584950b3e117431e863f002214c4284846309020bd413e81ef073a04ac2558a7b0cb20c042af87e50efa217451c87c90e0a2fcc0478b6f0936043a03ec5f5092a1acc13c850b07e6011411b84f90ab100de053862b000e18e403e807f07ca00dc08584950bea13e435983750b35042e0a280910a1e0bd42e183fb10ea004422e831508b2011c2ec874d083a164401d8211064e0d3c028810b05b21dd44308349088a1c12108c1450122011c3a68591083a0fec28784590bb20bd42e1887508ba14c418a84fb00b610d40ca8335015632bc5ea81b30fca27ac64d4195893e00ec2ec8509058202ac5ea8b8b0b8a1f943f7828b051227ac3bd867514e203a40a583c08123219417085f70a160174020824300b500de31583e5014e001c31c80f7019625c401b85df091200a42da866f0476065466c407f800e01f4053862b0c720f94108807f01ee19bc1ac817701ba00dc2cc8ac50912124c0268b7e80ff084403e80a70c56001c31c809100fe219417082810443142c0208277032102461ab8369032101fe108800700fa18ac31c807f0d521aac246827906e22ffc006407f8c7218ac003807d07ca143c17a85c309f61b841fd8211062a21ac03f827904ce)) (q (ReplayFast.packedGroup 6 0x211424f898480b30abc0fc801901ae0a0406f821f00b2261a06fc1f90c8a0a0417085e300e6202c006848d0d5d01ce0bb8359070101660fc81c7047a19142c8800b0d9a211402c807310161abc3188493091a10e46078cd301be162c26b40738b22071c00586cd108a01cc03780431566127c3fe40598f4a27fc00586bb11ba02ac14d8059113d035e06b82b787ca35b44c340d781ae261a159c5eb0d7e1fec3a482b281af071c0fc82af050217ac00c80d700160ac40f08c15147a133c0068177072605cc15c86e3093e21dc483897f11ba0fe44a180ab0592248c1a282c3096e01641cf82b705a617240d987fb0b4e0b1409d42c983f20cac163c25f06fd0b16055849f0dc607e400c85eb068a0b0c25b823100b20e8c1f782b70e6e0b4c05c85c9076e06cc1798c37062e081c38142c38bd61f943f789b90e9230dc159c7b303660aca09dc49f0d9a09bc42285370a661e943d98229045604ea15cc1f902ee10dc29582b7022e285a06bc2e101ae010452f42b3833a01a2158c1f90cfe19144a042af8d8a09a613483e4852b169c1e5428f85ba2d9a0f7c1ef085e154a0ebc97103ad0a0e0fc83510f8d0656298852a813307e42f184ce808707e412f8ae70f8e2afc04c402783f21374088824d00860654176802682af10dc03e854502ae164c226839884d31b14134427b829612bc5af409785da025a13ac2870abe27fc3d287bd0ff2201c2538231156e00f42d384f30602140420f861f09360c0a136c61b0c3a13cc18b82fc831b0b242af8345050a211442189ff0f7a1fe422b84a710ba26e451c8231007a1c142b0826b075619dc18b828c813309b40c640738dc60264039427388aa0b74474817f177e15ba07fc0ff03f109b60fc832b06aa1bec18681150ca103fe2a480ff0a56334c08b865084d703145f842698e46261a127c03b05be03a403b80bb049d099e46087f084c7113c21c425d987e188a00ec49f13fe12d42598b270ff21b9c12e83a100390976373849f13fe1fe459384b507760bc43bf8878847727fc11d8b270bd908ee24f89ff0475095e0d98c8484771fe425a873916dd03fe2a580fe8187030c1c64231893e14dc54542118d9a12745dd41f3842210dc50b86f9023a13bc0f9852a83f31b140fc83e4843f10dc2a2807d0a56078c607815709b613f45c4421d920200dc48141f98d8a07e210ac5330a85084621b820c83f31c4c4c341f78dc6158c233851882af1514269409982ae194c04c41f38a8e00320c4c5571401026621b807d02ae1514295809907660cb410a8123001a021418582691b0105e62a185051631055e55f854500fa14ac0bd811d00b504f62a4800c80e71b9403941338ca205e203ec54500f904361448156802b0054091880a82130b5c2b840fb8e0e1b3416e88e681c309b407d81b3195e01e41b888de809714241d7804b005e1f3c0db85c10bb20f22065c49f0dce183400985090ebe1da462f882710020d2431182cf0a6e0b1204cc42f026901ae246888113d2087409e832908f62e542cc406183ee07e43008040802b04740f888810109002e1088099002a062421681f300d6043413982c3058205fc2858a07126a116418a8109002211740308531028a08ec11884e1019629ec3f488570dea004c31a8d5b0015032e1ce800b80160f92030c2c303e609cc035806103120b0c0f982c104e60434503817f013224d4084845d019632cc1a7805110c235a40088339072a19ac1348705001a155c0b1852a819710d41a1818f04bd02660c48cab0312032c1a7813303e6062403582c301320f92065c189002a10b4161827300d603840f986dd072a157c0288861068a1c1433580618b720b4200ac06104e60b0c0f9806b021a0b040658211002a0b420ecc4fd126a281c140880b0d02193c2ba8355043e1364301834305961b2434d81f8802b13f449a817f03b20a042fb85b903862094405864f099e087c26c857f002a0f8a108c1890c5507c61d9863083b30a042f582111572191c45481d881970b041618273021a01ac0f9806103e2032c108828306b5032e1618273021a01ac0f981f11282032c0c482c1058609cc086806b03e607c410885eb00c20a045c88383038e0d0a108c5eb050224d45d288250d0e193c2ba8bd083e30e542d786e1031207cc1618007097a0384142810d07f6170c2cf8211069e07c4376805106361474385886102fe13f431285570b2e14c437a851710b2214441387bb0c42188c1a0823f88d208242814219821224d2108c18919560e5413982c303e60a04035810d0dda14740bf893509fa097c1a984c102bd018613982c303e601ac030810c832b065443a881d091e28120f9c3e10dda07c60c48caa83df0854158825f0a460be20b9c4fd02e507160d381cb03f103de2ab855f085a13f407b864a821710bc2a9810a835f2ecc6178631085e0ecc0bd825f001a06ae659873282f305e4318409782fe141c04b41958fa61bec13d8abe830318c410b817982f6016a0b9c4cf0855018603080f482cf10dc37d41618a6a063a053c281014d043607088d30c9101ae03582d0819f031c062804a804f05fc3288731004e1bdc52c8275099e033a058c7cf074a132204bc04315ea0ccc0f9809707a2104a054cad70cc901ae07082c90c72038413982c3058e10741ca806b0caa1994008845d0a3a) (ReplayFast.packedGroup 6 0xd6a065c287050a0d3c5f484a880c30a0450c82e100e601840e68b0b099e3122061c0110e5902de1928541015a2e2a00ac11d15d20052053c315011102660bf88310add025629881608103004424e8cbd16ca2c1a03fc54509a901f6007845e80eb15144db406386520b1a02cc00f0a21010e14082e100e6171a019c123041a22fc0a2402d850217ac53040118022003e362800e8003176c0004027911e2a42007c269001e23c40fc8027005a02040e380590086248c0538645130e127c019853110ea2afc03a826f044609fc48388dd00c60dfc697836300fe182c4aa83f309c62eb43f389430d9a0e8c1cf88430a8626e40da8c36806707e401389870102010c49181c7014e191437d8cd300660c5421f84dd00fa1b32040c1c7001e174c0408b5880fb137424f828710ee211442189ff0f4a201c51c8231155a2adc14d8b550612067c05288dd077613f41c88ae112a901d60fc8abf04fe21d4322806306fe01d409483590b16202c083404383f21914021407583f204a42cd848d12e100ce32281f90df6334c2498b770b2605dc1fa837508ea0032016c3e5001e23c44c38027005a016407a803300fa248c61a843703f221dc4bf809502ce01d41698a17120e05f4092818f12fa003413c837f0426288c2e986a10ba21b344ba859d0772132c42185570f26255204ac02701ea01f44918581001e07e43768315140a1be421f8095108a1b342e98b590d0e31d204ac28713fe1e9455b8b0f05320a6c0cf85050a86125c58b4075886e07e40b382d3142e05f40c7897106fe0ab413c813c80b3003c04d4033886e07e426e8157049a064c088402d930e003c47880330546002c37181f9004e003c43b897f07f2127c02c891d065602540bf840700fe2554271855f005a01d414f89430d9a305c4228849108616942d389ff0f4a1fe43a289b9147208c401e856104d60efc1d58417003e0ed414c81b903d5025601381f906560a8c1fc800b001e0bdc46e85ad09ea02ac0168089091a0f543428943020e00ec2ab857312aa0304272408984be00340bb837c80b321dc013800f068a04944be808900ea0a7c4a184f10dc6305c2d385a5068a1b34422884313fe1e9402c885d137208c455b83a3144230dc455830905e606e406183ba80eb141c03a408990ee07e40138581001e0d9402288dd0002174c14f8495184a062c4aa407f83f205fc27e8173099e1234260810680eb07e40bf8193092a17a40818abf05a62cca019c00f11e2009c0fc803302fe1b8c007887712fe241c04d82e3093e20dc0c9804712861d342788a7d12aa211413a80751239019e17181a08067003c478897f11ba009c019800f01360114371858103f20d9443b891d093e13d40558287005a000414f82e712aa157c13a87f315c222641dc80bb18160e7425b807f0fca1fbc3e4840f0e9200f42d2801f0539000614380ab09ea127c13786cd0a6e14cc422884b13fe1e945078779096e2adc14e84af003e1e1404a8001016e01dc027403391ba241c007809b008a07e41a880330506127c03384950132174c5ac80b301120b9c5718bfb1589026624a84f5015607e4195826f0d9a14c442282a513fe0b4c50b84b7055a05f408a839d080e0dfc00686a308fe1042033c4f503f20d44195800f053e250c13786cd0a622124152874505a6285c156817d080e0dfc26780e08033006427d4059893e27fc3d28457141e12dc2598ab7042900b65ac8d0f135d009e36282b680330fec2e1859f0195003e3628987055e00b40fc83e5001e016400c8099004e10a403e8067093e037c4aa406783f20a042f58c150112035c37b806681bf157c00588d9047a23b4261407d83f20cac0f98166804f00b44aa80270abe129415781f900b20064016800f01322364559800b123a241c03e88dc804f009c61a82af001e016404c81f900320f94140802d086e002c559842901be17ac60a8067001a03d62a482b8813302640fc40df8222343c11e821081af07e419582c904be2bbc0064027855e0ac44be800f03f20abc00582b10c8a0f9401680590032009c11e86cd108628e443b80a7043a035c021c043054a12343408c7681af1b8c42189b900162acc4918c3712aa07042af81e4814f07e4322843702ce248407f8331101604ca007c3e503f20abc01680a701ae30d406f8059003203d410c8957123e157c0ad8287001e0b1210cc0d7055e037c552802d12aa0f9406b82af01be07e402c801901ea08f468780a7186a157c1ec891702b7127c6878287058a04bc62f40f583f20a041708073003200b421b85e3001a12342a3852c81bf33440fc40d7855e07e4170828101ae202c1ac815b0701035e06f864503f20a0435780f5167a2ea2053c1f905c20cac1a88a42813305fc10c80f280fb0d14133402d8d8a00b202ccd6d07c900b64c383e51ada0abc01681f902fe029c17684fd106e2ddc669402d930e016415781f90032035c140821f05c2026403982cb086e01f42958c0f09b6178c03a8c51005a0032165c21f01ae0abc02c81f9038e00642c882c503f20b8403a82cb050e179a03ac1f9065601d2165c49f03f20b8400c81c7047a343c36688491086205c4be897f10de103c0d98caf12390b1624f86e31a1e1ff4422897d11ba28744a1421f81ae0abc0fc801900b2071c11e8d0f0b22087c00586e30d9a)))) (q (q (ReplayFast.packedGroup 6 0x27fc3d281eb102e099c5a1828b0142112401040cd87e605fc0c985470a920514138800c80c7190c085825f01fe202c106843503de051200ac02f01ae01f42a28101002a023c2c880570e0e071c0cf883502c2287401d85d71092212c40b877914e22a9c147405780ba17dc0318cb30956199402b408f8a8a05fc30184fd0b2e124c24681451966097c5b840158a8a190c00a808f10fa10d4295402f81ae01f401789911252235402c82f502ce0144422804b129e17d418d8101029a258458d899909c6167c36681f30af2175c3d180ab11f627b44748281033a2e7a025c5d509e21b32017c0d700fa00bc655850907f60d3c14380510fe6204c430805902461164025842d093a13841e183bf016e033427d80070b86167c0b8823b03e6092c10387e5072e203418040cd885a127465580510fe601f4091845909c20fec1e184c5016a100c2ab83bf10261ec43ba831b050e1c0437e80cd083a10a43f685310b2e05bc0bb804f037a0382066c45909c2127428480cd0952272c29c850f0b420e7c2fb8935057203840b18194819b05fc1e184e119560b8c048850f109a176404f85bf163206cc04a8971057902462fb828100e60382025ccab069e014443088130f620c6c14383fb0b0201f425e804b09f6001c2e1859f01220704066841d01560a6c3d487a3104e1eec099812f05ae08fa066c54502fe13f45098597095205144e58c37046a09fc28781b305da0cda048c54519560c6c1438509068e0d141a484a910ca1074055829b0af21ea43d187a70942128c41387bb10ae0c14099812f0252106c10585410795012e2a284bd00fa0d3c09184591956014440987b10eea0c6c14383fb0a121a54306864302f2012c048841d01560a6c3d187ab0f4e1eec3a38857053e256408282030a5618cc29881450cd62e2c25d812904461ae425083a305d61904096882901da039c3b7829307de06fc066409180fa190c1fd84fd14260574254404b8c86151425e845919560144409831b050e0fec1a386ff068a0d24254886501b6107429884ab015602445c5850f0d72128425185d90cf6012a0bcc07d0c8632ac02887b1050e0fec26e8591142612a41a2815d9396143c2fb8ba505da0762091ccab06360a1c1fd8101029a10b427d8007093a167c156857910ae02ac0948123083900be06b802f02ba04442c0870703ca062c0b0815f0596225417385d50d9a2114424884313fe1e943de88070fb228e41f88b0f0b42168c201870102f20c5c2828543041d05e6587828703ca2ab40bc82250279057601780d700b2160403e870703ca062c1658895055e0a1c0a682a5038e167c20782150fca1e8c4218827161e1b342eb88350a1618e43328133025e12ac1038193056e1104282414d8bea125432180e1074e05dc2a4827f028a1662017c05900fa035c080815d0e0e07940c58161112a0a940e3859f0baa13c414386cd108a2124421884b0f4a201c40b885d0ef2128425185bb0cf606cc0c28047106a0a74017874d0692067c0e0814d009d061608085450bee0a040c0817f09fa0bb42cb833702890606020819f152607ea080c54503c60604255866481b715140808135181e0ecc26d80dd0fae036a0aec07d01ae190c0c083650a8a160438381e50316058444a85d509e21b3442288491086212c3d287d913721de4587815d008e20d455b8245036a1d340cf804f00760a3c05a814b09b601dc1dc878516960e8c180415d912a0a1c32185f7050211c40e180e10d6605dc0b9819f01562a4414d819d062a16d41bf815d0e2d06062a281e3074e09fc0a2417b831605840af82a5030a071a093c94f12c224a42ea84e700a22a7a031c28100ba32cc211866502fa063c03140e18c860382092c5df0cfe091c32181af0c62210409385b5135a098a047c015011e0ca4659818102f61a0c092408f83be023c13c860483bf00540478799084e18140ef825f0d0621a207fc0151aba18cc318818103e2086c217832901fd023e00a852f085e023a183c8510251085e10b836a85670d44185401180220aca13ac011144109b6008827484bb0044136418d8022063211dc01104b900a6008823a801f003c014430580220e1207dc00f01f5076600781d8860700442fe42ff801e149a17ec00f08e50be6008845685df00441c542e7801e1f6a107c00f041d0b5e008834085a7003c51d42d18022317a167c0110b790b2e0078d788593004425342c7801e0d72046c01101190b1600883208573004458342b7801e2822158c01115910a4e0088292855f003c1fb42ad80221572152c00f06cd0a8e00783e0853f0044290429d801e359a141c00f06bd09a600786d884cf003c3cb423d802232f205ec0110179087e0088c16843b00445b7421980222c5210ac0110ebd0846008876c83f300443b441f380221d9a0f5c0110ff90796007888883a3004428d41cd802214620e3c00f132d07060088704836b003c488419f801e239a0c5c00f131d059e00789a482c3003c4a6415f801e257a0adc00f0669055e0088302827b004417e41338022188a097c0110c4104a600886f4824b181429741238a62064a083c6af02be124c10d883e81c3202c35486ab091a0382081c00f12220bbc09782a681ff1ccc00640f582fa018a070c2790019037e090816c805b00b402081d10b8e0d6440740d7801e) (q (ReplayFast.packedGroup 6 0xbe27c8495172e164c0be84cf0cca005e13c83a6802b035c03e801500ae32ac17a80170066022a00bc05705ea32ac03e80150bbe035c1a78287063603640a3806308b2005c29884ab0cca00bc21684e11632127405280ad00b232ac1a7831b050e1424010800709f604a442b88510fd208640fc87bb101a0a52017c145195601443d880750b161c34359827f09fd005e06b80d90a92015c17a8cab002a00bc20e80ed0a9232ac1a780510f620c6c143807d0bbe02ac386829b09fe1e8c010801702ee1eec2cc84a9158e124c1a281050c6e153429440758a7a01fc34484a8805f015c03e80d7002a036403182f500b201f42ef802f02ea1524655834f00a21ec4047852d0952124c61b81b3190a1a5c2958135022e058c6ad849900b5018e655834f06360a1c03a842d00c614c43f6808280c701d42a482f51956018c076c70d09fe05dc2d440d980ae0d3c03e80150bbe035c06c80ed095619942aa805881db00543438057195601443d882f500fa177c06b80ed09523184006807d0bbe28f42a381dd026903b612b8c3681b31a1c655834f00a21ec417a85df144a10b466184a91b32020e20e806380c6016202bc07d002a035c02b80590067020c1aa80328107177c343808302fa0362041c5df0d0e020c06cc6650d521aac249895a810712ac194818f010501e602e8cb301e5015e02c805700f225840b3892900a2211418d88d500fa005406b80211332036447484eb01da253c2ca88fb005a244c06083e881db25840b380510fe61dd418d888d092a2c6c0558b9b0fda02dc14d8c070af2112429887a30b4a169c46587bb01760f2a06cc05700fa035c00a8021133201e44b081671252014442287b10636235444685df0b6e018c58d894f14fa23ec016893512260ce4449822d036601a40ce89ed0f461eec207813d0b4a169c10482e880f3015c0b3892900a221143d8831b11aa223403e80150bbe16dc06b80750a8a28f4017894f008223a427b859511f6016402e8281005a073c60a8913133200340bb80ab04521e8c3dd807909b60f742a680d9067208bc0b1813d11260094294820904160ba429884a1171503661bf816d026e04840ad81cb034901e62ef8a3d182a003405a80d9036630e202bc01501ae015c02c402f89fa00ba02bc58100fa0d9401080570e0e07940af8895038e0b2c157807902c203b40cf80bf106a00b40da82830586272415b826706320c5c1d18504817f02ac14385950bb62114421884b04de1e941648a390ef204c45a180bf049d03b6383807d00ae057c010889500f2058415782cb050e071c0f28581010a20d453e8845108627fc3d282c9100e26e451c8b0f156e169c1df80df0a6214141d1808f096e06d405288ab186e105c06381b90769037e5db8a7b0746028a047c2e302fe063c0eb408582c22254143807d0042071c0af81e50bbe078401680f3036a0a0c18a822d010a1ec43f9810311560efc0d980c700d2067455687a30f76103c2d285a70519021614387a50f7a0b2417c8aad027a110c112833a80f3177c24a83d5016600340bb85490b3212ac0a286651665018e24a83f30326152425581450d0e053a02bc07d0042177c03a85450e0e22540b08017036a0a0c02b87a30f4a26e442288ab186e29f405a81b3106a136c642805d00d20f742a686870352069c09081450a51015e03e8017036a01d40b085df00ae28f42a2806314fa20d41408c15001a05cc0bb819f04520c541bf871702c60f742284063850e01d40b085450b021a5442488430fb221744dc88ab186e02d40d9807f09b632140c284fd077219ac3438835033e07040a385db007606e4232807a802f177c51e8545008600244b8801702ee037456280de80af01d426e8591005f1d3c01a807e8043177c4a28246802b016400a83fb05ea00bc06b807d00c613ec00385c300ae167c2878079085a12740108459008e0f0c27082b50bb22a8c40988190562155c411879f050a0b1426284a9040602d415980e7064e32cc21481450926164a010c50f00f210b424e806309f6167c0038cab07ce12542fa80cd083a011401087b10fe6204c04784a9010a10441dc80ec810b0eb41d48cb310fa0acc08e8d89010903b61a880cd049a13142e080b503660afa047c2850c59008624e859f13fe208c5ec8b5b172604bc144828b08920e24010407980c6001c27d85450202023c22c8591083a1764055803b01da1dd440980e9155221bc05a84a9036601e2076c0ab0b3e27fc3d28823058a04bc1018419026a14c42558145096a199412086bd1525005601780d700fa005402c816713221604031899900ae167c47d85d701da258458d84e30d9a21144248843109627fc5ec881714721de4144828b0cea27d407c894f080614ec0aa8a9a81f32c6c4b081670b020f9c06688e901c602ac5ad853f180e008429d838681db175c0318999111a059c2c086950202023c4a7859111d2012c055803b108a212442587a50fb2205c3bc8b430cea0a4402780e9029601ec1da83af077a12c40868bd8802b005402c40db892a0c4200ac0150e0e062a00ac07d01ae00bc031801501b61c1c0b0817b13f6012a073c35102fe0b8c204883101f20df40ed81411859036e017807d01ae018c02b801507ce03341268707033e057c1658835054a071c05585d70b3e083c36688451092) (ReplayFast.packedGroup 6 0x23ec2eb804b129e011c1e184e70d9a2124421846d0e8a1f6440b8a39122627bc54d80b50072039c474404b894a059c24a85f50a6a138c5d6826f0d9a0e74474884304fa0fcc51c818880672584252888d02ce2644019894f0baa139c3668845108627fc51c8a9b016a14d43f380e3013e05fc03c884d11f60b8c236891280730aac01d81bb049216fa019c961094a059c2fa80e1133214d42cf803311d2038c13787e50bae07cc47d828500ba0a044898cb306a215ea019c1670a6a17d424a896107e601e4289847f11f609f42eb839d1759007e01881671322005c00a80d700fa00bc4a785d5003e0d5402b88e90a6a2ed200fc031132201f406b8015002e00bc4a785d502ce14d424f804b09e209bc42288e913fe1e945f4817f00f2066c118880d164e12cc48988fb080e0e7c1428315003e0a62018c0150062023c0188365002e005406b858100fa00e40a3815106aa015c383819f03ca062c0b08835143a02ac2ea849f108a212c13785b30f4a1de429b839f168600cc027406786aa05dc24984d11966017c1be887d05ed015e2ba817709fa0354301859702da124c09c82fe807300c41b28017002a035c2c0807d0e0e07940c581610baa127c02584f1108a212442589ff0f4a205c3bc823100ae01040cf80ab0b660e7c01c8835009e00ec5a1828f029600ce03b8033021a1e1a01cc5f7050203840e3803910de0a140d981b505c207fa02bcbe900f2066c14e8071006f202c006825f04f203d433281068063035c00b82fb002a01f424a85f50e0e07940c5802f02be0abc2af80310c8603842858237028e20d433585d70d9a2114424884313fe205c52981b701420ee4014827d0a620e740c98266806301f4017815f0abe0abc24f818b03ca0a940e38031106a175c36d86cd067a212442183c7078a205c42e8a390236054c0e0403180ba142c03c8281196619940be838306fe0b8419c8268805f00642fa802f0062015c02281a1006e32cc1b88b2480af00bc27c85f5092a10540d883d305fe003413c80f4806f0fcc0bf8407099d00c601784f900ba0a0450c82ff02fa130407a401780b200c41a78cab00a21fcc1fd82f5002e005406b805708b2019c01b842c80cf05dc65580510f620a1c1fd82f50aea012427e860301aa01fc2cb8493050215fc17f405782ee0d3c65580510f620c6c14383fb00de006421685350fda10740c983f301b6003c0b4816b0a1e22bc25482e3109a0df40a1815a8063016400b801501ae00c44c8816712522354028831b108a015c025894e80af059c4c8806f092a00644b0853509c61fb436688e90bae141c0fe88fa803305dc24a80188063005c06b817706ca051c03780150b0201f449382870e0e07940c5849f006205842ea808b009613c410f815f108a168c2cf857513fe071c11886430066067c27e80d50b2e13640078c0f04020f8a019c04b10961de442287a5015616cc548829b074608ac180831f0f0a1e3c03b804f034500c6383849f031607940bb84950bea00640af82af0abe00cc29880670c86142c11b88350cd6175c01887e704de06d404f819f01a60b8c4264033850e00cc18b831902ee125400c815f03160abc04681e503262e5c2cc8057033e05ac3068643015603c441a85d70fce1b34299884510860bcc3d287f914721f745a184f313de1092019c177092a0064157815f0bea062c0f280330a62019c58c87ed0c86027c0cf850b046e141c1f988350cd605a401880fd05c606d2019c177092a00640af85f503262e5c2cc8057033e05ac3218b9b01e20e7402284110b6a0c740cb40198aea13e42cd4017802e0d3c02c807d01ae00540198459195601443f987b106360a1c1fd82f50a6a00dc216804900fe17dc00c407f8a1e011c457874d09510126655841d0b222042019ccab06360a1c1fd82f50bea14d402c801981c213ec00985c30032167c28b4017802a01f40198531002e01240c5889502c20a1c2ea8059093e012c278821f108a16842d1859f13fe1e940e384b3096a190c40583a30b72150c55b88348093005c38380831321005e0198531002a035c03e84950bea005c024806701c20162033c895050e059c0af855f055e062c02b81c70a0e167c0404049802e035c03e85f5006614c400a8707132224a446a896100a20c6c3f684e300b2211447486cd07e6175c2898c8111f5005e06b807d006614c400a8049132224a424f805902ce0c6c2fa80e11332167c2bc840f01562144474812907e618e400b84ce8093035c03e80330a620054383889500b2127c143818b0bea125407081c70b3e00e420788130fca012436585d7057212d441a839d015606440cf4049838e062c1378a71033e0ee40338049053900ce00a803300fe023c4c8812702cd023e383818b02be0584045c5d509ce23b4611407f80b200cc03f899102ce020e494894f00a22114025407f86ca00cc00a80d70b0201f438381e5031622540b082870baa127c02584f1043e2114421884b0b3e27fc3d289b90ef2071c11880e10bee011c41a8245036a1d340cf80ab0b6600ec16f83a304f60a3a019c0590066035c03e85f5002a03840c98057849a015c03ac1671252018e40888e880af093424f8927050e1c1c0f2818b02be067c15281c70abe02ac2cf823d0af207e416883c706320c5c400803d089500ce06b807d00b2))) (q (q (ReplayFast.packedGroup 6 0xee40fb827d10020e74639401f8c2a073200bc0090002005400b801f00b1005e1268021002e01d2010c0eb1955005e1268ab30e0e005a00fc07d01ae003c010800915660054000849f0bbe007c011816705ea258447d892913320c6c271853500a22c6405b87f3108a029453e894f092a0fcc2ab8adf077209f41ce8a7b05721f943f785a50f921d2401e82a080472acc24f8023004a32ac28484590a1e0d3c21684a909f60c6c1a2853509c2157c202822d016e1fa43d38219101a0a82012c49f02221c1c0f2889502c2057c41a81b5038e063453e40239566127c24a83f30a0e064c2ab8531004632ac284834f0952001c27d831b00a20d14094840510c2056442882190382169c3dd87c904b9008e559849f0e0e079444a815f055e20d414181b5038e09b404980810f621fcc43085a50b4e30dc2b082750be5007e03e80d7001e00840048ab3002a000424f85df012e03cc49a83150672007c0b382f512c2355c48989291332253c29a80510f62224c0d98069033a0a643d187ab0f76103c3a38959040e037a00fc07d0502177c17681c5126a0ce40798315012e07840108ab3093e16dc00f8cab0a1211641a7842d095203dc27d80510a6a138411687b10fe621840ac8c37010e07042d3825105d1007e03e809702221c1c042400980b2000403e800f0bbe005406b80430032007c0bb8359004610a4004802507620bfc119849308b6166c0648169158900960bb8b770b52059443e40098046000403e80d7001e0064126804306ca00542c0802112460024031816680130024126849f0e0e07940b0815f038e20d405f819e804701f406b800f0002006400f8359008601142ef849508a6008c0928119158a15dc5fd8cd716f621f2011c0d700fa003c02180190002093400a8021004a04ac03a824d1246008c1b08caa80470114126849f0e0e07940af81c7106a067c2af826d0fe62c4c57080bb0772008c126849f03ca22540af81c7106a067c1338287183e1f940f983170f9216942d382f109e5009600a807d01ae003c0008019003e01bc24a8043008a114c010843d049a177c33283a704fe016c1d684610b6a248c298819d004a0d84383896111d22354013402582be067c1438026803f177c3438cc318c210c4214800d07b611fc66085930b361aa409f86648033010c0bf82e31062006403782e48033177c343800d0b9210c424681d507b61aa40778665015e2132008c0110e0e0a140da401782ce0a0c008c70702be067c33e81b48003000402c400980920d3a000c07d001e177c51e801501ae00240368177003215d400b8001083a16446558535102202ac1a78bd504be05443f48489024a215c008801305ee029c094400180fa035c00a800f0012005c00c800102ce253c29a849f09e223a4408826f1252176c0a888fa800301f40048575003205dc03685df147a000412f815100ae1224092843d00220bdc04483291966124c068801f0cca096a00fc70702c220d40cf849f0bb609ba008c0dd158a0b32000c07d001215d400c8177028e0d942ef858100421c1c0f2889502c2071c00f86650256005c0cf8025050606d400880011069004605584f1093e0a1c1b2858103c2004416185a50b4e12d425b813b0a620fbc5fc87370b9202e40d983bb186e1e1c3db8077186100962ba817700860d6406e8489158a044c0b6401f80fa002400c85df0e0e0584278849f112a0a1c01081c703ca16dc00b819f0156007c3d8884510c229f441a802d12820a0414181b50cd6206c15380110586070405c81b30b4a169c25a851503020ba43d182090f76055a00fc0ab13fe1e9425b8c3b1521005e03685df147a05ca004c5df147a1a1c006800903ea084c0d68a25110e17240598279182a096424980470cca0b1c4d382f709fa00d404e400f80b2007c1fd82f50a1232ac00b82fb002a035c03e800f085a157c2528535000611641e184e108060aec4bc87f30fee02ac1cf87f9102e10740e680790832143c2ec85f1059e13ec0148643028e202c3184003995614d417a842d0abe17d4001841d049a02ac5c980330fca190c07087c90a1605dc10e8105005d000e2fa8495085a12941fd82f503260fcc0bf807900060d540b2802f09f6004c2e1886b0b3e1aa42e78024805f0d542fa86431aba01342da83ad075206aa001c3f30326141c2fa8495085a129417a855f07f6038428984fb0026170c0cc847f0b3e19942e7840d02720e74001886103820ce4012c239061e0b8c10184a9050a08ea001ccab0a6a27fc429800309720a5c094400f81ae007c1fd82f51956005c00a858100fa1a5401784590a6a00c420e859101562f543f287eb0fde27ac3e487450fb21dec01986430b560094267814702ee05441aa80670b32143c00785d9007603a405a816d020a045410e8be300b6158c20c80d100721d8c1dc839b023d00ce6558bd50fca278c24f83fb0a1213ec00985c30b3e030c0f9812f06460c941448186804b1f2424f85091956190c0708037101617dc231821700d6017c318850f0652335c20c8433009e12a45f1802502920a1405e4031819600c400184fb0c8616ac0cd835500ad00c640987b1005e11640658be900f212a428789cb0bb22aa419c84fb00ae190c2d5819a803f016400b801501ae160403e869500622644446801f12c21294019814702a2) (ReplayFast.packedGroup 5 0x3c18a800d002602540944011893a13842ec83c30faa1fcc4098b51077e159c37e85bf0376079c03d400f80020b04005817f106200241a880e706fa034c194800d1016085a001c00100160b0406b807d000a001c21683fb1956064c298849d00060d3c18d800f09f6004c2cf840f060d003e2fa83f318da0382001c0d700fa001c00280030199001e06b800105ba026c084800911d2000416e809b0212001c004c2810002002c49a80f302fe25c435885f700f9001606b800905ea0164000800b0582026420e82d90a1e0a04039807d0bee024402e80050082164413b82430156133c006805b006612340a289748013000416080d70212002c04c82dd04e6001e383819e800b125427c850b000a01842d88226800b0f3c1e989710391000602c8009002a000424f800f00fa00140b382f512c2244c2718535000e019447480e3129e0304130826f0fde13143bd83eb051d001e0028167002a000424f800912260a1417a896109c602dc29a888d002e0bec03e800f0bbe16dc06b8079024a23ec4cc80070aae0fcc4a785db14fa087c42285a7004218fc00e400791f6059c14282f509c602dc29a888d000e1fcc422889915be29f406283b9129e125413e839d14f60ae43f285a70f920e3c0e640078a6a0a143fc81eb003e0082002c00900020054002800719561074216891b0951001e12680110e0e1c040af819f036a0a1406080ab0e962f5c27285330fe61e7c4ff87a51096099c16980fb05de07a41f7802a800b005c17d8009002a000424f800f0b6e035c03e8079024a00146558509085a12a4003850f09f60a1429a855f0036138405b809300421ec43f9886117e20efc04380c70046169c067825306960702011c53503f20ae4400885707460744094810f06460db2010c53510a60be400e83230251006e6558285085a157c29a850901ca0d9434a845907e600843ca87b10fe6218400d85a50b4e008c0e082a904ea19e406740238b4e1694216855f19560ce437f834d0696008c231841f0a2607340b288030f96209c42d81d30252080c1324023819e02c41d7401b995614d428481f90422200442b8747007a07340948421064a0c8c18f805306121e8440f87cd0ea2177401f801b0972060c0f640218a6a0a144ff88530ff20be40f58129007a07341928323014601541784005893e01f42ef85b70e0e07940af82af036a20d40e382850abe00140b085db14fa087c4228849108616942d389ff0f4a1fe44dc8a39046200f42b0826b077e15ac0518417076a094c0dc834b15b2081412a40058abe0a141f384950a0e064c2988081012616942d38303000a1fcc3e88ae1074a)) (q (ReplayFast.packedGroup 2 0xb6c2ff40058002002c00180d7003201f2001c00100160b0406b80070006107416c82d50a1e13fc140807d012201742fb82210cca0b1c0be89710d620e0a001c059000a001c21683fb05ea32ac06b85810002002c1608695001205fc2f0883100fa000c22c80470022214c028834f06a2039c054837d01a6) (ReplayFast.packedGroup 0 0x2a30002000c17e80070799000e06b80030002002c02185e1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2281256 : (runProg 6 (evenMask 217) (s2281256,get4 s2281256 0) p2281256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h26 h42 h50 h58 h59 h64 h122 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2281256 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1003,Z1834,Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3930,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1207,(R u71 Z2003 71),Z2835⟩,⟨⟨Z578,Z4065,Z578,Z578⟩,Z1453,Z2258,(R u64 Z3221 64)⟩,⟨⟨Z786,(R Z4149 u50 50),Z786,Z786⟩,(R Z1638 u128 128),Z2435,Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),Z1869,Z2721⟩,⟨⟨(R u26 Z424 26),Z3964,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u26 Z1295 26) u58 58),(R u57 (R u42 Z2072 42) 57),Z2897⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,(R u26 Z1494 26),Z2306,(R u64 Z3278 64)⟩,⟨⟨(R u26 Z856 26),Z4165,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u42 Z1698 42),(R u57 Z2502 57),Z3550⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,Z1105,(R u6 Z1914 6),(R Z2776 u50 50)⟩,⟨⟨Z484,(R Z4001 u50 50),Z484,Z484⟩,Z1375,(R Z2191 u59 59),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u70 Z676 70),Z4105,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1545,(R u42 Z2348 42),Z3331⟩,⟨Z916,Z1752,(R Z2620 u59 59),Z3595⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3882,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),Z1952,Z2797⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1406,(R u42 Z2225 42),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z723 71),(R Z4131 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1585 u127 127),Z2395,Z3382⟩,⟨Z951,Z1794,Z2675,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,Z1841,Z2696⟩,⟨⟨(R u1 Z373 1),Z3935,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u26 Z1225 26) 57),Z2035,Z2845⟩,⟨⟨Z590,Z4071,Z590,Z590⟩,Z1468,Z2268,(R u64 Z3266 64)⟩,⟨⟨(R u1 Z795 1),Z4153,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1647 1),Z2470,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3810,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),Z1881,Z2726⟩,⟨⟨(R u42 Z434 42),Z3970,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1345 u59 59),(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨(R Z628 u69 69),(R Z4089 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1510,(R Z2324 u105 105),(R u64 Z3282 64)⟩,⟨Z884,Z1722,(R u122 Z2581 122),Z3568⟩⟩,⟨⟨⟨Z190,Z3862,Z190,Z190⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2783⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,(R u26 Z1379 26),(R Z2196 u59 59),Z3052⟩,⟨⟨(R u7 Z688 7),Z4109,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1550,Z2359,Z3339⟩,⟨Z926,Z1768,(R (R Z2642 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2805⟩,⟨⟨Z551,(R Z4031 u127 127),Z551,Z551⟩,Z1410,Z2232,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z730 71),Z4137,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1615,Z2404,Z3388⟩,⟨Z967,Z1803,Z2679,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,Z1848,Z2703⟩,⟨⟨(R u1 Z385 1),Z3944,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),Z2049,(R Z2857 u127 127)⟩,⟨⟨(R Z602 u5 5),Z4075,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1479 u89 89) u125 125),(R Z2275 u106 106),(R u64 Z3270 64)⟩,⟨⟨(R u1 Z806 1),(R Z4157 u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1656 1),Z2479,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3975,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1354,(R u42 Z2130 42),(R Z2910 u128 128)⟩,⟨⟨(R u6 Z651 6),(R Z4095 u50 50),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1523,Z2329,Z3318⟩,⟨(R Z897 u90 90),Z1742,Z2586,Z3574⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u70 Z1940 70),Z2787⟩,⟨⟨Z504,Z4015,Z504,Z504⟩,Z1385,Z2214,(R u122 Z3093 122)⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1561,Z2371,Z3353⟩,⟨Z933,Z1775,(R (R Z2646 u113 113) u123 123),Z3651⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,(R u71 Z1988 71),Z2817⟩,⟨⟨Z561,(R Z4041 u50 50),Z561,Z561⟩,Z1420,(R u42 Z2237 42),(R u64 Z3173 64)⟩,⟨⟨Z763,Z4141,Z763,Z763⟩,Z1624,Z2412,Z3425⟩,⟨Z977,Z1820,Z2683,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,Z1852,Z2710⟩,⟨⟨(R u65 Z399 65),Z3954,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 Z1291 26) u58 58),Z2060,Z2889⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,(R u26 Z1487 26),Z2297,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z830 65),(R Z4161 u127 127),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),(R Z2485 u128 128),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2753⟩,⟨⟨Z477,Z3980,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),(R (R u42 Z2142 42) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z668 70),Z4099,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2337,Z3323⟩,⟨Z903,Z1746,(R Z2615 u59 59),Z3579⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3877,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u70 Z1947 70),Z2792⟩,⟨⟨Z513,Z4022,Z513,Z513⟩,(R u26 Z1389 26),(R Z2221 u123 123),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z714 71),Z4127,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,Z2383,Z3375⟩,⟨Z945,Z1783,Z2657,Z3656⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3926 u50 50),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1198,(R u71 Z1997 71),Z2821⟩,⟨⟨Z574,Z4046,Z574,Z574⟩,(R Z1427 u90 90),Z2254,(R u122 Z3202 122)⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,Z1634,Z2421,Z3437⟩,⟨Z999,Z1828,Z2687,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,Z1837,Z2693⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3932,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1210,(R u71 Z2004 71),Z2836⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,Z1454,Z2259,Z3231⟩,⟨⟨Z787,(R Z4150 u50 50),Z787,Z787⟩,(R Z1639 u128 128),Z2463,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,(R Z1874 u5 5),Z2722⟩,⟨⟨(R u42 Z425 42),(R Z3965 u50 50),(R u42 Z425 42),(R u42 Z425 42)⟩,Z1322,(R u57 (R u42 Z2074 42) 57),Z2898⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R u26 Z1499 26),Z2311,(R u64 Z3279 64)⟩,⟨⟨(R Z868 u50 50),(R Z4166 u127 127),(R Z868 u50 50),(R Z868 u50 50)⟩,(R u42 Z1704 42),(R u57 Z2503 57),Z3563⟩⟩,⟨⟨⟨Z187,Z3858,Z187,Z187⟩,Z1110,(R u6 Z1915 6),Z2780⟩,⟨⟨Z486,(R Z4002 u50 50),Z486,Z486⟩,(R u26 Z1376 26),(R Z2193 u59 59),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u70 Z677 70),(R Z4106 u50 50),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1546,Z2353,Z3333⟩,⟨Z919,Z1754,Z2630,Z3596⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3883,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z1958,Z2800⟩,⟨⟨Z526,Z4028,Z526,Z526⟩,Z1407,(R u42 Z2226 42),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z726 71),(R Z4133 u50 50),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1586 u127 127),Z2396,Z3384⟩,⟨Z953,Z1795,Z2676,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z1842,Z2697⟩,⟨⟨(R u1 Z376 1),Z3936,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u26 Z1226 26) 57),Z2042,(R Z2853 u127 127)⟩,⟨⟨Z596,Z4072,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),Z2269,(R u64 Z3267 64)⟩,⟨⟨(R u1 Z798 1),Z4154,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1649 1),Z2472,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3813,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),Z1883,Z2729⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3972,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R Z1346 u59 59),(R u57 Z2081 57),(R Z2907 u128 128)⟩,⟨⟨Z633,Z4090,Z633,Z633⟩,Z1511,(R (R Z2325 u105 105) u125 125),(R u64 Z3283 64)⟩,⟨(R Z892 u90 90),Z1725,(R u122 Z2582 122),Z3569⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3863,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),(R u6 Z1924 6),Z2784⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1380,Z2201,(R u64 Z3069 64)⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1552,Z2363,Z3341⟩,⟨Z928,Z1769,(R Z2643 u113 113),Z3627⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3912,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u7 Z1976 7),Z2806⟩,⟨⟨Z552,Z4033,Z552,Z552⟩,Z1411,Z2233,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z732 71),Z4138,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1616,Z2406,Z3390⟩,⟨Z973,Z1809,Z2680,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,Z1849,Z2704⟩,⟨⟨(R u1 Z386 1),Z3946,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1235 57),Z2051,(R Z2858 u127 127)⟩,⟨⟨Z607,(R Z4076 u127 127),Z607,Z607⟩,(R (R Z1480 u89 89) u125 125),Z2276,(R u64 Z3271 64)⟩,⟨⟨(R u1 Z811 1),Z4158,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1661,(R Z2482 u128 128),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3976,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1356,(R (R u42 Z2138 42) u58 58),(R Z2911 u128 128)⟩,⟨⟨(R u70 Z661 70),Z4096,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1528 u90 90),(R u42 Z2334 42),Z3319⟩,⟨Z898,(R Z1743 u106 106),(R u122 Z2587 122),Z3575⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2788⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R u26 Z1386 26),(R (R Z2217 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨(R u7 Z703 7),Z4124,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1562,(R Z2380 u106 106),Z3359⟩,⟨Z937,Z1777,Z2647,Z3652⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3922,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1193,(R u71 Z1991 71),Z2818⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,Z1421,(R u42 Z2238 42),(R u64 Z3174 64)⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z1625,Z2413,Z3432⟩,⟨Z990,Z1823,Z2684,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3792,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1855,Z2712⟩,⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u26 Z1292 26) u58 58),Z2062,Z2891⟩,⟨⟨Z613,Z4081,Z613,Z613⟩,(R u26 Z1488 26),Z2299,(R u64 Z3275 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4162,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1687 u105 105) u113 113),(R Z2486 u128 128),Z3521⟩⟩,⟨⟨⟨Z161,Z3839,Z161,Z161⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2755⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,(R (R Z1372 u89 89) u123 123),(R (R u42 Z2143 42) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z670 70),Z4100,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1535,Z2339,Z3325⟩,⟨Z905,Z1748,(R Z2616 u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z2793⟩,⟨⟨Z516,Z4024,Z516,Z516⟩,(R u26 Z1390 26),(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z717 71),Z4128,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1571,Z2388,Z3376⟩,⟨Z947,Z1784,Z2667,Z3658⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3927,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,(R u71 Z1999 71),Z2823⟩,⟨⟨Z575,(R Z4047 u127 127),Z575,Z575⟩,Z1428,Z2255,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z778,(R Z4146 u127 127),Z778,Z778⟩,(R Z1635 u128 128),(R Z2432 u127 127),Z3439⟩,⟨Z1000,Z1829,Z2689,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1008,Z1838,Z2694⟩,⟨⟨Z368,Z3933,Z368,Z368⟩,(R u57 (R u26 Z1220 26) 57),Z2005,Z2838⟩,⟨⟨Z580,Z4069,Z580,Z580⟩,Z1457,Z2266,(R Z3237 u59 59)⟩,⟨⟨Z789,(R Z4151 u50 50),Z789,Z789⟩,Z1640,Z2465,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2723⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z3966 u50 50),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1339,(R u57 Z2076 57),Z2901⟩,⟨⟨Z625,Z4087,Z625,Z625⟩,(R u26 Z1500 26),Z2317,(R u64 Z3280 64)⟩,⟨⟨Z872,(R Z4167 u127 127),Z872,Z872⟩,(R Z1716 u50 50),(R u57 Z2505 57),Z3564⟩⟩,⟨⟨⟨Z188,Z3859,Z188,Z188⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2781⟩,⟨⟨Z490,Z4009,Z490,Z490⟩,(R u26 Z1377 26),(R Z2194 u59 59),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u70 Z679 70),Z4107,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1547,Z2357,Z3335⟩,⟨Z921,Z1760,Z2639,Z3610⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2801⟩,⟨⟨Z527,Z4029,Z527,Z527⟩,Z1408,(R u42 Z2227 42),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1587,Z2399,Z3385⟩,⟨Z955,Z1798,Z2677,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),Z1846,Z2700⟩,⟨⟨(R u1 Z379 1),(R Z3937 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),Z2045,(R Z2854 u127 127)⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),(R Z2271 u106 106),(R u64 Z3268 64)⟩,⟨⟨(R u1 Z802 1),Z4155,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1650 1),Z2474,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3816,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1884,Z2736⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3973,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R Z1347 u59 59),(R u57 Z2083 57),Z2908⟩,⟨⟨(R u6 Z635 6),Z4092,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,(R (R Z2327 u105 105) u125 125),(R u64 Z3284 64)⟩,⟨(R Z895 u90 90),Z1731,Z2583,Z3570⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3866,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z2785⟩,⟨⟨Z500,(R Z4013 u127 127),Z500,Z500⟩,Z1383,Z2203,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u7 Z695 7),Z4111,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1553,Z2365,Z3351⟩,⟨Z929,Z1773,(R (R Z2644 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3914,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u7 Z1977 7),Z2808⟩,⟨⟨Z553,Z4034,Z553,Z553⟩,Z1418,(R u42 Z2234 42),Z3158⟩,⟨⟨Z735,(R Z4139 u127 127),Z735,Z735⟩,Z1618,Z2409,Z3408⟩,⟨Z975,Z1813,Z2681,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1850,Z2706⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,(R u26 Z1274 26),Z2054,Z2859⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,Z1481,Z2280,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z821 65),Z4159,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2483,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z474,(R Z3977 u127 127),Z474,Z474⟩,Z1365,(R (R u42 Z2140 42) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z664 70),Z4097,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1532 u90 90),(R u42 Z2335 42),Z3320⟩,⟨Z900,(R Z1744 u106 106),(R Z2590 u113 113),Z3577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1132,(R u70 Z1944 70),Z2790⟩,⟨⟨Z507,Z4018,Z507,Z507⟩,(R u26 Z1387 26),(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u7 Z704 7),(R Z4125 u50 50),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1563,(R Z2381 u106 106),Z3372⟩,⟨Z939,Z1778,Z2655,Z3653⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3924,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1194,(R u71 Z1993 71),Z2819⟩,⟨⟨Z568,Z4043,Z568,Z568⟩,(R Z1424 u90 90),(R u42 Z2239 42),(R Z3183 u58 58)⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,Z1627,Z2415,Z3433⟩,⟨Z996,Z1824,Z2685,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3795,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z1860,Z2713⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3960,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R u26 Z1293 26) u58 58),(R u57 (R u42 Z2067 42) 57),Z2892⟩,⟨⟨Z616,(R Z4083 u50 50),Z616,Z616⟩,(R u26 Z1492 26),Z2301,(R u64 Z3276 64)⟩,⟨⟨Z845,Z4163,Z845,Z845⟩,Z1693,(R Z2487 u128 128),Z3524⟩⟩,⟨⟨⟨Z162,Z3840,Z162,Z162⟩,(R u70 Z1102 70),(R Z1904 u69 69),Z2761⟩,⟨⟨Z480,Z3998,Z480,Z480⟩,(R Z1373 u123 123),Z2170,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z673 70),(R Z4101 u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1538,(R u42 Z2341 42),Z3327⟩,⟨Z907,Z1749,(R Z2618 u59 59),Z3591⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3880,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R u70 Z1950 70),Z2794⟩,⟨⟨Z519,(R Z4025 u50 50),Z519,Z519⟩,(R u26 Z1391 26),Z2223,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z720 71),Z4129,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,Z2393,Z3378⟩,⟨Z949,Z1786,(R Z2668 u50 50),Z3661⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3928,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1202,(R u71 Z2000 71),Z2824⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1450,Z2256,(R u64 Z3219 64)⟩,⟨⟨Z781,(R Z4147 u50 50),Z781,Z781⟩,(R Z1636 u128 128),(R Z2433 u127 127),Z3441⟩,⟨Z1001,Z1830,Z2690,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,Z1839,Z2695⟩,⟨⟨(R u1 Z370 1),Z3934,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u26 Z1223 26) 57),Z2011,Z2839⟩,⟨⟨Z586,(R Z4070 u50 50),Z586,Z586⟩,Z1462,Z2267,(R u64 Z3265 64)⟩,⟨⟨Z792,(R (R Z4152 u50 50) u127 127),Z792,Z792⟩,(R u1 Z1644 1),Z2468,Z3471⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),Z1880,Z2724⟩,⟨⟨(R u26 Z433 26),Z3968,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1344 u59 59),(R u57 Z2078 57),Z2904⟩,⟨⟨(R Z627 u69 69),Z4088,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,(R (R Z2323 u105 105) u125 125),(R u64 Z3281 64)⟩,⟨Z875,Z1720,(R u57 Z2506 57),Z3566⟩⟩,⟨⟨⟨Z189,Z3861,Z189,Z189⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2782⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,(R u26 Z1378 26),(R Z2195 u59 59),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨⟨Z686,Z4108,Z686,Z686⟩,Z1549,Z2358,Z3337⟩,⟨Z925,Z1763,(R (R Z2641 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2804⟩,⟨⟨Z550,Z4030,Z550,Z550⟩,Z1409,Z2231,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z729 71),Z4135,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1614,Z2401,Z3386⟩,⟨Z959,Z1799,Z2678,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),Z1847,Z2701⟩,⟨⟨(R u1 Z382 1),(R Z3938 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1231 57),Z2048,(R Z2856 u127 127)⟩,⟨⟨(R Z601 u5 5),Z4074,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),(R Z2273 u106 106),(R u64 Z3269 64)⟩,⟨⟨(R u1 Z804 1),Z4156,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),Z2476,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z1886,Z2742⟩,⟨⟨Z448,Z3974,Z448,Z448⟩,(R Z1348 u59 59),(R u42 Z2124 42),(R Z2909 u128 128)⟩,⟨⟨(R u6 Z638 6),Z4094,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1522,(R (R Z2328 u105 105) u125 125),Z3317⟩,⟨(R Z896 u90 90),(R Z1741 u106 106),(R u122 Z2585 122),Z3572⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2786⟩,⟨⟨Z503,(R Z4014 u127 127),Z503,Z503⟩,Z1384,Z2205,(R u122 Z3092 122)⟩,⟨⟨(R u7 Z697 7),(R Z4112 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1558,Z2369,Z3352⟩,⟨Z931,Z1774,(R Z2645 u123 123),Z3645⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3916,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1187,(R u7 Z1978 7),Z2811⟩,⟨⟨Z559,Z4038,Z559,Z559⟩,Z1419,(R u42 Z2235 42),(R u64 Z3172 64)⟩,⟨⟨Z739,(R Z4140 u50 50),Z739,Z739⟩,Z1621,Z2410,Z3422⟩,⟨Z976,Z1815,Z2682,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1851,Z2707⟩,⟨⟨(R u65 Z396 65),Z3952,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u26 Z1275 26),Z2059,Z2888⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,(R u26 Z1486 26),Z2287,(R u64 Z3273 64)⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),(R Z2484 u128 128),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z475,(R Z3978 u127 127),Z475,Z475⟩,(R (R Z1370 u89 89) u123 123),(R (R u42 Z2141 42) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z667 70),Z4098,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1533 u90 90),(R u42 Z2336 42),Z3321⟩,⟨Z902,(R Z1745 u106 106),Z2594,Z3578⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2791⟩,⟨⟨Z510,Z4020,Z510,Z510⟩,(R u26 Z1388 26),(R (R Z2220 u105 105) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u7 Z706 7),Z4126,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1565,Z2382,Z3373⟩,⟨Z942,Z1780,Z2656,Z3654⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3925 u50 50),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,(R u71 Z1994 71),Z2820⟩,⟨⟨Z570,Z4045,Z570,Z570⟩,(R Z1425 u90 90),Z2243,(R u122 Z3201 122)⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,Z1630,Z2419,Z3436⟩,⟨Z998,Z1826,Z2686,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3799,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1866,Z2719⟩,⟨⟨Z421,Z3962,Z421,Z421⟩,(R (R u26 Z1294 26) u58 58),(R u57 (R u42 Z2070 42) 57),Z2895⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,(R u26 Z1493 26),Z2302,(R u64 Z3277 64)⟩,⟨⟨(R u26 Z847 26),(R Z4164 u127 127),(R u26 Z847 26),(R u26 Z847 26)⟩,(R u42 Z1695 42),(R u57 Z2499 57),Z3540⟩⟩,⟨⟨⟨Z163,Z3841,Z163,Z163⟩,(R u70 Z1103 70),Z1905,Z2762⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,(R (R Z1374 u89 89) u123 123),Z2185,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z674 70),Z4103,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1541,(R u42 Z2346 42),Z3328⟩,⟨Z913,Z1751,(R Z2619 u59 59),Z3593⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u70 Z1951 70),Z2796⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,Z1395,(R u42 Z2224 42),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z721 71),Z4130,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1584 u127 127),Z2394,Z3380⟩,⟨Z950,Z1789,Z2674,Z3665⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3929,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1204,(R u71 Z2002 71),Z2833⟩,⟨⟨Z577,Z4064,Z577,Z577⟩,Z1451,Z2257,(R u64 Z3220 64)⟩,⟨⟨Z784,(R Z4148 u50 50),Z784,Z784⟩,(R Z1637 u128 128),(R Z2434 u127 127),Z3445⟩,⟨Z1002,Z1832,Z2691,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2281256 ok2281256)
