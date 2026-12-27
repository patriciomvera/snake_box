import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478987 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8121147495) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 17046839422) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 52232909938767)) (node (node (lf 1695879) (lf 572022031244836926) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 127558718357668)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4353710855362368028694) (lf 7315497035) (lf 16040960235)) (node (node (lf 2214846487) (lf 1187975) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 522468139813339156) (lf 132507192058031))) (node (node (node (lf 172037) (lf 4722911483303528562776) (lf 172037) (lf 172037)) (node (lf 57728185999399) (lf 12080021544) (lf 57728185999399) (lf 57728185999399)) (lf 106115691421857) (lf 17114587295)) (node (node (lf 1812111379) (lf 14167680482238421401664) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 128656283091016) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 130857454854310)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558569) (lf 1695823) (lf 68727060930605)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 122060287959190) (lf 62129856946281))) (node (node (node (lf 40134926082057) (lf 2072763) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 105565196386356) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 122060556402896)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 131956025983066) (lf 3557187603) (lf 3557187603)) (lf 119311039013061) (lf 62129454227529)) (node (node (lf 50031738707987) (lf 327685) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719541) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 12953329817) (lf 17046757502) (lf 12953329817) (lf 12953329817)) (lf 1564735) (lf 16711885015) (lf 132507191877809))) (node (node (node (lf 1286277) (lf 576529479565541436) (lf 1286277) (lf 1286277)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 1876069)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 4279896855820162596884) (lf 136355146301546) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 113813212455107) (lf 132506789388489)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 55528894341157) (lf 14362484822) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 999920078253801626) (lf 974899)))) (node (node (node (node (lf 1204357) (lf 8523800663) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 102264782405656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 927837191354318982) (lf 140203773386943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 61029942616103)) (node (node (lf 18143619768329) (lf 3342663) (lf 18143619768329) (lf 18143619768329)) (lf 101717107859607) (lf 7315497029) (lf 68727060930667)) (node (node (lf 6375596059) (lf 1105960) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 48934106488855) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 4722911483302723125304) (lf 1220741) (lf 1220741)) (node (lf 2066251531580122365960) (lf 13422362664) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171377) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 139651399532616) (lf 62126769446953) (lf 62126769446953)) (lf 3837319124235667931144) (lf 1908841)) (node (node (lf 119307280490633) (lf 3178881) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 6375989319) (lf 110016824881924623227781164)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 1777753) (lf 70926084186161))) (node (node (node (lf 684626317392527492) (lf 1925339) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 122060287901856)) (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 12214255621) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 12396576851988690042896) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 1187880) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 136903762043033) (lf 1085498367919587536))) (node (node (node (lf 1679517) (lf 16980353213) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 1026930679425286276) (lf 4280131071041755430980)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 1080992019110461640)) (node (node (lf 10805813403) (lf 15704342533) (lf 10805813403) (lf 10805813403)) (lf 270248416591036442) (lf 679955) (lf 61030076833839)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 6241869853) (lf 531488534281470002)))) (node (node (node (node (lf 1335431) (lf 7986667575) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 119856968712216) (lf 127005875364007) (lf 127005875364007)) (lf 70922862469153) (lf 14967070935)) (node (node (lf 401425) (lf 70927023841345) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 4353900032388126785574)) (node (node (lf 3246879176145877778452) (lf 3277151) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101167352037526) (lf 15906480331) (lf 59930565189709)) (node (node (lf 3468267126628559306774) (lf 12214919222) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723570810909) (lf 4353854988144777773078) (lf 140203773452495))) (node (node (node (lf 188423) (lf 16712007864) (lf 188423) (lf 188423)) (node (lf 3837174995301750325256) (lf 15435874344) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7121298999747529801888) (lf 14967087265)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 128657222615126) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 14966989007) (lf 132507057873069)) (node (node (lf 10625612834976808796176) (lf 15704580202) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100905971885) (lf 66526426882121) (lf 4722875450107926020144))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530236715075) (lf 6778806339)) (node (node (lf 810733705035423876) (lf 3293455) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638579221) (lf 138553766936676) (lf 31339638579221) (lf 31339638579221)) (lf 8560262138234951729288) (lf 66527500509225)) (node (node (lf 120407194820755) (lf 12885426181) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 132505178595533) (lf 1957999)) (node (node (lf 93469629776035) (lf 12215001142) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 136903761928345) (lf 1085498367650955440))) (node (node (node (lf 385041) (lf 70927023726687) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 43435608825923) (lf 4280131069392286416932)) (node (node (lf 118208171548823) (lf 3309863) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524820) (lf 139654889193596) (lf 103366442524820) (lf 103366442524820)) (lf 129207314800843) (lf 1925227)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 6107586579) (lf 69826438291503)) (node (node (lf 1026915284114751620) (lf 15704662122) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117047) (lf 8389369885) (lf 8121131061)))) (node (node (node (node (lf 1597603) (lf 70926621139001) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 4722659250934043246624) (lf 14967038159)) (node (node (lf 1450129) (lf 70926889590897) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 3309933) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 14832738501) (lf 68727060930661)) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 122610110881943) (lf 8855513644349823500462))) (node (node (node (lf 1237127) (lf 136904768684216) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 16912449576) (lf 58827831894059) (lf 58827831894059)) (lf 869299194036617376) (lf 14832836817)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564863632) (lf 139652339056726) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 128107132035271) (lf 66527500755017)) (node (node (lf 7969822190145161560200) (lf 1089553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 16040714443) (lf 139104396091621)) (node (node (lf 12953329823) (lf 16644104312) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697948) (lf 5973286937) (lf 132507192107217))) (node (node (node (lf 9887797121271134814212) (lf 70926889361469) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 105565330604086) (lf 3288703013) (lf 3288703013)) (lf 6778593349) (lf 6913024035)) (node (node (lf 30238650343447) (lf 3211543) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 136354877866086) (lf 31339638464533) (lf 31339638464533)) (lf 58829979623499) (lf 136905372803303)) (node (node (lf 981886983818403986) (lf 14362001413) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116994424628740248) (lf 14027432137) (lf 62129856929839)) (node (node (lf 55528894275619) (lf 12886089792) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 52233044189211) (lf 958547))) (node (node (node (lf 1433745) (lf 576530579211534398) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3211569) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 1053962173263995074) (lf 495455339820105802)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 522468140216107076) (lf 132507192090831)) (node (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 16980353229) (lf 958565))))) (node (node (node (node (node (lf 548869) (lf 8121147479) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 10200875032) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 69825364451415)) (node (node (lf 1433759) (lf 17114718431) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 7896026205551489900678) (lf 3227973) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4353710854812276670486) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 10200743943) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 522468140215992340) (lf 140203907735759))) (node (node (node (lf 303109) (lf 4722911483303528562744) (lf 303109) (lf 303109)) (node (lf 57727112241161) (lf 12214255656) (lf 57727112241161) (lf 57727112241161)) (lf 106115691389105) (lf 122610245099727)) (node (node (lf 3422724115) (lf 14167680481138641338432) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 3252619) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558553) (lf 5436465223) (lf 68726792429645)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 118761685827734) (lf 62129856946257))) (node (node (node (lf 79790579942186610048679940) (lf 2089195) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 999920078052524192)) (node (node (lf 86321931657363) (lf 3260685) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 1089576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 1712209) (lf 139104127590605)) (node (node (lf 7084274890716363292816) (lf 10200743953) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 14564384921) (lf 132507057856689))) (node (node (node (lf 1417349) (lf 563013732344234044) (lf 1417349) (lf 1417349)) (node (lf 3984766962290204688420) (lf 126456051843126) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4279914870218672078868) (lf 138554169589866) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 279256166205636650) (lf 712787) (lf 69826572574767)) (node (node (lf 88253503491431971867082756) (lf 14630469649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96111964126363120197550110) (lf 1810525) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 105563317338136) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 69825364418639)) (node (node (lf 1187857) (lf 140203706269886) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 31338296188951) (lf 3342667) (lf 31338296188951) (lf 31338296188951)) (lf 105015642742935) (lf 3984911095072614334532) (lf 62129722712141)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 47834326425623) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 4722911482203211497528) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750325284) (lf 14362001448) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557171361) (lf 9371950412022486253726)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 119861129461846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3837319128084159971336) (lf 62129454243941)) (node (node (lf 119309428007061) (lf 3211649) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 7449862223) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 15435874311) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 5973401673) (lf 4722875450107926216784))) (node (node (node (lf 900799099506311300) (lf 1925307) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 120960776274080)) (node (node (lf 702645114753925252) (lf 3211535) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840787) (lf 128658162139236) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 12396716465226540220432) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 12080021521) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 16711885001) (lf 1085498367919587504))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 4280131071041755430948)) (node (node (lf 100615582834835) (lf 3227941) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 139654083887216) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 1117020816129425608)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 279255615845777434) (lf 6107619411) (lf 69826438324303)) (node (node (lf 125906229436579) (lf 15435874321) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117051) (lf 68725718605901) (lf 8389599349)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 125354526933016) (lf 819750800901554310) (lf 819750800901554310)) (lf 2398355985748246003744) (lf 14967070927)) (node (node (lf 663569) (lf 70927023808625) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 4353927054535982366758)) (node (node (lf 3246879172297385738248) (lf 3318163) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 855785096552431766) (lf 14027432133) (lf 59930565189677)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 4353827965996922093590) (lf 140203773452463))) (node (node (node (lf 319495) (lf 16711876792) (lf 319495) (lf 319495)) (node (lf 3837174995301750308872) (lf 15704342568) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 869299194305118384) (lf 14967054545)) (node (node (lf 1677893651) (lf 3326211) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607917) (lf 131955757547606) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 7969822190145161576596) (lf 1106053) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638497305) (lf 16040730831) (lf 139104127639781)) (node (node (lf 88521357631641) (lf 16107044871) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 48934106505241) (lf 4722875450107657584688))) (node (node (node (lf 237573) (lf 70926889558125) (lf 237573) (lf 237573)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 6778560579) (lf 6778806307)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 139653278580836) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769480) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 12885991488) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 14027448521) (lf 62129856929895)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 1117012018962432152) (lf 1085497268139327664))) (node (node (node (lf 647185) (lf 70927023726655) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 4280131071041755185188)) (node (node (lf 118209782161559) (lf 3195179) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 6241853509) (lf 110620845065368920025317422)) (node (node (lf 1026919682161262724) (lf 16107044881) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 140200686117039) (lf 14832853197) (lf 8389566565)))) (node (node (node (node (lf 873787397950718084) (lf 70926621122617) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 136349643374616) (lf 31338833174565) (lf 31338833174565)) (lf 4722659249834531618848) (lf 17114587351)) (node (node (lf 1712273) (lf 70926889590849) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 84122774184073) (lf 3342701) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813353) (lf 15906480325) (lf 62129722662989)) (node (node (lf 10671579287) (lf 13422362631) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 119311441649815) (lf 9372026984762365821102))) (node (node (node (lf 1368199) (lf 2089213) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 17046683688) (lf 58827831861283) (lf 58827831861283)) (lf 869298094524989600) (lf 14832836769)) (node (node (lf 1946361877) (lf 3227913) (lf 1946361877) (lf 1946361877)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (lf 114912455614601) (lf 66527500754985)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 14966972615) (lf 132507057823949)) (node (node (lf 106113677893785) (lf 16912449543) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 8120901657) (lf 132507192107185))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 6778626117) (lf 7181459523)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 2213861519564692815892) (lf 138553901154406) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 58829979639883) (lf 132506789404873)) (node (node (lf 981886983952621714) (lf 14362386518) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998273120780440) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 14967087323) (lf 958515))) (node (node (node (lf 1695889) (lf 576530579211403326) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3260721) (lf 118209782210711) (lf 118209782210711)) (lf 4353710855362368127014) (lf 1053962173398212802) (lf 495455339820105770)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 414379549733191700) (lf 132507192090799)) (node (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 16980353181) (lf 7852564533))))) (node (node (node (node (node (lf 286739) (lf 8121147447) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548574) (lf 52232909938719)) (node (node (lf 1695903) (lf 17114718399) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 7896026205551422750854) (lf 3342661) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 7315529805) (lf 1941613)) (node (node (lf 6375612447) (lf 10201653272) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 1761367) (lf 140203907735727))) (node (node (node (lf 565253) (lf 4722911483303528431672) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 12482723880) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 122610245099679)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672361) (lf 136352864600136) (lf 62125695672361) (lf 62125695672361)) (lf 57729259987013) (lf 1071984270166769830)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023607) (lf 6376005711) (lf 68726792429613)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 999917878962077846) (lf 70926084202545))) (node (node (node (lf 79791760533807327459983364) (lf 2089179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 117659824472116) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 122060556402848)) (node (node (lf 99516071190675) (lf 3293453) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405347) (lf 138553095848026) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 87421711769747) (lf 12080021509) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 1335331) (lf 10201735192) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 136903762043081) (lf 132507057660081))) (node (node (node (lf 1679493) (lf 16980484317) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 59930430971973)) (node (node (lf 84023517438318590189256710) (lf 3211553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4279914871868140847124) (lf 139653681234026) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 279256166205636634) (lf 745555) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 6241869901) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 7986798679) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 109961363914776) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260921) (lf 69825364418591)) (node (node (lf 139273) (lf 70927023841401) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 4353927054535982596166)) (node (node (lf 48930482233367) (lf 3178833) (lf 48930482233367) (lf 48930482233367)) (lf 104465954168998) (lf 13758980293) (lf 62129722712109)) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (lf 68723839311901) (lf 65426780905495) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 136904835801273) (lf 1613957) (lf 1613957)) (node (lf 3837138962656239321096) (lf 14630469672) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115557105825) (lf 14967087321)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783085) (lf 125358687682646) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159954952) (lf 66527500755045)) (node (node (lf 119309428072601) (lf 57349) (lf 119309428072601) (lf 119309428072601)) (lf 35737953542185) (lf 14027448523) (lf 139104396091627)) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 8120901719) (lf 4722875450107926216752))) (node (node (node (lf 237585) (lf 1794235) (lf 237585) (lf 237585)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 6913040483)) (node (node (lf 810731505810817156) (lf 3244303) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 131956697071716) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 12080783412) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 14564270233) (lf 8892402629997261095088))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 139650191573046) (lf 12685025453) (lf 12685025453)) (lf 1026932878649892996) (lf 3984965149814424109092)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 1117024664621465800)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 12819341499) (lf 5839151171) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 15436226662) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 68725718605853) (lf 8121131109)))) (node (node (node (node (lf 1335443) (lf 70926621139049) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 126454038577176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4722659250934311747632) (lf 17114587355)) (node (node (lf 1187977) (lf 70927023808577) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 4353927053985891008550)) (node (node (lf 3246879176145877778440) (lf 3342687) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 104465886920854) (lf 14832771277) (lf 68726792478797)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 4353854987594686316566) (lf 9372026984762366017742))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 16107044904) (lf 1400875) (lf 1400875)) (lf 869299194305118368) (lf 14967054497)) (node (node (lf 1946329107) (lf 3350935) (lf 1946329107) (lf 1946329107)) (node (lf 864788446912544912) (lf 136353804124246) (lf 864788446912544912) (lf 864788446912544912)) (lf 110514274869385) (lf 62129454243913)) (node (node (lf 7969822186296669536392) (lf 139269) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 13893198023) (lf 130307900350669)) (node (node (lf 10805829789) (lf 16107233392) (lf 10805829789) (lf 10805829789)) (lf 7084401006900703232156) (lf 66526426882073) (lf 4722875449008145956912))) (node (node (node (lf 368645) (lf 70926889492573) (lf 368645) (lf 368645)) (node (lf 4094009387) (lf 139650057355316) (lf 4094009387) (lf 4094009387)) (lf 5167980613) (lf 7181492323)) (node (node (lf 30238247673875) (lf 3227925) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661834773) (lf 128658296356966) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 13422362629) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495992472) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148527) (lf 1794139) (lf 974965))) (node (node (node (lf 9961593105864873607174) (lf 70927023595583) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 1053955576194228418) (lf 59930565173291)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 6241853461) (lf 132507192090855)) (node (node (lf 1026919682631049348) (lf 16107315312) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200686117023) (lf 16980353243) (lf 1024117)))) (node (node (node (node (lf 1089541) (lf 70926621024313) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 138548666662936) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 14967038111)) (node (node (lf 1204243) (lf 70926889525313) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 131407143297191)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 15906611405) (lf 62129722662957)) (node (node (lf 12819095707) (lf 13422878792) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 122609976533143) (lf 9372022478413690945710))) (node (node (node (lf 1630343) (lf 2072811) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 14832771233)) (node (node (lf 3556974613) (lf 3178765) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 128107668906183) (lf 57731273269289)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 16040714439) (lf 132507057823917)) (node (node (lf 10805813401) (lf 16912539772) (lf 10805813401) (lf 10805813401)) (lf 9298010295745849426076) (lf 66526426767385) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 576529479565672540) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 117659958689846) (lf 4094009381) (lf 4094009381)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 4279914871868140961828) (lf 139653412798566) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 1116998273120764056) (lf 16174948557) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 13422960712) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 14832853195) (lf 974947))) (node (node (node (lf 1302663) (lf 576530578674532414) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 129757943210180)) (node (node (lf 6715326495144419672198) (lf 3277117) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4353710855362368126998) (lf 1679437) (lf 495455339819909162)) (node (node (lf 8117414157133615939732) (lf 1187847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 522468140216107028) (lf 140203907735783)) (node (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 1135028616763637916) (lf 958517))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523800679) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 69825364451407)) (node (node (lf 1695919) (lf 17114587327) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 1892455)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 6241755205) (lf 62129722712165)) (node (node (lf 4228112411) (lf 327687) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 52232775721031) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 4464643554372395663416) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 12885426216) (lf 57727112224777) (lf 57727112224777)) (lf 106115691323553) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 138551887888456) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159971396) (lf 130857387475110)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 31339772715033) (lf 7449747535) (lf 110016382146554406048989228)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138605) (lf 122060220711062) (lf 62129856716849))) (node (node (node (lf 79791760605864921497911300) (lf 2089147) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 122060556337312)) (node (node (lf 99516339626131) (lf 3326221) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 139652607492186) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 2617548835) (lf 327697) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 119311441666201) (lf 132506789224625))) (node (node (node (lf 1417373) (lf 16980484285) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 59930162274341)) (node (node (lf 84023517546408279781031942) (lf 3277089) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447589) (lf 136355548954736) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 1117024664621465828)) (node (node (lf 6241624093) (lf 15436128358) (lf 6241624093) (lf 6241624093)) (lf 279256166205571098) (lf 680003) (lf 61030076833871)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 8389369947) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 117657945423896) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 12913148743045081579550)) (node (node (lf 270353) (lf 70927023841393) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 4353927054535982596134)) (node (node (lf 48932092846103) (lf 3342673) (lf 48932092846103) (lf 48932092846103)) (lf 104465954168982) (lf 14832738507) (lf 68726792478821)) (node (node (lf 6375858207) (lf 12214255623) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 4353854988144777773126) (lf 140203773485231))) (node (node (node (lf 73735) (lf 16712007896) (lf 73735) (lf 73735)) (node (lf 3837174991453258285064) (lf 15301640232) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115288670369) (lf 14967087313)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 126458199326806) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 14027448519) (lf 132507057873101)) (node (node (lf 10625473221738958618640) (lf 15704342535) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472861) (lf 5973401625) (lf 4169459615997977296944))) (node (node (node (lf 368657) (lf 1144052859522465978) (lf 368657) (lf 368657)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4899512387) (lf 7181475939)) (node (node (lf 810733704834072708) (lf 3260687) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638579237) (lf 136354743648356) (lf 31339638579237) (lf 31339638579237)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 14027448525) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 12214255633) (lf 11476983971) (lf 11476983971)) (lf 69823350956087) (lf 16711884953) (lf 1085498367919390896))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 4280113054993776934948)) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366442524836) (lf 139654620758136) (lf 103366442524836) (lf 103366442524836)) (lf 129206509461699) (lf 1117024664621449416)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 6107586627) (lf 69826438291535)) (node (node (lf 810742502000967812) (lf 15704342545) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372703) (lf 8389369933) (lf 991349)))) (node (node (node (node (lf 1597587) (lf 70926621139033) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 128653061865496) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4722659250934311747616) (lf 14967070879)) (node (node (lf 1319057) (lf 70927023743041) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 3246879176145877762056) (lf 3309923) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1515577) (lf 15906513101) (lf 68726792478765)) (node (node (lf 12819112095) (lf 12885426183) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 122610110881991) (lf 9372026984762366017710))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 16643981352) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305052832) (lf 14966988961)) (node (node (lf 3556941843) (lf 3178761) (lf 3556941843) (lf 3556941843)) (node (lf 1080961229026328720) (lf 138552827412566) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 119311039013063) (lf 62129454243881)) (node (node (lf 7969822190145161576584) (lf 1187845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 14966972619) (lf 130307900350637)) (node (node (lf 10805829785) (lf 16643981319) (lf 10805829785) (lf 10805829785)) (lf 9298023808194401697964) (lf 8120901705) (lf 132507192107241))) (node (node (node (lf 368669) (lf 70926889492541) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 102266795671606) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 47830433718291) (lf 3162391) (lf 47830433718291) (lf 47830433718291)) (node (lf 29140480991253) (lf 131956831289446) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 128108608659657)) (node (node (lf 981886983952629915) (lf 13422862408) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116998273120780468) (lf 16174948559) (lf 62129856929871)) (node (node (lf 55528088969251) (lf 12885426193) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148511) (lf 52233044189259) (lf 958563))) (node (node (node (lf 1302673) (lf 576530579211534430) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 130307766132901)) (node (node (lf 118208171532435) (lf 3178801) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 1053962173398221003) (lf 61030076801067)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 5973254165) (lf 140203907735787)) (node (node (lf 1368103) (lf 16643981329) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 14832853149) (lf 8389566517)))) (node (node (node (node (lf 73733) (lf 70926620893241) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 139648178307096) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 17114587343)) (node (node (lf 1543675923) (lf 70926621089857) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 130857454854342)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 122060287959238) (lf 1974385))) (node (node (node (lf 1122313) (lf 2072795) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 14564335777)) (node (node (lf 3557007381) (lf 3195149) (lf 3557007381) (lf 3557007381)) (node (lf 3557187619) (lf 128657491050586) (lf 3557187619) (lf 3557187619)) (lf 128106595147913) (lf 66528037642341)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 16040845519) (lf 139104396091597)) (node (node (lf 12953329821) (lf 17046683655) (lf 12953329821) (lf 12953329821)) (lf 9298023808193998979228) (lf 14564384969) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 576529479565672508) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 106993846205060452603936802)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 4279914871868140961812) (lf 131957099724906) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 1946378261) (lf 14630821978) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 16174948553) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 14362001425) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 14967070875) (lf 974931))) (node (node (node (lf 1433735) (lf 4722938504900890050622) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 129757943210148)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4353683833214512447510) (lf 6241755211) (lf 495454789460115498)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 522465940790083604) (lf 132507192058063)) (node (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 1826911) (lf 8523817079))))))
set_option maxRecDepth 524288 in
private def p2478987 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c4bc8ba50fbe15fa5cfc40f12e20cf408788fb8ffe2e7a457c10f0a4f1ffc412410b8a4a149a02ac40f12e21fbc069810f081e25c402a89791742307c4a8832b100a2564010801f022e186c412882711321aa44b688af02162592457c77d11160fcc5d386a0821706a41958805104a209c44c86b912da25542af8b6a80ab043c207897101b2307c1958959020e24dc497805500a624d4010801f003a045c611889312da06c447388af11f625040248bbb12ca30945d581fd0556042a612c6a90da225542df855f091a134a611c40f12e20cac0878be0983f1fbc60f8975184620ec4bc4c23865620145cf4c1f86562f8a606c39505dd2eee1008bba97c32014412491586562f82469c915116b01d445a88d297a30af45cb440f881e03744a480d3021e041c5e889450ffa2f2a5e8cbd112ea1fd45e54b5d8fee2d725e6c3c110f5103e4ac8bcd081d2f764b28b8912c12f362e08bb9862e20ca207c9590b82103c4a88bfd128a2e0c4a482bb17ba2f32207c95901a6103c5d68978881f034c087895917720f041e7894917fe103a5dcc833105e2ee43ea87db0ffa1fe44a28961068a1b544a48941166a2592605c4450931103e18a840f12892d864038b6097eb0d1441a410f981a043c5fa4bf78e7601b25f8c6bb10452fbe3ff887a96c31dbc43b410f92b216a45b08951170625242d4810f17ee2f325dbc75b10ed2d860878b61129216a46058c1e881f07dc4a080230042007c114840f05b52d864ac8b6107860f3c4a6884712f12d862d480d317de25e45b08bf112ca16e44aa882f0dca25b45db89409843224443d4bef8b5220bc5f7889712da1b9460f4bef901616a45f78c1f8b7225525dbc023003e2edc154822c983b0e2420b4b89804a008c5c44c1b8e7e1f4a60cc73b0fa52fce39f8bf2982f0fc45d84c158eb6304e326868c982311ec339c64d0d2119b633687d70ce5303e1f2830e97a32f145e88bca981b03744a485a90b6a16cc087897112aa302e011801f106620bc1a486a90dca25044a8896d18130aa41194c078a7a1f42602c48d0d3d300e14b80889803181c3b5888097ff0d1441945278a4e21da5fec34f10652fee2ff887697732ee44ae8bf98c2216825fbc5bb16c225c25fac5bb12e12f760118021106620bc1a78945128208044b286d517b92fc62d48bf097e71d040364bcd8046007c41786a917992fc62dc89550c362fa25f7c82f0dca1b744b6896517db1d6c43c4beb8dca20ba5f4c48d0b492f9e3b2869497cb0b0c17d4b618b7225540fb8b6112ca08044a04be3900a226c5ef4be1900a2f7a2c1c87b0a5621e22bdc57b0fb2160a5efc7eb1049237e49388de97bb25843fd82e097b71fc44124bd98db208525a5c937125e0fb41f78089003a0eac1a0843b05de0c4413581cb03e20adc10a87390aae1b4c5a587c897af1d8443b4bd587560d0421a4bd3900620925e8c92f003a2d9c1a2829710621fe44b086d5042a00540e582ef05e60ecc0654bcf8c0621ea5e6c22f12812f2e0128021178d2f263c185570f9d2f1e2b1857e978b0d141874bc386f221825e0c74500d92efe0e6824a977b124c2d34bbb8d762eaa5dcc02500422dc25dbc6a90d7a25542e2882e976b008c01082bb05c12ece2ff85a097630d041874baf8abe19225d6c61b0b412eae011801f045d2ea631285a6974f24dc4978ba70c4e18a40444ba7926e24bc2d384950d3a02241fa888a974b2c145d1c89b174320ec4ba4b9f912a20925cec02300420b6a5cdc5ff11012e661d6806c972f008c01082e0972b22544144b9388de12a25c8c89310512e3e3f68826971b1fb43374b8b88f21a325c4c64d0cdd23be49188ee970f0d2441842e58ffa0b8216dc2db0fb60b925c2c7e105c12e0e1a4883297031b544174b7b88fe163c295868c96f311bc2c7410b92ca07dc08580dd12b22de43548b7b16fa25c25bfc34f10612df62e0882e96f71aa43688955091a1a8a5bcc023003e08ca483c923120d2dde3f7882696eb20342b5860108fe163a5b9c34116d12dc62b2857e96df1b5c3514b6d8efa1f425b5c5bf0c3619225b4c3ab08752d9e1a2831096cb17045b1c6d9105d2d8624686dd0d452d7e3f8882696bb0af41bf82dc96b722344114b5985760c6c1704b578ff211643374b558c9a19aa5a9c5cf10652d462b287e8969f1a0433f851b0e7a01b25a6c6810cfe146c2334b458a7a2d125a5c29b0efe02225a4c88d168f1ffc43c4b45853602225a1c7f70712224442f4b4184021a3a59fc7070cd12cf6589800696770c944114b39815e15f259bc0dd05f92cd610082fa966703742c84b318b5615e2597c1ef0d052c9e00381e1164d232e2e385a2917f232c455c059115622fa596c7530d1d22964528006965702dc05f8b29800e2c9e02c88a5124a22f2592c6bf0cd52c8e3f882dc96431acc4104b1f90162c761ec887896371c6458cc38910bd2c5e246859e962b20343464b1380ea22a449388ca9623232c03a4b0f827602bc056482b85861fa2414c82b0faa20a2586c0f30b452c2e3598b099002208a583c7ed0d7e208a582c7ef10492c0e52586b3149d2c061988a5895ff2bec52c8afd8676288a57dc329064a289a57ccaf714b20cc451e4af7863e0c945204af595ea2b3c56c86ab15cd2bd657a8ac90d662b3257ac6ad0d7e2b5a579c7ef1041) (ReplayFast.packedGroup 6 0x1a9a64fc20f0d4531ee31586469893178c2be4b258aca15f24bec7ed164924de23d81098eca1a32045c97d13f231ec04589c903be27342d48937015e17044f08109138a17444ee87f917b3158c112c4590afd04264ec89c9126e02bc2e089e103a616a403c898100b624ec0838339198e034c06e82ef13a20dc45b3830f03ee0f0441886a9044a042411882a9019627d400a8bd8844b0ce408b8225082524de0e982f2811731ec4ec808b12fa27e418b8ca1139a0d141a889d1138a24dc4ea83c305860bf406e8cb8926f25f44fc8ca1139a0d444e2834513a22724416831703a633044f080dd198e02bc17a8c49089a24dc64f4cc78b52044c0208cc6989327c45b6864f0cc202641d089fd18921fcc4fa86c30cd133064be85c113f131ee4be89f918f60d3c6604c7b92fa27e463d86a9106131ee4be89f9106227c40e9897d13f2022c4e481df139a30344ea86610132025c02f805d087610e41d583c113fa1d3c3878c7b0db227d4665875514020fc44e882c3199a0bf42e085cf13c203744e24ccb8782332c66789d107e228044478878999f0b0c17d8ccd864e173c4e24ccb8782086c10c87ad111e28041f885c10b9e27444f089c519930374659c2c305f931ee4be89f91392022c4f8864f0136026403d807913da31ec4fa87cf0ea21e7434783f10402274263dc6610f3e172c374408b92fa27e40e989f11966022c4ec8c7b19832734650c1df139131ee3ea864f069e31ec4f08ca105de0eac63189fc98f7026404b8811101231ea045ccb312fa27e466089f51392022c663c5cb13b916361a282ee811707740eb85a90b82173c4f089c508b2010425484ad196216342a3808b0672044a660c97d13f2329c65cc5c113c132ce4be89f9196627d465389e10b8a277436489c899671b0c4e4497d8b5232cc4ec8cc113fa226c66289ed198e1ffc65c897d1401331e3f68cc3104133163f688010d5a2082660c5a91966276466087ed198632e44134cc38d8e2722660c7ff197f20ec500497d90521aa435f897c99730cec4e44cb3996632e44e44cbd87820f6421b839b13a932ee3b2868e99731fb404c809703be1b1c4e683ab1972209c18b843a99730eac04c8097100a274465bc341087532ce04c809713fa27240ef8cb3139a1ffc4028a0113a20fc41a08438996b0cfc4144cb38fda026404b86c7104e208418b8329111a31ea22bc4570cd132c62288473095132be41f862a995b1c3c42f4cab84021a42654c64f0e22116c3344c7d8db220c25b6c09b01321c143838c7c92fb2db44fa49378ac616a404d8095105a0d1426789d108de20442c9408b92fa24dc04580b301762ca2653c809101a28044f68ca58db22db2651c0dd022932862e28c9f88b2277264ec7ed0c9e1c1c35f86689153249c45448bf917e01d264dc46f0b25326606e8592992f02cc0894c9585760bf2649c0b905bd2f1e05e8bc6992320044134c8f86620af41b98b2296db026c04c8b6c917b22f402c4c8d8bfe191a645c64f01360264382870713ea1f4c3be86a90d1a27b2644c37110c1321e1bf8860990b158c641c0bd0af9229e19e8824914b229c4524c8188f6163a63fcc7913a131f63e989f498f727445008c7987e210e263bc3891136218263ac33516bd31ce05e82de98e31c3c6364c6f8e122172636c4590cd1247e03a877311a2244c48f48cb81e6232a635c897079221f2634c7e10faa319e05e81df06660b82632c64f18c71c3c33443b9888e143423543b78772019c1db4c198aba30625ccc3af1731318628b85130cf9317e3c0820d0d41317636786b7154a123456c4c29892a30a262dc51d00da17ec3a74c598a32119a62bc49318aa1a7c2d387810efe03ec0444c558032124c34f86a30f02084a629c5c1155931462e585c11531313e28c846a987f30fc6278a290d862a72627c6cf0d8228ba626c7810fa1312e04b809b13c217043244c4980ba017c04d874f0fa5311e55486c915a530fe61f8acc988b1aa4015802d12ae1b24621c68112c531061998041022d30fe55186c9146930f661e8a9f0d9228c261ec6af0d6228a225bc5a1096e169a61dc3f30f0a222a61cc5cd0c9130de1d582f0986b122c34f4c338efa1a7a618c6190c8130be36d86a0985b1f4c14787c89857186424485a498531dfc34f4c278fe2208a612c6a91045308e3a88876983f16a44144bdd9006208a5e5c6d110512eee4b4870f12c12ed6363882297570f3c43c4ba78d9a208a5d2c35110612e8e3ad80529743172441a4b9f879e0bea47fc80b11fd2e1623d8690926b0d4441a492d86a220ca47fc3cf10f523ee35486d90dbe2f7246bc1a9026d0f8e03a83e3119e247447f48af8a9e147a207c1a9022d000620789710fde0002087c3c910f50006000810f1795015640186550d66014e23d868c8003043c207897100aa22bc47d833700a624d4010801f000224b408b818111ad23ee19b87f111f625e45c28ba316952e16011802117092d2e19b8bda91f70cdc3f888fa915f103c4b883370fe22ed202ac40f12e21fbc207897100aa0cfc4a04055881e25c402a8949173e2544069894517620fc44bc810f0042007c457888d12ea045c0d48b4a915f103c4b8805512922e7c4a880d3128a2ec41f888af12f1235e07381b111ae24944714b9f881e25c43f7840f12e20cf408780250042)) (q (ReplayFast.packedGroup 6 0x1ffc5b9809b01321ce467f87d299f71ffc4134ce9879221e25b4c5a919b521ae2d489e50bc615ac43589f90b9627745b489e9197f1fe466d4b6990d627e402f805b0bfa173c4e285a913ca33a43ea87fd139a2da44ec8cbf0ad6180c59989d1068a20c436f86d513ea27b444b8bb699d321ac4fc805f00b617f42e789c513ca15ac2d485e31ace28043018c85139a33dc4e285e3068a20c467d886919d12da604c8097069e2da26bac2bd05bd21ae4f2805b00be21ac3018a01107617f26b9c6e10fa535c6327866a919b233403a4d6f88f6164a6b2c6cb104121ae3f785a91ace28046b28bd30fde200c2d48893112a22344fa89d913fa21ac67fc6a9104d21ae04d8099012e1f4c67f886b0ea210dc6b6c3c1110135ae369867c9acb359c50087ef0b52279404c80970bc60c5c6b28b73138a17344ee8d6b112a276421d83ab139a0cd44e44d6b8ad6200c2bc858f094a2bca5b9c33d06560cdc4ec89d116e627326b4cc7f13b1359e41d8d6580b6017c2fe4d638b52209a6b0c77d1abf0fc44454b13800e07f45894d5d990227b26adc56b0b2135663b288769aaf0f6443d4d558fd631ba6a9c1d30cd5354604c809707e20d2421c4be3864a2f8a6a7c37f10c535363f58d4b8b6a2f4a6a4c77d0eee27b432a89f09a8f077c1174d41813602646a04d458e3221726a1cbcd087135063e98d3f8e0a217269ec3e513a934ee1c48d398fee218269bc7531a6b19543464d3386e60b72698c2bb05b934be100822a9a5b11bc695c1131a4f034c2d148898ff6077c5aa462d9112186c3164d2583be19ba685c5c9125933fe04d80990fa1330e05e82e090fb19345a0462d940233fc44485ff0bc618b430889e50aca330c4fc8833105e342c4f6887d139a34944e489ed13d2193435481df1a4e27d43728b5713b9349e4f689e90c9a1ff44038d2713a234a615d87e89a4f1d6c403834913b2225c43b4d258ffa159437186df13ba27d469389d106963492693c7fd0aca33cc4ec83531a4b2714691c0bd0b7215f2679c89711fd21f618b8bff125a2ff44e889c513b2272443e89e90dc627740208cf290fb0f3c2b287f910fa27d437289dd1a43116468fc5b90af121f63ad889710f9342e41786a910661b7436c86d513ba27d44e489e91a161c1c41e89f09a3b1fe468cc1df05b9345e15484149a17342c4ec88971a26077c4e68bff11fe2742689c4590cd9342e22c834f139a34160ef866c998733fc50088890c2227942b28d0b139a18b468289d91a26274418f82bb0ffe1fbc66185b713ba345c411889313ea346436d86e113da27a468dc64d0fd1346604d8099012a01ec03c84d30fa61f44246872d0f39345e04d80950d52134c24689ed1a2b1aec4e44cc38ffe026c04c8827104a1aa444989f50fa61ce466189e89a271fbc2f18d13138a16ec6414d13812e0254688c0f31a1f0d1c09b4d0d8fde3422682c7ff111218444f285650c5a178c44a83311a09342e50087ff19fe17fc434884113aa342c4ec8895021d342e04c809700f201dc5b98409086d34262dd88269a0b1fbc68287ef0136025c04a8823104a1aa42db89dd09a613542ce844d0262341e0578580914f1fbc2dd88a69a0b2094681c5bb13892dce04c809716e533fe444805f00b618442fe4c81901a3202675c56319b52db63548b6c99cf11342bc4ce5901a338e2b18c80911327843168ce319ce22244fc89d90fde16b46758bd3112a226c5008ce513f933ae04b8095062e0cf409b89c499cb200c04d8099104e2f4c354889f13ea1f443e9877d0e7227b435689e89113278467389f90b5a200c3f78ce30bc6017c02d8ceb138a340c30a8c7f0bfa209c67f86a90136026404b83ab086e22244e487d119c9340e4f085ad10061fbc03d8077140218ac2fa89fd111a2094680c33f139131fe04c8097062e0cac63f4ceb8b5a1fbc04b809519d5339e673883299ff32144e64cf796662742673cce313c217fc2f18097012a0c5c67389cd19ee2714098834b015e27444e482bb105e1ff44f08cfb13d233f60ef82e099f71b8c4ee8cf98b56332a67bcce719be273267ac1df05b52cce4088b3299cf158c5ff8ce706a227444e280dd0b5e1642679c6a90daa1b7c4f689f519e30804677c2a90461338e06989e10ac617fc67185e30bfe33bc4e687fd13c233c44e285af190933c64e68097012a016c49d8cf101d60d2c067813899e3034c4f08097012a01dc4c089d1020a204415d80a702720c5c1a989d905fa0f3c1e18a01108e2752677c097012a01dc4c08cef19e227e45ff810306a204e2678c0d319da2782677c0d313c201dc4c080a7020a2ffc4fc8ced8b5a158c401859099d733840984ce9815e02f417889cc99cf200c40889f9068a2742672c6cd13e9337e2d78cde99c727e440185ad0b2133860578cca99bf1ff46424cdd85521eb266dc4590af133464f88b6d0116193c6684cd98ea21f3266bc70f0cd52db604589f10c9e19ac38389f50dca2db44ee4cd58ac615e2669c75510ed329e3278c8b8e0e19aa5b6c08b13e2193c645866b13e2026c04c807b00f21c145b686d90f3a1f3a645ccd3194e022c4f8809b013220c436c89ed08f62d5438287cf0ea2322a669c08b13e2193c4168cd196da19aa667c34913a13336226857e9997158c2be4cc78d7e20a2660c2c31973158c3f44ca1841e) (q (ReplayFast.packedGroup 6 0x22c2461c91d118522ce48e88b2915b248c45648db924623aa46ac92311b5234649188d49177248c45d48cf924e23ca463c92511d9197e48b865e80eb234403a48c3919e01d202cc8c700b1230646080589167230c02c40079166001a458c8b1000d22b645680069ce3203c3494e6f8c9e2d426ebc6af1bad315e0098c5698ab004c62a4b7b901a2dea6f8c03d1be139b63f088789b0f1ad46c34e6b91322c1a686c3371a192c6e3f98b1a9beb1ffc6fa4df3902237ca63bc7f718ed32b63f98cac80ab1d4c02a4be78caa2f9a5adc7ff16b5382e3558e0a9bdf00f46f74e69868e378a654c7f7190d2226358888898bb1b3462e45498ff232a2072c03101c90aae04882aa8363023c0d841af811e06ba0f1c02303c5079601181e481cf00c407342078066081a102c033040908260198208890300d4240445d804a1172022c0930a91007e00f80448087007c021454b8126152a023c01f008d030601080c09ccf0d3c6064c0b807a302a62cc02d18b1313e0168c4e893f00f424f4497807a125a24dc03d0935127601e849c893300f424c4469805a11a2025c0370095158604d8560819b00a406640cb8052032a067c029019d0ade04c82b6856b026415a42b981320ae20e1c0970385012601b8048968b00f45a240fd807203f207fc03901fd040e01c8102820300e408042138076084a082c0390209119e016846681a300a406841f5805607d210bc03b042d085601d821488d700b4235446d805a11b20f8c02b03e107ce01581f283df00ac0f74da78a1a369a1dcc02d0771399618082fd03ee1f9c64d86a49cc716d45994e6180d60efa72fc56b1bbd397635f88209cb712543534e598c8e19040e085d29caf11ec301856b00b939560df843a9ca71f2c29987d29ca30f0443c44f189e21502727c4450d45393624685bf0995392e0fb846f0d45392630188769c8f05a421a4e4588c2112a721c4650d0939062ae86469c7f1cbc398806c9c7b12542a048c9919201d271dc61f111538e623d8d349c6f0a1c14282fa82cb059416f48c580b2244c4624e358c0638ce2b5858e9c631c2442f4e2f8f96145c3e84e218576204406e8e209c5b17044194e2b88de167a714c1bf086d22a645480069207248c4814e278b6a209a712c5d1106d388e0e084389c430c7417f4e1f83ee0bfa70ec80f040619643474e1b8a2e133270cc4610cf9385e2ff859e9c2b16c44104e138c32167a708c4ef0895383e2af87d09c1b119433e4bf783ee034c18947498e7a2fda3a3c74700d61d22705c64d100e1d6c3474e098d863372703c2c307b20d92702cb1f10f2380e1e48a589c03380440588111571380652e880914d937fe401880514b937f656e8809155d37ee10783149bf301a4033874a880b1f643ea8df28807101404184029bef183443d4df59126208a6f9c0dd0b66164a6f8c4970a5e14f43e64def87f22d126f6c36f10960a541254deb8bf217ec0364de980d201ac1da4de7834a101a6f2c2f305de05dc0654de387de03bc1874de1908a21345414ddf901e377632a87e89bb729ec1bc8a8e969b2d346ecc02d0d01375e3268c6c9bab19543474dd3858637461e182fa9b9f1fe42bc4dcd8586372e4078b349b9311646e3c041095137162b28cbe9b87203c3464dc18dbe2df26dfc5651905300e01d8c029b7b203c3f44dbb8b8a2faa6dcc6df0d0936de05e81169b6b0af415d8a569b6706842d34db18ad61fa26d7c64d0c9e2b526d6c811105536ae0ef866a919324944644da9857a1fa26d3c44709e9369602080af0225368e2d68af29b431fb441040e380ea038c467891d11b9367e15e82dc9b3b034c2c94d9987f60c5202ec80d0b1d016e02d85f500b9365e36f8b7e9b2b0aec59b405d93fa312c02e89ed101a016c316809b012e178c32485a90b96277423d8d9513ea1ad46cc868d0caa365a6cdc89d178536663a98d97909227c26cac9ed101a158c23d8d9513d2026c04c86df0fa61f44395875113e2195434686bd139136563fa8cda80bb0174424805a9a831fd46a2405d93e2017435486d50db21b744f489f513ba3346327870716db1fe4636405d80ba20ba02fc7f510b901766258ccf13fa017436a89e90fe62db202ecccf00b63504422805f00ba333c3a689f513fa01e403d879b0d3e312c2c2898100f6172c4ee84970fea111433e89e90d8233426a0c83113fa16a4625809b0132178c3e8877d1402173c4e287f5190a35044e68891069e27626c9c7530df1363e0ef8b589a071c3c42e4c4b9a0627e43168c4a9b1b19343588d249a0727846c68a010ffe333c4fe87eb111a363c68188210c5a026c04b86490b7e27746c8c6d11391149e44687eb0a4d340e31685a90b4203cc6814d8f9b1a28044fe888d0fd61ffc316809b012e363c41285a90c91363e4e8862d0136025c19589c50b8619226c6c84500b5362e15e8d8986e634726c3c64d1b0b1c646364d8383ee1a4a667c5f500b718b404d809700b6192265ec099012e0f0465e8ccf087132f604c8097197930563558807182936062de88209aff1d4443c4d7d87820c326bdc6d50d4135e62de88289aef02ac2d04d678136025c3244b698d9621ae2db8af280b72794316805b00be21ac4f08c4b13f217f42f185a90b7e27742e189c50fde15945b489e910762dcc50087ff1ace27d444988249acf) (ReplayFast.packedGroup 6 0xdf46494fc18d9a37d27dfcf1b1435095e12b83629f7b0f741ed8b109f771c944d84edf85863b7a7dccb8314793ede4e6800f002600444934fb585863de27d9c5e719513ec65098a61155a2a747b48ac89f5f1934358866e830f061c0504fad8022245a7d5c01112fd3ea606981149f4f1c645aa4fa58dbe2e1a7d1c2b30fa53e863b28ad89f3f178c6544f9d81e604d2470cd9f06f6050e0ea8b2881430af41bd82df1166028447081429f3706241b24f998a5e1f227cbc583119232a42f785f106f622f27cac5c91e353e4e2b480b70af93e463058b609f1f0a8c5034eeb9e563baa7c6c64f14993e2e527875b14953e265268755149d3e1e05d81169f0b11642544f838db630127c0c6530ca222a27bfc44d0d013df676d849316993dee0e782489ef30bf443d8bb381a62eca7bbc8bb03f6007c1174f7588ce1a0a7b9c5d11dd13dc62b18ab89edf2a5c1e18a6c9edb33f45694f6b8b923b527b4c0f31ec93d9e7b1820f0b4e188c7a14f658b8e12342d14f63841e12547a14f61811a024411948d585fa38dc46a80e49ebf2ac47958a169ebb17147674f5b8eb62a327acca8b1e4e1b7c3ad8a909eaf2b343aa8aca9eab2a3c3aa8a909ea7193c5584f5186a60d245034f4f83ee32ea1bdc37b03b6367a7a6c5d11d9d3d2e2b3865b0fd13d262b185909e8f0af41be8f45817e0b7a7a1c013001e00ea7a0c0410461140637d85010dfd237e46f88cf047e0da405081429e7f1cac79d4f3d808212b279dc6d30cfd3ce60ef8d9e9dff21dc77f86df0daa2ba43ad8ada9e6f1dd434f4f358eaa2c7a799c75b163d1176220845c9e630af41998cc29e5f1b543404f2d8ace15a44524f2b8b923b12794c6c916ad3a8e41982a31e520d4c7514f299d1a2962793ca8b0daa2a32792c0f3026515c62b888ac9e470cd45da4f219d7a208a76bc83306923b5a78fc9eb135622fa78ec6d115393c6e07985a09e3307fc0fd8b3c9e2f1b444114f1583a6323a789c6810cfa09cc0f74f11946e3b9c5734f0f868e3c36079830e841308cc11881c704113c2e1008cba9e1329b44de8a969e0f281c1a98a589e0b2a141a48a5a9e070b7c1b8886c9e033a4c5764eff90f63a341e48a6b170e2a5277ec57f05c23bee22681d30d013be61098ef780323bd60e58b4c9de7158c2c74ef19666287a777c6df0cfd3bb61ec8b349dd70a8c52e4ee98dc620ba773c2a9065a1052772c6d50dc62a7a771c35310713b8618d8b349dbf0f6417e4edd8a7a125a76dc6d50d3d3b661ee83db117d3b5e7468a6a854720cc1a4834b1415098e0ee8375054608dc1314ed5869620ca769c0d3061d3b460a08b289d9f1b7441749e58c9e1fa2482c9e50026003c0088900800f117400389049d9b2b4c4048aac84c71c4c1314ecb8dba3b261a5883091ab23544664ec783ee08c2762c35310653b0e22d85789d832ac43c38aae9d7f3afc19d833114413afe513833514813af675e8329066a28f275eca21063e288a749c33510492f9e1b98be69c07380c7494ebb8c4e18a40094eb98a6214ec2694eb787860de420a4eb59d6a288c19f8a069d6b0cac1948a029d6729943878a609d6320843ff880514d93abe19f804104653ab656986c714753aae14a829903a13aa610686a69d4f1b6c34f4ea5807a00e42d14ea39d1a281a750c5b316653a7e29d849e997719544038cba9d3b3a4c7018e8d100e298a74dc3c907b22962701c87b1d1a380a74ace951d332b943878ad29d2f3a345338cd314c93a565728e8f15a5318e6d78c629d2729bc47f8a569d2324cc48e8e8f8c9e19a273fce7f15be1c3c5664dd980563762746c80b1aad32ae5698a3b15ba29b4326880f19553a2e015802905e53a260d180fe9d0f068c0824e858d861b345674095812a012a741ce8114460c8c5014e8186720c845034e7f8e121c645654e7d94c239bc51e4e7b9422037452f4e7981f20c3a73bc06902a539d601e803b0d4d162e2c582fe937307344dc4bdd8d9a2f72739ca05069628f2737c1df16b9375e530834b1425361e17982f104e207c26aac6dd10692f9e15e832d1a312e461e18321082927063718834937b203c4da49b984ce07ba4dac2c307860c8459a49b183ba2d524d6c7f91cdd26a644c8d54934b1fe46eb49a18d662e424cec7f51b0d26662d58ce4932b227458d4991900e2f9a4c6c7eb16b5006e4b7801a9313256c4ca498592a626424c0c94b131925de4bb898892ff25cc4c2493b92f62602499c96b12fd24be4ab892e924f251c4934925927e2492491c967124524764b1891c922f250c48b4913929e244a480c95f1201022649d808891e724ec47948ed927223b201bc027006d23ae00e88ea8097009c0254049804e012200fc08d003d010e0468042808f0234023401f805e007a021c02f0085011e0178046811324cc044401380260222008c0110111003e0078088803726d400d49959342006a4c8c999003526364c8801a931326f400d49859372006a4c0c9c1003525fe4d8801a925f267400d4927931a006a492c9850035248e4d6801a923b26a400d49179312006a489c995003524064d2801a91e7260400d48ed92fe006a03fc07f003501f603e801a807b00f400d403b8076006a01bc037003523ae497801a8103020400d40398072006a02cc90100b1001e480800680eb244c03a48b19226)))) (q (q (ReplayFast.packedGroup 6 0x3dac51188d510f12c7641e8b831466288c3aa8b1c992707043224911865e31ca469cb171926234c76b8911200e170441f8f5f1fb22a1a803c911107e2ee480386070c12402480a82bd172e275c4cb8a8b0d864102804c565202a2e0454682bd107a37745475007a02a2a227afc6031fb22a22488c2bd15220dcc48885cf18cf3fa450c4911952220fc560860315660dcc15e8be7159a2e0456b8fe914323dac4de8a6691a7234c5748c6712222b440ef8f5f156e0af47958833143a0c5c6614f5f8c161834633891115a22e0c53583d906361b0c4ba89fb137640f48038b1098cf25d44fd89bb0b52173c2e085cb143a110655b8441154d24465c18b8114d62b6c1ec8bec91a70af480488d30b9e17042e58911187e3d7c6298c67141d3d7e48888d30b96173c2d486031ebe0ccc41f8a109ebf408415e8b97209e269c4f38a1308822a72488c8d30b8220f448882f9208e3cd45584911907a234c2e082bd122229748188ab10aca2e1c36a8ddd155d244646985cb0c06408480d8755170e1aa436a883f153638e455e48d3857a2e0c488904b208e2c7c3aa883d1ebd183e469860ea097298441e86c3209e2992823c6032036180c58f8755204124465dc883d1dd22e0c81c90470c0e1824301904b0eaa2c7c4c78a5b1292273c41989111ea1412e5328ab1163e2df43ad86d515a9411e8108755163e406e41f8a5ea01340242e08ab30c0620fc56050099706299c18d9009159a077c419835314320af466150099706299c2ff883d15be20fc5608603105e2acc35486d50b3e2b5c2378d818caa1d946e14c93962e36046494ed795d23f6454a4c93a0363f644a889d7132e3b5c2d485cf0b82172c5058a87150a11060208563017a0ccc15e87e90afe044c1708c9306f6115422080d702853b5e80d8fd906be3b5c1518e029daf406c7ec8ed715160af46334f598c8a192c29885609daf198476b4eff8b66402276bc87b10ee0f247ac882e9b032c5c6c090471dfe2b4476b85a90b9e17042e58a1d156e2f645535047a08e412c41e904ca0a32b2c6338a169ebf2e0c5658a651ebe077c18d8cc2a09f077c653504d99a63a5c5658aa1170616a42e785c1142e2ac45ecc0bd17b1412e41e8e972066412636a8b86a08f172c767883d206721dc669875b15a93ba62e58ee89b032ba441e8adf1b022a8c8198acd187e077c822c64f16ad40ce41e8adf1ab22b5c36a8b871d2d36062e58e8d1706299a58bcb17147228d46c08a27079221e43aa883d1465360658b90331b01410e2db88209b0328dc51a8a290d9602547909043145631746c08a02a08728dc51a8a290d963852819cb17147228d451b900b0bfe40cc51585bf107a28cc2cf846f091a28c43598108a06728e480cc603107e28b2808c61d0c323d0a805ca35107a3442788c0af0afd34466698a32962f2c5c7888b171a22402c04a90191f962a948199010a08340f481fcb111f7a401a81ec37b1e8e409c4555011907a20fc5708ac30c12181c3aa8ab5202227dc4db897120722c7c5348c5d143624462dc837b1e8e24426a3c02f0066351c4d3503b812602443d94c4b812e026c6258646a0730f6c8034bc18e862f0281bcf6103be279a81ac1c1068e10d2810c83d107e2afa808c3330636286c62e8a689e2f06040d84d678e6600ac01686828c5b359c04b809b0c5a192a688cae715460cd478b4c5d8382170c6884b17962e40448054b17a04217fc58b8fcb15da40cc55a85bf107a2b842cf846f18ba123456c81098caa0422819c603107e2b0a4afc83f12bd40c641f8aaaa05f00d40188592962f17fc573833520562acc2df88230d762c5c56b502d846608bc13d82aaa05716b47495021a042402c80ccfcb203140a602c890ea04f116c38d8d04a033406443b50258c9e2cfa80cc7552031408e67e8acea0432b9c574887b12de27d41e083d914ce408450c81c10b9a0d1c21a83ad173237ac2ac864aa0430cd44118e9310ee1aec36385b50ea22b5c5668fc51565407e78d8a589223230c58889110c1e15944558455203b17942bc4f11a03a405c5d38a9307923c4280ed01715ce3c5c5515013a02e406c80990158792405280dc10f152140468089017866a0cb45495011a022405c43c8755174e406641e8ae0a02f0f247e58a92a02b0dcc68b5013974e2a4a808cae7066a208c5738a9107921aa435d8ad71d2616b45598d7f1809403e05e857ea01b16fc58b4f1195260dcc788500b95da3f2c574500988f61a343f1858ea00f1d8c43c50058702400e390885ea003043c5204fff8daa19fa7fec20117c907ee32c81fb0d1d3fee75f88229ff311ec2534ff78aca15e27fac4731fcd176665482bd0bb20d927f9c37f1fe30af47f440e78b72039a7f7c5d11381061e46288f506fe0af40c34fed889a12a27f5c67f0d061b8c2334fe9866631ca7f1cbd71db1061e5ae81871fc53f9e2b6858e9fcb008401182e29fc70da40ea823e9fc31b5441a4fdf8dba30127eec0f5061d35562e88d548887110c24048d781a6235a7edc33319260dec4554fd987923b9e1b98ee69faf1cac33e4fd58da61ce433f4fd395c2193c5674fd181a60bf2073c0411882045405880e69f9f2fc45464fcd84221a9a7e5c335174d3f26105830c82cb0af40b24fc78b763a4a7e2c6d7180905961be81649f870dcc1b24c93857a) (ReplayFast.packedGroup 6 0x173c1b88cbd118a3fa449f48c58b96173c1b88b99107a23147f490511426234e506864f03be3ca2462c6df106210a460c422587920f6415e82a30b52173c2e085cb118a254c4ec8a0b150e2a1405e856311a6089454548d38e721b7c43686391bd61f4c135867e918b172c2e085cf0b520f0465e88c511a6258c49f8bd192b62f644ab48d391a6319c43648d3907a20fc4628bf3037e10d41a48a6114be26b453248c58dbe2f42151c3c9057a231474d82a3105e0ccc05e86df19fa2a2a462cb6307920f6415e8b8314c620fc41e88c514ca15946ee40e782ca234c2d480e71e020dc41e483d9057a40244b989f914d22a4c5cc85f90aba1cfc7c78acf03be20f4570864f1fd2286c2e68f2915493e3e41f883d15862b847f48a1b0b9a170c7348ab51cb218ac301853f1ab21f243698ad89ebf024c04684ad13b53bae303887681cf16a478083c907b60f641ee83c1057a40240738a9298cf18ec21b82b31bd523763018aac91a70f241ed83d907ba0f040b282bd11a625cc4fc8aed1526039c1b88b990bf2157432581c12025039e5349035143602f4199902313f225cc41f8ac3107a2b8453489f7136e1ce45e8886d0dc21b4c6f58aa515b20acc6ac8433086e181c3018317068e06a44618a1b11ba039a469c3c907b20f041af88d311be319c4fe8a6b152a2874025c1c1068e10e413683bd02f605dc32581390abe012a633c33506e2237c79c83c907b2319c3168a8b12c6284c1d68eeb038237ac791c55d0c95319e316833511be0f241ec835f0e72319c2fc817b1dd60ed41388f3b1f9d3bae5cc80270052252c49f8ea383820d1c09c4c67866a237c1e48c670c5a208c3548dd91732157460c842d0c9538565458a61206a284a633ce9b14163a4c41185b70b5a1aec542891992322a1a469c3c907b20f044698fc70bb13096222846691a73c8c31688d297a31ce44368dd91bd60acc21b863d0fa52e5e159843691a70cd41ec8e93104616dc2d685bb0d521aec7d883c907821ce46ec88d31d362a145438a0b12333da454648d390da37ac15984370c7a30943e945d994d62a5481a8a1c830f0acc3e7416591a6028451a816510f621e43aa8a330bb221245164165946a261c4a089c707b20f245118a2702ca2e0c2e08a2b202a401a0b2c3c9144e0f645118a35146e061c0b28919146924f635f8a2e923317fc1ec8a23130e25044e38f5f0c1628ac78d8a0311bf16ec5a541658b52209419b8a030b9a05920c3ca35130e271c4a0900682cb02545148c5d0d96385451540a191a60af446f8165030e246405085cf0b822f4449e8333172d2f4615e837f1d462f441998983141e3bac3068fbe97a30af41bf8ea306fe0af47f48983141e18347cb40a186fe0af4050832d06363f947f180a1065a0c6c80583330bfe32a480285ef0be222ac5e8860d0c1640fa5e8cf8f18ce407c54340a1a03632a42f88bd10bde0dfc2f382bd1f3602841b2501b9cde279c80c8b8113d5406635b8f9f8eb640ea48cc18702ca0dfc15e89190b9e17047518f9f0666260c49e8eeb1ebd3e7e15e837f1d462e5c7758f9e9f9702f40894f9f86fe0af47f489831ebd3bae3058fe9141d246648c818698cf3bac7c7491987920f641bf8ca910be179c384891907922a3c4248a88923323145c1884914c923165448b8314bd061e0b289b312da27cc46285cf14320ccc0c348c593e625b44d985ff030e0cb41998a9114320dee0e08f9f0c89061e1bf8ca910be17bc2f8837b118a24640c38e6f0e4d061e15e8f4b05be02dc470416582ca173c633887b057a0dfc75181870666260c49e9006830f0af41bf8ea3172e061a751cfe91385061e65485e7030d319e1bf82bd18cd059643d8fcb02ca3f641998ea282cb0f647ec81651fc7275c5c189ce82cb0dfc42f871f195240147ec83d92032402c0b28fe2a03325245c18950a017265c5c1898e830f0dfc654885f200a1c240b2871f07b6061a7e5c87b07b20f245338b8315213c9621a828b1daf09b415b48df91a6237c76b8fcb12e226dc4fb8f2520160ccc50d85c3156a18343058fbea0173f2c80589f7136e25c41bf82bd1fd23e5c50d860d0b862ad280ac60b1ebd402e4fb89b712e20dfc15e8f5f0c16402a809cfe914353c967928ed71f960c6c5348333143617fc78d8ab50c1a182c4fb89b712e23efe1bf8ca910be401438f85f1115640fa792cf251f7d17661bf85d89f7f3b5c7e589f7136e25c41bf82bd1f363e5e81c8f969e4b3b5c7e58fbf0666286c654900507b229a44fb89b712e217fc792860b1e362ad27dfced71f960dec1ec8a6913ee26dc4b885ff06fe0af4654885f02ca1c7c76c860b156a3fa47df50098b523a4a76bcae719520cd415e837f05be15d474948df91a6404c76b85a911be4022805cfe9156a170c50d50099d262b9a76bc8d31dae237e43d88df066a27dc4db8971200f21dc3b08f5f99524014792c5f10bde3b6246fc87b1f663d7c79288de9ebf2e9c4db48df90ee1d8466983db07ba2d740ea837b057a0dfc16f8fbd1e8e237a792cba713ed3b5e573902b15660cd41bf82bd05be3fa40578a1903823b5c7468a669daf0d1c7924b1d866a2c5e368898c91a72c5c4698a39146a402c58e85c1203228aa58ecb1d144e20fc5dc8a2d0c0e18243018a2b06e60f244c389c7057a0b7c05e80b71406)) (q (ReplayFast.packedGroup 6 0x2400688b3124e439c87085e7108a2402873c31f063a25cc872d0cf127d4386428888b07e60fd404483eb129e002c004800d1166249c15d806100ca210c422896b21c225fc872893f038217f4006800b0012191c2ab89a99352006a872c2bb0f19438e59b895aa1c30024006800b07d6253c867878d1249437e2128644a19f0d4c5a948fd81c21642459c02900560bcc17a841d11150e4e45988fd07254326354802d00561afc62150098d8640223c6c0bd1f350566014802b219d049642280610012211c0ac888310761e341fa808500ca06e40d390c9020217f432386450b9a04942b087c108714326004800d00162114421896b107625dc4418061005a019401585fd0c8e19142e085bf12fe255c2b0877d0f72248c34186550d72258c3878b6c8f1b252c864878ca1bb226486dc7eb104543362dd8924a197203c1948ba6a1930034004800b0f26248c3c7896b0f0a018c0168065005620ec3a6868321911e36031802d00ca00ac04487830f1a432c41d90cca1a7203c10090d305f54366014802b21af0eac17a50d5862e0c7c86850d3862e0c6c868ce8b128d433e1a782f2a19b1d3434150cb81121e344b5800b0f2200340048923129643264b190c9101e1954006800b001220ec4238977129e1fcc41550c9801a002c00488450aca2402863c28f056d431601480270382173409850c38fde332a5ebc60b17ad43063f78822a17f0f7c71b8b46a17b245c85dcb35124504360d480d30052009c2d4810d026224fa85cc7f10fd142de36388269ae31b1c6b850b58b3a1922859c7751f0535c63f881df1ae142c63638942a15f0cd44a150ad8fe22ed2855c1a9082d2f861928be0a153178c43050a7966e2492852c7850f060222851c3271b9942862e08bfca13f0c8468b509d8d3e426e35187810425426640782faa12f0aa444e8eb69ef3202c7bc50958ca2194c45242e583be0b92849c201101e1a3a848c5c11705423e006800b00121b644918d8d122d4236154875b0f593e7601480271f3941f683e801aa0f741ec492508b8b8220d2844c38905bd421e1c48d18a10b255c22c9022a1070034005800919fa245a831c6df20c6258a5c8c2a9172142064a9907f865a250a83ece0b124541ee1998942a0f302f483bc7fd05bd41d623d865520a941ce2b190718b5e2cca837c603166541b6006800b00121aa436a86d912c6006c8048916a0d7080448b50698ffa1fa2833c6af0c9a2c5623d8b14a0cb1c6400d5063801a002c0048d1d122d418622d84531651417e191905aa0bb256c82dc811166d41661d8886d04e60bba82bc7eb067e2f4a82ac7531629414e0f08d70a0a31cdc39a806ca09f080432b82ff01be22b2826c06900ce1d3a58cc7f71631412e4068592a063203481850478dca1352820c47b1be540fe23e847f167940f61d883b300d940c623d902b8d7a1a42811c5630b5e403a80fc55f09a5406e222849ea02b157c325501387120b72805c6c31d1d40263fd904ea00f0e340d6841a9fe719ac7f2c7e505b93f8e0cc81c2964f07645934fcf83ee35f2705c64d0d56201c3ad8e0b0d193f1e1a2830c9f6300d47e34e0b911e1d6c40388770a523ec401a88791c16063c355864d0e321fcc81d87ab1192243433485290a0601127e3c8ab19793ec63ad86ab0c9a223c38c87f30f56128c3344e0b8506382a7cdc7fd06fe0b7a7c7c34d18193ce60cd80fc997b14a40c78b108adb0bf414182fe88e715b42398592816302c416082de965b0e2419787f305b60b7405c80b10fca0afc335866f0e461c942288b289233195459642258cee19e428f404b844a059448c804b06be21441db83d9078240244b989f914d23fcc50d85cd0b8607041a38095087209b415883bd02f605dc09780ef01d632a42f38ac30882155c3098e58888300440098038809705941af822510a224641db837f07b20f043168441197a3ce40258a68997b11040b2835f044a214448c83b70c5a0dfc1ec83c114c2012e65e804b1f1d32f665e844182ca0d7c112885112320edc31683d907823e6c2208a690096286a220cf9b06be08944288919076e0f641e08441012a2c7452d8fb114193efe0e081389f630d1c0e08439027209b40bb83bc9c2b1aa44c6444186be214422083b698cf05ec1de4c318c0e2d8248cc22506fe0af448c8fe907920f641e0900918612466112837f07920f641e089191fe6385479c8c3092330f241ec83c11f362464618cc671525246611283c907b20f0448c8b1d18622a1248cc22507923ec474d8a0b066a26345ef86bb0b5a24627d8c22508830594316855f06fe32a442f85e30e0a192c0e0804908813e6e7f982249f2f119c3424f8f9436284c79cc3351e713c063ba86a0997b05943168225020e012465e83331cde2b3c58b8a9c997b157c1998e6f159e26345ef86a90d7616d42698ac9091a2ab2633ca69206a286a618ca5b206a28325ecc5571861231629d8c0a906f16f42d98ab4888318b42af86e109a6192c3e987c90cfe14f40dc82b1056600440f7422587920f640b282bd01ce08945358a9508820dc45c185cf1fd228722ecc1df08b23eba220c22507b229ac1e48a95069225d44fd89bb0782176421a81a9106e16a42e085cb088120de05e8349106e1b9455382a38b723102112c3c9057a08941b882a30b9e23147f48a0a918b) (q (ReplayFast.packedGroup 6 0x254c4a58029001a002c004802b05ea0dc448b841504020aa44b38b6312dd443e23d82010eb639c287dc0d321f544061c281db05b942f61c282dd20d7096420a4fd18a521a321abd06b127e252c15d808912a60c64006800b00120d5c4c485c3217a25dc1c48fd11136227488089729fa3018485e910f12f60024006800b06ae262430d906b127e44342e1894b00ca444c7e8880512e621145a985fd02421912889d06b127e0024006800b06ae2624887897b2157186c2e185a09fa3252c15d808912a60c64004800b001a42f44bb906b127e0d5c4c48fd10712170c01480272155443e04489530012002c00690bd12ee0e24835893f06ae26242e1894b05760c64014802710160f3c44882fd01a642aa85ec83b12f60024006800b06ae2624835893f0112254c4a583cf1016170c15d8319221e225444b897312de2d8c85e510f907625ec88785ff0112254c888c8ff1295443e0448953129620ec4bd83cf101641ac49f8009001a002c1ab89890b860aec18c8fd10b4141b644a85b710490d5e836897b107641b44bd800d001600244bb8357221b02244a9894b001a002c004910b87863a1e423891286af02244a9838906ae41ac49f85cf12960aec18c8e87113a44064b79063105d3a1e044895307120d5c004906b127e16142e7894b063200a40138417035204c47438d3b0bc61912836c00d00160024835893f06ae173c836897720d624fc4a5808912a622441e78389063200a40139101215742ac09851099122429e2f38d3aa0db02244a9894b079e0034005800920d624fc1ab85cf122e204415d8319217600340058009105e41b485351078712224420a435792962044835893f0112254c18c800d001600244bf85ad06ae17346218b5e8287076c0a14f458ffa0e1c7a24c4392ae00b401586a90d8a310a10fc21f1285441630584770b1d43ee0d4813086af0b34044906b127e16141ab90faa2071d5443c51019296204415d808912a60c64006800b0012034c17e90ff87860f3c48990fd908e25ea87dc029004e002409a8139032a041287cc453115943de43d85830c1d43d64a9800d00160024879c895113643be870897aa1cb226c46f507d87121fdc639506b92960aec044895306321ff405e82df0112254c006800b00120e241b989771082244a2bac6e50ae905661aa883281130034005800902b202246c7c84112ed26a605e82e4811341ac4b9808912f6363c2d4907d12b616bc4d4507d801a002400590e5125e16a4016802721de258c87984d10aea123483e50f3801a002c00486e50dba41f2877c6e316f943962d485b9135326a449f4d8f80160024006802b02b241ac4b98e67124e02244bd894b1b1e258c8728925063a02f4774895721de17fc48b80410226034c06e898921e317042d050ef805a00ac340800d0016002440586df0daa006c49190ed911e2eda710c2011c4143ae2e5882ea1cb41ac87489729b1f41ac4b98d8f21c943a62e789a8a1cf1b9441c4d8f9296002c004800d0056056483589731cce249c6c78916a1ab1fdc42f4d8f817a1fdc6c7506b82b200a4015906b128e0e5417a50b584261a9a835c159129602244bd800d0016002448b906b12c6210485a8976a18b1dac464410b8216011285ac31f131a420e016802b0d521a02835c31f10161b1c83586c7063e1fc44058822a0d7224c4b78b5f0b7624fc0e0906aa007202c1f082fd031a21ea5a5c38f2005036640583e101b20bf22bac02d004e157c2df84d482b3252c044894f02b215d45a5506b805a00a4013800d001600242d485ad0b6e04c4841898896972d2c49f897b001a002c004897f20d625da841c92f0abe42d4266506b8382002c004800d21b2249c18f83d90586202c014802705fa034c86281310b52245c6228b5e969725ec004800b001a25dc4bf832b21b2249c1ec82c3101600ac05e82fb1696420c4b187391e7641ac4914b4b801a002c004897f124e25ec00d88931695420e3f89082969716ec4058b4a8aeb0024005800d02b225dc044897b0aea252a842c3d91cc70b0c82d45758016002400690d9124e253c1ec82c31016439c2ba8e630016002400690d9124e1ff440587e9001600240069085214f20f449950858c9e19544b18b8112cd26a61a988b292bf003400580090b82173c2e5895b210a24922bac56512bd05664a78089129615d44a389a902b225ca4d4c94b011215d44a3897b21aa22343f5880b135220927dfc5ef10b926a6014800d0016002401582f3069a43322bac97b0586003400580090fee0dfc87389a912fe22347df82df0aea32a27dfc88d0fee202c41249a9a1ce25ec1ec82c31016003400580091352398e2e085cf214e256a4d4c7f7059a25ec1ec880b001a002c0048833122e26a400d888f014126a6006800b0012245c1a9892521ce26a487382c316fa438a4d4c6df1cde258a459c029004e3efa092c5cf1f7d0226092888701111076179841d05e902264a5800d0016002409288b312fe17fc014802b108a2404044894705e60d34492861b12b615ac7314089908e018c030883b059a0ef4004800b001a25dc4a588451202210c4b58125116625fc2ff861f0c361884044895b0bce41cc49f81c1086e0ac44d448b38012002c00685ff0c36433c4ad907312490496092894b001a002c00488b321c320ec4bb48b38016) (ReplayFast.packedGroup 6 0x41ec49343a1928636e401589630112003400580090d8e0cec57989850ffe0e826dcc0890056258c18b800d0016002418789170d8e0cfc579893f100603cc4c441858ac6164a0c1c183030a21ea4b5c37f10bd252e1a380f3181d0d5e07985c317f101962d68bd2805700b4006800b001200ac032896b12fe36e44bb889912de0d5c006800b001225ac4bf80651b7225dc44d8985122e252c841905d0fd632444914db9801a002c004896b12fe0194016802b1ace25bc39c86829acf224c88c496b80ca0224006800b001236e400d8dd912d60d2488d895292d7003400580091b72006c79789231bb2359c4b58655106220cc35486e312ae170482a4dd9801a002c0048db900363cbc044806512ee2274447898512f60d245c18b5307e21704186830f042a020c07f4db9805a00ac8884065805a00ac860897300ca37644b787391b71376686089731bb220c4015802d1bb21a1438280651ace25ac0068009001643044b98f2f12461d4c0448349122e434c4a94dd9a18225cc79780651ace25ac00680090016248c3a98089005a00ac35489171bb20d244a982a90f5a1c143414dd9801643044b98f2f1bb23d0400480890622068441985c10b9e03fa7a0c29704293cbe016802b1e5d37666ec895300ca359c4b5802d00563d043428705001a002400589230ea6245c869c2a90d6e1eb27a0c00d0012002c4918dd9218225cc3718f41122d41564ad847b20a93d064a9800b0012003487e8927065a255c35480891e820c3418a834b01a6249402085b91f953d060058009001a43f4493832d055202240fb90d306963d02869c089061e034c41985a921a6256c23d85632095434e0058009001a43f4493832d01123dac7a0cf411249376604490c112e6002c0048349061a0c3c41988310daa0854041828b0872048c2e080fe80cb002c004800d218225cc87e8927005a00ac4bb87f700ca25ec88e8dd90daa245c49188070142244c8698682a23b01944bd8009001600344bb90c112e643f44938089005a00ac7d28db912a6445e3828b4280cb43044b9802d005601944b791118dbe1a02032c79f005a00ac0328682a2170a6410a50fd811200a4015834505e50196031806510861d32869c06300ca212c420874ca18343044b3802b005a1a0436b8957001a002c00489172106434a87ac347038210c2869c94b219316dc41450c1801a002c00489171296420c40090c0a177085418a505da0ba16b44ad505d8b5202242dd893f068e3e72622c5991d11310e044802900560d04179494b862e0cd486843a187e225ea086c2830219071e0e481c705b9043613d84148113250c00680090016310c4b183a112fe04342d491172106022441443578da61a02044c00d001600241d0897f06ae251c6218963188a25bc87a808912a6252c015889b12ee42ec39c894f1e760b0c8694c43929600340058009074225fc402810d0b52445c3f6905d127e17346218826a0bb252c004800b001a0e844bf905d0fda201408685a9222e43244ab90e38d8a209a864c3a106ae251c044894b0012002c006897f12a6226c4bb90bb129e0b0c87a8805021a445c2df90e2a0bb00340058009074225fc3f6894b100a04342d4911710493a46291854a9963113c5944c45801a002c00483a112fe02244a9889f021a16a488b90c910510e8687a800d00160024086911d001a002c0048357128e00a401582f306a2249488b894b1022037417e808912a60034005800906ae251c014802b122e0e8400d82a905ea0dc488b894b0586244c85d8977113a10521d0c00d0012002c1ab8947005200ac1798351124a0bd488b808912a6252c87e897b079e31144bb83a1129e0b0c748905c988b0034004800b021a4474885808912a6252c1e7880b001a00240058357128e00a401582f306a2249448b810d105a16a488b8939126200b400e80dd0c1618342e58957188a0104340896306020bf40fc81fd058e233465888aca21702244a98891222143f6044895312960034005800922160034004800b021a43f488ec5c1131144362b19040a1fb0034004800b21fa248c4a5880f06ae251c014802b05e6245c100911706a2249487fc0dd060143f64a59117021a16a4014802b06ae251c179882d0efa3a444ad800d0012002c1a8892501ba4434732c8111cc93a462e0810d821a1f544a5880512e6203c4b3880b12f600340058009105e2d8c7678b8110861aa400d895712c625ac22c87071d2104361ab89470112254c4a5800d0016002408682c3122642ec4bb90ff112243f287fc357128e00a401582f506e2252c004800b001a04341618913217625dc3ed886106ae251c4a580090016003408682c3122642ec4bb85e712020034004800b12960b0c4268912a17700a401583a105e90436006800b001242ec08650f58012003400590bb9296022487f8952821b445c0448953129600340058009021a43d44b98917217625dc44e896f16c6434a85dd117021a0034004800b0112254c85d801b2237225c88cc83b12f5434e8698922a17743d44b99117001a0024005891712962d8c85d50f5a22e043404490f4a22f0d5c4a383171d15444e3fa821f8bce2182086c94b05f604348898972821b252c17e82fb06ae251c0448953005200ac17a8371082e1054086821f105144562b285e70af9444e1ab89470112))))) (q (q (q (ReplayFast.packedGroup 6 0xe1e3c386a6870b1d443ad8e75124502260f882f480c3116c2298b268057002448e803d006e113422c892f0abe133448b891d0b7e26242e5897f10061fbc2e689250b520cfc85b40298abe1b6c26740278b2614a42c8400d96aa26c4006401d83ba00360eb8b288017076415f82e08013002c004800d003a24c44bd802900c225fc44a898521b2249c0158963004e248c35687ed070e245c19a8c9080c30184044800d001600241c289851273172c5c14385926225ec0308029112e25bc016c6e521d5009e030893900c200740148d6712de1b6c0058009001a0074498897b005222544c290d9124e0184013802d1ace25bc2af84d50b9a249419b802b12c61fb41c28809070e42dc48b4939a25225ca498c83b00390186030895687430c5c413406180520074006800b001201844bf83a112a6225488c43a180160024006801d21b2249c48b802b12c60034005800900c225fc362838510060e1c63a40618112018449f80638b9e3b52030c00b0012003487e89270056258c22c83850ac61fe41c3900e803b00a4006800b001225dc0308953113625cc00e85cb128e255a00ec02b12c6002c004800d005225dc0308953113625cc0448063068a249c48b81df0696249449c8931003a0e844ab86c91659251e006800b00120224014897700c2254c44d897300c6245c1a289270696249418b802b12c6250e05e82e4874300a4004800b001a25dc0308953113625cc44e896f005a009c6ec40638012002c006806112a63a2c493907f00160024006802912ee01844a9889b12e63a2c493889112f6211c4a782bd071222744b7802b12c61fcc831895f10710186004800b001a25dc014802b12c60224030897b111a223c4b9896f069243a47458917124a249c19980bd05ca4484497406181120fc4004800b001a0e141c3802b12c6310c49383a112fe200c0308317122e1b1c5af406181120fc41c2858500c60184004830f108e0ef421a9035032a03fa1d0c3850b0a02241a490e9170e0c3488e830e870b003400580091312002c004800d01120e8400d894312e617045c1838512a5250e014800d0016002444c8d6712ed0e861d08942916703ec18743a1801a002400583a1116625fc4a3895b12f5251e005800d00120e844c280890c360fc44a390bb214a222a4adc00d0012002c0138089130a3174492833f0056258c36387ed070e33ea4a3c00b001a00241d089850112186c6b048b3801a00240058089074226141a4911a87430224014802b12c600340058009074225dc44d889112e625ec2e08bff124e0e2448b832d1a3a15d615e8e8687430224014802b12c600340058009107625ec44a89730b8215d45ff8957105e1fe44938459211d0e1e0148089001a002c00485a9070e24fc1d0897f116626247ce834721e6254a459c00d001600241d085ad12fd0e861c3893f0b523b5404443878b520224006800b001216bc2dc85bb131224bc4b98575070a2e0c4c24385801a002c004801b0052227444b90ee80530224006800b00120e840148947070a0d141a190cd12fd0e168688029874216a40148317070a24fc4599080870b0e142d7895a870b42bc4b98317001a002c0048db920f500a61d085a9011200b40148027001a002c004838512fe16dc2dd85ad125e24fc4c480f302620e1c4b3848d0b4a18dc26643878056258c006800b00120e144bf89170d8e1fec584438592860e842d488330056258c0ef87fb07420224006800b00120d2c1a4892512a616e42d780bd125e26241c389230d620e147d743a18056258c044800d001600241d08bd1198a24fc1a5912a998b02245e883a10056258c006800b001233144a38345225544c60cd80fea25f180c669512d8f72191a662c02b12c62f441d08089001a002c0048cc5130a0d24895c97f122e1b1c4144cc5874202f44a1912b0056258c3fd8cc50afd0b9636482e4a25700ac4b181df0ff61f9c1704cc58056258c2058bd1059a041c1ae8cc512ce0034005800908b224bc894c6dd21d50e1e36e802d004e12342e284d0870b00ac4b1838516aa0b6c1c382e0870b0e140f082daa24f036c3028f489b931ac423d8dc89bb3157c8234387870e37626c7c7fb17cd3316006800b0012245c6c7894f224e254c662802b12c61fec894505580824152662ccc5128d44a60158be712c5363e004800d001633146c78926998b0024006800b17a200ac4b18089068a33126c7c00d0016002448b912712a62f441d0802b12c602240ef91290696249405e82db0712363a6ecc02b12c624e400e850908a6376445e51298056258c006800b00123312893c02b12c62f44044800d001600241a48cc5998a25fa85dc0890016020c07d90baa24b03ec18a5123872202e416d51218b96439a88fc28b087142c62b590b0a23b0224031800b001203fc1858083032a085421c86d9056d446e006800900163a2c493802b12c61fec4af883285cb077c17287e516ad44460ca8438a1831144328866e9bb324c400e82c1057e22925e8c00b001200345e88dd912fd42c63018590a107155c3e4505d8d5220a282ac47509512f4601589630ff2003400580091d16249c41985cf0b9617045e889249e5f0f4c45f4dd9874200ac4b190b1105136e604485c91f390e860058009001a0c5c745892721020e844b990e9062e002c004800d1d16) (ReplayFast.packedGroup 6 0x16bc67b85630b5e35444ec889d13ea32946ae407793c2271404589fd0fea026c04b862d00ee280403c8803101a20444fc89ed13a2016c2e5864713ba44e42b185af139901e603b8a01138a27842d7808b13fa1fd403c89f9114e35a45e9407980ee28044f08563138a16bc04589fd0fea026c04b805b0c8e17fc89c8b330b2227440698078939b15e46428459139a27a41a2807b8daa20c203ccd5113b234ec5e189cd13aa0fec5e240778c5a278404d8099012e202403b89f500f6191c2ff88770ea21f4403c8d0193c227142d785cb0dbe1b644ee89e9139237244f6407b80b601e631689e10b0a174c4fc807713ea022c4fe8809138a16bc3fa8099012e229c5e9882113b20c5c35484391c1e0f043a88b4680ef022c4fe89e1138a16bc3fa80771a0227e203bc79f011627f44f08809138a1fd404d8099012e016c32385ff2296276403b834f1a8501de40485630b5e33dc03d807900ee3edc04c80970692059469e8438a29717fc404886f0b0a452c08789d4a29701ec03b884d0c55452619182bb0e59451e05e82daa287036c3068590a23707ac17a4d019a022f4a871c6cf1813010419c8c08999f113433e49e193c2333c88d89f8999f271466785bb0116438c4fe5141911a087a871cc4b0a4e28026b2c37910bd333e68089c48a4b149429587aa96e71d54674472d879e2cda045c62d0b524504382914313f220ec5008ccf16e627142e689dd0fde35944fa87390e5a27a404584590d8a19b26b2c7ff11263592667d14313f220ec50087ff0c5a16a466789e9228e1fb44f085bf21c62772667d14313f220ec50087ff2282026c04b8ccf0c8e17fc39c873313ea27c44498cd2a28f026c04b8ccf0c8e20ec03d80770b0a32ba8a2c89f1af1450e41d862d0b82026c04b8ccf0c8e01dc03d8cae8ce327a422c87f90e0a27c4045864f0ce1450604d8097199e191c316807700f645044fc85c1107632ba8a0c07b00f201dc667886d10764504500889513b20eac7db80990136224c4fa87d30d5220fc50087ff0136025c66786470c5a01dc03d862b0b8616fc4e289dd16e63d9a8a0cccf0136025c323862d0b5201dc03d8a010ffe20fc31585c3138a2dcc582513f91c606ba89ec6c51b4144ee17980a712e5096e12d8414a27301e403b807b0bce185448251378b62320202fc70900bd44d62f3885ca2671c643344c638fe6318a7f2c7f90d823f92895c2a9206944763018904a2371704316511988b2179c6e74c4b93c2186c62550fd900243ce35c8826a1df17fc5994105827204dc0538104a1d31c143e650d989a6406c26a4bbf87ca0d0403390d102d605c41b7843110960a245df82eea1a30d0417850cd86f2295a2c5c8110fce162a85dca5715063c2c53d50b786223d0418750af900e21e2852c17918b2423e00b80caa0eb0bcc177817720e94206177907f873a0e7c036507b85e60bbc33f868102ee146c83ac27500d9418e35f8eb0a0b32174430871f070622f2828c351009140f614d8409010a1e6a81ac89d0f593f9e2d98c809fcb1c1c63645718a3a05ec036456f8ade15c27ddc5e1109a064c0b481529f3b157c36d89d1091a16fc7268fbb1fca3e7423583b90a363f9c8088e8b0c3a190c0ca85a4a0231dfc30c85409fcf1e04352828b0f993f967dd89d10db612342df855f1c9a3e746274fbb93a21b6c24685bf0abe134c7e28c290f023a2c30e85a501e201227cec0190d3e167c351878117a13d9e2db8b5e9ec7358433744578fe61c8c22b4f438fe63eea752c2b308653a2e4e88011001e004c4c04e759c7e2a5444a8af09c7f223444d8a969ba32a545408dd114d537ae01280230cd91c9e02c891b0e4d37960d080fc9bb327140088013001e24926dcc2bb06320bea6b3c1a101fd35863eb8fe499f7290c6408a44998b1d4c5264c5b9886204417d82fd0402037450a4c43955e37345394bf3898a316221fc43f1fcd0026004903c97a300248084441801211025e0c00917812e660049050969f00247b14b2f80123d0a594c0091ecd01fe004807e80fb002403e4039801200e2040c009010100ee004803a964f0024752403d801200f2584c0091ce91d260048748936300246f5497b801238fa4b9c0091bc925be0048c5a92cf00245f9496380122e624afc009169d256e0048b2e80db002403649578d6a41d24a7c50d09e5251e0b68152924f094413b48f384ce09221c2c009070900ae004802b075601fc49388f3069a0adc033826b01960bd2479c9270756251c00488f305de09ac6f549478012249c015807f20b20ada493c009007600e44a783110012249c03e807f128d253e004892700fa01fc1a08946927f0eac2128930924f00ac00d83ab08660c5c1a7897f122e1b34015801b107624ec3f78df4805700241d5807f107e249c49f8901069e0d344bf8925129e1d0441e886d1082178c128827703da24742b285bb0056373a4a7c009124e0d0449f83ab00fa01fc479894f10da2fcc39c883b108207c420482f512a705c421b494f801223cc6f5494790762104204493f924e0d044c0834f12fe20fc1d582b3108220144808913058624fc41e8739126626b448e493f801223cc4a34927801223cc1d5807d007600e403f8927056624fc4a3cdeb10d924fe39c81f105dd249e1d58841124e10ca498c17105e1249e41d83110811)) (q (ReplayFast.packedGroup 6 0xc44351916d0d4147d62d485bf0b862a7c50a86cb067a20a28f9c7091ac92c864008b20a3e3226444d8a909ccf0f3c1ec8a951cce2a028f7c6b11a4b19343fd8d24a3db0a641094bad8b822eb28f5c01516ce0d140538d86a3d3201c43f51e780b6004400780131225479673a8aeca3c729bc44a8a7ea3c3223441e8a52a057080481544f38a6a112427951df81f20c528eec083010e125c8edc01701fd476632286470b7e15828c0c19b2301404624a85572021475e0b881c2a3ab1b4c35051d38dae1a828e8c6ad1495473e14687cca39b1d9452651cb865628f28e4c55f0c85468e0d291a291d3231c4744b3b900a2cea153c38b054e10528e3c1c10c9147161d08432a3870fd41f98fb6a3830acc21d51bf8c0622028dec05b0f961f24159855d1362258c43651bb8e0a150c3e4404980b601228dcc9a5148546de1ec82c3060503a6074807ca36b15843204f498b5e3d228d9ce0b149d46c613282b4a35f016c31b81bf12f61f3a8d6c5c10b3d46ae10886a0a3530f6444051a788f646963b28c12a347184c7db51a18eca27528cfc5ab190146761088349061927c602d85cb1122223c5208a4f0dca157c8738353009227c28cdcc81149546662f38cd4a32f16ac40485630c9a11ec3578c8110e21a328cac47b1825464e02d86e50abe172c873864106a6012482384d3088a313a8c6c6e523194646525918f9bbe29328c6c5cb0995462e6378a4ca31328fc1618a3ca30f29dc0ef8a249cfb39f4511518586320cb4511518394fa1c6453b51818156054a8bfc6af0d562a8a8bec05b001e11028bdc1df1a6145e63269178998b293c6628a4aa2f31a3435886ab146945de234851ea2eb03c42d0517383ee27b28b8c31d20b545be02d80110026003c4bb44d189a2134c289846aa2db06845a2516b85322cba8b4c0fb0b412cbe02d8b2ea2cf31a450c40e7859a039a8b2c7191111012e166804a976b1fcc5da5163866626a2805c707201541b64038d588e5b0c8c39650538ffe41b27bec6d51ef9318e3788c629b2b0c746ca4fa78d563e9a3cbc71320a5042640381088f2b1e54043879681cf21bc07350358e3240d272ec7f322652ed644c8e5c80471b045da401d80460072030c02300c140fe01a903e9f370af47cd4165859a059278cc0331e3144f62db913c8e5b20243964dc98b5e3722836c7ef20d91e3615e878c9fe71fec7f94eff901a3bfa811c7fd204542b619a90ac9efb3f147be4f1f92ca3c7a680c89d1a01450e4049142973f202c5cf4d959022365283ec32f20f94416404910496971fdc5a551618b5e449a7d3c7f31f4d44061969100a04f1b0c81350538ff6414a82bc5b520ad3fa63fe8fe89d5f1b447574f438d623d0a681c7f31a053f963278fe4a2bf1d9485750c38b5a430a5e7c809179d45763fa9114a2b7202485840658fde0192005c7fb001532f601a8cbca2b3224469d4f938ffa3e4a7a3c7fd1e8d3dee1488f7a91e707344794f3981563ce28abc05b0022003c0098922a2ab1c648a9c89d1ac945461968e6e930b016c008800f0026261261acc35229d44c60559130a29f016c007801300222c228a6c1a30629300e02d8c02965f00445974fef86963fba8a3c389065e451a8a5c34107e20c3289cc3d917c9406e00a81eb12e53a4e3fb83891a630c646984e4f9c9e119a6c8c3cf040236e26c2c2010caa40c26b4c041067208ca6aec1cb0d4535463f88e929a9303cc1a183109a5702f40208d2a99871ff46614d4392e644ec00a90b69a7b005c0a94d15817a0c7416f4d0186f22e4267bc1d316b925ae3fb896a99d71fac42e458b8b162cca659c1cd03e1329e05782f6994b00540674c85878632ca63fc015039625ca625c01908d530be06e8bd385760bfa5dac7f31b092de619e8d78966f006424b4a018d7e1fb465349fd8efa30ba4fcc0ff216d27d65bc869e93e3411c80d84d293db193434749e9861a27860e581f093bb0cec4e849d98e3a22f24eac80b0c9a1ac45a049d18fda2ed24e6c7551c1119c64058b368c5b1fac410409b8e123372045c38905760b7a03bc6031901016e04589fd00b601dc500809b111a18b42e789f88137026c03b8a0100b6022c4fe87f50c5a173c2e689f913ba1ffc33849c990f627160c585908ce33644410409b8b5218b204cc7f5071a025e2f8886080f31fd42f784550af101de02d808b13fa18b462585cf0b9a27e44ee880300ee27d444c8b6880ef025c625805b0c5a17344ee85a9011627f43fa807700f227b43698ceb13d101e603b805b0c5a17344ee85cf13f2312c2d4808b13fa026c04c80790f9e1c144d2867113d2195439589f0812f022c4fe809b012e178c89c86468ce311ec35488030ac61fd44e48c810d2232442ff82010676222c4e883f113b101e602d862d0b9a2774625847b00ee1aa42e789f910061d446a4868c80ef312c02d862d0b9e27e440185cd13ba026c04c87d10ea21df46a489ed08f61ae4346405b811627f404c89e10b0a01dc316805b13f2174c44c888d13ea280403c89ed0db61df47074079938a01dc04589fd00b627e44468a011136276463f89e10b5e1fd468a8c9080b701dc31689e10ac627142d7808b13fa026c04b805b0b96191c4ee85ff00f22804447889113ea27646808d5d0132026c3e887d30ac616bc3ba86711f4a33da03cc5ff0ac6) (q (ReplayFast.packedGroup 6 0x49f644d8adaa4f32de418a8c1724f249ee1088b2f1c771e4471d527990022a3441d927795b6087e40087d5108e211453c8abd06f2087a936c211169e169a933d267111549a63668828a49f1b3451848b7916e011a5bccb7901f200fc30d924f24ce211c44583fd07e20c1c2208557227620ec93482f104e20eec0b9817b0c8d49a68eb92650c8d499e3c2878308813a462548e910959493e01f8801249e28545bc8ad724d216a42df8a9f0d96499a934cb790c3649a493692758912167a939c04909a549c62f38c6ea4db20049278ad716f2186c8be83fd10762b6c9368a8d113220043ea884714f2210c1bc926f9c622b52936c341061a49ae8b5888aa4d320049278a9f10022b5c518803f1002285436585bd100220ec56d88991969499e41d8adb113232d4518524f96f2495492786a7092a16748be83fd1115494e929926582f2032a929c0cb00d205c49295263877601a40b9817b24a71584321524fa4aa2de407c830b04221104313888aa49b361c4b980cb00ce07c291dc6a1042230d25bcc80324762a1c5bc883b156e493444d88030faa211c5e18a72a49b18542f38aaaa4772de44018801155e0d0492c861f22f947ce13582b696f300fc07f80a7002a200c4008aaf24aa47cc5bc8d5f150d47ce92a86a923e62a648d5923b091645f28f9c6d114552de601f80ff002e2de4926853523e6125a926c80310022abc930803f141e0cf407f80a7002a48ec925cd79153148ee92a8fcd0d4e48bc1848d8696f3200c4008aaf24aa2de454c923b23e615047e6917ca3e7200c4008aaf24c2211c53987d5091645f4108883b108627f455b8ab123e62aca91dc80316f22a644008aaf24aa48ec24584b9235645f291dc80316f22a644008aaf24aa3f342a9917c96f3200c930803f16f2283a864c52f092d37c615a8df0807f200c1a1924d249e494c01f80ef01e6495492c84412496020410786a1061a1a9c35483f109162a1c54c923b2192498644d925f90762ada92ec1eb05e5492e01f80ef249e0d0c926925324b21104248924aa4b308441fe830ca497494c926803f01de492c92ac7910f2645f2925d253007e03bc927924d0d4e0c2c1088e3b088100fe929924f249a492c1a18803182e0c4418781f70422083c1ff803b180612443c88ebb24aa28ac543803f012a20ec09781bd05e60bc413883ba807f0cec34f86a91d4e17345598135055200fc1185257812a04da92ad24d06860c4418783ff1806187c926925306860c44927820f00760c3c1ff8c03092203240579255024e16a492b852d09da138441d85fd0c8d495e3ef87d524b94956926925306860c440fb8211061e0ffc927820f0076300c2488ebb1006305c5439255019202bc3c887df0faa495c54c85b724b24976666844aa4b314b427684e124b1496e0f690750d05496641d85fd0c81495e91785530a820ee42665255900628ac19d879109221a7c354803f012a3a9c6778ab29d773aec2d352539002200c557924d06863c341ff83fd22ae189c928c5c31e35493e1a1801501d642dc926924b068603ac188830f07fe300c06280ad249e49442458094a4a3031407580ad06860c4418783ff18061e4400a924f012a1a7c36b8d86a49f04bc0b4884502ad4936925834310021ffc4018ab915ba3c346a480f30422083c923803b018a3da40568095033a04bc59484070376055a923c7ff10022b744018ab901e6124c923524b868620043ff8803108e2ae456e8f0d1a920fe41088b4f249303cc923c5c30b4549162b188090fd1490e14582b696ef1b445bb50c58eda4312920c347181d24c65ea8341126148fe06482f0a17b17346a480f31e1a39a46158c0291d30ea41d3806c843307dc1008d4914c1081e1c4810d082a1fdc16e90bd0432081c47481e4a47b20044028a629fc7192c7f18640a4770c5c186831107e203fc543923b16a62ad2134c269049948ee19d8a2aa47306dc1ff80ef034d3b763508edd0d4548de02484cca46b1a9c35086d7092d48ce10786eca4630e641cb806ca45f1b5c61a43a5874a0e8c036522d89b222fa915ca2b0d8e2ab2914c3891c61489e1f2830ca44b28ac19d8a86a44711ec3018a9aa0d7180c89b491f8ffe2d1c2c1891e84b7098412d425d84ba41aa910c3171045487e3f987f71491487618b82f31d79486e2af85bf0b46134c0768048a433486451786bb1591486635686c7146115c656886c71471016e02d8570a0a3016c828507580b641d2840c05b210141ee02d907a8013016c0044bd180b62f42220c05b08812f0602d8bc09733016c5cc4b4f80b62d3a594c05b1651004602d8010801f016c007401380b6004a75dc05b1d751d2602d87489bdf016c6f749b180b626c24bdc05b12f5315e02d8c5692df016c4b7496780b6259a4b1c05b12c5257e02d895e968b016c5a2406d80b601b25f8c80117e1485e36d877f09161a9290acac5179e2bc2909c05b165e003c0098011007a1a92908c77d13fa1a7c2458c02a41f16c46b7520d913e1fc41988b0aa41720ec41f8ac699af193c66b4fab80b6004c7d552098a7614fc650520795d60f3c54852058faa2fb2901c7f702c9480632286490a2a15828ffc80f1a6d41fe02d907ea3fb09c48fdc17b077547e6064834d05e1331e6638829145e1b2c7e28a28a3ef444c5164fad80b6004c7d6516d80b6) (ReplayFast.packedGroup 6 0x4a645c7ff10022b744018ab91ed2025464583470622491c65a4c8b952e39d444f8aeb0b8616842d181310c32187424981bd0c6e24ec4b38dfb00223fb4498c28d0f9d055e3ff880115ba200c55c8015015a24c47b480950b860d5c2d085a30262067c94481bd0422055c1fb91de926300543ff880115ba200c55c803f1262322c8ef819d07da451600792890c324a92645c7ff007e200c55c880115ba287c00b881914aa1f8464585a7091a1a6c55480bd19860b940e98b4d15a5322e108801517a124c6409835d061e0c440ce8211043f2f44936403f90021ffc401803f043e287c55c8add1262322c8a284950b2e1674249848d164e2aa451d85bd0da24a9c0d292a118064a2454b831107ee184493c889f1cea2bac95480ad02ae05bc0b692a310da1ce456952a98ffe200456e88031572123455486d10b7a0bac063896725463cec5695279867e49e2953c59d255545163ff821f10062ae4645893110022b74953914512764aa48ef5145843e1ffc400880315724a9c498803f143e4ab40d192af1552451430c917ca56319e489d514595ba28ec368833f04220c34353834125322a5c8a28aeaa55f24c495681a30ffe200410f8add10062ae49538a3b0c32004c108830d0d4e1a8c1a08751253249dc36b8a9715d62b94569889f0e0e3822956c7ff1002087c56e88031572322c953893125570c54954c21117a14a9e3ff821f10062ae449881a5254e186460152a78ffe087c4988c8b253e20043538adca53f069429f829b24d3003c009893a9f0f3fb43534c8b8ffe200410f8add041e24c44018ab9102628ec7c38c8b155249a424a859d062a0694008829303a2074c0f58ad30fba2d5a934c20f193e1a9c29f8fed1bf6068c8be92991d5607ac3774c8b8ffe087c4018ab910022b747c3820f12621f743ea848d193e1a9c36b86db0a7e2b4c5758fed1bf6068c8be92771d562b940e98c8a9fdb14fc0d2829b00213e1e35486d1193e123455449318ffe00fc10f8a1f1262200c55c880115ba49a424a92a1152e0cf42468aa90b7a3fb45e58a3a835b06b47c352699fda24c43ff8801043e2b744018ab9007e287c9348a97067a169c2cf830b0b524a4e82e86a2a4d3087c3ff88031572200456e893107de49a4575929f0d9a00fc50f833f1fda4a4a952c0f90b4d4a7e10f87ff14753fb63ff821f14761ffc10f88031572200456e8931253e205c40a803f143e4a94953846f092a1234554804125422a5c44f8aeb0da61ce47f6867ca54f4a7c2d38841034203e4183830b22da1a9c14d917d080e14e41d582ef203619e4225893aa54b1ffc10f88031572200456e893110264a942d3859f03420c1c1858b7922da16fc37752a5843e1ffc5698817102a00fc9518a1ea5430fbc95052a38ffe200456e880315721234554804108de3e12950cc0306820fb48be8310a53f2bc473a889907de0fb45759269253b125494dc011251149a65bc85a6996b083c49d4b7986164a6435349318ffe00fc10f8a1f10022b7451d833f10062ae45bc8cb5126249a42469279155149a650f8a3b067e169c2cf92990b5249a457552778f161e248be4931943e2de493b85a701f24a64575889f11322a5c578834112614a663bf878122f949de24a869d062a0c348be83410f02369654b889f15d532d63ff821f007e287c4018ab910022b7451d8da5061a1a9c350834108de12343548a97155216f40208cb5113e2bac3698f8515a532d62de86a91969369650f8b79147608445a7869f0b3e1aa42d48cb5143e2de49368211169e083c07c830914760cfc6d28aeb113e226454b8af112630eac61b8931019536962cf85a90d3e034c51d8a1f1f061b4c5548da51b0d2de651d808301f62ec418a8dfb0b42169c54b8493091a1a6c34e893b15522de473a889f15d63b0431c863f0aba069c004814512ce21b2760c7d10f9209bc15a4b798da216a465a421f90022de41ff8ec101f618a460b8315043e2a3494a888a843f2de41ff8ec101f60c3c18b8315007e49dc41d821ea52f1b34949c5bb1051331e46d88c0843f4a5c949821f01f618a42d085a90b4e2114423929725264a542468cc714124a0c5084cc7998e28d493c8aa2998f49a466352978c524a4c07d8ae914721b3460fcc1f0b414a5631480fb0d3a169a949c89f11364a4641d8ae8a4ef2de4760862907fe200441d92771136222c3be8adaa51f1d243e6527796f20ffc760862910762004445877d24ed49e63688d789d83200c92f8b7907fe200c4008aaf1d822a1c5d88341034606541868435074e49e4946c77d111549e69218438a497490c13582ee9d83200c5bc8a2b1d8218849254ec19136200c4008aaf0ea21df47608ab30d9a026a925cb7907fe222a8face3115652de601f880110062de460b927907820fec1fe91f5141e2abc5438a7325020cf4515926110762adc1bc84150f220cf414f82a91566155c3e886a90db6492a8fad27907fa0fec5bc8c17007e186c8fa92872512169a945c70922554a262498495001e00f2943c20f00221e4472d51f58c36200450a8a8d14f2455c19e85bb23ea169a942c17303854a0e1bc9112a3eb0f045a2852f1002186c41d8adb113616844008379082a20a48fa829f0d521f4456b52818026003c0088988a4ff169c24a914ea4f32de460b8801062a49e493d8a8d1076)))) (q (q (ReplayFast.packedGroup 6 0x7fc3b4868e9edb07042e1834d1eda10ec15882b32552191432487ff0aba0254036817902714aa630e861924d13db61a685c3038223a41d3855d1e46192402d861d0c3249a415884391eda1f3a934c01124d14a9e28985190c954a7e1f68438900b1fe433440f78fda324201fc03f100a03da94bc7790ef645f294ac37111d22184949ce3f15262244577527199aa15e42b28aaaa47b01b4474923e9873144c2b047ff8abe30e207bc0f714ce1ffc53687d5247a29ac44c8843108a29949388a5ea4c344ac511523d8ffe20ec53651f58bce017a77ac61b11153b4609e8ed09bff227c19d8d1681ef201401f8dff0ffe29b491e80f714b21df477a928d18760fd4745927f092a1a9c2cf8213002a170c07e4ef5900a00fc6ff87ff0c3629b260fc2970425200e3148c1e81ef1ffc402803f14da03dc41d8a6b108a179c52f40f7807e1ffc4028a6d01ee2984401883b108629ac6818a64983f189c59740f7900a00fc3ff8a6d10062bf407b4803913620ec53540f7807e37fc3ff880514da186c01f923d1bfe1b4c61487ff100a29b43be86a101ee300c44540f7807e37fc91e87ff100a29b43be86d30d3e124c3508fc501ee3bd44c040f7807e37fc40180f7183d200e01f8dff247a1ffc4028a6d0efa3f1452d86d114452006075835c82231f743ea8daa807f4a4c4008111100620ec55b91f5110e220c01f889911362acc543861f0c424a0493d92590d4e0c544fe834723b900fe401803f25262914088884714e620ec55b837f10862ac44009295022247d444188010d421a7c108853b0c42453a8fad293100604444218ab1108e29cc41d8ab7007e291440091f50efa2acc384889912d547d68fa888b022147d6401803f25262914088884714e620ec55b837f10862ac440087d507fa0fc41ff8885150e4a0493092970d3e14bc76091f4a52f0dfc94ac7d5195a38c455686d315654a4e4008111250f41748a283fd07fe221493f928706164a5a8a2c88b228a0c5494a926ca0bb18a431388871106453c108831520ba16747544801a53e00fc4008a4b14620cd44018aaf0222494450a883b25262b6a951c83b15b54a7e4008803155e186c088529b81e60d1c1895297927641741fe888525121a9a949c8470f1a29e293cc78d14293aee009848f1d7549562df85a2a48f167418a521b8e1225aa7cdc0bd14de3e6c54a51df892600f28a2c0fb24a9417649d831523be4954624c81900712c3e2dd85b7141924ee1ff9124902b115465841118ffe200456e88031572312449d80fb022208445a78e13165d044649d87ff10022b744018ab901e6287c0888aa9091a16ec82e411192761ffc4008add10062ae40798a1f007e295440a8a970222204c2de8b0f06ba0c3282ec7ff10022b7401f8a550222205454b833125252c3e198830720ba45b249dc8030ffe2ae462485a110022b742d18493228a0c540d28495007e295440a8a970662486c587893aa43700441fb829315063c540e84b0f87821f843ea800f07ee2a0c1b982df161e0d928a2c7ff10022b744018ab9189216847f6c211041e2f42624c03f0ffe295440a8a97022228ec2d483310ffe31243ff88030b7e2ae27b6cfed253d35e61ae831098932f2c5544817a2d61a8a40ac1110ffe200456e88031572205c6bc88150422083c6248c29165e3c0e07d8cb597a2169a624c7ff10022b7451d8111102e35e44018ab90d521b6c5548c490b5216f42d180f3143d312601f87ff1892295240ac111102e35e43ff880115ba200c55c8f031eda205493487810d4d20563ff880115ba35e44018ab9102a0d1c50f83170efe485c65a86a49edb1a9c3bf878100213c0e07d83ef062935e63ff803f14aa200456e8803157212345548a3b066a1b447818815068e35e278bc49507de0fb494d4f038ffe200456e88031572123455486d1007e295419a8211169e39a46bccd79143d32d655486a91af1312619a88289033124c35348178ffe2bac088880115ba200c55c803f14aa2de450f8a3b066e4a5a088c7ff10022b744018ab9007e044440b8aeb113e2a5c40c801516f20344033817102ee312415b843707de4512624c21107da477a40cc0cd019e03cc7b485c3038201a40bc85a10c9618642b04817822220643ff880115ba200c55c803f102e39d46248b79019931260578015002e2de406880671892123436d921a98932aa452a8a3b03de0b9456986d316992de67b48b6f812a317240bc111015e205c3ef87d518921ffc08880af103200fc52a87e10faa28ec78187e10faa1ce47b6481586220c3407d83ed16f212548be44118ac2192a0abcf17022504463ff8a3b1032205c40a803f0ffe29544008add10062ae40ab80d301e6287c5b781f706160c24107811115a602f465a84109f0f22645754cb58fbe1f5466644118ffe00fc52a880115ba3c4c36b8cb5155104460ef822b053e02f408881a9082210e454b4b6f8ffe200c55c815701e6287c069803f14aa2dbc6348ad296df1ffc01f8a5510022b744018ab9196a2aa42468b6e996b02f440c88171917010408941578ffe200456e8803157200fc4098157191632d41ae83110422083c5e88bbd127532d63ff880115ba200c55c8cb5041e37ec1f783ed002212547c385a6996b1ffc0ab880115ba200c55c893b0926169c95588030ffe2ae41f783ed0c32) (ReplayFast.packedGroup 6 0xd046c353bb8e1e25aa9dcc76511014ede1998e6ea76b2b443fd8a52a76700fc5ef536381f2123c01e52d7a5ae4d8c5688a530ff62cfa9d8c4b327494ebe545889115a54eb654787651519378690f8de1152e29545f38a3aa753487c9d453ab8c661f3a9d3c6db274d4ea643d937ca74f1a9c9d2c445092d4e8e05580fea74300fc9cfca7f12d62942978c88d25e14e76571876515b54e6e527889d14814e6653b8a7f160e29f29cbc3b704ed4e56007801aa727080448c4b019136368a2efc84d0bbd2bde57b8a6906322a4a57bcaf716014e366d191a58b6e2a622efd36f234a067473b84c50bbe190297cd17d0f3a4be418851a5a34a0ee49c685e0a723184c009402395a62b945548af115d6193c011538f857a49129c6c845034a101c204936f0c26004c601917d08d20c442629382a7171fe43f78acea7132b4c5728aeb193a2bba9a7c03f269e2bba9c3c03f15b2201c577538595a22b8c5748a3926f740245294f879f0e2bbc4478ae6a67702a499d534f90122ad297fc2c3258b158c6ef51a5852e0a6c041936f26ce0f04422883f0d4e4dec9bb92ff07da4d3c96285ff0c22469426288332707109432551a58d524bac8d2888f26ff2aa456e899915714d3e9af9343089a1aa496285ff269d4b169b783b90bc24b1473b52ffa6ce0a5c14d86a7107e211422686a908064bfc37484c517fe4b5a97fc84526ce0a5c14d86a7107e4d0c9b783c1089a1aa49be937f098a4bfc32053819cfe217a9bfc6a9089a20fc9a1937d108a4d9c14b829b0d4e020c1dc83c11cee178497fc5ff25fd4df641f88451d294dee9b3829705361a9c9bb86e6a6f3382c573537785360a349b787cea6eb368c55b53738b6e2a829b8c03f1ff539de234846d002e39da9b7c4c30a2611b29b6c28d053623a428987cea6d73eec321536980d201ac1dd53678966111423452d7a5ae4d965788ae9112e2a5296bd35125ad4d8e43d92d6a6c32a2c1c48a48a6bf4d2c536880f15b94ca652c8a652652288a710cad7146a299c50c8e2115653e1e4468f86a6bb4d743f587f714a14d569aa93408b2f165c24b535d95da1fc452952ff8c224bfa9adcad315e21fcc74a53598ff619ba9abc611092d4d3673f934d15a14d5643d9353807e202c534452d909a14b29a8c88f25b14d3e43d8e94a69b2b8c3838ae8a68f2b248af8aca9d2b3a54578533d945627745434da19476277454b452d8a5a368433c933d1092369a9a2c0a114a14d0651d8aef14aa0cd451d8add17e22bba6d0c52d2682130c25984c50032113423583b9267e01a499e806b002a054c2f08849268a3682960ca3b15e22b4c56e8ae5152e2bac15492c09b43004414d83c1107e4d1c2018da117fa07d29a5c8071016298a6d0c0111d5236bc9a181d30d5218446d0866f15a22b4c4468ace9b4336bc9a18da0a68f0a6c754828d268e07d29a4d2f715dd4d1e5ff87cf0dcd36863378dfd155a2b4c6d085ad25ed4d1600a81530c2a17829a1c7f50ff22b4259fcad115d22cfc5715341803211a423386790a1a4cf699e933f834a06742f0533d8022300c14981d0a67705ac0a95339807e208299bc087010a0054424820f03a24824126806702a6178499ac5350a7232825c2cdfd15722b745c28aa8a6672b7c5668ae9146a4cc63878d04a65f292c986ca45149a255c521452d80324c34271852d0a6e4b14233532d8ea64a2a995cad9146e2a4c5708aed26530aa43a993278e121eb2992c135026e05c40675311807e4c4455a53198ac62aca987caed15d228e45358adb0fde432a986c84d261e0214043884508124c343099318a64723a4990c34105dd4c7e2b18a72a6334c640428019002a21242f0879502a601a423384b30986150298ec019002a17840a9806908ce4c6e26284b30b3d4c6633c80870032212436b820f08ce0744035824ca61b213498780190dc2119c042801526194c5e0a9806902d24c562339313898a130c3215311807e203456c530f909a02141dc8015003211ac986c06902a6184c2f0530b95ca2bc46318ad2a6134c14983cdaf243e4c02982cacb155a2b2454e930388f60422980c66f18c629340ef8a32a5af487c74a4dfda5ae37f455c52ff9bfa21ea97ec82125f71fac3f68ad0a5f3108c3e74cd78fe6335a8f2d29323c94bde570915f15b1368643c92f51b423e867d08ae0a5eb2b2c3b28ac8a5e71fac75852f195c2318c56752eb954e4bac57451a595d62b5c56f8acd15664b846fe91a4a5df2b4456d8a3923de294a976d16514a94bae55b8ae312ae2b6a974cab315ae4b8402e52e799ca2b72972cad719762b7a971caa7156e2b6c7f38a1ca5c32b5c23d8aa2a5bf2aa456e8fe7143d37f64038dfca3d31d948f44daf9b5e2b2c32a8ac8a5bb2bc457192db99762b6a96ccaeb11222a4296bc80d1bf94b5651c92d3807e42b2968c46908d61314967c5130c814b365748aed15c6327456852cba59620444078aaea59729744068a62a59311ec69b52c789864b162628640a58700fc534881115694b063a990348983130495fc51308cd4af64478876a577223443d51b7901646da95ccadb0bce2af2619c6d918654ade034806b07794ad604a8138a56716b43088ab8a55f0c5c3f7803f1046209c73a85bb069a287a956c3d507ae2c42955c03f0ea61954359868ca1e700fc19b90f28ed3)) (q (ReplayFast.packedGroup 6 0x2b7402a8ab8a7472aa451d8a5515720cd42d88bdaa59f2b8c5358ab715b628e46c28aa69af32b845528ad9156a24de32a893693432aa452a8add21e6287a2efcaa114662b5455893e3142d14b64228d790bbe19e435489a10a5a1b7c36a86e326be4b3c9f393830c224f749d192fea7cf17fc9af83c117fa16a430892eb25ce21ec447931925d14e8698c856327cd4d565718a6b15b63c2c51c52cfa59e10240438c0b1b4e178499d841d26aa4e0c9d093f9a7ba4e8e9fc888f15022b8c5358ab715b64e8c52953f995be2acc5338ad725c236029eeca8315ca295456e8ab914da4e8e15e92c4a7434e0c9af92ff1aed4e0e3fa87fd14a54bfe9c192ff14894e0e6da816514f64c7c52b8ddf14f14bfe51f8a3d149a4bfc52553558b4e167c2e48f38a1b7468c9c14d7795062bc452a93db12d514b642289a1259e1024146829b1af2177c29683c1089a35dc86d935d26aa3e1c8d186a927073c849a25355a6ba17fc35486e10da618443e7854326aa4d5c9b68aa5156a16ac9fc536d911a50129abd3ef2745436e29685df1af221144d08d77259e10240438297053619e49ab90db0dda1314261846511d24e0c17750db8bfe211496789a1081235e42ef867907821aa4370936d05de0c5c30890db27ba4e84a02cab715b62a9ca01c563226d4f765708aa515b228dc5348d8515694e8644692aea1b74d2486d93dca6af1b5c353844526ad35de8d192cf0812021c6d38297053619e41e085e1267610746bb94052437369c2f0844d0d521b84605921b1cb2150c2898467002e3eec32285a927424e8c9fc888d156e2b6c7fc8aa6a7f32a9456c8ff915694e8e5548add1ff22ae29d0d35d23463c849a452f994f242ee85d8a24a437169c2cf85c31e7135de35486d324361a9c7c393a123be16a46bb51a3807e4d4c57749a19af20fb442292cf0bbe19e429689a10dbe1b54371821528024be43088dfd2746184c8d192690026003c8f3916f0036223c90153a386922d9c6a182f3023e3b5297cc6d5042a0d2437185e125f22e0c2e793a306214be69fc85c126c526866bc83ed108a4b3c1e086a9134218449a7940326ba4be47c394092692208430985ad2501502630994078f36453a9a2ca7f15de4d1451b52f98bbe35e442289a10a5a0fb437086d3042a4b3c1f6861300264afc97c54038c264a829e5c03f0c5926866bc83ed108a4b3c2ef86792796268490d9403280b4b1c37654038dc2396428985570026119a90dd34f26ba1aa436986d71f0e4e849f7921b254b4a94540521ba43616b49f94f879f0e2bc4576889315d14e869ae93a127fb2a0457892a582ca294a7c4cf8914a926862ef8679259e35e429693cb07da211495293fd26361aa49fc93630b522682a00c50d088e119a4d0d35d06ae26847c3940093432bc456d8aed15d2294c50e8337134150069c3882124354d8e2d093630b3d486e53f8ae115ce486c52853ff94f21d6c53e53fd8bbe4b3c6bc852d07da1b849fc85570c8e109c0df84250f9e42dc29c93fba30217829fcd17d27ef302c2d353cba6460d0428682f326761782952d2cf25124a942d393cb22fa0c2c7dd86a70a66191a9fad3a127e32a045788aed1472294c01f80a0a7434e844108a7f15de480c52853a1807e4e84570870915cd310e52e8c4314554f7e47482f49af320fc6bc85ff259e211420382970806177c33c83c127be1b7c36a86e30c2237f49f893ed15022a545788ae914a61ff444b8164a7db4fb496cd2d926a2227454b53f394e6480c52253f196ce0d1417993e1023e2ffa9f6cdfd27da21ec9f7caa90b562ae29f6cdfd10f64b9a9f3c70915614b9e55492e715714f7e6bc85ff108a0f048f293e727da4d3c43d93dea7db18446bc53eb807e208a9f3c84523ca35e429692cf080e0a5c14d80870806177c33c83c10d5218449d8934f0d4e4f9c1a182f3018a01fc23093490fde4fa69c68820a7cf4b3c203829b052e021c9d886a7269e100c8f285ff0cf20f0435493e1062e436c5408a95021e2bc29f2c0c70159436e9a790db26914f8e23d8dc6a7c344ec1884d79a59e20fc6bc53db95ca1c24575533fa63e29cc52b8a7114f24c568208a08a5ef2a1c5428a8d12ae2a42967c0851b4e4cfa6bcc8450806177c33c852d0782101c043829b052e369c2f0933b1af2005c055814d06224f6c9d886a725ee3fac41692cea5ef0c5c33c86a925ee0bd41a1936903864c5297bd1e51bfa4d749ef882325ed3f0e15e8fc2a7b719e42d385a1096620b4233936905ea0d5c1ae4d79880e021c6d385e126760a5c14d867900fe3eec0a9844508c2118c0b686a705ea4f6c6bc86df27a535e61e091e526ba4f7c6bc92f6a7bb019455b53d38ac2191a6bcd33b080e0a5c20186a9012a35e49e985a927b94f7e54b8ab914aa2bbc1988064a7bb04c418381389af34e8c6bc53db8d4e100c1e0859f0b4e16a407985c127a94f66578880715b54f5635491e5270e4d749ea93d795da287446f8a52a7ab4e1c87292f727a74e1c41053d1951e457c54650e5952e295450f90e515dd4f3e0438400a79b080481853cb9b4e111c04053c98faa1f74405866914c14ed690f93b4a78f461c51f51cda39a292a8d3cacf15c22a9455a91a715b14f165358a53156e365450e53c394da0c7c52a53c1a0b62ada9dfcad315722aa48ca8adca77b) (q (ReplayFast.packedGroup 6 0x51de97d8822888351dc0078441165e0c52a3bc78104224e9a312c6230c4a168c73c917d1f922c9a611cc230f9d516ea369447a70e4beca23945aa8eb468c97e546b95020f645355469a8d20f64a355473954e2b6c0298ab6a8e34bec632946f95022bb45358ab7143a0b0c1ec8eb520b531964468acf18ca2b82a35d46b14ed51a6a348a60a8db4bec74a546b98ca29eaa34ca651d663a3a968cc4f25a1085e23583b900d617847dd8541032600540078217049e0a725f3ca3715262f9c528546794ee0f24545546595020f2454a54638eca33a2a30d1e528bf29fc54983c92691517653d83c9151d516e53f8a6907b24d22a2cc1df14a5515e15887cea8ab313c3204fc394ee2a2c7e18a48a8a7368c55653bba7762942681d41710c2340c6ed40d1909a0342a28c879289f513c3ad875515a9513e56b876515bd5136309854085270a4c1468276a8972b84573805f15d9512656d8ae917da2bc2a23ceb510455116574889f15293d4e7a98aaca88706848be5441a70e2b8451b8ad915ce4e4c534543d94ca1c2453354398ea644aa068c84901a14fc69a293f1286f368ca1ad3f3157150be53f8ca914a14fe61948bf09bcb28ec52a89f99fd2287a493c89511262a42296c5f700d9034606885db0a5910762b18ab681a327e433c852d0a32178c22686a901a2005c223844508c2211441f89271bca1b543ca841d270646b4a179365286a4fe29b2d2d926c950d61f683ef1706004c31c8540a85f37f49c193fd1bfa50bc9f793f30b5629c40b28a42a85f37f4a178cd527e550be572805f15d51076a07841d08060d14902c0631a8540f681e87f5240940f66fe886115c62a9c55b8adb25922ba26f2c83f108a19e428c86a91bca40f437654159952462e8c58a4ea07b1aa49d185a70342505481e934118061a9aa0ac5e327464e0c7c39414a7474e0c9f88f87269e4d149d1943927e60594a1a8a42a82b11342cf83570b5250529f8cf8727e1505699c943a9bcb178ca078de5083a100a6f2cde5282a0d5c2d3830712e550567c3934f282a2a9c55b943515d950563fa92949bcb0bd417783430195249e068852d002e20fc42289f908c2111433c85190bc60f0422686a90da61b7c2fb892708061074a0a859f0b4e170c6f25415a70650549ebd43727ae2a9c55b85ab285d50de55a8aa50b5650f29ebd3d7111a4fbaa0ad383270e4d2475e9414883b10744749433819631d61a682ee924f17dc03680191e82005c2f19433270650dc2d4863b0c7231d4493943d287f4f5ca178ab6a87b335455a53d7911a50bc55c4c7592624e0c9c383570b4e06841838407056610ec1b893d72876268451c8c7514a550ee50d8a51017a15ea4d0c88d13414f5e9c1886127ad50de00c859f124e479415983ed07de094400982770aae10843244927a7064e1c1e09349287250dc430837128360acc1f68926a87329c457985ab14e550ce1e0943306ae169c18393e0a8674c8c8f2938726921fbca1980cb06860bbc94a9437954e2adca1ac5ab15e550ce99191e505e60c5c9c38822a81f05e40bd82f4a40b2b6c574920515e14e5e6548a54a6830214a074d0f98de29ea2eeca7301ba2822068c9f90cf214b428c8c5917e63fac26384b309861b5c37088450bea4e1c28c8f8701a2100c98787f50b3e343c2ee91d791d20bba687c4250c91177697f934081a314642ee817900da475c99180cf01a2029c0e08d0ea3af19240cb91d7080e0a5c149828d04ee0edc06281d100fd17767c38795270e14642fb806d272e0fb41f785dca86316ec2d68a0e8bbb177420e854123ce45bc7db920324d14e5e32481970386101ca0f8293051a4e5aa17c7ef19a95096a12942da3e22b9c44e8a92a85350a4a15cab71b462bb2a14c7f510c1509e90e8822a84b2a54576889f15d1508e1618ddea84328dc573928b1525507e1a182f293f321244fc541d83420674056807ca8370dfc1bc8a40a8332b6c5768bf11471505e53b8bc3151550564118a7f146e2b64a09cffd14d15046a0884c50b3d504628c846c92630a6c4984de195a63784578540f810e1022a05ca81280b29ac54a8adb137a28e29c8c6a71b5d4bee97d8acf0fe62bb29bbcacf15c2318c57649f98a5a17d44fc535b959e2ad42b18dce967f2bcc56749f98a5a14642368c4f26de113442289f9034a2cfc9c852cda69a217259fd3430bc61aa496686e50dba4d6c6d78b3f1b5e4d349a1885d111e19a456652cd851a0a6c9bb87cf25994dde146829b2686178c3e7940493f31134296851907724d9c9b78c4f08da131442293430bc61aa49bb89f90dca1b746d7940a93f3167c42285e313f22b4455b8aed0ac616b46e749f9a686501400c80170db6503c3ce8085080e102432491c7084a27e2a07c5410026065c324540d80ca2ac29bbc52d0a3211b42629367089a4dbc42293430bc61aa414d82970d4e36bc9bb86e528172cfc9a6885d25b25026324842510654dde296851908da13149b3859f26de211414d82970d4e37f414686a926ee2adc57685ad15e61f3c7c353778a5a21149a185e326ee50169a68f8710b914b6424852ca80741fc17a5379959e2bbc576937915b114b6426852ca7cf1d949454989901e4e4a491c6d3280d081e4c4892f2806248a0e3c1c7040d14b641f852ca7c7468c57793c3104501565728aa915d6) (ReplayFast.packedGroup 6 0x81e354884913d2040c369884510021b845c293b108ce144c103931d270e52945c28f2127632b8451b8ad91e1629a2103c6a9108a21244f481030dc21b4c4008b8508ce144c103931da3ca4db4711c5ff1cb1081e354884513d2040c37086d3270e2004a5284670a265204068931d1cb217fc30982070562208c18b8e231d694c7623386790d524da49d84b8595ca2b7451d8a6d040219545c2480193d2040c36986e12902034440086112639522e7868d42a63b119c0349401263a17848c085a7062a12640438214a8fb517c57752d195b62adc553893715c50476186811d062920dea3e88370b6a2a62910ca7107922a12400c9e902061b8423385132802529442286d3270e5204424867901a211343548801256e436c9688e590bfe184c910936d14fe2b8456c8ab514a20af4a13c6551971488686d94a5270e488498bca7f146e4d240258a50a443081c15892210865081e008800f040d4b4686d94a5270e1aa48f28ffb28bd4a2643d928928b9436e9c38aef14762aa49f78a55066a2dda400d4a5100202bc99d85e10c26436c98b91e525a14c5e1a0947f05621f3c8b58eab29420c4a968d4a5270e4fa4a2f52898eca532a86dd3ef17bf3dc42bf4801a83e174ca454103a902212442289e901a22004081424f8b4214ec24c410397be040c33c846725a21bb4233806b00d25004a528f870d5218442f0933b23024c5c2d380150d361a5c944824f053a436ca03c2f308520bd2968c51300d2500496853b1a4420bba968c6110bc219042e1948c97bf2f7c7c38a7f15c22bbc5738f3514d12f7e08191a31f0e2f7c96893378bfe4c3e74b94c514f54b4635486791f0e468c0819401294a178499d942697bf2bc451d93ef14da0ca45ef4b73a3463e1c53f8ae115de2b9c5b98a928207040c594c6112635040e3548f870dae5294995944108ca468c33c8b2925fe23a49688c7502054b4636b8f87294a4c3c8d1932b25fe131c262933703824b4299bc6a905024bca995caeb15de2b7451d90cb14d92ca696391a329a23e1c2ff8e0290035204424884513d20344400932b0dda19e40688b2901f200e499b8da7280e3aac584859d26392ca6a6a8b2906294cae7c386790d52131425986d708ca4c6c31294a5270e0c5c995932327614cae9c394a51f0e4caa400c849108a27a406886792902534c40054d994fa059452754d794f6059452640ab815600e2400c80108ce144c0349401294a1bb49a78f870d52535c8c085e10c26501c108830d062e0d049d8c82326892006233936908ce144c03494010dda535c8c085e10c264ec4a0382110d4e0a540e894a105ea2002a6bd4d5280e184c3208647061e04b42e954d584220c52a69c845109227a433c86a9098a130c36b846529a64c8c9f854d3a69e3e1c32085ff26d653429f8d4a5269e3e1c9f854d19f0e2bbc5788a9714764acc19d8bde9edf3dbc54154cfa8ba533665d94cb94f20f24546548190925202a63c1a3298d53265418af1152e4f6c6b2405580aa2bbaa63c19b0bc152060428da72902119c28994be9c630dc471854bf8c2e52fc2f0549ba93621daa62ccd314f9530e31b8436a9832bbc3f58af0a97f064c32354bd963e29a2a5dca5506622a5a7adcf5b152152e6308859ea96f2abc5998a14a96b2ac4a59cb33142d0d965518a1914ce4b846f94281a8622ad42d78a1a847f0da41b28281047d52c61c48a6ea95f1ddc44554ad90422bb2723c16d1c8d2f6e01f8bdaa95729cc52e8a870786310aa54ca5b1902298a995c82326562b9aa53c6551055254e0bb8952a94b1fd43f78aec998f26f453441e3998e078a8a7ca910786299a754c2c314d12c268a78ea91611528e3fd82dea943029c01c49e9907e27a264eca6114ca29a464e8a6693d321244f4549f863e0cdc503549d94ee2c7c530549ba9321d6c5338e8d14f9526653c8e8d14c544ce3269132a92f2adc5298bc71439525618b84389f872b4ca338fc2a92729f46548a4e82a3054403e54918e3225aaa47cacf1d1e2b82a46c6470326070aa3aca611c16299a9c4ce0b15214daea27887693d327a4422936b0ea2313c7c386ef089a4b1c2ff8611269e21dc9c4536b989e3e1c37784b30dce4bec35486a726d651d430b86130c22453c9a78211268a3af4a3b5475a58e1bba9b5c46b00d61b9c37784b30d4e27841dc8c4f1f0e130c262844d0d52522c9b5801501520314a4185e10bfe185c309940727120844a3c943128e94dae5848ea926d6185c3098010a9170bcc17a93690856192aa44cad30fda2bba4f4c84913d1521e53783cf14ad521619a898ca907168c0538b2690030c5418688010071520630b92c6a88f4cec17a5377956e2b6c6408aa6a31336d48c4420b861e0c3401c820b22f94b461a6813693d320fc42280d1089a1aa496885ff189e185c3088469098a131c26186db13d2389e9bb946d269e4beca2391e50c9607047135447a8da4d3ca3b9447062e04140e08e9c93d318449a78c4f25f61134a3689e923ca192c0e08e2725e22bb2713c88d14722adc50e833f1c4d27a62269377089a313c30b86130c2251b49a785ff08d601ac4f4948103824052a40c06b26d251dc18b8ebf061a278417749e993d24054611842f056251fe8be830e93d351dc18b8ebf13d2350aa3eca0f0b622832a3dc78128ad51e653f8e8d14d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113435486130c22185c9a780131846131426186db271a4a244f8538d8c2e184430982b1202a1f3c0e0916b01fe0c54a2d4c23908a18449a786170c26541c42688492a8a4bec2ff80d1089a1aa461189f1271a11049f49478a71b4d3c9c694609847541c309861700262114308934f109a2124aa285ff0d520ac49b7947b0f9e1d4461193beaa8b0344354867908c2118c3699387294a1844aa293e928f955169c386130c2e004c30885ff002e0ac4aa28637037e070406593df1846436aaa2d3870c26185c00982b10c225294a9e843911d20c5c86d8823262f4e1c98b5543a70e5294410554186760192a9fc03f28ed54f630984370562004aa68d4d115dd54ee17a90daa5134a2443b5539856210da6d2c92715de2b9c44b8a92924f249c6d2553795b22a944cc8ab4aa6b2b845678ae70e0e523aa99c28b04ed54c66d18ab2aa5f29a41e78a92aa5b2a2c47f8a60aa57077c66b538da71a4bf2a94c5310a7e1f3aa93ca8f11fe2992a92d35f26d54c169828ad2aa4729945589073142d548630a8f86aa3f28c43b28a32a8af1e14a2b551d94ca0f3c547551b8a7614fc35355198576545e53390091445545656e8aa9157229b48208a1eaa2729b415d8ddeaa232b5c4478adca8b3516451c550f95d21d545785207a40e299aa86ca8d079e298aa85cf0b14d54d1e5308a8b079e4d1aa84ca8b0e1e2a3aa83c84d0205049e093812d24b9541641685cf12e504ae17a812b05dd540e1a19332aa032b8454789dd146553ce2d68aaea9df1fd453554cd8fea2bc2738c47b1ce14f269b28af115ba2bac51d8a9715ca4f6c3a98cdca78b2a7c2d88aae820720fc081537da8ce4d1a9b3d3c9261d4ccea6380fea5c70b0c97152ed8eb6275296bce0b14ed44ce9998a4e9c071b64354936513e244cc7008e02a2673f8c594c211061927c64248ad315e21fcc9be462587b2416a234cad315e22bac51d94ef14a9085e9768a3a8207085c0818e9708d21b7437284c526de313c422844d0d5218945948dfd258e192c30981c1170644cc9b392d713e2223c559902314314d9ea7f94fd29d54b5ea3593c48c4b085c0818e9708d21b7437284c508d601a49b383b926de313c9a1884501a2113442486a926ca189496094f326a918969b286a91fc621249be830d061e36bc0fb91810bc217fc3128dfd29ae533496b533794c20f649a3421782063a5c23486dd0dca13149b3936f108a034435482b926ca085a15cc4c517f9085e226846b2a0244cc9af806b057221243ca9337189e085c3215133a6862b4c5788add22662baaa80c06b068a3f1c5fe89e126d20bba74bc83f1d2d53fe5408adb15d23ccc53554fda406293c5258f33147953ee3ad8692a9f31d6c5d554f7957228ec5548a5514da287c020831b01ba16cc08954f3a6be3fac973920314964f9e5108a41137a28f2973ca2514f22a0c53e8a6f27ce29ea971c3270ce14b7e5478a6515aa26f45194feb95062b74784cf0914753a5e08186e30cf221140688feb18b25004034806b0a26212474b92b725be4b9c97192c58daa1b8c36f918927061aa4a7893dd27da173ca1b8adb15c62adc9628a6aa86f1b7c4478a7d146a293c50c93fb86fe3fa29f6c8330c820d4c2ff94f6a5cf1b7c1a4830d248610ca96fd3830dc61b5436f86a926ca4b7ca7892e38b824fb296fc6df26ca4e0c37186d50d524b8c2d4882d061a0c3c0fb91810bc217fc2cc8dfd0b9e4b7c95292e6a5c74b8c9f6c61127f54b8e36f936527061b543ca86e30d5237f424d944d1fc60c3418781f7298e460410585e101d617fc9fe92df9bfa50d49f6856325be5334a6b4fe386963f8a74bc5130dc6500462c86d50dbe19e4a7c834f05e653cc5fe90a10b524d7ca7a94bf267617842ff92eb286e4b9c9718e96a7f74fec2d054f3869e53cc6a154f980d24da44f482f505de03144168fe2a9ef4bac971d2e3111e4c62971d2e3111e2a8c55985ab25d153d62e78bfca9e70d3c1798bc5023e2ff2a78cdfd25fe2e12a77c7191a0953b65648a31151a363c52554eb94ee4f1c53c8fa714f953a65668a351522363c52754e7936a29aaa72ca35152226d453354e3945e2a2c4de8a60a86f29c453c943714f938867108a4ea86f29cc4ab8a7aa06b2a341e18a6297e70aa481a49e985ea0bbc1a880ca8207040c2fa810313d22fcc36b8c5897e7040c4f4884517e650dc7c34bf3820627a45f994378dc23162758c9b514d12fce42281030a32178c4f48bf315b22bbc573875b15da29fc9c38679294a4d145e18a93264652f25f9c845020627a462c8bf30a3219e435484b329723ac2a18c86128362a0c51f915914dd3ac6a52938726ea50dca7094df11d24c8c7588c7528615386411833b29a5537e6d18a86a9bb506ca588a3ea88b03bc8be51f1a3e25112a6dc86110ba376c3848a7d17862a42a6aca2514f229f4865d0cb14ad534e6d18a2aa9a34fbc57954c599d22a4a081c83f020552063ad8ce8a63b043c7ad88769b030594648cce91481200656d8ae30eca51ca103caef15ba28ec5548a6d1572530419485b11921040e40089e902061b4c37094811092211433c86a9040e5294a00846700d2360290eca3b27f229b26c0d3870c22178499d918117f2169c2d4846f263a48745708ad91b0229a2a46c6551b85487690e8826a63b2bbc56e921d1921) (ReplayFast.packedGroup 6 0x40f494a88e913d14a563549383019e46249ee94f1252a173c0e0835325694a56a1b92eaa07b0d245c1830d0c76447c10a44c38d52178c9b2806d098627a41b8903d252a53343fa9464a52b4d949e494db28c9130e9b286a9076e4e0ca7884c3062a0c34416834b01fe021474dc1952401130e2618214825701542fa812a87433a6c7b7412b909a3a5c230812b0dd90946734947e8257211442494a5109a3a5c230867902a601542f180d1089a1aa409593d70bc604ac9b39387003214642fb806d04a20dc4a144251856610dc13b863d04a20a540c3412ba70e529422280170a32178c226859f0b5204ac2fb863b0b862e5c036826d11d210e41d0943a972f17dc31d8b9700d904ae2d49387294a4794a5685e328624a54a0782f50256032a9b6ca2b155e2ac452e82011ba94d5ea529356a6cf4e1ca5291e528fa4d5ea7094dea67700fc56c880f14d14cce7b89514a66341fc4f453178c7a10da989c55728994c2e5188add2a1a316a980c78311154b1632a8690a4371c3c545519d8daa1b742364fc3a6be3f0a899ca4f0ffa53627e1cadd1cef28ec572939314d933ee67d8a4a9c4f203471c4e038ffa1fe452448018dbe1b9423644c794e228a454f8a5b136a2a12261c2912a650ae62db8a9e82a7176c02ac0d12a0e005c00c8447088a0154424883f0572131c422884d0bc23eec3548647235a130c289856126de021404386790daa054c40082151c064e0c9b294f1062a0c341a593329c07391c4168644898f111c42685e10dbe1b9473b936f297d0ae6422884d098e541c424805501a2486c2ff8019002e11343548611258a380c36e8e2726ca0ae42344e278c2217fc3548e272615380e9b7844d08da01ac35486e903e2380c9b2931308d311a47e191329c0701a4354919d26d227a47019301105a2ca28cec6a9233a4c04989d50517f94b16308921b010e17fc2238019002e19e423086d508c64dfc2b0931326ca4c5c962950527d94c5e1a48b83216e173c99953138c2217fc36a8e2726fd4c069a6936708d14bde29f879aa437184c30b8012a34f4bdc54750e58382287a7f1cab314ce41cc50c4fc3911e2b8c51c937b15a1389e6fe936a92e72a845198a4d1286285a263c83f2a0e185c30980131092034402a88450db2184437286df0bfe006400b86a9109a3f0c9b7846d00d607c4263882d0b9e18d47448973061e4adc5c2953d1c4d131e2368069089a4a9c41984c70386389c1a88de0898f36bc6fe82b117fa2e0c3e78b8523121d4426394729f87211436c86111bfa185c37286df0bfe006400b844d0d52439431b8635268611b403488331f8627c40e18fe306a24d54a3493a89f872ff45c18fc2a1cb211436c86110dca1b7c22686a926de11b4325806b105a173c0f88e8912e60c3c7e1cb8526aa46242634e2798ca2a9c56d8c9d93322ada632c891150e2a344cc8a8498732f9c54c85b9141d2f9e2d585af14192dce54e85b91425131e9a18daf26024914556444191222a2c5478a8d144e2904387888880ab541c02a8441002e111c7dd9313088e178441f88451092213400b8fbb089a131c73b808516e616a461c864296e71aa47c38b73269a4bec97e948e898f111c424884d0bc2005c7dd844508c6131c04293d2898f20fca528679108a3e1c3548801098e167c2d493f4928f2bcc9a244c7907e211435493a28883541c2238055107e2114424884d0bc2005c7dd844501a21134354844123ca191c32284c70a261f1c2d4894711d210e4a63935d062e2ea49a78be71d2a4d744138c6515d92f9e2238845088a531c5d4883f002e3eec32385570a86191496391e51092113435486d3193a174c9ab88751cd2486a400c947288d1106a838017088e01547dd8645098a0154a838017088e3eec32285a9107e110497d85e10276211400c8849109a111406886a91002531c5d4934f1c4e11b42e9806b26d207c40958fc310422f9c53f4e278c8a16a497d86a9297e131c28988e9104229fc5768ae127762b3a400c5e1109a39da220c0d12a0e005c00c8447088a0154424884d0cf211843698845270e20fc2f08fbb0d5211042d3859f298e16a42e18947267603f417a84c706ba0c340fb92dd27aa533c87244c7886e1f1c32344418bc2110404194c7042a0c543548207276219142d4954288834e1ca5286a9128e4ceca9d82f5262e3fec72c87c7086d015641f884d0bfe541c00b80d1089a1aa402a9521108a21248f286130c22185c00982b1193a110426284c709861b6c80a87cf038245ac74483151c4d11062ff9521108a21243088c9d23ca185c309801305624d3c068844d0d522004a3d84410f02144c31b946d274e54f421c81f711d20c5c8d3888d15c22b3c51b933114a1469e8c4946b05f629aa400d2fb269e1aa474a8daf234e22344004c9da3ca1aa433c846108c61b4c61190db26462e12611d36d2a6d0156426950701a2308c02a4b73a69a4bec3ee803f0cd22b3a02ac055109221142238017089a1aa430986110c2e004c37393f128b64bec9a79535193a51dc19494d280ab118c2308679109221142ff8447002e1aa430986110c2e004c02a93bf27e22dcca2dc211062a540c1864b73a69e52949f48b72a77f4d3ca68934f27e24c8c987538d8ac62ad202ac845269e21249b580549847541c4268845109255142ff801701a2)) (q (ReplayFast.packedGroup 6 0x24944d093b1287e0d0492d852d12fe388c61149a18dc219d4354888d167e0d04a1f925b0a5a0d0433a86a925a218441ab86471a86406c0df8677216e01b428f80f909ce25da492d38713e1042e41f884d10924e1c354892515da29fc4d08c872882480c5288aed15c22b643b28ce9152652940858f21868216fc85e861117f2167c80d8d7981f2121401e4c878dda2686492883f0cea1aa4424884d14fe1b849d889a1190e0d0492d9387287e35e44bfc52d06820d5c308901b0c8e42dc0df80f900da25fc2738fba990f2124426945e934328dc56c8ae10eca4e1c9ae8a51009621e2492c7ef1e4220fc42689a11092321c354938720860d043768823184e4d9c49252ab8c2250aa613c34114724dd419f90bd143924969c388211092213441f9043184e16a4a69859f0b423c6c2dd8924984f20842d48823109a212419f8c272556167c2d08f1b124b121407c901b1249309e5048da306ae29ca4d0c7ef0dc23c8441f88490cea4e1c3548c2713420d0492d93e8a87f0d042ae87c70aae23a49508432a8774a8418753e9904250ec30893e8a4b701ac92d543b8b5214b43228641037e4fc62ae806ca6f716dc5384c27907e4e1c3548c269e434e1c79086a90fde213441f884926f6410a9d6c33b067a280a9bdd3ad144e208c6d1833f26f62a1a9d6c823287e5382821d3550fd64fc2790c83f10921aa437089a1109a212482187eb15b63c84571504390924e1c82194472759410ea1d8ce920862a12a23c82327d250fe19d833d06ae280aa1dc83f109a2a045378a2514e20cec58b49a193424d527fdd3870d523fea906cadd241a2952a1bc7ef26e1375653e8b1f14cd2f765198a65136a2a3a10ecab90ea63754993821d17b94dae2f885ef1179042e55a84a115ce2b843848ad90eb627dc4db936b20723e4430688b5121e1eac7df810aa86703ac01c52ab82564f4c9b5953107ba0f6c41085d528561c24292942f0b0e4aaaa17c9df133e183aa15cda3156150a633b873520e94fe651a93f915ad506632b868ca7e317549aa94d51042513c9b593d3163e0f6c1ee898f139e299ca1e85250b5a183a865d0cb1449321e9ae8f87270e1aa4a6c8c87283205945258a2127e20d5c9eb8b0aa833536453c8a25147e0cd45855411a38e287a9fac32705fd4fb61ec83291ff9140e45a890f0a05309e61393e8a5e70dfc15e8362984f4d746138a3914a60cd4a0c4c27a5e64e1c1ab93ed1442280c19b8c26a7db26349ebc335067e2812979d35d190d140e25484ab0a06152a103caa9147653045779387040e29b47b68329143e16f441352958c1a2202790d46522bd2fde1e08bf693434bcc4c689a106524fb24d0c5b714b519d633a80d0928f18444a38a1f0b7a26824f8c9f127ad321e9c38f2081cf4d749c38c8701ce27c45778af11552436c2db8357134127c64f88aed14722a9c94a8a5293e3223456c8ae1146e2a945288765013638e42378ab50c220d5c2cf85a7143616a406989f0a72f02f4199811281cf178c0738a83272e2bc2073d35d270e4fd456d8a8115c628e452980e722bd4fd62f1942f270e4d744c6882127c60cd49f6c5b714514f8e2db8a42990f178c9c38c8727ae2bbc51d8aa927862dda9ebcb3f2761321e9ae93e326ba4e1c9aa8f2114a2321c53f53d590f621dc903875b2a194f4ea278b46a77f0f045a453bbaa5e2bba9d4caa708f62ada9d3c49d08954e8e3c187ce8aa315443e7539387f20fdc008537d890a112a9bdc35714154dbe5718d3715d14d9e2ff936aa6b714b4264535783ee2462264c6470992191298dc34d24793eae0078faaa52b0cd45bbc5b716ed46762b1920e8a5b17cc296503d8b86471a7e5c3e72a7123de41088290fd628e419f8a1c8557232447b82aa9d2f287c649c33f104d2c4e0fc8b12967f22349aa49f1866601047e549478b86324a236cadb14722bb454a83bf86762fc20a9d15f15c1040e13883be81372b640848ae080ab015428c80d1233a211402a85f501a2054c02a85190bc621244268103088a026ca08934f25f61aa423686db1f0e4d3442e942a8137005c28c85e30d5219e436986d71f0e026c9a793a32896503c9ab88e928664f7a04dc6d31f0e11142f1859f0b4e026c01f944a813716a43698f870d52251c2e194a50dae1b4c33c84450a321aa485292b127be0d6c18486a70ea2208451b8ae715da2a4c04d8ae0928f52947c38946900336bc3374469a6fa2b4a068c0550bea0342095cda3155d0346422815300aa1464095846d08d627c498d88012686006426280d1089a1aa44268dfd10922cfc74b8bfd08d13a5e9a18dfd167e3a5481e8bfd25fd2cfe9a68daf25824d94a2788790cd2519a4f8c12b2686015428c846d02a6178c354884510924c6c9c389f126f23e1c9a6885d26e927c642280550a3204ac235815308da4c6c42688490032005c262936f0bc6113435489f1167e17dc8e3828101963a5c9de947128d92cfe354844d02564d0c4248055108a3a5428c846b02a611b498d9387285627c44268019002e13149b785f7238e01b40c3828101962cfc6bf8d87068251a24f8c845270e213442491e513e24d5ca304e97a70e2cfca1f935a967f50ac9838b3e89872a4c1c48a50825701542fa88450256015428c8801109a3a5c23084450032005c33c815301a246b442485f70986) (q (ReplayFast.packedGroup 6 0x28dc3db8ae10e1e150453f8fa9097a070450d870f156a27dc4b88c92897b2b6430986171f56157c51b87b705621aa480a84bd27620fb44bf89249f530dc4664c5e310c51ede51b855f0c2e184c7d582b113e21dec47487cf14a21c1444444f18216479407393870bb62b3c97d80550dd62bb456c89f712e21aa451b84f115c21c3c2a08a7f1f522ad43db81c11436324e1408c278ac619343f48e8f16f6450c65d82cb08a63c623dbc4c926b61ffc2f183a71992286a2a0c395124913c64f888e9184e29443db87790ef613c47d58ab5037213243ff85e319be286a04dc2b10ef646ba02ac5db15da042c8f280e7159e2b643548c9315c21c3c02a86130c2e3eac1588a3727620fb42198341124901562ed8c9301ce2b3c576810b0d520154552845925e1015607385db159e2bb46498ae10e1e2b6451b89250bb6042c8f2855f01ce2bb464986a92762026c26481bf0372190425e85410682015421945418f7e0ac41598fab00da138c2a040558216157c07385db23ca2bb464986a92762026c32084bd099206e40df81c1084e0fb47d583b900da015427191e087730d0403582f12646032c068c0a703ce42da04dca37159e2b843878ad90a5a0acc8e2863b038206e402489250566157c354834108660fb47d5809b099a03441dc91e18f6e15028e2ccb712493ea651b855f15da2b843878ad90b7e19240dc89250b7e4ec46be859e9993337c5284c938bb6042c8f28ad9270e27c464986130c2e3eac158877b235e10ec21b9349146e0c5c1e083ed282629fa649c10b0bb6479407393870dd627c461387b70f7e1de43bd84f11f562ad40dc843b086e1ffc18b83c11f520fbc50d8a7f199229a2611d39d1c712c8e0ef833516452cfe31a81c1246d176e41f91e10bfe039c9c5810b111a4e1c35491e515b618443098617156e45bc2d685630562176c611805d0abe11bc51c91c519262cfc4bf8a53066a209a4bfc34111d210e431a81c1009225fc26651c587da2cfa649c6a92389176e08591e523c2184c446861722de0ac43088ab70b5a039c2ed938b270e1dec8d786eb111a1aa480a8a390b9a324c50e53e98e820eb443651e1907e47829edc1d316ad01562ae80550a3e1f3c49884e30f394786085888d01ce2b4456d91e50bb61aa43758a390abe132432081c10b52287419f80f68bb7176c8f05349a4620f9c21b51e181ce1bac2fa884d01ce042c44693870d52479456885f30a5a0acc8f08b3f2692173431d8a1d1a1a294c4748cb6a3c317cc2af888d0d52309c3bc877b22de06e43ff8649143a16fca3783ef172e343447491e0a6cf005406553498abe2b6c51c86a9238e287419f85bb01ed4cae1b9833108294aae53982bd148935666ac8aa0a003400451f50db812602344ef847b0955115e22b87e300f127c62ae89f0a15b116463150438ee227b414188789ff729341bf8a7a994f074c6534fcf838210ea7d6ca7917862a32467c17900d908f60bc82f6821720fc0859387109208f456c8d5915c108f60738acf15da2b843878a3715b21bac354823d1526233c492c88914a1233e56c8ae11e1629a41a08cbb1f9e457a11ecae115b21d949c38ce914fe039c2ff86a906be08f44928ab4847b2b645678ae10eca2bb47a1864d13ee26dc9c3860b0c1a4d241e88b11119e3eb40fd823c9f5b1c3c37d49258b7e167c04dc46f013513c62af86110b7e249427886490ef606e47d5486b87a221aa7d4c3e707d23eaa278c7790aaa12242784f6d87f20fdc7d54f2f811e024420c4f21801e3eb2711c26d0569385e474843493e31cbc02a89f082172124085438b8e4a0e2c42f4d7d8682122424292a11cf2082a659c38d10c1321e0ff877113d9309e2af8c270e62061a613c06d037e4d6a4f8c72f09d620862f9851e843300d40198690812f0e4404b410ba70e1aa410c810b104228ca411c267196520864108823255650ac2d485bb0652285c78d8a6490d70264797458788b61c8c334421981ce4e2a095cce914ed042e9c3810b14620864354882310f60c5c194833f0782298c50a8f0d0255086635485ff1042208c2d48329067e298c50a8f1b0255042e08580e70dd64e1c3548765043221ac43b883f0bfe4bf42d4810908de161c2cf8a2a90d7208c41f8329067621ac65d821b19ae309c9aa486b90d6296210cc83f01ce28bc08593870d5208624bfc51b01a108664bf833f142632ec10c9452934307043ff497f931a2b424a3c39b10d9064e0c98169038508762af85bf0c81042e41f810b01ce1bac3549387043a2b2c52690ad146524962af85bf0c22061c2968640843b4e1c10e8a31149642b4564486b9976208c8af81f7062e35f210ec765270e087457988770b520a042ff855f238d08763b2810915e621dc23785a91c2d081e5178b4114c1042e07392fb1ff5039e424810b15ca2b740738aeb270e20fca608aef109a3e1c6bb8af127b61aa451d932b0dda1d4c8958a971e420872073c10b107e19d435486e110d647940738207068250fc92d852d15522bbc56e9387124a2ae47b88e590c26483c95080d31761039e41f886b23ca042c37094c115e22bbc42688490d52039c86d8947155121ae08586a9270e2bbc370886b155124962db834114763db43088a1f2036191c19f8041216e06a47d4410b907e212433a93870d52042c7c391e50dc2) (ReplayFast.packedGroup 6 0x37f49ab944f068a4e84447931514e621dc43c90390a4a0f74a17531588f64c5469b8a7aa62b11ec4478ce9262a034c2d58184a62b0d1485b9315203653d454753a18e0a1c243418ab103d64e8423d85ab29db367485b5357a89e2acc56f8e3915454c569ab8b66a58329cc98f93148a834b0456883b915d215044228af10eb64f6402a86e90b8a167c8bcc46f22f111a61a28468a583150442280550b0a0ee496b92c1159a2b4c403875b111e33a45458c5317f9539ea508d86a9c3116455452c18a820ee402a86a910924284a7092c11c162b7c5758a3529a33c2c533533784d609b417a4541a66e2adc422880d07722bc402a86e9299e4d942a0533787720154424884525ae53445668ad3111e1ba4a6f9336a9a30ee496b8dfd1092015435486e929c2533ca6892c0a9c301541dc86e929bf172c5ff499d933a2aa2a6ac0d320954b5e96b8a82a9a3382ca7254cf8b962ff25a0ca351682299a7d4c00f1f514b5e96b8a7ca92b53b453c53fb94f20b0c50a832718b54f6e2f19430a5c70f649714c43864e310a1dcc84907714c1e15e93faa32f465c9834fbba32e3eea9d7d1890fd14d065158a87148a0cb415e8d1ca613173c49653079456283c9db8a44a60b0ccc68e50a38666367a7ddca2b14ba11045074de188b22d5c653cca70afd370e9ed82ee9b17158c515420ba542082a609c64d16ad177e65d915f03ee0f047e344699f2a350a220c3d921450ee602a86df0dca1aa4a3780550dbe0ee442286e50d5211a42ef85c1235a2ffc2378de110660c5c2208a8115a228e454a8d8b14a51106403844118264c1c5428a7128fa33a2609c1091595177e6fe85df156e2bc45538ad108f64e7460945df9bfa370c9828459215a2b9455885ab26122ffc2e785de88d3015436f88450dca1aa49af947926be11a46e1caa9150a29c4a3e8bdd912233a2234c46926be42b45ee4469a75e11a25eecbdd14f531c6a498fba8773015436f86e50d520ee46388a3115922b545578a9f15b61c3c85084591a0a292a638c3b900aa211436f86a918e2370c1a48b83061a170462981f71bfa523c4f64dc38772015436f88450dca1aa47dd90a1235a11bc6e18af115c6542c51c4dc39b864c1c5148aa1292a2aa26e1cdaf14c24bd46e1530788b24c1a7ddd35f291e4db2638c3b900aa1b7c3548c71170617046288c53156e42b45584c7180aa211436f86e50d524d0463885c11e5646b45fc8c2789320684611c01701f90ee602a86df0dca1aa4a3788450b0a37f402a86df0dca1aa49a194cf292631c461180551706173c2d485851bfa1b7c37286a907723eec514895513b62a845548a71153a28343878c269f7716146fe86df1b5e1aa402943b98aae161402a86e50ea20ee42f984e30c8e3eec98980170935533ea378dfd2926308ca678a2915422aa454e870f0692335c4448cbb03a6290c0fb94f527c1533e6d7805308f64bd42b185ab08b2412c0698bc5260d31c69a18daf299e2a6455b8ab118e22ab2a67cdaf299e524ca3754cfa6860fb41f7916f0022003c009892f123a31c449954938b0a37f46d78b852926014ca56ca29154252567858a5aa92716146fe947d0eca11ec519902b14c9523e55c87651561308e5788ae318462a9aa44c5e319bd0ee602a93410aae1b7c37286a90ac64bd4a3e85ab08b232fc2f186410c8e173c0df842100da0ee49835481a39a2952a3ecaa10eca2aa297ad2f515a551e65408a3929ce2a5298ad31514ad51be9a18daf15aa51bc56d5477a59651ce02984c680ab211402a547184d609c421b546f959231c454f546d8aba23a2a34ca7d11322a02a30cadf11322b8aa2fcad711322b6aa2dc31b14a14fd606e93f4a8a7037c17e544d87e60fd47d5544ba622511e65c8ab4a88329046618a0aa857539456b541597ba2b52a09caaf0ea62aca9e7c085279d504635493ea95e700fc57953b180ca29ca9bac53d0a72112c0404799810a020c3cc535b8d524ce26c9c6551b25343ea0a8d0f29254bc601f94dea567505c42e886123061c641bc8a90a0cb003c008906512394abe1f983f522dd48de01f9374a3c308049624eb195b24cec758462d807e1aa431651c5905629a28d7c5ad156d43964f590db13b53ea6008801312393a5e5648ce51559358e04280870f0610044454cff837e191a64ad41b10bd324e0768038964719345aa80610cd125fe546833114951ede3268d528bb70c7c64a454195d22a54a408a80899305c40b982f081cf28245058bc31439015602a80e70dcd12f65598e0b156d015641f80550992039ca448aef270e28ec25e86a90c26185c93482b10a824acc4134541867e0ca450f8a6d03820fb4a4a44c9907e132402a87b715062bc40738ad315de150452a837f057a2c8c51d45418a8214b415985f311d20154073948915de4e1c35486eb1476157c2ed897f03823a5a4bfd2af08751ede3db84c980aa1504073948915de4e1c35486eb147613242af81c10bb63a5a492cadd111228ea3dbc5410be614b415992310a82039c02a948915de4e1c3758a3b0abe176c67f8317067e439421d45db8b5216eca084541907e12f2278cd630c8112f68f280e700aa2b4c57793871b41015641f805482170f24440405581ce176c5678ad902164e1c97d91e515da015427885ff0c222ad425e8999154912f63088ad90d52)))) (q (q (ReplayFast.packedGroup 6 0x285c32a95350b96283423d902b140554d641c831718b6280aa78d4f1150554c65578ab314561adc33a536387b2365271cc0531c722adc2b19363156e2b6c87592c1174a51e6553953514d54d8e71c8a951502294c1b982bd00a64d8c7648a391fd228729b1ce39267f2adc56d930b901a51e271cce39108a014c87592c110922e9499f910da58244343fa930aa21b4434546530ba5824ccc6fe8e832956158c9b18a6305864c2a9b1d53b2a62417ca0a84c70fca288c3b286bd26c554ee50389b5140553c66fe8add15ca1954a7854c9817a16bc5e38efb05b53fe69b294c89c734e0c029884521d6550c76488492a7638e453c8a8d14963fe450a553b94e62a1c5228ff9141d38e66fe8e39150a2a5c5478a27126f1af449b4e399bfa38e45418a7114f6289423d86bd021138e69c18563283654ec73e8a43149a2884a4086bd1c7154ee50282bd2a75550e0299542aa8f173c4175545863a41e2aa1c831105e54f62e78354aa77377450b553784d61f4aa9ad041143944365438a0b150a443452c553383a634c2a98c7e90caa5052a85c1eb169933de67b8b4ca91b08041184c1595e230545744ee38b9e3b8a960c34510613fe61bc8e7d857a24425c4cb89148a4b045154b898c9a30f4965856317ce5234a858587171239f4872902f16f63fe49568a291fb6290aa83d507149554be15e8fe8aa17416c7fc8a5aaa0f285454f8a312a070ccc4a153fb86fe0af42d4948d27f62ae48cb8c50a7f73fa47fc8a289f7720e42e08dfd0b9e172c9fd95030c9a53c47dd8c51141a296c51482c307b2037419382fcaa0b4c1451553fb9462298c56e83d927f5540e6298a611426443454e54f19ee220ac53654d188b2408a82fc3c320bd52365068ff9141d417e161905ea30729e48c18a76a7830c8c1e182c32781460e5389183134950ae52091bb950e337c505472d85861cb28cac27100d93fe632684590d5e46547fc86690ea246ea9eec0a902d6032a9d0c6b119ad4e1615e907ca6db2664553530d99be2822973c51d0a2a1f4a960c37f1a3949be35e8a2ea373292c8dc8a48a4a750ac53e4e7794ee289451f900914f539c68048ab080a720fc0294e6d81f242da718c7fd148537562e88ed49b0328ec8048ae4974728d4a688ade939b1c1c4e64053908a014a1dcc89d1a2d014e0298adb0fea29e41dc8ad72a222e8c525837f109249ba5d1c3b900a62b6ca888add14f22b5c02a86a910922b54a278709174628c48958a8d1b022c7c5314d81a9ea42841a787f5203642dc92980a71c620bc25d1c05300aa0ee453c8adb0fea2b6c56b8ac90e32544437494cf13f3359454648d7945237545154053908a014a33ad2cb26d911a618d8333140d085e8be800f2649014e029805508d20ee43549383042e2ba49ec93fd26ca46b42e08b83109211bc53591ff15c5085e234805300aa0ee4354867526be46b4424846f042e235c4478e7691af2bac5338adf289e523210bd35f2706085c6bb8d3729ad19d6234938300a601541dc86a90b8221245c192e726ca085c9e49263100e535c9018709144244ac520421795d6201c9c240539bfa015410b86e307721aa40298ae9154e2adc23d8d3710922b8a029c469270637f402a82170dc602541dc86a900a6235c33a93651fd64e14a1a875b1b02480c5128a5714e2080473848d7a31237f446b8ba31cda0dfc9ee888f13f228ea736d2c114e12e8e51f8a55111e53f233ac5cf03820d4c90080850209014e1dc846900aa085c3718dfd0cea014c5c1834900c616a442488d724c64c34a7888d7261a1aa4a1a85631cda4f745388e3914f5235e9d08a4e80a71b8c9c18dfd0d524d949c294351b022e8c46b8a83144a29c4537875b065a0e24029912b0e0a1a0c0e98d6091af158c9b28dfd0dc602541bf920327ba2aa451d93ef152e173c1a5847b065a0aa420d88d70b252e8e3f282bd15062e8c5384d81947e360452a54f1911e2a0c51d9307143d50be1f682b6a7bb0dfc9018de49cdb0af45418a710eb611ec73653a194fa28d49838a189cdb39b41e08ed39da6412a96fc96b14a9085e4228216968329144448a2a842f4e8402a8b4107721ba42e58469042e46b425c8649038211bc9af93b50d5221246d792df285d2d069d0846907721aa44248b40a7430ee423482170dd224e402a4217842e201c9d093d8842f4d949da938527fa4b5ca5682169b031d6c6c05385a2662baa97fc88f10b92d069af93b527ba4bfca279385111e2d02a56ce0b293b480c524547395d21d6c578542f946a2b345338a19149e077c5acc0bd16b14e865758217842e2b4a9cacab919be287a9b1d47326d94d5ea718a76a62b527456952df8d1a498ea27875315c9494e1a290b701fe020c1f790bb842a3f1a7cac9bd14d511a642284689bab255c5194b858ac637ca2a0c011272911a65c2884900aa0ee435484690a823f0c5754541a6be513c85091ad26ca11bc6ea8d3725be29ea234c055170a150437183b9068a3e54234901b03da42dc07c8f95068a42842e0936324c6494c1784b85909201542a086e307724bac42480550a821b8c33a83b90d52175498a8b85295a37f485d944f16824db423d895725be29942b194f51be6285a5a0cadf0caa2d0298ad31515d62ae4554895715c94c566fe944f26ae223c98a8aa110f20f047a78fc6a62b) (ReplayFast.packedGroup 6 0x2a2a6acc0530c2a2b4c57586ab10924f22632c0530c2a37f42ff8f09068a4b0403186a90dca21246a181d3215a54149688c6516ae3562856caf115a62aa48568ae49e130e84784887b1f2a158c4488a5913322a143728ba520e2282a800c0530c2a37f452080530c2a29541e485ff2002294c440883d29014006520889120014fd610093f4a9670bbc0f6931aa95b52cc532545d944e498c52c5447a00229529e0d3c114393e5654a8f9514714c2e9858ab6a6db0ac4395877b0f95308615e90689713511c5c48c2114f219544248a7a98431f5c30a8dfd0c26185c2ff8c21107e4db456e8adb28ba455c55785ff059a254c1588a1520e6298c1a48fa507da36bc04d8438a8bb54440b2536d907e1f5c326865528ba52b4a91936d2b06223cabb9196ab0737f40b2557d8c9a2b445568acd111e559aa91c2cd12a655f47d288492a4555f6abe8aaca95b37f416685cb27f60594a5686e317063b8cac1946b28e62202ac1c88f1fc552b656894ad159951763268ab915a63ba4ac14c21907e18546fe85ff28ba2b745468adb29963082a2ec5ff0c2a37f432a945cab072664554545da22e2124571945d18422a3aa82cad128ce3084545511790922b92769d55f151d2e26a23861517122abc2b18dfd0ffa36a453c4b89a88e18546fe86130c2e17fc5c48a731506479c88b883f0ffa479c98f8a73059a5414538847b0b5649148c4834907da3b4aa82ca81059a4fec8768a7ca22f2a0c41f9117286b2664538511794de2a044488bb714de2a0488b8c2c971320fc15e94470c2a37f41669383171232e455b53fb92a61b94ac44b89859a185c30986150bfe4e0c15e8dfd286a2e2465c91979572223c5594b89859a56349c182bd1bfa254c5c486df0dca465c65c8aaca32f0dfc15e82cd27f62ae48cb8a98a7f726645068fe914512e261bf82bd1bfa56245c48cb9141e2ab47d2954514b92e2615e8dfd059a19849fd8839062e0d245c45435859a185c30986150bfe4e0c6fe95052b0650d2a82c2cd2b1a4e0c15e8dfd12a6541465c8ab9155a3e947468a5cab13172c2af804921b1254e0e083530b9e55e404a8105027204dc075917d019e0ac41f68952aa0b0dfc15e95892a0a283aac6c2cd270637f4ac1958b95722a1cabf8ab6ab13158c6d45587952e56166c78a3aab07158c15e8dfd0fd130b6372855f185956065458911142555fe448810e976f2edc53e557d93322a72abdc911142955e61a990e78ba2439a497c00f00260044497557793322a8aabac37312214d061b99340a6db4db455b557386e60af44888d8f140555c637285d1105d55be2e681b70c89511e0298ad9288e19544248ae0aadb1194036556b8be215f2a23c0530ffa4c44a238a7e9837156c60d486b912221aa006c6b10019413e32c904ea0b3401482c54ad911e52b2736c0151cd948a644e9228a3f30ea48fc5569912e3f621c5c8910715321e4038c86a4c71adc4c44b77807e2dda879c7f121e537ae3cf9262977f0e7c5df400d9bd60032827c811209d53263fe94c896471fec59154fda69653f285cc03f217152b63cf94aca8a72044a294f67807e3d9aab3c809176d55963fe8ccaa92f4e0ca4b55638666330a86ec03f21b92f5e4048bd6809721bc0254b3f8c6e2cfa105c34104150aae04882aa91ef00fc47b4b978be62e5aa69c03f29a54cf601f933c9b4300fc6d0556191222f0aaafc8911ac95576448885c9ec71fec7b150638fda418a8a4c8112291415635e905481430b340504b05807e2c125b4c03f16d124463fe8910a0cb004c832438b8fe60e2a8cec80d2339321e3588c868b0f1fcc2c340978fee025a580c03f16014bf601f92fc8ed319543b450f38b7a43ca85ec34321790a9e44e82a6a057203c815555b8fea44d2908c6db2421483e01f920e976b00fc5da513d807e44f25d3c03f174d39ae01f8e6a9a1b00fc68645db807e176a931c68724c555663a08186a473188491c48df807e237a07bc6ad01ed555e30d92509b4700fc6d1518d8abe463276fc80b1dbd274601f89d093bb00fc4ee4b4f84222d3a6a8c03f1aa1229e01f88a6aaab00fc5af5553807e209a412c03f10492c1e01f8b0687430d7c1d04af7859a2bda9a8c341186d20de4098836a55321bc9a845978a76165a4a7c61b2551111e223894e80b709d402d441b811e024420d55518eba2c42aa7c44d19a9511e15e9446aa9b255c554554b95ba3f0c35b8a3aa96f52dc5315549a0be29b26bcc5c50b4235e42cf530d8d6e3c2a029c83f00a522de539930d147d014e0298b7d116d4a9657893d92549550e35b8692aa77203c17e5535aa6a1af435a8a34aa6b2a8c35b8a289c7329ec5418a7914ae0f3c8af48b780a638e45bf88b6a9e307ac83d51718a3219f245bce3900a62e1c9c18e3900a64b2c77188b715022adc5298a6b143a0c7406e88451dbe2bc268ac20117a522de0298ee32312212445b8a7314ba2914507837f1a2922de02992cb108a3b8c8c494f122e2274c53c8993263e28fc52b8a090b5e02f418e80dd022603642b68bd30b26009c464820108f622da8b8c0531dc62114a7891892a6a292c5318a1507b245c2a9ad2cb00a63b8c42294f10ac64624a9a8a3d140a0f642d780dd05fa164c18b847b1072172c521553580a63b8c965837f2a6a281c7f48a22aa6b014c77183d922e2)) (q (ReplayFast.packedGroup 6 0x29f45f28a66a4271df490955fb86a23552afcc79109221a7aafbc2110d49317e62f8010abeb2a541e78a6aabe714ec29f869eabe32bac56986c1155157be430871926c157b62228f12abd70a3c14586a0abd318cc41755e795a657967f28aa8abc70a4414a86a0abc3293caefcacd143228d4a818aa2abbb12548d655db97ce3352ae7ccd72b9d5766551875515413d5e7ab8ad2abaf40245144e6180d23982aeac4590c9e2012ae9d29718062d1435055d185361e6a74acaa914762b4c22c8c471d2900ee01d803d0d45565600980112b29573e6898aa097132aa45c48a54ab9b1a8c34f82990f35205e40b8b08a8fb402454752978d4645ac34f50338a7214d434f4cc18d4214f43514053908a014a5dbc52f0c912e265698a3b2a06287a4a9d47d153d026e2d58dce80a7026c308884d00a5041694b897b0e05026e4098105109a2e240298bb712a6184c1a7883f1982270404d9032ab97195437d55c9a6ca2bc45688ae9152a28e44e68ae2ab8f0dc442f4d919b222bc2adcca59112e299aa1aca872b722962082c813020a21345c48053176e254c2ff8d97013629cca1a8a78ab8b155c30987d10566109c2968646a4df3764940892f1f6e3a2c79080dd0b5e02f418e8c8a987b30f49378a9c92e725cc565526fa4de2b22ae1c639105d4d1e5458891268d486e759951d079e486aae0ca8d150e2a148338a8aab7f37647908fa9125e540c7db55bd81ba35baaddc0191e2556e68398a0aa6ff4a044978ce522ad0416409884d1712014c5db86130c2e254c31a8104a06729dc53c8a8314fa382c540410590262e245db80530c2e17fc41f810510924bac9bf8dfd20662acc558919719a540ce9bf8dfd0ac62f9c81992e8ab6f0ab49a4410586a607042e78095020940ce447903298cb0d4c0e08c6482e305c421d55b58b9e56ce374882eab63541c56455af9566225c54355ad8382173c32255abab3a19f4288806cab53158c52e551395ca544c52a55a7817a037464544bd897a2abaaa2c2bb2a89569650a8a191c16284a784cf091519568e3748ec8ab431ad4084559f8306105aacec68104e619f2638ca6d18e2298aa3ccab728f22b6aacdd44f1101479e8f38e8b24d23c846ec844122ad46ce5258a5514a646cc52448bf92d226bc4f788beab3325844d389e7117d565e28e874cab2b00f401c85a6ab27074c7d7559194a629ac15d8a5314d62874ac7c31d198551d6079834b28ea3c327cacf95150155de56d8ad10c9a55da6c8cadb14a62a5451c8d9114d556363e987c9051e0ad2ac5ca9d153e51f451489d514b556263b286550d7a424a8b1c2bb22c5560e50e8a5315a228e4a818aa69827077c609557f8e1e2932abec0fb22f955de3578b56aa4f549ca86887aa0fb0aec83e5527a0da549aa9ac35117414f569af93d49bcb0dcc6f2552396ce300c5e25517aa6a2b5c51886cf153d36066c08ad2aa0b010408a5499a01228c2a49c319064228826c0ca551b022baaa40d51714c951fe5308a650e0e299a43fc87f2a1a21fc836951ca8eb300c188546f8c9a1abc6e1543985763772a13ca5514da28ec770c2bb1dc143e63f48579058e0b1487c45df8d62177aa0cc70f2ab94fee35b9438a5a34b4456e487fa89e21fa9e4c73b1c194e2603480670e994c2e03381ed12bd4b465758ae514da498c51d5081a0fe420417881ed019201b26cccb2f22fa3664745511f901a11f4a0c443f8bfe10fa88bc6df1fad443601a8031209527c62f88cca8c2b2a1c8ac8ab68137014c30b86130c6a20fc30a85ff013627c456e8adb2a22526265cc43b051a10d24f8c83f13e232e425ec4bd155932e663882c3268637f4abe8cb89f7716ac5514c71a8ea29aa4f8c83f268637f47b8910c813720fc9a180530c2e184c31a8615069e17fc66089f122ae2b7404d946f29321aa47dd49f180a6185c30989f10c6b0d3c5c192a1061a18d488f947e93e3014c3098cc10c2a0d3c30b9117155a4a0454c86af18e2026e158877b013610ec47489f11c5d445e0298613198220fc9a186151bfa17fc2b1910d222e266441f9343069e014c30a86130c2e24bc7dd82b10d52524c04d89f1257b23a421d51179d1a266452d510d95a629b471cc64d105531962e7810492a7014c30a8dfd0bfe29544a9883f14a631945278f8b257931965db883f2706291452580530c2a37f47d288492312509c526495380a6185452a8a4b176e184c30b85ff1492254c5278e0b107e294a4a9ca451496254c9fd8be719ca290a5dbc0530c2a37f42ff8c6514f228fc5378a83107e2a044488e39176d40061908b9e9c73014c30a8a83200220fc54088910dbe4b044248e38a003014c30a86130bfe20fc53c8a7315024b5ca1a8cc18dca445a632c0530c2a37f42ff900118ca20fc6608a8d15ba55fc56d4cc19982014c30a8dfd0bfe44349b2931ca21b014c30a86130dbe2e9496091171092443498551178b96157c41c905121b1330602986151982195488b4cc180a61854a668ab91bfa17fc660834526fe27062e589c0998333045364c6598ca2a34968883f15b54b4656487f900a6185456e955f0e1e212456a4c65a00220fc6324d5987422202632c0530c2a37f42ff958b00a618546fe85ff18ca19345458ad12afe2b4a632c0530c2a37f42ff8c6526ca4c746ac50ad8f661c6c0224f09a712) (q (ReplayFast.packedGroup 6 0x1b2474756f5a686380474a934310be28745358e6721fe2adab43ca5f079e2a2262ac6d918aa00640f5882f0b962d32af8c77f1d8152fe53596f5156d4f0e243909a98ab4f0c36c92c1213620c422286810cfa1d2439c82e7222e1244224848708de20bc2d48c55174a4c2c5bf95f10d421df43c087b92d0e52fcb7f8e010ea25c14b8454bf8bee52fab84ca5f158a2a24b83c89117555c163a885d5109e051c6f683c11c6a5c0eb7d8878abe34f0c36c92c12136121c5d2882f18aa20c4222867d0e721c1423783170b522dfc0fb82130d3a0a5c62695e911163804af8884d2dfe5c0c55b8aab2df6556ab81ce3514be2a6c50896db1be55c062f38a94abe357c4b7fcaa914da2ae47b896fd9be6287aaf8d5f12df62e165c28a59112229aab7dcab711222a1a5c2d6f51122282c5c28a84adeb2a9c5c28a1cabe352c452c8a6b29de359452b54b19c024f945048a7114e64c7c6f953e587422f929e1c6d916ca4b04417909b0b96432424b8c4d04263302626d5eb1899426e84d936aa2f74dac3bf9674873f0e7c1b750d5828a4f926b0c61d21e1311e4058878836703bc0d980c9025d2cae30d864093b325aca5890d492573814a438878914336c4563445795a61fec16684a113fe26fc4bc94e108ae2bbc36285b72aa64f0c19b8a1f125615fc45082d9017e02dc5c68d13212a1c6e38d89d892573dc42b28357158d22862db87fb0d8a554c6b0840b267226fc4bc857f0af20b6405b8b8d1a263e0442a892b1141115e22b84a115a60b3462396fb152e2b7436c8ee31711115e8bd84a129c22b4c3fd89ff137e25e457595f12dea2bc422b87190cd219b43f186530ca20784595857eadeb2b4c7f2883d15c945ee2dc8a1f09424fbc569917b1e565bd454b517b8ff6018c7958a6d152e45ec51d4d61859a1b142db94bb2aa9311eb7a84a115a628ec19681df188e35845ab56fb8c9a1abc5ab81df14755be605e96f78b7215fab7ac38906e62bc44208a82ade729b456e935f1a295bc60f6806caddf0064b76c1cb1db9459636e86e315ba459456956eb88ea11e459e56e981a60bfa25fc4bf01295b9e18f96e58d8a3d9ab71c37122255b863fc8de0adbf12c423344f5a06613d2b6ec48708c2133a706c06d1782383248ccae715b2246457056db8aca158c555454d8916153426756d9897a2ae2b6bcda315655b5636b867cabf72b4ca7088049fdf173c1a88aeb15ca3fbc7f08aa912ae2b727f7d5fb1fde552ab69c5330a7e1922b68d5eb0f995b3e3f193ccad9b15945634c4981da3122b65c5e71a8141662d080f120b10ee61c483b8ad93179c66f56c788de37cab62ca7512d6291ab61ca5712d628f2b5fc8452d7e20fc7c356c1857642e2b5fc5ff108a468c41f8af115c6334c57456bd8b5a2a1a98acf5726295386a708ad2ad77204416189e4ad732a0453e889d14dd5ade52c8a0b05865a0ab5ac6a90daa1b749a1934d2c9a2b446368aa6ad6709bc13a8436ad6307b433f454180261502b57c06515655ab62298e8ead570af448856a9865228d2b53d6952aa55a9635d9092ad471c5438b88c09267004c007801112652bee513833f14151eae57d8a58808b01143d54fbf8e3e3efab50c33b14695a7e2d68ab0ad3b0c5c9d9569b8b5a2f8ab4cc33b174d5a5e5598da32d2b1aec51a56938b5a4eca5f0c5ad17c15a463278a8aad1f0ca4b46c6bb2aa55a2e32a8dacad131aa4aa95669acd22acab43c0132c155a162248496ad07416c54355958e7a1f329b5c6d30d3d41660079594a00b40149b59058ad03073c109567fa4324ce2773c67d2b3a565a133c26704950f161e28ee6ac7b03bcb1e4185806a00c40c2899eacfb368c4cf5663acc629eab29c6cb0d9a28a2742c93d15ce594c566493d9d0a24f451b567bac5a2b9cb18cacd0d8a2a8ab16d6312c5a2a92b3ccaa508b22b3ab3bc329146158c635f963095fb0c9457e437586ea22aab3ac6d5252d59ce6a08a8a81c700c40715671ac6a2a7cb37c6c515914d069a08a44acdb2ccc50d566b9b1e28d2b34c81114cd599e3fc9024acc7598c538566590221fa2b31cfe514ed59861a29258a38b4b0c8e2565f88de3bcab1dd63b153e1b2c56b565da4324faab2dc21113f959663be86db0d49595e4e59037138d595690c9370aca71b1c51a549f94721c6451a4af9956e28745298a6b066e30ba57bcaf715f229428e5d49f23962812b28c1eb0d05593e2248e9eac9b2b8c3278ad0ac97121c2255649949e1afc52456478092133ab22c6bf2671590e2d493b285130a244795641954e2adc6088ad0ac7f302c33e563d86860c3a93ed27d151958ee35986b9154558e635c93eaac6f07a433f56358d5a1ae454e56338b524bf2ad5d0331b4e19f49c495aaac631b2c54e562f9d7e2092b16c6c1159d58ae57486bf15a158a6517832914c1589e5708acf0e1e2bb2b12c6c50d8e28a2b11c1df1401588624384caac3f0dcc20a4fdd9fba01f2b0ec32d1405586e1c48860a4531fdc91450fb815e43eab0cc6552055585e3a990d2ac2b19349e65613951a2a44a2e8a8ea7832a549e08a6aac232a345438a85144e4f3452c560fa79a11ec3f18df2ac1b2b548048a4aa4271b64909560b892e4a5ab04cb4d1e2607bcb03c06b08cd58165388a7d0d9e2892b01c4591d1d58063fa955eabff1c1433e934cabfb) (ReplayFast.packedGroup 6 0xaec01e970722f61b6448e883103be0d4c6618dd8ae0f15d4745926907b23c8418d82bb10165c1a2bad17d00260044597800f16ce3edc2ba8fa5123a2e1c35486e50db23c844978c1322ad15d68be8b2f16ce3edc0318dd9017a26141978575250236ec790917d165e2d9c7db892f05ca37047d445758022004c007857500c645f45978b67007a00dcb8a917b203e56fab8ac58524d2014c48286030022004c0078217007a00dc9bf901f8b96407a2bad17d165e2d9c7db898500c637640098011001e211c2ba957512255c1e59a915681171fdc18c808a9a5f40244994217ae2616a40088013001e00dcb8a92810b5e37646979309042d34be008800f002600dc01e85a92e265c5494085ab125e407c00d85af1bb25c1c18b835306960d444c28e8b1f6e3c8415497190dc61b7448e915703be34bab8dc57705c15c66b8980110026003cb8a9281006e00f42d485ab125e3ba4268501f8dca407ab8bcf0b12655c5600985a9164f003c0088b26ae273eac2d480110026003c2d68b2725015c462af84ccae0f5c1c8ab80110026003cb88801b0d6e245ab88d711125e16a40088013001e00f43548037203d5c46b8391570026004400786bd122d5c1e0078b2f0022004c01e86a90d45082e9d9820b2e0e2612105c0130022003c48b80130022003c6a883291f6e082c4c05707a7660cec7904be98b7e2fa2b7eca531132293ab7ac17b0bf95a4628985190c8d2f4624684d100321a7c351900d05322f426e8cdd115020b0c53540ed81e203b462f8038aacf16740d19296a96357cc94b81a30b45506605d857ca66f07743355331869e3f1c5d8820f17094c7e76d91eda3da1a8a94ccf651f0603c494c4cf399e64cc42d7931e99e733cc559533196664c7e6798a18a23343640428eb9213b19043248f7182ea070a7b7c53d09a539ee36395529abb180cab3437586ee0dd26acc84d158d32660e58b859b0e029c9264405888a4272201c6c92c0509d616189ac82031fe4556408998aa1b645bf8ba516fa4b0441788310b52172c13a8017003242742378c9908063804080883f107a3564382874110ce022405790ff13d22e1455494e114da287c2028bde970b42742378e3493d32ab45158a991ea60eea080c6d916fa4b0413a8019080642742378831062e20bc2e58ba516fe04043ba86a103ee084caf587cb0e0a212442596db1aba27a4a588a592c02295a4f4caa914da5bf455c41018db24b0413a8019080620bc2e58c5502023a52201c6d90efa1a841098297189a57a4445439d9ee20c0642296da8203315436c92c116fe21bc180884d020243341ce41018db220bc5bf92c104ea006484e8301109a2e945be85cb10de100c64c84910892005c0808831062e2e143a8878100265bd409d81491ede0dc44f44b8590de427423786a103ee52c2180c6d916fa4b044378e0118aa20bc9a18c9904ea006484e846f002e20c418b85cb0b522e945bf96db1aba0c047a996910ea21a8410995eb1c5e1f2c382904d26620e845c2931f10bd0c0662a86d9174a2df4960882f0b9609d400c909d08de21bc7008c99002e20c418b8b7f223239ec3a886a103ee084caf58e2f0f96413499883a1060144665308a2314b60e7c1dd4e7b8b525b6c6ae886f1c0239ecb838a849cf739ec54396fb175539ee6f98ef30c0628426aecaa7143a29ac6f98ab6993309d436c92c100324274248846f174a2df400b810110620c5c41785cb0b5231545bf82e705d607c499b82730f961f4c3a8877d0f021dd4af486390c7e3804009886d1aba2134b6d8e951cf628745358c99156d39eeb6d93431c0216a488c8e7b18a6284c6f98a9c9cf750645558e7b0b2550662f3970f150a5064550570f88b249c288cca6114b6446452f5691ad2229843278a64ad231f94b48970f112221e2b48d51d079e5a42b87d6831415357620181a70276357298fd0cd2e1e4c7a6aec3a11c02357486697111d29433652c90cd14d55c4698f96b72e1e28743968ab6a63f29cc98f85dd0b255c3e1bc96b69abb0e747b78e9484eb1b6441785cb16fa2dfcaf882751aba1b649608b7f16fa20bc2e5909d2be3125c86480872be109d636c92c104ea4272b7fd709290f5c3487f4e95a6863a527b7ce011256381c759439d94b229845368a6514d6224465642758db23cdc418831725822df45d28b7f002a1a7c35187510efa1dfc8b581f7039e09d46ac839d109a5bfc1d0cf6f0742521ab7fce01060229645368a6b17ba295ab7ac6170bc218ec0d34eb394de2244540439f9d6629aa180cbe50bba0c021cecc550db220bc5bf8ba5106200546ac8b7d258238042e5884f073a4f74065839f07825bfcb8696f51d333a64578570d95762b143878abeae1739ec55556ff9c025bfc87f96f5adea2202b84d15d0afe5c0e553845915a15bd63019702a1ff2aec5168abf1cce2a6a1cec2f528060e747784d599ab20bd41d880091de31574ac64d5985d2032c0bc886c84eb1df43a886d910620c5c41785cb0b524b045be8ba518aa2dfc38287b904ea21044b385fb036a191c2ff8d5914da2ae47b88ef09ab338046ac8a7714e2289453d8e678c9e0eee22c86c9100909d63828e01002a4d0c82689e906e209d41dd884d2dea5bfcb7d9709143a29ac73390feae13224454497058bce218ab7fd3431552538451d8ae515a6))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc0158fb7066a554a482c3c710fa49a479080371f561aec10b888d2671240601f93ec91fb2d843b785290d2523ae79080371f5645f40098011165e003c19d88eb130921f679080371f561aec10b887d15e523b630288fc90fb3c8401b8fab0d76085c8be801300222cbc007887d130a0f1caa988eb862e0ca4593898090fb00dc7d580130022003c44d90e08d1700dc7d58217160915d61959552878f00dc7d580130022003c3f587f112ee00ac7db4387936221b2105c89904150e164498b208077082c8b740378022004c0078575003600ec01b9269112e26141c289b52502085c790838713022e0c02985cb223a4dfa1c3c011001e004c2ba801b070a455c35b803b006e49a44478977107a5c5a01bc03b0022003c0098575003645f459783871f6e00dc4c08c11078d00de17c8037136a4a041c29157059a20bc4188f212a7a0d4c6ec960f0b9624ba01bc9b525020e148ab880d0076004400780130aea006c8be8b2f0d520e1c7db868b18223a2c01b892f0dc63c8448e82010636077c3d2c22b0f4a27b201bcb2f22fa1a2c6088e8b136a4a0442289050ad60e148ab8011001e004c01b847b18ca2402345c0130022003c01d8575078e006a1c3c03b0022003c009857500360e1c1e3c985113a43821c3d17d2a463a2c4da9281108a24142b5838522ae203410b8bfd219e172c6ec95bd125d0e168bd838524d20044009800f0aea006c01e8b2f070e24ccb3a891d0dba21f21c2c0110026003c01e9675007615d400d8897111e26144bb8f2100260044007891d00563edc2ba801b107a34ba01dc0110026003c1c28977078e49a401d898522fa1a2c7db95231d160f3c4da9281107e23aa1c2c3c724d200ec4c2917d0d163edca918e8b079e26d494088090022003c0098575003600f41c288ed263e2fb48ab48ed870a45f43458fb72a463a2c79083c724d226d49408011001e004c2ba801b0d521b543719157221e24ba1c2cf21078e49a401d89850022003c00985750036247483283851c111a2e4da9281078e49a44048011001e004c2ba801b22fa2cbc3458981070a394418a468b807626144da9281078e49a41e7868b11d72f3c482468b801e00440098575078e49a44da9281101221343fe816512250f1e4da9281002600440078845120a0f1c2e78dd90d165b24870468b878e172c49785cf1bb20044009800f136a4a042ba801b007a45f45978fb72a463a2c790960f22ae0e1cb3a89331fca24721e3c0130022003c48b89b525022114482856b00762614008800f002615d400d88ed11d645f45978d8922ae203474389811b322d9c4898fb7057a0cb46c78fa91dd2018c4978dd90082479c3459068832304fc0d583c70c0a036c0c8468b865a0dcc35b82a90fae195c345921301623c643028efea42715143d951e78d6e33ba743c011001e004c6c49157007626144de8e869f4f20343494d898022003c0098575003600f459783872cea24cc48e8ecf10fb3f94497403b807621f45fe8fb71b1220bc4da928122ae3e9c3718b83219e24bc7908e8b2c1e37627d3d15717fa3edc008800f002615d400d891d1e42077c7d3900912ee20f4499487d807620bc4da928124d2202401d8011001e004c2ba801b007a2ff41c2883306920d4c7908e8b1bb221f4497960f22ae59d4adf487d8d52004c008800f1d9e1b8c8ab887d123900ee0088013001e00f42e785cb007620b4926926923ce484a926c03b105a26d494085630b9624bc2e78dd922fa2cbc5938e8b249a41048ab524d8022004c007803d23cf59d492695be8077172c2e7917d165e00ec60891e68077004c008800f24d200ec909c9b525020044009800f0aea006c8ab80531aba24128f3c9b516fe49ba8bdc011001e004c01e8b2f0d45362679080130022003c01e9675123a15d400d8b2f070e34ba4dac5c1136930461a48b2787e20c4a4dac013164d15d62ba9715125d24066f98dd88aeb0044009800f12021b64029890522f624748ab85751d16203c7908c11130a36244bb8841136a244a6c4c565242524060098011001e45ec48e8c11130a15d47458f210642479c4808053109a02244898fb7231236228f3c0110026003c7908575264a25dc42089132e0e3edc0448ba51076479ab83c5751d160b0c60889850642004c008800f22f6362448e53258022004c007856522f62474909c7f908b2085c2f38578a2f70044009800f094215d4745803d22f61b7c8ab8f21264a445c4998655279a484a992c0110026003c01e917b00a62414608932522de179c3fa8565042e339a992c6df0e7219f4233851300d65632608d3251822484e5be928098230044009800f007a00dc608901f125d304660893250aea3a2c90991571e42583c7718dd8a64b30440098011001e1b7c48e86e5125e21144828217107645bc9a185650bce336a608c0130022003c79085751d164c947db834f01125c1c37286df125e247460892811a164932608d1570d520804934880b18215c1e9928b7f1f6d4c9693482170022004c007803d2e0e21344829715264a4a04301971d1f5245ec9bf571d8022004c0078575059a00dc3308c652b7d5c6636c8f36a64b5c5449780110026003c79082cd006e45f46e0891d2a0637641a985c926495c560088013001e00f401b901eae0f0044009800f122615d47458f210636) (ReplayFast.packedGroup 6 0x58b65878a1b0b722a92a1ad4351575533657894cd10b9570e574915d158156fe3c4878b001d56f61f4800eab53477c34f93752b9956063508cc10f3554f6aa98a1f065629b2a1ac6bf158136ce0d28db28103020457953ed8eaa2b9a03fca01158101f603e807ea7cb03748ad4081ac5a58c203fc08100fe003a9e8c83726714dfe0328ab8a6af1cbc2ae87c8a64b2a5c536883d10962bc475b8a82a52b1e3450f5281a4620fa421b526f957249a62d69552a49b16dcaa94ba186a62e82909c5cf16c5479e2f38ac2a2fb1e043bf800ea2f7191c322855f0ba5455e3018ac4a23b3ef494a8b10a21f258c21a50e189163a9a86ac64f1086285a834ca79151a298c832d05f142941165078a2b1532540c5564be790122f9c2c74fb790ee2bba7d5cabb0d8628b27d4cad10d8628e25d9ca73058629723d5c3431e1900ee3f78bb3152200ec3d58ba7144d39d63f593ea97672ecc543803b007e39d454a883d108220ec1d08a971f522a149e88d7f1f053ea63d58b77144d3d4636893ea9ceb1fac73a8a8517662a1c01d87ab27d620942dd8a0b25323a1e7028a8c9ceb16dc3d587eb007620926c4d5f32acd34be3be8f82976700ec3d580648077296401d8a410fe2362473a8841107a20fc5378a8f15122ecc545864f1a5e2a1c2b58dac9a5f34bc6c485c31cea20f45478bb31516249c42083a114de2a5c01d8a410f56296401f8edf01a616842ff88810eca2a3494c96e715092ece6c48e75107a2a3c4938841074229bc54b8d2f14b21eac01f8f51150e170c7438bb31dbd3d4641f8a89107a2a3c54b86031d0f2a5c52c93e5110207dc3a8876523aa2a326c4cd891a5d381635d8a269a5f34bc4238a6f10762a54505803b14821eac3c64d998abe3a1a697ca0b0b76296401d8a4114162a5c73a884107423654543883d151e29bc3d5803f1dbe034c69785bf0b42168c2ff848d27722a32697ca850f5600ec52087f11c0900ee3d58a59102634bc505803b144e0d6c6cc8a97124e39d44208a6f07420b0cb41855f0b7e3d447b8cf710c3a19240ca85a09ee3003c30c909c9ea320f454780831e42192c4d88865055e1f3c3e987810d523c2c5464f218992070a77fcf710c8136664098d2f0076282c41d94250abe36642df8e878c363a1c595864901063dc26ccc55f1b3220ec54a87eb0f562a1c757c5b52aa53a1e2af88470b7e186c6b186978b4219240ca800e807734bc5428e87124e39d441e8a8f10820e8454b8a0b0b7a1eac52c8813144e0d6c3688f0b151a3bfc34b82ef10ce3cec01d469794b220f454786d11e162a3402085bd0f56074c757829f0d2e07ac8228a8a8d2f1dfc3c0800f108229bc1618edf20b6034c543861d0b4e11bc8ef8697095643542a189670fa53c1e0e582129dff296454b8a27107a2a3c4208a6f0da23c2c5468a0b0f5600fc77f81f727c93bfe36885bd23aa00ee01d8a8a9d0f34bc5058a850b7a1eac41d8a950fd638165138dd98da2554a697cd2f1b133624409883b284a157c5138d990b9a29644238a6f058620ec54a87eb0f5600fcaa996bd2532186c54685a104025ba26ccca270d521aec546877d189a3b026c4ca270f563622697c7ab152e249c73a8a271a5e36265bb8a849a5f289c41e8a8f1b12289c35486c71a5e4c2c5454d898fde1eac52c8f0b2aa62a3494c96bc9a5f157c2e689b12b1a192c0de89669a57034c2d046c58d8a554a632c7052ab53046018803317a6263a143c877050e21ea5cac6d902c9012e3f8804a965f186c16685c12bba46b4417883324021a5c1aa842511152c9e05e915c930b29b4531883f14be20f45328a23164e1b9452d89b514c2298c3588a6d10fa29742e08d0b140e16e44c28108964f20bc5be85a90b962974ad4898108f6296a4dac9b516131b7c39c930b0cfe20c44d882e710d926d641f8a5f14da298c4da8ee9069e428452d883314ba16a472b49b594da298c533875b10824d7cadc892a930b4d7c5368833105e296c531846f130a298436f8a670eb6210452b89b5147a0d3cadc8e04936b210452b882f14461b7c41983170ffa0594adc8d2b1ea126165318a5b08de29b49af8833108220f452b8a2314ca1d944c28833108229b41a783a11736167a4c2ca3d2a06363c78349818c0601724bbca6d14ba380472449338d9e33bc72584a8925f0d3c41c492387fe003a48bc91d122e289a48ec3732ae6560248bc2cd1516077ca20487d8c06266240bc7bd2b8515063f4864d26ad0f1e22c8a0c842f0d14178420b868a29b201ec82305dd00de1a783452869004e5b68a12802329947f28a60801f0044009800f003625dc015883b24d1006e009800f002200f400d80371f56085c105403d805649a40088013001e00f443e9157165e23ac79080371f56085cb2c877d125e4dac368891d00771fb4aa9402b9e4200dc7d582170022004c007886f0076223444a8977130a0f1c0158fb7066a150440b8e7b1239150601b8fab0076224c2a0887d22ae0044009800f007a1dd4584481790fa455c0088013001e00f4491881692271b1ca95468b8bde1c5442e403b806e3eac10b803b1e4200dc7d5821700260044007868b130a00ac6a88fb68d173c8401b8fab06761a2a43ec0371f563c84482898506761aec10b887d172a49a2482cf21006e3eac35d82170026004400783c7120a)) (q (ReplayFast.packedGroup 6 0x1fd451c87f5006e428454a91192a6a287455386710d9e426c8458345263e124cb9f8b4ca23300dc3fa8aa72612446485087f5006e28e436a8adb0d522a54974c7f5143a0ce40208671181233bc0e981f704024f84a775119806e1fd45539309143a16e451c86d515b61f643eb87d5156e4f3423d94ef068a3f0e80d94ec806f00dc7e18b7ca1370064a854fc38daa426c1a2883d069e1aa442086710f3e1f5441d83a11f86446444b9450a23319c43fc8a8f28ba3c9a84dce2d006d3fbe33e8cf388c601b24dac7d52205093ea099530806f2104338879f107620f401b8a3b15722b94b9b8fef143e093c56e954b29be5532127ca9706721f6c36a92c114da0e8482d4037907a210433887d5006e29cc5588755049e1b545bf89b4849f19c441e803715621d545158aaf0d6e19d401b8671107a2ac43aa884114e61f54960824f136b41c4543403790761f6401b86d52136180c67988330b52173c80d89b5216e034cb9449b599e620cc2e78037049e426c30186e30daa20ec338879f0fb21f5c4da4cf3806e093c84d86030dc61b5441d86710f3e1f643eb834506a226d64da8cf32c21093e371834f07560bbc33b824ea13720f433880370daa1b8c41f8a9b157e255c55e5071912e33a201bc83d107620fc42086710faa2e949608b7f10620e8401b860315123eee55f8897220500de33887d5006e225c43d46718ff21fd43f787fd0fb219c45738a4f159a2ba441f883b15822bac84d8ab30c063eec5d292c1143241c45334fbb95661b543718fbb25d1426e42087d516fa42842e086d520a32ffc9294cc794ce2ccc55946718ce2331a0b8c3ab12ce1f0c0b882f0998f1fe49a18e030fde2b3c41f8abb0fae1f540448ac9107620f456992f5005a2a7461e887d18a65d2c10346718fea1fbc3388aed2706315436f8cc71b7627042af85cb174a0d3c8289118998f1fd455393830fde2bb462a8adb0dbe1f5cba394ef14724f345be8ab68ce319c43f787fd14a23ba43fe87ef14a220fc5238e31198e205ebab8816998f1ff4525883b14aa1fbc3fe8a510dbe21f45be8a44992f09ac15a46718e721fbc5848a370ce21aa436986e1192e0eac127ccc710d9029e9328017014e093ca414cc7875617e44d881ed27be1a0c177834d2149325e3f7883d15c220ec5778ad90eca20fc5618aa510fa2ad44208a7f0faa2a4c1e488810bfe325c2e18f1b198d325e30485ff0fde1d94552887d156a26dc4b889f70faa286cb16833900821da408481fb08de5bac2d380d3192d19c639c867f03d619f498587ef10822c2453f883b15de28dc3ed87d52ebe0eac4368519263601b450d817926a20bc4534831707b219c459a8ad88ce329a484d840518b219c42468ab4aec74c2cbaf5761856a1f321c3c34105de19dc0f68386aebb0324bae575f93625634436855d00115d761a182f0aeb7031c03e57598e8a5ac295fc4af257d5d5e36c87390cfe2e1c5bf91bd16fa44a43c08f070ef5205e36c87390cfe19f4909912916fa022463e83550ef6083cb0481ef088a09c4135936b10da205c3e9573b8c3e5cea7a6cf1310620d547a6931f2c1212449d25755a7ba0bc29f0c34527c15d4e1a885cf1fc15d4636a8b7cae9f20ec9a1574d81a6456aba5cbff1c065d2636f882eae8f4e0c9a186df25815d16b7882eeae870c8475b57418d9e5cfe0e98c089ddf1cac777573d886a10ec14682b6ae77188400757398fae2c52addc6d516fd301e24b90c9180d111e29d81a3001d0a263e487cb0aae111c14487028ef733043518edd274a56ea3bcc7790ef6003a7bbc6b111823ddc83057378b0a20f47748ae515525cd435486df0daa2bac6fe92c915b95cd62c294f796fe2e1c7718a55143e02f4a7b5733832e065418a5731979e2acab97ca47148229542f3955cae5b0de4b82572b8d5a4faa72dc7891cb5101e0428087080d57ee5758ad315ca1c1cafd57298b0a37f42c85727941a2ccc301883b15515c965518aa7153a382c54f445788ae2aa2314c629001d5c8e4d28c52ab1f0aecac757218b624bf285dc345216e020c0d090ba99631fd42b285b922ba15e403c80bb016632c2b8fc84909e61c0ab8eca9710862a3a482c3f507e62412b8bc42125095c565768aef1526558453f4eab841a3aac3505707892652c6a58859eaacf168cab3859e906f20dc55a8a1b0b662a92b18c1950c85386e50f8755142d249e2dd8a188f1758b414096310b52168c2cf85ff03465ba49c586110c32186c70d800f01fa59647e686a90db61d443c595d116520c5c1a0892715ce2b3c5778ac315262b8444b870718d629fcaad884115d9249e49393ea9c3758b402485a92c620a042cf85a30346005cb8a8e1b01f20054b749707159e2b0cb8b971d10da539c1d5835aae3b2b9c7c396cb15d95c1eb1680490b5258c4140859f0b46068c00b97151c365ba4b838f87124e0eac4369717989e18bc2665707ac5a5c1c14085a92c62168c07c8eb50d52167c0d196e927164faab83c5a92c620a04b16859f0b46068c00b96e92e0d5c56b7486db2e0f01242684e1b850216a4b1885a32c5a167c0d18e1b2dd31b5cb2c4e1b9c360a042d496310b4603e400a835b1709386e00a82810b5258c42d1859f034658b402496590dae5a0cb74851b1c355ba605393dead0709cc0f85659abe64a5ab18c281091a) (q (ReplayFast.packedGroup 6 0x7043ea973b0ffe28a421c94af11164a3451987510f8228c432a91c7162a170c51547d585620fcc21c454594661c3c51742659442151475f83171d7a0cdc3ea40eb88623ee4033826506de2134734924101d605523eaca03038228843f8803f0faa3bb421c8435007e1fc477691d984da3ee6921830c9ddb0fc41f28a3b02ca28923eaca0303821f543388a0303821f542f18a2114723bb421a83e519522892776ca03038226d47dc800f0aae1f5401f805b1dda0f041f8841f147647066bf87ce9ddb0dc451c8a0303823bb421c4fb99cd2280a776c26d0a5a47da3eac1c1136a28843ea8eed001e0fbc0778435087209b47dc85cd012a04bc0bb924107793ee60e0901524ad3bb651c81c10fe2155c238864b0c8e28a42d485c30c26187c5158d8b145a28ec2f3803f0af238d42528af28fab07044da87f1007e39a400785570c96191c2d4861f0a7e28ec3ea910f0e7e4d6c8de47d58bfe2f322a2ca21066e280c75f81c11d7a0c5c2a28a3b111a224c51c8a35136a39a400785571dda26c43ea864a9ddb0eb48e04d67935a28ca59ac86d083e54a23eac5c30faa28aa4dac2b1253d1f5618b8ebf14420cdc50181c1111a28e44498a350ce220fc51686030ad620f4519881d103e1fc42ab84710c8e28a429f853b226e28c49b58a2f0c9e116416ccb5705b215fa338c869238226c22a2c1c107e210e441d8a39113228d41588e69061e003c075861f24cd1316147800e896707041a683ab087647e4159896713622c4a238c1c10b9a192a1c3cfc71ace2d9a0a9ca35144a28cc3aa907081ab47b434f4037806e52943f780d5108229fa06ac4b30ce21fbc01b87fd14a252949c5883b15de3bb457087d501aa1a0c0f689b127c1035601b87ef1dda2b843fe8a51294a4e2c41d8aef0ce21e7c3a18bc10e8a002406a8a3708e2054c1c3889715b22a4c93181bf14d22f54a178cb688e30f041e483d9152629a40df8bd4870f1fbc01b87fd14a24e2c0f58677294a2f042fd8743096619c441d8aef1dda2b843aa879f0faa054c44b883f15262b0c0df88810bfe180c55a95a923b2031c0438cc126a23c1a0a9c6710fde00dca52883b15de3bb44da8ae081ab00dca52938b096619c43f787fd14a220ec5778eed15c21f543408387220600dc3f7938b09661a040a986d7154a1ff45288a37294a0e1c3548bc102ba1d0c3a2883b15de26dc4b889f70ce21f6c3ea889715264f7c991931b20ea02bc5348a1b0f160c5c76f82fb01b207f40fc804101aa045c0d888e3119222942388545089e129a0a9c7ef006e4e2ca5287fd14a20e1c3a1883b15de19c43ed87d515b2054c44b8a93264641d45348317166a28da0a9c037294a1fbc41d8aef1dda054a259c4c5006e1fbca5284b3136219c43fe8a5110762bbc7768ae10eaa1f5c7dc8a93075621b438286f89f7319c43f78037294a20ec5778eed15c21d547dc44dd8dae5732262c0370fde131456184dd1dda2b84a5284b3136219c43fe8a5110762bbc3ea93e18eaa41c45498b13875621b21c3c83b15de0f241ec8a9314d20eac1c344dd806e1fbc7768ae109b6137425986710ffa2944a52938b10762bbc3aa89b712e227dc3ed87d50e8619ec004907115264c8c53482ef26360f6418b8a1b1dbe0bec51b80d901aa2c4a262c037107e5292259c0370fde1ff452894a527160ec43a2886d0fde1ff401b8a51294a4e2cbac83b103da19c441d8aef1dda2b843aa87d505de12cc1a693e089671fbc01b938b0ffa29440f694a507620bd405785e300ce113485280cb08c212cc262801529060a042bd53e1a0e22a4a7dcc7d520e13bb601b883d294933ee15487d986721052080c75b20e100de01b87f90fb22a2c0808a9d1c064d0c517884114ee537c8948a61137a2b223ecc0370ff2380c08094cf1539040601b87f91c064d0c338879f0fb2128477681010b563ee4545834f075633ec569883f1576180c5bf8bfd29ea284c3748b3314c24d4499882ef07da47cc21d893f0c76032c436931f802a5a0a7dccfb9006e4d0c33887f9112e4ba641d8ad29f7300dc3fc8fb919f62b4a7dcc03726861fe47dc883f15753ee63fc8037268621047dc94671dda2f3c0804fb9806e3bb408085ab0ff2380c9a186710f3e1f641a783ab107e2aec3018d5d15922ff42e78a131666456c53080d326622d9c17783ed041e47ccb41843b0c7621b2776c0371c06428401b87f919f62b4c2c28e0326862104338879f1516225c6298bff107a4c5267dd74f006f00dc9c1883b0ffa00dc52a8cfb270619c43ed87d51f72225c520884116fa17045108a3f0daa20cc5c18a4b062e3bb451e4fb98ffa00dc52a8cfb0ffa00dc9c186710f3e1f5442085c1170228fc7c59071163e3ee45204e3183f222a267dc037270620ec01b9383107a1ff45228a5522321ff401b87d9148a38c450285af166628f4338879f1f124ba436a86e319f54ba63fe803714aa4e0c4208a3f0ce21f545c3907114814466301883f148d38c63fe8037270638c441d8a549c6300dc3fe8a451ee638c488c8a4b00a621f452351198b9e2e0201bcee90fea00dc9f08aa725d22adc88c909b0fb24b045d294ef263e5b1c50e53e18fea00dc9748ab722322a9c3eb8adb258253bc9e68a38a5d3446401b87f5154e428454a93e1147219c43fa8adb0d6a54d497453e1806e) (ReplayFast.packedGroup 6 0x4884a17883d12a6098c6288bff1ffa296a131c807237d075e46986e501b213044209309285d03660eb854101b24c249a0884111a61b6455e8a2d08b200dc88c83452b26350a06cc1d70a82116401b88d30db21aa4260894301b20d146a181d3107a200206cc3871286075c2a08841059a400446986d90d5213049af83a123d617044c2883d10660c5c2ec80d9142a280c7fe8a0881b30e849af8459006e16e42208a8d146229e456a804105862f942bc81fd0bd2179413180d91e7a12a42918f1e888316e41d0935f006e11044a089c7144a28cc5f28cdb16da080c2f485e50e26078c5ab444188824be22ecca3b15ba373454143879286075c2a0884111a61b642608d25070e176474b91eb907a36ba74bc8d31d06210436c90010dca1aa44c2883d29de542c53c904114e50e1e46986d90d5213041a28d43107a36bc6e183b113c247ac1c34d25957228ec56e8dc9143d250e98481d68bb300dc52c8a8d152e2a1c53782c30c9a49122a0c84111a61b642608ad32a62018c260934111a61b9436c8b730a82237474b45418b0a314c5ff41d791a61b9426085410bb23dac0eb8a49145e2a2c509832d10824f844a141d78a8217647b5934111a61b6469281d7145a291c8f7d503142134965258a312a0628520ebd0010a8217647b58459006e075c51096f91405075e26088d30dca15042ec8f6b17124dd48f788d30d5240044038d2503ae25144c589cb0c9a00dc4208a3f0792520c3f48c870d1a220416586092dd5349622c80371f5d17669a088d30dca1b6435484c10bb24ac452a8ad314762b74a708d248bb300dc55d8a2d157a176452352b19082234c36c854120021b9426092b10c06018c8cf95b0a3df11648f745418982234c36c935f006e40044208540a0034d0446986d90fce5b6c41d96cd2ae65854ad4856514be0804b948f2b20022a22b94c5652b52234c9a0883b0db2210488c56b7869e0eac17755a9a6825b6cad489f52ccf17045ff55a9a682234c37295a90982561cab987e30d52077c5ab56158aca2af2ad4c5651535561e2b28abaaae71594516554d955e32ec55855358fc615ac54d8a2d14be4f3455e51018ef21f3a7bbd1ef08b6077c8808f4505c202dc7bb553194ee541ea718ac8a907234c36c883d23994ac69588aaca85f520c54e534191a61b640295333947a288c503950314b533966728a5e91a720bc2e7882f0b82234a88ccac7145a284453a8a5f08822af2672cabb145a291c8b18a1093eb159452348d3805a20ec260933311a6295455c8a1f29c2408a469d333005a20c418b883d098225cc4fa8a051426234c50149f5898200b441f96db266641144188317105e16a4420894313ea102c1a4918919ca189488c8a60a08b41145225119947a540c5114ce595322a6c8378f0493eb13044208831062e00b4999894313ea2a745219573150927d6260884110620c5c0169333128627d4a178a4893eb4ccc9dc84c1108220c418b882f0b5200b441f96db2666250c9ba83c92a064d04404911919ca496c4fa4ce599ca541a4a1ca3f14ee28944a18a70a66700b44188317107a210441d84c1068a02244c2834f074236bc61e933324ce53bca858a7314ee2894538961514f1542e39694aaa9df283c50b8a0d142a1d9458a54af810a020c3ce54a594aa2b4cac38a82a907290c5388a291b1e2a12a17ca8b27c30af448e53c9944a0af451053b9940628aca688a20a6eb282ca818a40a56329149588a2aa6b72a241e48a74a56329cc6c78a86815b02b403e529f8ff61fa2933d6b714dd3e367c68a48922f292453b82bd122d49961fa8436a4b71d4444040f595060af452a403981ea00e292bc0370fd149061ec93b896132abc3018abc91bb237455d4541a3121504a4a481794c2347451144c18dbe20bc40b86df0e7219fc135867d136221b45848831085207bcac680190981205e39c86df0fa61f2c40b80830f0a0a6c14c883f0cfa19fc0e98841161220c441783170b522df42e78639006e5b6c260886d002e0dc407f831523120b7452a8a05148e29148378a3c902f1ce436f8e530f9620f441d88170f3947de14c828b0f9547b644b8cdca36b3f945214eed946a28b451c91f514653346900806902ea46d2622ca350b822e046688a39111e28ec4218c45105d334651a85c11eba2e0461f8a2f145220f46688a32988b28bc51986dd0d5228a422c9667146924fe07d80f301f20c2c108820f169e003c03e8c450d3e4dac958925b0896490c270893e988b01f4007917d0d324dd483d846323e607b449fc8e900da06fc218481b8dc24f22068c51d04e625ec3a4874e818f206c9d68a2704ca3ad418b8eed147622344498a39146a0eac61b82ef01a20acc4d88b1312ce1ce43e284c919fe031c4f0864b188a0c42068c3ab05de30dc65b8433127e06e495089670aae2c4c3e789b124ca45f40684eed90364eb45138eb504ca0c5c8fb881f87e20c3440f973b251a08540e58d42903f0fc460b82b1187626d47e484330c6e05cca2b87492d0644ea40dc81b144e225444d91ed1475206e132881b147622344498a39096628d240dc265103a207c40d83171dda47de51a889923db20ec51c4eed83821f54b9d8eed07ea003c2ab87830c8e47b43e7805b087547b60e087d52e760fd40078557238e170c6c586470bc6107c59c82f09ddb)))) (q (q (ReplayFast.packedGroup 6 0x26f454454a9a59652dca54859119020374506508d90864232663ccc714313a0e7418a0b144e0c9c52c577585523adabb9c1eb03a15dc65468a87141629648208a84aedf0de4431576d943244ac501576b889a49c2846c84b21195d963018a5d079e2a1ababcbed006e2b6c54692b92ab95886b108aeaae9f132447e508d8e6621243958705211a50a44185747a6be2bc456d946b28e621e2b98cac1145a2844544967ba1c62a6a846c037069e0d149b28feb2816217495c85e7158228b435b8ac1145a423454448fd887623f421a5621ae622b02a85caf127fa202c535539395e24ff44048ab6829b053403e531f974e28c296fd4f12eb60bc2925d2df150546162d085a70b7e1262887ca05240628226fcc4612c4137860e085cd0c8530ae007878918691d2e2df8c2a819737845278c3707560bbc6fc883d16264614533874b019537e66f08a4f1bf22b9a843c33f104937e661b80af2495378615e90868e970eac3a18bc1037e443c21d83ed23e5032e17782730fce1f943ed8acd1bf21d2c28b931f01960704238864b154659ec2d48de0a4970eac17785e3136209ac0f681e70876070431d8631170a16848618ab2a30b0b0c843c84114f93ee684383a71f71421e186924b0865389628e8435086605d4137806c971f00fc3638b8e91fb0a348f943198b9e23f418c8ad7105e3b543548a67107a542a47ece2515660c6456b880d11fa433c8438ed514cd421e17c884724a5389647e8f6b14ce0c647128aa315ae186c2cf8a3508de5864828c84315bd23f647e83530632014c5608ae90bce00dc7128aa31e562acc2d58ccb015e3bde04a812491fb0c6401b805315822ba42f38a9126ca23f477b8aeb1096558453e4ef795d63624a2848fd91fa293c5758d890632014c56085651c4a2a8c56b83c1240e2f1406980f3156611ec301859491fb2a44575831900a63bdc56042ab8d6208041159003190e23f41554e258ba23b147124f7386420aec8434e259c4a3dcc8288a4f108e0c640298ac115220e2496c9112a0a317444964f778696174407987ab216e30ac9c94e2580c6389418c92529ee72ba454884a106322b5c08389f3136625b48288a4f006e28d46ea918514ce0aec7b98f771599414618c88411c4a174482851df87660bc277bd10915d134c60ef87fb1a610c66031831914ce5d1c5488ef7159a2d4c18b8351146a293c15d91deae8f0d4c03d8acd1aaa2a8c2e78bfd149e28d404a831b28eb049405782e49e9b1b547648ef78daa3dcc5d28f4d1dee1dea18cc5c9125a17247628e79146a17245278a6705762a4418c8b81159a477e0ef87fb20262ba442097469b1300fc5738aeb100e20244058ad71566299c6c48e798696172478d8b0d28ea39e48ef54758b922c3424a8f1b034a51d26c4caeb1016299c4048ab3100e2b5c01f8ae71b125d3cbab86d52eca5da607d8d60aecb574c66095f32ec95d9e78b83ef0d465964bb2c30b24d95d3e575880b14ce2024559803f2cce2b9a6c4caeb10122acc01f8ae70b823622ba5c3a908613626ba58aeb1016299c4048ab3100e2b5c01f8ae717fe5d5c2cf85a30daa3622ba5caeb1016299c4038ad7007e2b9cba5974f17ea1a6c7e3574fae962bacba797579c4a5782ba7c80715ae00fc5c08ae6ae972bac4048ab3007e170457351dfa3be16746fd5167834a574a712d16715ae20347128ab2ae8f363c53e5167807e2b9c2e5803f1d9e2b9a712c03f15ce171441786e3146a2b3401f8ae722ce2accb34880d15ae1b749608a4f18d228641a58e24a2cf00fc57385c51eba2b5c407883314ce0d141a59167149d459657591b322ca28eab9fd17d0d495ca652083cf14a95be62e58b628e5b1cb4548401194ce004452d56eb95ca579eaf38aea8e5b2bac53e8ab314321cb4533561d9fca29c2b0ac80b26662982ad4c4930d3d564e0bb827105da0ed2a98c37106dd542e06c8a3515be3c2c41d8aeaa9f3290415d94f8a82b1fa432a941514f5115e22b8a54a9f3377c54754ef912e520e40794f8a863203c3438a4114aa3e2c5d5542f824248029f0ca0914e22894a818a76a79b458c50b5341a5ee4be650f8a550f1a2a0a97bc88f256f2864527878d14f94ac6a888ada88234adc21596f508213c267848a94a45b179ca1851eb83be3fca77fcf3d2da614cc77f51b59e7a065c9004bf3949e28845f98a48a0034004505961d140940068008333065e289a800ca41067228827cdca531472540c5684f3da40233440e14e9780262832744ca0b1f362902736c3551c59395652791b51491378e40192f69b9b1b642e0808906aa20e2692c4db2459261654b8809150d250e40687e89283292c4068a4491a71fec6d44541a79a2ae2260d3cd1489036680088d30db2130401b883b0a824d7c06c8841107a46246d787e89003280c22c96f881b3234c06c803720020d3c1d5817110da0bc42f18bfd015e1f0e2d4857c8bb339b4065454181b20d24469854112ce219c3e18e548a8303645c1834908821704031883b2682234c36c886d12c615742a089b50c8e148c1f78b350c55148e187830d0a463a222a0c42d084206e43e7830f061a03fc14c8523802a0852220c63b0ce10e1e2fc896284c7048c18941d79bc6003a06cc83b11a61b9406c8a29150a075c506833926822a6c55486d9153e201c260884114e2) (q (ReplayFast.packedGroup 6 0xc5c1a8834b144a28fca6e91891a3937160298a7501b22a042f38dc514e15d5e0298a7501b22a042f38a7714e211642b28037219e5d3e68f8a08ae0329d453b864d15065c0453886af10fa29cc2e48bfd278e2d5ab80c3530ba220ca251c05314f220ec5418a75144a0ecc51f803701b229f4031883d141229ec2518ee914e1128e35b82a90eb6201cb8087b3094634dab80c5b9017a2dc2b25c1c1068e10e2a63c5bb1609531636593eaa97b1ae47b351e38b5a29ca19eca09067a2c1a295c52b04fa232238ec6c10e3a07746894ebb8b6e02025e8c5c500921b745e84eb38d8e4ce2435c61d01e22fa2345c0990d1622f443590c5168d37de35f8da29bc70f4c6fb4de1858202dc17043b388163acc8f1889701b229f2015cae700562bbc41d8aed10862b843848845006e0eca5d4c4612c951e860dc86468767479c42e402b95ce24f443786a92e022b9c51b86b70d9e2b645528ba9005620f45708755297a2a94573883d15c21d544378de32e020ecca624701891a16fca5843b3aeb238341d9806906825d3c991402b8d5221bc5738a370d6e2b643678aa5175200dcb808aed0056212456191e70f4229a43808ab52ac22a4c1a094f102961d4434f91ab0916121c61a92a11fb91e865768037163e1e8442e493f83da119498d402b95da1aa44378ae7146e1adc56c86cf154a2ea4b80835f15c2213cad58755297a5c045738ae10eaa21bc6f18bdd152600ac7288bb080570d0483d81ed10de24fc29694c71bc2122c01592a116513786a63869f2b9a5ba429985e11bc244c249fc341091a24fc3514de3a69e468c2468c051ed21a8c64f829900921c046f195cd0b4e14ccb6e80ce8e0312343518c050532327c615870101f636cc33f867d0b4e0c3c1758461033e02b25d4c0372e020d7c5289345269e468c2468c050d46327c14c8f1308c2033c2d396591bc62ea441e8ebb06fe2bb2ba3d1dd06295cbe01c814501595c0653f884d10962b844208aed15ce00dc8f38c6ea1f300dc2be4917a002245a3fcc7f921f1404e3fb9012a1131fdc844511d90124472b62c7f71a5131ee9b28c7aab871fec6d5558b806e5cba48ec40b12391e9635587a4a6bb21bcac5446da6ba11b2827c7e5209d3026a8b8c08a9531614a5453c380324f0a802c7f520092be601f8af890ff4d2c43f5527a696549a040c81301010ee619683b897bf00dc5ef404b9026012a73dc7eb1cf5101600c8404a8a70aeca2949cd912e27327dfc5b715e5392635d8f0a9c6b2024897468b8fea1a2a0adc8091c69053e3fa8fbe82972024724407d829601f20a2c14500f903e60a7807c819f03e403e40c3818601f2062c0c500f902a6054807c813b027403e4017802e033a0aac01702a9033600b815a802b00540665449802a055207ec01501f903fe00a80fe981328c450a8a9f15ae3024546526b95d2512451c4f758c363dd4a7b830f01f649aaa7bc3ff18053dd6043880320363dd418591450429526e5748a39152a51266048aa6a4db179c5165233ae022a227bac803010a406c93690b69d772b0c8898aec90071eac0798d4907e20ffc1fe83fb1d76300c40185a1284e49b42e4821503d64974a78923310760bbc064874926d23dd2a13c4890b8e16928f8d1f127d54ffe46f8a14a7e706a4321534196165a549f54c7b98f62bc298ec0372aa54a962ff8590a11b18140708cec9dc32b04562888f158d31ee535947317562a52399c877263a4ffa208cc7b0822210c84688490e6e2e6439a87330e563b849b28b8300c606fc1a485a92e7a0dc491892a5111e293c50c80bd2b854a9601b8a53147228747f88a809dc300dc3998843211a1cac770884b25494b6618c8a189dc31c14424908d2ab6212cb624c7b88221ccc4248843211a2e6439b87350e561c145788a55158e1fdc2f3885d1476295457892d900c60d240df8a1f2e7a0ccc918934088233ba4208884326be1ccc424908d0e561c1463d92b127e6294c5358ee114714fcea13888f0632293c50c8ac119a34bdc5514c7b806e31ec6689135158d334663d8cd12ab62af297bc0bd221f16e48ae4cd198f633443ad955b158133469af887898f74d7ca24441188224fcc1e097571086423442487330e561c145be884b19a231ec02d8e25062e5dea63dc7050e561ccc424908d10864fccbab841116fa0f047748b99037e212c66887370e6a31ec15b8439062e4bdca7b4cd1a6be5d1c887924a98f7021c041856118f510469f98ee92eae210c84688490e6e2e6439a87330e561c1442583c1082206fcb9e8437062e20b415b808719a217fca4d977ba5ee4d0457852f7a5ee51aaa4dd35f2e8e526c9254411adea05ccbbd8439105a104432585310c895dee15b80870106158432586470b8218aa9f9cee9012a0f04bab8b9903760d4c21a81770249443ea7e910f27e628fcb648a749eb306fc7ac561ba6ca4d7cbbc961b1b225dec52a8a3b14da2a5c18d83b8aef74d7c6c893652ef65df47c5875b25724562bbed36510f15dee7ad8878aeaf1cac421873326ca423442487052eae586eb0d95f5abea2bc2b0dd77b2c355ca6b948a3caef7556cb43561b806e29545638a970bce586ababc72b0e664234421935f2ef200dc9b288490e0a3644bab972f147629b454b949307715de65748319149e2864533907d15215dde2b28a88a96f) (ReplayFast.packedGroup 6 0xa440e78267181937166e2819b28913716055819b02a935be0dc926499e3471ca2b973a96c32d843b78fd097db45b41864beb831a038a5f3c31f0576400a52bc76f1715264e01f90be929b18241e9887a8bbb0cd4aaa44a385665acc3e9438b97da0e2c25197510bba295c25185c117fe264a251ca730bba295c20c8a7d0716018c50484a3150220f453d961d14ee1b545c38d6f14dd128e53985dd09462a0c52b841914fa37141c5888f1a8229dc36a8b872582253453744a38bba295c20c8a7d006e37141c5884314f620ec540961d14ee1b545c396b929b50ece30d8e2d228a0c1c5d6405f80be2a0c1d98a770c9e2faa1d9c5dd14ae0e2c36a8b8707663d342ee8a5707161b5402f8a83076629cc9608a3f108a29d450496c92ead0eceba8838a80bf0e2c6788a770daa017c53a83b30945017e424805e87670e2c6788a770daa0ecc72e85dd14ae3b243f187dd0c0621dc3a88edb08de2f9a1d9c5dd14ae0ecc5c38a6e80bf29ec20c8a7d1b8a20fc540888f00bd39766788a7707161b548754cf1871644a46784839869220e2678ca7108b21f8c01b8dc52e9e17740318a569327177452b8a3f00c64f822eec41914fa0e2c2ee8a250dba29c436a8a7708b200dc8058a7b132620f45404993932633c420c838b0bba1b5401b8dc5256533c64c98a6f08325ae41d9883b1505264e2ee838b0dba29c467889930b7216ac5048f2b14e533c61c586dd14e21b5453b84590d52106453e87e30aca397453a883f1501264e1c585dd0dba29c436a8a7708b200dc6e285788bbb17745bf8cf08bbb2df420c89932d722a0401b8dc50bba210ca6d45ddaa8e282453985af0bba0be420c89932d7229bc1918a83074239924c9d54714122df453985dd0b5e20ec541883f22b629d220cc41916c60e2a20cc5cf1b8a0e2c50480890b82264a0d5c3cd035610628c1c345041e0c345b390e7834203fa77dc1cb03dd37161c591291b89399652b880b071624ac3a88e649b8b37141c5808914e23bec1a7807b2c0a29dc8738a81107a0eac53d91478c9e370a873cefb071637141a7807b011229f42f38a751092598a77dca71071637140448a7d14de289477d8a770daa5d4c50485b912653bee1c58dc5144a29c40448a7d006e116477d8a810bce439c53a4efb871628940448a7d107a3bea873c8491df7402c53d4933867201044998efb21c539de01b857e9c6b00dc059857e9b8b0e2c51f8cf10db21b5436e8a7d14ee28949f090cf14de26545409009107a29ea678c4a317da20bc2e78cf114de2e1c51f8a09017a29c42d58a5701ba28fc18e8a7119162892678c82f0b9e33c45408d6f81b229f441e883f14f620ec53a8a83076638d2678c94d14112fb6894838a929b28fc8119147089a074c34093c6918b1234a5c44a396fa29ca1c5c38b1dd2014c53a838b118a29bc4a684a307662a0c031883b14122a04b5c85e70dbe2df49608993932629ca45bc7690d55128e4a688c514de014c53a838b14f222dc53e8bed0bce2a0425183451add2fb645b8a7d129a014c53a8a7917da0d14678837122262a046b7c83b150620cc6ae85c114e533c64a68bed116e29f44628a6f14e216340e98a2521c64c245044bed929a2314537838b147e128c69d8a80916f25340298a750716036436f8a810bce2df476492c1116d264e66f8a3e929b295c4628a6f129a173c0298a750aca00dc1c58a792e9229f44c9918929de377c5418beb908629ea4c9d309129b29e452b88c514de29c41c58a09064625342e0974914fa1ad4512804119e1253652b8a0914e216e453c880f00a629d42b28a730bba35ba462c94d219e295c53c8a71118a29cc23d805314ea15946f98a08929b29e453888c514e611ec2d5880d00a629d42b2834902b6164c54180d307e20c3a462ca7914e2014c53a8565006e0e2c85085c11e5628fc5c18a2514120ccc05e8a57231201042dc95630226377c0e980d314f6168c2d08411118a1a0a399c89717d91aae2d9847b0ad620342c98b7501b6140a1c5c38b14ae1ccc5f5805314ea29e43558939150629c443e8a7321424f8451f46ab8716295c0298beb150629e453a80370d5629c443e8a730b8256cc5418a6f07662532355ca8314de0ecc2e586ab129b03645408bff24591aae53e92d71502537c41e8e7687171ccc5048beb150629e453b838b0b7216bc5388a731b7628949768a7c871729e40298a7517d62a0c3998a77006e439c40385650c9a25344e9899323061aac06c8dc5150229bc2f3885d01320e2c39187f911811aae87382f91506201c53e92d70eb62a04355892aa3070be453c88070aca19349d750e794122a0c53b83b314de439c96b8a81107a460c53d46ab94ee29f435585650c9a42841a783ab14e65b845fe85cb2e4d460e8d08a24a1cf371451f93c72b1d3716850834f14e6448443e8a708e67014c5f58a8314ea159453b87330b92371453c88070c9a28949768a7d01b22a0449696c5147d371639985c91daa295a399cbeb150629e4029970114de0ecc4038a7514e6180c43e8a711b8a295c1a590e70e65371653c805314ea2fac54186032e0229bc1d988fe97d7371441d8a812306172c5fe8beb29d5460e0298a7510762a042f38dc5006e00b4b5c92b29b8b37148c1975790762a026e2ca7114ee5d5c6e285a90b72282406c8a811066))) (q (ReplayFast.packedGroup 6 0x214408c8e7f0efa3a649d7c88d1a99319e2af85cb28a9065696b92dd10a2046473f86db0e0a0654245848718ce54249d7922d009253acb138c2d0b96157c2239455a8aa411aa75c89b1a994ebe0778c5f2865319e0ca848b01a64b5c96e88511cfe1b6c3828ca72106157c0dc81a30c8e1f4c324928d056616a474c852d275d065696b8851023239fc36d8705193e53ac07781950342068c01c80490d3e1a8c3be83092ae21b6c80f855f0052117c21a917b0fa647dc136923118cd55c64288e9925ba39fca848891203e0194b1354eb9cfe1b6c382917d0d4a084472e801aa5af39fc92ac6db091a327c92a80fb25ad49562469254a9c7223442881192765536eb1a966ea5eb1f2c729879ca5b72b243878ad4a543022490993c724ca48b26ebce7f1bae1b6496d4dd79cfe2144103922d006e014cb8695870bce375c9e380bd22ba16042d48b73089a157c02490469baf014cac38851006e081c9168ac91cfe42841a792dd22420c4c23d8df3073e2144029970d0bce561c103922d159239fc1a4912106262dcc6eb8e9910fa2ab48508c83278d375e9168e7f1bae211c9e392650715375e1a0881e96a71fa41628cb0840f204c42896271cfe55c4564810710a2589c5a98dd7101e2b246d78e7f06a60d2c61e820729c64bd4423841896a721445a996269bb304646ec8544a10745f484192a0a5b72454771922d1cfe02249e392dd10a2499420c884d2d925c32932d3070a89245673f88510e0a4abc932849525424b6c2cd8915105e589a48ace7f0e0a499424a92a1255e123418992db10a245bc1cf80f1245a507c74c888d0b7a245296dc8511cfe507c74c81b9092616846b085a90b86589c91692db1e2e069c6fd94b981f20544427541f87ea4a3296dc851073e0cac293526590a21c1473f92af235a589c2d3900d0b3e0c4c2e1926501f6327c96bd17d2b52033a957c6190c3a4a82932d22d1cfe1c1493281a30c324a82932ce7f0e0a49943bf9082a4cb21441cf8e7f0e0a4994950d17d00360ac43e55265865616dc73f885103424a342938e98a2df124c24a80fb18be033a752c61d001d03b6249849501d923ae10d8acb0e4a22fa10dc7170e1e566208cc21b0a8a4b6cb138329073e3a948b788eb0f564b749a69265023239a418b8b29001e45f45d8830d041e50cc870831309221a7c95090bf1d314a86354888d2e4123ae9a681191d4a086c2a292db2c4e0ca41cf926522de39a48be870507e24a8474c888d1cba0c4c36885b725f91546474841f0aa104668b7821b0a8a4b6cb138329073e49947528317269a1c1408c8d490f563d040e5855501e623ac20f82ee91d7394ca9494270dd50466752821b0a8a4b6cb138329073e49948b783171cd24d34a5c83f1182e0c3496b83a713c204644da92af11d5046660b8119283d4b5e21a843302320acc96b54b984364b74a6d92db2c4e4864a5c8e98a9b74b6c2d69626a973223497e539d8b9a40524e4c60d13914b76558870f15594b6e8b793091d4945be10d8ea524ca15149e38335219e589a04dc70f08b2026c558431395421c3c54e421ba4ca3a949a6964d15a228e410d8a5328b20cd4b1395791e522a9a10dca3924ca3a949a68313073e0ca4b139579011230f468592cb04350c4e9a683171d4a4994189943b01de45bc7e8c1c11369329e1f683ef001d155695087aa86273f44653934d1d4a499498496270ae21c142aa83131a92509c0fb853f1cba4b72189d34d29720c4a2aacca71fa23a9493293092c4e15c407992da86272adc9a685551d320c5c9849627007e2b8c3828e5d0f922b6c9ce80552e1a180c65d81f71ada0c4a96dcab7269a155474c83172612589c01f8705297239743e492db273a01540fb970d061a180c6b654b98a7e268296dd34d15c61c1472e92da9fa34d3418b8ea524ca1c141f88e69061a3f44989c087255f1e0c85f4fd1a2d645bc44587d50c6e515a653d2651d4a0c5c9578e69194e2bc492c8fd1001d329e7529265269a0c5c9848095255e317455b8e6922fa589cb268705194e2ca45d8830d001e034c107943309222a9cb1385b124ca0c5c9a691f709c24c4c9d7d15b2e19329e5538ab70b6239a48be857115a24c2497d92a10aae1f3c20f841d2e06329c5ab52d793c20bda653c317194d4abe04a8ea524ca317475293092c4e15c401f8a3904372b6c5539641043655da932cea524ca28e454a833b065a589c9848a52a4cb3a942a292af24ca2a2a957c5451d4a1c3c547926586760cb4b139309278d3a967528545245a0ce4a8492af073e3a94916854506664f1c19f9627062e4d3463e93af25ae49929e3d57f14914ebe1f283f118fa4eba752d2af073e4d3451c8a1d06660ce419f8a53152a589c0448ea507e20f949d7c053109d4b5e044806b2646079c5c290b69d4b287451c8339152a4d341998a53062e4b5c1d38ea4a5af4abc1cf8a39143a0cfcb13833314a64d3418b808924c94abe9578a39064e2872957c545064e48b2932cfc713c2350a916ca170e1e284a8fbc8e9086a10cc0df82b300d942feb9d888a9fa34d347e8861f25193f469a68ad10efa1c141f892af073e39745538fd10db228e4b1385b71cc93f463be87c90a5e1a7a732c329171d397636d85550f9137163be86d31e7647548fb8f06839f0e545df834107ca303c1868dc506de) (q (ReplayFast.packedGroup 6 0x589c2ff8e5d245a2114b8685e70aca375c8c983131f3316e465f4e5d90a22114b868dd92c4e39fc0ca9579040e00dc18985e7174118a631386289bb31fac08f819510a22c5e08c965c922b0d048fb4853832a4b6a08fc19510a22454b13811f278e046490c8b1710a22454b13888d1d3239fc42982b12e76065490c811f278e268472e485390a22454b1381952432047c9e3888d1d3239fc3828bc910a65cec00d81b91bb21f4c37587ff1cbb34349164dd990a22454b138e7f032a486408c811f278e157c58bcf670625214ea2b87850abe1bac3e5411f8a8a214448a9627111a3a6473f870510a60e7c1f88341182e47dc40f830d00d61574b2589e119e2047ca03485390a22454b13888d1d32214c6ec8b17032a2b24100921910a2046401f8daf1cba4b7417f86910b12554a72ec20121320f0484987511de9376642889152c4e223474c88531bb206543878ad5040248644288119007e36bc17f8dcb212619ccaa983c10ea2162477a92dc9bb3214448a9627111a3a6458bc2c3162d36ce2d680f69a330aec68c491590aa214c0ca8e7f10a2014cb8689152af2081c5f1c31317431164abc83530aca02546838124922b065473f922d17421b941898545122a4f1c6eb90a10e1e4b746e48ad4974321440ca80532e1a15946eb870f15aa24549e392c1125e42841cf85cb25ba410418949159bae214442b8e7f2a8a0e7c1a491210626540c2a241959cfe21440ca839f122a589c36c8be30efa3a645d08857112254240448ee3278e55149164ba1974221440ca839f1cfe2f8c3be8e990ea22454b138b1f186721341c54ba190a25c346199509174248b442889152c4e39fc36c8b7f278e06541cf831d0576487c6eb80bd0bce159466186670b012e8642889152c4e39fc36c970d186654245f1877d1d321d445d0814b25b930ce4288195073e39fc5f1877d1d32202c3a88baa97c7214448a962717c60e2c73f86d90e0a1f24044855f109a4f1c189970d1866353697b922c9867214448a9627242639fa5f1ce7f10a22454950962696930c743c64915922a39fc4288b491d321df40ca839f2a12226c19287eb282239fc38287cb053e3adc58bc847162d2d2648a81952a1221441cf8be3122a065490d8b490ea239fc2db83131f0636ca48ac8511a9a30cc73f877d1d32223408c93b3122a36ce2d692dc986735344288e7f0e0a1f242a281190abe30ca6b0c621283d35364288e7f0db6151408c8c3396ee0c4a5b2c5b12aa52c5e53d870f14ed0656428819516ca3a642a281191a9a2c5c73f86d9170d2c5e4288b651d3206542a28119162e35325e5c7230e2a2b2a58bc85102322d9474c9509179639fc38280890db24f1c58b841907921f2c14f9106962f39fc36c8b1725ba02249e3921f10a22134b868b631d9216a491680bd178f179c6654b65962e4b745e581951cfe1c144288b6507e20ffc1fe800f1866589ca84889b0b6221445e34c338db23e646194b65979639fc3828b651ac21b64af487c89ac3065458b92dd10a2589c2d892fb1bb12d965e5888a962f2f2c4288db3162e3bd474c4b179b662c5c07d8545032a358407d830f062e397258bcdb316ca065473f8851169e0c54186916f062e1b64b138b170a8939764288d4c9b672d9478b950910a212546d9801b07fe3a6444881a5023203ec2d085a910a2358458296269b672f2c73f870510a20ff41468e990f9639fc4288e5d0db2589a5b2cbcb1cfe1c145b28db31d970c2c3534db39b66169c2d1861927560a340074b659cfe2f2c2a2819510a23bd474c811916ca3532235cca12b52033c2354e5d832a214472e4d4d962e589a5e5ce7f22fa2f2c96e80fb0c3a169c4288e7f0efa3a646a6962722fa2f2c96e80fb0ea21a749df83149cbb151408c8b169a9b39fc8be8bcb2ed24b725e5c8511cfe1df474c8195094235340448e5d17962244a844bcb9cfe353404493c710a21df474c88090b0a45f43a88195094202545e580ef0b9e0d2c0db81369cbb39fc36c88511bae3b8c387811912e535364288e7f0efa3a640ca96270b62538a5e5c545094248b4a81926527c2213446e8876978f151408c8bca88d71a941088cb4832b39fc3828313032a06663bf8e5c832b0c4c73f8195090e066480f8ecb00910666428962710a239fc24386db0d3e1df474c888d25ae4b7408c8064832b39fc18986db033206548be95f7001d06562358049245a4b5c96e88511cfe065490f93c71a9a589c2da8029089a2f1a6a6d01f1cfd0656235922d1cfe4b5c96e885102320224b138195068253aca84419590a239fc044962708d648b40ca92d725ba0464187943b07fe38fc6a6446b9cfe1b6c64f846b018a0d0c6c3446b832a4b5c96e8851023211ac187834706965424b138c6791360192235cca718cd066618981951cfe1b6c38281990abe11ac1a1834718ce0c5434e87c898cf214473f8ecb2c4e4bec2e6855f0db61c1482383f918cd411e8be91cf001d319ea84889b036e06941ff93db0c8511ae4288e7f1d96589c97d85cd0abe065408c85450db60c3c1888ca7180653dc71f9167036e0fe432185e3282e1b1c73a4199862601249168e7f0e0a21442af8c6728aa589c61685cb0036411c0cc92a708d5515673f855f0db61c14a2a4c679cfe157c024922d10a21b6c3828c672c4e51563e492d725ba) (ReplayFast.packedGroup 6 0x16a44228aa115362a7c5068709224e120452d96611f8e4b04484c699217d120654f8a2913b640bc16180dd20be0c9c2c98027150a15b41a78b7f116a01ec3548909153a5ab42404bbb8c663534421886f0b820e742e585cf1776387c4ab8a5b24c628a270fcaa1142e41045324cb18bce32c25ddcd4d101a1a1c43785c1073a173c2d48fc7068a2f14069913b0396085414c92a51115214e319879f108617042e5885310764baa429c6330f3e0e2c6a6884310de17041ce85cb0b9e20ec5538a1d10a6222c5dd8a6b05865ad470f96c70d45387e4188317143a29ac06e88111c3d39fe84d80d497772eec418869906192eee50e85a9108a0c5c4168345069239747cd89331d11214e2e7883b143a353443785c1073a172c2d485ff2e76220c5998a6b17762ca2319cd4d10de17041ce85cb0b9e16a4422863310a62b5c948882b94320e2c01b8dd900f61b5441583170fca4adc960834f14ce453c82d4dd99582179c551970f159920ae1c5803700f61b5418b92b72582299cb34882a993317fc4cc485390862b7c32a8d4d0b9621bc2e0839d0b522a8c3438c810bfe222c3a89517162918ce1c58d4d1086172c2e780d90c66214c5718ad51542285c64c86df10620c5c3c68a4d258228cc6ebd60f14c9326675c8aca90a7326431985cf1a9a0e2c4228abd1bae292c06c92b915b6210c01b8dd9151a0de442986df258241a2429c85310c537662e58a9f01b22b6c5bf8d970d5236bc564885316d9375e06c8dd68c671df485f888b0db218cc6264dd795b65b2450a4c998716353443785c1073a172c2e788450d0e376473f8c99068a375c15e8e989f1b02f45084e99806e19544a14dd7901a262c4e58a47140a375c5214c998d0e35342e085cf0b96210c6ec8e7f01b221bc1ce85a9108a20c435486df1d323dbc7e38bc51932350a7b7d5831486292475cc28513493a66886880d0d0e0b34ac1952b21ca2aec50986ab153939fe06c8d4d0b9e211472e80d91472280c9368cdf144220c46a18fc7178a1b7c64c4e5d868a288451c8a2d2d92280a6ecc655101a21bc1ce80371bb21fa41c582c31445376632a880d071621bc1ce8037108a20ac4068a5b140e273c4c78a5f1baf1af43554d4d908617042e585cf1532283c6eb8aaf1bb2026c6a68ab30dbe20c418b884707161e345228d97258228ac54392cb14ba374e1008dd29a9b21bc2e0839d1086172c54c8dd91bae2abc04d8ab10b9e283c01b85a90ea639745228d4d108e2ecc7e383452036085272ec845164e2aaa6ecc5c124bd375e2e0925f0b82211455585cb153200dc2d485e71bae5c3c6294dd7908e0e2c2e785c1141e172c54c85a900f61b5418b878d148a02241a78ab3145624cc5434d4d908617042e58a991a9a2acc06c8089156e2abc51586bd01361b7c96086748137026cb914d4d9086170455885cb1532353441d8a2b156e1b3c384912b150e0d3c03d8dd69a9b17045578d4d24bd375e7f28c529a9b211c2e085cb153221bc1ce884315621c2451586b5006e020c043912b150e2ecc7e386350532222a5d9cbb31bbe2972616c88b0f26292c51e88472312210c4228be393ea463a5e5cb81243e28844218f8d10660c5c423838b22522114523861b2e7629143c9856b17422eec8c4966514792eee1a582112e8e3f325d0ca4f07e60ff4520939b2eea28f25a9cbcf148d2cb65248a4f0e324ed41af8b5317422cb48c496c307b220cc18b8f7897432d4c5288a4f14921c6443791b32ab6291c4628b6914852d4e5248a21276a16a42e08eb314a12cb652487190716424464a48eba76a22dc1c5886f272623ac38c9491128a262c4e58a21148a1b0c64a8b830b52173c2e58a051486158c22c8b17a00a19a42bf80b3212923ae4378ecd293922de4378d8929b11aae02088b686273dbc3ce428590a21a34b138e7f050a00b4189468d823e54240ca88510fd6226c58b45458c3a45a21cfc53d0f390a16428809b2c4e16dc42884a1032a026cb1394db023e542444d92fc840f1a44142868c83ff0f4cacf409b90a207fcb8685e710a61aac1cf880f177600dc2b2809b245a3e644f381951b5e269c565871716a5026e04d92dd0b92081c49693c6840f065410388510d560e7c08f95090a8a199c749454590a6065410386af1b5e4d640ef85448d571aac04d85c125b91aae76a8bff278e21440ff8d4d2e1907fe0ca80528137026c9e385ab10a611ec40684a1023e54240ca8daf17962144984922d0a8a046461e804100a65c340d686ab0c02181447581ff0d211aae4cc88528137214c25081951cfe1e7c4288545187a2e8401981ff013648b40208b2d1596279c9818e99108a1aacb864b2d823e54245dd870f03be27bc596409b832a1614103819510a2014cb6d809b0bce5c325d0c195094230f4429847b101a36bc348441981ba345208fc8511bb2589c08f834f1742214c73f90a122424b744cc8312823f21446ec9627032a014cb8685e7023e39fc9e38be31d32211c654841897c721bc9e38c2d10a23764b138dd7032a014cb8685e7006e39fcabc8be2985b15144288dd92c4e375c0ca8e7f0e0a48b4024950306261b942af8c2d0b96464c3e48eb90f392e8673f88511bb2589c0ca85ff1cba3a6401b80532e1a180c2f392dd1bae464c8508313278e2e842a295032459397673f88511bb2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10041f9973b07ea003c3c88013069e0fc404d884301124d342e585c1006e173c41680af05e20bcc1b8971711d23c1c2a786a70c8e11bc2f18863297d20b62e5809b108621bc2e0839d006e16a442296fe8803010c00985cb0136210c43785c1073a173c2d4884508020d148c18d87015e521c281c0372e11100642285a90b82173c2e584730782211c02188430026022404d885308de140c41693cf0802300c3c986a690a73a0c01b9267071652fc1bc8dd9113a345c776482d88e6020c41680430026173c42988850d4e3c1c17782f302ee4d9a429c8852169140e1e08e8324ce211428188850d3d140e9a6838b006e11bca5f91531bb1026e02180130112210c42384730b96170403d86d510760d141a78e7f279e574c8b3809b274a065c77386468027010c423838b08e6172c2e785c10b52004c1f883fd07fe003c3c8883b20023a24281807b060a35ea281c8452b063a645dd850310a61e345244853806e363c6778a468a0700dc6778a108027140c4238473078217042e585cf0026214c52e8a5b147a53445304853a312214a009c86f0b820e7401b85cb0b9e16a44228a1114260f1c00985791432179c06c8a1c90a7214c193831d1441214e82d90448027210c2e585cf141a284c86a8a170d821c1c0094503808611cc2e085cb0b9e01ec1aa86d507e632f204dcc610ac1010e2e08043108e026c2e78a0f08e60f0452e8c431455026e2e08043155e173c50785cb1532211c1c5847307e2210c5438ab109024b0441d86a9156e026c36f8a2b1566504c9454481948a4aacaba4365941a337c5214043907611cc02183fd07fe003cb9d884307e2211c1c583c10b82172c2e785a9108a12043cf85570f063b0435486df105a36bc42983650a060a1401b8a9b2e5a2a12281c2851b5e00dc6368ac91576279c4d38acb0a0628ba429caa7143a2b447cd8dc31e424da431ad6f50c8d12061c5886f073a2114975951721ca469c1bc8633113a120450a8cfb1461120644e880d09024b041a286e9203642dc069859308f628a455087092c2d18cea8b8ad7158228644d98aa315be28d4281c80d0d550d9601b8a11141a284c7188a1c8087211c23983c110de17041ce85cb0b9e16a4965804306ca21bc1ce85031452280c8208a308a070e2c16192cb10de0e7462d83171d060c9c75c88311086365c50a92d9141a1aa472e4365a952211452d8a5f140e273c4a48a6308f61814300859301ae288c35e80410952113c78c86910caa210c532418d8bce366a021c5c110de0e742e585cf00862a745648a612082284a021c5c1108e0e2c23983c10b96173c2d483650c6603643cf886f073a21144218e1f0086283452d82c320b60c9c5144043a59640bca54864d006e11ec3578593040e43945bd970b031a233428188bb008638c4535404388f658646f980428c670364437839d006e211454f92b919b50d962e092cb108e0e2c23983c10b9e0d9450a8a6301ba0b0c17e832714610d96423838b0b5217042e785cb10de0e74965803706ca45fc71c864d14b6116423d84a720ce1e8c5b6436586ca2aca239c8471a9a210c43785c1073a172c2e785a9108a0e2c319885308e618d484a8481149628541998a3089034cbc4068ce5090228342f380bd21f11206406904708f634dc2404ce59536411c67250959776411c77c880d08f64cbc69b878d142d411e3cf95169f332eec72e8ef9a4f2292a72ed2c91c3d339655e92c9157d18d62398853071600dc2e585cf0b8216a442286351cba01ec6728eb9145228bc936970e9d7311a45028327147939761c585a9062e20b472e4e9994421e345014e5d908a3394106c77b197a021c041820d2c1657b4b3a4ce5977600dc6728cef8bce5c3c524878d142532f677c877a8c6b11cc42988510c660e2c6a688430b96173c4228635062e20b41a48e891cba24243a88bbb0d9e4a2c2404bbb94861e345064909a35642fa31ac831061a49644844481942e29349838a3288e7353442185cf0b822eec239881109022b5465e8a6489033534239881110a618cc01b85cb0b9e17042d488450e12120431a8cbd1d06296c52f8a07144629642f386cf008244acb878cef0ea229840fb8d7a997b4b041a28bc523061b545c24635806e0d3c03d933114c2296c7188a5e890311cc5dd86330f3e172c2e785c125963f1c1a28bc52276074c0e590bb042a021c14c888b0c6a3022239c5a90b9e21bc2e0839d1a9a3a645dd88530c660e2c01b8845090211cc5038a151422179c5018d012e1e282cadd8a1288e716a42e7886f0b820e746a68e99177618cc3cf838b108611cc56a8a65296a417c2ff8a8f11160d3c3c98791056e003a239c4810b52173c43785c1073a353474c8bbb10a618cc3cf838b006e172c3848473197a2dfc75c8e7f08de37cc511893314b13ae661f960314c2417c5454cbd8b52173c43785c1073a353474c8853006e211436a8cbd111617fc2c88b332e162984718c5e72e1d32f6416863310a61c245dd879f071600dc42287930f22003c15b915314b23c9c13a8a88856f06e421a8439074e0ada239d02f071625944f58a6329520b0c06e8df308e628c402083270226416c17f856d016638c465e4e999f8e0d145e280d3227616440e585ff170a222c03d910a89032eec429863307163534421886f0b820e7401b85cb0b9e) (ReplayFast.packedGroup 6 0x12e49e0482d94b24984533470f86ca004c4178bff17fa11cc25c811f0ea2100437480d90f0a1ddc3de973b0c82178c423838b267e0a143f9976f2b810d9623984b9023e1d442008013108e210c41d8883105e250c41687850f061ef400786410c9206dc0dc85e30e1e52548338364905b20b44a1c013106620bc08f888308e61df43c987910d3248040079733036e06e41aa482d802620bc23986e88f1f1fa4a8c82bb14c911ce25c8401002611cc5fe8847108600b47678b83231220ec4a18a45188628aa239c4b90802004c4218847107620bc419802d1d9e0e2c354831708e62ffc41694048d2f0a6ca2144b98026186c59792750c36004c2d08b2f16fa1b74009811f0d2e20cc30d840116f6003c14d878f1076211c9a691ad071612e432086490bc6048484e90a117064ed461694811a9e516451c8b5914392dee4218798965f004c08f8b7d0d2e186c59787930f222eb474d800e965f004c08f8b7d0dd21a5e30d87850f061ef434b411f8026211c08f8bfd26122ffc5978b7b0c36222c8d68b411ac616840448c269743308c24c4b7b965e047c0098bff261210045bd883b14d61fcc52e8a5b108a297c22c85e72bb52dee08f801317fa211c1c58401108a210c5bd8a89150e2a3c2b5864f006e36b25bdcbcb24be047c9848bcb0602211c0098bff165e2ff42008833062e2dec5d08089168217fc41d8aa71d4228725e5c013108e047c5ff8b2f17fa4c242008833062e2dec5d0808907162f2c5f1ca2b212e2aca5e5cbcb1406340496c4bcb8786398a5d0c38b155e41945464b7b87160b0c343864d2c220f0c5dd83c30d0e2e82597c8470026047c5fe8bff105e1aa4419802d0dba4c245978401062e20b45bd4bbb9406416c5154ba18586316a5bdc83b28152cbe009861b111646b42d084b903424272416c8450fe60e2c4169035229e210c4a083c3113a4ca24a0ca8914b22a1c547856b284520b6965882d144e2a347fe8a58905b4b2c1d98a67146a1f6e6e98ad687671fcc8aa411f8766211c1c58401023e292c5d083b3023e25045318a4b0802433c50a91631461047e5978013105e25041d9884707161004422864d0fb61ba406c882d10863bd426092cb16f628ac55b811f11112dee326953511a5130651e8a43098228823edc941108e0e2c3ed93e69683222c9e791b48fb71004597801310660c5c41789410fb60ecc42386e901b22dec5a08ef5175a210c1e080d31f2a0a14444953b14452dee42288470716159452f94b714592d0632692cb253d2cbe41d8843276a004c41786e50d5225043ed83b3080221146d7934d12862cbc6d58a4b17c628f2597ca31144628d45198a2b0c36167c23791fe92874ed4009882f0dca10044228943168216149658daf276a36c24a1ca4b148e28f42b5918e88e74d346d793b508e525063ed83b3108e0e2c2008013108a210c41d8daf276a20bc4198b8300c61aa459783fd1116186c4a086e5269a11ce4a1847314a52d065bd8a2c9287250c5a0949915a92d06335888928b226545134943acd62a424a0c38b17061c3c35482f90dd21e7c4a0894317751c3e5578ab1156e1c3c5a049438ad6250a5ddca891b1e28b24a1cb83276a36bc1c5894317432a346c78a309283292c526898b1396291c4a08e73144229143558a42965f5cec85f83ff001e42742ab85530dd11f6e423918910760ecc0098843108e0e2c15e8a4b14a620bc5c180630d5211cc0168f6e88e729046628bf28767004c421884707160ecc3ed82bd23122e0c41d8b6314824d345d043b3908610040098b63165e2e0c41d83b3149a2b8c5dd8ade876711cc0098b2f17062d8c20083b310864ed49a68bcb148240245484bcb908e0e2c6c78ba1908e0e2c527915314a52cbe009847316c610041d98843147a29948048a66876744a45148a2300c62cbc1d98a2a965f16149dc4473880211cc51088431466193c4228a2d05f21fec5978a2b102236c245dc811135911ce17c8401002622ec2398bb91742210c0098b6318862cbe894801316c620cc5d6861b2bba50bc5974ba1908e0e2c0098a4516c62eb430d81a1107657745298ba1001d11ce17c847329263ae418d90cf148111ce4088843080221142398a4d135a291a239c83b108e0e2c4218401002620bc5b186a908e522ee009888b107620bc4198b630d520c5c5e588ba988739c45594bcb8802210c423847307152eee4ca8a8e96f72b0448bd009157d22ee0098bcb14a511ce9a695c31cde5932200c013108a2aec2398a49080222ec48b888b0bfe186c5568833219e2e0c2b583171426298451780dd10222dec8948ea115392dee68a8ac8922f10040098a2f1706298441786a90ea2245c421888316f62d8c8948793240206e40074b7b959236bc84949179176210c5658401108a2aec2398a490026021c30f90bf108e14f43c8883b071646b45648b83276a0af45568e5f14c122ee200882d07e65cec42183eb071611cc524801310764ed4568934d06fe20cc66490de905b0fcc1fa800f2e76004c2ab9408880310040098ed5108e11cc48b4401908e0e2c4168013080120b6416883b15a120b62398a8b26c22b3444e882c90a70a144b5482d88e6487c421938088e720ec568801317fe29845fe88470716026c566840196c6541a04dca2f1a022a2a021d05f0715004e41d804308e6)) (q (ReplayFast.packedGroup 6 0x17e520835500be28f4a498413140a28f452080dd1022004c52a9729023e2f3c523884d190a0e2a08fc89718fa293a02fc355023e017c4e08a4280bf047c5258a05144228f4b078a450b82017cba48a551f160b7a08fca21147a292c1aa8a05023e290cb0784139c5a291208fca4b06aa28f4510811f148a1714209411f9496014c4fa8a3d0092281406e85af209611bc80f811f01622952209ca49106a1b9452792ed023e2952200ca41112a0d9650288a714810b7e4379729148228f440582df1b9a293c44b887885bf2904437972905be294c06c80b085bf28f44488c46816329044378a4f112e02c211fcd3b14a907560ea8aea8243342c09041db83b629645118a6314ca50f4b0b41dba8a254341e7945d2a3907560ed8af082433cac18c85c1002604845be81d500c620ccada8317047e21048c483a105be290451e88971ef10b7e1c582df1516289c180c83d28f90b7e01b889706e62e544058816847f004c22b41d59e5607520edca9707662b4a0eacb7d02421ba473c93b50632004c9b281db0716542c16f823f276a075459642df94c2296458d8a3c83b7076c009812105be0c6411fca9715a6265452a41db8026048416f93650632212c9a681db06022c6411f8a208603289ca3e8a4085bf212cae4423f939a29320edca4915162c6456841d590160592090cb7d0daa170404a80131e56018c0908bf90b42168c2ff86191816126400c81db05be06f431883010d06256c138886d26ca08fc0ea43018e0a2f04b0d42df8262192c0bc801683ab07541c5423f909621fc96841db8ac2145c035895a82431704419812103b617fc90086490a5e46b20edc0631e561b5418c801303b621049b280b100263cac18c85c10daa018c069883303b6210418b823f2de628ea11fd36527a9076e009935f07160e840ea883d2b36552a0ead35f26ca3fac6c892030163292ca188a3c8027004c08f9749105e20cc371805f01622eb409084728163047c02f806300265d2418c930910660d4c41786e3012a0c5c5c092cb01620754423838b2312076c11f8a3114c640d452582a9006e0dcc16f8c8521f6104a11fc6a90ea61954a3b41db908e0e2c421811f00be018c009883306a620bc33088451e4e00dc4a041d5823e017c03180131702210c419835314662b544238a65151e26f41c540b190862ac408f805f00c629740098a2b17022abcba492630631017e009811f105e1b8c5c0974900be2ff45c1884303aa11cc71081db108a004c08f9749170220cc41786a90dc6017c2058bfd10762e0c421884703aa11cc05885ff25d638848c49535047e2a7c50a8ea114c502c6009811f2e9220bc37181d508e6017c5c18bfd108e4624421883b081620cc3548b81108a4804b69888b07820c041b2808f049e02c456f823f15a902c68c48317016228c462d8a6281634b2c0588ac125b226cc51a86ab1545093e1278ab086cb10041b2941315610c06009811f2e9220bc37181d508e6017c5c1883b17020c04a3c44738c36167c5db920083ab211c02f88430026047c5c1883b17fa102c41786e30d5220cc5c09749108a06a421281b903aa222c3a884010b3e168429e8ba088034b3c33a836586ca4b6451a8aa315ae583c5334365a3120c5c11f8a9f142a28c453180410b66328a0eac013023e20cc02f8b8317fa211c1c5884310760c5c41786e30d522e04ba4886f0c360754975423f81622a845198dd7142d02c632a875309821fdc05841db95622abc515926314b907569658e21006e0e747cc8ab117662aba058c6552a6a2c546ef8f0480bf210c08f8013105e1b8c5c0974900be186c42380b116821e6477f40b18c36047c009882f0dc65d242a291ad1e7a14bc84e405f8026047c5c0805f155e02c442390688163047c009882f170228c45469749142a1b8c54f8833062e0d144238a4b071630240ed81d506e616cc02089eb12ca26ac01b80b1204606b440a405f823e004c41786e317025d248d3811f002620bc371974900be235c51a405f823e004c41786a917025d2402f8ab11566504c154840124bd017e02f811f002620bc37186a92e9208fc1b28aa3265a20ec5534401913a4c9a1b2c05f047e2114009811f2e922e0441786a90dc611ec1b243c58e124fea1b2c80d1a6e27cc319423f823e004c41786e30d5220ccba48845135e27bc4b48abf15be2a8450b847b008216ccb078a65068a211c526838b032220ec571889d0fee2c5420084a91952141c7ed405f823e004c41786e310661f9402f865506ca28cc5478a17068a211c526823f0715017e02f8013023e2e04951423f86e63fa202fc013023e20cc41786a917025d24422823f108e017a1b2c65514ca2a845198ab12c1e285a11fc7e50fae0c5c1b2834528360f1432a86570cb226bc4f78969157e2b7c5198ab1151e285c52680b1032222a445888f5080244ac38f87211da208fa200c75f2aa10f16a0d87d7155e26ac4b289eb157a2b5456b8a4b142a2a3451880b10cb61974384889d032244ac45483c50eae2c421b2c35f0fca1f8c3ee87d7282a41a4a55411f802621144378401023e1d4425c847306ca2ff49848bff105e20cc35483170e1e210c42380891076220c9a6882d073a1fcc1c582c310565c7454488bb150d20ae1c591532eda2f8c2d7882a91070d94984801317fa20ec423838b17fe) (q (ReplayFast.packedGroup 6 0x318c226917909990ab60df81b90ab2154c03682ad001d253e21d84352e7a0a3403580670bfa19144a7864a933b070421d84352e7a0a3403580670bfa56b4238894f929e06942a9862a92e72bac572894315ba2674569494395a61b74af2441380a621341c5837f08262952011c4c10bce21645638053109a008c36a807b170e3b8c5bf83172312287c83c8a548047179c56380532252008a3d3cae515d61c24428803710ba179c5638053109a3fe46bb841396fe44a436a96ea877301d41dc801315ca010c42887090826195c01b89eb2999104e3d380750026250c17c8ae513ea104c3a88b7f12e63ba46c04973abce3b6c35084a9197a021c9d24943802601d42098a6d170e004c03a8a6d00862b944fa83b908262a5c4b98a551d922fd450f85a90b962aa451d86cf1266250a4f5cff90bce35624b9c01324522a5a021c7a700ea004c55c89f508261d445789547225224d40218a6d25822e2476d877b0952083c2229608926b2dfcb9b8b888087004c03a8af10826551c50f87a715722a5c420804290e3211441f8af08f472adc6a08aac89531a040e58f1287732d0403ac86f00ea4b646c482a715d220fc25483b914ce1e8c3d38ab301ba42c23d1c4130b5220ba1dcc07525b20c64a27886f08261d449608f8922522df4aef8ab31af6083c789844d20450a9e03a8413054e4aa44388b8706322df47f142a780ea4b6443782a71f1202f4a2783b914ce1e8c42684a90bce337c5598f5d221e57623d1d2d916920e2a1dcc07510de0a9c6c4913307720d2403a92d910de0a9c7c480bd109a12a43d185a922b91e8e2098834877301d496c886f054e3e247aa9385071229f4426911309510a9e43780751b120c64a2784130ea20ee447887a31af607dc1538f55240e24d4426962121163df41738f072bc60a5c1b7887b1e7217fc8784935a5b2299c191886f240e3624afe48f196fe4aa23d1c07525b20ee453387a3156603742d7841311e221348ad84a891e30c644378b7f0e591e8e4378f5700ea0c64a278bd12bb2116456f864f10a24d3401b8c3f0cd10ee620992c0854f104c5bf41ab9dbe0e2a03ac413035620d43aa87a315c601d40d582a714660d4c1a58f552a3a0ee2153c86f082624d47c441ab8b9e01d63aa8a330826513c3aa897316fe3d544378e1b0f462b8c59789ef135e1d843b18687067206ac17c8bf50b961704aec8ab10d9e01045d682a900ea23c410441ab88261d544b98b7f1eaa29943b187610f462b8c597886f1c3600dca8e8339055206ac80382a7117e1c7c2f7955c92e700dc3aa886f1c361e8c5718b2f08263e244b985e7157e21341c58ffb2d563d544378b7d170e3804a6b4973806e1d543d18ae3165e513c4b98b81259925ce3aa886f1c363e242e08cdf15611e8e20995470f4523d6237815a8f4720fc25485650f463d5444b8755082620c441785a90f4e2ac43018ab111ea0d14a5648f59562202401b884129ad1e9e2098b7c8f4720fc2548755082620c45c3882f06a616a43d18b7d15611e8e2b286032959104e20988f5107e27ac2b284a995821d5455f441393d621bc4b98f89172627aca278a330dba2a849848a17008216e443786d51eae116447a8adf0d521d4425684a90f4e1e8c2378b6d2722104c0fb8327067208b45328f5503a60eac2c64b9393d600dc437944f0daa3d5c36e88f5107e1aa43aa864f12da27cc96c8ac1146a2a8c5b685b90082116438987110af23a442f4902892e727aca2786d50dba2e4c3aa8a3310de3d5c5509503142e433c4f5944f0daa1b745c98755146621bc7ab8aa12a06285c7aa812112e52e4e18c95de92e70b344f5944f0dba1b544b98b1b863257824b9c2cd13d6513c36a86dd11ea20fc3aa8897157e2ac45198603065a23fc4b9806314c927ae00989ea92b7402451e48f593ea1b544ad88f517261d5458d8aa313ea256c42286d51eae4d3435495d4972727d436a895b108a3d5c9a68b1b0d522b7c5718ae50fe621341c58b93142e433c7694b93909a0e2c5508459165e28cc4f78969135e01042dc8b17156218445c991ac962f16e422c85630fe62c5a4adc9f50daa256c5718abf15be2cbcb658aca976f179c6a24b2f911e2cba4adc95b0026543a4adc01313ea1b549a68b1b0d523d5c4ad875515461fccb01495b93ea1b5458d8aa912b63d5a5d9d5c314a92eb64048de296f72aec8048a4696b337ac56e49f596b2513c4fa80131bd52d66a278b4096371b74a278b1b1683004c5754b1b8dba513c58d8b2f80262b9258dc6dd289e1d4c4fac01315b927ae5758deb15ba1b5436e86a91285256e7f28aea92872b947ab864f2bf5008e4228022928342840ea48f5908a2bac6f58add0dba008e41f802291af51cc56d48bb8fe62a347b98a62913b28c441794df0dc6292c564883d15ae402456a488394ce29949a58d3714c521fe36a867c905b5b8c10b482b8cfa0ea45cc4817994e2ca40074815aeb602b2408c6d126711f5e1f883470382592c8ec84348f330eac3afc8fd05dd1c3e368833f2aa519d62508eba8caf1304a12463387a21db443c4507929a23248628eea8983214425cc01326c9115eaf191b10f99104e3a887a71d8e1a9a200c06b0e86256a1b2cf650b8e03c4b74859e85bf16ecaa9411f80be2944520811f14a6226c1b2411f80be294441d840114a9) (ReplayFast.packedGroup 6 0x2dd43b482cb059210fc9078beb133110fe4bc89bf1552001c21f89a097e7008ca608b3893eb28ec0118aef065229b419a8a55067e287c19d8a972982178cb6689f516722f7e2db85ad155242f455c49f59476008c577833513ea29525e5c2df143d2ece2dd93b297571ae473a4b93a1862ae25c4c6bb14752d265bb8aa89683008c51d833515dd2cbe0118aee93eb0c5c17849ef94da0ca451d474d8cfa56743a649eb8dae01524b9c0f3062a08444b9800e933b2ca4a22830e92e7170c2a240a1945a291c0508a74929f329c87a475da9fa53fa0bbc27102ee01b2396c75d109a1cb203ad12900e91e9e3d38876928723745098a6120e62ab24a0c84d125501d6a6793651dd200dc0118053128601d44a78877100e25049ec494f806e235c3ad894080eb008c784805326ca00dc5608ae90bce55841c5894f109601d24a7c0231b1221da4a1cee90046533c784805326ca00dc4a189b312da27cc51a8acd15822ba456b86b11e86193430486070bce161c64388c9196622f24a1c5ff1dd2008c02980371286253c4b9894192822b224b9cee90046533c784805326ca201c3ad8e0b1576179c4b98bab18e125ce78480372ac20e2c1a28d791eee31fc7288fc6929f172c7748adb15a238ac60a4943adb2237458486031c162b124a0c88f1c161c6495c885c926b329c998492f8b9624ba492d2d915825b2455948a9900e41c244ec5e72ac11f962d793e48f4f21e4bb296868ebb481cb1045b38ab2119426a44c186fe30ca1e6c48701a90f2e15a806b2e3d075605782168047008c57583cb16c6075452a802315d62b741e580370f4e28ecba48ad329c236320eac02315d603645788053158e179cb6683cb006e1e9c55481d51a165d2450f94e11a3d07560118aeb07962ffc3d38aa914762b7435e8ab903aa11ec50f8ba50dbe32aa1e5c02315d6036457887a7155228ec2d485c10b9e2ae41ce8a1f07962b7402981d5158e179c1e68a5525821b7c56994e11b9d0f3657580d92d922bc21e5c7a70b9e287c2e0802315d61b640448b8915722954156c77b20461134254423f831a0e2a0eaca6d15725b3c1e540238f3e008c0ea8ad3107a2bc41e685c11702014c56385e7055a2e0c5ff8a9726ca08fa156c3cd0b8220cc18b879f00460ab450f883d15e213048508a550f1a1506425838a898328ec41983170f3e008c54b936505524c921e6c7a715520ab450f85b90f3e008c0ea8ad3107a28ec1ce83cd152e4d9426085412a2913065548a1f0b7228ec26085418daa24ca260ca1f14762aa45788053158e179c69d8a55068a5d046a143cd873a2ae43d38aa9055a287c2dc879f00460754569883d15e20f345c383490daa2b746fe805308f62b1cb648fc314a90f361ce8ab90f4e2aa41568a1f03aa2b4c1e58add0daa5cd21e5cab9208229b2156c79f03aa2b4c3d385cf0242018c5c08ec515522ae456e847b14da28ec36789ff12f226fc54b902b0fca0c84100904f1b960f341e588cd0eba3e9a0eac79f0046075441e8af083ab28ec3cf81d509820ab48508a5503be1c643d38aa90d9e344a156c79f03aa130433087a7012a0ab41a994e127de04940578bde855b1e7c011884b143e28ec1c582ad276e2952156c6610f3e1e9c5548a3b055a2b74374864d2582150453642ad8f3e0754260834f15721e9c5548a1f0b6628ec38c87f30cc2008c156839d113a460c6c38849015e4574563489d957216cc36789ff12f226fc5368e0105860c9c06e86691c6a0bf4328865311524ab423b859283ab1e9c5548a3b0d9e1c643f9866113fe26fc44e94e1124a0e749f78d410be217bc0ea8a1f0cd238d4328801d0cd907563cf866110a222741c590cf03a924961c588510f3e2504925489d909a5b2c563487183724a023d3c5cb10e229545fe90eb0dca3ba4011883d22522b4c575936500a62bc438c87a7158d21c677482cd21d61b940119129107a459457847a78bce5332080c02d21d61b8c36e838b002653a418b87a71baa172c44e880702022a2c5138a4103be0af4a2047a7806e4d7c92994a501621e9c0b283732b7220f4546977729f11e9e0588165112e56e45458d19144d104e035851d2b190ab65fe85cb29c1082e2268e8e81b7036c06b8b3c80472bac011887115e25b341568a9704161aa449288410daa1b8c51d92d115520aa40318a1f0f4e104c1c5492595ca2b4caf38aeb126a295457287070dba249249acae51fca2aa436e94df2a951e9e1a28d4303a635a2209ca5501ea3792105d6cd10820e2c1568b7d15722a5c4189547143e082caa492c11bca2952105c38b0586082c07a42ad95ca2bac1568ee316fa2ae4b9b8ad30e0e104c49a42ad8d520ab45728ad30c9e2bac3838a3b2dd6570c2e58bfd14a90ab601b97370daa2ae44b98adc804700dc5728aeb07721c243d384c10046218c15689430d521b543718add1476253c5544973a1424244a89494f8caa389c8498ab9212229b24a1cb7d1dc64e545bf8a54855b13045728aeb0e122b4c15695e50827193c2e58a3b125e1b0c5d942ad8982104cb66803715ca2bac4a18add055a0d241a79512855b13041b884132d9a25cc2e58aeb15ca250c56e8851006e2674024894f055a10cc5fe8a552a260dfc1f2838a855b172c5758ae50982250c56e86a915a621441dc82ad13d642848b249eb9bfa)))) (q (q (ReplayFast.packedGroup 6 0x35e44eb833b1ad20bd41b8841a9ad3226c6b489fa9af30d3417947b5838217342ac84710c9227d4b9d46578cae0ca419d833f139e275c4e187878b5a16dc4ef90bd13b5195e409804f00e60144038804d00de195c3c385b713b61ed44fd8d7913a256626bcc78b0dae0324bac8e0c8f6b16dc4ed87870b5a277c2d481f30fd61ed4462886b13c6179c6bb8fc522fa2e9c4f94d778fd60d5a3dac8130f151e1e2d689df0b521e1c4fd888d1132226c4ff89f313ae358430d8c3b253a167a3c3c8131ad2275c1d5878705dd195e32b87b513f60bd41d589d71ad32254602c83b13fd1ed6409889b13ae0bcc3c3c34d0f15195e40980910cae1aa436686c70da227cc4f389db0f1641ec33f881b069a0d0c39c940313ae273c4fd8eb713a5195e73a84ef93f60bd41b883ab0836275a1abc28510b907ce41e89fb06ae07cc27786570f0e2dfc4fb87eb267227dc6bc85a913ee1e2c2d689df091a3014435965924ee16923c3c65703e60d5c3c38b7f13ed1e1e32b8357107a07cc27789fb0d9a1b1c36889f313ce276c395881b21665ac498d89df20ae270a32bc357107a07cc27789fb13ae195c4fb87eb06762e9c4f993eb0da2276c859806513bd195e4eb83570cae0c5c19c88350b9e270a32bc1f313ae0d5c41e84ef13f6106c1bc884b13a513be4fd84ef13ae195c44d808913ed13be5bf89f7111a35a20f9c83d13f60244039807100de01440268093009e13bc4f981f32b321c6436187b5111e35a20f9c4ef13e620f44fd89cb0fee07cc6bb89f683e713bc4f981f3107a27ec1ab8091012635ec33f87510f0e1c146c889fe9af713bc4f981f3139620f44fd83570122024c33f87051086212c4ff89d3111e480c40487b513be1b3c7ef89da89df07cc4e5807300e201bc028804d009e3cfcacc8357045207dc780422983be02440468229045a0cb419a83330d92275c4fb89c32af2276a0fac6c7290907ce1ab807300e201bc028804d009e26e4277959903e607d40e5806b04e635ec4f987752e3e1a926bdc83d13f60d5c04880930e321b0c6bd86a089e71cac2798fd689df26e44e5835709de36047eb89f29b03272c4dc84ef107a27ec1ab8091012636044fb887f09521c1435087510f0e008c6c8c88f0f6113be0e9867b107a27ec1ab84f313e636044fb84ef10962d744e94d818fee35de19a850d91322e9a279c77510921c0c28684f31e6d13be18b883089cb272c19a903686af20f44fd8d77062e013c028806f00e201cc02684e52b321aa46c089f706760cfc194833513ae270c4e789cb108627fc44696331cd207043f983570e0a1c644f986db287e26d404a91c7001e3a8c277951a86af210c4ff888d0d5221742f389e306ae368c4ef4d81809e0144037807100e6013427295990d52024404986d9002627cc0118719111e1ed26bbc04f00a201bc0388073009a1394acc86a90122024c6bb89f70db227cc6c085a91b2220f44fd871917fa004c9b287b49b23139435496569b031aa4048808d1d8e35dc4fb86dd0db227cc027805100de01c4039804d09ca56643548f6113b6024404680931ebe12ac333846f0d4e35ee3a887ae9aef013c028806f00e201cc02684e52b321fb435495531aee27cc36d8d798b6e276a6bbc7ed1bea35a642189fe89cb1b5c36a89f70d5213944e583352aaa276c2db89f689cb1b544fb86d713b61aa427285b71ad1139636a89f7067e13944e14d69a63a27da272cd690daa27dc18b833b0652275c4e794291cd235dc34c820f042213bc00782f305e207b41ca88e9049213943814d778d4e49dc18844ef8d32083c10880c5001e13bc381884b1ef623cc03593229ad311bc36b89db0daa27dc35485b7011a024c2554d598c16181c5554d4d958a056c55b4d45837218f48804d19869a3f3a68ac8a7143d33ee2df88c48e1f16f43874cef8b864e32664c12f0266173404a4cc58072003a655c7d52e75006e61d8783225a06e400d4ca3911633fc2ab95d298db179c55d4c5b8106358485f83ff0075310e2e191748c6b1e14b9d8783001e19fc31a8682967b26dc4b88b3c98672b0c44d8a88966f1f243e586a10d3e155c2af95eb166e084a616cae111362a3a613cd61210518d60dc9691108a1efc3de86351add09461a383f11876222c3c18250984757cc8b3431d859a3ae4511831d140530565448fa514bd302e44794909813074c7774bf590de201c6c4935f15923e94546491192224b625f9c88f17d7004c4ff4bdf93b6277c2d8867f16eb1aa4aaa4aef9c0205924fac2b103823f3c21c805b1261046e03580670bf90416082802329822bc456e8aef14761aec9c389f52dea39d471f8f8703820e5454182c302361934569881b1691046e51d820100462bbc35d82ff0d22554c06985890b522ae408d813293eb041401194c115ba27d455c85c305e2046e0bc80c500da146428a8b7515521214266811b0b452dd60118aef16ee28ea4fac02315de228651d86bb24d1041618b8a3b00462bbc19a8a55065229b419f8a1f087e2ae419d8a9713ea23a4287817b0bc6041221fcd491e823c32082c02315de29b450f8bdf03822b1c2b28395150623a427e837115ba28ec35d938717e60bcc0f8843f15ca39a485b8da31f0e26d41248104887f198401194c115e22bbc51d88611f0e19545638565143e1aec4ff88a10af2) (ReplayFast.packedGroup 6 0x16a487285c913860ccc6db41f383e6275c0378071009e01cc026805100963c7c04782171396086c11089db0d7a439479589c3017a3102114c06f00e2013c039804d00a2012c78f8091011a0c6ca46422180de01c40278073009a01440258f1f0dca55e46dd8b87138611a44ef92cb0832273a10dc9cb00de01c40278073009a01440258f1f0b522e0c4e7831b101e080410d95791b76270c61789de843701bc038804f00e60134028804b1e3e16a45c189cf0402272c18d8091011a276c35e8230842f07cc4eb82170b522ff210bc1f313ae086c6cb821684371b94497421780de01c40278073009a01440258f1f2b321ac40f989d713b6428486d41f3809618b419689cb042e014c4f191130642273c19c89c3062e18b40258371081a0de42c689d303e60fec4ff8bcf13be10fc0e58d48842f0cb44e5862d0096106c797837106f20f044e981f3139e0f3c5f541f38b1a085c7e38bc50396085485d94a105220dbc426816b02a9012e027807300a201c4026806f03e622fc10d81d300965664327822113ee08a44f9870712f908a6027805100de01c4039804d0096566411089f70d8e139411489fb009e0144037807100e601340259599044227dc363821b03a608b47b08d6913ae0cfc25989c2845b013c028806f00e201cc02695990d8e1fb49f5832906760cfc4e789d713861e1c99c4229809e0144037807100e601340259599044227dc363821b03a607cc66b88be8443013c028806f00e201cc026804b2b32086c0e982211ec21b0c36489f32df2276a110c04f00e60144038804d00de07cc45f804b2b32024404982210d521b644f983b90e0e1eba110c04f00a201bc0388073009a012cacc822d0d8608844f982290112272a116c21b03a60244046822d03ee0c5c41a85a90096023404986a3198211bc25589db1aaa270c19983270672272c4e7893513ad012e10d81d30096276c27789f70f6a27cc36787b11ec11ed627789f70daa036462a89fb13961ec43da921316fa275c4e189df071253223d8c31700f513be65187b109de27ca6c8c1d31ec1328e02589db0da2328c01b93ea9947328c4ff821b062e0cd4194833b067e272c4e789d7138607b40f58c1724b239a498d9433001e138423184910895328e02589db0da2013c039805100e2013403781f3117e13bc4f98755207513be02589db0da2086c0e98f610da6086c19a832906760cfc4e589cf13ae270c0f68e69263645f4258cc610e761f22025c4b1043613bcb7c86d70d463a9c3a8917d0f02072c3be89ff1e0e3c0c4ef89f71036012c44a8d9113ae27ec0dc83ef13cf2f5448ad47103dd012e01f89e70c06278c42689d3168e33a41e0804b13ae24544e549e7807e21da277c1d309de3ba44fb44ef93e61b5c3668091011a1a8c0fb822c8963122c25889f31dd227dc10d81d30d9a13ba3d8c8991126143660289fa89df02440468f61045a0c5c194833b03ee273c4eb8ca7061912c625896f913ed12c6243821b10361b5c27789fb0e7219f495f84b10a1a54dc036450d80ce56340df89b1202913be24689df0436206c24386d70a1a272c0f681eb00da5d6c2778d9100c913be18b833b05e20ea44eb421b809e01cc0288071009a01bc0f988bf09de272c10d89f70f6227ec4898ca313cd1436027807300a201c4026806f03e622fc48989e7066a1fc428689f31b562ddc4ed4ca3843627dc27789cb066a1fc43d889fb0a1a27cc369868119461b444ed8dab8da6364446f80651386277c6cdc86b22fa3f126c8c55f111a226c4ff89d70efa35846c0cc4d1869328e226821b13ee13bc4e583350fe21ec44fd850d13e60244046823103ee328c4ed89fd131a27fa651c08d012616dc25647b189de272c10d89f70f6227cc19a804f00e60144038804d00de3f54acc81df0d8e3d823d8c7f1066a2e9c4498c048437013c039805100e2013403781f3117e086c4fd80d913e61ec438287071ffe279a3d8c1f3043627ec06c83b913e60244049912913b61b3c3d7421b89de272c027807300a201c4026806f03e622fc10d8d81065a275c651809101261ed44f983b90f61360618d8333139e018c4e14ca397e627cc651831718f9328e5f989f30f6b1b64046808f1dc65be44e189db017a16e408b432d87120cb420d862d91222faa10dc07300e201bc028804d0e0a3ffc10d44ef89de27dc316808913e62fcc4fd96b713ae195e44b8bea8c5b13bc4fb81f30c5a02244f9462d809e01cc0288071009a01bc45f879f0772024404987b120761c1438386a90cfe279a277c04f00e60144038804d00de07cc45f865709de02bc6c089fb0c5a566414286c70c9e328c6b4888d1132275c4ff89f31b22270c1a691d70f6a2db44ed4d91811a023c19f81169947013c028806f00e201cc026862d2b3236044fd87eb0cae3aca316cd8113f6195c651862d2d3a41ea651cd69111a22644eb89ff13e61df4369895f1ac21a7c340940f1946111495f8c4d2e75360627780af0cae02340478d791b0235a44eb83ab05de0d3408b89c29b0335e432b8b049af71fb47594d79862e0cec17783ab13ad13be6bc89c3067e35ec2778d7b1af2270c19f8657276535ee6b489d71af6435c4fd4d7b9ad2275c6bc89c3067e195c027807300a201c4026806f111a22644ff89f31ac245f49ef94071c5e1b4c5c795989af3)) (q (ReplayFast.packedGroup 6 0x86601889ab030a26fc01b802f136e37d45bb955327d626cc4cd85a90b76225424686db1306265c0e0855f1c9a26844359707202a5ba46274185805e26dc4c38331131e0ca410c8185133e00c425d89aa866306144cf803113560cc425d899a866306144cf89870662262c255802f136e1e1c19d83f1132d12ee30d900c895700bc5bb89b68663261c0c2899f005e26dc01f803113560cd4608905d201a08665bb899a830b00bc4db803f030900d60f987d6805f00c44d5802f2252266a017c02f133e004c4df88090dc900be01889ab005e00d410c89a71eba266c2558983130e1b2419844ab806226ac7ae899b0432269c73c8d0b131e262c4c3831b0d92351a198c5b91f0908660189751135500c63d98037136e00c44df8843135e19544c3803f0d760862019c627260100c63d38031131e0cc43da803f006600bc01a89910ce61a4c4d789a70ea21cac3e7829f130e0ca411843318a86157c4cd86b9005e00d42db84aa806300c44cf88bf09760cc44c380952d1a0cec62e89968f6318649284331897600c44cf88bf0b8e0cc4b468986897722fc25d8031133e03cc3a58935001e06dc30e87ff0f62261a49ac8bf0062267c2d484bb066203cc3a587b527d6224c44a89b3132e329c158964a897716dc4cd4331862e00c44cf80f30e960cc40db861d026e192425d85a4866300c44cf800f06621eac75f929b0516592a198cca71806265c6a48330925f1874ab748bf9306261c19f85bb2d19207e2d48e128f0f0cfc19487868f631ec44d947a7936600fc3d347b58d76261a3d9c013137e201c3d989a7006600d433986b1130d1ece3d989870062267c3d88dc113651ec64038033006a1ec23d9c013137d1ec63ad95428f0f260c3d5898e8513104488b8eef10960a22018c787134615ac4068031006a1ec44db85950c06004c01147878f0e26dc3d8c80d030b16142d6818486630cc44c547a7806600d435994fa8f0f1a1c02946e58b0a16ac0c246c38db6313232bc5ad14b918b62d48baf2c59176e2d691a48a1b1aa433e8af489df2b0406c8ac289cb0f3cb3995f488d3223c492441ba2ae2ada114c22914d51066700832c881b0d94919899518d90d96af7885c865b25043d342a38d0211145a642299a822982110c7f30bde3b0a10dc037161502462468364811f00fc3a88bfb225902362db882480e706dc325407181a6176a037c88d104901464498b0a8097012c4e3404f8a3a4702026c7431625012e04789f70436277c2d6821b13be023c4fb8091067e270c19d89d7062e023401f806f00e2013c039804d00a2012c78f81c1044222fc49b89db0b9a08a4449888d13e627ec116c671202908a60378071009e01cc026805100963c7c04789f70d762bca110c08f13ee01bc038804f00e60134028804b1e3e1aec110883d279627ea110c08f13ee0234446883d13f5086e04789f701220cfc4e18329139e0cd44e58317011a01bc038804f00e60134028804b1e3e1aec6a4843f039635e44fd87eb111a4ce404789f701220cfc4e1833b13ae0ca44e783350f0e272a048c08d00de01c40278073009a01440258f1f011e27dc35d821b012226344fd421b811a01bc038804f00e60134028804b1e3e023c4fb86bb13e6224c7cf4091811a023c4fb803f00de01c40278073009a01440258f1f108220f44e988bf0eca02444eb889519d10246046804f00e60144038804d00de02444e5883d117e023c4fb804b1e3e39244e786bb1b22024e1d593208123023c4fb87f1059a02340378071009e01cc026805100963c7c35d93eb112a275c41e88bf1c92273c7b0965703a61ce433f86e113b602545ef870f18ba270a046c50d00de01c40278073009a01440258f1f011e27dc35d87eb011a272c19a95530452270c04789f7011a272c10d889b13ae01bc038804f00e60134028804b1e3e1aec0488347044102462d4808f13ee086c44d89d70382024c4f989ff0faa5cec4d091c713b602542ab85b1026e5c4c07889de811b023c4fb821b1136275c04989f313fe01bc038804f00e60134028804b1e3e1aec048808d03e6273c194948c845316ec4fb41f3868207cc40f421b811e27dc3f5809313e627fc0378071009e01cc026805100963c7c35d93eb062e0ca419d833f139e275c4e181f384a23f44b9d4093980a27ec4ff809313ae1e7c04789f703e60ca419f89cf0fae270a0f9c08f13ee22643f5806f00e2013c039804d00a2012c5858f1e8127023c4fb8c0513f622643f5806f00e2013c039804d00a2012c78f833b1615023e5f581f313f603644f9821b0126023c4ff409383e620ec4fd408f83e627ec049806f00e2013c039804d00a2012c78f80d913e61adc114822d011e272a116c06f00e2013c039804d00a2012c78f88070126276c0f989fb107a428445f893713bd08a65c189cf04522ff44e54229809601bc038804f00e601340288f1f03e627ec06c89f30d6e08a210dc9d70cae086a110c229139d086e0378071009e01cc026805100963c7c0f989fb01b240644f940938b963ba400989ff03e627ec025806f00e2013c039804d00a23c7cacc864d01b227cc3ad86b70122024c3d9889713ae20f445f8bfd0e0e570c4e541f383e627cc5f9806f00e2013c039804d00a2012c78f86b70122024c00989ff0eb61eca10bc0bd0545023e025808d011e) (q (ReplayFast.packedGroup 6 0x22f24d9c04b1e311d763ae838a935f28c45178e0b146926ae58f838a934f1af458a46158c2a29124d1ca491516456456848bb949628c445d8ada933f589478e8a2e9337335c4cbcad12c9a5c0c3374195832a21724a0ca3712822b3a4cac7851de9263e3e789310569262e36d8700930f0cec5c749838b9a591a4a0cae127422b6249ec31121ce0c3249bca6d15a624d67328a3a925f2d9c7e3806321cd23167548a7e8ce74ec453f45c79d6a1d7a0c2d3670253423ca5041058c36167a02ac055020a171c09480371026231433994110e0101561a68105045a06140e085c7102624bc42286111f0e01542cf492f820a0d34497822d8382171c1169014925f204c0828673006e04a449793eb11d207042e3834d0d524864a78868d08c25674b9e492f9026041433981c1006e04a41a6855927d6486423285c70d524864a7884cb090a1a32339c1850382171c1a68673023608b47c3973d16d6156447448238d762b5a0f8cc4b03e1208691f806c80ab041401b85c702520d34409848d090a5974346805529e11a360628c9302650f3664985a0820b06140948105079a0d343468530879b0d34094810510462114b6d8037007e070434688212aa61aa414983cd28be22fe3599694879b53c41e680d5018a11bc6ce8cc8904700dc346875f104346bc44c87b58b5a2aca3afc8132aa624f451a8b8f159914b62f38ac0852728ac3668ab2820b061409488130f6a0614410855908e2143c28e85e30b9a0704953864900d61d7c1498129069a24bc427881b020a1aa449a8703104622fc1794105869a14b401b85e3030a17340e087c909961dd42238e9f243204cc00c80af020a4fac44690c3156d24d63bc87bf034a10e2497c34d0a5a061441085590382173432484710a3a178c0948395086a0fa4007853f0f921aa417888bf815e00dc8618ab916b62ada410c5cd0ebe07040948821202a046c98d482190261ed67c385308f675b2c556475f90261d7c4d0883f1f0e1d7c4d081290a611d7e149834d102617fc3098617001e14b43af96bf107a2bc4a908e8d109a2a023afc34d0c26185c007852d0252204c42895210a6300dc0328a2b174e2aca296c5cd0382157c4fa9014852704a41a6818514d61fac29693eb14461aa436382928a5b1ecc53541858b9a0612149c6cd14c20cc4533412982520ca42e6818514d614b4536834d0f66070401f875f0bfe0a4c53390150a622f3421a45318bc61fac644429382521b343cf875f0bfe0ca42968a6d069a17340c28a6b0f66070401f829311d20e541d385590c96147428788770ea21d6c3aa8a6314ca2bcc38186571ef612343534293895623f4b9e84350526069474585310c26046c325475f8b9a07041a6864913421564474875e8a5b04a419485cd030a29ac0e0834d108a1a343da91c70a5a19123dac34d0f661fac0e0973b07e610d41b888e90ab242a4238468d83821a323d9c1c1111a22645368a670d1b32ac4d046658ab211c2255c43b04de5cf2094c34d025216a42d68a2b0382061451c84ab202a28d43328a3b0d1a23143088a310c86382c2ac8a2f11d252ca346c1290b52031c0e084ab202a061451c8037069a49b434686430ab223a43d994b3145d1ece51c949f10b91a3601f80c7025216a40e084ab202a28d42d68a2b0cca28ec2ff8d11018e288c4258e8d144919ce0e0834d0c8a24bc23886190ab2003c4748cb88ccb186c32244ab825216a40c281c10b5a28ac1a6822d095628ec4228b6b0a5b046c2ac88e92e7912ae1a681290b5216b4515822d146a061451c84ab118a17cc2968a3111d2382c51781ed05dd12ae09485a9018e061451c834d0b5a28ac11685e3006e28b408d96e310ba527c51782ef05e24c6c0f585190a1e4df4062422d8abe471c4fa82198c323a920c2c1c1069a08b43cc4129818e061409487b3043228e4579834d05de079c8fc806d186e02bc51786bf146a1cfc41f84aa843304a40638af3145e1afc51a8673006e217451780370d1a199410c8d8b0af11ece09480c7030a0d3417781f104d63462255d573145a00dc8ae857d1472178c5894129818e06141a682ef05e207ac0f680c52636206c51a803715e62c843548a3118c25b740948df8879b1b5c1e64185830a23a41d58a3906e2204c232803710be218438285e324da5b544f581c10ab21734410864309961844b274185875628e44748371030a28cc2558af28ce7178c2adc1c1273912ae51786a90d7e486451a87750ab61cbc3e44219945e1afc90c90b3146906166568a2e80631b2c6fa402f930e06144df802f136e00c44d582190d521b4436386cd1336269c4d984ab0ce6265c44a87b300ca366c4cf47b3805e26dc0c289bf0ce6265c44a88a713051e9e24685bf09a519ce10c86a9005e26dc368899b0d8e269c36689b3095606144df80370ce6260c2dd881b104a22344dd873912c6157c43687d30f0f0acc4d846e5911a5a4a339c03113560864354802f136e1b444cd86c7134e1b344d98331131612ac01f8c110aab39a425dd17d247512ae01789b7067e0cd419d89831316265c198c81b26164c6a10cc185137e00dc01789b70432267cb3e85ad2aa6224c4468895067e0cd44d989bb132e260c259898a843300bc4db803113560864194833f066a0cec4c789831316265c07985551a92021c24a820f1969) (ReplayFast.packedGroup 6 0x28b44098a8919ca297c1db84ef112e2e421dbca2d1512339452f83210bbe0e2c161802326b60dc456283b71122345c56080891b962af2672c37119ca1f662ef802326b62a24516881309de018c15488970fb22842672c5df06e20f141db834519ca564c1388d8713c22ffc2e0892e99cb2a240118ac51122177c9ad8a2d182a2b0468b833919174c245084c15868a022490249d583be1fcc15d831b05b921c63e785570aba21c400745df909621041e2970d13aa291c2ef8a89178a43fa2efc9d5148e0f1455d8abf10825c345628023145a22442ef8abd01122b041dc8e0893ab21041e28abf158a28b455d89d515822deca954ba5945a0f1455d96f90db22a6c77191ee96f728b41e28abb0d921ac454d96f9157927561e28abb201228b248bc83d122e291a2efca2d078a2aec3b285df13aa297a3b0c761136d23be51683c516f522a67f28a9a8fef45640114733901636e22e4c0d32a090f1640988ef1512004c01183c510160f3c3fb8abd0b921ccc27745c98fee2af42e48a11078a22a45608a2d174a2aacb07802d15352e964548dc1158122a6009802311de2a2456288910fee2af4a4183c48fef172450883c50026008c4778a890daa2e042d49751155644a454d88a9158a2d4c04487f7158122a61e288ef1512004c01183cf1016204c277883d1f751fde4998a2c8b9323bc3fb85c915791fde51688ef1512004c01183c5079e202c1008db9148e2e9436f94ef15810f1652f8013078a2b1406c881309de008c4778a89107a0ee43fb8345108201ec1c588a915791fde52383c5158a004c01188ef1512204c2778897145a1fdc5a1cfd907151fde1e2884115890f1652f8a2d0026008c4778a8910a222445a18ac1182a17045c08bff157a1fdc40383c51aaa028260aca5f16863ba44778c15068a01ec9848d4303a65cc260aca5f00262d0c555802310122b044778a891122214452387f7014248a46aa4b438026008c4778a8911221b7c76492c11422291c5be8aab175a4e141c5801300462aac4048a4711de2a24448895d168602646aa863317d630546ac88c8982b20244488beb13a621da2e4cb810b923d32477c01310263ba44778c8b157923be54d8ac3004623bc8678c1521420d3c80d8a110b721a1cb6d8aab08f64104a768a5e982b2a6c5618a2d0d7a1a1c01b802311de102c5088d69155611ecb078a5f182a0d24560875b19ca360c9134ce59582008c0508ce5107a3b826b4cac3006e008c4778d69004628b48488b7d14be1b7c56080a124c640847704d6995862a6c51686bd0046424452f8201197635564258abe99172b0c36a807b17022dfc5c3831706a616a45238a110daa28b48948b7d15363e34b858c8a91df201c4058abd2092297a102c8cd11de08126a3d6ed0cfd34963ad86b52e71348e36984f29a230f64685c3271b95335e7bd87030d32442a660c96310d932e639f886c996308e411b89fa995b0f648df49c183fa2702651d49b1439324e069811299131d444d34c6d819e42da62ac0870f065d82625c3b910f11fde56287f7148d310604380832c1530de51787fb144130be51589cd1561301650686c125b1248e54c86bd155d242e18480ac8f5b019caca826b12bd175eb7893228a4b0ff449144ff8d7628a226fcc2922fa46ac007427b9aba292a12ac51b0cf64c8a001c6b30006059e3ad88070a4a21da001c80719a61acc13d87ad031e22d448589b70fd61d6c6c995cb10be21740b3825509fe175c455800309bd1eb63ad90ae84f71d6c3d6827b197525e62cf8495240125a61dc8c0492cb25e44b2876512d1304690c88f6980b4fb45704bf3900e45cc1884beb8e2e1c5445e4bdf9d7a28dca2d8a68962f07ac7c749c1915a233225fd6db006e2c5c5558a99148a283c2f38d22824b2af455792b919be2854771835315b600dc09285ab153e3b948908bde824b2abc95c8cdf142a3b8c1a992b915b62af4b6d803722ba15e4057844d024a12fc04a918d13822f7e49292b104b32edc564422f84020104193822f0462387412c89f2979b2abc55990ed156d2f161a7912100e92ebe45288bc84bf2b3406c8ad083c711645ab866904be078a5a9c891079e45245a94b3d919222f24d1cc6d134522ee45d8ac881172adc0458a44964754345e78abc962f180c9118a9b1be62842393ca35111e28e2025c04b1679036e0258726805f00bc02580da962300bc02590f693ff012c0178b168d5700bc02586aa8a0f00bc025850693f7012c0178d248a57012c017852a855700bc15543e3805e012c1f1468b805e012c345437580960dd238dc04b0e3527de025802f2239050e025802f028527ce017804b196127ae017804b20c1078e02581e293c7012c80249df80965a8a071c04b01c5001e01780068ff300bc3fc49db809600bc591439380960e4a307c04b005e183a48fc04b005e247a4ebc02f00963b424e9c02f009643122b7c02f0add0076017804b00390186017804b00c10036025802f0019273e025903e9397012c7d849c7805e3cb24e1c02f1f012386025802f11c126fe017804b1f7926ee025802f1db12356017804b11a922c601788b0915b00bc45648a5805e22924dbc02f00962c42466c02f00962332464c04b005e232245ac02f009622d2461c02f0096230a02cc04b00b1230602588c09157012c45548bd8096))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac2e88ec50087004c578841b156e12e454a801301422bc4404810f02962a044258042835706ac98482c6835706ac52982c70d262b44a2c871d1ed623fc1918aa700262bc455b841b101216ac4cc8ef315b611bcb8c471d8d262b445538a390d9206ac1638013064602842b29703006e25d4574892d1cf22adc2d590270cde430438e865311de15fa496c2c70d26568c0d542c780260c8c05085650d265c0c5538037143a16e4163900f14a50b1e0d58693125a022461f893303a60b1c8488ca2858f06ac4968693068a2a9c50e85b900260c8c05085652e0600dc163493383561a4c0098aa7064602841a28a1d0b721594b8180371e220bca496c013064602845788aa7143a16e456d81ab1cae24ca47fca3903562a9c3498ad10d9223fca2c892d1267599c55b492d8d2659340098323014215945538ad115e216ac03b8b6d15b602249a648ff8d262b4455386c915c600dc4cd43238d2606ac19180632b050c8e029808915d21a4cb81803715a228e4424900b15c50b1e8c181e39e22361a0d5c1e30b9e078c2d4801315e229ac50e85c1156e03744998a1d14d628e419381e30b822adc06e801315e221340d541e394720b1c0098af114d61a4c5538ad10d920c8c15d831b03be24b442681e3152a57d44cb8b9f097223fc7bc841a973f1b6478081f7173d265e01b8996973f0c6c15d8013173e2bc20f1ca6b03c60c8c18d8353012a2a9c349947515a124b619181e3071624b47628a94925b1a4c5d2471b989606ba191c1e3125a294a163c69303c65c0c49692ee83c729ac3499703154e00dc5688013143a16e46458a952bea0c8c38d8adb00a602842b281e3058e28e40208faf20aa06b480e801c83c71a4cb818aa70b7232740098053014215945688adb0d5e19341918af1006e25d46498cbf017617945cf8d0b0406078a64ec0bd19251c6e5358a1d19162a5400995f5154e2bc43499703006e2b444ba8c9d14a6022457484b92b9228e47d48ce501421c6c4258a808e3716e40208323035a202c4e18cfb129a1c6a67dc6071d19270e3b18c468e3715944db88c90e362db44e180b32ded3396009869301122124ae44c9d94d628743498ad122c628e2649c013006e014c5b880a099171a4c5688a3922c62ff45294baf95b6235c5d74c7b8362312e46188e697a314ec18881a5180524ce8ad80a08d272f440098af10d262adc4048c8b097224cc63d8849189531ee4998bd1191612e43498ab700264852499cbd119162ba47748aa70d262adc2d58c7b0daa2a5400995f51d9228e44998a1c991731ec90980891dd22a9c3498ab70b561b543bd84a9089a525a63dcadb17a21a4c55b801315e2014c0508c7b0b525d2457484b91ab931ee349801300a62bc47748adb275235325e8cbd100263ba45538adb0d2631ec578841b19392f463498ab71dd22f445534c7b8d262adc7748aa700a62f462d586d516fe3b8c51c8831170e294c50e83172b4e29aa349cdc12ea2004c7748aa715d22b6c35a93d9024228742e0869317fa2a5463d83451a86074c93546939dd2048450e8aa7147201042dc8a53066602f46498ee90b82048450e8aa70b72004c02980a10aca294c05e8bd10b4611bc51c8ee9154e2ba456d86b50026235c9ec81210d264dbc100841114d61a0c84881d319452f462268e76978b33ec029429185225a025d7c64d2125072e0e58214974b363c5684b91892257c25bdced70869275657f853092bb1cec8b8491780da23a40bc82f091df02dc05f8bae891f123c70848139f16052a0b4c13102d202b23ecc6bf27d5177e5618a891866163644a8ac510762b1a277c6db0efa1b0c76043b7806e0b8c5618af327d6368c2db832915362aac85e8a5e85c7004c050c3c501423eac5bd8ac08143177c1c58a2d078a2aec40980a109de2b141db8a8905c6454452342e381422b040448abd261200b454d82e30bbe0f1455d9119068a51ba1dbc813014213bc56082e3078a2aec1db8a4721422ff41a78089178a5b6c2d48abd15361934b7043b781422b041db8ba515790ede2ef838b102602842778ac506fe28b41e28abb03be2b0432689d514be0d248908b57153502861718023078a2aec3cf83b70142225c7708a89107a2afc327858d21422ff41a785a90b965b6cb708a9a8b1b20f44778abe876f177c1c580231012202c5558a5f0b820edc5238b91158a2e0c3ec837315110ede01188091556201c55e880b14be39e450882e3145a0f14850858d17a22a240e9967a814302841e28abb0e321c1c562883d157d02863cf85df004600dc0508c8b0bbe008c3cf80370142257448b83b692bb1e7c0118a2d078a2aeca678075151220f44e68abe922f041c48b43b7876e2aaa48bc5df00461e7c050838b145a17048508bff1512297c74082a923da3adc1dc883d15890ede1e28abb1536177c1c5895d13fe2b1441e90fe85c7177c1c583c5157625741db8917158a0b8c9848b7f214228443548bc515562a6c6728ac11dc21c644ff4ce5878a2aec1db82e3122e2f1454d90a115564c245088a2d0112372455e42e385c6291a3f9c3d91b950b8e48b8ac517222b042ef838b057a28b41e28abb03be1fcc1db837116ba0b8c18b8333015e448477b8a109723177c1c58023078a302c55d4917876e28b41e28abb102613bc1d58916876f0dc42ef838b0046) (ReplayFast.packedGroup 6 0xf14106883d16fa293436a915f14950836011889707160f2416340a18026008c1c580d9107a0ee41068bff068a1704050807b1bfa41c2050c83d107e2ffc2e08013014203641dc8023112e41c40a58c2f1d990836009883d01b20ee4011838b041a299451189cd14c241c40098e012ea24d7a106c013107a03641dc8023112e26aa080c0b10026035c0c0838b008603646c48a4f107a20fc56f80a102022df42e0883317fe0c5c5338a3504ea097c36a87da8203036441f80a10772362401183c9041902c60c0838b01ae010c08080d9049e02c41b982bd122102c6009802307160b3405880d9097220f41dc90711012120450744b9806e004c011889707160dcc15e80d916fa1b540b288072af5093e06b818100860404127838a88f300dc16696151729093e15e80b1123908ae4008a28841b46fc55941ab8b722dc20c0c8410085035e0218841008604040588013004603641c581ab107a0ee411584b901ae1704848883323120c5c1068a612c2a0f640c0420d8b8220cc18b838b045612e4848918916fa1aa40588013107a036436a935f041a299c5328a3d140e296c5118a63017a16e40208d2d1a6d08361dc801300460f642e080130046060617e80d31736168206bc043107e5b6c0218101071606ac11584b9002602c401180d7030229245098aad26c629820c0c0131c0220fc05080d9107a0ee401180b10286093c30191a9140e296c7f38a6282871b5410640d7808604041c581ab045612e4009883f107a02c406c8b8306922e1c2d486a901ae1b546fe8143153229145588ab3141e28ac5578041017a0ccc69b8479042e044c3b48f47030231ea0a1c6d51bfa02841dc80230c0622041e0974d061d035e01b8043020212e4009883f014220f401180b11d9a2924509825f153a258455688dd15960af405e8a2f06663d2406b82e11e8e4e3c32d814306031c2c18044b9802620fc05080b1004603645fe90a1069e16a4b6d84d9153a2ab425c80770126134456444d9869e2ff406c87990c7606fc5e08b12897316a40588013004629845098aad11ba2cca115c013107e028441e822b17fa2dfc850834f07565b6c25c90a116fe2ff41a786610162036404986e909a31e648c1863b2d062c4a25cc6a90b52198425c8a991ea65b8225cc0131c021aa42d4803701b20ee4011838b0162180ca568cc70c9e1c1c25c802508360f1a25cc6610cd222041ec947e84570e2c01b883d016203641158a1714320f1c60290248457036441e822b1546290caeb8aa08457004c41f80a1006e198406c883d004602c425c8b7d21221ba4b0a93330456458c6228b9489731984822880904560af4a818d668457198472a8a4c835720fc0588a0b150a004c01180d9014208ac41e81ab15165ddc2dc84b914b2584c36a8b7d20de2a1a25cc01300462ffc96085c11e4e01dc543445583da26c220dc6f90df6136c26c8239046e106c45585e92831106e4df88810c1226da180c5e508aa151c26c850a835720f40d58a8e845702c406c8a91150a20f45478fe501b20e2c52082bd14162a2c11580372eee02f42dc830110620c5c77e4301951e0ee45208a0b1522004c01186a91e4e34dc8008a2702ca195458a846f008256bc08985c11a4d08ae0098023100e26147938b7c835703645488fe5150902c606c85cf26120c644198353016206ac41f822b144e0c04520422b81b20c6405881ab2b6a173c419835300c60484aa393091082004c0508023112e38041c583a104560b1e5e78a4484571fec5ca40b18b9e20cc1a98063002603640908e0106324c240118841170220f41c5824f0162584c44b8fd902ca28a46928a308357173c419835300c6004c06c81211c020c649848023145e2a2c52488971686004c011883d109a2b2c46e8cd28203172c02181ab1706537c419912900a6004c0118841020106ae2e5882f0dc6004c894802301b206ac5fe883d058e08ac420838b07b251fc51e8a611112288a115c0d92252172c009882f0dc606ac5fe883d058e1aa40118ba301b244a42e58013105e1b8c419831703562ff441e82c707721aa4011841b146629945658a4d0402077c4448c470f5208aa20dc5cb03562ff441e841b0b9620bc3718a2f144230dc06c912900a6004c9af8daf2ae61e3a20dc0d92252172c41786e317fa20f4163841b24c6298220dc5cb17fa256c06c91290b9620bc3718bfd107a498c163cac91462583456b41ab802644a42e5882f0dc6008c06c8841107a0e2c1dc961303562b245188ad7139a2b520d5d61326be53949af9070808706ac0168013008606ac5e280a10aca00dc3498ad115e201d452982c714d6202c15d841b1a362b6a20dcf5d03550b1e02181ab1eba0be40d5801300ea294c3498ad115d23ea451c82c700862f1405084a1006e2bc49ec8adb11ae05943268b61190e21dc43c860907c6232470482a9121a42b2163c013008606ac2e28ae90d262b449b28f5d21424f6456d8a3928b2106c1008bb90f49010e0d5869315a2004c02180530dba172c163936516fe3b8c41c94592b210b1e021884d00262bc455b8809035600dc03a93fc8087010c0098ae903561a4c5688a391f520b1c2e58baf08372e0c5354323ae9a2fca163c1ab00260b1c50e8693156e10742d78af1083620242c7846f0092010c36e85cb1072134400c80d4858f)) (q (ReplayFast.packedGroup 6 0x4c011952710963a7218ec083010e017c984831d07260d14a9180ff17090e4e016805f261230e4044805305c6556c009805f011237f4029930905890d9646e952c858b0b8c2f38565005a004c01187f511f615f42bc8943078e198c22c8725016602ec3f48a5b058a27aa18ec05f0112014c17185e70aca4c24016801300461fd441792c10b520b1e163884b07162f0cbb842c78fea4d74b87934684b305e43254159836e03bc09b4143801e155c30c903c82031fd412c822b03be035c05e83330b02002c16d8de122460e3c4f540d783be1fd412c8a0d078e1b24682858116ae430439287230ca623ba031ca1316e602f4b84405f80c6017c06b82e30bce1fd41ab8ca90a81018e02f82e30bce159403180d7005a1fd4092405f8202017c06b87f500a6213436c838b170e21241428c948203017c06b801300462144080884d071623ac596884910a5040617185e700c6017c06b802d0286577c0808d411706284c66f8c528287179c5248d41149d04063fa8851081a577a031c06300bf017c867810101ae00b400980230fea58540a192030716213417185e710960d5a0a1ca05005a290c5278a490e32251461f88510026008c6a085e705c621341c58b2d13fe4112080c0d700be102c016810102860d7c17185e70aca1e7c00980230fea556c889826102b20b1c4a28a491486281439185b928320e4a163c7f506ae1bc4b0a8097058e34a499942c792c22dcc06d827b8a1215e20acc10105c6556c88982610e0a035c2f387f506ae00b40ac95b10c9a19644b08a9d13e6284a0accb630db21dd42e08b3682870b8c2f38565005a1fd41c58ca9024b29245218d211409040606b80130046014c4268b6318fa0e2c2e0831710920a148c4896b2d8628143128a4480eb1b645b185c1109231f434f86a1166e413403a80190892084c0418c4d1a7a57a431c85e080eb17042cb84972192301cae28429085e2e5c323405f8026008c092805f02b2170403a82e300a60d5463e405f824a1e7c02f80d710a2004c01187f52426014c9af88bb13460b8c2f3810110c1049606b805f10a2004cbbc8023024a21341c581431016480a0a1ca610e322762092c8510fea103202fc0d714922144009805f2ef21c643fa958b109a32541c5405f8026008c51e880b1482049402f921314962884a498dd30a810496092802d0026008c0a18121054e10620a1c12501ae0a1401688510026008c90980531b5e4d7461e8b6d1345049606b802d0026008c736807505c6014c426838b023e0d5423c883081af00b409285c12e92048416380d704be0d547f040d7805a04942e080130046214406b82e3058e5d24090875d109654942ff85a101a646b423786070c12545c9af85e70aca1fd412c88830bce1fd4889885d2316098418e8097057615b44db88c911562fac38f8ade824b0b1c06b82e30aca00b4009802302860494ba485a90b9e09ec18dc603295109ee09297490b9e00b416381430026008c5228a5d14562abc50782bb0402248cab18c092a99049601682c701ae050c13d82c701ae00b40a1812484f70b8c2f3802d10a2004c0118615219e29745578e0110a212fc5e64125824a0c64710412585c6004c011827b1aba004c0118851024a2c8a163c0d705c6004c011831b0daa1b7c1e282c710262912163c01306361b541e286df01ae0b8c01182c725b211a42e78b83214e0d92234ca0f1aba2852163c2e30bce15943fa8107017a0b1c3e18b82878b0c6c36f80d705c600b442890910242400423490a71d12212c1e2446986361b7c84886d501ae0b8c2f38013004629045258f8b100e11a4674854086372df418d44698fea462a1e2ca9123ea2a3a18dcb871d920c6a1b2ca871aba2a3218dc0d705c6179c2b2802d0026008c3fa82c71486291450285b90c06576c42e844d0e0a21fc8cd42c785c6179c85391ba81af00b4009802300a6213436a838b01ae097c1638ec906361dec10784a92c1211342228edb0ea232446748a0b20462a1a18dd75100a50b1e01680530daa2df40a1425f8daa2df45c3814281af014c36a801301ae2df470040d78026008c40487e100a61b544268ec9170e53745be8a45141e3fa4515402d9dd200b203ac5d500ea29045228a0516a628f203ac0752212282a03ac5e7214e337c543402d805a035c1c588510026008c03a825f178a0b8c18d82bd06fe3ecc447872706323fa450c42aba9ba444a12fc851002601d406b838b00461fd418d825f111e1c9c98392d884bf0e2c01188eb15dd035e009802310a2213412f802d00ea0aac06b831b127211a4163431b802644a48d942c780260b8c01189252d96250a06bc2ab10a2004c12f802d109a0b8c0118ee306321b7444784bd1aba035a155c0130046214401692a900ea213417185e7058e293c1558a90858f1fd42f383648557004c3fb425f9b76214412f884d05c6179c2e5801300461fd44258285225246cc1638b8318e24bfc15542c790a246cc14292a916323c22155c31914322b348b18a3484bf004c6dd807484b300940108580849f1254106cecb0b4d060607d82150b4e006424c410187120e3c52c8a2705760c6c0ef82aa81af1fd412c40b1870626ea050ca130c9a3a5a021c04301ae06040588101014208345248013004628844e6883d1499083605080130046225c1c583c9107e) (q (ReplayFast.packedGroup 6 0xb8a02fc01300460044447802d00be212417180b301ce4c240908c39024a365c55195111cae465a092c02d0022039c98481211872017c33080130046223c44880b317ea21241718851150a5bec546860319c50486073805f0022004c01185c121425d2495440e7805a017c42482e30026008c008888f01ce1b7c527831919a22862073c05f0166104442482e30bce1fd4417867d0b521704bb540b3805a017c42482e30bce004c011801111221b545c085cf0b8201ec12f942a80f700440098023011223c202fc01300460044447802d0fea017c03d8bfd214216a4059808915462b344248459045102ce03d90a117fa0d3c984802d0fea014c17196db0bce02cc54e8a131592314c8208cf914c202bc9de8c7f127902ce02982e300f64284b6d8013005a2ff42d49309004602c44aa8a0d153e28a462886030bce1fd44288f432e1215e405780b3017627ac0e293bd295102c602982e30bce42845fe85a90fea5c3a03dc0112612004c0118891005a21449548a85151608bc044845900a65ddc9198dce80bf004c01180111122223c0168b1b00be30f403d85cf0136433c5428a8b144e304c546409b9d8a290203dc7f50026008c0168011111e2c6c02f805305c6179c2b281250026008c01688510fea00444478b1b00be014c17185652b62179c031807b141a28a419981df0136330a03dc45900f63634501409b857a150203dc45900a60b8c2b28d1e80bf017c63e4075a0665a1202fc01300460044447885100be0d4c1a48075149e28645668a6722c61c9a03ac05f06a600b4009802310a21dd436c869f08de01d41718b7d208a30e40ad40758eea0d24426807480bf004c0118011112200b49548a851516289c02f834b26e9017e90983548023017c008834f013601ec02982e30bce004c01190a101ce37f43fa91132ab60dc413082ef03da23f40df806d09fa04845598aaf12b231bc3ad8c31156221e4058854082430dc402f801121420d3c04d807b00a65b6c1718013005a53d461c80230c0645740ea94a88137017c00890a129ea039c009802301362ab47668a130242014c426884907160a9c51792e314c23944998412180be428455694f501ce2b3401688510026008c3fa82e31aba2b241718aad0ac630e4b848943015e460c9de409b80be004401690a129ea039c04d82e32db6179c61c87f52ab61c6466d8aa281370044424805f16fe1aa41a7802d0fea0a14ae781d32b8e0bba008c0e7005a076c04d85c102420774171884d17f20e2c61f8849047e0a1406980e700be00b400980232b9e074c89d8317068a3b7c008423f850a1fd45459153159907762f380e703b61fd41ab884b2565026e0ed80e701362acc5438aad047e1c64aad82e28137076c073802d0fea026c18c8acd154630e422c81dd045314b493841dd81ce026c548801300462024426838b10920f240ee409b80be026c1a281db01ce00b4009802304520f0418780d305120b8c426823f28ce21249108c3f151e1c64aea4289805a1fd414485ab176e2a72144c01322b6008a11fc1db0fea21341c58849050a454a114c013004620245e782e310920776073801300460a9c43c409b83b6017c01680130046380411f82290b9e0d4441a86a9051221341c583a1058a026c530894914b6288c38c81dc8137004c426838b07420b14700802d0046026c38c83b3150a254451381dd88b235045eb90390be217bc43d866d0c1a077459e42c5950e29745158379213d027e04f82fc85130b8c2f38013004635041b24229847e004c70081db10a2008c14482e30bce1e8c114860309ca21ea144c84d071608fc0ed828914c20ecc52c4289847e0a2450581db151600b454286c10e322a1c4a8884d13fe0e2a144c84d07160b0c00983a1047e34047418bba847f004c07383190e59076e02f930905121aa436a805305c6076c1a28bff2036170485d90b723b65284416422f941616e454241db80a60b8c01680e70026008c0ed8a2714162a1452c8a8d12a23d6c11741db8026008c073935f03b628d45338ad70402494c42592e483b7004c9af805305c6039c01187f503b6212c11f428980be039c0098023105e20c496085c1062e380414482e310920a9c1964289802638040738023065a0ee4425838b07422f3c5438be314b9039e02f80130046022402982e301ce5d246cb86df0b824b046fe832d0ea20a24a938603291e2c22073c05f0112014c171930900260c740738b7f069e2ff485085a91bfa0b149848089078a3052073c31d00be4c2404480e70b820b1c60a8345078b072c5b3892f17090b1e009805f011217042d4805305c6179c2b29309005a008c3fa82c6872701ac77840e780be022402982e317fe0e4c18e8557001e05fc41787f511f6556c142884b00260e8402f808926be008c2c1892b0716017c04480130046039c3b8827d14622a34ba18a6281cf0a14378879f119a22d4490877300be0224009935f00a60b8c2f38565261200b442887f52226212c0739417219a131c32685b90ff10e4e18e805f0112004c5ff935f105e014c1719309005a3dc461c82c5858a556a18ec05f0112014c17185e70fea020c18e877906ad0c7602f808900a60b8c18e834f17fa0ac41c98c650f9d0e4e31f855d25790c76041808700be0224984802d063a17045ff83930bfe46b45d085a08727) (ReplayFast.packedGroup 6 0x2af21a9c077058e0b8c561898d05f201dc16382e3158628b436886bb15362af402a878b27650d46354807f15820b8c5618e0f15360d3e3688a2c86930b1c4c64273815e33220f3cca11d9632d203fc07705c62b0c44c82c70fd608fa03bcac5107a2afc03b8abb00fe024c0f388a906920b8c56186bf14be1fb402a85751421079e562807f0126297c41e8abf00ee2aec1718ac3069e2b0203fcac500ee2aec41e8abf07560b8c56181d300fe21b44d8826b03ce280456084b306a2297c1a0807b170a55643e983110d3242da03fc07703a62aec41e8abf05c62b0c03f827300ee2194259835112ce5a0c4f08a5f037e0d0403d89b5127a086467f4351907a2afc03b8abb05c62b0c1a7c4b3241628441958a2d1c922af43c58b8e80ef20f455f83ab05c62b0c01b920b00ee07b44d8804d145a2c4c0df873911fa2b0418b8fc080ef0eac1718ac301260bbc52f834d145a28447248abd1faa2b044498076809b01b44d8804c868b39ec55d432d8b522e3a163c2c706360b8c5618899111a30cc5608ac703e6297c1948a2c858f0b8c561834514220c6c1148349065a2aec51682c7076d0d2e81c88c913c50d261718ac30b5a16dc2dd8aab15360a245084345867e28b2196c2e315861fac7598a2c84530b8c561822915110b1e51682e3058e2b0a18ec5e30a3d0c6e52382e315860c6619a8a2c858b0b8c5618a2d20ae2844162833b066a2a245238da3058f1aa436686d115820cc454d42c585c6019456142ad85c62b0c555954114590a9e1718ac300ca2aaa144d0bd00a9097e3f8823f974e28b2115c22b145a0b8c56193eb13ba2e9c35d8abb1582366c55e422f90d645f2115c2e3158608a619d8a2c83bb0b8c56185b70b762a6c02a8a10839f073c1b741dba2fa48ba0ead17d23a9073eaf1824a824b0c2c8b641218eea1f32021c1a32c610046008804282371d240c341018e723f5436981ed2ebd039e01b885f10c64a4c42291e681b34964afc800e81af4eb457d40d18b6e1ce43628aba816713cc3ba8456816307041a1839507ca10d2044c2b10f7642fa009c01315b200fc1f983f507e202c4b9d800f14c607040df84270f06155c50a93a30fa20cac3a489670d524bec27880b1037e0fcc1fa800f0aae109c9d1896715b6004c3a48ac912f62b64212842101a225bc1778a4b011228c2058c3f307ea003c2ab973b0c8e02c41f983f5001e107c02d93a2816328c442283f307ea003c2ab973b0c8e1e0c02f811b15b619241f88a6307d629e40098ad9065202cc058851d149617f4a07817910860bc43a784230cee1f42059c01315b20fc45318329006e0fcc1fa800f0aae5cec32485a90f065a243e440b1859a3be42e680a196ee2a7a04dc2b325010226398891315a901ee1a0855d0aae329c8fb40778fde16ec8434053a89e03647d084b32a3e473419a944f01b23e843a8886f0382014c0318b7712a5018e2af901500bf55644d84053a89e1d4402989b10c725562029c5a9289e03647d0875100be1cfc8de8b130d52014a02fc86f0b9a254c2d4944f01b23e84660873929b612cc029d1cd0bba547a016c3d322bd008e45e8807129a30c446440118fea004c011802d0022224402f8077050a014c5428a8b151e100c513405380c601dc00980230022223c016807b0136014c2b193191532314c52280890161014e04d807b0b9e16a4031805f00ee0a1400980230022223c01687f500a60b8c2f380a10166035cb878acd14262984556808920822b2206bca0d18a21f9452d40b38fea290cb878a488143026c02f8077050a004c0118011111e00b45c380a116361b648dc40a180be004c42881cf109d014e02980a106922e1c63e86a915462b34aea8ade814321341c580530026008c4f480a101122a8c5668c3f2c062b7a050ca21140a28f48c48eb90c49026e03d85cf00c6017c03b801300460044447802d059a577c05090451012026c2f382e300a6213436c8c7d07162e1c18b80b314264214530409b80c601ec2e78077059a00b404d80a18b9e01dc3f396db09820282059c0b311a502862b18d8b18a64c14507409ba08a040466f8a1280f7017c03b8285005a21443fa8bfd01360b8c03d8daf187a46e486780a080f7004c011802d0022223c03b8bfd00f5026e0098023005a0044447807717fa026a031c0770026008c008888f005a170485080630137014c03dcb631635018e85085c100be01dc142801300460044448888f005a018c5218a4f1492026c5b189a52b61018e17185e70aca00b485085c100be01dc14280130046004444788510fea01ec58d86d91dc620e403193330456458c06b40638aca018a059c64f142e28cca818aa08143159403195c316da28a203dc2e3214230f486795b10aca028405e970916e62224115407780be004c0118011111e214403b85c12e9220cc4178b8125520a9c56f951106921aa432a8a6721261c9a03bc01300460044448802d10a201ec9548a852df65d2436f85cf141601dc04482ad148101de2d5856300a62a3403b82e280f7198402f801300460044448888f005a1fd403d805317ea0b8cb6d80b32e92365c7d285a90b9e039c5228aaf156250e452e40e7adb60c6a059c0532db6004c0118011111e00b418c9197187202ca03dc02d0daa01ec12f40b38026008c008888f005a014ca8892e11302)))) (q (q (ReplayFast.packedGroup 6 0xb145628031145a0d4435d8abd0efa2b1c4468751007e2fea1a8c2c5158a0b8c5618077148e0a9c54d8a2d066a157c4c69555158e16a467885bb14210b1603b8a47054e2a6c516855f058a21b4238837107362844a978a74858b0b8c5618077148e0a9c54d8a2d066a157c01889b1075a0acc3e986a92aaa16ec2d68a11155607044d082c5086d0d3e0d284088633390466042c585360862153c077148e0b8c5618a2d066a2dda12fc2bb132501464469638806300c40288ac1063228b412f8ac500ee291c1718ac3054e0b1455e86bb069e2a6c1a4c55f0dc21f22162c05115820c64516825f158a01dc523840b05c62b0c36990830f92316c2af8ac7163a2a6a153c03100a22b041538319145a097c56282e315861d240df843701122b1c44683490da21aec54d8abd1f060b14555434985c62b0c12f8ac50062014456082a706321d240df843701120d24563431995760c64516434581560c5218cc2a704be2b141638051158200c403b8a4705c62b0c5c781f5158e3bd485f8aab056216d418c8436854f097c5628051158200c403b8a47054e157c54d8345069f0b1c1718ac32aaa26342d88ac71dea2aaa1a2c05115820a9c2af8a9b05c60d3c56142a786e2097c56282c700a22b0401882e3158601dc52387f1054e1c1402d834515761d240df864b0b522f6c4469553158e1aa404487d0868b28b412f8ac5058e0b8c5618077148e1b1c8f5431983822842153c0511582097c56282c700620b8c56187c90f9e1aa415890bf131a2b1a12fc051158200c414682a715761ce48de86e10da62a6c12f89630aba1f3c158821915562af42ff82e315865b6c89b425f8e72097c1a242a780620144560828d054e0c6412f86370f8a10da18cc2a700a22b0401882e31586017c4368967037e10d432583170b522e3c51642a780a22b041718ac300ee291c4b185f90aba1cfc3e487cf0d5210b4516864b066a0d42146c28d12c617e42ae873f0c8e10b43e7428d83ba097c4b387c51c51097e2ae91bd19821f1c98b41dd80be21b467f896680a3014456282e31586034403f88932415034603b831a80ff0b8c0688ac280a30b8c5618077148e1fc4163879f051900c61718ac300ee291c18c83c100ee291c1718ac3007e097c5638031158a223402881dd1582155c2af8ca706a62a6c52f8db517ce264c9d985b11621014612f8031158a2b1c1718ac300ee291c3f8807f1582014455e8ac105c62b0c446898d0d9650d454d8fc5054d01fe1718ac304be2b1c0188ac500fe38543e8403180fe01dc52382e3158600c40ee8ac10f9e1f4402f89670d5206fc32583518b5255520eec25f158e0b8c561889301a301dc0ee403184be2b1c1e08031194e297c1a880d115810ece2fc851710d9034603b8a4705c62b0c3f8855f153603442db8b7523790d4e1f395bc86a30b8c561889320421d54623403185c62b0c03b8a470fe2155c2a98ac100622a6a12fc07f07ea0fccb9d800f10760b8c5618077148e1fc4562825f051a2f243e886a92aa616a43248641037e14742fe428d85c62b0c5608899047d097e1718ac30aae154c5608a9b1132531203fc2e3158601dc52387f1051a01fc12f83f5001e155c2a98ac115361b2c41d8ac5065b22649f5425f80fe0f041718ac3007e2b1c1968ac11126097c881902084bf2b1c03f832d00ee097c562432d80ee291c1718ac30abe1f1c3e28a2d153646f43689485158901fe03f8ac107820b8c561832d158a4084905875511262d1a196c07f1582109c14682e3158622641a8973b06590d4603f8ac1084e0f0456382e31586226401f887b0bfe0cb6b21864884bf0b8c5618ac11132077612f8a4680ff109c20f828d07820b8c561803f145a01fc2ff973b158e0cb455d81dd068b017c39c886c865b0b8c5618077148e07d4562805f065a192a0eed2bb158901fe516842708460b8c5618077148e192432385a908822b1403f8ac7032b22346a8407f87820b8c5618d5f07d6297c6da83531b962e3c0fb8abd23aa2aea03bc2e3158601dc163807f158206544468ac703e60ee455e877d1ac20edc1a883f3110e0774211841f084e28b417786491e0e16a48ea834483bb0ee455e82e3158601dc0ca888d158e01fc560877d03b90d4603f8ac105c62b0c03b8195111a2b1c1dc8abd1ac20edc3be82c70fd642fc77a82b10d860ecc1a888372aa50ee603f8ac105c62b0c03b8195111a2b1c0f98a5f07721d443bb8abf0caa5a9451643b980fe2b041718ac300ee06544468ac703e6297c16383b9078a0d4a0eec2e3158601dc0ca888d158e01fc56081f3058e1fac1a881dd2aa50f1603f8ac105c62b0c03b8195111a2b1c0f98a5f040228b21dcc07f15820b8c5618077032a223456382c70fd642fc77a82b115560d441d98eaf14210ece1a681c10fa9065603b82c705c62b0c3f58a2d032a2fc455e435385c62b0c01f83c107d62f9453a419580fe2b041a98ac703e601dc1718ac30fd6210c3be8d61076e0ecc158973b217e108c20f842705de191c78385e323aa06521d9c07f15820d4c563877d00ee0d441d943b78aae157400788e918760fcc15894c287670b8c56187eb058e4faa1a9c077058e0b8c561835314be263403f8ac100f60d041718ac30d5228b436886bb0d8e2a6c55e8abb103631340ed836587de47da1aacabb0d5a) (q (ReplayFast.packedGroup 6 0xd047dc462b8b7e3662059c6d3016503ae1f280ea8a07159428143318dae0cc2092c3070249000e384800283670d0c0d945d58baa18aa427c5d5109d17f62ea85fc89f71754a2441558baa0552066c5d5019913e62ea84f889ef175427b41518baa13ea00dc151003505360a6801a89db13b400d41498292006a273c4e70035185e30b801a8c27184c00d46118c22006a2fbc5f7003517d62fa801a8be717cc00d46238c46006a271c4e3003513ae275801a907f20fc00d484d909a006a424c84900351ff600c849301a914563fe8efc809f145402746ab8d7a1aaa470cb9d11c1097e18f825e81671cac059492787be270a492c0191a8d18d641d8634856f020c15b4923900e2d82490c809139103ae1a380ea893757c424d491d8bca4aca48cce032ca9155636d8554922701a47ac41d7868e075a488c6db2785243622296de8d831b0449548ff95f215d2405c80b2d8923ee3fa8d0e91df1b0498746298c5249fa265d05d2289000e44c800280430084477443f868610fa0c6c983099500be3fa818c8003000401744138a2a104a478c80714ad203e4079240804b00944f54007804a001a475d33d0a8123766d08b2e811f329c04748d7901644e2469c3412875231602d8e2491771b5c6fc48a98efe438244fc6d72db9225e03595b6911f49547ce48878efa4752149c2930a81195e32b859691071cdcb58487f8c3a310a435c9270b19214eb7e851c908b592428e4839ad7a170241bd27d09e120d64bf84f0906746bc2ba4831a8d20b8a417d45f09e120b6a3085ae90274dec1714801a6e616ba3fdd3c509e11fe6a5d8b2e8ae315c42ba47f79d5a2cba3f8cb030a39178622292be818f031c2e5403b807617020cbc1972e2d099613285ca8a5f178400d44b78b4e14bc25b84988d1f13c483685ae81cf1acc34740118022039a3f7c0111f411f960088af68fb700445ef47a980223a123d2c0111189012e008804a8f4700446774673802219ca3c7c01118591e2e0088da48a1b00442864777802225023b4c0111fa500ae008802a81970044065475d80225c523a7c01122f51cce0088fb68e5b0044b16472780221e2a38fc01112311c76008939e8df300448e246ef802259e2376c0112c4d1bae0088f6c8dd3004475846e78022512a371c01128991b7e008933a88db004423646dd80224eea261c01109851b6600894248dab004472c46c180224d4a349c011234519de0088f868cdb00449c3466380224de232cc011269d18b600893988c4f00449c5428180220a022f8c0112a011796008942c8bbf00449a245dd80224b0a2e9c0112621174600891e48b9f004480b435b80220d6a1aec01106b9172e0088a368b8b00444b845c180222a4a2d7c01115c10d6600883588b2f0044534458d80222b9a2bac01115d9151e0088aa48a83004455a452d8022174a28ec01114a1142e0088a1a89e7004437644f180222b62277c011159d139600886ee89b3004437344d180221baa263c01115e902966ad856b014a1fa2260caff2cb901d603a869e897f226c59d44bd913639d209ec13d117912e60088a692cda2ad2254c6bb1a191206b158479802254fa234c559099d1126008828127651106008942115c110be008923715d91086057817c883322d449040339dea00cc3c2800e88232dec21c440d817a35d2201c84500350fae06491de87cf1bec65886f887c704fc1b34267839a099a1e3c92314550f164078d288773351c3bd8c4104250e2e1488c1f06dd022e0458a8686a314742878702820726e4081836e863722440a542e3871629fa051c31118fe42da04fc0a3013d0b1e1a180092eba5d12156c20f1b0e2ef406242a78f5614940798627284d0a0e244800e84570b0445641c785060f8a03fc9d3163d01de1a0830c80370b8c561801b151201dc44f87ef2d3228b203bc2e300362a242ef82ad00362a241158a5f00ee2b1c17185df1586555c03f407780ee0b1c1718ac3131a0c6c03b82c70456297c560801b15120b8c56181c7157a4954153431b80360b8c2ef82ad1511071e17181c7158501fe4538a1080ef2b1403f8076858b157c2df909c80ef2b0400d82e30bbe2b0c3f7807727d508ae1718ac30fde006c5448325058a209416282e315861fbc00d8a890b5a16ec2db8aab142208ac54d42c580362a241718ac311361632153d053153508fe2af84ee845316c441441c78d7628b2068c55f0dc21f4203fc01b045101de516801b05c62b0c35486d10d8e1aec54d8abb157a157c39c8fd52a6e5632018c3890e660aec0e3401b80ee0c6c0188ac700360b8c5618ac100fe226441d8ac480ff006c03f8ac0811f0d1c4ce403180362b041718ac3112601dc52387f101a208fa00dc03105c62b0c03b8a470fe20a9c3dc8355158a0b1c1a885e3011e006c3238ac7058a2d6a047c031011e2b1c3c2973a811f00c41538355158a0d442f182c705c62b0c03b8a470fe2223404782c527d50d563dc87bb0e7e259c4b185fb037e10dc323829b034a14fc007435180620a9c3dd82e315860d444468ac70f0a1e0cb9d800f0036016c6b74351854e1c141718ac300ee291c3f8885c858b0a9c01882e3158606fc0dc874922fa0d52153c03100ee291c1718ac3054e2a6c5168335058a2b141a886bb157a1df48be8ac7037222341dc89a10c5a2c121dcc2e31586) (ReplayFast.packedGroup 6 0xb8c2cb8b2f07b21a4c2d782570aea1c5438b87e503ca1e9427887ef0caa457c440885710aa381c1b181890472057c2c2860f0a521a5410085ca82bf17fc01b85c50a82182c4fb88ab02be15f42d582811342151a09dcb2f04ae15d437681e50fca165c2d787050ac6150409d829b0e0a140433e429b965e184426b84f10f4a0b8c2cb829b0cf2172c3f983170fb60c9c177850b11d2157481e429b89e218441718b2f0cfe0a6c0e088da85375a4403682b328e21f2c14d92f489af1b4c6b5898b210606e4b4887fd08cd04ee2b185410c221f8c12b85750dda07943f287a505c616bc2e2870502ba17dc67f8beb0abe271c09d86d31ad6420ca00823b829214ba09dc5af0476165c59783d90fde135c297813b06d5135e26b86fe93af342c28548db8b96344428545019306172a12bc7a5006e095c51b426196a220fa12bc85103ca1f943cf840b0f4a0b8c01b85970b5e1714382883b107e2cbc349856507b2236c12b83c304c21bd43f4426187b20dac0a0850084af098412b48db90762cbc3a887ef0da646f2280c5c5163e1404451865b0cba229449447e585c6165c4a4857510762cbc41f86930b5e16343d280370b8a0f64385870d078715947a587e90cba1bd44eb836a83cb0b8c2cb85af0b820f0c0f28a2c8dd320ec34941e591b61f9428e859705c617041e180370b5e1c1452386ed0aea198401881e51b8a1b7a0f2c7170cc20dcc2cb83c30b8a36e40fb888709e21ba41018d75017e079474940318aea17042cb8b2f0ba2457c0184a5789e21b7c6ee4a518dea0d8a523c2e30b82236c28e83730b2e00dc2e58a47137a13c4a998fd4948f172c17185c106e6165c69884ee91b71e9401b88db0dda28de3b4883b107e1a4c5a848db85c61c1451b8a471e76236c2e54a478b2e0b8c2e083c3145a16ba51bc59705c617041e185af146e28b64a4858d0aea20ec5978693145928de2e581eb03da0b8c38288db0da635ac06a85e12b19236e37485c083cb079446d89de945b1e2c8814a1b8da6309a508c81b261648f24ffc78d0a3924ee6d88540830330ec497800f030224ea4fec34329e210fa4fdc4c32225101636984050cf927ae231840093c71e3428549dd806e2d424ecc2eb0cfd27262cb85cb062e0c9c3ed850b103642024e1c8e925be175a0e6cf3b0da658dc0e68c5f00da051c1b749bf9192264a4d5c9570a81268e5e78540933733a41714997908e0b8a4c9c70d0e1622f24c2c05912361ca24c1c6a90da63c2c2784981a342165a4bfd5030b950ab61a187ab040e35240798de7055925c6199850a92c3457c2784885a0da13c2414c51d1023173c2e543e38de60f8c4e944af8f4a1fa223ec47d1de50ff64fd86fe84534a1c1148e3b1286210c41d822907fa12bc9a68285268615c408c8ab710222d9455348118efa596c85f44af8e0a250c4428793001e12bc36b96d508c2119433f81eb102112be4a18229110a1e4c007963d0e4e1c14257884310760ff44aa896100ee20a24b0d63d0e4e1e4c38286990cfe47cc4b083412222305a4b0c9551053035c36c882892ab594c51a86d1154522164a18229110a3f3485f4885910a003c8d5821116521b5c18a834323b9221604190be902307b440844af8efa221c9b586d32356083c33e930b001e11149d28039095e305cbb043fd8e0a15d437689490efa221c9b586d32356083c33e930b088a0ff424b800f10362046036975b2e5d0ff629d928c845320ec42183f10a4a0ff444283ff045215d43768949245e2552114c52507fe22141fe83f10782211c41d8843128625849178955102208a45588709156d08a611487091bb62a3c6ff8a3284531b64b298a9514722a9c19d8228902320ec4084955a6d61b4c5c848118e0a25c44bf8981130620444aa8ab293072554551481191361fac2d8881093032554548497f92aa28d24b8cae912ab155c4aa49618e0a4d341428ad103322adc5538a39023216c45c7424f8a4a1e4482e824e92b716bc2c6870709dd2556369930b18a925262d787090b19251655b80650ae9250e423883b12851d9e32a87671715250e3f88a5329ba1474520889b1273444c20149338d722d92422cda314891fc601b851d0fe22114527883b10a61f5c51086cd27ae4faa422c7f107e224cc49c80830c42358442280fb224a46144a0c019042921163f889391442147473493d7140a211401b8eaf148924e642287f107e224cc51080370a3a00cc0078a450562592c50293d71d5d21163f883f11442147436886bb1486292c4fe8d6124f51fc6510851d0fe221143ed89390da21aec5218a4b0abe1b0cb9d928c908b293c201884310762934529885323e91fc628e83f307ea470c4a091cb1272250c52787f1108a1b2c3c8922f1485250e35483f32e76470c1fa851d10861e0c2ab87d10f92109c1598647144225bc36886bb1486076c525494187e65cec8e1851d1282290c3ed8a210da224e24a0c5530b9a471a49cca21006e1474aa980370a3a4fac2d48a3d1272293c4a085ad148925064218a4d0a3a00fc30d859f08de4784525928d092a470a49cc79f1076214a499c3f1262524be3c18d5e86432bf42cb83210b95075660181d4925b03cc5868bd11e35203636d8bec8d23083c5f642079a920a5c3d54205837a17dc32140058d22081c102800501c51aae40686aa9257))) (q (ReplayFast.packedGroup 6 0x1fc38280b9053a1bb21a2cca7086d0a761a2821907da0ac414e8cc110da15743e9947b0482134418685bf085640521a2c83b068a142c42082e3107e13bc25b8ca70baa172c0dc81a317aa0c3c28e8317057a26a225bc50b10820b8c2ab853f00be172c589886d006e14741b881df21450d1641f883b0bfe07041a38e690ce226d46608219001e3c8c2a08659166a16a418781e581a6356a05cc5ff00fe1c1405c883b107e09142a380a90a8207942b58e690baa16ac055824a815320ec10c83ed05620a74660886d0aba02a41208599061a10ac791429d8c6221a421b42458abe1b8440d87d30f0e33020f2c83f0a8215ac41d85ff187202ac8de824b0cfa19fc65385d5274a06e4a578c9f13cd02e63cf807f0b5e02e436986e109e2172c2a3824501060fb4158964b0a16079420180330d5615020f2c07f01721b8436984f1048a0fb4158964b0e5a02e435486d309e22cbc2d78f4f00fe15d405c86e10da613c42e5824503ca18441f682b12c96142c03b851d27060ccc14e85e31b7d0a7628e829b8a1600543c682e283cb2cbc0f285470b5e19544d38540848b151c2ff8219048726642a040b98aea01fc2d78705048613c41258ca701721d443b287cb165e0ac485f40b980fe1c141258ca70b5e15d412184f10e2a1c5c2ff85c5048a003c158964b0fa61f2c285855f00f618bc31b87850a8e14749c18015136a10dc597866d05c6172c18b83710d7a1d9c44089bb017235d2125c5570a7e1f22122c4f1010a020c31086170c3a52bc59785410692151c72b81d71871090e8418c230372068c5d88dfb122a19fa055c6d30dc213c46408546802b005442640a98aba0c3c18a8429085609040558646802b1c144a3807f0dda0054918855d128e026c9c1851d0aea142c05481c50482086432085a9017a4452120c2b105321f3a0e2d2310aba0f94913831508563c8c2cc8646815348c42ae8847165e142c2a0856b0c0602a4158947b183213c437083448153026c28e850b0b960ccc918855d128e211c2ba81c50c8e06a40dc842b085a02a407f8c0e838b48c41f280ab0852303c29181a302ab1b4c84140ab8aba30643e795290da61e7200ac07f0e0a251c376809b0a3a0f9428585af002a10dc0df81b9015613ec1b78243048a0a6a055c3e50866172c18b8437037206fc0d480a901561f3c2ae806d04820dbc14e815503ee0c2431b87cb0da61b8427885470caa40c425b85408157021c8b58295062a0dbc0aa80aa8153172c1f28871001e1dfc299853f1ca6085432086e1062a16a42e48546802b01fc38289470dda026c2ba83e50b5e171415982b1015205744ef801503de092c33f8f3b06de1f1c10a8cff062a08648984015815206fc158809b0a1617140e2856f0b16003c0a3801502f9162e2ab8cff0bfe482410c853f09e215041a483459fce151a054c09b0a3a0ac415983e500da1574054829b06de13ec0cf87a0853701b440d850b04ce1a0c396844d017a08e62b28e76815307bc1258f3b0d060dbc10a84630689026e1f28341072a2efc606843508660bc40f681eb03720ac4125836f109a0554054407f80fe026c426423180820c9c11841898aae184c323415f92c22cba04dc07f013621042ba409b8b2e16bc38282851292057c59785cb0312260c04d81bf0372420c27882011976264435e846f0a8e157c3e9818d056655b20b0c9f30a8d026e04d8189081616bc38a85c50e2e22ac47289490b2e01fc142815f165e1a4c2e58beb13061c140f2829b210605fc0d883e902c2151c11c85410ffa4abc43f850b0e5a0c9c0208217022a1474069909b0a0303e40d342398aca180c2d58881220a0f7c4644161831225242d7859700fe0a140af8b2f0d26172c4c18705053608e4285833102c108e62af87d30566420c08382390a0114a666f85408a030fa4918806d086a051c1ac89d92236073a14dc5af0b2e2cbc2e5898309e214a410092311f9632ec4c886bd0a8e27241a4879d0a7e5b4c4d085a90b7e142c2a086030b15026e0af8b2f031225242e585e70b5e0a14428856500fe165c382815d01360a6c0368501130614a62ae85af09e2172c59787d30f920ac4a57800f0a7e14f4b48818d2b12151a280c55d03720704285804901760f0c370846506921f4c23482b10a7a003a14dc15d0aca01ac15985fd0536070428580bb0786135e2af8d72878700dc396857c85374d2494092f510e2003c3de95290c8d026e0ae894903120a1403f87050da6420c0dc829b013601b214dc18912920a14382823884af0e4405f907684731b4c84181b901063cec6b5881b1e0e118cb4892af1db907964a482850b5e171438287510fde1b4c84187cb0f9205fc159855d13a601b40ae8bea8313057c3498b2f0b5e21442e285c10ba206240f2809981322faa0f2c76d0a0d06263498b2f10a21b742e8887882c3147415d85e70e2a1c5c2b280370e0a3d2c3f4865d004205820afc84700fd04ee01b930b0cfa5634226855f0af216ac2a3407f806e16bc38287a503ca1f9412b86ed0aea01fc2018a1b0aca295a03fc5af04ae15d438a87170f4a0b8c01b85970b8a2cbc34983d907861a4c59782570aea1bb43f281e50f4a0b8c2cb85af0276057c92b86f50e0a1b4c841817f0b8a01fa0b0c0370b0211346b5407f87b20dac1b1816110ae01fc5f5415f8276) (q (ReplayFast.packedGroup 6 0x2182055c5410ac600dc00a85c100fe16bc41d85f5136217e42fd8841165e19641718603079202ac28e8373057a29443f440ab8a82158c16381ed050202ac4af40c1848215042b180370bc600542e085af0b8a1bb42778769107617d43888713165e196430187e910820b8c1e482bd05960b2444086f30eda1dac060836707c604f2060c56306ee0dd44608025136e23442c081910181090600a807f0e0a0904376883b051a10942a294af0c7216fc26887c8884b49442fa856509de178c162840f8a8e0a6e3968cbe851b17d42b280370bc64954377925104f71cb42bc424180fe1c14120827b051a1b4c92a8d6b18ae3162146c00f01f626c441d879d06920a343e786390a890a3613593f70d0509ee03f883b165e00542e0884105c60f244d882530bea15944288661006e178c3cf808304f2089433687ef051a16a413d428d9076020c112866d04f22cbc4d885f50bc649442e0884105c60f24129856510a2198401b879f213a157c396827b9102181c30488b5123609ec394424180fe00542e085af0aea0904189828d001e089413c8197165e174433687ef05350e9ebb9835c8537171443b80998c0e18244648098851b1c1403f801504820c4c2ba80370bc6170404180fb051a0a6c2fe8519074e14942cc8682874f1d74375831503961a0a14dc5e3036a05bc0d386eb07fe0b8cab08b2e851b01fc07d80150aea00dc2f185c1051a06d40b781a70dd6093c17185d117850a363698241062625742fe42418bc601ac03385fd080600dc426875c844b1b4c26f41978a4a26520bdc75101721fbc5978525111502e66b593a526d5026e58a8540802b02e403f870502f6026c4368575002a191c03d85570a3a329c21a8317068e0a6a00ac17b0e0a026c43686ed0aea02e403f81bf03720704285801505c605540cb83f107da329c213842525ea155c3e78539074e147417782250bad065e0df81970a3a01ec2eb824110361b520cbc1c10a1621b41d3409b82f600dc05c807f0e0a178c04d85f5136217e42fd85650566029c0cb81c10c7a142c0ee828d08660c5c1a085cb0a3a02f41e186e109de077c17082bd068b2104171428d837245f441d866d0ea207042858b2f07820fb46538425168a0a3428e93510126175c9b381cb170a0c42146c565006e02f444086030afa207c2a04197813626c415985f50aca01fc2f1817b006e02e421b8cb70876329c28e83470aae142c32480bd0f85029e3e98e530c7a0d1204dc5e302f602e403f87050dda15d404d85330da6420c65381b9086a0d1c1a0850b0a3a14a40dc86d324aa03ec62b8dfb18b22454342409b8dda05ec05c807f0e0a065c2a3828d0b92025462e850b0e5a029c1598313081e147404d884e881f2c9c2ba40a78b96151c04a8c5d0a16010439680a7017a0ccc1d382e307ca103c21b43a78aea0dfc27d40a78a3a0d0465b82ef03d6434431d80a6851b16bc27886550a8216ac14685cb1912357c0c38b2f1cae0c4e2f985f700d90a362ae85570c7a329c21b82b30f8201b46af85f71cae2cba0cbc5750dda05ec05c807f0e0a157c370834913421f4c28580490562065c2a08281051a18ec1898ca70f3a10d442381f3062e0e5e4ff82e28627157c2f180370a7a0a76aa7818c851b134c29e90d8832f1b842af87d30562268402483490b9216fc189417b817201fc382829d032e0e1c376828d02f6157c37085bf0fa610b4324417b86e2025462e850b02f60e5c1d382e309f614720bdc17b070e178c03684b70be515be593851c896f15942e484b707ca213a25bc09518ba142c396803719060902146c3870dda1c1425b419780fe0a7405c8705051a15bc0cb925509be0fbc0dc80fb0c8e2ec46fd8c570aba24547cb41978ade0a3414e80b900fe1c142e4819707da107c97a41978ade01fc14e8705032e1f243e58557056210a40e2c8b3001d065e382807f053a0a3412085cb017217241b88037295e065c15882992c9607142858ff105c5065e14e80b900fe1c140078f0f002a065a2e4c3f1111600cc61d86350b33072c892456f851a0a741b880b900fe1c1436986e10b96025462e850b002a0b8c0cb8ca72a5e090227dd52f0b95090628e834100f6522c03b82410395065e171850b0b960dc4497855719fe191c0cb842b085a0c3c3e791810a7214bca97851d0756213a146c29d01721c143768963063215740dc81c1032e10b4320828d0fa616fc8be84d0853b02e4382829d0aae13ec29186d50c8e1bb44d08197085a258c60d828d258e14e428f44fb8e0a02e414e855709f601fc4978b2f0a8205ec29984f10fde16642b783870dd916662ab8e530f920acc29e806d0be61464301818d0b1726642a3456f8dc2172c4d385468a67155c382877f00be1f2436986ec89f716bc3b486550a4613c425bc17b0da63cec4ae9194853b15042b1807f096e211c0f982e3053a147225bc541017201fc38284b70a3a0eac03d88e90dda148c27d85a9238e0a02291c6470daa10b46b944fb965e17cc28c86031ad602ac60c87c905621e7225bcb2f0a8202e403f829d05c648c425b850b2912005225bc55d011e07043ff84f10c8e151c43e85f2853b0b341b8807f194e02e41af82bd096e0a7428581c1068e592c4da82b3001e0ef40778e47034d12de1b889630aba17e432381c10a160a767f485ca8173) (ReplayFast.packedGroup 6 0xf0497941938ba617040bdc7ef17b905de2e98541015615d42788847165e1fbc0bb85af0a8e11ec69a86bd0b9505de59787ef0b82157c37083490c8e19043e994af0b9a0a3c0c9800f0a720c6c297412782122cba091c5410b5e13c432a85cb0292151c091855702f6269a091c6470c8214b41a18127024642da0a4c55f0dc24c2cac640ab8b8220ec4208b2f0cda0b8c3f7883f079205cc436884110762cbc3f78149006e0b8c1b885c124a2142c0bb80ab0c8e15740048e7d0a3902ae41d863f250a020ca5780aa82ef49442a292850c8905ce8df8540829320ec59785c110820b8c1e4866d173504b602184f1005a005403f87050dda20ec4368b2f025a021c0bb86130a7e18640a4817282ef155c042883b165e191c32092850f62173441f81738a8204f643e8546825b010c38280150dda00b4436812d10761e7409e81498abe02aa09ec0430dda1c14016886d002a04f2096c04300fe1bb4382802d10da0054096813d89de17042e584d107260e9400482e31b1e1472096c08310da20ec2af8931027a1f3c14c812c827b157c498808310da20ec145812d825a20fc2ea85bf062a192c07992848087005413186ed02ee0524369826b00d61c1403f84270106099c021802d027a02143698d6b121a11142a284970abe08fc0b987cc827b1c1403f801504c61bb43698177084e0524985936b0efa17042ba80430106099c59785cb0a3a173c0e985af027a2d7417141498e0a01fc00a82630dda1b4c0bb8427010a17042ba80430106099c225877d1ad6369c597802d0b5e05cc64f813d109e185c297814919e6006a09ec037109a0fe42f3836f027a067c0cd85a70a8105ce0428da70d3a06741fc817306dd067642786170a5e05248c0819d062912962f08d6a893b03ec30e85a7121a1912225c6d3084e020c15a87ca884f45f48d5800f0aae325c3e6417784c61bb43828f3a82e7066c18a404384c61bb438280431e7502e6369917d26d646ac61a8c248087098c376807f005a005438286d31ad6010c614822501f618742a285a708962432021cd6b04e21b4c21380851b4e010c5d48463088a02e403686a30efa05b477d907f109e185c297404384e235ac21386d3093a157c40d817700da05ccb9781eb193e1a4448684b506ba010c098449d810a5bbc233803908974da473086eb05ce0c3a213c6d322fa4dac8d58c35274a12446f843a38aca20fa131c02d0e0a21b400a8263074609c41d882e31faa1474277829b8b9609b66c785c084c71c14016801510da0dc4131855f0aba0e9400482e30a3a0af42e585cf1a3a13bc3698fd51ad63bec72742638e0a00b403f82630f9e1f4c8be86992e66191c0d2914c84c71c1400a802d10da090403f883b2b1a0ad43df8083126208440968caf248e3f32096c6470c824a1409682628483021c2ab877f0157388c3e7402d802a01fc38285e30156155c01685f5136217e42fd80370aca09043bf842703321f3c27786ef0a8e09b413585cb05360f8e59885408537021c10c8e3d092a13e440c87b10b4e142c84783092a060bdc28e42879b521472120c07f015600b4278844b050e2cbc2fa80150b82178c4d8866d0fde0904301854107c6151c2b2825310a21e7c2e2829b0b961ec435e850b0e5a0ce402081ad130a141428484ac8537151c3d8829a88970a1c59787ef0cda00b400a85c10bfe0902016c287165e02ac2ab80150e0a1bb42e884270fde00b4309861906cd109e043877f0da61f343d682b4805b16bc03f801501560a1c278866d165e1fbc01641c9839238ac4c8442599be142a1c6c343210100b62ba8b2f0bc6170401b875d005a150418d884c805b2cbc2e8852107c6151c1c685850ba22cbc2e0873310f200b41e8860e87c702143a580f305890e3629084a10b8a17042ba8717006e178c4a6915f07820f444648beb071a0e9e928872c871b17141bb915d0a1602fc3d5851c86ef159432a87e913e615e40e48cbb094a26421b3c14b0a810a1e0558557010e0054382840310761e0c85f8375131d030636995371e7502ae060862f0bfe00542e087050156186c10c861d165e0a1c4d882af0f9e1d448be866d04810a1e597801500fe16bc37685d1044a2212055c0c100fe0d9c055883b2e761df4376821123a902ae2d7807f002a170406085ff006e0a1c1b385410ac618bc2f18705165e19642ea817f034a0ddc05587690fd2210417183c9057a0b2c164851d2c7a220414087510eda1dac3e4804b0db63fd42a343778b5e00dc00a85c1027a15d2143c5e3050d0d9e01b80c10c5e178c00a85c106ce0a1e20185f5050e2cba1b3c4f10ba615042ff80150b821c1409d8b2f0baa1fbca5787c910fa151c37086ed0483210408582e28277158c2ff870510765cec37687850692467c2a340c1802a01fc3828241018202ac1b38b2f0806211c292888b0efa1e140078375049a04ec28c850f10361a0c24e81cb08960c54186803901de0e9a09dc241018202ac1b38b2f00fe211c00a840306ea47ec292888b0efa1e1400785410ac600dc2f1870500da13dc0b781792472142c1408cdf0a3a446cb978cd50276113437093a686eb01ac03385fc86cf090406080ab0aea150401b85e3002a17042d78891027a2f0c0c842878aea55840c8c84d05c504f644888090b8a180c09e838d17d60a1c283413d9122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbcae6867f08ca25a42378841107e20ec32c8b2f0a82180c04c8ca7198226c4779947103820a0204cc2e30cb22cbc066858c802f010c016895b129215d403f85af0e0a021c290801701322cbc4b4813b0dae5b5433f844d107e47cc1a28b2f0a82180c32c85630b1a1c2c38685c518d622042e083c11376592c140815e827700b44a48575068a16bc0168099165e25a40218659002e154c2908541129215d409d8b2f0b1a1c2c3868705107e180c0bb851d1626065e08585c082ef2cbc30185c510ee22043c589bb08e217a4212413b8b5e13c432a802d01322cbc4b480430cb215042b18037129215d44ad807f0bea17e42fd8603021617042eb8286813300b44a4883b0ae9005e01689490aea20ec382807f005a256c4a480870b1a15d402180990a8200dc2d78b2f0cb225a400b813b00324cd41078841032e07440bb81e91361065e133824d2c0e1a0a0bbc1d12ee619e42ef878b115e330209dc841165e021c2b180370e0a05dc34191f3107e180c09d85df08021e2c66085e31ada064e28e964b0a1602f41e1413b85c62cbc2c681ed027505de1718b2f0a8e14842c6844d02c316ac2b1870b0e1a171441f860302be26ec440415f806e17a42bc4017965e25a432c858d010e02642e58037124a19fc33e958103a647cc42082e302be14742ef81ef057a1e2c03580672ac6119c28580172c9607041a3830b1991057e1718b2f0b1a5d6409dc9b11626033683885c0813315042a385af12ae13c2021c5af005a25242ba80430132186406685bf0b3d03362d7807f005a256c4a485750086026430c8087010a1c1409d8161089a0e8c066851d02be03cc28580bd0e5a39da0afc6190b4d03362d380f30e5a113441d8b2f12d216342d78b13108217043c582e302be033489d830902ee0bd441f80af047105de004826908c6074406740cd81e6113433c81eb03da41c4ac080cf0fbe20fc18484631cee0334790806d001210820b0c5470b961634382868303a6169c06980f30a16010439693970a3a2c4c87185c08277172c01b89b102761a0c0e981ed0a3a4924420850b1e620b8a09dc5f50aca178c01b844d249209ea093c019162627ac6604123806e178c59285f4813311bc24a8489107616342a384f10d6a049a021c02d0b1a256c4a4857500fe1c140218099024604ec27986a908de124c34d8315061a25cc2ce859b019e20fc2b2817706ba5944226816082ef142c1a092010a3a10ac05e886d0bc60f0a09dc54708de58fc33e85cb089a1b3c4b9813a825b2ca40e2412388de20ec2d7848d09e22cbc084858d0d6e172a04cc02d129215d441d895b025a137403f802d12b6252409685bf0b96010c2ba883b165e25a42d7858d0e1a171427887950cda195404c883f1082232c171859f0a1617fc10c8279024601dc28e952f11020df41b083dd07f9048e2df859f0432168c184828b02462cfc21c4099805a2524096857510762104016878b0b822cbc17183c9013104b6021802d00fe25242ba883b12b61c142a385cb025a17043c58177032649242854193805a25242ba883b0cda13c42c686cf165e16bc2e283390082457c1e883d30b7206b43b389be82bf2cbc1e4815e82ef1c1403f802d12b625242ba80430b5e163409685c10a8e172c36789730a161cb402089730a160ce434382a905f217140bb81ad01f6264c00788c704f20822096c095006e20fc62e88410aca142c39682e3025a05dc07d800f04222ca403b83170a3a02f415e8e7705c211340e9868282ef169c7f68314825b172c41f856509e619fc33e81d3025a234c28e82bd2ac504b622680fb001e048c1a08e77017a1472091cfc9061a31b4145846312c610ca021c02d00fe25242ba883b165e16bc4ad83c1194e57443c5804312c21a9c7658ca11f9a32d204cc02d165e16bc4ad8fc512c1010e41d8ca70f160f045978705008612344b0404388de20ec653878b0b821bac17183c1165e16342a395a109e2124c2e582a9008603cc18380cf0a16406c19c961f0a39010e1e08ca70dd60b8c41d878b0b1a2cbc23785472b4213c424980430132172c36785c1024611342338069025a1a6c0b08d49076a21b20b0c5cb0a8e04ee285872d1b8d04b601b86a11846574c1079251283a142c41f80af0355048e2a3858d0b960aa423795a109e21a0c33e81d30d360c4418b841506e614741a190e30a15010e2c685c10b960aa40358467008502662c685c10b960aa44d88c5900871a0c0f6851d06e6173c20a402d80fe1c1400a802d0086048c09d9251013204b42df81770a4a00cc07d81610b4d05de04280870aae1e0c32387cf0386019c15a41618a4a12640cb8941062904b62a28b2b0066155c29240998b5e01fc00a85c1005a010c27887050156048c09d8b2f0cda17443f7809919d2064204ccb2f0aea1c5c04c85650fea494428586550b8a1fa409685450b3e0724007848902c104b62f387f50b8a16a42df83770a8d02662ba8b2f0b8217442e28279013204b209dc0ab09e216bc2ff861b025b2cbc2e8906c82471c1403f8015005a010c0558123165e174409641238246010c2a0813b09e104b602181230bfe1a3a091c07f0e0a00540168043025a02ac2ba85af02ee0b8c0c98b2f0a8217041bc84f10caa172c091851d27060af42e782dd03a619fc35486e10a8e2c543a886f31116) (ReplayFast.packedGroup 6 0x4ac3c5803707a20b1c06b83cd08334d0420c42c7858e10fc3a184652ca1106601f94cb28a1100645b8aea87c720f41f143f784d64faa1f1c841038e04ac1be83d107421e2c9e992d087a316fc36b848d29610ebe9fc8a66851f2c2c98f41c786fa04ac0e38841051e20f432c878b075e17042008b2e875f3afc1d7878b01ae0b1c3a184650a1a0ff21d7c6d71d7e035cbac82c700d23832147c3af108220f459785c105c60f242c68659051d0ebe3c58530838f09ac3c581c7165e150436e83ae84f315642328278851f1e2c14741c7907a071a1e6cadd067b2c2c57541c78f1621049bf878b0d821e2cb5787552819063e0c781c684f718442cf427989d6147a095c83d06fa21041e6827907ee1e2c09587a9286d04ae01f878b025609ec7aa8a8f152200fc360910307821eac06b8b0684f709ec1f18755007e33a4360910307821eac19e427b807e29f4674944f14fa00fc13d85ff20190f363c583cd07a22cba1e6c65910821e2c1e685c1080325a44cd43cd8cb221043c583cd08021afc095ca8b1eae04aa200c03727d60ff6978833b29a50fde3c5803704ee2bac56987d9165d0b8601082e087c700fc2f843d38c9e25f213cc5c10b5e2cbc2c6827909dd0f363c583cc87a32bac5698df715710f3655987a91b450ece83882e2876355a428e43af979e20fa0f3c3f70dd61e2424a81e71cb50e962ed80808747185c007437d907a0df21cdc4190ee50df61d185470b1a0e6c59785c10f1625a41be858c87470e8c3c5803716d22a14b4c8a2887471e2c55185b706ed0e6e36785ca86fb005c66e85ca86ef255457943618bb62bca19cca551e2a3f52190d0cb14f108ae15f822a863722c432f430d8bba1fa2185ca7713a22892184ca43148a292c17ac56b20d50abe32c8a450c06511a154ca430b7a281214aca21149629347248a3c851f440c2d7428d8ea21b02145c7db10490a1e23b86011c6509ee0878f5510ed09e64e685ca84ef2a5c19d8a3a84d70c8457f85c084d32234aa98a53066e2872133c18f1389098e107893c84b320ec572424d8b2e21bc34991a905c5090e00b8e6681331bc400b824309e2093427780990db6172c0f4ce670a8d026612681e9048613c42fa8565006e178c04c862f0abe151c377828d07c5026612681e910820b8c12184f113621d042fa87d30f920acc3a885c101320abc10c828c813321bc2a08659013109360f4884105c6090c27889b10e8200dc7ea86d303a607b413582710b96147405382bd0b82173c69941e9848613c44d88741049a3f543698d6b03d203042f080d4849b21043d2886f0d2617d42b280370de21da43f442438bea1a1c403876501361704121855f049a21042e082e30f4a042c2ff86030a8216fc2a28f1b21390936403865513ba17d2121c8070caa17d42b280370fd226c43a088410a8e1d9440385f513621bc400b82e30f4a042c15e85ff0c0614742a083b124a22694277820b83da03fe34190a505e9026e2788765100e1bc400b86550b8a026c28580ff041617d401b872d0aca210420d82e28417026c285820b10821ce41718b1310da14741b884fa841700dc2a384ef0d5e1bc400b8655032d03fe278809b0a16102c428879f0de2005c2af85cb01fe082c39c896706aa13bc0df8cff00c617fc2d485bf0a82158c02e847f20da228c4949143190e2322105c5cb1626091428e888909dd03fe278809b0092157c3b2880710de1bc400b85f513620e1c02f803705661d04a5787d3048a1aa427780ff0c76082c3ce82950f6e09da105c4ef006e1bc400b853d0416133207fc55f086e0f04498800f2da616fc0b9409b8caa026c2a382430ab5026e32a809b12c6172c0e0824310da03fc39c87c50aae13bc4a78980848700dc0e085f50ce215941a3834d0b2e0f1428e40ff8c8e090c325409b806e070439f85f91e462c4c4a385c30a3a0b8c9c7854080a71bc402984f100d616340e085f90cca151c04d864701fe090e2ff85c30485026e2fc86650a8e1ad432a854307660e6c171809b0382201c37880170b8619142ff88810f5e203c1e0829f2c96165a11cca3b171e2b4a108c0170b5e151c73384ee8413212c42385af19762cba0e8c06d26360bc42968258839317cc18988e905661cc46a2843a838b13243a441c39e6a0b8a0d6c5c3043205841e641ab8ec61d820cec21920b1066e2f38188832f1bbc33440df81c2037c0254193920e110c2ca41779a9e0b8a0b0c5c32e0d04ee1d78e0c81ff26c432540cd8d6e1acc2e5407f859a0cd413240439a52165a016cb5915d5005e2d7802d12b625242ba807f0e0a010c2a0801709e2174c41d8841107e0b8c06680ff0a3a2c4c22a809281ff19542b18c20819b2cbc301858d0ea6065a04cc6030215005e01689490aea20ec01689490aea20fc01689490aea04ec2fc806b00d22cbc4b480430cb21c1403f895b002e02642a085470b56158c2d7858d220a03fc341844d019903fe597854112d205846538127009a3bec0f79235061a0c543cd8347010603fa09dc02d165e25a402185410e0a01fc4ad89490aea005c04c856302761a0c41f8177194e33042f189b103da09ac0c94177965e05863c5814a827700b45978969008619642a0870500fe256c4a48575002e02642a385ab0ac616342d7844d220a0336420816105c5026641d86d72daa)) (q (ReplayFast.packedGroup 6 0x280219ccaeb15662a8c72b8ad685371ea45668adf0fda3a3a13ecb8f147509c679a897684db076416e4261806e131caa941b5933e554a0cec3bb0a8d05767f28546801320ec004412b94ce399451a410b8eea4752080c1f723a902e636d848d0d4902ae3278713266d002641e8009165e1704130812b0b5e026405585a9017219b43f7883f10820b8c08585ff0c0619042a0855f074d02e60558009165e04ac2d7809904c2210417180b924aa1cb40e3851d0b9609b427787390da635ac614819c817316a42a082810b56151c2af86db0c9606dc0de917d12ce1f22055c009165e16bc0958099002e1704130884105c602e433684f10fde20fc08585ff0c06150410e8547134a13bc39c80aa8173002442082e3165e04ac2d7809904c220fc08082cd0856057414d84ef0e723f546b580b910da09c424e81b50769057600485c10aca2cbc1e4812b0132098401b86590a82180c0ae84ef0e723f54436827124b6112a0aec2bd13c9040600485af002e0984095851d020213bc2e5815d24aa07a20aec00902561474420883f05c62cbc32c85410c06172c08085c10792056c440846f0ea23a9c1084009907a0022060c895299629e4525891f168e09f4995400984c204ac004815d0e7203042d685b70b76007c55c8aa9088a287a060c009006e03043fc833915ba5a3451d4339801204ac0ae884115062a5c19c80c1801204ac0ae8037018209dcb44415d80122a5c1308ad302ba16a42d685bb1572287c4208a830832561452a415d80122b4c0ae8add04ee03da0aec00904c204ac01b87f704ee007caa940738e0a259c334815d0049007e2d685b715724954554400984c204ac004873900e6007c1c988390b6e16ec5428a0b088b157c370834901e61f4ca57874b09890e4e00f812b001209840398a8d07263afc01b843fad1a289a1c9c83f006e030435486e1150a16dc72b8a872aa6035c0e3c5c30831007e09580090e7209840398841007e00dc44a81c7003e16dc21f839319d20ab21f5c3bf14490e4e44a9370855b29e40f1c6bb1449071e095826100121ce40a480c10d520fac2d485db08321cb2060c7392ec501ce42087391faa1b4c08081d3084e20fc75f8073038e29bc52082bd01822a1c43f944081831b4c0ad846f193e289c0f78b770182157c54240738b52151403941c78202007e75f889516090026130812b0f3e071c41f8841055a25445478a8b151a29bc356800914823afc7b385490f2e3d1caaa88ab0b7622e447c801f144e077c8164009801216a441c85bb0832282a004ca8d151e15945458323150e03dc00485bf0832035a004ca8d151603dc18b86ad1b5e2a14b70886703c60022191c6ad0eca03dc18b8322855b071c1568841107e071c130812b0726486444a83eb0b5216ec2a28419161e285450482c5079217fc8f48a1688331eac1a1892c87d722545794393912a00fc9448603156229cca318aae855b225448c41e389a20e4a0e3c2610256071c92a81e3055a2a2c5208ebf2dca2a12156d255006e22544cf9370851b1cb441241e384c204ac0e39255108200dc4cf82ad01ae1c9caa941c7907e21040e381e3151e2a2c5208a6f0aca09ae3278241857a42e20f1c83f108200dc75f8565112a00fc0328f5325561fa20e3c12b04c220fc42081c7151e2a2c5438839144e193c36381e307822e3c18b80d707d626744b388a90482370c91041e3951604ac1308a270c06159401f8037171e0c5c06b83eb12ce09ac2c7888108de1d4465081e284d7113422c8a850abe1b6c40687c90d3a06320e3c895038e2ab4aa08a2e838f21040e383c914e628942d68986838f20fc44a8bcf112a071a130c83d051a2cbc349812b006e16bc130884104d61e9441f85650832377427844198e720264436837110820b8c01b8fd50202074c6cf851c84c30a343b48693006e21043d28260851b20f414643259516110c542428d908210647f5841910820e841928419107e21043498037051a2a3c5378a8d0aca529a146c12b051a09ac39c841910820e8444a9053188e10fe3a8834912a50a3620c884107420a34192ca5914ca298c44a915e861702dc46a428d851a0c9401d428d90820e841468693006e00ec44a88250b523ed4185441990820e841468693025600dc21f8a9714da2a0c2228ad31faa04040e98418888b0c946428be501a607dc2218aa90db612345f4861d2e7d110e2db86c4887f00dc21f873904d61b4c6b58c29131600ec44a8825033b16a439694b1033a1784626443f931600ec44a843f14c244f452d443f912a00dc192899f27d510ae6f48cb888374744524428d907a0a32163c0372cb90a36420841b1fd60a3444a803a851b09ac9bf812b058e210439c842b051a0d22215c0370843176c412441b82560b1c4208fd503a600ec1358073160a225454181010833323c52a40738e7216a414085db0abe0d24060917d136201ca1becab91b662b72163c2c7006e21041be8ad3073a2ae45368ae52d762a0a1bec895151620e452c8e65144d0b1e01b82c7152e2ae45f08a6c858f21041d0883f179e071e4758aac82571e2c1be812b038e0b1c2e08b2f0b1a20f41e884f1002e1d6c200d0d30b950b1e41e82c687c729e40b28a4a858f0df409581c707a221043c58037058e10041f1920d152d0f8e75f8418858f071c1f1884106fa) (q (ReplayFast.packedGroup 6 0x156c2218a28803b002426281c1003a2924530807f068e19c42ad8b77153900764208009098a0704701801d149a299403f83470ce2156c2218aa0803b1b1c00484c50382380c26f83170fb601fc4da8671147e13442ad8565148611640af89ad08b200242ad81c105920b2c734800f0aae191c29b864f001202ac2a4866f00e60074660843d22ed137e0048b8f09a20f4c2db85ad23120af453892ab09bb0d1c11644d18012070451e83470b6e19c42ad8a42898b13145178a331442193c2b290b910824f22262c4451c0613145658a170d8e0b7a262c841088a380c2628a051426282415e83d2898b11140248e0309a229242b285bb017a1314686899f111e2ab40ad846f199a00a2268c4450b762e3a256c4ad0b1912d625a85ae852b0a5452a44cd944a5a3453c44c5a432209a1e9c1df0d8e193c1e99554896f00241a08093075601dc21982b313c105060a0804a896b13c432a89dc827f050409f804a895b40242d7449dace22d7a24cc00907565b8224bd0730a15124e3b48197832e13ba23bc33701ed026e004809b0b5d112e0dc83ef08710f8e2b296c0876b0d4c21b43779e660b8a016c83b00590ce64aa95528643288cb468a6283770d340dd80c9027109c68478c6c84c325549f54165994e04b2073c20703963522065cca7133900b601f80cb02ca2bac130883d15ca16ec2d685b7143e2ae4554809115ba00b435986551a6e11bc46580e714da080451d4261907a059406585bb143e16dc5548a3b0b5a2ae4004828914aa2b4c575962315c9059606585a900120984420803702ca01341da847707a209c41a3892d1e1d09c601b803f10d611144498b0b07c505960658261006e002441f8841107a00fc19081c104e2112c8c4847707a20ce41bb889302ca28f42b2919088ef00dc01f881307b6224c0b293e28897112c00443db8b6e2a8a138c2710f690c860658261006e210441e828110d61cb444983d127a60c841ec85bb140d098601b83db00120ed413081c1068e317407980950e96329cb258f252535098606583db076a11dc2fd849310820982249c00926a20d0439385d888ef032c435889307b61ea422a844527d51156004935101260d043cc8b132d0606fc9b34261888a21ac449803f04c216ec0b28a04876b032c004803f05021ed40e0834711261e6442085ad076a2912222d3d704c90f6e01b883d07b6131c22287db1bea2b345338adf15ae468451a444587b6131c0048377074e1112225c34d0f31111675a8df487b700dc41e87a901960eec3ed8df50fb61ea45668a6715be28d4527864f03be0aec1e9d71b17190eee0048727074f0d341c9c1c10f310986449803f0c59032e01b80cb107a210441f8261074e2bac5728a8315ba159435983bb009a0e4a1ddd42314d90e9e0658261108200dc01f83a7009a0eec449838507c50eee01b8ad7149e28d403f968c874f20f4130803706ee224c59088252cee298a1bbca6715be2b5c7248a34867329f44498320863f2d2451d42678d963d9a130c0cb04c22bac01b826714760134366839284cf09845368aeb006e28ec36683292aa50986065803704ce0c7c1e8804d12aa0e9c4aa803704c10c7e065826707a20c7c44980cb04ce0f441bb431f94ce2a8c51a832916ed099e065883f108220f401b803f0aca0c7c026833904ce224c1d381650d9a2892133c07f05f200fc5598a7d0c060af40ad915b2aa611bc35489552b9a1a7c64f852120661d445d48881013a099c1ed80e3017a145219cca4f14421b341d3404d80120eac049834103da23f40df804c863f032c41f8565108200dc1dd8a67156629f419c831f2aa61aa446b8e4b02b50eee41f8841107a09c644988ef0c062ac41388a728673002441f8ab3149e180c1d58339162626c466381ed18e90ce600487450e864c6c66340cb907a032a130ca4f025701fcaa940cb8256032c5758ad315ca098456e84450e0e002404981d307a509860658ad315d62b94383864f0d7e04ac130803706720e4e52a8b412aa50ce6569800907560d046e1880515521134246900d167e1e62065c7a901962b344498af2819700dc225812b04c200dc01f8adf0c9e0ce456b80cb149e01fc07b40cb801220fc1a0856501961fa219ccadf0c9e00dc19c800926a2024c05781d3072619ac0918705162504ae0958ad315ca29b401f883f108209d4541412b8256224c42093150256224c83143938d521c0461f4261907a0e4c263826115722b4c56e802d15ca0eec222ca5508572d0407b43bb95d61c1c8338aa9006e00241dd87b701250eee02a953c8673293c03f842a84c309841c984c7006e20fc1d38acd15662b5c1918ade84c30e4c263803704c21f6caa942618726131c01b8009107e09841d38a6706720cac02a8a1887270eec1c98aeb15a61afc52a8b412aa90e4e1dd883d072610ac1dd8037088a112e4499644888b01fc5274393959a29244208392885700dc3af43bb80120eac1dd842b26a2024c1a088fd037e07049b3908f00925a0c5c28b1311a618ec31e8c4f09161332215c3bb0012015401b85c684e3224c3aa82708777002441e83ab187e10ac049834103a611141dd8ae515a62aa43838d12888b30fc5668adf228e2a8a215c93702560eee4498080825704ac56643b582ca29ca1d3c89326710e4e4498e03007e0594a6b8a77230e) (ReplayFast.packedGroup 6 0x82a04dc063005a172c004801d107620f42d78053006e210402687a5107e15942cb8ddf09e22cbc17183bb20de15041e8832707b225a45898743178206fc17e80d3110217fc2d38647092a1582031c00900a60eac00e8739048a2c4c4d882b303da346407f405f8002456a029c009003a20fc420883d107600dc02f802d0a3a16bc59782e312d20af42b280530136165c6ef83d909e2018c0e08cad0a8202441174063805a007441e85af006e210417182bd107e159404d85971bbe13c42f1850b00c6337c1e88540813700241c3883f005a20f441d8b2f12d2026c0e08347086a0f0465387b102e5026e2f1801d107e210417182bd107a142c66f854100c60f4425a40638a1602f42f1883f0aca0f0a029c009003a20fc02f802d0aca147442082e3057a20f42d7803700a6165c6ef84f10136018c5e0813b0122170c489413b907600b4597884105c6014c2cb83d9107e20f44b4817280c700240e0802d107a16bc01b884105c60af441f856500a6165c6ef84f110762cbc1ec896910da018c09d822f8b862e6c4bc413b87b205ca04dc05f005a1474029801d00120d6404d8bc1037e0a52029c009005a20f441d8b2f12d216bc09d81c1068e0a546608053045e0f0412c42958012219c2554259801220ec597883f10da018c04a8c5d02e508be0048b29082104ee41f802d10820b8c15e883d096a002400e802d01362f040df874510ce5cf409d89130a5a05c60b884372486431c18a859b0d4d05c61f683071e2e08642d3413b805a142c05e85cb0666007441f856510820b8c15e86d707a20a0428a409b8a16172c42082e3057a21b4039c3711fd1018e00483ad003a1b5c09d405f8012007441e883b0e72091402f85af165e026c04c8fd50da64fa403996ef03dd017e00e80090e72091401b884100c61f6c02f8813099a10140b8812700e5017e004801d00c61f6c39c8245107a20ec02f8127052a08bc51494bd146108be00e80090e720914093883d107608bc40085b71552296c7248a9e845f00740048739048a08bc093c40518b235aa02fc00900be070400e80630fb61ce41228037107e20f40938cc11e4616a42e1856502e20c841178a3314565a2c518422f806e5a3405041718da60ee202fc009003a210403187db0e72091401b883f10761cb41ac822f10da330402f8073099a007439c806306b208bc43683710fb600dc0b88a21081a280a117c01d0e720024420883b070e26c433882b3037218f42198931081105c6004801d00c61f6c39c8245107e20f441d886d1982017c03982950e5a00dcb468a15153e02a63688d0c80e7002400e87391982157443686d328f61f4c10c842d0631018e00e80090e72091404a807303820d1c62e8e69136a19c42ed800f0632092c35486d300c6029e03f955480e700740048739048a1cb4222803700e60e1c4d882b32d12029a031c83f0612018a039c01d00121ce4122872d088a00dc41f883d107621b4660855d00be02a418c842d2d121f4a02fc55d0a5a148c79181b9085a54a42ea401d80e620f441f8769006e21042b284af003a01cc02f8037001220f43d48769002e13bc6a9809280bf007441f8009107a01cc2d7801709de172c41d84b3165e142c02f809b0b2e1594393906f0a82262c0f44073803a20fc004802d107612cc01b807315a6284c1178a6100bf017c0b8422f8b7628bc19f856520de2ab4117955282e30024589835527d212cc049834101725a0c4f0893c80e71fb4004801d005a12cc039822f04b23ad40b88d0914050966004805f01720d545894171803a00b4004883d096620ec0b8805f171e077639381dd0b76285a0eec5bb143e281c7248a1482e30074016800909662c4c4b381bf171e16a480a872c817300241d584b700f60fb410c81dc80e700740168009096620fc41e83ab050202e412c83171d6a0cfc177805f142e01cc5078b1306465a0c0b88691142902e600e883f0aca002401684b305021fb441e8841107628ec5198a251456193c6d68a23096e0d0419183ef194e28c405c88a9093228a212cc01d001200b42598281171d017e2fd8009096612dc9a8834100f6329c9b3908f29ce017c3bf90b6845f1aa490c8701133d007641e801c833b150414085ab0cca151a00ec01d005a13bc28e84ad0b95007641e801d09de1da42d780170a3a172c004883b165e026411783330a16156c0ce422f8b5e172c0048099068a057e0ef82bd1e52330c2a3855b0a15007600e883e81731aa490c899f22fa157c6c0401d803a057c05c883b1475057e00e92e8817300740318e030172096415d807f07a502e6031807f04b21b1c03195550b7601cc42084de80e720ec50f40639286295200ec01d00c628bc5198a210c9e0f8a031c01d05f21f6c0318a49159601cc4208a7681570d4c00781b9086901ce1ec8e49159201cc055899f1ece2a72055c5cd017101ce0248a131a1a1aa44cf855f1b2a1e9c556406390820024701801d00e6070417c87db015629ec1ec8b8f0b5220044d080630bfe496a055c2f9231201cc3ed83d3015502e600481c10ab6157c36d806313620d547d140ab85f21f6c4378a3f052a0f647328be50b6e16b40fb8a43148a08bc05c40738156210403940aba79a2932039c2f923121f6c1e98a050b76399200ece03001213140e0801d145e288c13283470ce2)))) (q (q (ReplayFast.packedGroup 6 0x184453581718aca0f120afc6ad027701fc9f54123801200b403f801d2686048c09d86ad155e2b742d6806e827726341be4123805a01fc004801d15b620cc07b4053805a00740918053111a04ec35693fe827711144c640538012287400485bb00a5048e56e8a1f0d5a3432029c47715b500b6004801d14a6295420d888d005a3efc521402d8012295400e841b005a294c02987db1319014e004841b14aa294c02984dd1d7e2632029c05314a902e64468af280a7002450285bb14a6223420d92fc805b0024529888d108900760049343005a15d428e801d0087100c421884701310076016851d003a010c94c86ef00a61f6c94c80530b2e002427793432532151c2e581df1e521b2400486510ca615d415d815f03be341439182e080a700242e1857501e6025404d8c5d0bce174469d85c0808700b4597851d09de15042b180430fb6165c02980090b9615d4737807190960b8a029c0090aea1da44054043801200b42a080430b56151c36d8575003a014c3ba8849235630d473485d113f5014e004802d0a3a13bc00e85cb0aea4d0c00b80b91cde0b8c03884c30021010e004802d0a82147400e93430086014c37781230fb6165c15d85cb00121bbc2a3856309de15d436482e50276194c328815f044200820afc7251a0904ee004854709de1b242b18575268632fc68e885b032d048e00485410ac615d409d8f11024504ee00485750ba2170469d85e71091048e04a856303820d1c4da812f01de003c2bc85e30335014e021802d0a82014c5974043801200b428e84ef003a4d0c00b876900861f6c05c85470b961b240cb40b9801215d42e585cf0ab601c42f18176808700240168769002e1474277801d2686010c10885ca808715042b18659008600242ba85cb1cde0b8c03885c10ba2002458c857480e3156c1a3808f07ca23140cc402d803a00b407f89430efa02e42d485b70bb6555c30d8ef514b616841e080708173250c07f807f017103fe3be88430db617342af86c30fa21f24b9d826f12de1902029c775109223d4753402d80120074029802d0b6e03fc94c8aa7153a2aa444692d3145103fe00485ad10662ab455c888d25a628aa016c05300fe00b204dc6110b4100b604d802c817300249a181b4813700249a1806f047100b6029807f0059014e00e8a5500a616b42db8a452532290a029c00914a622345248d7b144100760049343003a100c4a18843108e014c2ba8099802e0b8c2f38d4e80a7007420188471086250c2b28053050a111404c8a13142e35c450140998f1a343453b86c71449014e004964d04822a0200ec0530a3a142c00e859709de458c2e5401d80a6142c00e92550a8e14744bf84ee80a7002404d805315a22b4c509888d11bd014e004801d013242cc396809b00a61f6c9a180b901fe110c50640ff8516223451d916314d902e600490b3268602e204cc00900a61f6c9a180ff15a22b4c04c8a1281ff002404d80530fb600749a180ff050a048c2d4872d0b76123450f827b111a44d2091c00902462b94536864f057642e42b28611201a3a52091c0090fb603fc9a1806e81ff00249a18a6b2c9a0aec85c85650c22403405cc443154d026e00480530fb64d0c5298a55140a026644685bb1049018e308900c80a7007492a872d001249549a184450369007600e87db00a613bc28e850b0b2e018c2e5407387320ed2031c2bb1351014e004801d0fb60a049a1805315a201bc5694053803a1f6c140827d0012014c00e87db05024d0c037828100c600249a1857104d1018e00492d480a7002400e87db0502294c2938a54803b002400e80530b8215d4277851d0a160e2419780bd19ea172a029c00905023afc9a185d1104900760048281268600742ba84ef0a3a142c2a080bd0b96014c19982e50eea151c4548ea70db6157c65384871e0246ac3e4820f185625ec01c81450372069c5e3861680a700243b485410a1602f4277857505024d0c2e5833305ca151c36d855f00a61f443e482b312de057c1718bc71099014e140917d07de06e459386170e9e128c189402d80122b445c78a38803b0a04222801d005a08e2026cad31cf628ea016c44500120a040168ad1032a28ba016c00905022e3c51c888d17b500761408a49088a2e3c5104009803a00b4029883b0d2601340298009003a00b441d869306820e4c00e802d00a620ec3368659007e00241d5869306821ea427787dd1b86151c24684550b7e1e64318859e80a70074029801d00c620ec349865900e60024049c3d116dd01ce00e803f0cb2147428580bd00c60f4439680730246024a039c01d007e172c28e87e100e5024e004801d0cb21a4c1e8802d10da1d145e081bf122605c42554063803a00fc031850b012600b400e80090cda1f5c36f409390760074349803f00c6142c32c8b790011018e00e803f0a3a172c63484ee805b007400486e900c600b41d580930682026439c86d303da21b44ae89168133007400486e9005a018c41d8659096e0fbc8be80b880c70074029c83b0cd900b600e803f0a3a002441e85af0dd2172c41d866d0cb22cbc92a8099012a151c9f48c5d0a16540c2778fd50da6089477d976722490076004805300c60e9c00e800900a6018c016883d0b5e0eac01b8841009a1e9441f85650b2e377c27883bb10762cbc285906f0a820f4404d89b110ca) (ReplayFast.packedGroup 6 0x2447b4259801219da122c0090cc50906004935484730024a35422f80125192115c0092705088600485d0841700246e84203801241320fac00912e907860048ae283bf002453541d9801215d20dac0091529066e0048a52832f002450e419580122ba20c5c00915b5060e0048af082ef0024553417380122ada0b8c009077904ee0048ad0825700243a34123801228e208bc009150103964c68ad2817f002405f40e380120af44238a80817f1ab423c40b78ef21f243e585570041029e3618d61242242fa039c00913a228e202cc99f1ce9011e0df80728087157c36d8456805b002423c40218562003a005c55f0db61f22002c009001613bc2ba80050b1a1c6428e9343004219dc20185e700b10086004800b09de15d4002858d0e324d0c01091350805008600584ef000a163428e8009165e15d438c955b001215d4605819080170024002800b26861ea40048ebf23e1002e00480052686002c201802115a22b3444c8843269a44d2010c00b128601fc00480050016210c42384030aca250c010883104d620b2010c00b108e210c20180050042179c47d402180121202005c009001600149a1807f00422b3456987a91be900860058005004239ac57581f5146900860048677090100763d493ea80170024002867714aa00240028a4f1492294c00587db003a16ec2d68a05148a252c5968a3e803b00245da8a52801700245248a53000a39ac5274005800a147400580210fb600742a3872d0b5615045b78810803b0084002851d102200240168021000a1474277801d2686172c18b84f10c9a0ccc285822d0dcd00b6002851d0042007400482bd05c60b3c2ba884b0eed00860048021000a002c277851d2686010c2bb802c8087002400e800509de13c428e93431b1a172a016ccfd0b9500860048005003a13c427793430016011c28e8021001213c401685730aea2d541698862805b002415f82c10aee15d43928667004a0e4416d40218a3a13c4326935903be172a005c009000a13bc00e84f10c9a14749a1800b0a8e1bbc3578043005a00843ed82d90ac615942a0861124a2018628583330b9500b642180171349008600484f10d5e19342ba85c50f3e19b4597802d0ad2159c0108b5703b222b403081e1014e17bc46040618722528a010c0090f3e17142ba8b2f005a15942b185410c22159c2b480bd0a161e8c78d8597134a02f405f87250e4622ac01088d904062f4c17d818b01c900b6357864d197e095c334857f0bde1c9405b88f116ae076401640438d5e193402182cf0cdd010e3f3857f0d5e0b5c16a8f6280170024002851d0aea4d0c021800a80b3211c0bb4057857a265a005c009003a0014278851d09de4d0c336800b062e1f6c02b8d1b0ac615942a085bf0c22151413d809b1e361214244850b019e003c1978fc907da170202bc4f1008e002416782c1057e19342ba866f00ae04ac012405780121f9c168956b0ae9002e002801d09e213bc00580478d62172a005c009165e19b4278851d09de15d49a1805700c2011c2e8805900160e3c0f082dc80b3002412b8574801700242ba80590aca18444d0821d0a16178c05e800b014f15a4012857a808f002428e857501c600242ba864d0b0e147404b85c5008e130c68d85690ace230413688ac808f0024250864d0aea171449190430b0e22ac45c89b70306400c2cb84dd0a1602f4661811703be011a030c009268613bc28e80570aea1f9c15d82bf0582165c05385d109ba142c05e857f2ad60094030838f05b5029e004851d09de15d405380e38e4a0e3c0f08ff2814f002427793430a3a2cbc02b8009268613bc28e80e30b8215d48ac85e30bce029a071c0090576165c16082bf0fce15d426e850b017a15fc04b802480af002427885750a82158c07185d100ae048c12b89db0e4a016609189db00b2215c1364123816e3e4c42c94a280b3276c01288550af1015e00485750b8a0afc160805908a608ac091805702571c944ed412388b6114c460802113e1038e2a08563165e19b4278864d1f22248482186e70ac6171415d82bf0582273c025859308a6408c07140598ac6408c285855b0bc6373a029c0092686554a016c059117a243c452854b08a211d42534005801200fc00e9343005a100c42185651b5e00143f48943057a211c53b40058012007401688431b5e250c9a180532ce2001414281230e5a176caab88470fb6204c334837f0aee35d2091c94300fe250c01f849c800b0024b388daf0806159401f8aa715b62b8c2db96e721e629ac50e955726ee1d9c07b8ab72752181419a8005241d014e00e9219001200b44218053050a100c2f3855f12864d0c68681230b5204ac30d8847043a19241ba896f0276555c4d081b71ac6057e0198931001d04ee6a78a08825700242d48843050a157c201828119d6226c41c847119e20dd44b741238256250a029c009005a210c4a1934315c6014c4238a81057a0f4c51c405380fe250a016c05315a600740169219001205cc56840a78c220872029c02d003a014cb3880a7024604ec4468aa90b6e10aa09dc0092686007401680532ce204ea091cadd153e22347df40a7801259c455385b7014d014e00e921900124d0c00e802d00a6048c0af807f02e62b7432693eb0ba2268426e861102e229b20b9c07f1319057e0048adb0c9a057c2e889a109ba)) (q (ReplayFast.packedGroup 6 0xaa607a822b00de0ae41da898c80a3292c0288a42830f03d4115818703df106c56e418781ea08ac1e280f5000a08ac446806f0b521cb40e0898d0c8a1aa42ff80b710ee16dc4a9410d94f20ef453840f581ea04341548a54821b061c11080f526fe11d42e680050dc2157c0d7810d022d06be115846c830f03d400286e1045602dc2ad810114aa066c52293af140904060808183252a2a0a080c28102020af4037811b831605cc0f086552489040608b8a09275e29ca07ac005006208ac07080f514aa066c51f889d148103d600280e1044200c407a82ab030503d600280e1044216fc07a8101021b1b842af818b036a08bc1b9932b082e0a7c0d486430bfe41b40f0872b0ef21f2a080c031000a038411082aa81eb045c53c81e31ce903862df855f202a19040df82190e92030615884d68063213407a851d000a030411580310bc60c240ec82e306fe10ac00a8862806303d401880758a160e5c0ec403181ea08ac00280c10a3a00c403a817f03b20b8c15e8b2f020e095c08082210b820f24883810f01c233a2080c0050da610bc0418455197901d617180630a8201d42f18cdf0a16046c184407580c6185c0ec81870a164e142e081b90e9d00c607a81d90a3a0b8c00280c10da608ac01880750bc617dc3a490830611038660e852b227d01d6060917d01ea2cbc00286d301c2142c08085972356003c00286d30aae30a43098541210a165c35080750d3e083c2978491029a1eb40f7895e81c303d4060917d0a3a2cbc00286d3085e038400791ab0b2e040608088d681c307642ab861310921b5400b822112d500c68be81d905c60dfc59786d30d0e19843cf8fc50a8248ec2cb83d9210a3b7c46b850b01c2046c11085c10d8200c42c1810d0735061e2af81d9165e046c2e682210b820f240878c1d0bfe4fca07ac84d030e06bc55c80f50843088403240f5830e060c52a8a8306fe03d42109079143d10860c380050182046c18f41af830e001406086d30456018c2178aa9143e1c3c51d41878182061c0d782a9948a1b940cd41af8336223400286d30456018c21782a91049061e060822b030e088422d8421036a05cc08b822f06e6043c6748bad057a4cac20b852b11c606bc6a58196835f041c7a281ae8843116c060818704420014115842088eb08ac204442188421b4c2af846da762209441c83c9265633a414f875121d225aa22dc0c1000a1b4c2178063030e088422bc22b051910be2e1842e830f061c002845108a511561a381c10312032a228c6d30abe22a4626800f0372185c32385f706261d247d1411b8abe26842ad86170bee0c4c8be811a830f1144002822b111a061c210445188a2018c229c17716ee048a228c0050da60fb421ec0630b521cb4217d4b101da026a215c6d31a461cac9b688f31e75107615d93f488370ef45544411931a019435d8a2a88130a0441243bb80ca2aba060c84d01810e464d081c10ab6184c30b8313112e003a13fd0f302ed0306002822b01822b74597827f04420e4213fcb2f077a2aa41dc823791422ae2060c005045603040ec85c50a3a13c417182bd03fe0eec2a384090a82158c2d5847b220a095c42485af002a1fbc32a89910df609fc11b89f700f222aa204c6110456147417181d906fe0af4208840918e6142a204c4f10b863c6c2048596882318440ec837f057a0f642cb925120f2142a204cdcb0b9507fe0ec837f0442170404b9385079233a40ff84170b061dc438d43bb857a13c41dc837b0b5e195437340c181820eec204440d84422092204c5db045610240c590fd02ed10262ed83ed845601ba1ddc0c1000a157c37083bb04420fb4202c06502e50fb6a6e800504564ec441285a9050220e41e4810f19d210542ff8751053e081494743bb84560eec1f5c18b057e0f96aa983e38d76048a1bdc6e10abe1cac05b84d70372185c159837a87770014115888d030f157c41282811342156c2ff85f7062621dc3a48751030d0dee189864681830dec060822104dd03061bd82210182292c520822b06eb0efc51040c186f6537411086110b0a08ac06093eb071e0dd456a8a8d299618cc1dd40c186f6537411086110f3e08ac37893eb071e0dd454681ff01810dd61ba86bb1446494446f8a02877707fc588437b800a0ee41bd819b1496290c44683ba86f700141dc822b078a00141dc86110456223441285a90e5a0dec40943b98c2208741dc85f70e910f4e52183c78d7226321e2c18b078705dc1dec6b924990eee35c8fbe8773184410e84d705660c4a1dac6bb0d7228a21d6d3eb104a0f1c3fd85b109fd02de39580b684bf097c5f389d31dd623221d5cd2313723cfa1d3c22b10490e4e56e8391952e0efc51d438f94de0fac53c418fa2be41b40c78cba8713182443d4375963e1a2446b400980120dd21c3c009297100c6004803086fb00244274355801217f21a2c0091289022e004808a82070024081433580123042199c0090c290c8e004874c8233002408c4321801247f218cc00916590c26004875c860f0024b9242fb8012214a17cc0090a050b96004841c85c30024b6c42db801223fa16cc0092b2d0b5e004883685ab00247ca42d3801256aa168c0090dd90b3e00495fe858300249c442bf801220ca14ac00910610a2e004882e84fb0024416426f801211b2136c009085d09ae00486d884d3) (q (ReplayFast.packedGroup 6 0x1b4c348855f0976227c1fc8fdc8187061c0e6822100a2023400280310186040e08189fb03b1040e11585db2c5d030e369855f1152173445d84bb01de0fe46fd8315133a03e448580c30206257a0c3c08d039a08840f7803104560974157822f030e0822117c22f179e05ca12ec08d039a08840f7855f0442023400280510da600c41578345045611b4104d1090b8107be9bf8b2e839b02340028051039a07bc047813107de06e404286d30ef6083c48a8f3b12be0a8c02387bb0d3d07360028051011a023c09881b903de0eac1f780850da6206c9409231056601b40a381cf041e07343dd91d283df0014028803108560df20d3d2f9030504c6369917d247646ac9b5852d001e124429d90c90c8219243e481750e91023e0e08347136a04c4042808e82631b4c8be800f0d424dac2ab820f09221f24a1987490186332208fc11f111a066c15d81de824f060c11c811f911a05cc0cb905b03bd02360028051011a049c09881a706ba092c08f81ef0b2e08240ec424b87f222ca104c5c120fa142a0f7c00500a20234110812702621b4c0a88456834f0014028808d0442049c09886d302a21cb4115882500e905462af85bf091a49ca098c61d01061b4c94c85c3036e03c40d68095026232940bc8644824f043c00240a98da612943e6408d800a0144018810f018202a4046850b0e5a15bc0ec408d800a00c4028810f015203040468a551552287c68686d1147502a61048126811b001408780c1045602a40cd8a43111a0232054c005021e187406081b901061b4c614822b03de0d4c0d38c570756054411b835901560dc41cc92310aba5a440548749063902a612580a902ed092e4468860846f03ec6fd85008153065c054812284131cec30e80c101061b4c61481610b86471c0d384670f72329c3408f070d4107be002810f018208ac369845300de16a4409970719ed049e30e80c103721b4c61485c3034e19146538126821f1b4c614800f252e317c62685e11e250146018810f03b21474028822102c7429c2e04051821e13c45978051006200140b185410c06162c0b7c1d90bce150428e84250dc2157c2788b2f0ab626840b783e9033e212c2d780170fde52bc32a87c900b607ba0b7c9a10ab61b842a08b2f0c0613c405b85d50b5e005c3f7824b0caa1d2402d816f11020f040f7c36f046a1bea0b1c10f09e214740ec80510062001408081630a161cb459341638202151c4a585970b96080435e8208821f043c0b1818314aa2a5c11090a70061058e08782210456058c52583751481078e35d8a02835f179c63b4171914e065a0b1c10f044200c40b1818b214e2a320b1c10f044209bc018810f0442263435d90a7144d043e115810f15ba08dc0878add000a00c40288101155208ac1de410f80a200c400281710336292c0d78a4505ea290c0878162835f066c525800502020f4a0b8c22b006205c41cb817100a200c40d783e9034e078c0cb827f0315078e39683ec834f18740dc85c301e240f432281a70aba05bc1aa41af82e208ac1e2817100a20014115888d051a07040a182b1269230643548e7482e301440188171000a040415f818b04560f92080c0c1020105c60028051006222340b880c10776043e060810e82e3223408083bb02c70404087c88d0821040637080e1021e01241168101246210a4973410f81c216fc370855f09a616cc2448355001e0ac40234101934207047e5821880a3040428e8b2f09e20b8c0ff810105c614742788b2f00a200c4087854702c621f42a04163857a13c40d78b2e821f06e417181d90a3a0af427880c10a82179c66f850b0ab6268400481a3034a172c3f98597068e332421a817902e104362f38d3882030434080818b044208ac1cd410d82020884155803082030144115810115ba106c56e80c1046d040602881010336292c44686e5148a03045d58a42818306e42af80c082030144018800504560434087818b0786043c0dc855f01820afc0b9818b0202178cab28cdf015e065c2e689a10246068cb478133068e077a080c1b90abe03040b986e10ab604040cb872b199e408a087c88d1f6504360dc822b022e2234086855f2762030630e85bf0c910146018805103b2171428e8b2f05c60af41bf80c1044217041e4810f129a33a48449013183a105412e81630a5622f42f58ca881830014018851d0182151c15e84f1165e21f42a081af835e172c04a87f318ba165a0d7c9e303b1046e00b886281830af42788b2f0dc207fc05b84b480a308ac0608051078903d648081de80a3030411580f500a2295207ac0c1045607bc06080f5111a178c6548a79078e29c2060c00504561b8406081af033605cc08d80b70841046e08b82bd0236060a0d7c0c1035e29543728a44835f030411581af046e2b720d7c0c1000a1b842af80f50bc600c4115888d035e223437080b7020226842ea8d3f0495030600280f50bc600c411581e303062954541837f0182090611091128183060c1bf8d75017a287c43189a10e0a030410c41e3800a08ac0f1819b03160904110839b87c64faa120c18b0dc202dc1f18d0d032e137412041e381ea178c0f18a4b131a1aec51041e3911a32a453c81e313190e5e0c382a9831605cc17a8176830f176c03740f5830e088407a822b05522b74b1c8aa88553061c11080f504560aa40c5963902ed) (ReplayFast.packedGroup 6 0x1d2c6538f0e829f01fc071411b8bb64ce2084c61124a1041e5a5814f012e22aa071c08f04560a3a047c01504562b5c0478a4e813318341ee887a811f01fc9a04051ac764faa00ac01500a220a400a8ebf00a30054132805100c34f5c4b8851c80a300543ed8051011e0012028c0150fb608ac03084031086250c0288ebf106a170402b85af065e1954285955700eb174c49d405180c2250c00a87db00a2099403f897080c3005404c851d00c2026428e8015102201d404c8541002a038c27882650a8e1af423d8b2f020e04242d7410790fa2122071c0150fb60c5c00280990a3a0764115855b0bc6038c171837f02361b842e6855b038202dc1bd80ef001204cc40d88ce81c7001404c80750cda05bc1c84099813229540cd888d00ea2914525801504ca1aec6d1409980fe005203ac01500ea1474408851d002a1f6c18b803300c101d600a87db062e3afc2228033845a2dba00ac005002a00cc03a877d0da6221c9b580990bba24241f883ff060a08fc06c849a81330054019803f0132001403a80150efa4dac36980ed215501d6019803f002a211c03a86df2aae174a04cc84700e900ce00a80e303b200cc2618843002e026420140e3802a00cc07181070302211c002888703ee056c1054181802a001411f815b0bb600ec44d83a682b71df49b586d3121208fc087c49b2bf21492083c0e304560fac00a884701c60054019840304560aac44d82d7107210fa071c01500660014423810f01c61df44438ef503ee093c10540e3802a250c019810f036a211c08b837301c6186c20180050456062c6ba83bd017a05dc16e81970dc208743ff81d3001206f4083410f802a211c0198943021e06040ad862b0e59060600a88470c36250c093815b874e226c537878d1415049e2d4872d0a8a0b12087c015108e00cca6e84032aae444c44d803a820f1d24721806c81430efc0914033802a250c0028033020e02840ec85410b2e015c0938887143607dc39e8efb021e0bfc06e850a824f13c4093850b083a172a093c4f1108616bc08f85471b0a172a050c107006600544a18005045602840b981df024e062c44381f71b8a1cf477d810f05b5049e4998177023e048c20e81968143041c0198015000a02843be86d3110e286c6b087490e7a06fc77d810f06b21f549178cbc821f1df49b58d610da60a8c90881268143041c01980151286210c201822b01420a040878aaf14c6285451882bb017a03746868cc3044e044a087c565021e19546948a070952288a087ca17095228ca050c10f002628c405081278382157c2e6855b19e2016c0448436821f047c2ed810e823f07042af85cd0ab62684678805b0c3e5cec4829538821f0ed4aa9410dacbe4daa083c0151286210c2018847020e076400b82e306fe02662f38098820f041c00a80051ac2043a083c015000a040c06d822b2aa60ed454f8b771461040e201855f01c2206c5b581bf06a9036e30d8c3b011a16a4396859f01820a0a061cf0716990266115886303b1023643f8142806700544a18843080608ac423803301320762019c01507e20014019877d0da62422019c0150066250c11583eb108e0144140808d0f1a026e50a968d1405023653c8a0909522892028c251068e07046554033802a0fc4265861b006603040c04031890a391200ac005045600543ef803f0cb21a4c33681d90a3a2cbc11280fb006208842e084c3021a1b4c2e281d90cc21e7c426809b085e0b8c2d4850b079202f404b896b0afe005c284825b0de2036a018c0150cb219b40028693044a1874369803f011e06e41f78c57046e01d200ac031002a0884028818314aa429c54b4051802a00c408180150442023401880510117088420240518456179c41285ad06650056018808d002a060c52a85e7272a0054018808d165e2ae400280510da608ac51d808b0bfe26845a4408b9476060c59785ad0bce38cc5bb846f1552157c14e40158186023401880150116076428e850b2d921502045c475023e223443a8173032e41cc0ef40158116030c018808d0aca0144343800504560eac083851d0a82165c00a85af0576180c09385ab22b644147fa87e90cba037c71b83df1101049e0ec82bb0a82180c89a85e70a8e26843f4865b0cba049c44082fd18021db406f41278cba196c2a0860303b20f0443983e107be049c29084db0baa067c37e8863046a54c2093c0df03262332083c0050da608ac0838173057e048c0938b7702ed049e2af855b0bc607340ad410784562234412888d038208ac2d485db0cae5a7c80a85e30b5a2564522809704be2fac42e408b818602340188127020e061c11083a103de022c081c1d904121472045c4052312040c1f686030c12181c32b8a73148a022c1858b1e824f01d40d38281231208ac412888d024d061e00280510856030c018808d0da608ac0c38183165e2ae451d85ad0bce2ddc554855f134217fc71981cd88de0a720c3d1890aca08ac0c381cd03b214742a385cb05c615042cb85af06fe0f642d5945304ae3d2c03c88e0839b176c1f68452830f08ac4d0855b0bfe178c0c381d90a3a0b8c00a8d4e830f4624115810303ea066c08b8173057e048c11c81df03c23e4c922865b0cba235c8468c011381040e115806f111a195c2d68d5714e5030e0468051006200140e68221030e030c1ae80490206))))) (q (q (q (ReplayFast.packedGroup 6 0x11846538483099d063e00280e300921b8403d87490bae0d2426b84650562133c7eb839e82c7058c0bcc005068201a40df85f723ee06246534163800a038c02488490dc201ec3a485d709ae0d242f98465056211a428f85350f39038e00283410dc22842070c005111a1fac016898d0d52058c070963b0512038c002834129e20446018837c81c300140b1898d0d5200b40ab818f00aa01242df80e10abe02dc2d984d502220d5433d817927bd063e016802102c700144c6888d0fd6058cb1d807100aa038e41280e30d6621aa0c0c8231469058e4c6802d0772055e1da8a9f0da228c2018c005068216fc2a28c6d1afa1184018859f091e13a459f8ca71c2d044637085bf0abe135c1a484d305620e7a05bc6e1018202da010c005068201ec019901b0146350c63680fb06fa1cac05b87790cf21f3c247802081d700143088341021201c480d80eb00d20ea42fb90d127ba5d6c279852f10920c8c2768da681d700140848341203618442eb85f3109251441e0830f01d6033a083c0050c220d04084807b0146350c80d8c6d03da0c4c67f85d701d74604273852e817f00141a0806707521324b9e402d817e04ec0c586ad005a189c0c040bf817e22345698add0d5a00b455c862724d103962ff86d4817f00b405f8065155902fe01680bf077500b6313802d058e0884072818b0276001407b83bd0b7605dc02a819681cb0b1c110802d0c4e223456e8ad3000a03dc1de85bb1552015450f40e3800a0ae42dd80551429015e002861103820d342e181c90c8900b60028627005a062c09d86ad00ae088412c834100660b7c0cb4057805a015a03fc2212cb900b60168221058d00b690c80e5243201fc56e888d005901fe00292190682189c05f8259111a00cc5e540758e0a44041424071800a16fc2a28d7d04f5015e313818b2e5604ea00ac2cd000b005402b81d9000a130c135807112722cba038c057002a0014135802b00ae172c03a8071002a015c2c680050762170203ac05703b2001400a89690881015e0028ebf00ea005452780570d9a288203ac01500ea065403f80978d9a048a047c26b0a61015e00a800500ad01d603a81af011d01d60028ebf002a09ac298807f00ea00540318954811f001400a8a9100fe1b34513407f800a005475f805680eb0054002826b00fe100c4a1807502c6076203fc0750a3a00144088075165e13c4002851d0cda07fc17181d9000a170428e801504d6429c4264075800a3afc00a800504d6038a030c8a71429015e135822b27d5001600a807f011e1f6c00285cb0fae0182002c07f000a150432c801504b208ac2ef818f1099001602b808f0fb601fc0028093012d015e03f851d045613c40758403108616bc02b865500ea01fc04787db01d6555c04b40eb80fe023c04b866d002a096403f808f0fb6076411581c10bbe03ac1b8884b1292217a05ec4912865025e03085ca811f023c423808f080601fc00a851d03b208ac171837f012e2524b8240979086023e03f81d9002a0964047884b1292556c426408f80fe023c33686590d26041c049850b0b96005412c858d0a3a17140ec840b05c6025c05e8ca90e3a179c2f7872100c622ac2a3872d11ca01040ab8216820f023c00a807f0b1a14740ec84ef0e32172c3d48110811f01fc0f7808f020e15040c7c07f165e005412c858d225e212c2d7410780fe07bc002818f002a09642c6851d0456041c0ec8b2f0b8a06ac2cb892710ee181c304819283570f44104410780fe08ac597801504b2063c00281ef07a2163428e85c503b208242cb82bb2006041c0d5420983b2179c2b280930a161cb464141f59292556a0f7c84d011d07862f9873504f1066e04c8bd70695063e00a807f0b1a13c406685cb011e2cbc12c835f002a01fc2c681d90816212c4a485af02ce498c0c74193820e26da047c07f002a096411585de80ff064c3f8807f002a08ac047819503360afc0e6c1230d9a554a0cdc1cd011f064c3f88847002a066c14a8843080608ac44c837f011e2acc3da85e72aa61aa400a822b19aa218c22682ce811f064c04780150336226430d900d15462ddc51a41cd811e064c3f880150c3640340bb82670329066e00a85310326023c3f880150c3640340cd819f8382170c239419b8e5a2f6a0c9c193033601fc0c98015032a0964115814e8327067c0c9801504b207345278a4504ca1b346d141cd80fe067a0d3c3dd0711067e0c9801504b214c20c9c01504b2023c0c987db00fe111452a894b01260c6451f4193834e067c0c941a7802a096400a808f000a024411582608327005412c8193002a096404780050456209404883da833f005412c822b298e2e9c5014193a98e28620a7cba70245023e00a822b029e066c0c581950d66023c03f8181857e554a047c015011e09640a781950316210c13e818103be498c0914181829e062c047801504b2066c0ca86b32aae34340cb414f811e053c0c0418790d6554a0c0c01505f6226450c82590302211c14a4181866e1e320a7c015011e226412c828b05f6053c03f8a350fae299c100801505f61aec44c8ab304b200fc1158bd32aa616249629050829f0054047828b05f6226412c803f0b86555c30d87db14ce28d41008d2b17a5023e071808f00fe292a047c14f011e060452286b31b45060607187db088a05be62e80f3012a) (ReplayFast.packedGroup 6 0x4ecc11087eb107235948f140a7800a004c02682210136004c02680a70abe1b6c94c80e9022a04869858004822b0e84110803f02fa20e432b91e3097a3adc3fb829f19b221e2074c0050b9a004c94c804d0086029c110855f0db6045440d8f3b117601b40f5812101d2178c0a2817d84424eca0a2c7eb10722f0c8f140e9800a06f40628643030e0ad43e6917d01d2051409982e702f9061e04380830ba9048610286170c2645f4b68800e822b08843f581150bce340a08ac22106264ecc00988390cae045432181b722fa1f3414f8eb723c5045630b917d0f9a0a7c75b86728087157c36d877502423cdc02195eb0795029e002804d0442004c053809a81bb0c4c30b823a814f0014009804d0442157c36d85cd068612ec3488083036e58f40778de70266190c06285e3090e22ec79b8d76809b157c009804d0efa029a026c00500261fac01f804d00aa1c9c08a8187111a2ae41ce8a1f14da24d4569804901a2179c06e8579089a326c01440d1800a1b6c985881b00da17dc0684187800a004c026817580aa026a068c0050db64c2c40d806d037e04540a4818922fa003c15880d082bf1b6c8be90831c1e080c15882b300da003c28d854c829306e430b874e822b1b6c0a8404d802649542aa828102620454446804c826300142aa834124aa04c440d8364822b155492a844881eb00143be8341182e357c92c81a3088e596204dc7272765014600286db06821a4479b88a90976121c016c03911a5004e028802d032e004c0ca818b0d6600dc16f402d805a004c028818b013609ac07a409b81ee067c0bb8173006e24ca028c0130fd604542f2809b00a1049e00284f313f9047e1ed8af28137047c00981150bca1fac093828f022a004c56b86bb0135047e00981150bca14c400981150bca1fac0168113051e0eba08ac11f1132045486e86b31766285208fc013022a1fac56b886b2d4d045e002834107e2452c60b80bf12563dd489d85d718f2112c0e5846523b6021c14c849f167e222a08ac02d0fd6004c07b963b065a00b400980f70fd62b5c1de8aa282071fac73a8899030d03de002803500a9026e25e8a90802700b4009818b0206048c04d819701ee05dc01b870e81ef048c08a81488137004c0918103031603dc08b81770b6e026a08bc1b5022e009c4de81de81ef004c0c58103005a0b5409d9557057e03da089c2a70009040e009818b005a044c0cb8123023e040c0bb85bd0135040e089810302930a0404d411f82461aec08981970c4e3abc0b980db0135044e0468123057e026e01b968c8027044c0ab809b0226004c01681150502049c35d811e824f280c513889b114d047e16b93b28137044c0ab802d023e004c08981270d52026c0a48a8d03ba298a0a4c6bb144e319c5154127804e055a089c113042e00b40098113022a1fac10d41158c3607bc31541138226004c3f595530b6e12f454241138026047c01686e1004e026c3f595530fd620e425f8656813717342af84030c362cac3ff841302ea0d52013c0050b9a157c37083430292206c98581c520ea2084190864a8027001408f87eb005a210c201803f0816004c156815701c207cc08185650502026c0938a3114c62abc16180dd0ada0bfc8b080271186088c4738113022a02ec0d841278aca1fac01f86bb1466529c51140e1800a038c02a4013823e1fac01680e11462004c50a81270e1e2a7a093c0130fd6040c1044013800a0d340e080130faa10e48fb973b217e0224b4887bf0cf9047e3f5802d10860a1408f812702be1ab416b89f914f1057e42182850fd629dc545889b1ac9049e016811f0fd6057c10b81270c56086e3969552842f1fac104c2812aa5049e3f5861b024e554a0f7c2c50b7e15120afc02d023e1fac9f5955311362a2c41c84432aae2a1430d8d630c36210c201855f043a1ffc004896f036e057a08fd219000a00b44218403007e038453c8ac915aa07cc13a8a6281c31fac016955301b60a0408f85da811b00141a681c10faa0232050c1f3000901861c18862805b00dc030802d036a062c11080a080c30184016822101c22a0c9418a9681c301843f5802d01c229e454683792281038603087eb005a07bc44e80e083ff1d2c60141ef9c0a2632070c7eb005a08841c740618fd600b41108061079a01843f5802d044203841478ad6835316ec50a40618fd600b4110806115ba4874110937f152e08840848d1480c300b403080e1151a298c0d481ddad362aba0d4c02d01c22a3453c837900c20e843f582210c223eb420b9053104a178c0d48a9f0b524722030c02d0442038454683bb021201820e4c5db276506be002872b029103860168221007e263435d8849144e2894a8f8ce8805b03840c5802d04b203d610d8194805b03840c181170316048c07a802d01c200dc0c5818f078503863f580e115ba07240d741d1800a179c86880af22ba430c2dd8ab902de287a0e4c0e115ba1fac0168a3b0d7607249378a3b0836001414480b703ba5a320e4c0e115ba00b43f5818f083506be12c833c832700140e0834d0b8604da070c19301c2223429841ab90920014033834128a20f04ba5924300ed064e070888d0fd60eb4002802d01c21fac446819300aa10220c9c18f02ae2632034c00500d2019c0df83a903a1063e002807b06821b840718049031e01a41d492df23ee)) (q (ReplayFast.packedGroup 6 0x3ad44f7805502ae00f2006c0890fd6004c006809b111a053c009812f001b001403d804f0112004c18b81c1001a055c03b80690e92175c01e8add15722aa405285190d0607441768cc901a3034c8ce40a59932191a03bc5db02ae1fac095803d8bb602e2006c04f011207043f58013062e00fc3ff80e10ab617fc2f1803d15ba2a0c51d8ab915a619342d6847d00ee034427e81cd0706029400641cd8fd6218a068c00503820d5406481e5199101de0028013062e01dc2d6855b001207043ff85ff0b9a038403d803f0e0a04640a492a70a1e33b477980d308de06343df87031ef60c4203bc55b03821ffc4da844b1f9e003c02d9528807b156c2f180e103821ffc2ff80130fd600fc44680d110ba0014004831703821c1408c81490a1e01dc21a83ef0ef200f43814077800a107c43b87510e063dec03b4149800a002448b40d1ac960f04068404f800a02240098317007e052475a89ef00aa0704446809502a23f3c21c88e90782013c2ae8c8d17dd054600282b105660364189818928da1b520a4c0890fd6004c18b8103013622340a4814f82ae4f420a4c013062e040c097c09b0112063c140812e826f0014081817905620acc06c831300da1d3c0a4842d001e138cbaa852e825f486405c4103800a01ec0e089b501b2191c2f9831311d20acc68c40d98c260e8a068c03f257502260028013062e00fc0448eb513de01542e181c1111a0254061c13701e2050c158843b087223a41e0804f1e450226009831702de026c4468089004203043968334818300140b780490b7e03046be97110186002428c88e906aa07c411e40c3800a16fc0608d7d02de0124b88821d17b208646538fc923ee117c636409b94760cfc50f4089820e05bc038872d111a0cd2041c005194e075c4698fc92865014e3708e18809b1facb3f403b800a55f4469401380760134068809b02e6004c135805302ee16c40ca86cb2639014e0ca80f7032e16d401b81cc8027034401d809b02e6004c01f877d011205dc2d880530106221c369936b03ee082c3be890909360ffc18280d880a705dc09186d100b2014a044c23f0db61df46b0800b1c1e4844044409b80260344026803b013609ac0ca861b201a05dc3658037030e554a04dc0d1002600ec3be8d2f02ee036c77a809b110e1b4c14b95a90185034601d810302e603440bb85b102461b4498e40838b62020a087c1c1025e02bc17c40d1800a00ec0818173009a060c110825900260afc08783310262065c06893e503bd043e01d810302760afc5c781228207013401d82590026262c229409b8b6e020e31386c50275016600286d32136020a026c037007601340a78194809b00ec0268177024600dc7a8404d8076004c36d806502e64a640a8403b8026013402c809b020608842f2889b0da61df49b5803b01b6043c4844103809a1fac13080130206100c02c87eb226a071600a870504523712081c04d0fd6098402c801302060df40e240dd800a1b4c84d8d6b280203720e2c059009a004c36981c527650376369812106263cec6b584270c2e0374297806d08c60e1a0e2c43d0bb5026e026809b038a09640c387eb0671071604d804d0fd609820c3c72d033e176a0bec3db0e122002085c1c50009026e0028013009a0164369909b0106040c04d812d111a0df4085412d94761b44554410b800a1b4c0908313213604b40a681c8813700140098059009a1b4c84d8083013503d6369867d2802042a041c0050da6221c07a8082805b00141a0802d07de10d20a6c6d30c221ff40be810b0a5e05343a4412d825a061a08ac1a311a500b600286d30cfa23a463084630f921dfc016917c82171b4c33e812102aa185c0dc80dd2d2201b2041c21301060edc62641038da604846918f7b0215016602c804d0fd6267c73a889b0649036e3be824f1de9016608a8285009a036c02c889915462b3422c829a81b7040c02687eb133e036caa941cb800a35840f9877d0c363bd40468c3b0c52003c07e8495183e1a9a06dc0db0bb507161a083f122960adc93d40618bda01820d8c00506820c445d885a707de2d3a0d0c2211ce90626002834d1a32070415882b3031210d400781a10c2e04bc36a80c927e1061e002834100f61b5430b8613102d05f63fe84f50aba144432381b9210504b60028611068201ec32381b922fa05f409691f709c640420becf17041905d64218258825753848cc8ab88137026c73a41159086040e026809b00b3013402c40a7800a1eac6a4820f18060314a0e409b911a0c7a026c04d014e179429880050026040c02680a70bca024404d4103809a1ea402680a70bca39d2053c005009a12843f58013007e029c20181030dae045402a88430e4e04ac14a889912da299c2f3817510c60b0c2f385650cc20e0c1c08579089a0c8c27e88c10fd2240c22e41758bce159467382ce825700140818013009a029c36b8175022b00141a083f12296496483d91f3089649ea081c04d014e1ea407b8102814f001408a804d04b2004c0538175000a04ac36b82c104aa175c6308531091a3da4b2340a7800a045402682590026029c39b87352636026a08ac005009a096400981150135051612c93b2822b004c05380e9800a1b5cb6a893f0cfd029e02682590f5239d2026c013009a08fc002804d0026088404d804d0026029c94c87050442) (q (ReplayFast.packedGroup 6 0x1fac2018027018e20740ab80d1845244d2063c005004e000c009800d062e023457f8093029e4894201804f15e6226c542815b038e4574057925d01a242da013c013011a00340138afe8127200c002408d801a000c20180130c4e013c04685e712390236009800d009e2bfc313800308060c5c42181192aae48940a7808d133e2bcc44d878f1516193c049408d8026003457f80032aae053c9128403108604640278627062e08fc04692191b5e226c54580938bce218c1b880050cd6074c67082f6811b004c006800315fe0c5c08992251b461aa490c84bb11520ffc4ce400d800a000c0098317011a038c75a83f1229600340f9810b01de226408b895509e653c410a82991116186c1b0400d800a000c009808d1d6a038c049899f03e600340774093800a000c009808d1d6a0fc40718049062e07cc08582b712561ea407784d90866226447493cb0ab216a41408d7d09a502360028003002604440028013025e015408d808d012622645b4408d800a0704009812f00aa046c2db80030806159407b8317011a01640a980c706522974531847b22ba02bca6a8cc882a701640ab8af2825f001401a800281ef0014001801301ee044601a807681ef00140018013006a03dc08d85b70222024c5da9628822300140098003006a03dc08d899f0c4e210c046811913d2368c063832914c2580c532400d9132061c579400380260c5c00682590006035c57f8111025e25541fe803980720012097c12f0222004c0018aff01ae0034042827704b200fc7b4814f244a2bcc3668a270792054c5e78848825f000c0098a6f06762892088c013000600340428259021e0ff4009800315fe04bc06b4085ad422a42001c005001a09640098317007e00dc04280030136038c75a80ef20360444393815f04d21aa44aa82930d9a05842f3912f1996335451980af089a20ac8684161800a212436b82d31752058408a8ca711a62ca46624161938600120afc005000604440428727001a09641e8895504d10446009800d000603bc08881398d66493a088c00302220a04006825904d1049600285d7037e06aa088c00500260c5c0428003203600340778eb504b2043c134872d022201c2001c005001a0964009800300aa024c5b4811b94520ca452d40cb800a23a4ba24093ad52299a033c0050382220ca7885c303761a345cc8fee80070034001819502461b3412c816f04d9000e0428067006e003412c8013062e000c0658093022a255408d41158a9e1b5c24584650319000e006825902de000c56e81151571000e0068259024a043c579800d024a05bc12c91e329e6000cb4f88490b5a256401f8133986204ae0d3834a824b05bc00682592d2e2b5a08ac8bf1b45019e00285d700ce4c6a087c8bf249d0216002800d04b2004c3d48085013602f43938af281df286419f8a34810b0014006825901de01541d28005001a03bc02a84e5012a004c18b80850382170c0b0819302721a34078810f000a003cae995eb1d560bb4218410f8c3212542cf40ef82de00343d4825904da00343d4825915e602140098317019605bc2ed8553001a1ed42d48087038200dc12c80ef0b5a1eca077c0d90c86178c4248356810b0014006801301de0b840b7828913de021418340ef8f5209646d140bd81c6569419f89ae81030964040408584b219d200fc30715510036009801f15fe001400f800d00260c5c0428eb500aa070405e86d3024253c4061877f22fa03b42ae873b12ba35ac36a84630346031466440ed800a07048fb806d0d2e032466440c38da612c400286d329e247dc60f91d4817b0014042801f00263ad402a85db13de01dc446899f15e5029e40a8004810b001400f8013062e00fc75a89ef00aa025403b888d0382170c061405383be0cac0cb404d81e203b48be869e803f00140068013062e007c06b804d0da60484a788053012a02144ce81d5024a06dc0d98cc90e9201b406284631ad5021600286d329e21dfc203936b017a0c3a029c0050da653c42af85cd097622ec0db80ef018a04ca026c013003e003402680d7029e013c3f58277044200fc0298005062e1b6c2e688a909761a444ce81b701de0f0409980c5090e35fc34f404d800a007c0068013062e035c01ccf0d040e101c6f380f3177a029a00fc005001a004c18b807b0066007c3698121026201a4036874912ba1f2436a877f022a45f200fc037001a004c18b80330072060c04d85550206007c0954039800a003400983170066043c13187270092038c446804d00530014028815f010a0fbc46991f70072117c2438028821f003400983170066155408185db012a267c01e817322b6034c08741bd911a09a2019c00500660594042877f092a18641128ca1170a06c2029c99f267101364cf8268801b004c0068aff001a088400980d704ee04bc0a7804f000a004c0e380d7062e01349e586a902ae1aeca78930b1036289c512806d019206f4664943300a61c14b0041c794620cec546414f8b5a4892097c1c70009013e0da833b02450036009800d009e038e0cb833f024502963bc897b0f9d02262c889ed17ee2202027c00d0026013c03bc1df0652048a027c00d0316004c18b804f02ee060c0b7810305ea05ca027c00503060154071862703820a242ad810302e60afc17285e322b6034c59c8cc8801b00140098089001a) (ReplayFast.packedGroup 6 0x9c0cb85bb006e014c0138005032e007405e808e804f00143f58027003a001473a8eb5017a035a051c317000a03bc0018073010a3ad4064908f2942028a05ec00300e6001405480c9034203bc0948c0e81671d240aa409b8da61dd40598fd70bc21a7a048c1a101de09c2047c1b50442229a029c0532aa5007600e8081800a065c2dd813b0246038c5c7401d8006211c040888d003a189c002809b023e554a040c01d000a047c579407f815200ca00ec01d003f211c001401d803a096473a8005017a026a00ec005003a0a040de8005050228ec569809b171d00763138005003e0072027c0050351007e3138005003e009e4468a1f01360b7a00fc003109a189c002965d066a0c5c75a80c10e59007606b807e801b212c0014005804e00140ca8097000a0034013803704d6013c9f54005801a009c135800513aa0074354801f004e000c01f87a9010206cc0be81190a2e19ec4aa818d247604546f7899c81030074354802700061ea40e4867d08ca255200ec01d00260034013826b010100760028003003a1c24006802704d6023c4258a332d3e0cec582408f800a0034013826b25e1007e00f80270171007e0018847000a003400f8a9716022ae200fc01d000a1fac006801f029e0e140e3401f800a0034013808e803b0014006802704d65b5a002c027003a007c002809112a900162e180050fd600340138126803f009c05c8003004e007400f80e6824f09ac1fb40b98272060200fc0b9024d00763f5800d004e09ac00f801c81cf003413581d0803f004c2e18027000600fc05c80e71e1a03cc0db824b012a0fec6018135043202bc2d28495003e16dc17c41d195fe39d200ecaff003904661fc8118804f000c4238026800b106400241bb837600120e6d651000907261c68004836f081c0024015802a08a2051c0a3000906ce83d800480f701ec00240b1816200120d6c3b7000906ae48b8004834f175c00241a1a1a200120c3d11b0009060e8a5800482fb42040024173a5be00120b4cd19000900d601a800482c31a34002415f866200120adc883000905668fb800482a7154400240c5818a00120a1c7ab000904be84d8004823f1c9c002411b970a001208cd63d0009044e6be800482230bcc002410fa7be0012084c8e9000903de98d800481df406c00240e79a920012070d07f0009034689d800481932efc00240c7a9e20012056cc17000902a61a0800481270ea4002408d85de0012045c2e900090216178800480e70e54002406585d6001202ac1ed000901360f58004807f0d0c002403d869a0012013c005001a000c013803d009e00fc369805501164a6404a909b009900fe01b803d024600340da8221077e062a01ec00d04421fac01f803d025a09dc9f5403d800a00fc0018027012a0034110803d0d52055c02a8aff213601340e4403d8006009c3f5800d044200f402a83f6809b00143698c290b861ff40d6804d2ace03143c095eb02d21d240544055800a1b4c1a1838d20f61cec02a8426807b1fac006822107ee001401f8003068600f40738f0d06da0bba01fc7eb004e003411080030b9a157c04283930006003401385cd0abe02140398221007e0192042c00500e61b8409088bb103641fc03680c9223601f41c5921700ee474c34b80ac80ef001483f8ded23a501960068aff00ca1044557403fa532009c001807300ee003404280131d0e088401f8583168e212ca8f89650d762b5401f894d2ab61c5c34540859d0e0f3ca8686bb144501de0138003001a01cc57f81a080e7001440d838c804f003411080270276013c03940278c4e00341108077133e0fdc03b800d0442009c0068221133e02540468af3000a0d0c2d485db02b235240798207010902360028343133e000c01f80931e1a0f04579887910960ae43b28800810b083c10f4077801a08840428077001a02342f380d080ef0034110800300ee02e4049d219001a024c57940b9800a0d0c6a48f0d01e6092c0ff40938c4e053cb2e4085801a0884042809315fe4eca049c08500060034110807724322bca042c00d044202e4049800d15fe021494c80c71319034667580438e0a010c14240c78b5a48aa05cc003001a0884084814f058e01de03b800481272374569408d801a021203bc6db00ed021631384c080ef12ec02ac3f92c79009e569913d155100360018847000a000c01b80270246060c00681950d9a02c403b8df4801b00140138183000600341a69081072a0bc458b80c508c61cec0708d6b0026070421a8fcb07d2050c1544027800a000c0138259016201544aa8af3000a000c01380b100aa004c12c884b02fa02062f38cea804f0014006834d000642041ca82f1162e031423180af0e7603846b58157038215747e5843501560fa427081430a3e00f42f18b9280272134001400d800a000c01b800d0f52211c12c8013016201dc9f54013800a00343d4800304b202c402a811f010216dc08d8e6b153900360028003004e00340588076801b00140018847004e003404a899f002602c405c89ee804f00dc0068095133e554c009c00500060e542ed81c103263f2c0788142801b001400180b100a9000e009800d01ae005400680030806004c57f804f0fd6009c1358085011a0344087408d80260034013826b062e000c0468aff01260ff2013c015002600340018aff009e)))) (q (q (ReplayFast.packedGroup 6 0x47c4c586ef1a0e0704000898b007a4ad200ac0050006004c2f380370072151c37780150a8216ac7fb4015800a004c00f80150bce00dc00080db0442217201cc015003e004c0008029047e0882014d55b000900560028003003e004c2f3803700020b4400a80430a8e1bbc01c802900ad00e600280130bce00dc000811f1fed00a6001803f0286079c01c401f800600a400f85468053001405480010db6155434880490051007e00180510b5e014c00f84ee80a3001400180130bce159401b800100a202543778ff70b0216a408f80af1d45014e002800300020b4402886ef0a8e004c2f3803700a6015e2a085ab19a9014e03f800080673594002401f9cce172a009c003003e001400980010086000c00285c108062cbc01b884d2abe0b8a009c00300a6142c01985410026165c2018b2f0b960c9c42682e30f4a1892029c005000600cc27780370b96014c2a380950d9205440b48093021215742f986d50c2e01d4052849280a700f42af89a10ab627d406c4033800600044c5801f8a8e172c2778849003d004e0028003000202a40bc803300f6040c13181370b96012422580a500520842008c5410bba36c2000c0030002210c00b8013132e001400180110b81013e171801186f20042011cc630009004e00180010142210c2d78403108e00dc2b2800309e2165c3d28dde8003000c00280010442004c0118021802e556a000c00300262cbc27880210a8204f40018013165e00842a086030002063c2cb804f0e761cf407b8496809f000c5978013004600040c7859700421504301834909ae52bc158800f0a7e268424b402180062cbc009802309e216bc00085cb004204042a386bd003a009603980a9019202c40484023909600860018005002600dc2f383090006004c0008b2f0cda13c40108541004612d43d2818f0279008e0018013165e00842a084f1027a000c000801300422cbc2a086030aca1b840c7881b02b6165c07b850b05022cca010c0030026159401b80010cda13c401185af0caa00842574023800600042e5801305c62cbc2788021016e165c3d28095000608041ec89d70326034c8db4013909a000c1718013004a1702009c0030026150427888490b5e195401b85630046165c3d28dbc8047000c00985410ac6000427880a9020605e40b1807b0a16069c2a385f301ca3f9a009c84d0006014c426800309e200042e58b2f0772151c35e81070b2e212400940018006000411085c109e213bc3138b2f009e172c00680050c9a1ac42f38587190e3d0c0118cb30009013e42680030002013c029c5c105c600964248024809f001400180478b820b8c1bc8240804b000c0028b2f0cda05ea000c00309de2cbc27880010b961ac442585af004a007403980a9019202140c28c0e804b000c2e580b10039007e12185ae8003000c00f84f109de19343138b2f05c6172c02385410c0626642a380250002013c3d286e68003000c59785410c0613c427786b10aca19b4285828108fa014c02e847f190e42c40fd800080a7000c2788541165e180c33684ef0c4e11f4326876f0ee21b9c164805e809f157c2388009009d0096001800509e213bc35886270cda16bc00b84b505960b247a18c6300c20092027c04f1cd21de2027c0a9009e1cbc0d5404f815207044da814906a209244798f7b0032020c088808d02a60472023c0030b96007c17184f1165e19b4023859707b208045f28317064e46dc28580d3045a02540c940478006001427785650bce02a4060816f0006103a00fc84d000613c4277864d0c4e2cbc171801f0b2e1e942e580470a82158c6de4047800613c427786b10026000c1ec805713ad007e006800305c613c4277864d0c4e2cbc33680a9020621242d780170fde172c358801f0a820a042b180890c1a182c65d911f13660b2c373401f800613bc03881e8803b3c2c2cb40139e1616ba006c0030b8900160ec8003803a003400180970329000e0018847001a004c11081b5000a05c2009c00d003e0074354800300e6004c09081230da205dc40d80bd00da06fc7e5804f1152076c1a98047028e0dbc3dd829123a5013e009801d0d52007c090800d0006048c3688177103601b40398005009202f42af889f02e606fc7e58f3b09ae0134783842300fa01da009c081001b007c00287eb023e003400980d704d62092009c003108e0014027801f017a3ad4006811f02890036006800500de3ad400f811f0fd60074001884700a50036006801d0d52013c00f8121103601b400180e100de00141ad891102e5003600e86a9009e007c090881b00da000c0708005023e0124009855f037e227c7e581730bce00340328186801b003400e86a9009e007c090881b00da000c070806f00fa084c0e7921706a501be027801f000a047c3f58003017a035c423840c80a701bc096404f8006211c00e801f000a1fdc446811f009e035c9d9404f803a001400f811f0fee22340278eb52765013e001801f003a1aa400280a9181e1a4408d401f803e007402783e30315013e0298221000a035c9d9801d000a013c2dd81e280a70074029888d17122b72029c005003a014c00181570172004c080828101464eca032c01d0d5202bc0328f7f0af5014e90c801d8006211c00e40278da60484112925507f203ec125861d025e0c5462b83871216022c0e7401d800a) (q (ReplayFast.packedGroup 6 0x14bc8c0816b02da068200dc00305c6006c00ec00100060024002800d165e09642a086590335006e0018009002e13bc00d815c802f004c00185ae802b004c002800100062522009c84b10860024002800305c6172c0098597002a34042e040158006001459782e30026165c1ec87a50d26212401b8565003e151c3f48015038200f400b85410b56456c8ae80d304e5005e00182e3165e004c2cb8693109200dc1ec801f0a8e15943d287e9002a025400e85c303762e6400b40158006002c0028015001a0f642f38565003a19842e586f10a16047c193915d0af2235c04f844f03f20c6a00cc005001a002402086cf13e60a9411940178006002c009884905c62cbc2cb869307b2007c00b8095003a170c0e0803d032606ec07895bf0196008400c81cd18b2500428986410e06091c10c4021801601ac07895bf02c231242748cd6802f0024001800b0b96151c3678095003a04bc33e80d5089a11bc00b850b023e371a00fc001000605d44d18001001600740ba8d7f1f89004e004800500060b8c00985c1005e2122009c0010006002459781750026150432c8bd70006212417180010012001400681750255004e00580a9003a05bc0b280ef010e1e2430c8495036211ac009867901a10076000800900060014277871902ea556c424401b80c6002a00ac6870017000c00a8997000a0024001800b0b8200540178402802b000400180090016170413584f1165e1d6c20080010006001400484f1165e1d6c336800b1292212c00180090b820ecc597400b800613c400a800b0012000c2cb85af0ea619542e580cd2125002e00080090006006c00a85af001613c405483f1030600742a384f3018e085414c888b0c3626aa00ec0010016006c01a81168037000c00084f1002a16bc263801b0b96002400189890b2d006e00080030016006c2e984c7002a060c0fb871e8037006c00080090006172c26384f1002a16bc3a98655003a424c2cb401d801602b407d81130b7e041200dc0010006131c27780150b5e1bbc01140159086002a009c0cf091e00ea005c003001213c4597800b0a8e1ad40098597002a16bc78585ca802f00f403340138002000c004801309e22cbc3ad825906ce000c000824500260054012837c802b0004001801304b22cbc33680030012001400684f1109604cc171401380060024278800b0a8e1ad459788490b5e172c00e8009000621242d7800b0a8e13c44d580010006091459782590cda0094075400b80020964009800b0002000c0fa80048017000c00084f1002a2cbc12c800a802b00140008003002609640fa80010006002400984f1165e1d6c122825906ce02a40b780ef0061004e001800909e22cbc00d85af002600542cb4013909a000c0008009048a2cbc00b825909e203340b3866d00261504250875b05c640e40928099116a13f448780448037000400184f1048a0964597800b0002078405f81a6802f0004002800310922522005c84b0015004e00180710b2e004c2d7800900062cbc00ad30d0b95004e0008009000601c42cb8b2f04b2212c1bb400b800600241bb859680130004001858c8003001400180010012002c2e08013038a211c02740138006002c0048001165e088400985410cb2006c30180150a8e16ac0a5875102190056001800b0036088400a80170051006e00180050012000400582210b8200dc04d80171aca064200ac00b035e0022009c003000a002c1108b2f0002002400986930dba005443c875123aa0a446918020802b000c00585c1006e213442482e3002e00ca009c00100121b4c009812f0016026c013822501f618741be8c5701ba006c05387488027262c000400b80020024369800b00b235842af8c4d03b5002e00180130b2e002c2a0800100121b4c59780150c06007c09784970026000400486d3024200f40e080c30efe45f4076873b12ba15746b5864708c6068c0628cc8803f000c597800b0a82005430180130b2e0024000815f092d00560028003002a004c2cb800b0a82158c00080090da60484189801f012a03d43a48093037e06243a790ef0a15007e004845100010056001800b0a820024000811f0b56057c2a34013800a002c00080090da604c4054807b025e01a43a48155037200b2005c005000200243698121185201fc0e5898b0ffa04bc005801306fa01cc1a981cf00fa03e4059401380120004425842a8017001400080090da6262c097807f02420c4c424814c8013001400180090b82002c4218847002e013a005c0050006002459785c10026179c01b955d00060b444258003000a002402380128013000c0008009165e1df44218d610b9606b410886c30db630d2004c005000600fc00985e7006e00e40018013003e1504301803f002a159425c800300161da42af80010026007c2a08015006e00f42ad800913ea49144b787a5033201cc055400b8006004c00f85410c0600542cb849700021dd400587310db64d5c07b403f800a000c00f8541002a004c00085a9023e16ac01e81c10a8e405436d89a101fe00242ff8b2f007e25bc841800b034a1d4421a8073049900fe0018001023e00f400f85410b56151c2af85a9038240544fa80ff13421b6c00a877510964d5c1a78158803f000c00280130bce00dc000801f131600e63778ff6803f000c00280130bce159401b80010b52) (ReplayFast.packedGroup 4 0xc0058029001a005c00e8015000a006c00f8001005600843c88793001e05fc30d900d033e047c285802d22ba02ec1f3402d8046009400180170012009c00e8015001a0014014856500561d443ab8759004215042ee80310a8e16ac019865b0cba1bdc01780df0602356c2c9802d06d601841c089ca8067008c013801d00561d4401085dd16a100c600e80090046007c00d800b002e0094001802b0ea200842ee85410eb21d5c2b286d70d3e11bc24586e3111617fc018865b0cba037c2ca4031803a000c01180290aca1be2010c0230016006c00f800300023f1430d8020805f00740148003027d00b60138025003a00a4001836306d20f5c0a0402b8026008c001801d004e1da42b2830d0036000c0048017001613bc30d900d02b9009e013802300061e92014c02700060b8a013c8470035009601180030b2d008e00f800b0002042c00d401f803e00041354021833e222c37183f507e6125431480fd2169007e00b8005001247d400ec4030037000400a800504b2556c42680010006002400b801b0b2e2cbc12c81c28037000400a800504b2556c4268001002a001400d82592ab5006e0098009002a00140018001165e25a412c85cb00361704015912a8037000c171801b003a002c05481650c4606c407980ef01a2033c02a84ed0626))) (q (ReplayFast.packedGroup 3 0x150400c85dd0002151c143856500f24574008865d0cb6179c02589b7016a22ac1c08862800f000c011801d004a006400785dd0a8215944764001802e001400e80130002002c2f380191fee1134008865d0cb600ac33084a10dae0b4c34083231752013427e809d000d006600580130002000c00f800f0a8200ac08f85ab007a07042a386d701d206cc16084ab00aa01b402d819c8023000c0118027003a0044007c01b0006002c0128017000a0074006801f002600042f3802b0b96008430d900d0f221e4c2a3819f001e142c08f81b9064e00b432e80191fee45744f981d3089a02bc129810f0d060b6428b8646805b) (q (ReplayFast.packedGroup 1 0x172c00785dd0032457405780010a8e1b3c00383d5054207f4118830317ca142c069831703823322003c01700460074001800d0052001400a8007001e) (ReplayFast.packedGroup 0 0x37004600740028009004e00a40128003003e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478987 : (runProg 6 (evenMask 217) (s2478987,get4 s2478987 0) p2478987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h42 h84 h106 h112 h122 h123 h125 h128 h173
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2478987 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3001 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z4014,Z907,Z907⟩,Z1581,Z2393⟩,⟨⟨(R u71 Z310 71),(R (R Z3237 u61 61) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z524,Z3613,Z524,Z524⟩,(R Z1347 u155 155),(R u6 Z1915 6),(R u125 Z2728 125)⟩,⟨⟨(R u7 Z691 7),Z3942,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R (R u42 Z2142 42) u170 170),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3073 u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z960,(R Z4032 u84 84),Z960,Z960⟩,Z1616,(R u112 Z2418 112)⟩,⟨⟨(R u1 Z373 1),(R Z3288 u48 48),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1170,Z4108,Z1170,Z1170⟩,Z1799,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,Z1380,Z1958,Z2768⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,(R (R Z2219 u105 105) u123 123),Z2860⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3138 121) 125),Z161,Z161⟩,⟨Z1032,Z4050,Z1032,Z1032⟩,(R u1 Z1650 1),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z442,Z3375,Z442,Z442⟩,⟨(R u57 Z1226 57),Z4136,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1836,Z2659⟩,⟨⟨Z599,(R Z3905 u84 84),Z599,Z599⟩,Z1402,Z2005,Z2794⟩,⟨⟨(R u112 Z784 112),Z3978,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1534,(R u112 Z2255 112),Z2895⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3181 u61 61) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2541⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R Z1293 u154 154),Z4159,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1879,Z2685⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,Z2060,Z2814⟩,⟨⟨Z863,Z3996,Z863,Z863⟩,Z1553,(R Z2324 u105 105),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3011 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4018,Z924,Z924⟩,Z1586,Z2398⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3257,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4093,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2601⟩,⟨⟨Z532,Z3651,Z532,Z532⟩,Z1356,(R u6 Z1924 6),Z2755⟩,⟨⟨(R u7 Z701 7),(R Z3946 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2179,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3077 u188 188),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z972 u148 148),(R Z4036 u84 84),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1624,Z2427⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z4112,Z1181,Z1181⟩,(R Z1823 u164 164),Z2647⟩,⟨⟨Z568,Z3887,Z568,Z568⟩,Z1384,(R u7 Z1976 7),Z2779⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1519,Z2223,Z2874⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u125 (R u121 Z3148 121) 125),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z459,Z3382,Z459,Z459⟩,⟨(R u57 Z1234 57),Z4147,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,Z2663⟩,⟨⟨Z610,Z3909,Z610,Z610⟩,Z1408,(R Z2033 u48 48),Z2801⟩,⟨⟨(R u1 Z806 1),(R Z3982 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,Z2259,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3194 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1743 u106 106),(R Z2562 u178 178)⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,⟨Z1307,Z4163,Z1307,Z1307⟩,Z1884,(R Z2696 u84 84)⟩,⟨⟨(R u70 Z661 70),Z3929,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u42 Z2074 42) 57),Z2819⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,Z1563,(R u42 Z2336 42),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3015 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4023,Z942,Z942⟩,Z1607,(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3268,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R Z2618 u179 179)⟩,⟨⟨(R Z550 u140 140),Z3754,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1941 70),Z2759⟩,⟨⟨(R Z709 u143 143),Z3950,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1500,(R Z2193 u171 171),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u148 148),(R Z4042 u84 84),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1634,(R u112 Z2465 112)⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨Z1198,Z4127,Z1198,Z1198⟩,Z1827,Z2651⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,Z1388,(R u71 Z1993 71),Z2783⟩,⟨⟨(R Z763 u48 48),Z3970,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1525,Z2231,(R Z2883 u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1696,(R u57 Z2496 57)⟩,⟨⟨(R Z473 u106 106),Z3388,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1272,Z4151,Z1272,Z1272⟩,Z1849,Z2667⟩,⟨⟨Z619,Z3913,Z619,Z619⟩,Z1417,Z2040,Z2806⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3986,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,Z2269,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3219,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1747,(R Z2566 u178 178)⟩,⟨⟨Z507,Z3505,Z507,Z507⟩,⟨(R (R Z1318 u89 89) u122 122),Z4167,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1892,Z2700⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R u57 Z2083 57),Z2824⟩,⟨⟨(R Z894 u84 84),Z4006,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1567,(R u42 Z2348 42),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3059,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4028,Z952,Z952⟩,(R Z1612 u160 160),(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3275,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2627⟩,⟨⟨Z554,Z3816,Z554,Z554⟩,Z1376,(R u70 Z1949 70),Z2764⟩,⟨⟨(R u71 Z721 71),Z3954,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2203,Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3104 u122 122) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,(R Z4046 u84 84),Z1019,Z1019⟩,(R Z1638 u128 128),(R u112 Z2472 112)⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R Z1215 u84 84),Z4131,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1831,Z2655⟩,⟨⟨Z579,Z3901,Z579,Z579⟩,Z1392,(R u71 Z2000 71),Z2790⟩,⟨⟨(R u112 Z775 112),Z3974,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1530,(R u42 Z2238 42),Z2888⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3174,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z4064,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1707 42),(R u57 Z2503 57)⟩,⟨⟨Z480,Z3424,Z480,Z480⟩,⟨Z1283,Z4155,Z1283,Z1283⟩,Z1860,Z2678⟩,⟨⟨(R Z631 u69 69),Z3919,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1425 u84 84),(R u112 Z2048 112),Z2810⟩,⟨⟨Z854,Z3990,Z854,Z854⟩,Z1547,Z2280,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3233 u61 61) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4084,Z1110,Z1110⟩,Z1752,Z2583⟩,⟨⟨Z516,Z3546,Z516,Z516⟩,Z1322,(R Z1903 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,(R (R u42 Z2138 42) u170 170),Z2835⟩,⟨⟨Z900,Z4010,Z900,Z900⟩,Z1572,(R u112 Z2369 112),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3002 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,(R Z4015 u84 84),Z913,Z913⟩,Z1582,Z2394⟩,⟨⟨(R u71 Z311 71),(R u125 Z3251 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z525,Z3635,Z525,Z525⟩,(R Z1348 u155 155),(R u6 Z1918 6),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3943,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R (R u42 Z2143 42) u170 170),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3074 u188 188),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z961,(R Z4033 u84 84),Z961,Z961⟩,Z1618,Z2419⟩,⟨⟨(R u1 Z376 1),(R Z3290 u48 48),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,Z1381,(R u7 Z1965 7),Z2770⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R (R Z2220 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3142 121) 125),Z162,Z162⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,(R u1 Z1656 1),(R u112 Z2483 112)⟩,⟨⟨Z448,Z3376,Z448,Z448⟩,⟨(R u57 Z1229 57),Z4137,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1837,Z2660⟩,⟨⟨(R Z602 u5 5),(R Z3906 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2011,Z2796⟩,⟨⟨Z786,Z3979,Z786,Z786⟩,Z1535,(R u112 Z2256 112),Z2898⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3183 u61 61) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1079 u150 150),Z4071,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1725,Z2547⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨(R Z1294 u154 154),Z4160,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1880,Z2687⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u42 Z2067 42) 57),Z2815⟩,⟨⟨Z866,Z3997,Z866,Z866⟩,Z1555,Z2329,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4019,Z935,Z935⟩,Z1587,Z2399⟩,⟨⟨Z315,(R (R Z3262 u123 123) u128 128),Z315,Z315⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2607⟩,⟨⟨Z533,Z3670,Z533,Z533⟩,Z1365,(R Z1926 u166 166),Z2756⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,Z2185,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3078 u188 188),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z973 u148 148),(R Z4038 u84 84),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1625,Z2434⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1187,Z4123,Z1187,Z1187⟩,(R Z1824 u164 164),Z2648⟩,⟨⟨Z569,Z3888,Z569,Z569⟩,Z1385,(R u7 Z1978 7),Z2780⟩,⟨⟨Z745,Z3967,Z745,Z745⟩,Z1520,(R u42 Z2225 42),(R Z2880 u184 184)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u125 (R u121 Z3149 121) 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R Z469 u106 106),Z3384,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u57 Z1235 57),Z4148,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1846,Z2664⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1411,(R Z2035 u48 48),Z2802⟩,⟨⟨(R u65 Z821 65),Z3983,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,(R u112 Z2266 112),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u106 106),(R Z2563 u178 178)⟩,⟨⟨Z503,Z3491,Z503,Z503⟩,⟨Z1309,Z4164,Z1309,Z1309⟩,Z1886,(R Z2697 u84 84)⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2076 57),Z2820⟩,⟨⟨Z880,Z4003,Z880,Z880⟩,Z1564,Z2337,(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z945 u84 84),Z4025,(R Z945 u84 84),(R Z945 u84 84)⟩,(R Z1608 u160 160),(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3269,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R Z2619 u179 179)⟩,⟨⟨(R Z551 u140 140),Z3756,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1373 u123 123),(R u70 Z1944 70),Z2760⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,(R Z2194 u171 171),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u148 148),(R Z4043 u84 84),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1635 u128 128),(R u112 Z2466 112)⟩,⟨⟨(R u42 Z425 42),Z3327,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1204,Z4128,Z1204,Z1204⟩,Z1828,Z2652⟩,⟨⟨Z576,Z3898,Z576,Z576⟩,Z1389,(R u71 Z1994 71),Z2784⟩,⟨⟨Z766,Z3971,Z766,Z766⟩,Z1526,Z2232,(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3169,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,(R u42 Z1701 42),(R u57 Z2497 57)⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨Z1274,Z4152,Z1274,Z1274⟩,Z1850,Z2674⟩,⟨⟨(R Z627 u69 69),Z3914,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R u112 Z2042 112),Z2807⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,Z1544,(R Z2273 u106 106),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3220,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R Z2567 u178 178)⟩,⟨⟨Z510,Z3519,Z510,Z510⟩,(R (R Z1319 u89 89) u122 122),(R Z1900 u69 69),Z2704⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,(R u42 Z2128 42),Z2829⟩,⟨⟨(R Z895 u84 84),Z4007,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1569,(R u112 Z2357 112),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z4029,Z953,Z953⟩,(R Z1613 u160 160),(R u112 Z2414 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3277,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2630⟩,⟨⟨Z555,Z3817,Z555,Z555⟩,Z1377,(R u70 Z1950 70),Z2765⟩,⟨⟨(R u71 Z723 71),Z3955,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2205,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,(R Z4047 u84 84),Z1022,Z1022⟩,(R Z1639 u128 128),(R u112 Z2474 112)⟩,⟨⟨(R u42 Z434 42),Z3353,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u57 Z1220 57),Z4133,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1832,Z2656⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,Z1393,(R u71 Z2002 71),Z2791⟩,⟨⟨Z777,Z3975,Z777,Z777⟩,Z1531,(R u42 Z2239 42),Z2889⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1710 42),(R u57 Z2505 57)⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨(R Z1290 u154 154),Z4156,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1866,Z2679⟩,⟨⟨(R Z632 u69 69),Z3920,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1426 u84 84),Z2049,Z2811⟩,⟨⟨Z856,Z3991,Z856,Z856⟩,Z1549,(R u125 Z2305 125),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3234 u61 61) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2586⟩,⟨⟨Z519,Z3548,Z519,Z519⟩,(R Z1344 u155 155),(R Z1904 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,(R (R u42 Z2139 42) u170 170),Z2836⟩,⟨⟨Z902,Z4011,Z902,Z902⟩,Z1573,(R u112 Z2371 112),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3003 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z4016,Z919,Z919⟩,Z1583,Z2395⟩,⟨⟨(R u71 Z312 71),(R u125 Z3252 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R Z2593 u122 122)⟩,⟨⟨Z526,Z3641,Z526,Z526⟩,Z1353,(R u6 Z1921 6),Z2753⟩,⟨⟨(R u7 Z695 7),Z3944,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2170,Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3075 u188 188),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,(R Z4034 u84 84),Z963,Z963⟩,Z1619,Z2421⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1176,Z4110,Z1176,Z1176⟩,Z1802,(R Z2645 u123 123)⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,Z1382,(R u7 Z1967 7),Z2771⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,(R Z2221 u123 123),Z2868⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3143 121) 125),Z163,Z163⟩,⟨Z1041,Z4053,Z1041,Z1041⟩,(R u65 Z1670 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z450,Z3378,Z450,Z450⟩,⟨(R u57 Z1231 57),Z4138,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,Z2661⟩,⟨⟨Z607,Z3907,Z607,Z607⟩,Z1405,Z2017,Z2797⟩,⟨⟨Z792,Z3980,Z792,Z792⟩,Z1536,Z2257,Z2901⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 Z3192 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2553⟩,⟨⟨Z496,Z3470,Z496,Z496⟩,⟨(R Z1295 u154 154),Z4161,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1881,Z2690⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u42 Z2070 42) 57),Z2817⟩,⟨⟨Z868,Z3998,Z868,Z868⟩,Z1561,(R u42 Z2334 42),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3013 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4020,Z937,Z937⟩,Z1588,Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3265,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,(R Z2615 u179 179)⟩,⟨⟨Z534,Z3689,Z534,Z534⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1938 70),Z2757⟩,⟨⟨(R u7 Z704 7),Z3948,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1497,Z2190,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z974 u148 148),(R Z4039 u84 84),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1627,(R u112 Z2462 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1191,Z4125,Z1191,Z1191⟩,(R Z1825 u164 164),Z2649⟩,⟨⟨Z572,Z3895,Z572,Z572⟩,Z1386,(R u71 Z1988 71),Z2781⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1522,(R u42 Z2226 42),(R Z2881 u184 184)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R u57 Z2490 57)⟩,⟨⟨(R Z471 u106 106),Z3385,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1269,Z4149,Z1269,Z1269⟩,Z1847,Z2665⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1413,Z2038,Z2803⟩,⟨⟨(R u65 Z824 65),Z3984,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,(R u112 Z2267 112),Z2908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3210 u122 122) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4076,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u106 106),(R Z2564 u178 178)⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,Z1889,(R Z2698 u84 84)⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u125 Z1458 125),(R u57 Z2078 57),Z2821⟩,⟨⟨Z889,Z4004,Z889,Z889⟩,Z1565,Z2339,(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3057,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u84 84),Z4026,(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1609 u160 160),(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3271,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4100,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R Z2620 u179 179)⟩,⟨⟨(R Z552 u140 140),Z3757,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1946 70),Z2761⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R Z2196 u171 171),Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,(R Z4044 u84 84),Z1004,Z1004⟩,(R Z1636 u128 128),(R u112 Z2468 112)⟩,⟨⟨(R u42 Z428 42),Z3328,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R Z1210 u84 84),Z4129,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1829,Z2653⟩,⟨⟨Z577,Z3899,Z577,Z577⟩,Z1390,(R u71 Z1997 71),Z2785⟩,⟨⟨(R u112 Z769 112),Z3972,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1528,Z2233,(R Z2885 u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3172,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1065 6),Z4062,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1704 42),(R u57 Z2499 57)⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,⟨Z1275,Z4153,Z1275,Z1275⟩,Z1851,Z2675⟩,⟨⟨(R Z628 u69 69),Z3915,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u84 84),Z2043,Z2808⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,Z1545,Z2276,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3221,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2579⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,(R (R Z1320 u89 89) u122 122),(R Z1901 u69 69),Z2707⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,(R u42 Z2130 42),Z2833⟩,⟨⟨(R Z897 u84 84),Z4008,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1570,(R u112 Z2358 112),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3070,Z35,Z35⟩,⟨Z956,Z4030,Z956,Z956⟩,Z1614,(R u112 Z2415 112)⟩,⟨⟨Z368,Z3279,Z368,Z368⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,Z1797,Z2639⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,Z1378,(R u70 Z1951 70),Z2766⟩,⟨⟨(R u71 Z726 71),Z3956,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2214,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R u112 Z2476 112)⟩,⟨⟨(R u42 Z437 42),Z3372,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1833,Z2657⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,Z1394,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u112 Z778 112),Z3976,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1532,Z2243,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3179 u61 61) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z4067,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨(R Z1291 u154 154),Z4157,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1869,Z2681⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,(R Z1427 u84 84),(R u112 Z2051 112),Z2812⟩,⟨⟨Z858,Z3992,Z858,Z858⟩,Z1550,(R u125 Z2310 125),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3235 u61 61) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z521,Z3602,Z521,Z521⟩,(R Z1345 u155 155),Z1905,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z682,Z3940,Z682,Z682⟩,Z1487,(R (R u42 Z2140 42) u170 170),Z2837⟩,⟨⟨Z903,Z4012,Z903,Z903⟩,Z1578,(R Z2380 u106 106),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3010 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4017,Z921,Z921⟩,Z1584,Z2396⟩,⟨⟨(R u71 Z313 71),(R u125 Z3253 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2594⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,Z1354,(R u6 Z1923 6),Z2754⟩,⟨⟨(R u7 Z700 7),(R Z3945 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2175,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3076 u188 188),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z967,(R Z4035 u84 84),Z967,Z967⟩,Z1621,Z2425⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4111,Z1178,Z1178⟩,(R Z1820 u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,Z1383,(R u7 Z1968 7),Z2776⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1518,(R (R Z2222 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3144 121) 125),Z164,Z164⟩,⟨Z1043,Z4054,Z1043,Z1043⟩,(R u65 Z1673 65),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z453,Z3380,Z453,Z453⟩,⟨(R u57 Z1232 57),Z4139,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,Z2662⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1407,Z2023,Z2800⟩,⟨⟨(R u1 Z795 1),(R Z3981 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,Z2258,Z2904⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3193 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),Z2560⟩,⟨⟨Z500,Z3472,Z500,Z500⟩,⟨Z1306,Z4162,Z1306,Z1306⟩,Z1883,(R Z2695 u84 84)⟩,⟨⟨(R u6 Z653 6),Z3928,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u42 Z2072 42) 57),Z2818⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,Z1562,(R u42 Z2335 42),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4022,Z939,Z939⟩,Z1589,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3266,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R Z2616 u179 179)⟩,⟨⟨Z537,Z3696,Z537,Z537⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1940 70),Z2758⟩,⟨⟨(R u7 Z706 7),Z3949,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R Z2191 u171 171),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u148 148),(R Z4041 u84 84),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1630,(R u112 Z2463 112)⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨Z1193,Z4126,Z1193,Z1193⟩,Z1826,Z2650⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,Z1387,(R u71 Z1991 71),Z2782⟩,⟨⟨(R Z761 u48 48),Z3969,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1523,(R u42 Z2227 42),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3155 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1055 u69 69),Z4059,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u42 Z1695 42),(R u57 Z2493 57)⟩,⟨⟨(R Z472 u106 106),Z3386,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1271,Z4150,Z1271,Z1271⟩,Z1848,Z2666⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1414,(R u112 Z2039 112),Z2804⟩,⟨⟨(R u65 Z830 65),Z3985,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1541,(R u112 Z2268 112),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R Z2565 u178 178)⟩,⟨⟨Z506,Z3501,Z506,Z506⟩,⟨(R (R Z1317 u89 89) u122 122),Z4166,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1890,(R Z2699 u84 84)⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1475 u89 89),(R u57 Z2081 57),Z2823⟩,⟨⟨(R Z892 u84 84),Z4005,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1566,(R u42 Z2346 42),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u84 84),Z4027,(R Z948 u84 84),(R Z948 u84 84)⟩,(R Z1610 u160 160),(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3273,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,Z2626⟩,⟨⟨(R Z553 u140 140),Z3773,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1375,(R u70 Z1947 70),Z2762⟩,⟨⟨(R u71 Z720 71),Z3953,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2201,Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3103 u123 123) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,(R Z4045 u84 84),Z1013,Z1013⟩,(R Z1637 u128 128),(R u112 Z2470 112)⟩,⟨⟨(R u42 Z431 42),Z3351,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R Z1212 u84 84),Z4130,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1830,Z2654⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,Z1391,(R u71 Z1999 71),Z2786⟩,⟨⟨(R u112 Z772 112),Z3973,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1529,(R u42 Z2237 42),Z2886⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3173,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z4063,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨Z478,Z3422,Z478,Z478⟩,⟨Z1277,Z4154,Z1277,Z1277⟩,Z1852,Z2676⟩,⟨⟨(R Z630 u69 69),Z3916,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1423 u84 84),(R u112 Z2045 112),Z2809⟩,⟨⟨Z849,Z3989,Z849,Z849⟩,Z1546,Z2278,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3232 u61 61) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,Z1751,Z2580⟩,⟨⟨Z513,Z3545,Z513,Z513⟩,(R Z1321 u122 122),(R Z1902 u69 69),Z2713⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,(R u42 Z2132 42),Z2834⟩,⟨⟨Z898,Z4009,Z898,Z898⟩,Z1571,(R u112 Z2359 112),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3071,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4031,Z958,Z958⟩,Z1615,(R u112 Z2416 112)⟩,⟨⟨(R u1 Z370 1),Z3282,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4107,Z1163,Z1163⟩,Z1798,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,Z1379,Z1952,Z2767⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R (R Z2217 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3137 121) 125),Z141,Z141⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R u112 Z2479 112)⟩,⟨⟨(R u42 Z440 42),Z3373,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u57 Z1225 57),Z4135,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1835,Z2658⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1395,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u112 Z781 112),Z3977,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1533,(R u112 Z2254 112),Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3180 u61 61) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2511⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R Z1292 u154 154),Z4158,(R Z1292 u154 154),(R Z1292 u154 154)⟩,(R Z1874 u5 5),Z2684⟩,⟨⟨(R u6 Z638 6),Z3922,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u112 Z2054 112),Z2813⟩,⟨⟨Z860,Z3995,Z860,Z860⟩,Z1552,(R u125 Z2318 125),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3236 u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,(R Z1346 u155 155),(R u6 Z1914 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,Z1488,(R (R u42 Z2141 42) u170 170),Z2838⟩,⟨⟨Z905,Z4013,Z905,Z905⟩,Z1579,Z2382,(R u57 Z3000 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478987 ok2478987)
