import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2459800 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3260685) (lf 141841429446674) (lf 141841429446674)) (lf 15906218155) (lf 9445602264933327044768) (lf 4280131071041755430980)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995733) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 6375596059) (lf 138553901154406) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 121510599237829) (lf 131407411994831)) (node (lf 96218610196643) (lf 9298023808194401697964) (lf 999920078253801626) (lf 141303956054201))) (node (node (node (lf 148439304618014) (lf 92369177608216) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 55531042021443) (lf 1062977070778040516)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 4353710855362368028694) (lf 15906513101) (lf 130307900137643)) (node (lf 35736342732825) (lf 4501284810151336230954) (lf 119311441748167) (lf 1007733)) (node (lf 3837174995301750325284) (lf 69823216705567) (lf 139103053766813) (lf 8255135803))) (node (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 6912794691) (lf 131407143526599)) (node (node (lf 7969822190145161560200) (lf 128657088397396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 16040845519) (lf 7315693645)) (node (lf 15235080355) (lf 855787295844155546) (lf 66526426882133) (lf 1859763)) (node (lf 128104447385737) (lf 140200551866527) (lf 12913148743045081579550) (lf 2089087))) (node (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 5973270597) (lf 7047274537)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 14430134419) (lf 1135037413930401964)) (node (lf 125906229436579) (lf 106115557187757) (lf 136354006204568) (lf 8121147447)) (node (lf 129204227498147) (lf 106115691421857) (lf 6778806339) (lf 141304359002361)))) (node (node (node (node (lf 13020446866) (lf 3326223) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 13624713411) (lf 4280131069392286416932)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 1053962173398221003) (lf 128108541542568)) (node (node (lf 10805829783) (lf 139653681234026) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 990910679573217476) (lf 140203773452495)) (node (lf 127005338443943) (lf 9298023808193998979228) (lf 51133398294605) (lf 140754200232120))) (node (node (node (lf 13825851550) (lf 105563317338136) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 119307280507017) (lf 1572928) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957911) (lf 8707854109071898132676) (lf 129207851638955)) (node (lf 106113677893785) (lf 105016045559987) (lf 119311441649815) (lf 1007735)) (node (lf 3837174995301750308872) (lf 106115691405487) (lf 995415378645057692) (lf 563017031415988284))) (node (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (lf 105564995944616) (lf 56630687883331) (lf 1071984270166999238)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 1712332) (lf 68726792429645)) (node (lf 1351717) (lf 35738222026805) (lf 66526426882073) (lf 8121131109)) (node (lf 6789194545579406164104) (lf 9371810785588751548590) (lf 140202699612367) (lf 572024230268092478))) (node (node (node (lf 954862087250813074) (lf 125356405981236) (lf 954862087250813074) (lf 954862087250813074)) (lf 12550824083) (lf 468422745127436356) (lf 8121032805)) (node (node (lf 10805813403) (lf 1884262) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 1744981) (lf 7449960551)) (node (lf 125906229502117) (lf 103916399665309) (lf 122610379350227) (lf 7986798679)) (node (lf 129205167055019) (lf 141300197744801) (lf 6913024035) (lf 141304291885304)))) (node (node (node (node (lf 1376393) (lf 3227941) (lf 1376393) (lf 1376393)) (lf 3288719399) (lf 14161600707) (lf 128108474425509)) (node (node (lf 819742003801809042) (lf 117660227125306) (lf 819742003801809042) (lf 819742003801809042)) (lf 828761849185206420) (lf 5436448837) (lf 1925227)) (node (lf 12819095707) (lf 136902151184537) (lf 990910679573102740) (lf 1076488969238724782)) (node (lf 127005875298467) (lf 35738356211759) (lf 68725718605853) (lf 8389615723))) (node (node (node (lf 12013707411) (lf 1245208) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 125908377247941) (lf 4353900032388126785574)) (node (node (lf 119307280490633) (lf 136352327729216) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841255) (lf 14027448519) (lf 1062978719843958954)) (node (lf 105563922071704) (lf 103916399648923) (lf 122609976533143) (lf 1007715)) (node (lf 128104447402149) (lf 106115691372703) (lf 1826911) (lf 141304224653501))) (node (node (node (lf 86321931657363) (lf 126455112319016) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 120407194820755) (lf 128657222615126) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 6107619411) (lf 130307900350637)) (node (lf 55528894308389) (lf 68723570860085) (lf 8120901657) (lf 8389566549)) (node (lf 8560118009301034123400) (lf 9371806279240076607646) (lf 1144036915530088654) (lf 141304358887615))) (node (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 4279914871868140961828) (lf 113813212455107) (lf 66527500738601)) (node (node (lf 10805813397) (lf 2080894) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 4280040988602572242964) (lf 8523735143)) (node (lf 1026919682631049378) (lf 106115557138605) (lf 121510733439131) (lf 545000433883349080)) (node (lf 1053944579064430763) (lf 141300197728417) (lf 15369789603) (lf 3162371)))) (node (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 8338874188302428700867) (lf 130307766132933)) (node (node (lf 963870386419851410) (lf 126456320278586) (lf 963870386419851410) (lf 963870386419851410)) (lf 2287648496959042666518) (lf 14832738507) (lf 131407546245323)) (node (lf 14966841503) (lf 9150449853405433594008) (lf 4353827965996922093590) (lf 60480388137040)) (node (lf 1035927981531660455) (lf 34638576148527) (lf 121510733455565) (lf 8523833435))) (node (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (lf 4362477609) (lf 1026937276964839618) (lf 128108608643239)) (node (node (lf 7969714099905612644488) (lf 119860995244116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 14966972619) (lf 8389501035)) (node (lf 12013838499) (lf 105015911211163) (lf 999917878962077846) (lf 811059)) (node (lf 128104447402121) (lf 105015911309487) (lf 69825364451407) (lf 140754468831420))) (node (node (node (lf 117108525670547) (lf 139649252048936) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 126458200121538) (lf 7047274597)) (node (node (lf 981871590655615122) (lf 1785946) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 14295916739) (lf 139104127590573)) (node (lf 99517145063587) (lf 68723839311917) (lf 136903762026649) (lf 7852433461)) (node (lf 58827831861283) (lf 292768064666468384) (lf 1144036915261587614) (lf 140754603065534))) (node (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447603) (lf 129206375243971) (lf 860201)) (node (node (lf 14832345237) (lf 138553766936676) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 119311307530389) (lf 8523735087)) (node (lf 56628003282983) (lf 139101174472861) (lf 122610245001371) (lf 545000433077911608)) (node (lf 3288703013) (lf 7121298999747529801888) (lf 15772442819) (lf 3350935))))) (node (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 9445602263833815416992) (lf 4280131071041755430948)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 99517816152213) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (lf 106115288703129) (lf 121510599237781) (lf 131407411994799)) (node (lf 100616656707747) (lf 9298023808194401697948) (lf 990912328639266970) (lf 136904835801273))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 5704884293) (lf 1062977070778040484)) (node (node (lf 84122774184073) (lf 116561118134336) (lf 84122774184073) (lf 84122774184073)) (lf 4353710854812276670486) (lf 14832738501) (lf 131407411962059)) (node (lf 1297054836638056472) (lf 4501284810151336230938) (lf 119311441748119) (lf 958563)) (node (lf 3837138962656239321096) (lf 69823216672815) (lf 139103053717709) (lf 2072701))) (node (node (node (lf 15944596496403) (lf 102265856147496) (lf 15944596496403) (lf 15944596496403)) (lf 97318457409704) (lf 5839118407) (lf 131407143526567)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 8781650092566125297862) (lf 7315693613)) (node (lf 12013887651) (lf 846779546229620890) (lf 48934106603545) (lf 1728691)) (node (lf 128105521225897) (lf 140200551833775) (lf 122610245099727) (lf 572024230805094494))) (node (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 12282388643) (lf 4765294601) (lf 8121032807)) (node (node (lf 6241361947) (lf 138553095848026) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 14698569923) (lf 9298226494919463764140)) (node (lf 99517413531813) (lf 106115557187741) (lf 1794139) (lf 8523800679)) (node (lf 129205167038635) (lf 141300197744829) (lf 6778806307) (lf 141304359002305)))) (node (node (node (node (lf 2751668233) (lf 3211543) (lf 2751668233) (lf 2751668233)) (lf 15906218149) (lf 14161584323) (lf 4280131071041755185188)) (node (node (lf 118208171532435) (lf 139650191573046) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 1053962173398212802) (lf 1117020816129425576)) (node (node (lf 12819112095) (lf 138555109113976) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 990910679573217428) (lf 140203773452463)) (node (lf 127005875314855) (lf 1564735) (lf 68725718605909) (lf 136904768684216))) (node (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 117111747289283) (lf 1892455)) (node (node (lf 119309428007063) (lf 125357211287616) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 1695823) (lf 1071986469458690250)) (node (lf 88521290514584) (lf 105016045559979) (lf 122609976631495) (lf 974947)) (node (lf 97318121824421) (lf 106115691405471) (lf 1135028616763703452) (lf 563017030879117372))) (node (node (node (lf 46731190542357) (lf 119858042454056) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 120407060603027) (lf 1753174) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 1728595) (lf 68726792429613)) (node (lf 55528088969251) (lf 68723839311931) (lf 8120901717) (lf 8121131093)) (node (lf 8560118009301034123428) (lf 9371810785588751548574) (lf 140202699612319) (lf 572022031244836926))) (node (node (node (lf 954862087519248530) (lf 126455917625396) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 468422744456331272) (lf 860261)) (node (node (lf 10537361557) (lf 1917034) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 4280059004650550607940) (lf 8523735147)) (node (lf 810742502202319010) (lf 139100906021045) (lf 122610379350219) (lf 7986798647)) (node (lf 129205167022243) (lf 106115557171361) (lf 15504023779) (lf 141304291885248)))) (node (node (node (node (lf 368669) (lf 3342667) (lf 368669) (lf 368669)) (lf 7449468971) (lf 15235342531) (lf 130307497681093)) (node (node (lf 963857191877664914) (lf 119859250413626) (lf 963857191877664914) (lf 963857191877664914)) (lf 846776247694688404) (lf 6241787981) (lf 4501501009324950700106)) (node (lf 14966579355) (lf 136901614182553) (lf 1761367) (lf 1144045712696787118)) (node (lf 127005875364007) (lf 35738356211743) (lf 68725718556749) (lf 8389615707))) (node (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 4362477615) (lf 116561924366530) (lf 4353927054535982366758)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 105015642841239) (lf 14966989007) (lf 1071985919098699946)) (node (lf 3422855203) (lf 103916399583387) (lf 999917878962176198) (lf 1007699)) (node (lf 97318121824393) (lf 140200686117047) (lf 52232909938767) (lf 141304224522429))) (node (node (node (lf 99516071190675) (lf 128654135607336) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 127008023109831) (lf 1908841)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 5839151171) (lf 139104127639757)) (node (lf 10773132750418941878306) (lf 35738221977645) (lf 136903762043093) (lf 8389566517)) (node (lf 8560118009301034107016) (lf 1581121) (lf 1004422578034032798) (lf 141304358756543))) (node (node (node (lf 30238650343447) (lf 139650057355316) (lf 30238650343447) (lf 30238650343447)) (lf 4279914871868140961812) (lf 120410416455883) (lf 7047258153)) (node (node (lf 12684894365) (lf 126459138850916) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 4280059003001081724948) (lf 7449927759)) (node (lf 1026919682631073957) (lf 106115557138589) (lf 121510733373595) (lf 545000433883349048)) (node (lf 1053944578930204834) (lf 141300197695665) (lf 15772475619) (lf 3195139)))) (node (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 1613893) (lf 130307766132901)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 4353710855362368127014) (lf 15906480331) (lf 131407546245291)) (node (lf 8191210140627843104918) (lf 9150449853405433495704) (lf 4353854988144777674774) (lf 60480388137008)) (node (lf 1035927981531652258) (lf 34638576148511) (lf 139103053766869) (lf 8523833403))) (node (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (lf 97318524526761) (lf 125358554316997) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 1736788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 16040714443) (lf 7315742797)) (node (lf 15235063971) (lf 102816351084699) (lf 999917328870719638) (lf 679987)) (node (lf 97318121808009) (lf 105015911309471) (lf 69825364451359) (lf 140754468700348))) (node (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 126458200178887) (lf 57731273498665)) (node (node (lf 981886983952629915) (lf 125358956118106) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 14295916691) (lf 1135037413930598604)) (node (lf 125905424130211) (lf 68723839311901) (lf 136354006221012) (lf 8523817079)) (node (lf 102816082665643) (lf 292768064398032928) (lf 1859683) (lf 140754602934462))) (node (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740197) (lf 129207314784459) (lf 8121032745)) (node (node (lf 14832607389) (lf 139653278580836) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 121510330785989) (lf 69826438324327)) (node (lf 56628540153895) (lf 139100905971885) (lf 120410684874907) (lf 544999333566283832)) (node (lf 11879686315) (lf 9445602264933595545776) (lf 15772442787) (lf 3178765))))) (node (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 1597507) (lf 3984965149814424109092)) (node (node (lf 118208171548823) (lf 128655075131446) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 981897982156300482) (lf 136355080093924)) (node (node (lf 6375858207) (lf 136355146301546) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 119311307415701) (lf 140203773485263)) (node (lf 127004935774371) (lf 9298023808194401632412) (lf 999919527894007962) (lf 140754200363224))) (node (node (node (lf 1695903) (lf 100065759117336) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 6778626117) (lf 1044961022799544484)) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091763) (lf 15906480325) (lf 131407411962027)) (node (lf 106113677910173) (lf 4501275802401721630746) (lf 122610110881991) (lf 958547)) (node (lf 3837174991453258285064) (lf 69823216672799) (lf 139103053717661) (lf 563017031416119388))) (node (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 105564995961004) (lf 6912860231) (lf 127008828350631)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 663629) (lf 8389501005)) (node (lf 15235113123) (lf 855786745484361882) (lf 8120901719) (lf 15168323762)) (node (lf 128104984289417) (lf 140200551833759) (lf 140202699612375) (lf 572024230805094462))) (node (node (node (lf 810733705035423890) (lf 119858847760436) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282388627) (lf 5973352519) (lf 66527500754985)) (node (node (lf 2214830101) (lf 139652607492186) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 14698569875) (lf 1135037413527748780)) (node (lf 125905692598437) (lf 139101174472891) (lf 52233044189259) (lf 8523800663)) (node (lf 102816082649251) (lf 141300197744825) (lf 7181492323) (lf 141304358969537)))) (node (node (node (node (lf 11275534473) (lf 3178785) (lf 11275534473) (lf 11275534473)) (lf 15906349229) (lf 15235326147) (lf 130307766132963)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571364) (lf 1679437) (lf 136355080093864)) (node (node (lf 14966595743) (lf 139654620758136) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 972894631594852500) (lf 1144045712696983758)) (node (lf 100617059360931) (lf 35738356244535) (lf 51133398294557) (lf 1153058409375531192))) (node (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 125907840311491) (lf 4353927054535982596166)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091735) (lf 6376005711) (lf 1071986469458690218)) (node (lf 105563922088092) (lf 105016045559963) (lf 122609976631447) (lf 974931)) (node (lf 101716168335525) (lf 140200686117051) (lf 1135028616763637916) (lf 563013732344234044))) (node (node (node (lf 46732801155093) (lf 1376296) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 118211393151171) (lf 1044962122311188646)) (node (node (lf 120409073885339) (lf 125358687682646) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 5839167571) (lf 139104127639781)) (node (lf 29140078370853) (lf 33539064504365) (lf 5973385241) (lf 8121131061)) (node (lf 8560081976655523119240) (lf 9371810785588751483038) (lf 140202699579599) (lf 4686022498755334094910))) (node (node (node (lf 954862087519273109) (lf 128654940913716) (lf 954862087519273109) (lf 954862087519273109)) (lf 1482805) (lf 1663051) (lf 7047258153)) (node (node (lf 12684861595) (lf 2031736) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 3394597273064513765396) (lf 7449960527)) (node (lf 1026915284316102818) (lf 139100906021037) (lf 122610379350171) (lf 7986667575)) (node (lf 837765199746654370) (lf 141300197728441) (lf 15772459235) (lf 141304291852480)))) (node (node (node (node (lf 630813) (lf 3277149) (lf 630813) (lf 630813)) (lf 7449468967) (lf 14161633475) (lf 130307497681061)) (node (node (lf 963870386017198226) (lf 1523770) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163456660) (lf 7315628109) (lf 4501501009324950700074)) (node (lf 12819095703) (lf 7084382990303170461848) (lf 4353854988144777773126) (lf 1144045712428351662)) (node (lf 819750800968704162) (lf 69823350956087) (lf 68725718556701) (lf 8389615675))) (node (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 125358017388738) (lf 131407277777123)) (node (node (lf 119307817394313) (lf 139650862661696) (lf 119307817394313) (lf 119307817394313)) (lf 100617327796375) (lf 16040730831) (lf 1941613)) (node (lf 11208532131) (lf 105015911276715) (lf 999917878962176150) (lf 1007667)) (node (lf 128104984289447) (lf 140200686117039) (lf 69825364451415) (lf 139104127525053))) (node (node (node (lf 117108257235091) (lf 136350717116456) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 117661570228418) (lf 7047274597)) (node (node (lf 120409073868947) (lf 138552827412566) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 14430150867) (lf 139104127639725)) (node (lf 10773348927599370608674) (lf 35738221977629) (lf 119311441764505) (lf 7852564565)) (node (lf 1400875) (lf 292768064666533936) (lf 1144036915530088606) (lf 140203773386943))) (node (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 4279896855820162596884) (lf 129206509478091) (lf 991337)) (node (node (lf 14832378013) (lf 128658162139236) (lf 14832378013) (lf 14832378013)) (lf 106115288719529) (lf 4280059004650550493204) (lf 7449927727)) (node (lf 1368103) (lf 139101174472885) (lf 122610245066955) (lf 545000433883217976)) (node (lf 1053944579064422562) (lf 141300197695649) (lf 15504007363) (lf 3219847)))) (node (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 5704818755) (lf 128108474179749)) (node (node (lf 3246879172297385738248) (lf 136351925076026) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368126998) (lf 14027432133) (lf 130307900334283)) (node (lf 1318945) (lf 9150449853405299277976) (lf 4353854987594686316566) (lf 60480119504944)) (node (lf 1384489) (lf 69823216705591) (lf 121510733455517) (lf 8255266907))) (node (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 1630279) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 125358553464916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 14966972615) (lf 68726792478821)) (node (lf 11476983971) (lf 855787295844221098) (lf 1777753) (lf 4501537042519412064306)) (node (lf 128104984289445) (lf 140200551866551) (lf 69825364418639) (lf 139104060407996))) (node (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 1035945575865442498) (lf 8121032807)) (node (node (lf 981886983818403986) (lf 126458467762266) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 14698602707) (lf 1135037413930598572)) (node (lf 99517413499043) (lf 68723570810909) (lf 119311374647448) (lf 8121147495)) (node (lf 129204361732267) (lf 106115691421881) (lf 6913040483) (lf 1153061708313116862))) (node (node (node (lf 10256632915856673923090) (lf 119858981978166) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 101716973740181) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 121510330785941) (lf 69826438291535)) (node (lf 56628540137507) (lf 139100905971869) (lf 999920078253867210) (lf 141303956185305)) (node (lf 11611234469) (lf 9445602264933595545760) (lf 8634112179769926238370) (lf 3195149))))) (node (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 13356277955) (lf 4280113054993776934948)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 1053955576194228418) (lf 1117020816129425576)) (node (node (lf 10805829787) (lf 138554169589866) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 121510330671253) (lf 140203773485231)) (node (lf 100617059377319) (lf 9298010295745849426076) (lf 1810525) (lf 140754200363192))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 6778691653) (lf 1062975421309026468)) (node (node (lf 119307280507029) (lf 119859653066816) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957927) (lf 15906611405) (lf 131407411765419)) (node (lf 106113677910169) (lf 4501284809600976371738) (lf 122610110881943) (lf 958515)) (node (lf 3837174995301750325256) (lf 106115691405495) (lf 1135028616763703500) (lf 563017031416119356))) (node (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 105564995961000) (lf 6912925767) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 1712334) (lf 8389500973)) (node (lf 8338730055520019054755) (lf 1548349) (lf 5973401625) (lf 8389599349)) (node (lf 128105521160329) (lf 7084410014100092207262) (lf 122610245099679) (lf 572024230804963390))) (node (node (node (lf 954848893111279762) (lf 1474612) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824099) (lf 5973270537) (lf 7047274537)) (node (node (lf 6241624093) (lf 1867876) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 8043744303020015894674) (lf 1957999)) (node (lf 125906229469349) (lf 103916399665325) (lf 52233044189211) (lf 8523800631)) (node (lf 129204361715875) (lf 141300197744817) (lf 6913024067) (lf 141304224751809)))) (node (node (node (node (lf 1245321) (lf 3195173) (lf 1245321) (lf 1245321)) (lf 8707709976289488486564) (lf 13624729795) (lf 128108474425541)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 6241755211) (lf 136355080077480)) (node (node (lf 10671579287) (lf 139654889193596) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 990909030104334484) (lf 1144045712696983726)) (node (lf 127005338427555) (lf 69823350956091) (lf 68725718605901) (lf 8523849851))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 125908377182403) (lf 4353927054535982596134)) (node (node (lf 119307817394325) (lf 128655746220096) (lf 119307817394325) (lf 119307817394325)) (lf 101717107859607) (lf 7449862223) (lf 1071986469458493610)) (node (lf 105563922088088) (lf 103916399648939) (lf 118211661586583) (lf 974899)) (node (lf 92919941079177) (lf 106115691372719) (lf 1135028616360984732) (lf 141304224653533))) (node (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 126458199326806) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 6107603027) (lf 130307900350669)) (node (lf 55528357437477) (lf 33539064504349) (lf 66526426865689) (lf 8389566565)) (node (lf 8560118005452542083208) (lf 9371810785588483047582) (lf 140202699579551) (lf 141304358887647))) (node (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 12175256455500821782594) (lf 8121032805)) (node (node (lf 14832345243) (lf 2064508) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 4280059004650550607892) (lf 7449960495)) (node (lf 1026919682362613922) (lf 139100906021021) (lf 121510733439179) (lf 2039929)) (node (lf 1053937981860438178) (lf 141300197728433) (lf 15369789635) (lf 141304157634752)))) (node (node (node (node (lf 147339658756124) (lf 3342687) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 15235375299) (lf 125909316706469)) (node (node (lf 963870386419859607) (lf 125356808634426) (lf 963870386419859607) (lf 963870386419859607)) (lf 1499191) (lf 13758980293) (lf 131407546245347)) (node (lf 14966579351) (lf 9150449853405433594024) (lf 4353854988144777773078) (lf 7449976881)) (node (lf 1035923583082487970) (lf 69823350956063) (lf 12839352759550854397980) (lf 8523833451))) (node (node (node (lf 12013723795) (lf 128653061865496) (lf 12013723795) (lf 12013723795)) (lf 4362477613) (lf 125358554259650) (lf 128108608643271)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 13893198023) (lf 7315742821)) (node (lf 11476967587) (lf 105015911276699) (lf 972895731106496662) (lf 811091)) (node (lf 128105521160359) (lf 140200686117023) (lf 52232909938719) (lf 140754468831452))) (node (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 126457663250626) (lf 66527500755045)) (node (node (lf 837756402579759250) (lf 139652339056726) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 14698586323) (lf 139104127590605)) (node (lf 95119098552483) (lf 68723839311925) (lf 136903762043033) (lf 7852564533)) (node (lf 58827831894059) (lf 292768064666533920) (lf 1144036915530023070) (lf 140754603065566))) (node (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 4279914870218672078868) (lf 120410282221763) (lf 8121032745)) (node (node (lf 12684861589) (lf 136354743648356) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 119311307530437) (lf 8523735119)) (node (lf 56627600613411) (lf 139101174472877) (lf 122610245066907) (lf 4464643554372395663416)) (node (lf 4094009387) (lf 141300197630113) (lf 15504007331) (lf 3227907)))) (node (node (node (node (lf 13691617436) (lf 3219847) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 6778560579) (lf 130307497435301)) (node (node (lf 3246879176145877762056) (lf 138550948364346) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353683833214512447510) (lf 14832771277) (lf 130307900334251)) (node (lf 35736342749209) (lf 1531963) (lf 122610110882003) (lf 974965)) (node (lf 31339370061861) (lf 69823216705583) (lf 139103053766861) (lf 8255266875))) (node (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 5839052867) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 126458065109076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 16040714439) (lf 8389501029)) (node (lf 12013854883) (lf 855787295844221082) (lf 5973401685) (lf 1859795)) (node (lf 128105521160357) (lf 140200551866543) (lf 69825364418591) (lf 1153060608667254972))) (node (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 5436399685) (lf 860263)) (node (node (lf 981886983952621714) (lf 128657491050586) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 14430134467) (lf 1067481769849749676)) (node (lf 125905692565667) (lf 106115557187765) (lf 136354006220952) (lf 8121147479)) (node (lf 102815948431523) (lf 106115691421873) (lf 7181475939) (lf 140203706269886))) (node (node (node (lf 100615582834835) (lf 1490998) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995749) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 117112149942421) (lf 140203773485287)) (node (lf 56628540203047) (lf 7084401006900703232156) (lf 999920078253867162) (lf 141303956185273)) (node (lf 12684992683) (lf 9445602264933595480224) (lf 1876069) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2459800 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c3c7879911de23641b7801f136f167c4d8c583135313944c9c4e3001126264c489930e7e1d041a189a9136223c43c7879911de23641b7836d0b0626ce2cf801e936326a44c489930e820d0c1a2873f07820efc4c380290d5e26d4477879311b217242c249a99312264c3a08343068a265447883c1077e00a423a84811361264e4c4899311e226dc4c386b313660d0c1a0826704d226a400449b3932623c44db89870d661ab44c489b5136623bc3c988d9090200a41df89ab068926de4c988f113120f041a083450e86099c134800913661ac44da88ef0f2623642e58584936b0dbc4b849b3890611e44d8c8d90f2623bc4d7c36f135b0db400f499393121e3c3cc88ef11b2264c2418995068626ae133899984d200224cac78f11de0dbc4cc49938d6225c41b785a106861d0c2c14989932603b44c480d301aa26044d3898711e21e3c4cc88ef12e226524d3c6ad0d6608344cdc49b003d26264c980ed11b2266c3c989889327264c06a803504d200f406480cf11b20cf43cc879311e223bc1df83ad12e200a44548995096e12e429d87b9134b232c4cec7e11261264e4c0899d01a603344c9800904ce0cf44d286ad0d6625c424088ef00521e3c4d3499d935623b44c0872911b21e643c988f111de26740048267067a26941de83ad0d5a21fc45486cd05a226b24cec99d01b203bc46c879311de26ac4768981135e0cf44d289a90d6526be394826104b61ef443f88670d9a0b2c4d6c93b11cd267646c879311de1e6447889ab11da26043948721018a0f044b8833d0d5a098412d86ff10fe219c47482cb133926ae4c089ad04ce0cdc004899311b226ac3cc8793022623c44d088ee9327034c0668983090625c435988ef0f1e264a4d6c981067a04444d286ad0d66126c4d4800913560334240801f0052082c11281469357236406c87990f2603bc47888ef0fc21eea4d4c48308fe23640148799134f0efc47849a5822208a40148705097623c44ca878f0f3223bc46c89a3819a25c24cdc8d90f2623bc3cc88f1132a0cb4076836506da0dac454801f10ce11e424c84751336033c08980090bf61ab437f88e9133e23b44d0c7e10fb5267e394872105ba267632e8772933723643c988ef0f3223c439480290e0e1ab42f687b711ce1f844c288ec93331e3c3cc88ef11b20db44cbc47b003d265635886af0bf217ec00480d5019e23643cc899391e2261e38388058e0a00a23fec8050feb005c3fa87fc926f0ccc07680d301aa261c49b88f10f2e1e3c475898992e223ba4c3c729130e00244c18988930f262c0a3898711d61ab435889918976263e1138028930f1ca44c3498d8dd218ba4c5c7290bf6262647589878f2223bc1b2836b1152219c4c2c2dd1275260e2fc84830d6124de06a80d3066603b42ff820d003e129c24d857d0b92171401488cb126e1b7438386b3130317e44bfc5fb001124de334836506d622a443382dd126d1fc600080170fe220743fd49798f2e23c439480cd01aa034c4bc80290b9215f423e84bb08e6002400f826703be1b6419e88e7077a0eb443f88a912f623b44bec7e10fad25e63cb88f10e5203341df89790936007c10086d9067a239c13087bb10fe1f8c3f088a911da25ee168893a92f31e5c478857d0b8a232c3dd89778fc61f844548931926223b24bac931119525ce29e877092bb135c3948973090212e423e847311d615fc3c887970f3e23bc478889501aa0334004801f04ce077c1b6833d0f761ef41de87e10db2082c43f88ed11ce257449d497389ae160c2be85c9098223c43cd87970f1e225447588ef019a25c43de83330d5d25c636a86d3003d25be24085c90af925b612d835f067d25ae47689170ef525a63a0894692cf1d9c1ce87c492cb1afc4b1c3570f4d25863b4862c92bf11f420c495d85860b2c146886692b700843f9881f10092566402802092af0b443b9495584a61cf24a9c40d08121aaa3bdc65d0ee11de63bd871f0ef1254626f894f89c200224a6c1850c99250e3a5894511d21f843f188a91262250c465494b810e14da4a2c65d0eba1dca4a1c94510fe1d844a14945928a14f44a4c6750ef5251e0c5864c928b25143a085f50bee002404685350a6e1f4c32282c0928b1d1413282630012114429b8533056a1f3c328493b8e9219a43b94939885e1432498c5130ebe24ec4988938928719d43b9493f922e22ec3a5877492630b0c17382e905ba21344188867126224fc48b89418cea1dc249fc74309b2136c0308009127b056414849318e8624c249dc75f0a2624e416182d105ce0ba416e887f109a20c443382590e8a24cc49d877112631d243a588e7126222ea49dc53d122e018428587b3051d24e633a89378ebe15143bc493580c21432499c65d0cd223a42f588e6925f24cc45688770cba24bc48d82d505ae1dc4161884510521d243a588ab1262228a499c92f05860b4417382e905ba220c42d8841104a19743b887490e96220443c893182ce0184148492f8cea1de2496c65d10d52496492891c92570b7443b4925923e24940b3892990ee0b9c42049278cba22fa492c91f05aa0b440b388449247151446549218a8a21ea48fc2c3051a247648d887705ba216a48dc2cb05a2217a48cc91911ee195447f49198cd21974479491791da245645d85411195244e3b887490e9622f2488c0eb003d) (ReplayFast.packedGroup 6 0x1e5c478879111de1e7446c836f06da007c4e3858108e6250c3ef49c792ee23ac49889370f2e23c419687de92f325e43de498b83ca0d12498c97711d61e44477879711e21e7446c8937137e0efc3ec87e10fc622a42e289311195257637488e8927f126c2c14937926625dc475879711e21e44477879d11b224fc3e787bb06de0db400f87b7093624dc3a183310b0524de4bb88eb0f2e23c43ce88d9127e26fc38588e90f2223bc49987cf0faa088c3dd836f06da007c3db86d711ce195425286b506d6219c1b288a9068e171411385cb068a03542bb893711da257443f82c50e6a1c8413980410a1e271c45d496b82f618ba4aec2c105720bfc049493792ee23ac3cb88f1127e1e7446c87d5137e088c1a285770e8a1e4447789330f9e1eec1b7836d003e1edc36b88e706d624dc4c58170927f24cc4bb88eb0f2e23c43c888ef0f3a236449f87d1128612ec2c0832d0f7524fe499897711d61e5c478879111de1e7446c87290e4224fc4ae8709097623a42be84dd0fb61f844b549c389361eda4c4c743066215fa49fc97711d61e5c478879111de1f6c3f188a90fc223b44c4836b10ce0b74499879d11b21ca44e1857f09ae137449f49c392ee23ac3c888ef06d6219c16e879711e21e7446c872101a600a4385894511d126264bb88eb0f3a23644c4833d067e088c4cfc0d300512626499897711d61e44477879d11b21d0c3de89790afd24ce4bb88eb0f2e23c43c888ef0f3a23642cf85a1003e0db44c48943133e24cc3ed499f937e15b44cac1db0681250e1e083bf005124ce4bb88eb0f3a23643c888ef0b3622ec499879711e21d0c3f088ed04c221fc12d88670fc622a41628942931324cc134826700121d0c3a0897711d61e7446c879111de166c45d85870f2e23c439987210b9211f42c283370fbe1f6c25f87e10832106c4e1493392ee23ac3c888ef0f3a23642cf85a1003e0db42cd879711e21ca43908989067a0cfc10081db0ae2034c2b680290f721f8447687df0e8a1c2425f893311d21dc44b5853d0a6526264ca897711d61e44477879d11b2167c2d0801f06da1e5c47883ad07820ef41df88a9005221fc4df899f068615c44c449dd8bee1d124ecc5f10e8926263c888ef0f3a23642cf85a1003e166c45d879711e21ca439089890fae1c244ec88e893b71adc30049d98f721ad436c88e70caa271a4ebc07b00f205fa4eac4ef13a720c4026886682ff05f40bf895b92b600024cfc1df067226a42c2499592ee23ac3c888ef0f3a23642cf85a1003e0db43cb88f10e521c842b7856b0ae60d0c19f81db075a0f041de88a9005221fc25d87d713131d143f088ed1266255a4bbc99511e226244cf89d312ee232a4e9c6a70d5207a40f58951137200a425b847f097214ec00489d1806e1d124dcc3c10b9e1f7a4cec4db0e8926564dc88ef133e26240f481eb03c61e644ca88d90906120423d89a9001200a400f80d504d216844e64977937223bc4c4899f0d4e07a44bb83ad078222a401484b9133a1f5a4bbc989133e26e447786a712ee1f624dcc99f131207a40f581e30f1e1e4c47888d90906120423d89a9001200a400f89b901aa09a41e089cf81f60cfa4e6c33f023215fa4dcc99f131207a40f5878f0f2623c446c8483137e00244dbc0d50afd267e4c481eb0e621c844db873f135223643c988ef133e1aac35a86cd11ce26e400484db1176109c335860093731cfc26c8411117626e44e349cb80ee0a724e4c17b0535271e3988721138b109c30049c180ee145a4dcc6530caa1924474499f931207ac4db89a911b21e4c477879911e22544465899f0d3625dc3dc49b7931207a40f189b7137223c43c7879911de236406980d5019a00a44c08971003e1aac2cf84c10af926e64db898903d2078c4dc88ef0f26236406980d5019a26fc4c38981003e15f425386aa937326244db833b133e26e44c489b7067627043528744938326240f180ef003e168c19c8971133e07a439487210d5617cc4c087b90fbe23a406787e1005217344b549b7938a26244cf89b70b0a23643cc88f10f2623bc4e089c70f5e1f5a4e3c9c5133e26dc2c288d90f3223c43c988ef0e421aac3dc85f30fc61f843ef88e9115223b41de887f05a225124e2c989133e26dc2c288d90f3223c43c988ef0e421a6c4c386ff078223a419f826104b61ee443f88670fc61f8445488ed058a25124e1c4eb0a7a14cc48b49c193821ef434d87de93830cd44dcc7bd0d3e1d124dbc99f131207a40f581e3136e23643cc879311e223bc4e089c3137227143e987ba938b26240f181eb03d226dc46c879311de267c3cc88f11382270c35586cd11ce1ca419f87d904c2096c3f187e110fe219c45488ed058a24ea4e1c69b0f9e1ee24e0c7410d3e1ee43e9833e93731aac3d787d9066a1d124dbc583137e23c43c788ef136e168400f499f931207a40f58333137223c44cf88ef0f2623644d48585137f172c4d2c5c90051267e4dc88f113120cac19781eb03c60dbc1b2836b136a007c4548867134a26f4474899f0fc21d1435287d8937b17cc3a2499f933e23b24d2c8670e521cfc4a886ab1196261c4d287b70fb6161c2d184a3022e22ec4df89bd127e23b24dec9bb137a239a4dfc2c3058a0aec43f49bd8e661c84213853f09d526ee31386210d0605aa4d2c951134926e64c4833303d6)) (q (ReplayFast.packedGroup 6 0x111c28c4bdf8f0610025eec4d10a2d2f6e12c874497b31bec3e14bd7873a1f1a5eac7490c052f4e1c5829c97a31f8c5724bcf800a03545a14bcd86ae1d4c3d64bcb82861d125e4c74716371e4458d4bc7924a1dca5e2c7430906260c19d858497870b2c4a24bc189a227025dfc7930f512ef635f87ac97771e4c3d24bb9865e1ac25dbc2f908012c9e3ca8b26976b135c3a24bb385a2295251ec79514792ec635f87a4975f1c543554bad84b60cfa5d5c06101812ea635a87a4974f0d5c5d2c7530f512e8e17f80be9743098c3a24b9f8dd22e762f2862c97370e2c14d4b99849a09c25cbc05b05252e560b3868c9727021c5144b91862e018418d4b8f96da1d125c6c75702a227d25c5c1510c0d2e263528344970f155c5564b5d8f2e2d725c2c7970f852e0e02682749703093439e4b7f8a9a13ba5bec75516f705441384b7984720f525bbc4270c092dd60a8860496e7177439e4b718be61aaa591c74b0a9e2c8a5b7c0b70ab92c863b48b2096db000c00285fc96d71da42668b2093831db44e04b698472069a592c54316492d9e01e80d8964b1d645924b6584721c6a5b1c42709d52d8635e860296bf13342754b5d8dd61f0a5adc4e501ad2d662cd857c96af177c35b860296ab1b9c3eb4b5385fa0af25a8c3090f0d2d3e3a787a4969b13342774b4b899a1cf25a4c1910ca12d1e0c8864c968b121c2be4b43890e16125a0c5fd0e892cfe2438582967b1bec316443f8e9e10fa59dc2f304b20a3259cc7490eba195c3b84b378df618ba59ac2eb0ef110fe3c88b34884b1094300441f883e10fc2354b358d7a1e9a4aac79f12a92cce3a485df0d6e19a430047f3903e1fca3fec7fd00412cc621e8518965f01dc14f4b2d849a0a72595c7970df60e544bb47fb8ff6005a594c3470f512c9e1a887a8964b133402684ee96470ba43ba4b21888e145258fc3570f512c76026827296371ae43d24a3b89ba28ea58cc38f0f912c5e2ef8b158d7a18021c1c409092e10e21c0c38300320e02589c135055e0a42588c4d70afd2c3e3c787a8961b00dc0484b0b85ea2c260c581d0943b0de450e4b07894212743104b0585ea0ae2581c66b11ed2c064e1848495ff128c2194afd894610e257dc6790cd6213a57cc8cd0caa233a57bc6790052197c384885095e72bbc36b86d915e52bd62f5862495e726cc00f8af186f21eea577c7b70f720ddc4d94aed91ae154c4634aeb8cb219cc4284ae989ba16142be853b006a168406b4ae7821204541ff49b38b4226ca572c3b30fb52b8e1ba828e95c30b9c3bc4a298aaa28a253bc54514ed2b7e3cc87c695bb1e645554adb8482074a56cc18305792b5e3a182ba95ab1d743bd4ad38f361f1a568c74d102d2b3e35a8620959b1d343b94acb8dce1f0a564c19105792b1e3b08772958b19ec3bc46458c8a1d12561c209003d2b063388772957f0e543e24abd8cee1dca55dc30b0f0d2ae637887ca956f17cc3244ab582ea0af2559c5570f152ac61ca829a955f18843d7850895571d9c5554aad86161e22555c3950f8d2aa61c787c6954f0dec3dc4aa58ebe179432e8aa3888e18b2550c5ed0e892a7e02d80d5007d2a761718a5295371d6c3b84a998eb61dd254bc65d0ef12a5611f83f89527096c1af828c952319d43bc48178ec21dd2404c8170ff300843fc8808951f0d4419149fb8ea627ea546c7410d592a2e1c587c69513101c22b46fd8ec61bf2543c2f30f152a161b587bc950703541a24a8186ea1eea53fc75b0f8d1bf637e87c294fb1d8c53dc6f10f8529e61ba828c94ef1d7c3b84a758766288a539c6f10c17177431646058c0a1c8c3054a47874e291a538c18b0c9529be13083bd067d29b611c81a894d71734534c7090fad299e0c58a1a94cb08940144a63887a18b2530c2f30f11297e182878894bb16c43e14a5b8de21f1252cc2530535295e2d887c694ab1d8452644f58f8e12bc3e244ed89da1c9427a4a538e9a1dd2528c4710831293e2418582949b1d1c3ba46f78dee1f0a525c37505da0ff2524c36b067d291e13082ba948b1d7c3ba4a438b6a1f1a520c431003d28fe12c82f3057528f61a587a89477170c51cc4810b0928de2158508946b1b6400f4a338d020c3c3c34a3188a214ea517c5530f1528b62a9878894570c143c34a2989aa14da513c3ad12d928962d885349447096417682ba9443171c29d4a1f8906161250ec377003d286e12c82ef057928663f38788942f0c243c54a158602059c0e54a138b8a14ea508c7e7141f0be43c34a0d8eb209d2505c7e30f6d28263f38a0785f21e22502c67d0f09280e36687b8940310f428a49ff84b20bcc15e49fd8fc60dd43dc49fb849e0d4413849f98946007a4fbc755084e181a4fac5dd0c0527ce07d85ad0932129c35849f1886214144f7c29313db0dcc4f5c371003d270e24c89c293d313542a9853493cf189431184a50865279625f896293c71c2c4f0c4bf0051277e0f586b2938f1d2c3b84979830a1a0432649778eb61f124bac6bd126d258e1148028926f1d4c4b149338936080400f493192ee23ac3ce879111b223bc4998937126225e44bb88eb0f3a23643c888ef0f2e23c449989370f761f8447687e312ea22a2498c97711d61e44477879711e224c449989370f761f8447687e311521e7446c857f12eb13744ba4937926224dc499897711d6) (ReplayFast.packedGroup 6 0x23ea58acc5f1629366e4468aab10e936662ef86009ae717b46a78d7297af1d9c5eb4d978ba213042eb8023022e1c5431d85369b2b130438a8d93804617626c8c5fb0bab09743a245d18baa00942e84d8f8f2a1e3c4504d8d89b217e43a24d8b822e024a6c4c8ed1b0f15444184d859ade23b26c1c117013136062fa864892bb25744754d7f8cda19dc47b4d7d84ba1d1409d828c9af70a3c14a825d02d935e66bb8841059e20826bbc2e5059a20926bac6b90d7e23d26b9c4d70bda10bc241850f0d5635042c186cf122135c610f80289adf232c2a488309adb001c0a184850d6535866ae8d61112935ae6b385ad0a1135a621780089acf143407c85089acb097c4ce4d4f8b32353a6b1c08d057535863d38d5f86a2219a6aec7930f2a224a6adc409085635526a6c00304be35326acc795164e1e9435f88689aaf006c06b4d558d5635043724d53910e002409e82b89a6704dc6994d5182a227ea6a7c56b0b3a350400f4d4d80b6352e148828f041205b26a4c4d7090611ec2b584350a112dee12782d916f5351e1c682cd07a935162f684d7085e350e24184189a831aac10086b29a7f1dac6404d3383fa05aa640c253071a0b344e44c13829e27d23bdc75d0ef5303e3aa8c80903f1d44607481b89be304a40cc53f16d520463a38d38901f085c69947f790321fda000c81b0001200640d88108fff207c40740178ffe005a3fbc801002d00063fb800093bf17ec4ef4d3d8ed618ca65dc769197534ee35f8b4e990319646404b8f80762e3a5a1c4e51685303e32f8c0e979f13945e749658e9e25924bac79112e901263a9804899ff17b467f4c998eda3262589c26316252c663cd8b18954b1ba45524d398eb61dca651c2631945321e17b8c86964f1d4c5934a4984b629225c6c65b17192b461658ad092f317dc4bc4d378f1e24da66fc1fd19bd338e3f38ce29a6b0c145494cb7860232da62dc49718b534ce0fd82449a6309846594d2f8bda1b3c3114d2d81f616bc695c01d071134a6240857c9a4f19a43b84d2589021ac2691c38b0f89348622986509a3f12043554d1d890217cc38086aa9a3712042614d198f1e1f1268bc4070c99345607a85a89a2705d421e864c9a2305940e94d0f8b6a1f0a686c30f1985342e35085829a1305943114d0784d20cfa682c1ab0c95340e07483fc9a031d043254cff8d9e1aac24b862099fb03bc19f4cfb82260cfa401c1e306790086401802099f308040f7435d888e2e72024c04906ba09ca67bc137067933d62da8cf389a21452678c743067d33be3c88ced8d721e9a66dc24d0eda01dc66d4ceb8d061e2a674c78f0f4d1fce3f9800099cf16c429d4a8d951a0cf2672c04104e5338e1b287b899c300bc075806a99bf04dc0b84cdd827e04f419e4cdb85920a7a66cc3470f4d335e0fe833c82fb1dac0be85e90c5d335624d86e099a707ac19e4cd184b60cf2604c2691811333e165893a999b17143ef4ccb85961dca664c4dd0e89331e08380e902551dee2a2877a997732ec3164cc5922e1dc2661c6830f0d330635f87a6997f11fc20c4cbd89a222e265dc7370a3132e656a88be996f059c5494cb5868a0cf407689a68dbb1b3435646db8db6007436e4b8f807a2e3a659c18b057132c63368b64995f094c1ce8322995b259c3e28cab871e21da654cca90ece1db446b4ca990f61d944454ca78ebe1d8443d4ca592061d944674ca383220b02650c01b00321b7a64fc4d70b361eec5888c9d8afa083407689c3003d326e392871f19310f2e08a811913d10f261e5802307912d1e2fb8b46993301dc2a38518992f2134478889504720e3c1ea4c95813a002c4264b6784c21d1419e834307762d9a649c22303dd32462d285a3003d323e1f683e30571323600d801d06fd322e08c83cc99130a4414680f700cd321e1d88083057532163b585e50e79320e44d834b115d32062ee89c4980b0dd46024c7f8bca18ba63ec25318f70e3414d4c798eaa13aa63bc25318eb1dac4e44c73801611aa638c3bf0fb131be127824d10e931b63ac8757117931ae26a85530a1531a61e285cf0fb5319e08a853a98cb0014631c007180d31862bf8581082a121a62fc5dd0bbe23f24aac0ed0b0520763b68954900720744014c5d849e1cf262dc409090d316608887da98af15044e34c558fbe1f5c629c3ad0fdd31463a48770989f093c1384c4d8ed21452625c17b0c6531262b88744988f1c843e14c45849a272a613c791184d310e3c787a4988319543004c3f84c20b0261ec751176130ee19d8744987313345f34c378eaa271261ac2610e8930ce1a587aa98631d443d24c2f86161572616c6e90d2530ae3cd896698531f943c44c278d7a1e92612c3150f15308e354858498431e3c5d34c1f80b60a3a5a1c005006a2d0a60ec7970f89306e35483449833059c0e44c178076035a60ac5eb17b5304e0028451012214ea608c6ff0fad303e2ee8c0d8d7e2712605c30d07f1302601a833e980f09ac3a24c0586d60f1a539c6550ec629ca601c6e70f89300612d8aa097ff19f43254bfd8aa21de25fdc6110e892fe609c862697ef14d4159874497eb096c3a24bf38cea152c4e34bf184be1d125f7c7990f852fb626a853297d717ac0b3867f0c492fa61c787c497cf1d545b144e78006001c2734be58bbe180a5f1c67f0c41201e403802097c3))) (q (q (ReplayFast.packedGroup 6 0x22d41c6888a9cd7155c7044e6984c609940044e6789ba3984732c53b1cc7170c0144e6188a600a272fc9711cb1397637888ac9cb71bac47a4e598dd622ba72bc5a115e10d361a6814d189d39562fd81e10d59394e26685169c6f013c1394df7821a0ffa6f3c5ed0da2189a64fc151189d16261bc8a1d138612942c185890a1d1dd61398775008214f42854c9d8f761edc64e857e95532aa44514b639bea167c2d08de692ab25c43dc45678b361eec3db820d09ae327c2b386cd0dae007c07680f70b06143c405c4b918b5159e2cd87bb0f6e083426b8c9f0ace03dc00f89c30b0616260178d9e8acf083426b859b0a1e129421a801f081225520ebc8671016075c47688bb109a0b842a2c54b0ee9075e40588bb11b2133c42688ef11e215146fb8e3716c6394c4738327106201342a684cf03ae13ba1a7c6eb1855075e1278273069e16ec2dc85890ace075a193c5570f0a1e2433e831105fe23a413ac8a91a7e21fa0ebc24f04ea09cc0a683470fea280c4ac88eb073e075c1934e53909a054471b824f04ea2dec02688a91bda20c271bc2c305be1e242ab883096c72d8c4738e299c5238da728c67d1bd71bc44744b63909a2dec4548b630a7a1e2417c8dea96c723bc4268b7b1152093c70188eb1bea161c5b14e4f880e14ea726c2650e89392e3788c2a9bdb155c6f64b01915619f4456480b8a8a37dc405884d11ce219c5808e4b11d92c062a987890586093c4788b0111520be443f8bd7073a0a742d8806f13d12c0618f8b009c970b845604e499bc61dca723c5530f09390617087729017202c42688671c8223b2722c4d50aaa390e04385349c830b8455e4e3f8c4a1884105816a973b021c15d480b8a8a23bc2a987850cfa194c40585b117da10f45ce890315322e7c4844b9d91d22a643788b9d11d52a663668a991bc332443db480b8aa61e1433e8df71bc2202c4394e3982f62cda6f0c5530f1237dc6f088f09c37222c69f88b49bc30b0c18f8bd710fe0be44548b018692325a54cc6d90bda1ee410481ff0c4e1ab4358842f09762c02405c7c70f860e3c5ae8e1a8a8b2a642a288ef1c72245c405890d10b23784439480b9c72245c6cd8e3f1c66202c6cd8e39122e38fc7198b5d10a637844824e3f8ca638f63b888ec9c771edc3dc89c31c6138e64788d9b1bee38a46cd8df71c6f1f1c5eb838f10fe283c4544e358836052457a4e338bda1b343db87b90c42128c718c0fb0b5138be003813513cd38b626685149c5714fc45d4e298cfa389653d88e88a8b2a642a28e2511dd389e53d89009c4b23c46cd8df71c4a2aa44544e259bf623ac5ec88e90cfa283c6f54e2384720b641ea4e21858e272270fc39d0539387625f84549c371bc44568dfb11f938662f5867d0c911516477854510cd383e33b8a9a8a8b23c46cd8df70a8a1f1c1c78e0e8a8b366c6fb85450f8e0e3c4228dfb16ba214a2a2cd9b0a89381626c842f083115166fb87c7071e381417085450ee938462f586209c0b22c45ae8e109533366c2e88df7063e2a6470288f911f61f1c1c788ab1bf6385e5ae88f49c0b174418f8e05153138561d0839f0ff9384e3a082ba9c2337ec4824e059b36381446b88d51092218c5bd8e0f914a37ec5ae88d09c0b3814472884b10ca238c5bd88a71bf62d7446f4e0d96ba23aa702c4d11bee3812705c5591c130bfc3c4480b96ba21b203ec7f3101601f2703c5591bd93816477884d10ce2dec12788a91bf623ac701c5df0e7937ee6fa85a50b46379e4b88a1d0f712a6654c838b1bf622546f387a111b1379e6f38917109a23b46f088669c0322ec29f88ca9bcf239c6f388b9116e218446284d1049e25f439e85dd0bbe22fc37f88c09bcf232c26688ef10ce25f4127873d0bba177c6f34dfb9b3637ec6cd88a11bba1f1a6fdcdf71a2b1f1c4784a9995321f6c44a8dfb1a2937fe4638765116d37f647d8765119937ee465876511e137e617f87869a2b37dc68a88669bef1e6c3d088e49a2b345445d4df58f6e1eec6f9c37912e1345647388d91a2a21326f8c55d0f1137be13181969a2b3454465853d0a8620c45bd88a91bdb0c443c44deb97ae21fa68ac4cf1b36232c47888ef16f622a428a851717ae10f4037887f05f20aec3a0874304c609940048de9143a1eec68a83fc9bd3270c20c84a509461eda54cc7db1531379e47486ff11d52a66478891711da2a646f3884f0eb6349a6f3c2e110cd37966f282e705ba20fa6f2c84505c2217a6f1cde305aa0b8442d4de3907e0b2c4204de185c21dd26efcddd19552dee1a48b7a9bbb1e6c3cc88929bb71e6c6554d9b91e223642da88ca995732ac6cd4dd983ba1aba6ebc50d080e14da6eac5cd1ba7173c0144dd18012104c29b4dcf871a0d2c1ea4cb583d632d26e6c06306e60a3a28dc0770a35372e6e5884105d620926e5c2d705aa20826e4c8850d7a22026e3c7710eb61d844454dc5822603626e1c10d0255370621886269b7f088c11381469b7b063c3284dbb91ee10fc4824db9804e12e46dbc6b31a8207b26dac7950f22226a653cca70ee136ce25e84b9083136c608b80969b5f12cc2634dad8a8e27026d5c7930f22237a59bc5e50ec62cda6d4cd9b19562f5c3b188829b4f0e3c1ce887699571f1c5eb8caa9b3b36746d2c9090d7a23ea6d1cbd71b432d744424d9f8226035a6cec9091b32) (ReplayFast.packedGroup 6 0xdbc78ac4a5003d3c4e06685829d7713342a18eba9e2301dc41e4f0f81de0d0a786c33f03fe0d12785cbad0686088467c4f0982ce188a783c74f06ae0b640a88f029da7176c39f8ed30c013c163368d989d831d5c7604f038c061ce41384f01877a0cf277fc9310f42225277ec1671df71b44367828d05223be607b801e9def1e5477ac93111293bce1e280929ddf177432a87630de23bbc3164ef185e60ae2777c6f10caa177435f874f0e32117c3004eed8eb20d441394eeb86062a4a774c5cd1dcf1c243ef4ee58fca37b2771c10f01213b862fa8edf8bee002276ec18b05fa073a76dc50b0a1a03ec52049eb9b9a27aa4c6c5e513193b6630d861d095136de3a08db68dfb16e437e4ed78a6e12f45444ed5897e2a22769c41b0a113b462da88cc9d9f19a44274a9d8a9e2a72766c20504853a161708e849d9708cc1ea4ec985b62c72763c20d06fd3b16203843490130e7452d45c190121702761c40f096e1152760c15116ad3ae63e18b5d0de223f21cfc79b073e3ae251ac6d714693afe5ae890488d3108c2344b3d8bca2cf24edc5df13b53af61a48b789d7701342784eb98df21f126b0c2631ac1313e627886682ef17a40bb862e9d6b102474bc497086933066f28772992f34e42874c4f809223c224ac5eb0d190d362aa850a81c7135c2cd850a8093038c24a8c9711de1e6c02487c50dd623ac37888e90be61b9c1a8879b0f4e1ad435f88e70d5a394474b404981c6125464b88ef109a012445d834d189e20c42d8839d10fe0d443cd8b270f4e162c2c985950d8e236470a8be50b7a232a627c351049e3ada1a6c49501c6325c477835111761e6c59387a70b26165475a404981c6125464b88ef109a330459385b1073a21fc1a8879b0b0e01244188559189e366c3d386b90d7e23ac75c88e680930b7c02485b90b22163c1a681d680930b7c274879b0091330624a80e3192e1fac1ce887f05f233044774eb98bda135c28585090e8a01541318d6899830e7443f83510f361f0c75c88310ab21e2c7288cc09d7321343cd87c30de223a433c8b5d11d617cc37382df001635444738e511c32192c3c5843d032214f471f841b08d5325e426831f0fce22a41a482d9192d3ade16f8b1c9d6b1b1c37b8e149d67135426b8d9a9d630b1c1394eaf8d8e1c6a756c5531d5719f43c54ea9817a02fc078812c95a70e3c5694ea781120aea5d1c0870aae2e8a752c26300113a8e35587af0af90d361a687f49d430e3c711c3491c453a7e2ed8a629d3b367c2c14e299c5215f274dc6271d3334cc3584e979a66188a74ac4e51c993a4e25e85d68d7701bc14e44c5898a1aec38c4e9184c63a3e2fd8744892b23b442682e109293a362f984d70b361d142be826504c63a2e24180089cff34e42c14e298226160a70fc1930ca135860c682b89a7303ac0178064993f03ac2874c4f87160e741c7887f11520bdc56bc08715ae390a40ac6cd0f791fde3668626892b19dc69c43a189ba390a0ebc3a1073e2562080c2531c3d038e43388f1109a040416f82e1058e038c0eb88d910fe23b44188e0b1029040642680e303ae125408087f71176093c1a8827300820c7c6c78b270b0e31ac6cd87c68fef1fdc46c410191b20d444768c9f11ce040440a449591b20c7c6c7839d071e21fc454849505f21fdc45d87890aa6366c7148e82892b0d446278149069a23b464f88e711b20e7c1d0831f1ac22c9c35a84950b221fd44ac85b910221f0c3298e7f0c45205645d87f78b162c9a3bac4d50a19165e07a80c082030c7c6b086b5164e161c1278351189e05243ba88110e7e194c31140e391e204042b1831f03ae363c42688bb09ae1fdc07182e105b20b7c47688151151038e1278351164e1e9c24a834d0b2e038c19147f791760e3c45487f705c20b7c47688159c0e20c23fbc38f115222ec74588ed1c0e20c4024c24f06a22c9c3d38495069a01242cbc5970fee2052745c8bb06a2093c59385870ee93a1e2aa8e869d131afc4fa4e87810e0aec514826304ca142420380088d97161c59343278aa615644164213885e1422080c8f103ae0c7c6c7832704261f1c127835102020c8a109c6cb0f8a093c1a8821306411b2e743884d1d120b6445482c710fe0d443e284f500422c9c3d385930b2a1fec36588e71ca2283a744c4f500422c9c2c98595069a1fea743c84d11da0b84476884d1d0b19ec4084be589ba155c7214327863e075c6c783a1073a0e7c1c78be5109a21fc74282df106222a443f8351063e363c1938cc19982239a742c8a9049e0d447428b1d10613a1642683271d0735444734327864e283c46586531ca219f44748b270b26165473880210ff63a0636382350e3539c62de86fc97cb213447682e10a9629320ebc1d710cd16262cd87b70f76135c2c48c9c8fe71bc443545e38dd621b204fc04b013d17863dd87b90db226ca2a2c5e30bc21fca0ebc1d7063e23bc2a2856711751516478879b109a093c18f84e917ca22a41c7834905b215145bd8273189e239c026814910621f147288df91ce239fe2f585ed1cfb23a437d88ea8a8b21345f288a905b215144764be595e6239c0a88aef16c61ad4475866d17c939ee37588ea9cf317b43114e778bd6386422889e69ceb04f40f64a25853a1f1c0378a249ce710cc3134e7193ce001400384e3180d39be26688d69cdb)) (q (ReplayFast.packedGroup 6 0x2b063a48ac0a1a71bac65850d183a6074409a8170a19f103c22b50cd89c21d124e5c7671395432e3a38770a1931ae45b250c786ae09341394d5b885e356a65dc4471975431638a86ac948b0ba452250c38ea2164c21184ea846f1e3c3e34233846608da6f7c2bb1bde0afa860c6210c4e06fc34650bf808202da85ec67d0f0d42ee3738976a1730f3c09e8344a16f138c3a250b585ea32ca4dbc4e5136d42ce0b08292a16319e4536c00b05ca29b2567c41b159d42be3ca834b0f4d42b63a184e1095f019c14944ad895a12bc38c50ab8dd62fa2854c4830af9429e3ad8940a14b07b435949478cfe251a13cc28504f218944f390a388161d12850c67517f9427e148802d191142762098456a13700d42bf445d8826117284cc2c1036e0aea84bc0d5068542563a082f50575424e02a855e9a4f1d1c6934c318d7230c2848c58b0f49423e3c081d0a11b1d8c5f4508b8d7e180258ac74f162942262eb8534a10f103421c49c58eaa19ac4e25085872a1f2a841c0d50b0542062068434a0ff1034804507d8cc61dda83dccdd0329274601c89d0a0f3030405f802d013141de030850aa0eb1b3c21686ab097e1062839c3a720e603ac4b6507385da0a3a838c67f0dc933461b58cd0a0df1adc3494e9792a63a5a836c875114238e444d506b857a3ecc15d50698ec63072833c0f915fe41960028066a0c707ac358505b85220a3407b905aa0c3096c146905f86ce0da400f505d84ba17c4148828d0c46189407b84a520b7083400f50598cd2371a82bc681142d415606680fca0a708a41e880250e2541462a38b20938b1adc4e2504b89aa412a827c5f10c4d413627285c701a215fa825c5530a11412625380fb003d411e12d8f24a08b0db43dc504392e20df43dd46c98312192a212c74f0d921092820c7e314d640ec81fc0290b9e40f61db87daa0771f8c81cc70b076a1f6281bc7e5146540d62f790338be20022818c117012140be12e902d84be0022815c25f0be60974004825904b636dc24d8409081e19440ca8beb0dc940a602d806301b13cde26b8f371621409e01c8d8a96e709343b6875716e5409612682c50535408e3a182b9057a408608a8092a03f03dc032501d9642218a80dc6e910d940663ed8d8b058131de63b876d05360a740bd80771069405e41f886b10b6217c69f885c98ef233c63b8890a02b0a440198c88a0270734808c783039108de11b87fca01f03ec0778340a01b1d0c2878e0700c9402e2238a72a013129421a4f2d8cbe3cb2687c7991a1d401e24b84849ee307fc7b85005840a0912801c0ed01ad40060fa820e9fff07f40f64ffd86ea03d43dd4ffb81e20ffa7fcc0f502553fde07780d89feb0b2c5634c19860230627f9c5f30dfe19427f8c2c30ef13fbe1478293061205b27f6c2f5074e34c27f5c3b31fd30bd415f4a0d809a28327f3c08f05753dae2f987031ed53f9637f87d89fc7043c0494fe18cda3c1a506c67314193f7e2e385349fbb01bc1604fdb8b0e2e9a5bdc75716f53f6604782c09f3b065c1138f9c9faf1fa41fe4fd389a23f4a7eac3b1012528360a88a0d0e7227da55ac06f15693f4e2da85169fa3194c3bc4fcf877a1f62521c79914853c8e2238f229f9b04240954fcb8fca1e1a7e4c7e70f0d3b763408edc9f8f15f47e2c4c10d553f0e38285c90fbd3f0615b853a9f7f086c1224fbd86a21e9a7ddc2dd0ee53ee617b8087148d3ede2a08a449f6b1d8c6274fb3844a065a7d8c2390cc21c6a7d7c227032d3eb63ca87a69f570b744a247f78bda1fda7d4c41d0fe13e9e1b58292977f1d442c58bbe86a7133c2c584ee829b0d4c0a682709f4b0efc19e4fa38132360c08a87da8eeb15543ba4fa18fc20e227cfc1e906893e7610f86ac9f3708a41e74e3783d20efc1a245bd83de0d0a1aac75906aa38da221c5bd088614527ccc6eb18393e5e0608f95821202622e0c6810f1513d63e384f50b813e4e3c98ba69f230d5c3a98b1c9f1f01345064f8d82f6336a7c5c7530f4d3e260ca86509f0f087c0f740738ece0e94039829c9f0b166c7c1c4d70a1d3e061ce82531e613dfe14883dd05253df63368ec09ef701347764f798ed60b5455e4f77875a1f6a7bac5550121124e10e8242892312442498b5e9ee71b9c3e54f71865e07b237bc5bd0ded3dbe11f822a9edb061c1d782be9ed707a43564be98f362fa27b4c74d15813d9e08c811306813d9608a80b69ec71d2c40bc2d1102d3d8622b853a944b1d9c5124f5f810a04b27aec1cf03a608641224a0d82a228327adc45f0c593d660bd876b0c5d3d5e2ab8f5586261e225d8c78f17613d4e586802508ad3d4611c8f4f8de21c6a7a6c2391a8d3d2e026875904e53cb622385e51e593d26266854313813c0e0a8866d1e053d1e06080bd1e8b04240964f4389a22c827a0c4550ca13cfe1d687e50fb53cf632c89618bba10a62238960884310a421087f09e771d0c09681071e5e15fa79cc7011b6d3cde25c85829e6b04441e34f33859e3cc63b689ca9e5f04340964f2d8dd22582795c6d10d9e007a794c17b0bce0a7c03c80009e4f0c2c792c061051d1b8e00d80190dc53c8e3b485189e331da478c4f21888e326278fc4490896256a78ec37b06fa007a4fcc7b90f6e0dec1be89f89e371ee43db862301f62b0a78cc4470c63199c3184f178ace166c3dd87b706da) (q (ReplayFast.packedGroup 6 0x44406c525d8e86018c149525b86c60d8400f5259935e1ef292bc7bb0f6e49561b78a348dbb1cfc36e52538e7e007c51a8dc0a4a31cfc4ef86ad136a083424d86e49c3b192c70e864ca49f1cfc38487df097a1942926c35719d9492e1d382b8a493212417388a4a48f1d945f4524581b2007c088836d2487077c19e524185861dca91fc74f0ea621a291ec7d90fb6088c91dc4c1005148e619c91d28ce30b0c1488de28ccb19c4427866511e519c632b867110a148de1a1833d1fef04447fb52358ed632a42288902a46716742cc801ea4630564004522f80c203cc07a8f250e86142a916c2e90a921de27d5c74d1f552d862ef8b60a45708240b8522981da0362913c2fb1739489678e87b92447082c14952218b9600a290fc5cd005148763ec898f0581486e64886e0a4331cfc90bc4a5094e143a90ac1671e121894909c4a520b525062a58940a42321fc0bd88e8a41f1c7c3908a5aa41b1d4c0244ac785a21d1c563520b8ed62e7a904c209240f03ec1c25205841a082c14a520380ba0c0c6bd52018fb21f5c8ffca6b236304648d851fd92e21ab28fdc4e3003e26cc23b857ca3f30dbc1b6832d003e26cc23d8580a2970af4326914b0c9547de58d88fca3eb12ec8f9c4dd0b0a284c2be91f181de45da8f7d1ed0a6a13542708066a3db00b404851eb877e0cf411187de99f7046467d51e9872a0e744598d35113d2e2e3ab8b8aa3cf1d043268d8123cb089c0ca51e384ca000c4ff82f3005a352a8f0c7630f95477e2cc8582a3bb26a48edd1db121e1e4c47251db8f1e1e6447151d98d621aac11181eca3ab1aac8ea86aea3af003c0e451d58bf6474e11081eca3a3167c2d08f1d12a9410e82187b6a39f03e414751cd8fce2d8a318c17b0c61472e25b840f09094726003847f03dd471e340864aa38b023416051c382b636fa8e0c267001146fe0028092a37b1c2c3ef5177821e45da8ddc119022215fa8dcc0cd068546de0c88008a36b21a4777887092af1d844ab51b3878a46c61e1802894ab246c52a51af876e46b61da8028a357366443651a9822a00fa8d3c58718850a8e1ce82530545468639591a0a34b06140e751a38326192a8d0c66b20dd467e104833ca33b1bec86a519b8b16310a8ccc193232f0be415c51958f1e1f0a8c9c48308a94646223860aa31f1964305518d8f221e928c5cb1b10d9462642e825310b5461e24c8486a30b225c0a88842a3070b1416c8840a30304541e3517f8b0a15f407780d6a2fb00642d7517b8d7e225a8bccfbd111945de01a80d6a2eb1f6c8a587d698831774620501ba03621aa8b9c6550c5945c645d858b11b145be5cf8906a2db079419e516b870616142be916981de128c2d75167830e0ae28b2c0f707112dce2668b72a2c70bf41a2813d032d458608b898ea2bf0f0c8ac515d8b9a456e38287d6a2b31c1c3ec5157971a215a8aac2290e2131161628c44a2a70b24798515196f6215a8a7c9371151453610d81d0a29704544f250ad919a42b442451498d7e2f32856c6bf17193c0e3ab8f02a11706748454f8f85be3e3a782c6b71e090126136804897b31d8c5ec44718bf211c2744c4d5215939de33e8e76962b1a4458a4d638592311259ec6551d111c3e3b18b3c8e1b09946b145ab8e1a009c38745a78b4e006c2d54f0385b23c0a845c7c1189d41d635f871a98631e44618506f8e9e422a606c66b18193bb61278eec80931f040244bd98f2e2f626d1c79b1b4511c623890749ef7093c7bd4ebb8eb23aea7b4c2e11ed1356e2068d5a9adb1d046b64dd789b2375a6edc31f1bb532b63cd8cac9feb177c8374ab18ece2ac2622c76d18893e4616d8f9088871d942214eb78e9a3fd25dec74f17793a263a78e88829b0b640a64e8789aa3a1a609c7591d6d196e32d8c129b7313046dc451b8eda146a6e8c73f1ba1309e3a78c26938b177c4e250698df641a2521c76514850d4e3a883529fa71d947e94fb78e963eda37ec7990df936f62fb8dbc97af1e6c5eb4caf8f3632ba831c5fb20c53db617a8f6c9e0309847804e058bde381273ac21f1ce9451e25b90cea0ff184c83f4f7182863dc27ffc1371ffd3b8e01a8ee29fc700d47f1514586ca1eea8a1c2ed07660ae28a0c39d14b144fe001816119112e661628b98a27b102c26a8432a277099c3a251398fce1eda89bc4d50e8944d629087848353002c17281a8a2670a0c3a251318f0602e2897c415090944b613083bd057144ae12c808705e20af2894c00300c92e0e3ac8b82a24f0964644909f000641aa892c00501ad3ef63ca8fbca2470d2c7a65121881e15f288fc14913f54476341910ea2370b2c52a511980c2445e1838290a22b01842af494d88aa25327dec7531f79444e180828ca22331ac01689e8a21f1564189878aa21b1d1c3d2510b827e0652884c195220f04fc3a251058fca381a881c13702d944063ca8fbca1ff010414a50fd83d61ab2509c4dd142543ee0c182b8a1f30eb43ec50f78d121e1a879c00321e543d63f18a80a1e704d464450f180ee0a7e126829e981b1d3c60650ef80162da2876c3b316092d5e334874916ad43ae288850b09b210d2874c00500c9439e5038ded012143963cd87c4a1c71e0415d50e18bba18ba86fc173028d437612c8ef0a1b7137461a50d9826a05b2560c2e71581435e36187faa1ab1d9c2ee865b12d5) (ReplayFast.packedGroup 6 0x1f7c8de931119464c5c989533787860f143e88ee71cc200242fa9325056e194299aca6b266746cc3ed533194161eec1bc8a34a3ff021c17b82be8ebb1d748ff88e8a65f04ac2005321830e0b0298fc3c500514c562868d6700c942868508834a58b021c72282fb1baa489e0c382bea3ff489c957875f03164c548ff88b724da4b14132826304c200244489321089e101c98f8029078646f4850882d05f60afc2e9932d0b0e166c59388d4a65b143c0538508a63f4abc98a91ff0ebe062c33a931ea6434abc98a91ff0ebe062c96287410cea1944384870b00524c7e98c882d05c62ff298cc2fb26394b163af92af262a47fc0c5931921da229416e92c50bea17ac00488cd0cde1de42a8882d05f601fc94f52c5a55e489c8ff875f25894c66957922723fe1d7c45b926d13b947fe0c593191fb247fc2fb8ee707861c2c65186510a6246f28ffc18b263247fa98ac18b255e1d6c3af8863262a1d04132826300121144328870b26224aea98ac75b255e1d7c431922710c2062c89b8fd90bee17d498780090786398490f5227a55e1d7c3ad922710c61d74435931526420b0c98f532183163f6494f8cb325864c449908e610ca14c563ad9227255e1d7c431875d263221aa913d2af0ebe4c7c16182dd05c6489c465818b262a20a404382bd2633098c98c532b88a239a298ac18b07662c1438682632629489e98f82e305ba0b0c27492af0eb61d743af872b119e22b441a83b3010e1c3491382bf1eda42541318009264a4aec2038dd5024e2f4408d890119c2303405b88f3035e06e43125329847e0722993c14519f1487e97785cf243d4c96014844d25754c8e39486b9126d4c861e283c31dce398490f92d4a63f152c548531d878a020c15f531b8d723ef298cc265262b4c5498bc45100114c56132874103161944385931126274aec0045311811e4afa8ffcfd9261e0f0c730921f25aa47fc328521fa43e4bba987cfd9238a4afc986cee126174c040044fd9878a3f62984c3b9077600a2983c98f0c99251e2f58946a60b19fc326530387620ebc73050a185c64282980c4510ca14bfe17a929ea5fb0e9c19f52fb811a002297cc08d1dc14bde33f92f582b6279a562c6b719611d6e3ad8ac511e14bce3298bfd10794bc6260811912c5027e090809e966b19dc2a88b34a5df0234270853aa5db0ec41d78028a5d7137c00452e99dc21d12965c7030e0200a2562cac525961d7497448019002005a974c259078a023c16085cf0fbe23a44a7c5cf011e0f140118ca30c8e4aec4a7853aa5a7120c8ec52b1878a1f7a8dbc25905de32ca773c1910bee00a43848d20958b1d74474875f11962b141e192d31dce1f443e9802908a64aec29d873f09c246dc3284ee7958a0f0c77387d723ff1c240144ee7a3fe2b1612c92d305760bbc16182c125621d743af8ee711d21dbc0c980290b9a21246c28ac49dcf096496982c1256e064c7738028a5cf064c730853aa5a71d7496988e8a5cb19dc42852e38fde1f6a970c0f900cd4b7e0e881cf0406091296ec7050fbd4b6e12c82ef22cd4b4e965808d257e4b4c770865108a614c493e8028a5b31dbc96bcd890ef14b562fa8008a5a74b2c15b81931dd200a2968cc8900ce4b3e00c816ca59b080c12152cba5621d7c3ae88cf105a09643b792cf259a22941d990b510920bac96552cf8ca60964337867b119a21242f582ef24294b363af92b1105a0ba43b792cb9b0a1de2964c4b108a94b1696288b6a58f058414852b1a562021c3af88caa587064c1e182b8a57f1c243858028a5634adc95892af05e209643af82bd05764a7c0c98191078a002453285f5089e4aec95f92c3258b49b43a252c38ede4ae2960c7ef0fad4afe03092af256e0bc412c82bd03264ac40c8800905760f14532844f25764afc3b7855aa57f4abc95b825905e24a7c15d83c514ea004402e812d017d4af60b4905b0c4d4aee6ea84df0a754ade3ae88e8a5634abc17882590eba1d7c001807f00a629d415e82bb078a4ac4467906b09c200fc95981af05214ac6178825900fe0af415d92af078a29941e180530ebe1dbc0c592b1256e49b495cc0110ab602f295bc05300fe096417882bd0316000c12c8c151a954ad61a58322a56702dc074812ca563138473085cd0a754abe3ad88f0a55b0ef43ef52ab827e04e40e652a984ba0022953c21904854a9625387e7254a0ffc1fd80f50622007c1008cc706814a962538207003e403c10b824289230c3c1fd83fd048203d400f4469892211a2951c2f7148d4a8602e828ea53f062c15e4f1598d6412c07b8f14a5374a6c2bf529d89ae2c4494dc57d019a265a94cc73f0d66350473a529789ca002294ac68915754a4e2a98bec90070db4401529185de096482d528fa51e20a41688824a51f0ba416b8876a51b20dc17488ae8f3b1e7c3ce8892a517408c944c18300114a1e3dc87b70b463c72942c18b07663fac58280830e8225a44f18a70a507051c146928183fe07c293fc44f001149f61e191bca4f71f9c6fd52798e9e1e9a93bc6cf0cfa386432591cb027a1aca93ac159051949ce27f8292a4e3079c014526f8ba61f7a936c4d5119549ae3a1815d24d30dec1495267827a07c40138dbf1e81499638587d8a4c7248c3bc52618322060c3465253a4c20dec1be9252a4c31d0c149925d09fa28d43de525f8686))))) (q (q (q (ReplayFast.packedGroup 6 0x3c403553eb8eb64fac46953ff9182179445f53f58e8e329a9f9d21110994fbe1d992c0a787137429943e1a73a18742f88ab9004e0094003800327de0f441e6826327e64fd473982f90036007406b85810b62170c26086ab03e2051c0ba82b722724e3400d86830022000c1c58653278e363c1f0828d00d64f0c05e853d28014f0e9c6939927824ffc3a88c4f112222649fb9051104d0f869e38d8f07160f8429e93c2a8031f1c9e053ff91822cdc45f53c1a782235a9facab9273a009401393ef07a218742f893f509821aac9f853fd943a1ef29fdc9ed27f30bb414653f79122133444753f184c6001c219926127e14fd6012800700064fb69f68580a7e7098c30e85f1004e001c68e819108664fc60a3801d03e10f869b883e1017e44fa9f7cab9004a001c00193e727db035c00d8432a7d71d6c3b488fea7d31ef41f187b6a7cf17242c053e59212243c58a88faa7c723d446688f327c3111c38753dfa47e36729eec77127b71d1c3a488f8a7b31e3c3cb8906a7af0c0c7924b618e9e2d829eacdcb0ef14f4e482906911fd4f463ad90caa79f37943bc53cd921a271c46353cb9bca3eda9d6c8ff138e22fa628c75b18a1314e0138025051a0a4c0338eeb05e20f3a55cc2671572135c4ec82671572135c4ee8f37065a1ef4629841b275a16c42e184b920c6194c9dad3b5278d4f261849274a76b4eac9da93c5a7723ae29dfc30905194ed647d874f1b394eb655c84d7000e4eb42be538b91d24de677788e695734de4629800700060e2c9ce85f10c3a19f434184332716004400d84970b62170c831913b09964ed46718a850f6e3cbc035877d0efe030447493bd27722ae29ded3bd11ad4ed62d88683002219f400193bf276a14f49e293c791aa241c7968900a78b4eac33e838b2787232c9c687c72783231c5b58902a77f4efc46a890120a220ea9dfc38b2756232c9c687c7277b240c828883ca77706640a353b98ec6329262fcc5f11ea179447953b7920e23e446286b726c54ed60138025276a0f3c6c18d35062201ac05e53b5874e1fac70453b3921e241c59b8900a7571e3c3c88908a71b4ecc465537984ce4eac2f88bb52756314c0128653276a170c25e84c127524ec42ad85b10be2099c1c586530cfe004489d85770ca204f40c8937906860f841ee835f06ca41e4433938d11aa23144448f4910754e3648b938ca76b4e2c9d553b1922e4ed4487890b118a4ec448053b5922e232c9d990cb11d94ece3b48ca4a7631d8c4e353afa0c616ac261538ba75e18742f88c5304ce001c219938b092e418c2c085ab067218f40a353af8be2099c66453aba756001c9d6c47308693da63ad8f68a7574e7426b857d097a1304342868f0bee061432853a98f7a1edc1b287eca74f241c5ab88f8a74b0a34149830700cd4e8e2fb913aa743242c4838b3311f14e7e45e88c11666230a9c7c8d3119a2ccc4684c5384ce009c00383bd0b924e3c629939f0be2187433e86830e8a066426b814708660ce424b8580a73f1724133939d09ae15f43a2847321014e760038436a7371d3c3a888bca733232c45d854310614e5e9cb876d0ed6233a9cbc87b0ed2220a9c7d38f08e649629c7c581065a1ef29c4c0070d0a10dc2fb8bb498a7099c9c485f1176a4e242e4802518a629a430e85f1075a0ef4133800700060e2c32984330d1a006c24b857d0b02137419c832d0132051c0db81b9051a01ac9c7539592164e4e46a8901154a241a9c8c8d3088e2e7a9c7c55b122e02f4433938d1166222446a8c4510754e363a99386a71718742f88267000e10cc24b849d0b02130c19c84590c7e051a9c4c5c918a629a43424985930a242a9c3cca7110e20e46b188d2a70b1d6c443876d11a54e069c0886ea707135c21b49858eb622cc4c288f8a7031d6c42d8869123624ea9bfc36f003d0a6e12d8d3882ff05fc14d537da0be46e29bdc115021e0d129bcc225079d4dde087803501310a8e3b382a2a6eb167463553739202162c46e5371803600741c3536f98d621cc654936d8ea6313a9b5c0c119d6004232bc75b0cae4382854c4e321514da60b38301052941f63ad82e320f94d9e39f85eb0a6e14d425e909ca6cb08fc1d7840085ef0fec1ff82f702553e9e12d8fa6a6c71d54300536189ae3cdc62d8582a6bf40bc149535d8e9a3394287535b8b36135c2f087b70d9a28d407680f71e6e160c62d850ea6b32d7c27584cf11914d5e00f89ed254146960ac91a4a6ab1bfc3ef5353a05e1d129a8cc0d11014d3e3a08290a60b17ac0c29304a69b17ac32486510cfe06529a5cde30ef14d26270808b0a754bde2f592f6a68f097c12e9316a68b4a3c3bc5343a4da155483b53418aaa4cec030850b0946324478e933f82c60a523b0c5330a6a114c04280288eb71d843ad887ea67b21e499dc0610ee94ce6328864f0bd61a3a99bc5eb0cfe192a99ac0ed01b54ade1128194a55f19bc440475f9dc219423aec081007d1d6e957875f0eba212433b875b256e218a989cf7d11994c3e0898261068a33ec0ff81eea56f0b8493152afa56e4abc985d3132403173490087d30f9e374c2e785cd266a064c987874104c64c2a987c19305824c3c2988dbca66b099401481932389480690093130b9a1c2c6e95313a66e4c4c99a5337a5de4cdc1e183c51cc14cde97782650fbe191c8e25313a66e) (ReplayFast.packedGroup 6 0xb0c8c287c70e5e1d6c191889ca30b4bcc48649859aae51441f0898528ca53241e89185295550f683b850b001e016c03181c90012058c215801ea30b5144a6484d7287a0f4401385d90b6251bc1c5841b0ca64614a3094c6a30b154ca18946f0ca61a04a67943f28864614a6294778e3e1cac3b38601110150fe47d8859287e0544439543d8b62532420d946f071650f4a3b54cfa0ee142c8f6805b299b4c5c29b54cb84b20a42a64d49928a252d42d8841b28de0e2c32994c3298f1f1ca2454c5989e52de91f94b6a30b461442e54c38e3e36743b288cd11aa23446ba8d989667226c44b8b33113952b626b94ad0b015306444887111aa358c41d54bf91160b2c43954bd9e622352a5dc2ed1a9552e616f8d50a96f23e43ab8870a96b0ebc7314a4d8eb62932a59c53517da00a4a58c08d295f11340045465930a355ca28838b079a0f2411482252956009c3f585d928ca1a14344855305fa1e22a32c7eb0b6251bc20d8653295e154c530868128ca23e4483887110ae1d5c7825465a8ca48fc6ba872b0c02225c7de8868a95f16c4a37841b0ca64e846ba94af0a4a149c99c8a67294a5192a57c4d726c252b655c850aa957355c26b802718b615f2a54c40708a9529e01a8092a94b1d6c44e8fbd10dd26166ab84d707c24d84088949b0b921f542e28a650052044455c841b0ca60f0c1da8985080e103432894a3a78e35d462f94a10e9e1802a50c8f511e63cb44664985801200ec4c2850b171e1e0c3408d4b2941454644f88f91166454443854a190ce528444f88f922a222caa50cd752942225c421949f9fc222324c2c03b270a26146b2850b171e18dc2af9339086a4e74a4e4985a70224aca4f8985294335d47de549f912e24ec44e549d860e0a3aa4dcd572933135ca4bceb50af952560b7820ea75b1dc49d6949391862dac469549181aa0022a47c6811f11355e6ab8383086e138c2068583291b0cdc3a2548b82f62632495c92b110e0b14458492b923624aaa44c8a305a221e26abc3e11aad521e12c8ae29aaf0e0ca088d57070626c2a42c02929071724a40c9a90af94ede47c89070bbe4eda606c8fb118e242448785df181951fe40c88caa8fb400c3de547b8eaa1d2c47b5479a8f21e6c3cb889aa8f322843cf8908a8ef23ec4848b33121951c63ad9471121951d63ad88ff0ec62432667c90d199e21ca55cc02f157151ce3b188e8a8e31d94469546f9b6a227c3cf8906a8db094ca35c4cd190951a601a809315720302a33c8c71206206446b545f868e51326d2c7c71b4951366ba87a6a873008c013944d0a4e1762a0fc72f0ec622fc42888f310d63e3c41a4da591f6231c48789031b4a303a6abc437087600146ab540798ae23029cec01b003a0e121f0c3e1273a5144014940728be50e4a0f545f8be21874a1b541fa80e0f849ce945100520efc9b0832d0f7a135c62d857d0b62099c1dc838b0836507c4ee945f288b51849d58653288a51963e393dea8c722ac1ab8868a8c35074445876b1205517e4ee93c90d1151163e3890ea83f501c1f0939d28a200a41df9361065a1ef426b8c5b0afa16c41dc83a907164eaca1e897aa82b1f1c486540787c24e74a288029043608841148a6509ae001c32994150be218743568147288a316c12e826326c215f4a0380ed01d21ef4a2b8dbd283e1a0c3be87830aa6100ca2ed3c7202e23a4a2a945d1136214c69f88aea8bb1ba435c8fbd28b722345b28842a8ab21dc44294051081507e5328029044217c40a38229000e515c6de853d04c60974356865328aa514ca0f853d0ca6504c47f889d121a241444386fb12cd514ea2994598e8e1d4c43754578a4a1152a2ac229000e171422a8dbd2729514e485874d10e1514608c81111621513e11c88aaa89b0ebc156944b8fd61e22a24c8fb121e1d3c6ce4ccf8eb623ec667888aa88b135c0019444a88f1d5c30354458a162ae49b054319aea50c447c54438c0a225c44088f528831bac4b3543f91f624245b0890ea87b1f1ca1dc75b0ece221aa0ad415287317eca11541580464e74003800326c2035c00d8434a73b0f840039415273a17c430e94370052034c08c858118b611ec219543784ce0894a1ac1e5028d50ce1e08028a8631adc483542fa51e1dca4bdc90d0eb623ec45a897b111550b6479906911e94f6678288fc9b3b367448753aba7564f62a0ac3e1282950ae6278e49113950a66c7879b113d509e6f587c4a84b22744478a9d104d508e11482210d5950863a387511185507e6c793d9a7b2243aa0ec7630ece220aa0dd3d312194e6e9cd88f90eaa2312a0ac007086e10cc2f8861d0036125ca03d407282304640888580a80f000c0148a6501ae08842c18743028d2ae607580d687c32ae4a0383e1282a5042a0cd38d0ca61a0c9e3940b0ea6313c450889111324f8444d5417924623b2a0ac4d7004a009c1e88ba18be22e82a09c75b0ee150460128ab907c2001c00184350036035c79b540787c2135c55c8025000617244b7857d1e6e11cc25b84bb01ae03ac07687bd280d503e1278a8ea80f135c00384350be2142c29e9407220e503c3be87d6a81f194c3a28263272b4e549fa940d91fe241479688d2a81721aca04c8631e5a21b2883d1070ca1501e50991370aaa098c58643e1800e0f842398432a80b08e437494038d721c6aa00c0bd017e)) (q (ReplayFast.packedGroup 6 0x748ec4aa9845237648ea498587c226145548c530f7a0cb41b6836f26c2007c21694a498a72614554860f18a6135ca46936098a70f844c2861d15524c8ca6e860f0716314c33e9505290a4eaca9794612a63509c478552f84c254ae4d48744a1071bec8644d158ed6522a629c3e1130a1874554932329ba194c68a9083074e54ac7049503230a00242718029085a160c19c832d019a0cdc48b8c53003e083c120952da69623b2a95c4dd1cc6541e4db91850af9420e68a94dd21060f3a991c0270442086c4d48c5b1c9a160c004832d019a10b49915503805212e472650838c1e420ca52d50527d33934004508384c242da726c4e5210538264db9185132615f268ac3bf137e0efca6e89b7230a5212554caa927d22aa4a6e89850c3a0f847268d15085e135c2188e090cfa52941e880270012115c6ab95030bb231ac2a9802d0a6d540e33e92932831529633e84d7075e27aca0c85531cc652ca704c9851a2a10c42178e4d28de2aa430e83e10716194c704943f0012355ca2994a50b6254063e394aca6372274482931b1215361e6e3853d1b0e015428554ada87e2434a5f8772a94b261430e8aa91a2a10c41f0842f1c9a537470483d10012355ca29802718b6086c112943f09ae194ca5685810a7a529433f95072a024f1a704c43128de537430e838b13d638242d8950328ea52d4a0d87c72a45540e329867f296a5482704c61d086227aca37838b0ca63824a819529a836549ea919525a8ea509aa91c90912062a9446b5503a8a639146c495012a05382630e843113d60ebc21794dd0ca619fc0048e092a4351c4a29908b2a1f505c3b84e099cc24bba6abc9ed172f097c5cb49eb84b20bb44f5828c98e7214c47e88d118e620da68ace4d130a183c1f08e092a1e19f46ab85b128de0e2ca308d14aa3f241c44489011c72215a6abc9a91aad51b6a3688c50eb221c2a36c7530ea221829fbd3f728da218a9fbcc6f0092226c9fb8875190a2262a36c85d10b621b4430946d10d5547629d85330aae3b8aa8dd43f28555466450890f10e6539c7de5517a87e51bc68a5513a87e194c33f942aaa1f0f844c28e4d1c12544ca875515852a2ae42c155138b6251bc1c59511a87e3452a87c9a90c1e355aa83c61d0d1a2a2429d85331dc602ac05481c8a0db22648368842a87f1d6ca1d890c9c132aa41d78e4d29ba261430e83e12a0e19f434181972a0a50fca5a941905f227fc12c828d224e532c1f180a71c1150fe33e82f90c3a183c2c08ab9299650fca0c550d8992130aa83caa91c9a53743299507296a5432845c89d121a422c42a550da8e2542e48b88ed2a13432c4e388c4aa0f0f844d489850c1e0f846ab54a5a8a6529444f890f009221c22f1c5e310e5541624b84090865540e480890b10e220ec1718a96aa0351d43b894fea96314d4a5893c2a9ff2274482931ba63621baa7ec6f1113153ee8bb8580a9f34fec176849729962ae42c054f3913e243c48588570eb6422aa52d4a50ee22274486920d10dd52963ad94a50d722412726caa9130a0f841da860f135239329f6c8e911d621fca45884c9c9b53744d28d56955353744c2860f07c24fb41e483cd004e26a462d8aa90f7a160c0768e4d01ad2aa69f683e113520f244c2860f155210bc7268008a9d7016c02c83812647083c00f4aa9a9d653749f683cd130a2aa433e86832645535e448920d10c5389e713890ea64708941e4943913fe5352554d4eb0b624fb4a3c838b15524c8ca3887c729ad4c8e55493ed07c22614477945329ba0f340138c5b1352086c11283c90c3a194c99194f3010e0af4132858301ae2ae407480bb0a7a53dea0988eca9e7514c00781c929b6313c433888d113a0b74a7b5323a8a60f2432982c3055a53cc17d94f7113a2414458886f2646313aa7bd45329eb1d6c3b954f3863a158433f8a890a6d2aa69f694eb29ba0f341128229004e51e44c2861d0c1e0e2c32994ed295251c4328941b155253c63a5874711892aa62d8877111e2152c554888e98e7111c63954ed879244aca7694ef84b2427c15e54ed8ca60b0c6c494e8a9d753749f683cd004e316c1f09480a9d31de447654e78d7224229f6c9850c1e0f849f6842f09ae4d843a294e3807600229f6d4dd130a187430783e107164fb43e985c90faa17143db8c5b14ca52a4a37865129c626a43a28583049600ec0618ab91b3e03b48d9826b052a0c2c9e392b527ee224443a88991e42209aa72c8c1116e3cb445f52b5a56a22a2a71d3ed130a183ca6e85c90b8a316c1f089a90e8a160c01d8ab91b3e03b4a7191b304d5538e48b861d0ca60a54a70cff111d9537e4528f2d115953760128c5b2821536e3ad88eca9b34e34a1354d7918e22d446b8873121a0b747db54d5a9925346a68889f118a21c4a69c759189d5346a688867241a2252a68c8c711421d4462754cf921e1d8c48054c9a8e623c2a63d4750ee14fb61f093ed135215fc2be811118b652ae01383c6a7db261430783e1078a355c27184e5230a4fb2a1fc4dd1aaf1d142bf857d007646124c2cd57130a0f849b080d5066e50faa32c8891202215c78cc17b1e3150fe26b92f38e8a10340045185881200224c2cd5728a2135c1c589850f7a4d843db834701862ae407683e301c6035c8bb877d00763ad42be85b10fa651e41e683c9004e08942ec8555057a) (q (ReplayFast.packedGroup 6 0x16bc07c94ed2b1651b498d951712e650aaa76c3e105620a9421784a317ee16bc07d80f90232170c5329501296a187414a94ed06021a32a80d4b505620a94217840707c22fdc30786530cfe53a4a389585023215a460a955d0bb153a608c85c314ca00a41148650a96b0ac4152842f080e001c0028bf702320f842b4861d0c1e128c2c3841b0b8a1f4c3ea85c90e8a46cc532826b0ca227e42d780f901f60a54a5a830b29ca4e649e3875116be232aa5ac2c30ca646c648b94e8854b2fdc08c83e10ad20ac430e860f2b12141c280859b054a46c433e94b50bb25064aae82f3299552d608c85c30e8a115c29b82b3161a0f241888ded07d24daa8d8c2a507c256242cd82b117ee046430e84a30716194c8d89475296a1764a0b941b004e55741e689eb28a61dc2a5ac2a5236251d41f095890b3651bc280850705622fdc2b485b10c3a128c1c586530b86115c346942b0792564ca299500a8573dfc4a5942aa3630a941f095890b360ac45fb81190ad2194c33f91b10bb2548460a955ca3630ac415283e12b12166c9198bf7023215a430e860f0b8600a4110821b041e4d4c1c09453296a544a152c3e12b12166c28085070b3a0ac45fb81190ad2183c2e287d30b921d148d886830f1200448d68745054a04647979558a363194ca0b91b12b36514c653931aab373594954555387920f445798a1d07ce08841074bf787c22fdc00284e32aa5558644788c700922182aaacb272315551e149828d05e2019aa93c04d09d947de07c80fb05252fde158861d07c2128c2c3958909ae141c280859b2a8e2fdc33e91f707925574aaa84570a6650628fbc67d0c3a0e2ca9391f72ac25666480920f121d5586ab087532b1f483c43551f78d0647dc627889b1636227a8fbc67d299e19f4ab0876323ed55864508b2710e5549e4f5956097ef166ca3785010a0e135c30e84a30716194c5fb868d2b1e0f24ac9931b2aba115c2999526aabb0094aae558fa8de3dfc98d942b0742549aa15d31b28a63624a634f7f85de532a5fbc59b0a0e187425186530cfe2fdc1e4943f1efe514ca154f7f9aae4aa47bf4bf78cfe166c28084d70c1e194c5fb952109ae3052ac5d47528de514c627889b1132227445086fb12ed551e1f095890a02167415884d70c1e5514ab995472b164f0cac78745182e161462d84bb004e1f5c3f283c6ab1f551c9cb83e10b36141c15884d70946194c34694172b1e564ca2987712635565e58d889aab2b224403b8826ab2727b49b4558faa8a563aac8c4472415551e26b954507c248cc2cd82b10c3a183c33e87452b1e0ed4aa38a6907ce0f8c107814303e9563e3f783c72b1b08a43eb558b89ae11648a39137182e1612ac4caff07c1561648b95852aff230cabf908aab0b561462795878e9a1d2c4305585938e223aaaacf7f2aaa4aa29fdc25927f5560e0a38008ab03153c2a0882caaff1d64437557d8fc62bcaabdc74b16bd55e61298c84aaef22cc4808fab10e155d617894caaae739a43a2555584be3dfa158c3e10562555408c856b1552554491d89529a4b078401485fb1a4952ee12c94baaae33a44ab6c11502220024132803e948b3614ab688d51166242c522883aaadb3614ab68891111a209c522889caadb1e543d4956786a20d2c42f554d807e0022a4dc5dd20dd50e644b8a3d11554ed6251949b08750ac61f084a31d8a194caa084d70b365534aaa85b1023250e42ec802709820f4420d90810e8a0ac432893b4a873559caaa811907c25534aa092330b36140428384d709463b142e18a650a6e00a411494392ada0f22ab7c9ed051d55b67629081086a19443a28005000e1a24135830f2ad7058cab4c9ed0529559e1f095410b3651bc2c3841b2acb552cab1d4310f4a4e82ab0c3c92abf1fac530549b89ae3ad4a4d8434aabb009c1e8554d87c255042cd850109ae128c20d86532aaa04643e987d50b8a1724a548a652aae55340148789078610d40028007081a1d14328826b06121a22aadc89f111222cc4808d3f10ad55663a2955b1aca00dcaac555b8012026412e955981720c52aabc5db0ca2317aaaad54109ae0f84aa880052aa710244c2555187c2553e2518434aa9b50c4aa5860111cd552e9ed88f70e9e242aaa4c8f7120a2c54485554780525516012811118b61612aa1c8f720de242aaa0c3e12a7f128c21d553d8fce37b2a9dccc9056614daa9cc4cd18f154de78e8c06a9bb22f44e388f6a7b321449ec88f2a93700144c2c9850b093a5e46288d518ae242a694d4310f492616077811101ad0f861f089851a52526c30794231d2e10bca2894dd2a060022a6ec4d716220cdc5504e979d2e34a44c2950529b93a5e69489852a0a3a5aa99d05f0525526e694949b130a3ad4a6ed2f10d561abc39f83390b053a5e2be85810e7e0ce43584d29a9ba51444c28e970c1e508c1f0842f2a66508c6948008a9bb261474b860f28460f84a6e9535823254ce6dc8028a9bb261474b860f07c242a46294d2989ca34a401453238222421e00484e50afd314ea828c5308653a5ea6e83e1130a421ca2894992646001401484c11d2d4c8e1f08985210e514426b8eb50b06035c00d80192102476274bce97264610d2a6ec98504523a5c55454a58e9a1d24434548591020b5c4195087870650445548029135215f46dc84c1210e4c8e00e91d498a7) (ReplayFast.packedGroup 6 0x573e73a82c0ab9b395400455cb95720a4a8c4c8d516422402637cc6f231157263a182c105720bc481355c7857200240c68028ab8b0e7443c55c3a6c2038cae0c113157156fe3a28639058156f604982baab7722745eb8886ab73064c16055b78b86171c38680291ac2002248dc91b1256216aad2c89f073a22227cac0c11a9a3e5405e5599913e240448388890df630aaabdd54b1b39554644b838f1155550675a8435094615f2a88c89f071e22caa76c6fb17d14e1e44e88b1071e506a979c89b071e22ba91dc89d110e0e74a0d4a578b362bf21f0d4390f52309c64141c787c2128c0e393872a22138c204840d24765514979861d085e19f461a957b14ae0064acc83cf19c616baa22ce7d0f89295ea3084e3071626cc00f93ab019a161452b88f0a5e7071ca88923b09c6551420684070812001c002938707c2128c2c3841b2a82141c280859b246650c4abd93ab288a00a473194ed278e1e94979825b247d53b661a948f0e8a1304a765445986a08a411283a90ca21fac3449445037e1e22a22c38b2a6656d4a22832d0b621612a90c305051d54461f084a3038e5544307861d1ce6135cad44e639cc64a4aa76c3370b094e7e12d95a4a70f071c1f084a30b0e0e2c20d8653270e00142718409080e48ecaa2939f0c3a10bca8889b30b420db42f095b500521324adb95210fda01ac1d383e707d20f94a1f820f067216142d885c3282e02642ad94ed017656e44868797120956e64e395250f2e2302adbd5af0fa2130aa88d387273e10bc0e384e32476551420483e109465442adac2210436083aad9c8bf154a22daabdc4e32b5e55eaa88c4e3000e0e2c2d78019019a03ec2c285bd0b6256bc9d595108b7b0ee413085bca9bb161407785aea73f071c9c384e324765514203840907c2128c2c3841b2a82166c26486852b66559291dc40d0812138c358942312a60ce42c2811924754e3e9cf947b271e537462b89db120956ce1df80290b921c2426155b19202296c487554391ee24142ef9542ab5f0efc4d255ab91020b2c434558983c61ac2abdd48d0b09549646388d72b0255ea9c3c1c707c2161c1c595890b3648cc9c395ab2aa2183c33f95712a49566610d9598aa4b4eaca928909121a2f2448755abab12135c0e395ab0c1e56a2ad6c3cf2a8b0464aa255ab87c2071cac493870b0e166c26b841b0d0e55942f995a993561d12ab2d3ab2ac9569e3078744ab4b099c0b755a38e8217ecaa6538787c256242cd8507130a071c2518587077e0ef41d683c12aa21874a9993870cfe13243f7959f08b2568c68d8028ab474e14a0b94530ca656863b889051636242aacfc5c52b1627943eb5387838e0ef41f089852b120f04aa8860f00220eb42ce812d0a0e128c30e9533062e0304acf93851b12166ca29838b0ca656849c3886eab43071c1de86531c91567e26b85c5226e2c3429a4d1b8b921c1468d559d875a0efc1239599854a1d12ac7c791174d562e2e293c2aa67096ca995571a846078caacc6ad0d62120438a43298652242aaa9c115005154ee35c8884aa43128c12d91f720c216bc4fc940587ca1fb21e4c9b306da1782194c90510aa23fca0288b085631ba45b242a5866a0ca410741c787c2128c1c582b10c1e18741529423038e54844c283c90cfa1a0c739801109ae141c2cd953507a2518408a810b07962fdc05c8f8d189e54ec3a99598aa77563c4394f8d90ea210c42e889911223e34413553589ae55caa90c0072a6a25caa8dc11900510f261f083c909ae2bfa1e4c3e1038e0a94158860f284656241e481191a9e130473185d8a9af535c46b54b38ad61aac522c4c10e2926162808afe8793071c15282b10c1e508c1f0838b0ca62bfc28385010b3648cc4c283c92aba0f4408a810b17ee514c692867f0482115c38a87e90a721ab4a0b8a4503fe100c18693869a4b514ca8d4985a846194c5ed9453130a19fca3a95711a4a52cc742d4171c79291643994292a492616a29898528ea313c44f889d10862284742885c930b3474ab88028838f0a94158860f284618741f084a30b0e54844c28973038e19f43418e730022135c2ce85070a02166c3a2824b1cd22fdca9d83b7148954ee1c583c72302042c05c901718ee2c9caad4c7790ea210c1638c76aa531f9452f55218ad61f543555501913a2c9c43754b5851a0a5412f8066838f0f841528973130a0ac430794230b0e562426b859d0a0e14042cd94b52ae6540434681c7076e1d14522cc17147200a20e3d453078e4604522810b0172071c05d55018c1e347433f89bd0dfe52a48858650a96b0f8415289732b120ac426b860f17ed25ce271897297ef1d146c8902c930b0a94158860f28460f8426e874512e62bfc28092330a6a045401b8d25001125ce002848313090a96158861d0c1e0f842518bf7054a10bca5a950112e5545e3f38af2aa031a0c33e9479023215a42d8838b2a0226ccaa98bdb29921f1ca69c8a1118e534c43955018d0619f447885af01f203eca809513a8e65342a80cbdb052a0c141e44973a96a54044b99479071654a24b9d4b52a0251d4a3c82b1054a10bc2038bf702320f842b485b10c3a183c251838b0ca6170c0148221043625cc4d99553041e54ec78e853d29db5054a15d5870ee125ce5fb94b52a0251d415882a5085e101c1f085690b621874251838b0ca6)))) (q (q (ReplayFast.packedGroup 6 0xfc07e95ccac8f586426b8b110afa12048a396072c8e157c17d8029030e0afc01a800904c636fcaee5647a5de59167528744ab6f135c28595d10902451cb068b112c8a14dcadb82a92ba559164769417298f514ca63564390e60b7445a560dac0e2ae2af1d6170af203f400f81dd0476083a657c25905de0a32497c1c50872183c329892f2c1a32bc33f8d1d2bc65414b108dc79c52137448b94211b8e23b2af1c43113da3492657d60d125e071421c860f038e194c346961909ae10c44f687e9195e578c29e94171b12142c2e1830d01ee115c1c382050a6e028420055e3995e16c44f694532bc532be4f6945309ae0d1c2be857f0902030cb0390031b0e22744868caf110d578e6e395e2ac3354142198c530d561ac4b0b801b000658640128714ac8303b460b563d9e9a221ab06c381273a10e430784332b0740bc5da5383916a2b1c445526789ba0094b0385c70afd24be21c860f038e24bc933938313da09641768497057218f43555267925e10e430781c70d1a499c9c1d3712a6a10ca933c9ed06e2096424b86b123b204f458250c58d5a263cac1492f88724e741c0892f182a135c219492f870209649ce81c50872187430784330d1a135c7bf95d101ee016c240838503fe583486244d3931e0afa0e2c4390c1e071c0e287bd125e58f4933963f064703b49c141d98e660c8c0ec838d09a62292b1fc57f0b06172462d563d925e10e40e287bd0f6e55f4307865312de58f42e585c50f9e1d14aee86ab092e3c7400482652b0158f6497896f087207143de957d0c1e071c329857f26aa15f4076849722ee3c743a28e6908ae284cac0c8ed282e4fd648d8778a7132a8c4744319801e0c640e4492f887207143db87bd2afa071c265874309ae1374272891727ea560480196310b6217243e794a91ede4fac219868d191a4e2449788ff1642234ab1dc8cf138220d2b1cc0292c560022b18c7df2be21602ac0c4d70872183c0e38fc32c414fd621c81c509ba135c48b87432afa183c0e385cb24ce4d549f595050d621604aea892f11d9071621c81c7038a172c93396310e86135c26e93f48a87560446988c30a8620e2ac0d581116e152441553f58872183c0e386532a0a1ac42c095d511de245c9fa88ecac6f23fc4699635888e18cab18c1c50b9615fc0e3843924ce043c9aa80250c1e194c3a28bf71cd2115c50993eb28a6505cb1888ed2c67505c9fa52678b96008c012861d0c1e316c2be874309ae137427287df00121c4431e8433028e0074933562f8052032cb01801ea92f0d5c4464e8591062214552887a838b525c26b81c512de10e430781c70ca61d14add962f0b8a1f3ca5495dd1ae2002412f94531d0958c63b8890a9d0b4fac742562f89ae25bc3ef962d8e0e00a2addc7db0fb24e5638389be838b10e4a4b84d7038e4d8455c81c50a15340e0768d02838b14f455c860f0e8a56ec60b803b0b8a172400c80ed01d2157ca5493951d4a4ddcb16868d061a02dc0e283f8ac5b19fc7b784932c531f3c1ff53958b8a194c3f787d91cd24e54529c70b137d0e6e3ad8a5287330c5c05b41d986460c941cc839b03b2256aa4bd629292d58ae3a1818d058158a626e9627922e508432994f6ac4b23ac4c688e8ac471d0c6df89a8a92f525c21c4ffb81ee3feaa10d42129e2242ab10d5052c3f585c014550991da536ca84561d87f60ffc1868cc6abcb316caf885c90fb9525e30795050866160c00d9383982e1d1221cd38308712006a12885c82a720040a9544fa89e213a9c4c2ef2b8d3dbe0148dbd001110e67b78a572bca10e2667c5fb2bbd10e621c868496671d2445e443988721a147b78a57292e16c40e3841b271210dc3de93610f6e03b43f68c170d1e0dd485a8ccf28762cca9c4cf6f14ae525c0e385c90b8a316c2c195d1086e1ef407187b7141603b42af87cf182e00a421a868f27121d140c4801d191a07cc183822b037a4d3a7b7d3831edd586e1808290ac33035c93884c10b01585e35582230d61585644b8c2b11013dbe7b784390d09584e378889917ae220ab08c91b0ee558360ee960d0011583e357802703d937663838dd8ac1b06040a3560babba0022b04c157028d581e01187152bad58160118714ac071c1c0ee86acac030344004554f8d7e3ef221ccd1d0be610e475a84352a821aac8ef8703022600a26b8d3550be634747f285cb0f9e3fcc6b886ac887317cc68e8afd08720e0c00e86b11c5249c48ec4f6f88363dbc26e84d70ca6553aaffc18705720b0417d94a6ab7f1c2c0c48650ab771f7caf8857caa9f245ca6d938e9edf071c347954f1ede106c329843729324d84af985b1022614f421a8685003645dc60b95bf2b7655eaafec163051957ee47b8d99120956ee329943f27ba56eaafcc23f07f54e064959380abef3ef44334e3d922e38f27b7d54f086e5264af785c928ae26fc21a86850e16062400e87d91b7a1fbc0f98f6eabeb09744ee55f3a9324d84ae0850aabe312ec62d4b339b462ccaaf7d49926c2142c2e58ab8abdb23ec3a4890cabd723dcaf4c75710dd579e446839510e9579675a8e28abc722744438bd71219578629b95df805a0022aeec5fb24e21ab2aedc25f007d57662fd81e10d61575e06380d12b9b573400f55d5821e0344160813d0011195e0bd8656aba714dc3a2808d12fd57462be95c10b05) (ReplayFast.packedGroup 6 0x22dc2238b9f0a32230403795cf0d614aa600888e908b2541457f841b1196219c2238b9f1d7623ac4188d1b2c420bfc8d880bc95cf007400d8ae1273a1f941828a5f0fb20a4464480af09261002570c293051a0c2c03344398e86160c7148c16838b071421c859b15fd0c8e1bd832295af2b8418c443991da4aa421c8ad7038a2bfc283867f09461874307875b2b062b9ca298c52ab071d6c33f86532b06514c66052a988722b5c0e28aff0a0e128c30e860f038e59acb3b963d25524c6ab1ec1c7038a261456b967908722bfc329966b09461874b3a963cacf3562c31d8cccac7b514cb1e5677a6aa1bfc6a7567589ae355cafa8008acd71fbc3ed942f94a61f62954cd57255227ba573d02f13dd2b5e476966b038a26142518587087218740e3865315fe1a342ce850724661fa4b3a8ad70482564ca298ae7068e23bc6c787a895cf3f5c1fd830d0256370c0128ae708ae14e256bd66328ea50bc3b887731b120b0c48d808715ae3cbc05d542fa8ea3dfc8179117285d59d6a3a94170ee2514cac08f7f2cad59ce6c787a92ace228442e8c21111959c64518c57114959be46588e906ba23aab35d66b11d959b63d4956710ba2e9c446566b838e07144c296690ca6599ab34d58b199a12fc22b5667ac7a598e3a388eeac7b505ca095497aace525c42e55d5a8de320c9e354ed810600a2a1dd46f19071ea43d286b919050c8e12c8bdb09ca551a18cc84918ae211a0e2c4390c1e194c0e283190f6e1ef4191867f0fda4ff41ba8431284a227448688c310de1d64627943b28e239a466454258eb63906ac38c4f1c810c8e19188ec9a8f2fa44584323838a351c21c83190f6e1ef4191843129d90c8e307950528ea51e43f683752b0e0c8c73e942509ba29742be54258ca6543a191d52309ba160c71483229a8f10e40e283190f7a183c0e396630cfe509444e88551a8e4ff41ba843110de57544618759287e313a6a3c89d0f7a0d1c45882391a8e135cab9963c9a8f2274aea8d47110d5096b318d1d087219fc0e283190f6e1ef4307875b0fda4ff41ba837706f20fb424b84312b0e47643589621189e000c0a191b110ba01ac66492b928495996a448778acc710e40e283190c1e58642189606ac9b1bc45f456078f6e1ef4a76ca1d0fd94f86a3a9610a75b1e6c5698e5d0f854b5eac38cc0a4772fa442f50ab91d22254a7688a89c83210c720885c9ccf09645ce91269b8f241447f93e111a53496a0b9421275928a63e392f30df658ca18ccdc70632071421c81c70ca6399ca1f923b09ba581c21890ab0fd24b5ca298d250cfe4c6c3b98771058614f46c4850b00be007c1208401014228a4a20c53527ab12f422b52d78fd242ac21884dd13da4b5c7eb964d26c14b5ea37865311e24b5c44e944112094b5e28993431b124f52855d43f0ca642ac33f966125ae514cb08931aa5af39f4a3792d7113a259c4435661a7062432855c6532156349496bc51326864a3c96b5607a47650fc47896592a0a13742be5241aa0a5084a1f90ab18a64904a8a523b8ca6581c33f923aacbf27b48895441a882221ab2cc5b11b47368c5ae889aacaf1d1c48095a5241d42aea1f889d120a243485588b0a7074e0c4875645921a240c42c8f791115399e6e384390c1e071cb2c8e670d1a1374b228e692131399e26e860f038e399cb22c08d2c89399eb2b8e66acbb226c024886cacb310e430781c52a6a5962b2dc03500115966a1094710ca638f2b2bcca30326002413282c09cdb39b44504a2189ba2882b19c899071e22b26e3c319004a316c0e28439038e371c26b8e28a47756dc91d9633278d595673e8bc6a363045c8d856078ca6505cb2a960711d95956a0b8ca711d9581e3a3877910ae0b5444455e3821e14eaadbd523121946c608785809b8f46c40128c5b1b8d39be73788c69b8f194c6e353f1ac261f0a8d8ce69004a316c011861d0c1e194c9f8800901a202242c082bb0b8e0b0c8d8550b89ba542aac0c90d0e8e243a5e3c8a9125f2fa444a43198ca610e430781c5125e56dc18c867f1a3a071c5e384d717ee3492629cc4f11292f1ea828c532c421aac35895d90dce124c0a18bc70fd20ffc08681070b012f1e71484dd284250fc48b93cd178e361eaf1889c86330714adb892f0872187430781c70ca61a34b0c84d708623f1c18c95810e8a581c12f94531b0e594e44e88ff121a392c4434d8789ae361ab03c7e9287e40bc13594532bba00a4373821d2c0e0feab28c0e9182d593655c834d198d3f5e7eb81c307fd581e1618773113a2434af1cc2b110d560626b8fc70046581c38a87e916221ab43a2810d028607b412083fe8633593422b95810bb22ed48178319006200dc01495e3145204ba18cc4d704d600a40a1813f2bba08741078319003e1554b27c05f0a15560622b964d09ae2c4455c850b2b021554771853aab031d148179580ac9b135c9338bf72b013f1e2408fc6ac970774b24c23d041d591e93890c4ab6f24bc0e284390c1e071cb23868d2c3256dc17a84310fd23f5c1fd823f0482007c68181251e6e00a2b23c4390c1e071ca9a95d59a3a541462996210d62098c65195d5022e1602adbc92f038a10e430e860f038e194c3469619195e135c21895b70a0a591cb24964b1f8b12047e2564b8bb200a42aa812f2bc5592601280231cd2043408b81130e2a)) (q (ReplayFast.packedGroup 6 0x3a160e281c7150a508432996691c7b4fac71e4e27a0c6002252bce85110d0e0e12d84970706417c30e833d175a54cc06a891103be46120e2c1c5130a45ec52b87b70f7a1f9c7138c8d0869389e0e2917b130a295c3db877d0f7a3c7424b8e2709ae5744071537184ea22528bdc98515ce07140e38e272c1a1a0475a843500360074251967726e255a43be85590aa61e0c8bd83fb07fa090c011812aa2f752dcb418ca9189e225c421889f22f6527c42e56839d6a006c251843909ae071c15d917723bd5a06420888110b63df4442567f989e597444b88431efa2172b3bceb5086a006c25184390d02135cab485050f0627746a55477a8ee368ab0cd1b10125364e0138d929397094c4e5560d838a389c4c28ae71d6a10d400d801d09465832b07c0a107f14e2ea24938b278d583626b95690aa615f42c18e291b2a367c2ec80032c1e2e3aab4c4d72ba2142a86ac6f121a954d67778896a78323e46cc8906a273064c15c506d91f6243c42c967710e53956aef906a9c4f10dc4c2cae7038a183c33e8683130a389c26b859b26b61ef4218874522721df4285968701ee00c47e3801f001258341318e550afe518470d86e70b6232b4446908510e9389e4c281c50d0619f430e860f15ce071c3298e7315fe541400d801d227258643de843906fe3324700938d1c4e3a9670d908320d9389e9c69479147e45dc2c085b11d724f024c2c1c50d0619f430e860f15ce3a942188e27130a141cab4953528c2499cb3f8e4b913e24047258888acff2254a6bd20d10d6392c42d536fa8c2499c9b7889f120256949078c4ea6df5184a6b936f1086226443a844702f61bc4319567b8ea6219ab1ec6f1157d55a6b1e83052ad158f63f58a612cf5420e73e8cac9c4f3a9421884d7038a1a0c33e860f15ce58f48418e272d065a1c2855267acfe243a713c4d72ae6518471385050ab2154c7c6926711de4dbe9068866a4cf4dbc4874e2789ae55cc28584d71f8e583458885b128c2115c71392672bc257743739681121e50a43e15681a8c2363c3e1967e92d720fc4b5885aacff22849b688729c4f135c7e3960d162216c402080110bb2043408b8e27062202fa713d4611f1a313c3908e2728c23e34627872129ae1d4cb3f8a7b10d559fe42c8873111620f400582c700ee151c04e5083ac7a3a9421881c50d0619f43078ae70ca659fcb4090832d13547c4875083a8c2386c841920d10d620fc42f8d3f10b55a1e26b95d126c2316cb42c02515715a0e33e855328315a0630795351d49420e421889911422234841889aacff135c7e384572ae659fc2a98c6b24ce14dc3a287eb161a02943c4567f89ae55cca30967f0ab23e3480b936d2ab559fe26b95731f8e142cb068b110b6259fc48788b3111250a4555567fa8c2363c6558e1aac7b3a9421881c50c3a58f418289ed205e0a324e5c2d3139559f6457888511fa34fc4294bafac2e3f1c5d7563d838a2b9c307861d0cfa3a94b1e86832cf759ecb2ad4612caa386e45089031c362162b3dc4d71aca59d66c88008ac7b0bcca6585052abd3a960e2867d0c3a183c57381c71ce62bfcb0c8ea498270d4460954f98cfa5062752c01d0036541457f861d0c1e10e4b3a963d2a0a10e434180110cfa187430783051d4a0a44ae884dd09ca019ca7c967b0efa02bc2008243042e08640a389a8acf70c1455683f120f246c405f54f9a71a51bc64394f90b6259e675c88f0aceb006c21c939d1d4a58f63a2867d09ba5062752c43915c20a4c27295d095cf07140e38ea515ce19f475a8435086e006c25184d7087257443a2850b0c6a58f2752c1c50fc2159c3db87b909462bf44d982090c1e39ca573c1c7038a2b9c7529674acef1afc5ba567589ae3ad421a95410036128c8ef85cb0b9257446cf80290a162e3c383963d8efa1f62a53cc811111517635f874f215d3ac612c82f329961d1409d8d4a9d4b071457384d7038e183c3a28ea50fca1f6c3ec85cb0b8a172475894a70ad6587c9e3945d2b9d566e79688ea9d631f944c287831d6210e46818582a8bb187421887e528ba071c3ec87db0b9217142e5860f294e161c2b5961f2b365886593886aab372c9ca0454a789ae142cae8962d2bc9517652f830513da141414a4ea5838a2b9c26b860f0e8a1a0cacd8ea50b0e2254a2e8e692ab551767348b27202d3a960e28ae709ae183c3418745038e566c3298ea50efa15642a987831d621f6c3ec84390b0638a42e480cb294e263c00482bf02861ac4a2e5395a72a573e44c945591223cb444d5395a72a22b41c68882a72b51541c688a51e5a22ba752c24b09ae142c0208ea51086227c42e888d06ae4e52752c0311d4a0024131955aa72b0b643a982729d631df43ed87d9272a5792752d56700623ac43a98ea5202d3ac6020824b1cd2405c75888452b07460c1394eb1ab063ac443b558385b209ca573cae7086d4aa63ca966c95cf07140e3860f0c3a39cc57f9505003610e43a28ae70fca1f6c3ec85cb0b92588cb10871095cf183c57f95050c3a39cc00d84390e8a1374465889515ce38ae3b488e895cf07143078aff2a0a1874739801b08721d1426e88cb1c561a0c57388e904eb09d44264ae7838a18743078e730036071c3418aff2a0a10e43a284e515ce01ac26e84cb093a0074329958325521df43c180090fb635844df5583917e) (q (ReplayFast.packedGroup 6 0x16c4b50826719ba0cf40f28145005212f426085c30ca25a6e9c69647a75659e2862ccd7038a4314b4d89b70afa15fc94d898901a6082424080090bf6591ab4dc1c7038a5b0c9f4969b1d6943160e281c719a64314b63c9b700115a4638a867d1d6943160e381c519a64314b4856a586761ac2b48c1c7038a334cb4896a4987730ec3585691838e0714669897f19ae183c33e96c9175d25feb488cd7038a071c4bf96c32d965b1c60d93e8ad97071c0e2969112fe5b0c9f49691038e07144bf96c32d9315e44cc833ead87418c2bc868a98371d042bc8c1a99a7099c669569bad36335c0e281c70c1e18747e396c32d8f5b0424b96bdad8215e43458999068a078c0f4801f01ee0024b5e9502ad875b0cb6290c5a18a0022b62d17b0af226ac19f56c384ce07ac66e8146ad83160cb5fc3330d611a2e133868aad7b045c01f50c58b9609a406a8e372a0525feb488cd7038a071c4db857d0afe4a6c24081e32d7a078c06989b7131208244bf90c4ad7b470419e56bbac861dcab5cc18104555ade0c182b9037e051a9e9c5c327a55a46b48969b0d0934962d885c31a495ad62be857f092e033400f56b3a8a6099c32981df2d2a0cf4930834706c25abab08d4532c215ac64428395115d0ca66608328ad5f5844b56c90519de242ab50c80b27d15a6e0e281c72d3634747b596a104ce07acb55c0292d53034c1a256a7ad460022b50d6a1038a5a9675a93e8ad4709a43a256a1ad36335c0e296a104ce2a82b50ccd72d3607144cc8aa09717177c5c5569b99ae0714b4d936101aa5a7e9d18008ad3b12f42608650ad375a4421b569984ce17dc9d89693831e00a2b48ccd7038a183cb48969326c15a5e1b687bcad2b077c0a3569381aa5a0ab48c1c519ae183ca828e4d2d0747043a24cd789ae335c21b53af9efa210266bc4d7038a541466b90631351335e39f8cd709ae1874739801b09ba5a0ca82868309ca1d0c26581c50706071c32993af19c61edc3f0877d0efe23ac9c6806b00225a4406991b10b02500415d85b116ba50d2b48d38d025a4dac04982bb27d950d648188d711163c8441e53af8e7e335c26b861d1ce6127400d84dd2d061164a8281c50706071c4d49435275d5a3e1268c84a75f137426b946d0e864f1c47593af01a60cfcb45c34719dd4ebe9d7834709ba33bc9e353af8e861cfc19f8cdd0aee4ebc9d8543589ae51b4272806b0d06187426e87430e7e106c32994352d161df43bf87e5025a4dac4778c732d1e219a639ce0118e55a3e677968d86ae22a2b45c7db0fb217246df8710ad0719f421b4cd789ae335c21b5637836208aaabdc85511ee21bc7be8904a9ef22b41ca888299af0e0c66b957b28a6137426b8653122e53daabdc4e52af60022b18c75b18ad55ee0e287bd09ae541430e81c720c64ea43a1873f2d060d140a385770c7a1f7a71ec791249a22b266bc4dd09ae0e0c66b94530ca638f2a16c0091a7b1d0c39f963099af1394004861d09ae54140e2906309ba245c3de838327d61d0c39f81c70ca64ea4b418345028e15dc0ba87df0dce50acb1b4be1803e0d84921468b83d60d121c1c1c5038e096c1c1868b0946141c919905f19ae54ca345c38309ae071412d868b1a7a2f8428287831d6a0a443a28e4d02760022305c4470dce182a5f0c1c50706135c12d850b00b62f84715c9dd00112f861c184d70a16016c004868b083607141c18a8509ae34f40e395410b623ad45f090631c553b4e44088ab072a50b2715d3ab0ca61a24a24830902b239f454987eb14c251843e14be189ae142c02d825b2cd21d140048a850ca6418c9e3943129421d3c769468b838a2a141c184d708362f84282968b1d6a5504726868b0012135c7154e8584b60d7c9eb468b84b61a2c71392310d16552c32982912c363dfc88b82c30abe1714a3a957b0ee63a12b45c61d2cd710c4a994be18706135c28581c517c2016c0048e2b84b6277269ec25b2b4d2f860e2838309ae071c285806300b61a1412d843120be007c19e81df00110e0e57f81c504b62f8421b860f19920e0c33e855a8707071412d81c707062f8421b860f19923934219801b0c3a12bc542855b0aba1a0c3c18ae12cee0a443a28347014e26a451f8d3d2d0638ac0a35631805206049d84be197c210daa1ac0d30b9658c29e9c91711da51c49ee4f238aee0d12742c8b127a60e544434be1838a071c1c18e4d150a096c307861d1d0a19f43418e731a6a006c570834717c2389c3f58a610e8a34f647884dd278e34f4b3594350ea20e544514d3da7e634f25f0ca8504b6106cb3487451c02132cb3b89a92d06051c7158a3f17c201bcb4589011e462352b45ce010ea2232c79188bead070ccc0f2963127ce4882715c199027a36fc1a285770fbd2f867158a3f05e601bc148804117c138ae71588ca97c3380446584f117c222fab3bce4d1c4d59ae8f48e7d27564e343e2543590f21d4444451e9921e1d444634d3d8ca650d473e93ab271a34f4b358c1d19da47a2b35c98d110534f647e88d1110a111c69e5435921e240c42c88b51212539c1584e858c3a183c0e281c7070639345428e850866006c257966b286a51c4a1f950b89ba2f6aa1ac60f0ca6542cad453b1a86a00a2257c25b06be3bac2574e85838a2a14307825b0ca63a1466493b0ac1b39f4a4fd3ab0f8545ee35596170e29) (ReplayFast.packedGroup 6 0x51846d15513860a27b4a8a54778cfa23c43419512962f2c5c3e4506da86251dc836569ba8de16c49ba8da52dc25b6c9db8681278a30329dbc6532db6001c002969b2736106c9db943128de10eca61801b003a09640b68cd92a8d5b862e185c700515b6e00386830cfa065cb4d90dd2831369620484e3000a10bc6d255cb8eca313aa61d4b72862314c39586011bf951262e38e62a6eb13043894da58836194c2c18e292ba257cc6cf900326ea1e0c00c96db289235eca6194b72cfd06de4bf840909c6160c0668e29081a3f1c4bd81c7036e3cbc6d285c90b8a00a4ae596e12dca2fd443356e5926223bca18914eadc3103420d86530c3a19f4341842d2b4e30d4008801f04b60cc419d88ef041e219c10e87d90efa1dfc83c8c730f221ae48a755cb881a101c20d8653085e10aca188745003e096c92194b70d02317c30094a0aaa3537c4574da5836e25fc20484e30b0603342d8840d1f8e25ec0e395512b965b84b7286811b4a0984b73c2fd22cd36969d58c0d28c23694a7b937911dd5b962d8840d09c6106c3298c0d273650c49d58c350e8a096c5ba96d0adc34eac206867d186a23c4afdd4612dad554627185b1081238a4b7054ff881a101c003841b0ca610bc61a95fa836f25fc20484e30b06033471485b112f6071caa885c90b8a1f94014926529fe06dcb71c8bb1c02232c2669629964223a20dbc7e50fb2088c21591050d12496c66381b6aaa325fc20484e30b06033471485b1081a3f1c4bd841b0ca658a4b7194ff2aa253fc9cd9431081a106c329874504b62dd447356e38b62138cb70c0290982170cb6a56db8d024e2ab6ac40d186a5a6e2068407000e523cb4d562992fe10242718583019a38a42d8840d1f8e25ec20380070836194c21795cb186a00a426085c32bf7523c9c551ab99525b5a5bacb752355572e20684070836194c217842b003e5544921c1db0d121d14198939f041e087492155518d024f925bacd9916ea214aa88c33d042e0feaa84c85310da23045068836a9ff1874216947da4b65b5400f4e9d80363a72a1ec89f299e313a4bdc97f0812138c4bd857ca84b50c4aa593dd2bf536ee80195ca9a4b36ec485497b92fe1024271800512f634942c18e2928f94f7eaa59424962f5544a888b1725e54e8616a8878a70350843b84d2592f625fc206840909c6071c3298e291f8e34942e485c500524e043f7926524821a129c0c4e3081238a42e480290b8a001c00285831b3e00640f980e9200606dc9ef868ea48310bc7ebd4172a1106de0db823f2c5134964bf840909c6160c4bd80051b3e006c2068fc71c52071c6928fd708364e84aa5840d080e138c003865308761a1434794250b8600a40c48651043a49043ad943f236e53fa920c18908365b6c92087730a7a36241618537287a021c9c05425a8e2505c920c7712db53f5e0028d9f01d20064801840d080e3f5cb7086869faf1fa47eb4d25800e001420484e30b06367c00c81f301d238a4801840d080e194c30e842f2842349433f96e324823054a1294ff29e55b8e2c180e900325b863f483ff09264a9c328561f982a368a692d46f0b62194ca3a85ab0d1a349401481b7145223c20dbc23f07f206dc1154a2994521f0a4bdc97b12fe103420484e30b06587c3de56df90c2054442356db920a23dc35b95fa935b1ef421589acad5f561c9f05493a92623fa4bdc97f081210342718e29080e25ec2e485c500524f7c3429627ab7e1a3a9efc42f2c4d4f4e10c820e92f725fc204840d1f8e138c2c180cd1c5216c40e3841b0ca64eacb5796db27a61a3c9ef91b72dbe25ea9efd3a127564f7c61a96dfa87e5b5ab6ed05f06794f4e20684e32c3e194c06696db2dba4f4c01481c70d1e08fcb0e56dd88360334b6d954b2862194cb6e875b2bf55b7606696db08364e84aa5943127563364066842b003e5b6c347841b2a9650c40e386532dba57ecb6f802903b60cf4130877304b64e02b6fc5c32a1d5b76120961d8fd25872b6dd3ab0b62103427180050ca61874217867f186a50fcb6d84af2dae23c2b6dc8f1287e16c475f943f28423922b6cc3612da95b5e5ae90c4adab076cb2456af92fe10242068fc70b62106c32993e528ea25fc204840d1f8e16ac2718583019a38a40e38653085e10b434694211a4a007c014823b2c6e076c115834720be496c0c396aeada7087c32856d191562aac44056cf82a22d82b66c54b27b958de0ed9637041d24a649496a185a20b54422561f86621d12921c2190ca145b60ca969ca18b22bc55588849f8f138c7148fc72c3d335e47593f3166e23a24bfc97f19ae0714862916d2d4215f42bf95072d6a262462d833313ba082401395410c1e1a0c92156a1a2da43144bf8cd7038a071c2d8880b1c9a160c19896a10f6e1f843bf8745001227740a082b912625b2e47896c9a8c23ae29f1d3e311f55b0e47e890911a239f455156a1838a45b466b90c51016160c19880cd1c5225fc1c196a113ba5b0c2e480292b4e1d1409d8141086e10d4344801d0712441411f830f23ad5b0e0e28cd722da4314405858306625a844ee85b10836194cad393e5a7564f9473e87c3299e1d8c47e8b1511e54eee44288d11e9220da921cc35277545b68628cd7038a071c3de916d2a0e5ad41339242a2db202c7268e292d861724004826722da00a2b61c80b1c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4204a248537000a001c3a29617275650c46398681282a0aa43bf87eb1bb23674a5b8eb113da0a540a48605288623ea6cec7eb047a50549d585b11b3a40744f6826b1c3e1b9ca4f872b11ce41bc477501da8620fe41078dc30292021ca214dd9a4b60d02154d3ab0f12439c1548091061652dc6ce96d72da21d9c8d0888898e7194c2d893e49863085c0db85b10b0e071c20d9395186226cc2cd87e113f21ee43ec836d03fe1b9c5738983285e31ca6bbc847118222f47be886098e73804639872511761d646b8d01d10d531ce32988cb11d21da4639435d8ed20d72639ce0118e62d7c1ae88be98e723f45b588c0986306dc2518d71087606dc25181c7042e4e546b885af01f603d400c85cb0b9215ac2b485870836183c30e867d0d06569c7398493000a00a4b0b8c3128de23bca728751190530c632988ef002203d407c8587201e09841118d830fb21df405c8c73186253926b8d3950b9252a42e581c7042e06dc2b685690946161c20d86530a02167428393cd1bb21a046b88435210200440028029285e1d1438587e50ca2387c7978175043e360c05c93b728de35dc477874f190535de42788ab106635dc87753b7a862096c1a094b7068e2dd43d688f89bb34e549e681b72466141c28082170b9617240e3856d0ad615a42c394a315ce0014003840d00521d143448dd929860c240b18295068e4f1ca50874f276d530ea5b826b05fa30a4aea54a39e1a1d04ac48f0d04b652dc01481db06820d1c9dbd4310f5a4f1a9cac1b709464edc2cd93950875524ea69967f27a731b4430875510d12bbe3f38aeea72b06dc9db89b3272a10346c9859b042e16c433e938d2966519c73e93d328f21f0a9e9c1b7276e085c33e865313664e542068d9329661a0c9c6856d038e3c3413093eca76f06dc25193b70876364c0db84a3276e3b1410b85690836194c2839233272a001c20693d30d02524c9ba948f29fe3ac4a615493836e48cc9ca8217081a14049db8587038e254c4c18fc50dce078c0ff81fb0bb20434a1287eb18322984654947b978e23c260cd4b7183150961ff877f07f14f4e0db9233276e161c329938d1b2a4f4c62f93c72d86309c9f15395836e15b40e39394a7a706dc2b589530d5e078c0e253b7842e06dc2b585690b62128c0e3860f0cfa1a0c6ca8d930d564f3421996d5276d4f360db856d038e10bc9199395a56a071260cc8ef1793225451e88a8842f2f242e281c7036e15b410b89b3272a5b844ca85a1279a128c21d840d080e001430e8c190cfe5054a1294db27a655faa12c9f91e3a59243f6541584465b4a9e9d58718a5306630e94750d1a30649c3c8ed2b0e311a60ccc190fda27e260cc23b143a083c10f936906023064033908b815a0fe2623c94111752f269ca8407081a422c9e68917188e106c3298bc9271d422e9f59471270a371e4df870b1c3d2f260db821713664f346239395081a101c2d881c70ca618745e485c90b9600a484593eb1b8d422e38592650ca21ecc7ebc21f27a5371e48b94931b8e315c4654dc7ab6623025e4d395036e085c9e68917188e101c00385b1038e194ca388bc91b8e1fb44fc95850cfe519ca1593869b8f311c0db82171b264dd40e384a3272a001c20393cd179207d4a38861d136615a43298a1d041e09043469585182a4d325e4d471122e26cc2b685b10ca63c344ca826126ea4d34a3388bb138e371a4cac36d1329085e9e68c47272a06dc2b685690b62128c2c381c70836194ca1085af01ea03ec7eb85c52dc24eacab187e90ca63f5ca10840d29b623c410b96470cfe587c84594f31792597210bd42106822eb486d821710ce0ffc495877311d94f366239395080e06dc2c3841b0ca610bc280859b2a861d6c9e6941728494f36ac595649d2f242c4828c2711ed311e9ca840d000e06dc2b585b10946161c0e3865312a6260c7e296170dce5b8401485cb021a528c74b91d91ffe00640ff81fb0b5e45ec623843a966751ec59988c2988f51c420d8653140619fc3f6958527f60fe41618303282a311c9e65415aa4a24329e6d4710ee62274443879b073a505274bc9170b9651c42d881e313664f348ca8e96a9474e540db856b081a585cb708fc50052172ca38810d130616c42c381c70ca610bc919859b03c607fc0fd87e907fe3634a2f82592cc250a4655545faa96517c48588711f7622caa2fd54b2ce54e560db81c7038a128c219856d24664ad68cc89991e19466613381df068925fe8e095a6836f25fc00284e3081210344bd81b70af941b63298689298628fca474da585fe586258bc0d71572400c00c8fee92f71ef42c18e290e8a0cc480141b792fe10242068fc712f6138c00281c7036e2c5c2e485cb0052369483644938fca0ffc24987d8a0db58fc6cf801b0b8a106c329843b2bde1df493294a29b4b172c271963f000a367c00d80c308121714a37840d000e1874217867d0d06569c4778da517b651b444a88ef10ce0d44733c8eb28de33b26d2c24b0ca609aca8995cf272a4ad258bc1b70b6225fc204840d1f8e25ec2038007000a071cb4d8027004636942ec8e67083610ec00d8439162e1a04b73946f2d92303258bd46f181a007400d939b0ca61a240b69199273a2b8483681930ca21b9c58b5199a8de23bc9cd919920da517c5704e678c3a19f434194772a2a0bcc733551591e2) (ReplayFast.packedGroup 6 0xb1c1268b82842f436c04841c784120e220e2c209068106de0db84a30706071433e821718e6166c2ce84d70d023ad42c381c70836194c2c284af22ee25fc9aa87db0fbe50c43bf87e50dce18f415f8c190e4630ec42b88f9196222ca61dd06f109e225c455912311013066a18943b278125fe1c181c50d0206dc2518c730b3a135c33e8eb5042e161425791770a0e10d400280d7020e008c0129081000e3b14949859b2466161c0e3841b12fe254c4c186e703fe07eca12947b19523ac460c4ae78e9e239a4bfc6810cfa1c4c83644af870607140db84a318e6135c33e90811d6a085c2c28435000e166c91985071d8a1a042c381c70836194c61d8c352486439ca18948f130a52dc38493ab0f4a4f020e2c1b7094607142cd843b095e085c0e383830fb607143f181b70f66166c4d993550fbe57c438491bd0c3a19fc57f8247000e261480041c5838e0e0c10b84af26aa1f7caf886350c7a1c243ed91bd036e128c573897f038a001400384e3005207d42c280c7021e007c3a287ef0d1e09047f5826b15fb058c4f6820e92ff26144bf8afc95cf071c1c18217095e4d543ef95f10e1218ec8de81b70ca62b9c0e291f324812b9e4c28aff12ff135c4bf498589c625fe01480d30b0912be0db897f0b36128c21d81b712fe166c1c184af038a101c2d084e3042e10242c29177000a035c510891728e2041c0118025000e26cc25181c70ca619fcac28c1513f23c743f6934d0e26260c0fd94e107f112be0db897f0b36128c21d81c7036e25fc4d9943506da166c2d08383042e128c329860f0c3a19fc2f08c3508661fb40028407095e261448b952c930b14cc29e952c92ff0e0c10b81b70946161c0e3865312fe3b144c281c5000a138c204858501de45dc06b801f020e2884a388ae712a6260c37381ff03f61fa434783ff28be46dc5e3966095cf128c76284e3081216140779177000a035c510841b0ca64f7a4c2c97f1d6a2b9c26b8383042e06dc251897f1d8a140429992330836161406a8985081a3b7a4c2c6532b124f7a4bfc217036e071c57384d7246610bc0e2897f0ae640724bfcae7085e071426b821712fe16121c1c383130a54fc0db49a191620d5c4374985842e071c7279449134206dca248383256a261410b84e3080e393c2d084090b0a45dc29d84a315de1a0c00280d70046091c00380251366187430781c7083645ec0fa820f1e3a4e34a0595371bde0bfca358759117551ae627956111223aec4134fd79fae065a727d2b5130a101c2048383042e071c3298e4f23e64fac3ef86e711da311c391874b117e2a8c45b4e4fa56a261400281b72892168420484e3042e161406b8023004a26cc003861d0c1e0e0c251865328ea51ac72787ed13f223b4ac3950ea8ef3c74aa34e4f836e4ad44c284092892168427182170b0a45dc727546b943a1a348bd82412001369e6d38e6c9657226c4508899111a2cac43a439980220e62a24d2b5130a10242718383042e06dc25194dca887212446788d110f605ec63f5387a2ee14ea95ac61d0c1e0e0c10b81b70946071c95a93871ce61f6ca8284e30fc25372a1ac7430ae23c329c3c1b70c1e0e0c251843309c650d43a2825b27d64e1aa1ad0db1992096c9c3875b11fe1dac44352b58c3a183c1c18217036e128c32992b50d0639cca8284e3186a1614077801f2b124f329f2ce6f28694f36a3093eca76f22ec475946b10fd4e5682f825b15c14ad630e860f0706085c0db84a3256a26cc2d0836d0bc21fb4a3e950508661324ac484e3080e16ac2c284c3133d4ad610b81b70946071c95a801f019a03ec19f874304ce09a48c28584a56b0e0c0db84a322f943be48588c51202246c2a58a9695cf06dc2519505042e10cc27194dc8707085c0db84a30b0e071c20d865309ae167428392330b360e0c87787db0fbe1dfc3f286e7256a3b14949939515ce0014204858501ae00940118711130607fc0fe8295296e452446a890112c223e28a4d439293622b48a4886aa72b0e0c10b81b709464ad4762929321de071c3ef86e70b3648cc28384d70ca6439ca5b841b1d6a42042c28c3b186a4e5ca188c5f0c02233455188f29897111c625538b82c60a42877c383042e06dc25192b51d8a4a4c2cd859d09ae106c32990ef038a0014204840d0b0a035c012917b271543be1c18217036e128c95a8ec52526166c0e3841b0ca64e2c91990ef03c6260a95ac1b72466135c10b81c7085e071480e897f81aa25fa8d0c5ab08b2130c01450e7aa66096c0fe96dc87071a1487381b70b36140410b84a30b0e071c329860f085e59a40e2838327d6505ca2995a10b3648cc0f195890ae6376497150e7a1ce1a12877d2331b3a1d042fd94911e19439ea3a81b70b3648cc26b8217038e183c30e842f038a0e0c6ce96b3292240726cecd9d2b1140762c291991e1a09a48c24d9d8ae64ad2639c67d087530c646588671d7620c22b4c1ff0d610aa6a30901c842f0aa461885c70b86171410b81b70ada15ac2b485b10946071c329843b0c1e19f434195a7005245ec63989b315de2654a3c8d9d17b6532475c94d29b3b51846ce901d92062164484948b11153676a3c95fa98e719f4639947717b65452639d3ab11e20984b6442a9836e166c91985070b3a140410b8c310b8e17142b6856b0ad216c425181c70836194c9e68ec5086a)) (q (ReplayFast.packedGroup 6 0x234a5fec92111fe1bc41948d8692430ca41c1865329ba2484abb94f10e8e135c34681671efe016c030883b17fa0ba445989eb0b32574424d84772066189aabbd4dd124251d43298771124614f4a859565a6ce17bc2f892faaac7059c2f68efd0c4d556603f8008a80f501c4684e5584b2189c14885ef0be2395274fd50b1d3e4ad2490c3292cae248277dc61b1df5430630d86cf1e5627b469bc05d052925062f3862c926b135c49a4921a9ba0ca4a14838328ea194c3468167128217b46f386271e5643bcab281671bce17b431386cf0ee21dcc49090c105860b4477e87432ab2584c69b8e5caab31f0c6568d378b6234dcac94941a8ea250473e87711856248649085511049250644c889b154a22443b889410aa2223c99d8826a7c33e749f0818d2ab15376ab194dd28a60e0ca3a86530ee2248c29e85ed09ba1d1413182650012393c6918d671e5555964a0888eaac7514ca3a86532ac55376a3a865328a64cf4a3a83292852194ca2995630ee253741d0c53d0742362264bd5132466325aab1c7730597219c165887eaac346844a255478bda2f6aaa1c4e517e143be26b90eea9e726a45f88008a1df018c87754c7819615fa9f0c13d1f390c861a8824f06414cf64918770a3430b841758822824304843fe4d37922215fa490c9210a964cf21c1c61907050ca632988110c1a186c19486cf1e5653cc8d080cd2a4a436c13094f30d6a531c9f0890d121634dc43753e1a8ea53cca2993e12d75549692d92fca7c3514cabb80cd0d6a1e3c66c93e0a98f514c2ce94c7121a469c48554c7922e531aa79c0cd04b6417c8fb93e186861a84a9251a190220ca479586d10d9e514c06686b523422434485886f234e4f8492d94f2a7c3243469bcd3711614686066865327c2496c8d094f3a9e6549435084811bb23d9ca96c3a90051549672685830e86138c1a1951583d60022a79d29b0b021d0c3508342a343514ca3a865321821dc275fc7c70f861bc4a7b43299022186c30683291d7e436c2d593ab28ea1a34adb92910936129c25091a0a85b5adc00451a1a9ba50b275fc3291022186c30c860d0d1a32dc75f86e10936129c25088f10b5650b42d893ab28ea5b5a75fc25b003a006495e8367040254cc1839097176a019a4bbce7d12ed311e1b0846584020cf2194c32927562044306868d08ca436c1d3952d2b6e1b8424d84a70942550c13091a10afa5adc4d44465988e119448dc5b128ea3afc4864465a8a651d4329846510e2332c4444465a8a651d448d8464988f1a342d588110c36311c370849b094e1284a16ce4d0b0215f406984e309ba1164261942c988f0ca4a2988110d6a0d841008c47120a242c9d58b1b0b0e53cc47f85e50dd20cf43a1857d08da1a4a623c32906c220441009097040e006434694532756186435a8c4709ae5454a6188eeaa2b143c2848065061a02bc3f48402988f514ca3a8c4686534eac408860d0652545486d95b72a5a1b8400d849b094e12841c495252342550e2d893c4a34309842c0857d01a6138c19c95ff234154b6100820d2a4954563299514aa4b4eaca3a826121b60cf4adb951b87165112a8ad45327564f844858905134233b29f0d45327c10ca6a2994750ca60ca297ec26125f9544e9198b10aa1f121c7265503aa0626daa7fd2412905367619b847d0b0920460db881129fe17b4313948b1b3a26cc40a836f003e11ecb3b4d9d8bda0824ab88d9d10290f261e487b6a9ff2044a7f93a9121a51d42cd8bf3118d53fe40894751cfa53fc3a0950f120a40d406a93a913663c341c58c1caa1f2044a3a86532752166c72789c7117553fe40881b70c4e1a340b289b3275153ce1c5941aa12f09a484b4fc5950a05a44d94811836e20442f694f31f89522e2718d229f8b3f14a4554f38bda099c83181eb172a11ec24086ad02be007c38a80cd28461a2aa45c9a91a46522c00454e193522a827e2cfc529c2508ca8d54e19f8a45ec24185750ad611ecb5e96c4a91709a406a94db136e1614ab8942308f6120400f948b0051348e24184190d5612fc8bd4b95a0c607ac0a384810d5a089c38a48119022243cac09475121a119648489030dd21794a7386530c5a1c64232877090234eaca3a8811172a537439f825b1cfa348a5cac811036e2e5431354c38b0e1e92877d2330a1d306612d80d5183226da408d3ab28ea2044a6e87410e7e39f49d594751a4740d469194da902339f49d594752986348c40850c1a466393a48dd3ab29b9204634681b70ca6246c860862702ca06f447682610e8653842bf8585246612643f4801f01f60fec40890eea9c3098419894752c3a5842a51c4e30afe15f40668477003d246e34694a302b654aa408c91b102153762d88eb8a9b703544db8f0d067e161491980fb093216baa64c5ef0011530e2d894752c19528e0db8626a93f05d44c6549b86c23374b4a41c59a6607140b5535786064d5aa45c11501f200faa3ec743068951ee80785aea8d702142b0519fa33e05aaa2fd1470a7551263b887790e8e215c175883aa8770ee401451158a12445428753df84b6135c00180d5136e016c60c8599278305a4a9952b5a5de40d2921cf0d2465490623e8008a2fb11f4014506da842400672787709fd700748be4e4f8a9622ea61dc90b11622e9c4374c198b0a126482f897f975a0d0c11081ee895f) (ReplayFast.packedGroup 6 0x9740cd8225043e0fec3d7820eac8b0dd4146829504ba0dd43de86d312e21b5468580572c3f3a2cae84d0b819a342c91d561d86020dd42cd89b30b4252d60b194b4ac271ef4a4e805d12e147468e8904283af075c34256119a8239723aec4d701aa09a43ae560da40a48caaffd2bd24654ca64f683f88303060499447fd83d6051a1aac3550ff957ee459964d113d57be07880f3051d575677788d4ab6f4d843bd55b382da04ec09b9290ab43099c1a14df7823237daac2c221067d56060db84a8aaff34e47c14b5b8afa2d6c2c0557783b60cf2ab1d3611f05548e0a489f6aa33000c03354f18602058c0e454e796da5a8aa6ec9b30ad615b4a6dc36d03c656243a08342a95b0bd4a16d0fb0e1a0022a0dc895049e219aa03cc2711f943ee13190faa80b496c6785383830e00a29bfc65310214df635a8fbc8ebb01543ae52d389ae142295ec36702c6096c14650ff8a96228a800c65320011dce0a490fe8ee3001c2fc92d287431dc43b983a105954a762fc84831a814a6e23d9062a35309a4a6d91a900514a4691d847b0d6148ee12d937d003d47ee06991039e1a544a843c4dd01aa09a4a6d8a3b068a3eee2e38f1f83d200a277ac5fb04ce32d274fd06319a611ec92d4e7184d2536a72ed233253939067dc885c9b9733c4401937e9b0f3c743de4cf1867e0cf40668cf09a8f1e6c77a4d438bf2350a678c1e3003d332e4d9929a998307f48814bfda5da0aea579c01d2579265e948939d195d246e17382e9104120063298cc083af075c478477b80b63e0a1f9c91b17f9075e0eb838328ea1dec1f985ed0d9a189c40088ff113a1bc44cb815b02ca47644d9847b27fa351a4cbc89d0d9a17b44cb8ccb189e21bc69987590d62230c23d859b27f9265e6a3889c90030e0c0eb83f30d9a17b4313948b0ef651d4329899702ce056c0b281c1037e47644d9847b102a4ff400f80f701e603b45798f832b0e361c678879b0012200403f80b69b0f1fcc7dd8e5c99e31f0c2d8908695e711ec00f80f713660024272850f2d5d265e1c181d707e61b342f686270ef651d4329899715e6332e1ba8bfd82d226cc40a4af38d9a17b469986b108f64ff42cd8e40932f1b345fe82091366265a53ccf1f0c59246e10486cd0bda058478e847b23b10fce47683f303ae246c53c825905da0dd4146861b02d226cc3de4a7987e6246c12c81d70706194c53c860d146a1b5c30d86d9199243bc82d82c305e2150c3bc4a799236075c5fe8f1d0b3e265e3f687b692ef223c5f488a292370fcc3bd947903ae51d4346899715e60e0c32989771d720e2c2d88a79146a1ebc1d0891b0ee10e861d0941694f32bcc1c18a790f7a0de41bb91fb199606c4930862700121cfc84d909499973fa48bb857f0e86323a53ccaf30b3e26cc3d981650482189c10785f1212a40d40fa80271685265e0eb865328ea265c3b895870fda4d6a4cbc7ed26b6393a490d23b10b9246eac384d70a1e03ac58843f39cfa1dec6c3877b03ae0e0ca3a891b07e6059c4cb8a350dae16844909593060203ac82d87432cb215fa4cbc1670c4e1d044cb830114f1265e73e899697fb1fb42f043f392361dec0eb838328ea194c1f98a350c361b641be90ef194e1dcc3a58bfd111d329e1618d371b952ff673e8b2b985621fa490ce7d12410fce73e947507e61ef41ba892087e751d42cf89b31e3a05a42f086270fda1cfc3a085ef0be227bc146800907e600bc10781f5004e121cb2c8584923739f43bd947903ae0e0c329891b146a1b642d08b2b0e9a21744b3885a965751d46d185b12002135c28780eb2a25246e0eb877b1cfa0e0ca3a865312361ef44cb83791656561c3a684d70a1221ac42d940b0a7a155454b82d710452caeb2c8653165615fc58884dd1c9e329a595c3830ca645dc59584d70a12143c29e8d390aaa329a595c6531c9e329c26e945f0af9265ea3a8921995a2caa48dc59b1023393ca15477b83ae204451a86d70c3603341b785e10ef64184a028a488ef7075c4088a3506de168406686cd0c1a51d4329891b04c2436c1a1833f04420e2c1dd941b00523cdc3bd8797280d246ea3a88ed12361c843bd491b8ef61e5c4368ccb11091dee4bb8eb90b620e2c678857e86530e3c83441d787060ca40eb88a1121e56043ca891b0d1a1dec0b3825905de32bcab1834719da24223bdc1d72b02243448189210ef6235a490c32903ae5464439891b121e13742f688a107063ef435a948b2ae5246e0eb9581065224341c186532706246c49085ed295a059c18086272ac61b3c7958743205e564c24180f92ba124863299383121e22843ca89031212548ca7386e90bca1374a8c816706021a4c2368ced16360d1c2c395d10529246e0eb95812c89075e1c18bfd12363a7c0eb825905de558a0ebc9211d3e23fca3a838312160ca444e86f117fa246ca29886f29ba50b446994290f8a39c40eb899706a233a24cbc5ed0d6a1b1c36286270fea056c0b280e1132e4762a6ec2f51a8d50b65fe84dd1d3e246c2f68297124223fc378832928520e0ca3a87c50f860e2c2d8870d27c239a46a9942ca7c317b42418d23215240ce2c280ef1e553a7e5fe891b0bda2484485947506522274906886f04b223fc37894290f8a2fa41c588b105da3bec9f082b892372ff449088ff0de20ca4a3a8653120a246c98d8f2d1d3e))) (q (q (ReplayFast.packedGroup 6 0x1d6c329942a8387070c3464811957216120e1c1d707421a1c342838303865cbcbaa957d0ca6393c9348c9d0afe15f43e88ab909761c444c7821d2562156c40893f502ce4ad4b2096512dba4d1295ace4f2ead20463ad92db10214ac60eb857d228e15fca2f958b22ee158405580a901da072430d87bca4d30e8434386850706070cb9797550ca626cc2cf86d902ca189c3a085ef0ce2161455c926917f519c625d848683870e840eb86870d0a4ad40e19745256219c4bae4ca78f7a28d430d975a8ce315fc49186530fbe46ec55c86712c82305c3de861b194e1de2338c6530e8a18443388778aebb248c96b5759946a1ef4313820906fd4ac6ba283a1038615fc0eb86870d0a4ad4491857d0ca64ac4b95917d1cd227643a2860d0f7a400c01a8ff120d55d160eb81c3074215fc3438685256a0e0c32997452eb21f7abadc0eb05255d661c1865303ae55f449193f5222a156c0b3937723762ae4bab96412db64d12babd11726895d16958975515722fecb81c1671efd2fee3ad881083870e840eb86852afa0e0c4d986d903862fecb81837b02d2189c3a085ef0be24004149831b2e77014c004570383ae0e84343868507064ad40e18bfb0b36245c96bc6532695301e00385ef180d2fee4d986d90b4255f4958972b0fae00a412387b310025c0c7348bfa838726cc36c859b07061d6c32981650c4e1f5c3ef87b32b6a5c0c0e1900110214ad60eb957d199a4b5c95a857f0afa2ae4a2f973b22ee00d4a558ee3003603b481a84870f7a1d148a380070c36562c13580ab05294ad60eb92b50d195cee666972b011a0acc8be89d900114ad63eb87b30f5e167c4d98ccd2afa0e0c0b286272e8a56d43a085f12e764ad4b8194b1038606d429482bcaeab166cb735283ae56002417787430e7e05640c19282aea7245c5999412ae8b26cc3eb8ccd25ae1ebcba2575199421ef2a55c02529555cae1e187dea5af5bcc6664801804a001423e80d70b091a1e1d0972b0d0e1b342f681d70706189c1f9957d0eb6194c40084d725ad20061d0972b0d0e1b342f683830c4e0fcc69986b108f65d3c2cd958710015d3e40a857f2e9b0824ba5c0ed003d20061d0972b0d0e075cabe85ed0d9a0e0c31383f310015cae1d0875b0ca61a141c186cd0bda5cac31381671021244e3ad8912ae931f8c5b157479b0e11ec3555745ab6a0f1aba1c9b30f66058c657574189ca1d0c25d89a90b0205846dd573f8dd21ae45b2888cae7b12fc25d841900115cbe01280230e214e061068292a3eb22644488aa5113541b62c295d92c01347e3828d1e9eeb194ca094cc5897e47d25d4c75b19892d0e01a8b430b0a12642bf43a18d1a1d6c329906d17525cbc1d08711043a089c01191550d0a3dd449190cb278d3dd60eb83832dce1664919859d09ae1f6c3f793812e761d1460b8585228e121ca2f958b000a3dd2b9dc5ef213a121c8f953819c8a0bd4007812b2ce60fe21d0cba90eb6075c32984bf097647cc4919381175212fc0eb84bb23e6009434283830eb6194c26b96e70b0a16749198ab9182e0594286855f222e514c1d057398bda1d147349737a1525cd67f59032ae67135c81986d11bce5cc60fe8982ae5f1a141c1875b0ca61a34b95906cae5b1ad479586990f4a031c2c38580a067120c85490330ee15cae26b972b2466544c7c1857d08f62442b95c1651bcd2ea65d488eea0031d04308828c97532ea43a3875b20015c2e465959b11d15bfe2f696feac5f5774b178008a58317b401384812e521acc35581ed02861b3c00384c91a36332422c4ba983ae2ea49604c2d8bca30b28d6c59d24663cac6f381fd0d592ea60eb84d717525c2c66696f323592ea60eb87d717525c2aacbd5552b2d5ca62408d40ae4f4fbc3ef570b8e8e5c2a5d4c7ef03ae1a141c180252dce48cc2c380270e8e333434683e707c605946f3946f17525c0e6f386272e06083ab92c4811aa95c8e44b834b11552b1e4558ac711015c860858115017d5c7e1808159052955be180956eae3b0edc014571b84820fe2b8cc01b094e2d6ab8bcd671f06017c2af571587820024738c4e51ce15c4e49193d0ae23041c014570f82d248cc88a570d81da0e12b85c75b0ca64cf2b84c4990b095c1e41f817b10d5432e3ad865321950c863ca8320ae0b2c447c1811115715c0e2f881f4ae0317b4a1196ff8d5a3ffc31356fd84d2490ab08c4812c2152669da9498a48715b492156fb800a121ab7ccfeb18315bde45f9191116d5bd61e187d8ade71714b78c1150222517c2c246bd912a239c47586bd2ddf42bc45456ed877e5bae77a80089f5b559c7d656e9a9325b9e26b857f1572143a7e3c5f909063f1a9bfc75b26fd308e39f80d51846425a400c75b100143be00c90eeadcb09f46c656db860e5b6c05e56dd860e0304b6dc1c105295b562e287d6ada70edc2e587dc9a87138c6a156d181020022b64c7d324721612b62c59b09ae1eec3db836b1e3a129424d96bdaba23e0ab5dc9710b425ade4da87baad6734e428556af8a9e22eab4dc1e3212d5a562cf89af0f7159fe4d987af04820feab3bc59f0f6d59ce1048205039159c623d89ae98af315c7d5967098af218462b8862acc325c43de565d915a0b744355657915a2fa444c564d8daa203c11d91fd0d6212ec38a564986020dd42cf89b302c60904a7893fb051a) (ReplayFast.packedGroup 6 0x8940cd55918de2243a800c6f111f5312e0129604969f129c3724aa99fae2aa416049eb8386312c26b8b4f07064004ac89001169e0e0c4f58c4b038648cc0b48de72cea1dfc1829780aceb312c9198b4f0706070c0b48de728de1664800975f09ae1754877868313d65e14bc4805b001217bc400862708b61ad4702846d185a5de2b2acaa3288540060e18c4b169e0e0c877868313d659d480083052ca940065a78c4b070643bc0e1967513d61a0cbbd946109ae1754800877b0a123e0c2bf97050efa156466380090bde1d1414083fd178e386a800c1c31896135c5a785d5070643bcbaf967528de166491981692f0a016c28187890fd627b400490011002189c22d86b51c0a11b461688ea8bab17c42ea578582d24d3c9028626aceb0e0c795976c969f312c26b81c30d120c24b3a9785169e564628497050efa1f6a5a7cc4b13d61a24b3a81c306125e14bc3943128de258c32985872b222d3c9e3559191022334ac888f4af1709746be8745028259cabc4cc2913da140c14a578589ae5e12bc3c1c309ae3644184896321de4e2cbc18008aceb070c34489eb1896194ca3096752ebe317c9f197871cfa2a8caea578791ae5dec551567583860c2426b96752f0b3ad4aa081b70afa10ac3728507240959d60e1975f0612135c87797832cea4e2e3bd825f00b64e2c91957839a86200422d57818fb61f5ca559154aeff585447d577b9cfa1ba4484574587f21faa4f5cc4b09ae070c179825913d60e0c34190ef1de22bcc919801f20961dec284877d0ab25d141c2828d02c241ac00484772c315d1626b825905e62bcc91985090ab21dec82590ef003e5dec0b0862709365d12bbdc25905e641ac79080929de318443068e5493d709640e182f31896135c4f589630e8a5dec36d8b6d036e43bcbbe85fd028204ec4ff8ef129960f140308092aefb09643a28801082e46cc8f88a3eaef7096426b8d911b1a5504afd877d0a1a5b0e02d8008abf71f6c3eb915f0e0a4c7a790c25900460ec40cb8ef093d73c8436d81b70ca61a24afd89eb278d57eeafd89eb8aa6412c530859924661fac0b189eaabf7317c9c693e32d863bbc46b86e915453c8612c82f309ae3644bab8d8d2a8200243bd805b2466058ca654c4b8386207c7908c4b113e57ecbbd93c6aed703bc60b55fb8d06215cbb188b32ed634fc4444c4b9e42207cafd8c4b2eee5dee0e196010efa4d12bbbc1c30d06194cbbb87e52e815dde0e186530d064e5c3eb86e7119658d443f817b2eeb3cb44294c4b903e17b462584dd2ee75cdc5fb4c4b9e42207cafd97730dce070c34193970ca65d8c13a88911086312c43a577383861f5c3bf85ed07061f7c960970108b63bec6a1874317ed57ee79081c3103e1a0c32982f32ec257ecba0c8eb0d725d92afdc259070617b477d8bdb1caa547e27284e32e813c860e1881f0d06194c7909777121e547c7909777120e179448786f1299e070c40f86832ee60e0c32982f304b22f94b79913f0c2205a4835808d001218b421e97752bf55dde79081c3103e1a0c329977727995de6b3e889aaeef23c432981c3103e1a0c79082f32ee639f43b1825917ca44fc835808d00125bcc0b4861107065ddc3918751111e2fa4451862d087a5dd2bbbc6530386207c3418f2105e65dcc12c8be5227e41ac04680092de605a4308838311d61ae46748c43068e161c147806701d616048a397652eeb096417984dd0a6610643be847d08ee4bb400f89ed2bde0ff2bb9cf212e155dc689f906aa93f527c4ff4f21903e0e0c79093e18bda13749f0576f84ba44fa790c81f03860e0cbb6861b1e561b3cbb586832ede39bc46b888b1c360c144f68f21052a017441e576f83860e0cbb688950de25daca308be90bda0e0cbb793e1a7c23644a79576f8e863bec18288a8aedb17b4313948b02c253cabb5c5ed07060bcc12c8bdb1df6139427186272e830584004481f903e23bab79c2f32e81207e40f89632ece239a4b1c4dd038658043be87db268a1f5cb79915d12c55da6aef8d4aaecf3bbc47855c7a3222242a9ad5351141207e40f88eea6f3096417991b3147e3bc4ae381350106449a40fc8e726f2317c329881f0ed22574551881eaecb2134454895d16c94de69bc81c3112a23c4473939b2ec65bba40fc81f116d5d8e3f287db0fae0ed41db8804addf1afcb7757618fca2b927cac061061615647ca49cb873a272abafc5532c01304e1278c128ee7109c4fb877309e1548ea91828caebb04d4004575b84b24bb4ae3560189ba580429a575785e6364412c8eb10e8a41ac2fc95deae8b382c4f585990b02586406b8111147d5d065f29126ada71c3c47a4c81914632044475677800a0242ae2d5c5111d5806299914723e1540646086fb118d529e44f8857294e22ca640c8791902211aa15c4d70b3632729a2c7d7268a1f6a9fac6d72ced4e46b9796d29023204428641c3838623b29a2ccc522a947c62be91f10b094ad647f93eb272149a6a80890a8adf26cc2b786d52bb1329e8548687ac0215fa1d0c0790539070e1d086870d0a0e0c0e1873f194e5cbc4d49283136649a4ba081612c461c42941c6d902be189a653c1c30742075c3438685070649a4346873f0fae4ac43ef84e509c61d0cabe928302ce52ac31386d70f62329c63052b193661ebc0b48626a4d3070c26b84dd122e)) (q (ReplayFast.packedGroup 6 0xe0c4be86e70ca626cc3da82090c4e176c4748aa391961da455188caac932a8c4484ecb8c16070c5b1897d0dce194c4b188e912c2239a53ccecb02fa29e2592c8cb164a20c2ae3c7e112fa1edc34c8580a0db41b439f86b0aa4f233443188491efa2342a5ac8690d6e21b2a21c869107e32c442f4ea58e0a46ca5b7cb6f0f11395600284e50ce216125b1c60b03862d8ca8b86830706194c72a84dd2c021e0c3be85e1193a26cc3da82091bce413c31387410bde0024a0c94611d495066046906a9cab545c341938d1caa483c45f886b0eb25062907d4d3112a44fe627920f071e22a272ad38d2a2e1a0c1c1865318da3954a3c82a9227e53dca22513f9cfa4e3447585e52ca93956366976c994b17849fa8f1c98db1a0c1c182f318b21394271800904b2058489f92c71caa2f1e02e8a3496c7510c652860b03862d8c63697892c02161c29e87830efa155c0078bc71366167c5778a1d0482082cb3f81c92017100caae810b14c931b60e18b632886518465297892c02161c29e855718da402c63cd41918f231b2a2dc87310b23e3c41e4b63a886182c0e1865311d2239c5b1945aa887070c3448ca50c16510c26e8be52c0214f43be8c9d0b0e51445e3c8e729322f1c474549990e6231c41e84272a4d2f1e3b186f1178d51de5f488a8a8a326cc2d0859f05fa2bbc50e82412cfe100c1d8812aa887239c474865311e24646378896096c74e343f38b632ef646424b0c961119546468c888caa833313c44c4d5990b23df44844c79a016313c6ac888f1086209c2138f8f0e7631e2636c89710d223ec6368048a7c739bc5f3500b8eae1d544304ca58c16070c3298ca50d125144474947729324f8a652c1c30c16402ca2188ad1132240c3cd838f0d1250646529426a7c7516c9f1549986122bbc3f38a812c3a59244d98aad01624812a3bd1cd11ce516ea3088f10de2571c3788caca8a3070c184860b2f1258042cf85a11366155c78e94b4a887070c344860b0ca6402ca0c94512ef64e349f188f1125e510aa28c6892832239c30581c323a25d0c9c683090ca6516ca288894a8b71774700825911ae39bc46384470a32548c0378f1d06fa28fc23d92c0a8a34e3480586f117d2510e37891911149506612c81c30c161374b008cc90efa474464e8b6d0b3e16844d9816328ed4b06a088b5aa1ab2bbc3f383051cae0dd454089b3252a27ae105920513d60a3280dc895271a406c86a8be910b1435686a8be911f543565f490d4a1a71adc86950d5958a242280dd38d116a42ac457500d9cfa2fa2805c25905e62bbc3f38a81094e416c10589b298ef239c478884d21aa21fa62cc68305e63bc45ed49eb8062019a365c1591911182e47488ef13d6406c63781c30c160e0c8058c5912c61a0c32986cb28de502c63b9779201a1ae4374945a98ef070c26b89630ca61f943ed87d70716455425d858501862a3c4488875088e5e32365c1c30c1631644b1901b13d631bc1c1900b09ae1a0c2f68745258250643be85590fb60e2c3658c76a833135c284850d246600c46f3815f04d51b2e3659704a583405c3f287db0fae1c14960501b91de070c305838320163164bb0868313d6194c672946f201a210cb9f889aa01b194c4b1901b201a4406bba8848a01b1d4c0e184d712c644041c5900d0fb544067119550a01b1df4806501ba0364402672c4d719c94dbe9cb9442a583217441f885b235e34fc42f516f9092229486488d0a20320fc43690c910bd402e0e1860b18b2258c341865320164e5c88088d5088e556cbb1916ea203070c3058c5912c6402c3419777112a070cbb18274a01723bc44a81c30c161a0c62c97610ca65d040e189eb0c161a0c62c896328da1e541c195fb22021dfc80587070fa21c146f7802908b65ce40448d432046002409a972d209d44060e1868305fe402c38387d10e0a53b46f7500b8fbe4b048d94c5983863164baf89eb0386182c34188f10ec653426acc85d1f6a21ca62cc1c30c161a0c1c189eb0ca6316426b941926de33962f697332ae531664f581c30c161a0c5ded46d103f4e34629460b8386207cbaf86530c1623e446a8769232227ac3058871177a22240e194b7103e402c44f824f18b222cc162834909ae1b9c3eb87df0efa51449da8ce50a193166bb193c6977b182c46a876911f2194c8c8860b103e402c37386e90fbe241c1e183c528a200a42cc89730902132422c84c28c17070c40f900b13d652dc3058869177a50e46ac85870efa2c4462c96e89ab3225c26b94391f7a161c35a81b70a112ef644b8d59038520468f882be8c17070c40f900b13d652dc35f8811272e182c448910110c5182e329949910ea2174223978d111a182c1ab87df28a2161c5de5451a8a25ba2bc6d7632416226aa9acd631061526635f8fad1ab31f943ed83b71ab25ba2408c6bf0386207c80589eb296e5d844088fad11212046bb086530ed25e348c884d70dce1ba43eb87df11361df41e183c5005252642408810a01b14242c3966ca017403447c890f20162352806c9eb201a54d4bc788fb20025852bc7c6bf1dde3ef4439500d91ce070c40f868905fa54d44f594b72f1a54d4a5b900d1ab3161c6ac500d89ae2c44b748e290762031c068810f1d6a0aec284877d20195e3635f8facaf1313742bf857d228e5472bc3c2c71aa159d662188eeac0b) (q (ReplayFast.packedGroup 6 0x3fc0e188e70f0a2c7629e9499112a39f407f8b1c94f351849cc88951176369c46584cd284e13bc41e804d10e50e868ce88e881ff01f40e187e10f0e03fc8e8830505e65e0207fc07d0fc203fc0e18df90f0a2ef42ae40ff80fa070c3f08bbd0f0e0b0c4be87db04520e2c37393cd239a0f1c07f81112b8e167c2d089b312e625544b8834703fe41b43518f1b07420c4c4548b7910990e86637939714f2232c42e83a110e929e66379397119621fc1d088231e66217a1d0d153074220d441488330bba195453c53cd80fa070c3f08785177a1e1c7a59780a73b23d45be88529903320445f52a9914a20a442f8d6310ed33b673e8b1da8c232b203ecced163a0be403e8e6728c20c3c18294d09ccf1f945de4b1d99da01f47338b1d00fa2ef49548ced06120bcc9e688e8a55333b4179807d09ba4f84b774bbd8fae4d143ed915d0e0e5bc258ecced00fa2c745de8e678f02580258ed46d118a2c744384bbd9cce01f4b7781c30f0a155c26e973f1779399e03e96ef268a57ecbda4bbd9cce5e5cb9c888f177a228a733d2a9118d33b603e84dd2dde070c3c587870aae003c733905d273a5e3cb9b8ced1202533c483865f2d120964bdf949f2de65064294800902d240d4be18cd58c42335420c5689af365a22676c8e9273a363cb77807d03861e1cbc797371cce41743c58557001e5edc45d88eb04b25efc3a896f3283205a481a8b1b19da161c1a3828f2eee019c2c0801b2a0a1b84310573780fa5bbc9ce8e6709ba551c9f0d7372f122bfc9f057c3aa0a10b44f6801f051e03ac07c8580af7f059c65783ef03a55ede3c58557001e5e6c9e6c65f27995e6e82e816703a6073c11f819aaf1f4e74bc757738fd61e1aaccc39520d14e76733807d2dde070c3c585570f0e13743f297732739399e03e96ef038651b47338fcb2f3623c473e97b71202533ca1e89070cbe56643c58557001e13745cf8c7f087a05d4977853b039e07448f8808f02b608fc8be8008af6f070c7338fcb2f3651b46c78867112a23ac1a88cecaf3701f4b7781c309ba5cfe2f697370e8a279c09c800909ba00ec01b8a3b1ec15ce6a3688952f6e20c2954c8b510e6243c450973f1079399e45d946d00fa070c3c585571cce227c459887104ee20ea733d2a92e72399c44a5739adde01f426e9738a55301f40e188bb28da1e2c2ab978918de161c954979b10cd5ed626e81c30bda5cdc3a289e7027209ac01d80371476115c5094bbd871e41a446048098936188203ec1c32dde01f45de830520ba2024b8585ed2a8e3a544c957a982ce32ba82ec16120b95e867e588f0ae1b128c3104bbd91de232c433807d03865bbc4048a0f0fca2ef444a88e90386566c2f68e95164e161c85491cf93ce056c004480991de225447491cf1b1e4e5c478880910fd473e03e81c31d971f94765511f8f0e3d2e188855c9d77233c424866126dd2daea828e98959f0b247a545e7ae660b3c411407d80fa23ba13bc3492f41040e39f84e313cd01f64748895038601f408187eb2f462d4413a4103adde070c88f807d05e609643c5855d2f861cfc2f697b1239e2ae4aba828f02d25c3203ec89503865bbc88f829711761d4470087952ace232ca0d88670ed2111c32f8b9f11d617b456797b50b0e42a44f38149088e13343b4873d04ee2dac28c85e70bd2011c081807c959f3aec5678fbca23f225488f93972dde070cbd4830b119609d4223865f02ce2e7c47585ed2f7d5ea688f81c30aba285c13a511f912a22ecb7781c32f5217b4454886710fe0b14bda85872152447abdac7952f695ea6ab397a8af872f6c27284e300125f060b089e6af7f485478489e70e861b4481957bdaa0a5eeeb0b8fff0d61447e88f89e6af730c4c3c351cfa39e15fabdbd41b2ace22a476488669ccf559ca368e66af6b1d44b3657b3a9561f7a9cec5d503865ec4bda939d0e82097c60b801b003203bc37097b30af95ed62bf85851fd612642d792070dc203e4147874104be5ece8c28620af630094b9787df022255142bf85851fd6126437084872f5f17bc31057ad81ea046abd5c10b025d5ea63a88e66af4f1d1409c8622af4b3ccc41857738bda5dca603c57f0b0a12642438e55180d5e8e1798786af43093c7644a0d85be2832799c38d1e655cce16282c910513cce1298f32addf23bcb779733060a0c3c474979f91ce1afc4338b8d10995e7645e88611aa2211ab99d78d2dde1f94b9956efadde23ba58ec8b3113e2c7441d831305fe556a58ec349049e0b0c58e54bd859e0e3412994bcaddf239c9cd96ef1129473e2c28feb0932481c8e785aeaf372234bcccf91104d5e5e44c88bf115a21acb9f8834af2b22a4bc9c96510cd5e465e6885cade31374b788028af1f1facb99578d91de5d9e473976711d15d3632c8b14a73b5ddc1478291273a5d32bbcc25909ca138c811975d19115dde01780eb00cd5d061798259051e03e4033800525de0234386845713fe089401283ccae7f093c7c8519d91ce23c442688eb233a21fab99c1c30f0d5cb647d8b7d10b12c9645d8b2510cd3b2e3c3831116c715743c2460b8cce213a0e1c1c30c162d8c26b85670b361df42858b110a1203ac0db89712d0d2d8e30581c316c63b2cb9687e127ea17843ed897d193a1edc27186cd146a19c48aa80ed27cd5cb60e18ecb16c6258c30587e10bc2) (ReplayFast.packedGroup 6 0x46a606a91a8a4ef17dc93b54b18eca29eaa4fc2ed2f7d51463f3945098b3305462c53c58f824f1271ec75b2d9936d63a98e3c95af1d6c56b4c839b6a320a1f0cdb507c111a629f8468a48b491406e549b85be2e0a37bc7650ded506613294189de317ac778549985da5d6aa43d0492cfd51de3b49634a8931d6ca24524d8f224932a39c4bb2d2151a61d4951092ff096c4bf545b84ce526aa2bc10f28d10c663ad83189c931d6c7245455ab864b1a987c9a929612b363ad8acca20f17dc883525183d64942952c023261d1ed63da92a4a44b007491252038032480a82cc74920b13c2e12d8f0a97e71d6c5f94ec98eb23b228d6c5ed23594ac69588ca4a1cf007487354298a0e5a1aa13c5f529d14c8e08c9322a81f1cfcad153b18eb64f7297bc267276141f600392f68aa3154483e534189aa4d028cdc7512335479e00391e6a3e717148f950858ece4212693c75b1a4d2af63ad8abc9c672a6471953f78e0e5bb29f0c24129e14f36315977a92e725cc85453c98f2a503a9dcc1192b5d4d9612e93c89e2b083478a4a9d8eb62a725a4c5f716914d0e17a9364a5e7144c9a1521b894e486a8e1c5f12385477e26b91dea46b1d9c91a41018ece0402839c25920e52b063ad8ac09ffb0fa47fe52d383263982591c75b16451dde3ad8776938f1d6c4e3493b8eb624ea6d3c31f1b4d179e1e985e6a50717c494152c78b364b4a495c26d1255483e39f9622a3930bb4a43519d897a515a8c8c25d258d454e01391c8a0cf141c833513f86625902872c7c1285143560839650a19f1f049dc50278a5a409a803c409200d412610690489cf31b3473c50aba1f6060c1e192de81ff1bcc4ac40d7a05e0a3a03ec89511d201f406b91cd01fe1d8c3789476a0371bc43b190e499db17b43668c318c425ef431143298bda1b341f9862281ff03fc47840d781ae0ca42ab9600865303fc194807d0fce2c7473e938d2cae01f419480ff0fce2c7473e938d2aa22fa4a2a4b1d91ae240c7968908903b240c154866110b1035e40e807d06521f9c07f947901ae13742bf857d08da517c8bb80ed0f7a1ad458e94731cfa23a43e28c2d25e52c764818c2d1211035e194807d0fce035c07f938d28f2509c85592f281af2c7407f80d7103a01f419487e703862d2c17982592ef241743a2857f0bde5ddc00494cb006a059c8354bbdaeee15fa06bc81d01ae2ef426e857f0afa5ddcbc482f304b23ac4a658cc902b2105c2fe4bbd81ae207458e82f304b25de42bf857d0e8a5ddc20b85fd02760a4258ec07d065203fc9c687e720162c725b9d63b11052c7646b88a1107a22d4799888a81af207403e83290fce2c7426e857f0afa2e3c4bb801922ee035c29d8025219d2c7607f807d06521f9c5a58e7d112a4e34a3b8b4a92ef24843de80ed06fd248624d86de903b01f419487e701fe070c490881d06162c74559897711292c7618587b313665d0c12c878b051a0a3c0ae8af9814e41aa4bbc97711e12076490832900fa1ebc4d9859f038620740b48b72903b2484194807d0f661f9c07f881d2e8229e644a8ced11e120763d985a10fce207453c889512ef39f44bb4a7985e60964bbc8745051e2db40334977a71a32b240ecc5f0fce23ec46b88c7120622844848e6f2ef620744459743203520763aa881c92430ca403e87af1366167c3f380ff038629e457c892117ca30c49c6940b29a625dc907889892ef4e34627913f0eb222fa490caf9065201f43d789b30fce03fc0e18b1d029205944788e7d124222644468827108608e433081a8924351cc4bb8c4f0eb224825a5c8c7114221cc3ac8b4a95f329e42c380ff03864f4c5de8be505fe4e343c5853d11e2435457c84cd1e95420e32a919095f3233c57c919111993d2e2758c2f884e239a5dec58701fe2ef461794932c024e325dec0ff00fa0ca43f388e714f2161c0e182fd0f1614f4a4c88951cfa51cca3b4b4b907a21cc13b88b494f301f44d983290f5e167c3f380ff0386518453c8b4b177a30c60b28b738c4618a42f7843296975184a498313156651e45a58ced1132223c44b889110ba2dcc43a4b4ba7a6317c637946128f2235c5a588c694f303fca30832900fa1ebc4d987e7038629e458e8165177b534c5de889910ea210c44d865f1c712ef6a30908329a52c768a9862294f301f42c383290fce03fca3c93d314f2580407f807d06521f9c58e88e6865303fc03e81c3177a283cbd18df90f0e1e1417e8c310f6e32743dd874309ca13741068c8d06fe4e3407694d318c2009401383cd01260b0419481751132210c44d8c818cc22cda618c5870b3e16844d9919d185d0ca69c68c4f11761d64435885f065221b2617c53d11ce524ca0f9498977b03fca30947900fa070c5de8c9d0e7e13743c38c2f2a2e32944d48c310626502ca6993f70eb23202618c31502b622ec312841b186130be03e81c3193a1e143c387b70f76083426e86df1e9630bc6464bbd80fa070c2cf85a113662ef48cec5e1146a082478d91538c5217bc57f4bbd81fe070c5de8abb28c25ee4a4950d5917e540445e86592ded2ef603e80ff03862ef45a890d518f1402e73e8cad112931e6474889528c25dec65688fb0caa0aa25dec58701fe518403e81c327a62ef480587850a7a31e2836d45b11f5402e4d98aef040e082c2cf8a1d061e59fc80581ca977b))))) (q (q (q (ReplayFast.packedGroup 6 0x496c67883ab075200a424094670b625f762be8585019a16babedc0792a2e23babecc483178a36543554e9f8bda0e9c13082f9216e3a5415c800919ba3a7c1b18f2a80f301e446553bf82ce4efabebc8f31156213c47a82b18cc20ac2be9c3bd21f531b632a952280f301e463697c5af8a239abe6c7a511dd5f1647497c511d53cf679e88e882bb000c2d089b302ba2b82be5c28b06855dee45188bd118e23048698846aecb1d5447356c99152239c47590d3109931de63b88e89da73b4c47d569b9cfa1f2a9cac0d50e7e308c9ca8584ab5b1f0c3c788eea52f0eec0448a3e80f331b43b78f2900f24a5cad6977aab675ed401455ad8fc2474294bcc6d0ede3ca403c92970e7e17e42fd8d0b2f1952ce660816d0412425a685c36b1a165a6c0044d0b93662a143698d0aa52f1dbc794807918da4a5cbc681eb0006096c1b58cd126ca0d0c066897115c255c4ad952978ede3ca494b8078a72b11ec82f493f8dca2d3c49f4d2389c6120c5d78d232c2e52cc8b5529784b61d1485b92969f0f172cb8a4c6d98da1dbc794807912c25b247c393952f9656b432986832eca5f349e355ad8be217bc39f876f1e5201e44b090352fa60c2cad6801d1fd639344db84b9090d5f4e9a7878b00a61572be5c76f1e5201e463696c912c2059c47488a912ba23bc42697cd1f614e567c3876f1e5201e463696c912c2096c7e2874509ca26a40b093950ca62574a3bd3f328ed4de600d9378aa5f2d9442653958c461894252939526f300643704f878ede3ca403c8c6d2d92096c17983bd225a28fc9bc85ef0be240d4aef80d521ce3e1c1a2537980f21dbc7948c6d05e644b40ba825b1f8a30d474a952f09c64de482e85c90ca64ab43739477a8ee23a2b64c9610a7d58ae2f6825b02c21ff2ad6c25b183203546d8897f050e00fa636cc6d11e239f447488eb0bca58aa636c0790ede3ca412d8c6d29c148ee1858cba9c4f17b4367847b2c2e45ec5d794b308e2161406a8e269f8b1a0c18492149977096c82f9061051e05a402e801e98db17b412d816103d62e5436886cf2475258612d8ca506d65f244a0896118da1ebc2cf85a113663f14570906109ca035484b877f1492076cad6862898db0dac5428a350dae1b64066923b14923c2c0f283cf02320094630496192820dac12d82f318da41741468fc5146a033478549418bda1b347e288198c4e06dc31145bf8ae60d0203cc8cb11d225843b78f2900f216fc43386f111e223bc49897cd229d16febe486e70bfe1ba437893cd2c6a17b435586ad2a0a078c0f589ba8a7f17b423489430b921c14b9484810fae277c35989a92d9111a671b8fc32f95110e78681ee86ab098415c4079915201e4433414d8e722ac203cc65f11761d64be98769099a23c403c884d05b2111c29f88190852110c23486330b7e1ce40bc814d06a901e647889410ed213343b78f29088e14fc65d84430c6601bc03c81752f2e21fa4a0c76908922502be9c8670ede3ca44b097c92fa623babeac06f19755f4e3b78f2912c25f2449889372f9b1ad435c97cd11d55f462e583c10fb55f3e126887eaf9b17b471b8d1f2f7d5f2ebdb8028af931f84be3c5e121074fd44d7496191ce23a44b0908311e15e5e1308b5280f309341ca82c500f12586bcb876f1e521f84b4a96bb29425e5c3b78f290fc25a54b5d8960af8b1ba479e496191d2257432a8960af873df44265695ad2a1edabcbc8672f2e23babdfc0292f730f04bdb5797af2e239abbdd75b12865edc0148e37aef609a406a8e36af6f034c34597b4af2f1dbcbcb8f28af6b008c2e5978f2e295e5e454893112c95e3e2418984aef71c1c0f493f70bf25de624186b2aeb717247e184810e0a277c4d494830b0a3fac5a7974186721abab9fc68b00115ce67f58b4eae6f09a467d8f0d22ca00fa8b1c2610576458c160570f85760b0417e8196adef1f1c3e1838b0dce3bd285bc5f9216d545601180d30afe161424c8d2d1fd616bc1a180f923525454243800703dd54562419514abab575446656f38d063c22b78c7950f36243ab77ceef11555bb60b3905d2d0d5b3636683f306520e0c3135691936615fab44c7d325b55a1e0e981cf0432066ab3fc16926ad595e5eb887ea76f57cc9db565187864b6ab20cf3d11cd52f6a5e883aa94f529c46a563b82ce427a913c2fb244d58d647d86cd121158ae32f8428ac471b3473c8fff0d5957eea5888f0abe745640144f299e5223a2ae3ccef11d545661da9158ab87160c5c79002a8ff20f44e0888a9e533ca445d85b128fd56be69f884cab470c4c6614ec986923b225bac42716e954de4b288e6aa230014003826aa9e300a413191b32c561d12794c07d11d917a62f48f28a9d3135ca7454d98f825362922c0032489536e26e9778a833000ca0c4ef18c1e3bc2a2ac59b28a94a9608c92a48f6b1ed4671520386e6480aa13c6d529b5503e22894269a2b198468a53418bf2503a2a8c74d0aa148d618393409e2b412478a51c584ca4712839c29724692a661b4907282ff4d6c54c407b8dfe5b542f98fe514d61f5c2e78a650ca200a411086b32846126c8e540798ed20a7403d807902fd1cee867944483b31cec0ec52b395724aca794c76d1e5133562f78cd4a9d357cc28454d7935e54daa68d41d29ad0c8e00c8322a94f1da4a534d0b9a16007aa67c4d72e1d) (ReplayFast.packedGroup 6 0x2e1673e85b10d121e2c179941f170a23aa156c4dd186a4f0c2098009028a137429a82610d12519c3c2878b0f660ab419e563780f237c417e878b0ca6459cb70963711e1459e13083b922cd58de9e1843d11d61c3c4745085ada623ca4b0cdf100d201e426e896117ca4212b1ac85912124f345625501858a0b3441f4d599ab221ca9d7c85b275e2212842d4610d1223c43c582c3061622a443f8b43072a14d40378b2d2e0e0a824b0cdf100d201e44788e2128c23d542d584dd12c242142098b430a65535e3de84a9135d42163a088f128c217f40a28b4321092cb61628b2ca10b1374299853528ce115c04287b3004e0f3c19e496180f20c4c5598e211eaa13743a28961168716c45ec496189ba099c00485330a6a519c207844d010a00a42cf89b329ae1ebc2c2823b066e58da034cb4300d217c42f7874112c237c403c8557001241542cf85a113662bfc4d78a350bc2425c3be81fd0c51415606a84dd136e39342e18527090e00fc00d806c9b4316844d98aff146a30760b28628968701a42f885ef0e8225846f88079001203545a185b10b86171c0148c1d28c234565ec88f0983b035426e8be5011a0ee401f833f01ee01b25ecd69b29ee5a6c5ec96b096871374299853516860f2625b858480d337c403c84dd186a518403488bf1146231c460950110f20a961ca8c1c80d301e426e874504d2099c1258c3512c237c4b5d82a50aae01a468a85c7025e26acb7083c9146a168482a43c98b6251841e4897b0efa26cc2b68623132a05241c590849a2b1374bc4859f29ae17843be8e3f230a10cc2c284072a390a96b5d807909ba30d4a30874504d2099c12589611be25f642d885c32dc234542d089b30ada28d44ca8da10716086c1528149210b5a6c4398859293620f26d0c0791be25aec4b084dd186a1d1413382692fb216c42e197dd1a2b13743a2826904ce002461a946112c217fc4bd8a35019a160c62d8e3f0ca63684481888b10b23454b1a4da19cfa368484288ad108a38e445757ddad76004403c84dd0e8a09a41338961186a5f64b7085b1049637c42cf85a11366535c2b6806b1e5e076c1a0936b01720e2c161806f28c25a6c14e888a92f725ec3de97db88ee26babecc4dd001214cc29a968b080e103c0428e3f0afa16142cf85a129ae338409685e10efe4daab5dc07909ba1d141348c3512c21a0cb5d855700d226acbe297890b8e04bcbe78a3520ab0dbc82a57cf8c421ef421689aeaf8b16844d98a351a115aee34184dd0e8a09a41338c3519d61e14004831300d25a2c2e3812f012214dc2038621146a1ec43d79054ad1713742998535081e55c67718584a9cb08240b954dd841605caa33c4dd0a66451c2be53b7843a07427ddc20d071124fe106893e95b3021c56c4e9f894a10ea6f8cdf100f23a7cbc64be584c22f9417f8b9d0b864c2274fce9f27221d044c080d5253628ec1a18fbb18453a7e74f9391ad765a5294dc7b3135e11ec7264e9f89ba3a7c3a251b984c2436c17e90b70bf6002438680d5011a0eec51d91a794ca0af274fc4dd04ce09a400484831d3e25c43d78f129d3f3f1ca6e8bc49c43155c26e8be5010e436c2e1909d0a6d37c603c85ed21b651844748931115223c4b1e887e975f17b45d791b90b0516fe2df958899e303cc0954c8188060eac7fc407980f2232a636c38b29b12e6e2ee8c6c972b0eb43f28365228a167c249c4910f6901e603c84932f8901e603c876f1e5247345ca83ad08d12e562498079239a5e32249c079172a0c143b78f2904b60d7c1478d3502d232dc5cd87e52a520eb424980af1be12e6e03c8b95060a1dbc794825b06be0a3c69a816902c233c4a7280792a2e1dbc7948b95196e34d40b08169060a096c1af828f19e223bc3a888e911e223ac4268b9b24223202678c35f04b6389c678801f12220eac1d480f9005226c624089b0972b23a43b78f2900f238845ca87e527220eb43ec87db0b92263c74f951728da219c49897cf276d3a7e17c912c9c4323a445d80792a2e2e549d5938d28da1dbc794886711e223ac710887f04c22e6a710c5e5099a2e025cdc0792a2e23bc475876f1e520e9c17c82b917b216c47389035186a138c004968b19b92e5603c95170ede3ca429f88e911e21dbc79480791c4e496c5ca8cf104d21d0c66997db2a2e17b4a36800909065f6435a8f2b019a469c2c14b95972a01e49c6876f1e523a7c1c58b9b10e6222c42c824d1c412e6e1c58b9b29b1389e94d8e26972b1dbc79485ed172a1d0c13382692fbe1dbc7948b9504d2099c3a18b9b0bda55c400485b109065f642c291b9819a3caa5cac76f1e5201e4a8b8b951c4e496c67883ab075246e4a3380290b625f728dcc76f1e5201e45ca8b9b2fc12e562f681eb02b64a6c8dc8b94afc301e4a8b876f1e5255c42d88e2724b633c41d583a900525f7624089a92fb9389e4d48e26aae31bc4697d38d0f852e6ebed876f1e5201e474f85ed0f1e222c697885902f65f842f68b9b03d64a6c92d8cf1068603347959571003d4a6e367929a97371e3c4398e9f111621641638735271a545c8ee8e2724b62e6c6784d2f8ede3ca43c785ed1a5e5f863a1826704d25f7e00484832fb23cac06685850b62519a697c6830bda01e43b78f292fbe07ac0ad8b951a5e46e6795925b23715f7e3b78f2900f21e3ca8b91dd1c4e)) (q (ReplayFast.packedGroup 6 0x13742f687451abe4394860825f1b220c142e1878b0a4a00242418d4322f610b430f89ed052a419cae850c1860a2acc1c190c12ed94396a30926721ca4fc26afc069239a17b42d5807d00f20c3c67586830aae003c127946d2dc208fc0e8821f044e1ab435a8d23295e357c44a54af9b1e1e9a691d4611202243cac890e52b4a1f12640c069239a01e42d5807d0b8e170c17c8c8100520ebc3868d61001242dc2fc84831a465ce421c9487803600643724c8180d20be403c85ab00fa171c2e184dd0bda1d1474a826319020e0c0148009075e120c6a18531290d3206640807909ba17b43a2826300d2551c17c85ab00fa1e2c71f85272a0a5b841d79487857e087c732c2270d65320603c806905f216ac03e8ceb0a4e3db4b704baf87da56122d5c5ab1cca2ebc64085b1231d5146445824d20d9463e9d596ca9903399403c85ab2f123fac5d78c8100d21374bc697cb1c4e42142f7800901aa39c42c283a9093207bc92d9096a10b1374be5874504b605ac31183831375389e25386e0975f3994bc680790b56399426e97cb1c4e2a8413490850b8e170c034952d00f216ac73284dd2f96389c5508269210a171c2e1806924b600a40f480090682120c2b68baea10b01e426e94512f1139962d5807900d21f9c6f68c810f6a0eac26e9517239a539c04883a9210a10f4732508580d23204ab295170b564734a3088f11cfa42148c788e8990301e40348c810b565184a4385b1295e591abeec2c9170552be03c806919025e3403c84dd1d1e01a418785ab19d61a0c2ab8e27001e496cb438165003e0334b7083a903d20d02a43c07900d232042d594872f1a01e41879789190213746868ceb0d065f2c2ab800f295e0ea41f3819b03a152be03c84dd2f963fac738948b0122517c29d858500120334b8384070b5e129c310548b804a008c0698009130a07bc24c8dd8a90f01e40348c8109ba3a3ca43807909ba45ac2d580692f125ce4a458009210e03541d583a9147600a2a45d7072915521e03c84dd1d1e01a464085ab154209a4bc48e2728a316bc0668e8b0b09320618787e715de0d948a28ded1366521c1208c80a30f0d1ca5745ab80d20e9c2d587b505f201e438684dd186a40d4bc647b58fce1ed48a245ab80f201a417c8a47011e0e9c3868261173a13748c3916721f600a4004847d089a16142be80cd28a216bc24f84a30986350c2d551a7810e0bfc8d38b9cafb31d8c51457cb8be244eaac2d58506855dc60bd8ab0ae0f105c209941ea51317c49449034adf32aac4204be589ba096c3a28be505e65064893813b001217bc7588cc12eee5f2ab69c87710522114455885f1f1f09347c756bb918a20ec43888f9141a215ab45caab10fd58de61388aeac6b023c01454afa73635d4674541f89ba54742c24e8f84ce3a3a7c8c88110663e444345407a30e0bf413084dd2f2e14eca2f82bb030616141dd8a6501aa52ba9c1c8f3280e24028c3c2fd22ce5b8280dc4dd0a6614d48a395709f2309347c84fb586162aca764c895117622a44188ec910cd37c61898ab29bb7228c41582cf10f1093e34183092dd901a6127946100d201f42d888951bb623c25a5c38f20350ab647389c511d5093e5a5824f00d201f403c8df10aae149cbc682ad04b20bccbb84df19696093c3f5806914c20ab25a5c24f0fd631dcbc64a1b943627fa156c8f11176219c3ac82ac9437299451f424f80d2093ca3c807d0b62286c4784a7d882e160a50dc8e90ec63ae2156c8951f6a23a2127c06900f213741568a1b2eae1a2412782ff1565093e53e88a1118e21cc127906c94fb4f4ca0f8c52943701e4034807d0b8e170c17e8a1b0a4e4e0c15e82bf0e82098c13283cd044208a4bbc8008943701e4034807d0b8616c426e96e1030e37c453e8d9104b2286c85b92fa94fb2d2c4748d4714f937c604392270a6e08841149147213a1aca156c07d0b861374aa385ed0d9a33b4664917b0706098c2b586271376082440a40699be201a49d588f12f1a0ab4a309186aacb197c33c8850a51301e426e96f92f11461e73e91739152415655f887ea02722a447788eb249a219a6acc1ef06810ab61308079055a155c03487eb1be2137486d85ef0be2002406a808d007e31dc83582f320aa03e40364c7785fa330a5a1c585230e15fa156c0692f1a0ab4a308df100d21fac4788b4300f21e141c184dd0a6614d4a3391471fd6161406680d51dc6007c81a8aad094e1d1413389ba855b01a403c82ad2f192e166ac88fa855b559486d40699be201e426e806929ce0ab44788b8518ee23a43b18b4320252e166f8806900f21374a7382ad0b562e14bbd88e70eaa213447584271e09404e03c855709ba539cbc4859f0b4226cc8b989af00ce10f4809517398be39f4944917311d14a26479865f2109404e2ab800f2a3a14ec0488023022a0d048cc90e719be203c0cd9012970b137461a82fd22ce4a24b708b84a51314a420992892f2d2e1617e916709ba30d41308557001e14ec047802912c211cc20b89af0012060c0a292df06861df42b98c9c92c315f4261859f09910ab66f8806900f213744b082ad170a16c42e380910a6e10f4a308c5f17b2240c47d93cd22e52e1626e85352d163b8c04885850afe00948c342ad92c201a46f880792c6e0ab45c28903116a58d447d56b191fa21b49e1cb8d10a5) (q (ReplayFast.packedGroup 6 0x3342bd833d09522b0abfdce7100f23204bfcd0a92fed4c1e9838f6eafef11547b78703005130e603c8c392feb17ccbf8859f2fe72f3c77057f180f226dc77057ef8efa02e4bf257ed936650d42df84190ae626546e5c713291d30e66e585bf128230e42cf89af2a8e5fae43397d7afae23aabf4c6eb11815afe73d88f0ad57192c0c7813d2d55372e03c8dcb136e30e44a084c72d7e1d0c2718455086e0024b54871328fa5264907857b29ae3344a6e56a98ca23dbc09e96a8ad7f00444db8079186a1d1464e857f2d7e096c3be80cd26ee1dfc03580bd2fc954264578d792a115f9e375906cafcb35dcb698d792a12219cbebc84d1efa239a2dfc59f135e26cc2d0897103c616fab5fc7450afa15fcbeb89aa9b975f943a18dcb0da611ec3de96bf0b015f963a28ccb13125f7e36a87bc9a630bf46984c3980f230e42f98ee1179e167c4db4c3980f22504bef858711ce22ec7008c3911955f8e47386b711d55f864b88bc4afbf1a044db90db09c615f42bf97d7881e034ca0fc64d131e192286dc45512f200224a0c0790bd619f44a084dd21b65f2c3a2826900124c5c3268649283e479c0c484bb09061c4a4a0c0790cfa17ac4a087eb2fae009c92a97b100f219f43c38a050aba563c18595a31bf234b483d57d792821fac73897cf80f219f43c38a050bd6157418595a31bf25db400384e31c7e1d1421697b6aedb17ac22a978913cd250603c867d0bd6250492a97b1004e17acb9f976d2b1d5ec625d84b70c915db62cf89b3135e50d461a907aab1f26dc2be84e32eba040a92ac64b097e19325b5d58f24aa18824a0c0790cfa17acbb697cf2f6225045b557cf80f219f42f5859f136650d461a8745210a5ede21994a923cd5ec62f589b71012033451a86230c425f3ca549789aeba1932404c58118c2125c4044b6b8d9a39e45b58620aedb01e433e973f8bd641f4be289b70012528c36c97ce99631afc65857078b0a035419b90350e895bbe47d8859141a20f2b65c02922cf0bf48b356b1916a23ec4b2890e97a709345e951b9a37220ea232c25b20be119437046958bca1a52b23c90f11f222cc42b90d3120d587e23b84a8a31f463c11b55f9ab0a425c8e04d3d8046009c4d4815b1a79455e48088f922ae21c2aeacb6510a136d64358db511f9570e9bc8fba950709a4541558f8c4a38fc699958e95d740140e9460b95d6182aa84d50911e9563e133833cab17417c196904909361602aa3c25b175a0cf406680d519822b82305c60b11e553de7f18344a7c7231c9f188faa9ab082c0b8547da93251f42bf41c78046009c111898f068a0cf40e680cd038d501e46b888b280e21caa64c0071c7d52664db81e503b6528c004465984c230d484785ef01aa1964726545f861e57e239ac7350f2e23049ce886ca80f358c41e4659890e3c3432c499ba10a266c3105289803a126c4dd5267abaa233a567c24d159d46e641a8eef1065463ea7b83952ddd4396b7788aca11f5f2ca648c34a10b189410586209c4339f455f4c8194c6034c738973e94c7008c012978e92eb0c4c675465980360e2203ed4312fad01e603c85ab0b8a01f479f80790b56171403e84dd190242144ba8be50cb25d6ca738e2114c6096c7da874501225c1c509945f001212fc2c2813b199a0cb4bbb829294c701e42d585c500fa25d484286592f123204bad88e72862161c5314e21990201e42d585c500fa421432c975b11ce25d426e94e728622f94bc485871c42562c80d90e514c6451c226830b1afa161419696689c43155c3be80912daa12fc5094a6394c6303c456886b1202563c47e4a6391462304462958f10c1196603c85ab0b8a01f48428be512ea5e246408029077e38dc6668c5f10fe239c373822311d2403c3b586590b5e1264531941e97cb00944dc83c12f6e5cba4bac0790b56171403e9085190213741308c351c42423c5f296bb2182463cbad943111ce219c45489752d61463e2e283bd0fb64ab44c7909d225a1e04ac550c1804a5452847c0790b56171403e8e21001e42141de8e710fb632049cd82fd280e46e487d9167011e00a4a1888e929fe4c3c7f5877d048a074c0a488e70cb227d2842c5c50fc225f49c887db2fa20ef48aa89e50976507a640c0790b56171403e84dd2f925f2c64097891fd6423c8609085231e56ca842c0790b56171403e97c92f123fac8608e2703de421481a92891a5a425a8c7c4dd15423f0c19b8a3aa1cb171426e958b203614d422696d0a1835f242e283bf1c6e39c471390352109423e03c85ab0b8a01f464084dd2f965f243418df12036003c860908f004e066c96f87812daa12ec25f941ea11f171401483bf199a1f6c4c7821d211d4306be580252f6a5ec2640c4dd2f965f242e283bd186a39c4a6445ab990201e42d5807d0b8e01a426e90e52f1a1f9c5778e571bda370c860918f136641241038403061e0e828c7c7bb06ee2484ae150c18fce171c2e18a07141e149c8608688a1cb16ac640807d0b6201a4a8b918f00d2545c03c85ab00fa171c2e184dd05f24394a0c94d5293246d62f78bdaa1cb0be4675852721833db40144c8180d24734640978c9abf21ac8da8872990301e426e85ed0e8a320403491cd0b5601f42d88d5f21ca0c146c8825f21820e0cbb68f2b0c360dcc14a80f92c3d430603c80690b5601f42d891cd1902) (ReplayFast.packedGroup 6 0x312410b81eb24fe1374bfb80d30686494431e8147041205ccac59290a4ff099c03c8bf5235200a4b4c94dd1ed5268e10b8dcb04ce001c6248079280a0eac8d484dd259201e4a0280d307564c24133838b03d60d0c4d1941120921ac24d1c07909ba32a4003847b20be49fc92886e708aa19340ba89a30f8a1e3c44488b3204a21c293fc00700065db28d4cbf52a29372e10b8dcb21830eaca964dcb9352085ca46807917ea085c86091a923f231242c2857f09323fac69684870b7a103c79d8dcaa35326a403c867d1892085c8d480d5067200248549739130546a603c867d1892085c2c2857f0932120cb9c85af284603e48d48008a183312410b8079280a49fc89889a901a62fd48608585081e26aa93fc0d314c60024272927ea80b507c53289e50c9549fe5fa857f0b0a34b424c84830b5e002407c82691b4b56148d44c4980f25fd410b838b00f23204624800704ce4c244ee8cc9195215bc8fc8da50d0219f400884551ede19441d580d3022a042c09e8343068e0dbc1b589af00d6167c2c089c30efa02e4a8488a91af26004a0351f984521c4a6d2c079042e31241338cc9000e27742b792c8934722d44399025111515be13391f90ade07ac3de89a3068531266408993190231243a28c35066e15fc2c285a11b4a00242078dcb04523cee11286509b4b5f840044c8189ca5a8a624c00909c61d142bd83370b421614bf0840f226130e69cd8e0111ce109c2784c09812a04c408d457b8afa15fc069941f081e0022250cd2d0681085e03c84a11cbe39c49cf857b09ba302401284530a6614ec2ab8216981301e42bd84dd274601e42508e5f0af639c49cf8c49190213748b58c09187215fa640c4dd1ce201e4bfd97390afa42a434c96ea9893137472f8e710cfa5f2c61c93170afe3cec898457b80f2128472f8e71273e15ec640927f1b4a5014133943518920cfaa1ad13b181950169cf8079135200248b5895f889e257a93fc0271fd619f492a927f1c4e188c3108135094607bca3d527f8e023bd493f8e18a73f3b8403c52c988aa44c2640cc8100f2128472f8e710af633de7f58e2719ee50c49cd85872ce933de33e86230c4244c420384a31356002492d8cf6990315ec03c84a11cbe320479d973928f93cee72f97fb0d9e3caca0280cd201e1d0c35085849cbf1ed44b0c7e7146515ee2508079136e5fc42bd8f3b170a00244b08e5f0b0203344a086db1356303421b913b19ba0cf40ef801f095212d42588650a277461c4774e5f804e12ecbd88473096e2d24340925b20f619424b0c0790cfa4954bd8958e8af712844a08e5f22761b6c4b084e3136e131c22a857aa27701e44b084e3136e407633e976c9cbf25842508941136e320427197f700f1258625089b700f215f42bf80d312c200a4b4194991282528c20783612262483c19e867d273e1b6cb6c49618afe034c4db97f900f125063f39144894301e44a084a109ba397c4b08e712e7245ac770913b1a3a407289dc079094213744b08e711dc225048b58e5f2e725fec80ed13b18133fac0049317083212642d7900f282a07ba4b0c0790942397c26e89410b3e26bc80e84530a7630247708960a03b167c80e85f32fe540764d9859f09ba16fc61a8cc9179e099c4d58c39262e4074bf691309cbf13744db857f1dc230e63a28c3504ce4c5ca8e44a180f212843a085f50bee002406a8e71136e3c344d944a19872250403c84a10b0e36944b0939b2ffd258603c8027004a167c4d9843b286a1d14133826913565cf4227917d12c1369668e85bf2e71128661c894100f226dc79d8b85001210dc25086db1b4a551c96484b70952417c72f5547981a23bc03c8979230e551a6d2c94100f230e479d8c0d11de1b6c5c28437136e00244d58da5259212dc2548581019a007c0ef91870679369660688ef28624eac03c8da5195245cc8a785e29e072afc4544b85804e0094271917d0af9128603c8c391e7626dc4a089ab001210dc25092c9096e535c2c08b8506d6397e9b29546970b0094650812d19c22e14340863f0022600c3dd877d0efe03041aa97e4971721a41268880970b49540c28cdd03222bec1a387b10f0e0b0c5c288c710e6242442c88fb084e2e2a5c2cca919421ad4bfe85e31cbe239cc008f0310a512864db8009128201e44bc84a106d6551a250cc39004a26dc03c8f3b135600246d28099170a25e40088941094218f425d8581019a338409698032fde1eeac01c36d0666437a250cc39004a26dc03c8f3b135600246d2809919522e144bc80111282194466e8347135e0dbc239812d00d6130c25087b70efa02e4a8488a91af26004b77c8c72dde21cac00c6eb2ff936960c88b4919460ae425d8da4970b01e44db8c39001225e40088941086e3cec01292552f6219245a38cdd0b021b9c25a8ca901320d1c1b5836f29ae338409687b116de0b0c5c297fd9152239c9d783950e6a1f1279dc9b70e0242a4b754c3980f230e47388ee1128230e479d97390b0e4e6cbfe97ffa86259d6b3a8c0caffb01e4bfdcc8128fb3dac01451318c9a192411387129e773cec22a840f09c615f279dc4c718722504bfd86db1ce21fac03c857b09c6528c61a87450afe006412d8f3b01a64ddc6708029241e00448f397e522622dba907c681031219322bdc0791356002421b87452d521c4ca3e9499241e)))) (q (q (ReplayFast.packedGroup 6 0x1a2c4d48217127e04640698c810d1601e428a8e5f1a0a19f43a282692a59341610b8515127e30d408c80d319021a2c4b6810d022e171c03c8dcb154209a400484831c5239bc20386250c4238fc7959049061e403c1fc869b1a0939be72f864d23ce1064187842d19d6496c2d7855d07f203e40d980b69b97085c49f85c70a2a30d46548c8100f2046472f80d312da043408b80250b623c8c22a840f1c52161c7f58b4f0d561b9c6e58e6e9e47085c49f85c71c02145461a8ca90232034c640868b00f2397c4b6946d022e16c432486e711763c8c0048269150600fc35380411c52161c79d9195169a235a79dcb4d11a93c8e2419523083139be0088e0128da23c48ca88c511aa5aec5a68311217d372e7f68cf7995256b44784c81842e24fc08c80d30b8e008c28a807919ee110c3a18c8099ef009400384552521320603c8515042e24fc08c8e5f021a008c640867d286a3d9ca1281fb03dd320610b893f00f2008c08c80d3088626ac13485151cbe0094898840f19ee38a249fc21700f2320449f84e309ca137400485710bb124fe28a8c81239a085c03c8dcb0cfa24fc7378571005139be03c82170a2a32048e68dcb0cfa24fc01491cd0cfa24fc34092c92d39372e4bd941f2b161762640c515042e01e46408e5f12820e9c1d4856d00524dd46e584bd291e25ea640c21700f2320433e8e6f0e86138c27284dd0aee0024ac7969d027a50d41a14e6f80f24e8c03c8c810cfa1b6c0db86810a2a085c60688ef1cde26ac00480d51e46170c01491872b093c8e60685d91b2644ecb4e92fd032939be002895f005239bc98b85d89cdf0ea4a0a84190af211dc6ec4c81842e01e44bd8029280a51ec64087431e45320603c93a300f2085c4bd9405005251ec54194dc932710fc487497b897a13043244515842e01e485c8c810a2a001c13389dd199215dcac7802302321a2c38984552d511456640899300f23cec64090b9042e16c461a897b0046171c0698119001232a473787130a2a523c33e840f1c0238a42c3940f27c539be2df8a4e8a2b3cec61a8217217225ec2e38ca900f216c4898843d1c02503c46b8e6f0a29503eb6b879711d525ee03c82171902537400480290bb24c5ca07941512f626541a089b32a8e26ba4bdc079190215b42bc897b083231ce2528c72aa8f11dc2c14f3ba172085c03c8f3b0e86138c26e85772a8e563c0118119068a1a2c09e87131e81563e01481e5068a08a422a8dbcaa8f26a479dc07927463cea843c7672d013cee03c8bf52172085c843867d1e7624fc01480d32a8e54b600484831c525ce435581b70c76350a79dc079210e19f43408bf528da085c2d893ab28621b6c0db88ef1e76171c952952c9e7701e485c82170bb200a479d958b88a256a279dc0792172085ca0a8f3b1506002420c857919b20d0249fcf6b0e0607a43598579090624fcafc552da75651b46549647289a518ca96887310da217c869883eaa5b591c9d59431126e5b5c45a4f3ba3f23cea843d0b9042e01e43f590870e8a09a4a6e85c72f9d53762ec9317283d421e85c821700f25374a9685d9283e50148439316aa5b53745fa821701a60464aa38009090638a4696833f04c21fac3c2853d0b8e16c465488bb2a5a10f471688caaa8f045c08c9736aa5b120c6a19523aa7e38a2a8ac7a90d7e518aa6ed0b9042e01e489894dd0046364ca3d940515064c5aa6ed3ab2172085c2d880290b8e4a948d5d1ab11e1110e2218344a91b087410c864aa8fb271447d547b843e088c32550b9842e01e4013969d097a1304324868121721d1461a910aa173009c0128743135215dc0c890b8a73f07bc84b4f4ba73650c47a552c9986a0652948c267000e000c01183ab0e265aa27a5d3ab0f4e591a72dce5b11f534ae00484831aa92d1606a8b45136d31866968c611347006c695456f915221fc8128866842f01e44d180270ade1cfc2fa85f70be6002406a89b70b0a126410b872b9fd616bc0f780fb212d085e4d1856f0e7e01e42fb85f5001203542c284b7097617ac4db84990b0e17cc3a08027004a085c4d989af212e33e40fe8ce3079e4bbc6ff86810c72478cbbd872b27a638047a54dff8c9e0adc155818b007e0a343c580410a7a2f3e9e9977b09de1cae26695268adf268c10b838b00f22f3c2b7872b074e37fc26e8571259219f494852c980f215c426e9255026a040c948cca9181a49fe7cc88ea8ae312042b84dff979e099c4ee80789bfb50c49d5946d2f991cae2b78bcf1346009c012821700f20f3c0c891a924aa1a0433e85712d9230322b8c70113bd15be5e782670e8a15bc4a085711b9515be10b8bcf00f2099c3a2856f1992268c013802507160f3c0c892550ca61a0433e91a924a20ce41968571028e1eec3de877f0d6a082c0b9872b2ef639ec48488fb084e177c9b1472b91e249fc3958dff2a4637f293fd77b11ce1f143989522a4a3372c2c051a9897612dc5a44dcb84ce167c4d989af1b3b077c1a14bcf842e2f3c4d14c49889e10625e7c9a919021d146ce8008934701e44d1873f0be64e7cbf880d5168b5c245e749a3842e43046248079134619f434082171b96099c003800324a247e460688ef168a137422a8f6f0ca2034c09e918706852d16133800700f22fd48d4969902e600747f58b44a4a301e44d1867d0d02372c13380070006) (ReplayFast.packedGroup 6 0x44140148b43076a17143ec913b043a2f7c3c290bf1c7e14049b04bdf89ae2f7c1c191878db606da5efc50f0a1a3fe45ef5101a2b200a451cc5c91471134e81e84d709a61724004847d1e7e45fa269d03d220a1f9426995f32201460e78c84470e6e3262269d03d0fca5d841d982f90b8a1f646c584d2a20340f48829101005244ee18787e5076a517c11f87db080203cc6e1510189ae1d1481e91050fca00a41da80090fb61f642e2821d08b642e4515826b172a42fc2178e3ea17f5284a1890bf2202214285fd0bf171a502285fc8fd1efa21aa85cc4d70d1238141c1856b0a1e14247fd8783265d40f63f285cb20791b2638186c8a10f1c04b924f9188aa507a7a5c9e71c7e05ac00e84329967062c17e914b1965385e44688431136432444f4d99af62103ca0f4c7380f231cc0db4d59a5a2352a682c4e3090645fa630c88f112e226c2138d9898731d448574baf8d6a1884a18472b8e061aca250c5850afa03bc400410380f2145408180250b960f0406997d11e7e4d543f08e710942001c2fb826713ba0cfc1a284cb09ba0d1c6308137027a0da486e8c0906161154148864d008219f461c88c1118a10fc45e44a181a60f042e58023004a3e1c22184e304b615fc6308feb1ab1040e28a80790942040c13083bd1c2e341400280d50e562a0c19f85c9247a00a43f092c31c6e0bcc5d74e17877a17dc0c892bf225a192c3bf87d89a0b14542508103077a098403c8d051c2e172401492c30efe4992682c4a10206145403c8d050b9200a43858009032637fe2fa864a8943145403c87e5075a3cfc93289a48207145403c81030b8a1724250867d1e7637fc13480d5005256141df8e3724ca0d1c3f088e711de10fc4754f3b800e00a422a870b1b7937fe28a81030b8a026403c84a10d02004433e85c900520efc71b89a9001249942fa87e10efa1dfc5fa94011bfb5aeca8488bb273633bc4e294628943145408185c90b8a01e42b884a1000a00a438583bf184b2a0c10f88f588aa193a2b8c5f704ce00a44a1870b2d55128628a81030b9201e425087e100520efc93244a18a2a040c2e280990b9201e4014870b077e26a40048d810fb217d4207864b28f62fd40c48011094215c461244a18942160a2b8c0cd19c237f47978dfe8207145403c8d2d0e56040c32986810cfa004470b85f704ce00a43848a690ae225f43ef877d0efe1d149cd943109ba02647a58f3b1fc202fc644813706860d1c7c888ef19de23d27c8cf9111753f86af7812c9f23099c644814916ed3ceea18801128023cea7a5d43100220334196812d017e5ddc1478f3bad76542479d88bd1f2222aa79dc9c51146211c7f088609c2f01e433e872b1dc21cac03c85151a5a00a428a80790e1226a4004895f12fa45aa395c0790a2a34b400184e501aa26dc01485850e121204239897d0e5534b61df91bc820701e468285f70a2a00a438492552f621f7c09a8d2d02065c1a696cd05005201e42fb85150e121f7c92a813d026a25f42b897b104ce34b470b85810686161c1a3943127361eb63d688ee9c2f03341968ae09a5b341401480790bee1454384864908a6026492a8185002204f44be97b114d2099c6128d2d019a33846fe812d1bff1e0405b4d2d8b0234b41a14dfd819a338409680b8984b15746124d058a2a01e47708bcf80121cd4a0291bd00511cd6384844f0c91145603c82170a2a17d42fb85f30e6a034c08c893e975f268c696950e8e6b01e428a85f30bee17d43a08735175e0e9c17c9139001203542214baf8e6a01e428a85eb0be61d0410b8baf0b863b8406a80290752561472f9434975f01e45d786810e6a14542f585f30bee17d410b8d930012540ca5985871a6a37f4577836519f2425a5d7c73500f214542f985f70bea1d0410b8bcf0b86341400485251cc203543c28baf0f152f3e39a80790a2a17cc2fb85f50e82085c2ec8d93001212f426080d52a06193c2218195061e28cc7e483e31fd64e7a39ac0790a2a085c39a86391dc237fc5e785c3287647125e7c0790a2a1cd47708dff042e364ca8185150e8201e42f985eb1dc217dc10b8d930b0e1a0431c91e31bfa26cc1b6909719f25a543bf82bd00fe5dec70089d3179d37fe03c87350a2a17ac77080d50d0217cc2fb87410bb6085c73780271b2656141a38e171bfe0dac60688ef0ece4d4443c4dffa10e37fc45a918310e5385e1a380790a2a17ac77086370d0217cc39f82170b623d2c1b589af06da3c8c79d8e4d0716270cbbd877d0a6e020485f977b1c2e1f2c85c85e29e7701e428a85eb1dc203543a08f0d0c6e1a042f985f50e7e085c2d88f231c9a121c49089a32d2a1df429b80811e76231c85fd45110e53cee70b8f3b0bc65fa485cc8eb2fce09349d74f3b91524ebc152c2a511d53c8e4d98d2c9cdf0f3c2214dcb9386393239ac0790a2a17ac2f985f70bea1d0439f82170b62372c25e80090052176406a85310a4a561401f878b068e0a1c07b82c300da469c18987351bff1cbc84388c72e5a21ca39ac8f10e6a5b5a6e5c0790a2a17ac2f985f70bea1d0439f82171a0a009c2e184c10012193c06a95030886161c1e7818b055652cc3c387eb0f6637fa682cd0514ca47e43274d059a0a00a43278009043e2a0a682d37504462a0c0044c819e9220c249fc023001209a42214515842e24fc06981191902)) (q (ReplayFast.packedGroup 6 0x2994110821b001e40444d2919714fa1afc5564a7d801e159c4d294b722ae20140e38a7d0f0e0724329814902e2082cb0185db0c062ab253ec00f0ace2694a5b9157100a071c3c181cd029205c410596030bb629f455686550c05465e2b394b709ae352435786b51c2e14242c39101232b227c45994bd1111440679f8fbd911a3ef442f501189ae17ecaee87451a9e385c9558139202214224d2d157100a071c1848b510f12330c0e185c90b96116c8808981ac5a1f62402c1c71302457c40287db1f864882402d15f078a269440287d6934b0f144d24981838e26048bcd39108d235149dc87d69a8b1c144a14981838e56ec22e8d4522f2070c8ab81c70faa26028bcc7850f0e156418a498189ae26042ac87850d120e0c8d685089303159c80b955b062a1e1c34483832e021ad48bc835714fa3ef47c58731130135168ab81c71a8a56ea8abc5c52ebd351622e94ab09ae071c6c8845b22ae17b46a2916f9aca00228abc1c708ba135c344878522021f5c4b987072a820f1c8c0970517ee04442819340a203135c6c8845d0b961f541e382212202455c8adceb51c2e1aba8abcd430ef60022880d2330ad6353c28186af0e82082c9c049819122260443a4f3f9f5a5e4270bceb520fe1aca0e3c45d09ae071c01280270b921f6c3eb942b13ca1b9c25d8e630afa161c9198e17077a5c1ca188f3f2172440289dc5591ea94406aa893c7179a502a85cc30925793cfea1593831d77559462f842926dd385e0e385c92856117426b87d7097616140618025004e1f6c4f28e630dce0e2cbc081c32f461e1c17e95651c2e4f1c9e4940a838f071c38892210fad2c565bd8866955b20cc44088971e66233253ec835119e2264799888293033c6442147ab915a22944228f1910ed18261f087ab0e9e5c8a269d4a712010d7683f81b6838f008c22e84d7038e1f5c3ec96d5077e0f0c532856728de134c2ac8f55155a0d7480b94292ab614242c38eba89a7086c1e183bf09ae134c3a2860908ba159c85c895d1629134e1df83c3043618242b385db08ba29f426946098ace117426b8f3f0bb62db49e395cf0c12134e4ae84d28c13003c3418cc3049e26040e641c788ba1b9c11487db0b8a071c2ac860915ef3c5c96346098ab20d7402a8e0b155a1e147aa84d70c121d1432984d708b61a241c185090ad6381400482670272405c3138e1726fa556a304d0350d110d763c284d701c6143457b9186838f135c0e3874508ba008c3738229131e0874111835d1ff61f6c2e28d8b08b6182413094f1147e0afc00482fd2aca385c58b9431296e3eb48ab4b17885e38fc3c193148c13003c26b87451ff61f6c2e2845d278e2c5c85c825b04ce502c00491010db6528430481b7262a10643c18579039248ac1a046099ff650c462f8753001e135c0e6814902e248ac00c834100ca15b4287841b0c114406341842f210a335285cc5c51ff64f1c007901928621b6ca50874f21720c245a881c9036e058c14190bfa4663e0a80cc683049e4aac1354b1789ae2c5412d8267217e0024702842f0af215ac287901f06812c56ab293c72b9e134cb3e86b929be1794aea41c780461b9c114898f043a088c1ae8ffb206a1b6c22e87db0b8a1d0480c8b15001e131c53e9243067a0d142bc81c716a2560482f41c7843a08a40e3901f036e3e0a53ec5c5278e40d4a50874f001e50c43a0802309ae42e418481c90276058c0048b17246629f285cc5c52b9e4f1c22e8fac962b131c58a4ffb89ae166cb6287bb1e2e407c2874b15aaca1d042ed84d3278e40d4921833d068a1b6c85f94a120be15e4254841b162a23aa1aec7db0b8a117426b8a830ace0d7479fc7451aca00c401d8e670b0e51bc9e3940b1d771d4cb364e6789ae58fc7c1435d8ace1f6c2e28b6d001e0d7463b86831986073412795cf278e2606161814913f6502a1aec45d0ace1f6c2e2956513022404483835d11a92bde26b8785070614324c0d56522de260442888ad151f432447e498186ba23aa269d5cf278e5594b3e86b909a621445b288ac89a74e5cab2965488bb1f9422e84d30b13172453444d38fca117481c903d005111762c4903d0fca135c26985db08ba009c2e48f3f15ca1f6c3eb8e6703860e2c3738705097628ac7e5946f0b0a0c3c0618ebb15ee5194637898111322a3c435498198de50249cb8a8f2c91117622e84d30e82176c2c4903d220a1f9401483b522b244ec3ed87d9247a2db42e2898f043a2a0c8cb946f278e573c4c08a2b11d250243a9835117bf1e9c35c953b172b234478c88529303573c9e3946f09ae0e0c5ef8ffb00b604ac20083ff0f060d1c28485872c422e94a04445da07a1f9426b845d0b923cfc8ad445d9302134c2c4903d220a1f9401483b522761f6c2e2845d001217c43448b9488bb134c3f29105207a260401483b50fb6171422e87d9043a44ec2c485ef21722e5651590be8b131f945ca858893032604269d03d0fca135c3a284d30006099c88080290b92456e3eb84bb22fd44063f2903d09a6440426b874504ce159c09c825d000644141da87db0fb244ec2e2821d22b62f7c3c290bf0c4618949bc95e50a0210e28adcffb00c944068ac80290b92456a269c4d70e8a40f43f284d3007644048ca85c91e6e1f5c2cc8e54a32b135c3f2903d09a61d1401d910104d2159c0188d65000a) (q (ReplayFast.packedGroup 6 0x2bec475871b28865f0ca274f8b83164b7a7c3c07d0efa3bce2c493329d4f01f426b878b1ace14346da931504b25df47154db584ca3a540168d1b8c720af2672c3bd186a09842fb82bb25862f7e7f1844284eb01f422e84d70ab2382c49a85c10f161f84a5b86db036e14242c382752b2e454258bd17d23520022554d27d0e1218f498e802884eb01f426b83bd186a098492186350fbd01f603e85c52526154c13a84d72ebe0ef461a84132cd11a8e4598857113e3af4438469d9fc60b020e3c261248501f60e387e100fa23ba29fcb17001101f634e827500fa17b474a84d71d22071c29f87cf1ae6002229fc1c709ae17b413a8e951d221f8429f8d6919c91a7626b827500fa3a440e387e10a7e117468d82fd0f020bcc0b783810d3a17242e587cf1a9255a42c392330b32353c3a085f9210200242868029005a2aa435a8a9f1f791a760e387e104ea0bcca5b84d71d220bf40b795650f022f7c29f845d0d3a106caa090a90b0e452234ed19708ba135c0e387e104ea14fc1c0850d262a34e474a85850d461a7435487df041e0f0c1234d1b80fa2f7c26b82751d22071c3f0853f08ba36d43c58d1b0b921f4c3e7875d08b65d5c7538eb50a02356c2c180091fc609948354ea7870252dc0b78d430012099483582b9005a3e0c2c392331fae1ad48804d1b838e09d426b87e100fa14fc5ef8db50f163a447798ea72eae196400e801909925e0c22c8d1b0012099474a906b23e20224351972b00513a9e0e3827509ae1f8429f8bdf1b6a1e2c7798e911d4e09649c58f079b1a0022779c4d72a8214048544ea788ba09d40e384d70fc214fc5ef8db5001e42ac32c801d00321324bc184591a3646cc80c8e691d4e00226dac6890eba070a5efc4d7038e1f8413a853f0ab20bfc3c58689038617242e587d30f9e35240149569030e4044919453f877a38dc7478fc32b6501f613a81c70fc2117426b807d0a7e2e845ef825905e62f6c2f7800900b6532c14781690c2e43bc1c24c9785b220825efc45d038e01f429f87e128de502caa8893716db1ae44754a398cb205940e982070c51196626b8c968a7f09d40e387e108ba135c1de8261211e03547388a6f0b92490cadb865880fb11740e3955104ea1f8426b94310db601f42ac893505fe1e2c5ef940a80fb11740e3955104ea1f8426b853f281601f417e875d14724ab41de826129ce5cbcade4a39838e11743f095510a7e502ca18946f126d1d762e485cb0fa600a40c382bf057209946c5407d86ae50c403e8db5087e4f0a29fc27509ae0964179874516da14fc0a08009082e1d740c3840d21de26fcbbe95ff0af91d760cb82271f6641ac6c587de8a7f0bcc12c89ff1de60ae213ac1c70fc209d429f8a390eba1714949843d1202241c444876b0cbe2e7a3aec1c70fc209d451c81c70fc24f1c29fc2750a7e17140e387e117ca3c1c2a9845d09ae406ca3389350eba161c7c397cb12ea40d40048745085e092c3ba80412cf63e2c58d88ae9f17462c1ab95829e0f135c71b8e8f1e0d3e1ea5b9431153e46344574a9f979a219a4d2c4072a8114fe13a89a5038e1f8429f8a9e9e0f2e540144a9f838e269454f940b08ba1f843a9901297a71d4c9264a9f89ae09d4be581c70fc2096c49a87450bde3e1c81a8097153d2e5626b8bd2934b09d40e387e108ba135c4d295511d1e11a43e987d1172a250a5e9c5c90e0a2e5624096110b0a17e4a4849a5838e1f8413a89a508ba2e5451cc4d71d1e2f4c71b84d7147200a42fc85c90e0a584275dc12d01e203d42854bd3804a5ed25cac9352862502c1ab8bd3172a23f25e9c93528161b6ca18855909ae2f4c189878b17bf06dc284858717992f4ea1890ad00fa2e34bba49a584ea071c22e84d7001e2694b858e371d1e066c5e989312f26239a51cce371f0e002401480d514712f4e26b825b21720c243a2923325be1df41ae8508972b1e447c549a5a72e09d40e387e11af255945ca89a517be5e7c41a88cf10d611a403b8bd297bf216c44088410d7e3c1a4d2c1c70fc22e54a5b845d2816317c6da8357134a1e445ef4b9584ea071c3f084d704b61d145ca8e371d1e36347c380290b924e540044b9591d2176c4d286e91d7526965ca888484eb11744549179134a070c2ac878b0626071c22e87e104ea556a8bcc9a52ebe45e2948c66d20dd478e32a906ea32f135ca8992332d6545e622e9157930222a28a6c005000e09ac6c650198fbe070c79f8fc3097616145c7917e9e7f00a44c793b6964f52ac1e38a65229926960e387e108ba17242e587cf134a156449a88ef04ea217c44684d7164e161c284850b2ad2102402a805f28523ad479f8008a023077411d822a84eb24d42ac88e9112a3bdc433827512ea54da79fcf2b2bb929f602a850c926b156426b907700c20c2cb068559061624d40db878a934b117445485c51303232c402c87f2f4a22523eac00f049d071e0e3880513021f548af82fd0f0e26fc0e14981a2f2071a3eac1c708ba135c2b389a50faa1f6c3eb81c30e0e1e141e381110b0a15fc47786a30b0e1674280899b115252dca1c86bf1e7d1f560e385c90b96260422e88052276172c0978567134a0e0400781c709ae1f541e38a7d0442086c2f687451a9e1ab435990191e5615e401880fc94fb159c477845d1152071c3ea845d0b960f1c8ab88052956) (ReplayFast.packedGroup 6 0x135c4de86ff0be617242e58d4f1e76143cae880311d152e5603e860989ae26f47478e3704d22e5400489bf2f1d00fe13a807d08ba135c01f86090bd619f43a28bcf1b8e10bc6ff8fad168652a47c8803b0c9a008c86d910a9bff17242e58f909b8f135c8428625246609ec09c850f006209aa5e7c4d700fa17ac3a2867d27465f245fa8269001210bc84286211c7e48cc88e850f26f20192304cdc70c1200fc13a807d09ae37fc5e789a52a82001400385f50e8a479c184826a979f00fc3048dff1b8e3ad413a807d08ba17242e594a918e255a43c080290e162f3a6e3c6091d6a00fc03e84d71bfe371c69695411d4f17d439a89849b8f00fc3048dff09ae01f49d18eb50b92172ca548c711c9a371a6ffc77f036e3c5c36d4dc7a5aa507a638c5990b36420436d81b7283d302613e805b25d1182626b86090a12161c9638c0908ba3bca304cc09007e09d403e845d0ab21e043c185890ace50c45e7870b0c12161c01485cb2e0a1f6a5e7c5890fae1f642e583c7044a2f3ca024609a8de18248ca4c0989ae01f49d1803f04ea11746048d2d18e24b1c28694311b8e24d418980551d4e06543bf8fbd0dce37fc0044dc789ae302463885090a1a161c22e92c7286200fc13a807d1b8e0c2498a94b71ce20e2ca6092a9231a2f344364dc7862a2fd46d8c05b1dc131c603e8d2d007e1e046e34c09807e09d460492c718e224d4a5b845d202531c626b85090ada48cc286807d08ba31c434083090f0a4c543e996fc98e30c5413e83672b0a26fa604c5cb0b9201f43c08a5394a631c4014453f84b654cc1b381fd068500fe03e84d7007e14fc2f5867d1d5610bc3a2850126c200ec004813f24aa52a4326453f807e01f413a845d09ae3ad485585590a021414714853f0afa1724a548c090f0e159c8c34c0998123cec3f0877d2862507c3a08d4b296e26046d8453f89ae00fc75a807d215614049d19507290652a429f50ab8f121e2c3f091868a7f135c03e93a31d6a140472689bf0e160efc004942f0efa360201fc07d09ae00fc29f85eb0cfa4214310878724661f8428786e109365742556c66b0e3522163ef8111168616143d6c40f1b0114fe3d6853f007e09d422e84d7215615f4b82846d0fb61f7c3f086e728de22a45568ff5110a234444d8f33106d42ae01f845d0b0e166c779501988aa19227d6c7092f653e862fa84548f5b117401f84d70f5a4b1c7d085088f5b01f42e485cb18123cec01f87ad21de35346cf89bf00123eb43f096c49f5b01f42fa870b08ba135c80c877d24ca0894328840f1f5940662fa84d71b323eb62c18fa18b0e3bcea18946f0c1223ba3d6c45d1de6159c3d64ef388ba1f843d6d4b728621eb46d8c88d1f5a22ca3d6d431296e23bc4758fad249a21723aec5f50e8900fe03e84d7274600fc2f5867d1d561d145fa90850f0e15641348e3f246619643e7933729fe172c0c48028807f14fc3ae8ef300fa17242e58c0909ae4e8c01f8bf51a9a4b5201fc2751b62172c2e4807d08ba135c3d6826901aa00a401f95850e160efc02c87d91e1a3e823d6c4d700fa4e8c0b785cb137e0efc93280090fc21df42fa8d9928f652343d68e7f0a1d1eb6a5b86db2862161c919820f068e1eb2779c4d70f1214243e9924304d2096c98a4c098d0217043c387cf005206248e38bcf8c9e28e62fa919c8ebb09d429f800f0eba2f3c26b807d1a02135c03e93a304ea117432c8ea70fc2302451c453f84ea01f422e84d70ab214fc2e08d670b960044797907894731f8436d816f14724b54ace4a39a86228e2753c07d1a5a371e2c48db5afa200a25e7c07d1a5a117426b86810f0e1f8496f8185181200245e785f50e6a16742bd4c0989ae001413480d52e2a025c4db8503007d2f3e00485f5179e0f040698c088ebb01f426b85c10f161d74680cbf519cb3534770475d89ae14242c392c708ba50c403e862b11de2a7c3ae453f84ea01f422e84d70ab224d42e092c72862004429f972114731f7c3738fbc8ebb58dc580453f9d7641e213ac07d09ae404413a85f30dfe26f474a8c350012120c6db8d4122be48cc3f08d5b2d7909d626b807d202209d417f82fd05e61d742f58e950a7d1d7613a807d09ae1d7475a8a3919ca17242e594a91a021664ab480290f023e1a680d0811b8d339675a89a52a8217d425091b30e8a1f6c153877f0c9928e675a84d700fa404461a85f5210216649f4475d85e60bf417f807d0eba28e43c085891f0e4884779807c9473135c03e901102de4b1c284850d262a166469c8265005a28e42e485cb00520f0cadc4a39800a117426b8b43004e07d412386db29d51d7617982ff00fa0ef4130875d0f021624be890188ebb135c9638509262a490c738427589ae01f48088275001e33942f5867d182a3a540048787085e38fc3ae8a3899cb135c03e827519ca40446808eb5285236d428093610afa38a4a418fe3215652a43c3941f0fa6384a6dac78b01c6461a680c4d700fa09d4672800f1b6a3a9c2e485cb21561e1c3e987cf0052064c6809138a157172c2e4877d203300a47c3c3c324c93a9e26b807d2022117493e8f870f0e1f8436d8f8b048e3a9c8778d4d2efa0022753c3811fae19626dac07d09ae1e2c2868ea71b6a17242e58d8b14364c5213ac07d0ab23aac13a501184c627727ebc1f529292c5e58b917e9f7b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d401f941709ae15f475a911512ee15fcb8287db0fde5b9c0688ee11d4d2536770894d0011461e33795aaa2a319a447c514984820fe40d6820e9d4f135c7c185090e8a34e40599285016209ac09c813f039d25de26b857d1d6a15fc01f942b0fc63e14baa8977005e009400e8487000e17d4207874504d625a457d93cf2af518d6159807d007e135c32986350bd619fc3a290db2292161c2ce859b28de318ca0b915107921c2401483b71d4e0964a2991792826241435c890aa2f3504c3d2890a9d4f23b4a0b859b0b3248cc9a594cf13da189c103877928920b0c09383f8879300fc63184d70fbe4fbc753910b0052305c1e49338a2a300fc8a494170c6a166c1598c6321b619fc00885eb0ca601f426b87ef0b121f5c3ed80290dce04441e281150216301ca6786270d6a454442a8b65116145463bc94490586018405b51498c6a436c26b85eb0e8a0acc03e803f0afa15fc01d97052dce3e0c28487df0c7a4404004855f18e202cc98e5101800e04e4338849b0c4d436e30c81b6a157135c2bf91152dce031cbac4f8989ae15f4013802318b65b9a753c02502220f145a18585000e17d42078f888c6b00fc31a859b0ca6161ca0b954b28263a5a631c70b237a1f5c1da87ee8c6b00fc32994170c6a3c5a554d7050fbd18d601f84d7056615f475a91150afe01f4a1592c71f0a1f8cb7497050abe00bc0598977004a1f7c00e86351552318c24342b3807e1724753816b0566166c7c88afb137e3e8638581890c96399e7d0864e82d717242e58f3b0bd605ac2178dfe85673a9c01f94170b92172c79d807d09ae42ac2fa8455137e1c2c0048e670c9e29940c481930fb22bec9c287ef056650a4285855f21b64f7447b890b10aa2274443978710dd436e1818d4c9ccf00fc03e94550abe172485585f508aa3a9c2e58f3b0e16002481d864f00aa06240c98e6700224ddc0658f2f016e0b0c4768afb282e1de2856c87f18fa22a2855cea7007e505c2e585c900fa135c6ff941f137e366420389e32ba244543258f85031255ec849cafb27613ef6afb88949d4f00fc3298ea70b363ef2809d34b24d13ef6b3388ec9f23505c78bd3b111d93a9e2e485cb005217242e58f3b00fa00fc75385f50bd60d74a74800921263e0a753c70b0b92172c79d807d007e135c78b87451f2211547538f6e9f23135c2178c711f06387c20795d09e2f01f478b803f0b92135c34786db2b7e06dc22a840f2d793c5e38585c90b963cec03e803f09ae51543a286092b7e387c3478c7100123a9e018803b1ccd31c6002842f222a09aa304c4d7233a101c20795d11f0901f6304807c94a717d44af8028933f0efcb7e800880fb01f401f84d718e234b452985eb2f9619fc3a28269133e48cc2cc859b18aa1c240048b5989ae1d1412d97cb007e10bc01497d10782034c3f781c51bb20804313499f89ae1d141348d2d0afe53fc4cf4a5398e201f426b8a53036e3ad45ac86da94a701f401f868f18e234b426b8a531d4e166c62a8709133e2d0a753cc7109ae26dcb4f4a5398e234b401f84d7000a001c2fa895f130a00a423b97d10782034c2bf84432a26166c12d87ef24b609045294c7198e217ac26b8745007e30d403e867f282e3a9c4764ef386c208f41fc4ea784b64b5a745ca350f7a5f6ca6b4c718b9201f401f868f18e252a41ae95bf137d31c64df803f09ae0efc9328c71222a01f4a0b865311da3926a52941298e348cc2cc859b0ada076c6ec87ee80fb135c03e8dc718e236d26e3c5eb085e5f2cb534db59a5a550475a8ea698e301f42e485cb101615c4a54941f0bea17ac63893e8981715f44db8a9e979f252474b46038bea1cd203ec07d0c0634b495683bd04c21c248fd80289603135c2f597cb0c4242143a2921b29462662301c07d1a5a135c301859b0afe15f44db80d300522a7ebd885f729fd180e01f807d1a5a31543848603075a2a7c4cf896c953f01f401f860309ae31543848d2d153e267c2bf4a9f875a135c03e803f18aa1c245a28d2d246616641b0802901a637645a185851e1a07ec20791e714a728e42af93149473049c6054603807e31543848d2d0fde36d203ec5c90b9615c40b5807c88bb24744a4416b8b96172401f85eb210a1894a0f94cf02d626fc4f1827583124cda03ec5cb0b9200fc13a807d00521c2c7c381930fde192c3278a39258d09d613a83ad0b92172c2b882b3807e135c2e58f830a12157c05980af00aa26fc00485f51b321d14a468583227e0fe213ac3ad246616642b68dd903b626fa03ec07d04ea4b1a03ec03f00f909d601f855f09ae01f42cd91150b3617242e58571007e135c287805514a636bc3e78029001217d46cc864b29ae062435a8afb11ce09d43a495e884eb239c47585df04ea215442096a1127509d63018e4902a221ba03ec5c90b961fbc529403f80fa18ac22e84d7007e17144f4929308a611448ba87e104ea2e542f986ff137a4d54817803700120e2c1e582b314ca5014aee91c70cfa5ba435a8587153e22cc44495010d452a7e54f888d10ee2c04422978710bd2e568f884871686006c8bb427580fa1714949845108a6135c9d18b95168a002201fc07d08ba135c13a803f0be61bfc5ca8dc70b92172c5e780292952505470c8e170d59371e37f85f326aa3eb44b984551fe619248838225291d2f3e01f8b9500fa) (ReplayFast.packedGroup 6 0x2fe21e4c1db1f06171401f84d70a12157c02a805f265a05acae8807d001226fc2f78745133631c434683c3244d07d601f85c500fa503401f85c503b605acabe94550abe07d49b08431085e135c1e485d51b0e00240658a34879300fc2e281db2afa505c2d8807d07921c943a68d708793505ca05955105ba25220fac4d7222a3e0c02f8055206a5d620b5c1db0b96172403e81f502d60e0c405842f08624d8472680cd003e0024133815f005207944a185f128b6188c19e84651f7505ae0ed81f5137e135cbe58f830b8a00fc284855f00aa02c402f80b300fa172422d85cb077e002481a816b083211dc4cd87ef003e1a343ec81650476263c0e4416b9f06135c284855f00aa002481a816a83eb076c6d785c5007e135cbe581f5101610bc9f441f589ae3e0c284855f00be0154745800883b7171403e803f123207d40ed85cb0b8a01f401f857926c218241e4463599423b1a1e4c919282e0f22304cb8f20065d446cf457b841a24820edc03f00fa24642e281db03eb166c7c841db807e01f448c85c5282e15e420d81db2a96504caa441db807e01f49dc81f5137e15e420685fd03ca24642e2941719a2076a2bcc07d007e171426b8571a81a445448c94171c910f269d8940c83eb00fc03e89190b8a505c26b874504b6076e724940c82d7135c20c857908ee37640ed9717003d01f603e816b03ea17141e4860926aa17cc26b896f0afe5c1408890db28090f260b5807d0b8a4d540fa897309ae18d20fac6ff0be617146969611137200a20b5c1f50bd601f42e284d707921c24385816b0ae248cc2cd857b134a42148f885010a6915ee03e81f507921c24385816b0b8a15c42cd946f007e48cc2c386e70bd6135c32990db0c7647cc29d853308da15cc988853d0a06301c0b497850c4e0b0c35a91790e461de434989048ae317ac26b87450afa15fcaf8910100765b9c98b95e282d717ac26b87450b8a5f2c134825b262e002429d842f130a11dc01480851602196433f816b0b362d621e4c1f50bd6135c3a2807d0b8a00fc66696d50ae215ec2ce859b0792318c3f7867f076e3984324457b999a17ac26b87450b8a15f42bf8f892e0a044401d802921b62a7a2b8c5c5007e31542cd816a8567171401384531f5a4bbc58b41f580fa171426b81f50e121c2c2b88599005215ec15985f51dc222160688b428af7044408a8e5516862884003931685670acc2b8859b28de00fc03e94312a96135c0fa870b0b8a1c242cc80292466161c3ed87ef110a14ec29993110a7a140c8bc857b15f60c04ab548858b36161c26b845116862e540688535001214f4651874504ba15ea2b8c1f5056601f42e284d70afa15fc75a96e7209a043c7708a210a6a114400485550ce200742b8457baa963a9c74b457189ae1d1412e865883eb0acc03e81f50b8a135c66688850ae2180caa097052eaa161c7eb92328ae3135c2e28885007e00a4631859b1f110ace03e81f50b8a00fc26b8d2d1b6a0acc3848b451dc215c42c392330b32166c74b954b0af65f441e080d30fde466492d8dd9262e07ec29d8533021214f41fc82c3129115ee3848a5313c64c1a2b8c57f0af6034c2b842b38b8a34b401f84d713723154014859b181507d6329807d0b8a00fc26b81f50b0e166caa59431056651bc4a6863b0a6614f48bc494d8b3651bc01f807d0b8a318c2c384d7199a5b543f783b70052114c299853d276234ea159c03f03ea166c03e85c50b0e194c26b8c550c763a5c299853d276107d603e85c509ae15f42bf8eb502d607d431d95e32dd107d62e28aa882d7135c2e2857f0afa34b44db80d322fa5a7a03ec1f5056605ac30481f500fa05ac9aa89730dfe17cc26b896f2e0a115486d864882d707d426b89bd0dfe17cc2e485cb1a9e05ac6b984551ede436c0188f82856707d403e84d705664d544b98635aa824d54b8286098dfe1f5c9aa85f3007e48cc2cd972918c65c743f742b38b92172c79d81f50be61bfc6a789bf00fa00fc26b860908aa0acc00284831d3a34aa304d627283d0ace22a84070c124b1a0fac97703ea17ac26b87450c6a0acc03e803f18c626942be85850b3a48cc01d8c17210a009421794a91cd22534885864c934b17acbd88c5b0c424de44cd497783ea17ac31a82b300fa00fc26b859b2afa15f485597b118b50f86947894883eb18d4159807d007e135ca0b89770b0e48cc2cc859b2a960f8475a89a52a824ed484085850c9a001c25087db237a5c440fa87ef1d2e424c36d818b229227b475343e1807e25dc2cd954b00fa16649198587282e18d415984d723161c243858e9700520f841db90930db609048a88671000e17d420781f50c9a062c57e8ea6a2a347c42c2971101a23b844a684190c8e3fa4753830126513a9e75393b087c300fca188e972a9651bc8bc83e122a1462e4bb859b2466161c31a82b300fa3f5a47ac7df1f5a23d42fa9404a30f37944a448f58fbe0f1c7d6822511e9221601288849faf1f7c3eb803f09ae1b6c63187ef076e0f8c1f283e714a600a48c38fd722fe00242fb97b09faf000c6a68fd6a30f1b6caa5946f23165ec43a085f72bfa07d41078149230e34ee47b8d3b1215462e36d954b09ae45fc001938b03ea083c0a4931b230f565c9d34ea7a30e25224bbc03f282e18d4159807d09ae15f475a911512ee3c5c57d807d0566)) (q (ReplayFast.packedGroup 6 0x5a5a4c4c579126701f411e816b1c6e070c3838023007e5b5466683b50fde249626b859b2eaa42a4aa084312e9e39e22bcc03f124908f601f88ed02d608f44a6803f0b8a505c2d8807d0af224ca4a6c7e31bf524ce01f85c5124b505c55244738e4a2c8211ec03f11da01f401f85c5282e08f42d885790b8a00fc03e816b0b92172ca0b823d0fde11ca2a8c74715a911ce56a832580520c948af8882847b05ac26b859b047a4d6c3db87bb12e203b407b85831d6a3e1211ec59b007e1714a0b807d02d6135c11e8473222a154448c87ffa8261f763a488e68c270bc415d45738e922a922a8d0db065111ce0b587cf0b36171403e803f08e611ec2a8855f258e038c6a485ed102a436c07b899e8aa305ac01f807d0b8a17242e587cf08e611ec241941709ae23a42a88eb50bda1b343a295dd0012099448e8a968aa33e1402a805f12e25732239d41708ca52942f686cd0d55119656a88e8847b38dc4df416b807e05ac47641f58ffe25620b5c16b00fa00fc26b81f5246616642cd8465047a11ccb0081c30a7a14042a88a9f02d2175484285ef1aae00222a8c46500fa05ac23981f50b3600fc3f7934488e708f423281f50b361664919859d02d601f412d905f23d611cc1d68e85199a439c19e8be50e22140c0ef930f23dd08f623281f50b36161c0b5807d007e514c11e96010aaa565c2a845718482344211ec571007e07d42cd945308ca48cc0b5807d09ae0eb41b08ccd1ce22f942b9853d1b1214cc29a9669097e101c014823d0a1a0294b074573953e5f2c00485ef085e25322b8c03f03ea166ca2984650b0e05ac03e84732c0251bc2aa966d0aa324044388551107511ce0fa859b08ca05ac03e803f09ae1fbc62a8be50fb60ef48aa89e52b3e12ec29d85552ae111960fa859b00fa295c23981f50b3215c42cd846528de01f40b581c32466161c9c987a50d6a50c40b48d57206a188a2b8c07d08ca07d42cd85870c264e4a239c03f03ea166ca29807d08ca161c8fa95552725119601f941703ea166c2cc923300fa11cc1d6836108ca096c742833d03fa597cab2944888cb00fc03e816b03ea48cc2cc84730b360eb47388361282e1194b9382611e0254948f5871103be15cc25f80091c0a2a7a239c03f282e07d42cd816b00fa135c3f78571077a11cc12d8a9f27be505c3a29035153d15c60b587da89a7004405b4473a8a6076a0afc5f102be188a0fac98900fa135c0b5857d228e15fc01f81f528ce14ec2aa8035021e00a477194ff22fa12ec7349727255a276475a975483eb262426b816b0afe15f403e803f03ea2b4423984d328523ad4af884972e4e142c9bb855f08ca27b4ac993d70606004486a80b688cb505c23244d380fa05ac26b857d0afe26240fa84732dce5cbc5544473875a26dc06680d322fa0024133802908e62f820fac98909ae05ac2be803f0ae21fbc0fa84d32be25794aa29727078d134e03e816b03ea070c2b8803f282e134c48c8f1683eb01f42b8803f0fde262426b816b0afa15fc4db80d322fa0024133802909765c9c3ee832d03ea3ad4492893314af1d1c9e34933a82e25220fad417222a07d22b8c03f282e262426b816b0afa01f449981c30ae2134caf88c5b0812125c01287df078e39a43a2907f1b0e295c552c6752825295e3a6886310da2a94435499f946a007c3de82090c4515c675a8570926705ac01f94171312135c2bf857d00fa26dc06680d322fa47044998a57065a1d143de907f146a44544cf4a57867a26bc239802892670ccc49987bc931301f426b816b0afa451c2bf80270046316c52b83b51312519c29d8555199a1f6c771898f04465b9c57ec261191e3c024c4c16b09ae15f40138c5b00465b9c26b816b0afa009c62d803f222a295c1da857f00fa2d14066949915fa40d47c18509133634e434680b3015e08fc77983f92946262400491c32d712bf601f941702d6295c568807d153d2b463f1942a94af00fc52b87ef09ae05ac2be802718b6008cb7383bf0fb52a7e48c93b094af009c26384d702d615f462d80230afe01f401f8f85258e5b9c075802f0a7a0efca4c8cd1133e3a2c51a90350012189c310815b0d19267e48c8e4892ef018414a45798e4a1d1c8c444d389ae3e0c28495d10abe017c02a90351335076ea0b845c82d700fc2e2807d0b92116c0ed816b0b0e48cc2cc859b0ad63814269857911dd25367ba90848af3503426b894d0af217544f68169172e00224a6d40d0c271d1c64145798e8e565a269c16b0ada48cc2e484d312864662269c07d0b8a172422d81db02d615ac70285cb133e00a2232d4530af10f261839214864b22b45d9890083eb514c22e416b8b8a00fc0ed84d702d60f24a149361018610c4217807d070607d4a0694170b961724269803b019600d40148745003e185c3098465076a27bc11e9453064a083c4a6921d0af12536a2983b5281a505c1f682bb0af3295c56a8ad110d50c968fa946f03aa087c1608c6f064a23bc1a8940a88cb135c03e85c503b605ac0fa803f07920e0c217936109a650a4285855f08625034a0b85cb0b921fbc23244d39b3e00249bc85f12f4d119601d80cb006a00a43a2801f0c2e184c26995b507861192269c0290fb248f490e821d041e11961c08291222e0b0c52684d2879305ac26b81db1f0657442e483c9000e17c424387450936) (ReplayFast.packedGroup 6 0x245c2324325a842245c65c422b91da1714465822b0eb607cc2f9803f0b8a245c38385b1064a262c70f4325845607cc2f9818d007e5d24a1085c5122e1c1c4e389490ca61b24a3d8de30d6615d42419352845707cc0c6803f2e925084115418d807e17140f98e370b96172431a8f29031a245c3f7915f064a09c432e89c684e3249cb32418d83e638dc2e2803f0c6a3ca448b818d0bda30920c6c1f31c6e171401f86351e5206343a587070b96172462b865312321b341948e792bba580c3b8892d029226a44d980090e8a205474a824b068e24741384c57831a07cc71b85c5007e18d47948b6b922e271a0c6c1f31c6e171401f86351e524fac48b88bf124e06342f68912831b00fc2e2966518ae0f0c2e2825916d63a5485b818d0011329611282211fe6464c3594c4da15e223a31ac8ed03e617cc01f85c5122e1c1c31a874b2826194c364947b0c96461c359818f090653ca5b5d5c917b518d601f85c5122e07cc5b58c4d0c6a561a626c03f03e608ae1158b6b8be6194c33b86c9108d07ce01f81f316d601e43f2903896d723b42e28b6b11950e1e1fd840124b627b410680f3070d2dae626803f0b8a245c2d88bf3117e111c5b54c4d8b8a232c4768c4d0cea58c2626c1f3207600fca1085c5122e2a944614c3f8cc623a2495d3cb114907ce0f9892b167f23ac59f8a8297531d544ed4b3f938a239a56bc9c5112d2a0e01f88ba925700fc03c870b0206172c2e485c50cfa17ac70c94051bfe52a493284e31b32188484287e10e8a4de4713843891070bcc12c92c28aef1db481244498d023e820f9c5cb0b8a00fc0f9892b11063ca41df857708922a0c48c44499256171401f88831e520efc46188ff11a624149f589170b621122541c25b0e8a2a0c81a48838b8a232c2e2892b03e600fc48b8ad7124e1d2c32e8677115a2144b28881711052b5eb188ad6950703545418a490fde48f256bcb3f0b8a24ac0f9803f122e228c45f8ad715aa1de4a1082d1194a5a2443c4b6b989a1c9456a4b3f8b8a24ac4ebc03f131b245c612492b91da19d4495498b887a38b2495c1f3007e171448b94130c6b172c2e485c5007e1d2c59988a31e7626a460a887905a21de2225d0ad112911262668c4d0892112c729898d00de05d44eb8c3f110d08ae2e28ba883e700fc2e28917131607cc6ab8f2883e7262c01f85c5122e172c2e4870b03e6161c11585eb0c6a1fbc3ec8f87044a501499b8653202518d62f585c90b8a172c79d89a9007e167c3a2892b0c6a23b2495c5eb0e163e843258e3f03265eda31ac03f2b0e171448b8f74845723b411586531f422bea115d3d3175107ce2e2803f03e61fbc7c388671256219c48b839b11d907ce2e485c50b963cec4d4870b131608ac0f987d3044a092433f85eb0bc24ce43a2913f08aa103c2c142498f7618d43db422b8e1617242e285cb1e763e8411585eb0c9252a471f422b8b8a17247d0803f1ae107ce2e485c50b963cec4d4870b13162dac86d867f0bd65d643a2801b003207cc124822b032609ac002803b167d2dae2e2803f0ca6245c47693d32825262e2e2803f077e2dac3e7870b1b5e262c6834daf922e219ca06955127260b745264d07922e341c84187ba96d70efc01f85c5122e1f643f7898b16d650346abc6751aad262e4d9856d132915de3a18577131626a26cfd58708b9341ea068c259232244a5b5cd07077e17242e28b6b000a30925b5c5c90b8a172c79d8d071f420efc3ec87ef007e00247708d8129522dac6b8cafb1a7b5d4c4764d07877e08f42e585c90b8a341c79d82670d0a1a3469e89d89a0f194c6d7803f0b8a245c4d48d07036e4964b0f800904d21d146b885eb2ea635ce48288f7138a230a6a7c2ad11752d3645d8b4d1195341e1df87d90f62353c06a8d069a9f0efc3ec87b1135200246a78653077e00fc2e289171942033430685830682103c10f86511ae350346abd5872825353e32985c5007e245c51a891311d93526011802726aa17cca024d3b9d7602e2695cbe10b0934460f78f00994f0f043ef4c718cca53d260bc3c3031a098c1604c0b803600646aa86e50906582a603c3c326412fe6018800897cb097c1474be1896e103c5a1407dae5e01f25c7c3bf2aed2d66a4c8fa48f231e443494a978bd61d1252bcd871e3a488a4c4c1450e8925be3348868926732343de49258cd2504a2bcc919282508f63f787d882d72474a7a407d82221f7a01fc03f11da08f40b5807d09ae15e452b81c3152e2624b00893312de36440128b01124a48cc28093db02d2379a4c4ca9700fa08f42bc874714ae070c0b5803f131223ba54bc57914ae00fc54b945294af08f40b58e5d1c6e295a4b7c16b047a01f40e184d71b222494b00803f005245744b78a3b0e0a12042508fc300121fbc2ce85990a02140c60b91ad07ca55bc6a6492589ae166c6538924962f17b4842498989ae166c19490a92a8244522bcc23d00fa26242bc96010a7a1192580d0a90afe115c0878a1295a3135cabf857e955359044654a9f95aa21ac44186751d6d2a5e03e823d038605ac26b859b0afe2b442be892508f6031c65380d1003e25c42fd87bd02be0d1c10282091d6a1d147488f830a12092c09f891d00ca02c49ae81cd202d26264c4816b047a397452bca57152e1c14bdf4a9782d608f472e8a57007e315252bc59b0daa))) (q (q (ReplayFast.packedGroup 6 0x2082581cde51606208a309c0830c252c0e0c593188147162401f8a672e86028c5c28159001226a484d40a384b2299c0c58f7f195e0bbc84f80a3200a072257ec8ed031a05ac18d8fad15fa00a4581891d164e24a2581cb030e9600fc4ab4b278bd619fcbe28f09164e20225acc5eb0cfe5f1440480c7146a24cc4cf4b0395fa17ac18d818d1f5a00fc48b816b0052228c43c82d11606561c3bc86530cee211c5f597c51e12316c2c08b27818e28d2581c03f114621e4168895695fb00fc599831b270a2bf446188d3120a221c47b889d099a094c4c54afd807e2ccc48b8afd124a22aa57ec03f1666245c35e82d1124a220235ec03f0d79255e48b89488637063401f816b06364ab41de82610e121f6c01480d314de0d1422189af0f6204dc09e85f724a2125c8968627058623b435ec917064b11243bc431b831a00fc192838b0782255c2f58afd06360c5c5938b030d792c9e008855b20f204b42d080f1136e026495c431b807e096c1b58bf509c626a40b089e71f4e0a3486d831b178e189a581c9172b0e461a57ec67f2e7d172e3a182670b9600224abc03f1ae6112401f975291eb17dc0c292548d7b234c458888710de311441c46359c56172e01f8b852a7e294a232cd7f1d9e2152192c32509ca138c3a1873f031a1f7c38487db02d600fc232976d21b600a4069893f068a0cfc09b87b10c4d11960c687df0e120c9427184550e861cfc01f816b0052034c49f8345027a19343298d3c864b06343ef87090fb605ac19297cb0bd600a4069893f0afe161462b84090f5e1ecc31381fd06810c9601f8325089319d45814325a70a245c9c78271138e109c47b42719186314445e422b985e22ea0b5c18d007e05ac03c8103237a1c2c110897d0fae08ac26e82710be63524a1186b30cfa1df4b9c849b0dca14d42bf801922ed09c60b5818d0456137401f807900461c2c08191bd044a172c3eb897d07860ed40138b95168614d455c877d0aae1e04a02800f0e8217ac2fb8b271a964e6c35e96ba84570634011803f02d601e43858103237a08942e5802704e208ac22a8ff284e300fc03c8023004e3cec4d4422b804e00fc0b580790e1606348de82250046040c2e58b951686008c55c80270e1646f411285c50fae25f41e183b51e76112447a800900221dfc01d92b31a9637f20b5c8ed007e05aca10818d18c62f0c232416b831a0c9413897490e0e5cac31a81c316b22464115895709ba00fc599816b15fa30fc29e854f0a6a02044184c3f807e244a0b5c18d0e0e1374b9597491b2205aa4abc03f1666228c4ab887895fb008c68280088c6b06341388707064a00fc8de85f31a921f5c11089730d5a194c31a80090d9a2bf426e8d9117f52bf6329975284e3009c011818d064a08ac13883c32e56263c8e28bc315fa4d143f18ca50e96271c56a8949123230fcb2e4ca5807e22fc4938ad51226561c61fd0352a1509c60c6832504562f0c57e93450fc609c43a5887f15aa252416888ac9817225443f838d115109c601f8270978700fc7274afd845613741928023004e063401f91bd0e1640ec1e182250b962e5429a853d0d4619d44e346a3914621e41688a90845708ac4654325994a1a8c1df8023004e063401f8325199a1f6c4c782230fde2bf45e14325a8420c925e1cca5077e0634351803f284234b445d8c3f10fe1f6c7bc87ef109a38f465b8bc310cd1a8e0c68023004e00fc3519587194a302c956898f225a0b0c4a24c0b994a06343518c0b123a00fcac38944994b063469688e898af26cca514b6b917e21847d588a2845708ac4764325922e2b52115cc57187e00fc115851316d508ae115851318ae00fc1924c57845606346314c0b877e1f8c3ed4b598046009c38385ed0d9a33fcaee96030ee258bc4d49690845700fc289822b15062d645f98f2896b308ac5ac88ff0cbe38dc28992b512091a8e12d836b0d452d6633a8a830a2600fc5b549bf807e245c48c89c68d472d645c789b2845700fc28989170046009c0c691bd1a5a1c2c81d82250456172c2e286a31156220c458463589ca18d22e5c0050bea172c328498b8f3e380a496c881110719a44e346a38456144c0c691bd078600fc48b88ed1ec621fa31ac5f30d5a47f43d794c68b97138c207917e8457144c0c691bd0786089481d870b007e245c01388c3114621e4168822b000a17142e4cb33129117162f58f40845700fc81d88a3118646f41e1887905a2008c0138ee11fa250120c6c18d137d07ce1688fb6831b171401f81f3031a08ac7008634845700fc03c822b1fca1f842f987071c6e172c2e485c50326387c325867d0efe115474a92c309064a746059617169e10e231ac635007e07cc71b818d00f208ac7f287e5112a22a401f80790aea21fc891884c8c6b18d40f9818d007e01e42ba822b1fca1f843f28e370b8a16c446a88b3113e222442b876d071a0b344c5822b007e01e47f287e10aea1f942f987071c6e172c2e48dbd283e1a8c4d48c7317e2350c7b7463583e6063401f80790aea08ac7f287e10fca17cc3838e37111e228c46288470c6a064c441864b10c219f416c8d51117918d601f818d00f207cc1158fe50fca228c2ba88471c6e223c3f088c506963d3443c45758be61a04364422b807e01e42f987070b921714652418d83e638dc2e2803f04563ca40c697492842) (ReplayFast.packedGroup 6 0x11746629727031a028c068845d198a1f5c31a85cb038615e48f9847d09ba14cc29e8a130c8233341f383e512de02a404080a700124644309815b03a5184eab2934a8b97028c0c684dd0af214cc29e845d0c820344662816b0bd64d3432485d5260a4b5a2bcc45d056619040c680a301a233143eb8635199a0f9c1f483e5007e508401284dd02d612dc2298e4f12c625bc8bf858523e2000c55c819b016e004450a8a9e88bb00fc15980d1014613740c6845d077a4ab477484bf0a6614f4309857888bb0acc068818d187e172c01f82b32842034405184dd031a1a8c299853d08ba0eb47388ee9206a2fd454f445d814606342e582b301a24b8c26e818d2e0e5f2c23e845c8d470acc068818d097e31522e5c2b301a200fcbad80a3031a137435185330a7a172c01f8c248d4700fc15980d1014613740c684bf096e11346668585075a0cdc196845d1c9e50843a2813b123e25222e5c03f01461374159818d22d60344012816b1dd2114c3848a53075a441c22ec16b031a00fc00489b71fd607bc60c8f23212d0ace0c680a301a211742e5861309ba2e84012816b05662ba490f92408567063405180d108ba172c309957d0566070c26e8ba1261e00fc25b844d0a5225bc2be8e691b4241acab282f117f50ace01284dd0565184e26e92ad04c212ec30945cb88ba55f406880a3031a172c31accc5295633322e5c0a3031a1374068845d0d4614cc29e8a1302d65f2c31a957d007e172c040903517ea367a351c4dd097e12dcb838ccc8c6b114c384934c8b9700fc2b0901a88bb249c06880a302d63ba422987091426117490f82b70ebd1176051818d09ba034422985330a7a16243f1803f166605ac7d683e109ba114c50980250102172c31a40d1814606340b5802901a21a8cbdc845d125a25bcbdc84dd007e02145098b012e6a115a496c45d0d4603440c6816b014600a401f892d131a20aeb57854b1055263601f86a308ba15e24b7c03f0ac25802496d7b909ba00fc0428a131602115c35ecfeb169e1dc222ec0d1031a05ac05184dd00521a8cbdc803f28424d542f985c912e60edc7278bf708b91a8e0c6816b0146034435e86a3038600fc67686a3124f246401f8b331107393ca094817a6e223a2351c18d02d6028c06886bd09ba00a401f93550be617244b983b7022a14d429e8bf71b3d03460c6816b014600a42df8ccd0e22028c98580a309ba063401f816b00520344510946b0a65034632085eb031a028c5e1816b09ba00a42df80d108a24d4c5e388ee8c832f0c5418449138d16fe26e8115022234ac50940d182d6028c0148ccd0e220344988894f1426328c8e2931681a305ac0518ccd031a1c443ed87e30b7e2f0c26e80290d461d2c40b8b951686284c0688641262e117412e8cc8902f1a8c3a5816b014633340c687110fb61f8c5e1802908a2288404283e0853b21fc605829c8d4706343ed87e3178600fc35146bd89ba332c36a81e306da425c4c1943319a600222dfc16b286616fc051818d02d613745a29433007e4b8c01480d3168615fc0038feb291516fe05184dd02d6063401480d30b0a2f84510808f031a05ac051802901a613742c28be10a6614f45108085007e2924ac3896f07c1028e476803f122e028c5d94469827a0652051c0a30b7e11a42f686cd1a3d11a601f898d007e028c2df8705031a11a4ba484810fbe52ac3eb89731cd200940b585f31a3a5ca43598ea30f5e3ffc73a84e527ce36ec9bf864a8b7f028c0c6803f122e05ac2df88b70e961af42e48ad5119d1af601f85bf116e1d2c48b887b0d7a55f440b88a48d7b16fc01f89170d7a23322dfc0a3031a11a401f816b0b7e17240e18ced014616fc0c6816b13ae172698f93548b7f028c234803f122e16fc37f85c92afa17b4b668d9e8b93028c2df86ff13ad16fe23480a302d606342df85c9038626fc2f696228b9311a4051816b0be61724366962321b65bfa2e4c0a30b7e00fc48b892d2e9207cc44188aa8b7f028c2df974902d611a401f8917114621e416885c9124e1de22e4c5f30b921b34b8090db2c45172601f887911460b442e445bf831a1f7a234c5bf014606342348c3f8e0a3152234c4690782308e0b5802888d316fc23480a28b7f028c0b5818d187e1c144a1802914c6034c3459391001226dc94d8c230b7d30fe0c6816b194e1f7c3eb80290902277c4d494830b0a1ebcba040a3814623b22bcd4210af130be69388e6978f21fc88d8866814700fc0518917007e2ecea108aa4970b014cb8142dd91520b744334b3991d22ce44734b598bee352a593c05320692c0e3348881176622aa4b7c7e31eed028e47680a3007e245c4b7865d15fb271c45d496f8cea00fc4e388be8c271d143098584925707f40f7461381aa40d2051c16b031a028c3f183238fb629a4b8e40a3814623b218dc2590c25028e57e831b031a00fc48b80a3114625bc191892b128e0c6425f8b5913c525be45586bd8cd2244a051cafd01460c8c4b782e905ba379435e882286472bf42f58e95063605ac60a84e3001209642f5803f032205840a3832303e125be01f89172b0e252235ec94703160c6498c89e28633062c99b40a395fa00fc48b816b031a1af417482dd05ce2c0c1e2803f166625bc05184650631028e051802892df25bca094b0385861f7c3848029160609648db82bb0106)) (q (ReplayFast.packedGroup 6 0x23c2544c2b52096324434085531bc6380c3bf87b32bfa1d040b18caf09aa003cbc590b91ace194c3f387e1161a008c08b819b2526072421e964d28c2402c48189092416222a15ac6811c061dfc3418dff1bfa0ad412c8a8919221eccafe4a898aa6135470187e10fce1a0c3bf86811bfe02340478a890a66096463580631c6e3c7471ed5fd003d38de252842b036e2a1400485d721f6009c6454a899d8a101c54480090b46129401390fb150a0f3215ac6811bfe1a0c6fe808d056a4a4c762801b0b46019463542b589aa154c3418eb51c561a046ff8dfd011e380c3bf87e70fc216c46cb85d7004e0ad428585a30f5e10d48408953186a51e44788e7d2fb238da15ac08d001e019400d8019086a4204122800702e2072415a87449c6f58cc3e44e2b81c6166c73f4dff8aa613546ff4e038aa61354723878922761a0c340830905fa378c6fe8dff9dae27a26fec55309aa37946f3c025022e2a249494de5a3da024428580050b4610d26f1c4d50a1a4c5401680051bb727a49ea853694fb156426d8a7c9b77156406080bd0a2203d47a24db58d82435a6d7c54d09e1368604394009b3f2e8c1f48b9c9aff1d4c3d24d7382d2007a6b8c1351c3935b627485591e222bb26abc8e911b23bfc53d88f09a7b45c44774d1f8a9a20c2683d049250d3416340878699b717cc666c6811965209e2e0818b253e1a0405492de8ee71d543b943d7912221d442e8cdb104d08bebd8848682430f541eb822f0241332e73a8e64998b045c2e94b33894616a2051cb33118623dc469889d0146241265cc5eb14e2251c1d889e4994f1d043a18418994b1f8c1db83fc993b137c29b45d38ba600fc2ec4c898f7231ee25385a8830302140438081061a137c004815903023bac1e84c63861a01740508c5083af00fc0eb4c57899e13344644c2f91da30bc4774c5582b209741ba93a498a327b4b8d801e988b062411f81d0987f06ac3264c25804e008c11f81d114ca0fe2611c9ed267e007a60cd26711ad2fee0ac8183039d271e48589c711892f860028098978f45c46944bc38d6a2f525d9cf2d12052e5626c84db00112dbe1828dcc968b44740088b4380c60c2c2ac922f01812cfe03485eb0cfa2bd4958816113521d145f88c15205e479c207895f160315f471494dc95d30dd43f387b895ab02049864a9f918e235c576904b0f163aac1c14a8391162284289838d280d294e12d828f20c2018c105801e942b17b43668ced142a12fc31d8715228e585a50ac5ed0d561ab420791472a0a19fc31381371a664c5c2709352942715544a549d78e86084a4dfc35716f1263609f87430e82495432587030d3238a4014498b8f9e1f4408d4981807e1acc0a18db723a6009c011926e92e714cc29b85cd0b9e00dc00480290e0e35b24b7c7050dfe115a4b1c5ed1e56189c0b4816123b2126400f4771ae621dc24a7c03f03ae436c8258078925b0b5c49d4927a0b2239a48fc79f007e16c4a1f8e0c917b4eacb6b4809914a1504451479f807e23c23afce5b2efd1a8e463842711f519065ab8b5d1219184e16788388bc305a431145c98e0e5caa2dfd355078617222c4c67f1e1115ee1de87da8af3211417588288867058440c418d99de24120b5c70b0fad05762f59352814713344c5403f807e06340b580a300f2040c0ae857b26aa1bfc2f989730fae1f942c4867d19fe16fc2e491810af2137473b93530a6a10cc0a485570c421ad42f088b3111a21dc42f973313f51786637946d11de1784857979910b917864478ddb13f621822bcc03f014601e42bd86ff0b123864081818d26aa25cc2bc84548b13028c0c6803f00f215ec37f87d70fca17cc9aa815d020605ac2f08f352302162426e857f0a6a184c3be864a8b1300fc051810302d6063403c857b02ba17842c44635af3a223a309cfeb2e7239d435645e18be64d542e483c509023474b8c90868b1300fc051818d00f215ec37f87d70fca040c9aa89730be605ac2bc9181078e11540858ff30c921a043be877f291e442c00880bf000604d445d8c8913025b4a2bdc18d014600fc03c815d02062cfc33e85eb134a162426e87450afa16142bd976a8b132cfc0c680a30b1216fe01f80790bd619f430192550af2279c74a975c8b1300fc0518079167e19f40b580290af6138c272976c8af700fc051807902ba2cfc33e89a50bd606342be85851fd6389c063970d003d15e601f810300f216243f28fac8aef1a045a8447da3ee2b8222ed39b0f4a23120aec03f014601e40c687e112fa1f6c53486ff0af2044422e85bf02b9117633e85eb0bc24fd440490491e3505762bc803f014601e40c6897d0dfe1f843ed857b0e86138c272800908ba11f44d9837b02b911f601f80a300f206344be86ff0fc21f6c2bc83c5207a15ec27284e3001211f44bc8103112a22a4008873f021604541c58c6f0492549c2d0806b16de0b0c18a80b90f0619340ba8613110215dc4344613aa4e4ebc3b68c7a8af7063405187e10fb615e4088803f00f225f437f86e7020632742c2858708da15ec70088cb0b97239c11595388af7230444788bd0f3e3fd22bcc03f014601e40c687e114d2308a23ec03f014601e40c6897d0dfe1f8453487db13c616fc0888d2b09c6115222ec7b70f7615eca0840a3814623b2159c94f1fb103460698b428147028c0c680d10566) (q (ReplayFast.packedGroup 6 0x7c785802f24493fde00c80f91fdd37461b587b90f76129c7e1825b246e0804648801f08fa03e409b8fee8b7b096c1b5830b208e0a34147810300ba014c3e581fd003e16f43dc84a70f7516f612d836b06160a3c029828d208e040c02e87cb026e00240fe801f0fce1f842de87c91ba2366c6548f73004607bc4b884790bf21aac37387c30e521e646f24fd78b823aac6604f7384b60364ac283cf1759374612d830b051e014c02e90470206155c004825b09be1d146e885f9010a03644bf47cb84b60dac7eb47c98fc223c22dec7e111e2096c1b5830b051e017414690470206014c7b981fd003e04dc00487e10fce400c6cd85bd1982459c0f785f912e2584c23c86ab0dce3fdc5d6838b0e531f2c39487c89fef3fdc18d80d89ee7096c1b58cd106860eec06c45bd84b60dac185828f00a601748238103051a32ec9df816102d228d40048a850bde10b424c86210cfa433c835808301b22eb42de838b1ee61aaa801cfb51e3607040084ff58fce22a26a6c25b06d60a341478d4d1982018c7ebd25f19a13f4612d836b06124d94afe828f14a6016c03186d31e160364011811103de33427e1c25b06d61ee43dd8a03146a1b6407791f702c225fa7d6ce1d082219327d0c7e1060a2ba41ba90f51f420dd457483050fc24a547d5ca351f4b186c69b4fa19f420ff43ed80f51b853e861db83b51ff2100c10382429f231f947c4d15922ba40fa7c3cfb51e3644ac0dc80109d371b342f68e9a9ef3081c1224f7583f607327b1c5eb0c993a763cc8e9c9ebf0be47a6c3b3057d3d163a982c5218d3cee25e901a9e6b14342518c6a9e53096490a4f23a1ea2ba463dcca118f5356612c830521ba288c0c88d58856b096412e8b0d262e0ad274bc55306162d0c0308e97017a03043f38f5e9e370c2c12c8ba3173a042c7f04f178d02096453392f919653c462f58e191de747943264ed78e82417ca9989110686561434f93269d9f251c228818b0cfe17ac92a8319238a00241318ca3238658d2763c4a3052647dc28385a89d6f0bf46754569a09203ec2fc8627094610242b4801e9d4f1364217850f2092189a751c4d518d6143421885ac93af13546b285d50e8a2fd4004842f12c6275a74ec5b529613a5e26a8559168624d499d9077094616b2745ce1908a217ac33e8e77026a06b47a54e6f911622841298e6e9cff00642d64e7194862362402c805115139be6d388b51116235c41e8d791e6139b63d68edf2f6240626accd4b005a3562732c25905e6364c64590dd147e0644bb480051b15395625c8cc49ca71cfc27184e50012061470e4e49917608ac68f84ea9c6f5a2c47844cd9196133445d4e2d8b6a38b2715c343067a04447cd4cbd87160cf46d34c57997a315c45b4da79cda369caf34dc99b922222701ca592b2a0a826fec42711f1379643e8395114d32f662b8cbc9b8b09ec3a24da99b361f0a68bc30b1fc2134a379c7670f8911160bd84450de618ca68ac18721d930767869165067d2a2607981070259191604882b5822e14ca139c0310117154c3c5830f0fd6391a018c55309aa380c3f087e704e61e2c6f88a1705fa022c15a86450b46166c3d980310e8217cc2fa85f721021434aef95e113d2114c2d885d719f623c4a3c8b188063154c26a8745151225ec2eb81170a6e114421a850d00624c52544c55309aa4a4c4f48451006e10d498a4645856a09cc6f88e030fc2154c3c582fd0116003c50b87e709aa412c6358eb51c562a24596840708a610d400d801d00ca444401885d70046091432281cc96335b5c862876710ee21d43758b18965b135429b8533022e3792544c1ad151210d48408d169513006c00e8065000605c215ac2731be2380c3f085530f160bf4045800f142e1f9c26a8a890bd610c42178b2d18d60ad44f48537097a30740b2815b003e32b602c8008983b10bc2f584d51cf2188c4058a350db238ac02c8a970bae0024955802304892cb664887af1a110ad6aef91ed02b623d40c280231cf21c4c99b408b8aa609cc3c582fd1be2380c3f387e1056a2a242178dff011631ac53ccde723d9022e7718c910f661ebc0b2815f0c4639e40048741011629e4ac28e6e951309cc701904b19221ebc60e4a13ab0a0f3a15ac2731be2154c50b878b05fa0ad2481ccad2bce1f1215ac5531bc637f46ff42739c061f9c3f0855309aa1a0c3bf8681056a48d413980871c8a284c6ff84bd1ace4b1c79785d717460f2c0dc82be84e71f9c3f084d504e632448258c6b083637fc02f805500de007c252842b00122cb454488fb120621cc48487570d6e3102596ce8f12652a26a308b2c84e71f84a3087e70aa6135413985370a66020404285b115123452596c867115221fc1ca8b2c951300644b88a89036e4b1a544c01912e237142eb84b9284e2a22139c01d0fc2518432987e70aa610f48a38ec514fa1dd482592c700821ebc1398da918be367448193cd0c5936a6aec9589082600226ced4611cfa45cc3cb879911bd24be1ca887e915b099c6ce4273803a3b1482587af228e10f43f094610ca61f9c1398a891cfa24bc457870f11592a268a695d9001109ce63788b511f621cc450888b0eae0d241628272856b1a04701877f0fce1f842a984d5056a412c6f192c719221ecc3d790b902c657f46578741151227a429b85b11b2e451c35594791b52) (ReplayFast.packedGroup 6 0x18400793e10c7e18f465390872112122448f961d222a4e1c5885089804a557409583f8a10f1d0c3a0803f0fc612246d987d6870f27b4340825f04ba0c04529806300c225c400f800f04824f840c4863f0012329c23f8029070e1fa41db93551b860fe21c3c40302160e1a7a0c90d11c2221c44e88d30b6a2f5a6b7cd6f2825385e529828304ba018c4b8806100b60c04004904d1c2e3d02841c6990c9141362528f41803e2b6e0078ada9c2f17cc3648743003a126c81584190c8e003c0e74a538be63d0470b86c914a6485c6f94e178e86136c8264df386024814ac986e494a73d0418092050be61b344b88df30da6324457182952e3e294c3a1825f00123ffc28784071c2e193438081ab131e049481fc0fd02220fe27a0c301240a3d0481f9083129a25c46f986d31922472414a80fd14a606f41fc811107a1420e33f8301240a17cc5a786e5094a143c6b28743209b1364918961a9e8319fc18092050be6009c3818189209a2d3c37284a50a1e136426a8f40a09b48142f986d319222b8c3a186511d8a143a81fc6810cfe40fc18080290e0241344b88df31ffa2b8c074971f175a097c004847f1b6d413633f8301240a2d3c372902b094a586c287904782b22e5281fc301240a0494093897118462d3c252903d8a22143c26a855ea053031c2c15025a4b60eac1ff478d8622155c3c6501b9186162c4705019a8623ef268eca3b0902170c26e857d01de1c042f98d1d1a8225c45a750039b36377a7e8c82d109222dc50688cc9ee71f945074ed7a3aa1f7a14dd5d10536160a767c2f1173939363a394f49ba319bca7a4d57800a4c526a6c1350329344e25180fb0b5933ee73a86b297b30c64767818b128e279408a932b05792e6e91996bc963b1a040244ae18d063f2a52bcfa1145511ae33c8b691a2611aa50dd4ab0fb213043ed44fd992213f4935412f81be04bc07e4a01860a28621d0c4a50a11077e1b5825b1ba2077c0018005163a0e8426d805b051e3fbc3c0801d12ff10d428645bd804e0f3a1d0cb1d07423744570862b08fa077c00187e10fce16f412d836b14ae5ddc0198057005a0d0cac2897f1c9a007c4b88a850932127c3a286a51402286c1e7802519f642749a44a1b86d62b8458e825b05e6239c5cd88ba940318ac6cd85d1271a4e6462b88cb1a9a4a5c50d8a0109852c7623e81df0006374412d836b163a2f644bf88150d9a17b4550800500660a3c3bf8aff0c412f6623e8b1d1aae37442de87e115c218ac9c68d9b06d6096c0ef87e7005e00f414782f315422f649f24d5786d6096c58e847d03be000c6e884e10e8a2a844bf8035005e0a3c3c0936692ff096c1b5834312fe00647264ae183be096c57084e10e8a355c2f588e89aaf2b8412d81df09c21d1423e80030b7a0dac6ab8a572eee015c1a18e4d12fe17cc4744e4d803a08042d48a8494af11f40ef800304b60dac7f7801d003216a452b4d578742077c270847d1ba21f843f3825b06d6016c5cb855300620f2c7588cc1079e0d0c013803521112b8657088ca9a170bcc1474b1d83be374412d836b09b6016c5cb828f02d21e04648850a95c337443f081df08fa2b84478800511d239c41c5815d007a2922570cdd10fc211f41d0838b1ce223c223ec1df000a000c6e887e10a2a135c80589b71c9a1dec685880a8743077c001825b06d6292401790e71fdd077e6e887e10fce16f412d836b03be2a141d0810308fa2b84146828f00ce5ddc00d8ca1068656145d6869f0d3607ac3508cc100122c741dd96cb186a137c20885d12a192c7608183cf19f6045458e877d0e8a137c2088d811a992c767eb8b1d1a9b366ca308d56963b137c29a4ae19ba211f41d0810303be2a143f087e70b7a096c1b5830905e61dfc58e829315c25ddc00d801919420d0cac28bad1dae1a6c0f5819507161d14325800909be4f944748d9b0de21ca258ec25b06d6082c660816d19a20d0c71587cb000e04ec088801b19420f3c3598027090911f623e81df150a1b64366836b074237442de977712fe001c2f8976f02c21dfc4f3447d8b7a0dac12d93bf03be2a1436683a1020637443f087e7051e3e9c179877f02c2185400487450996137c2088d9b19523c445ec93bc8743077c5428dd106d60e8451a86d700c6294c7d387810c3e14421d0c47d03be2a1458e8f732006374454287e120321b7c252904b258e14247e8873f09b235343bf8a871c3a0e8280cc9710da6018c875500384b60dac10f813d19f23fbc7fbc06312e13dce6e887e7101e16f412d836b0f021df41468a53001e04dc66086d303de087c0e84b1d9ba211f40ef8a850fc2096c1b58cd106860e2c0888f73051e294c81486d30936129426b857d20964b1c2d88d930bb21df49ba84bd1afa00246c0938d2d362c727b9c25b068604443c08d9d09b2135c81490090a213676284850b094a244223ec1df150a374412d836b003a006410086d914a61f2c3c084d7258e42043a241df9ba21f843f385bd04b60dac3d7900b246e11f464885a503c607f40ef828d0526002417984fd1ee61d1467d84130bea4a4c47488eb1b3a3cb446b447d88fa04dc0fe8009200603e47fb828f0bde1dfc809d0a30c41400e0048067003e0a3c7f784a30efe5eba6e8c36b0f76400c6e8803f2017166c28a500386d61ee43dd84a71f86096c0018ff712aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2b620183fd047e06f40dd8f651e71028e18080c70ebe0f7c1ba8387015a1f8c0579205052a4da4147971f2392248474f874304be40bc65380a3262e07042ad8f972db502be05687e30602031c3af83df06ea0e1c02e8053146a3154004843b287e02bc470874309be394c1468e011b36052462488f70c822412470ca351d3e028e4708e01287e1d14125825b1892028a470d31703031924b9e9130815f0e1c063805d146a3a7c0298c55001202b43f183010ebe0f7c1ba818111c24c5c26f84190936314463180af0a6d23861c3837507be031c180875f015a1f8c02e8a3500a631543298009087650fc70088e10e86138c1468d9b029223ac489864111ed238606383010ebe1d14063838707be0c043af80ad0fc6017451a805318aa096c1258e010ca610eca1f891301451b260c481b5147200a20c0c053001210ec18083e903022a4c14690532aba1d0c2a18e01049650fc49380a28a874c5c32886e314c9060618081c10506060405f86c90ab5060618080a7022a41e40c0874488770c0412c818b14ce46dc043874500de452c70089a90ca6244c48688d31fa62382056c301018e1d7c1ba8387087602b412c818b14ce46dc8e48caf0142452c0de840288770dd401f90f5094e16a407c9369194102b606383750602150c33f8ca10876096c54084a71846007c120840307f602b4093955d14ca4f8221dc5430cfe0c041ba828d041610ea3afc7410bea17dcb9d8ae28a87031c2a1820b02ce10ee21d86de8a870dd4180829500ba2a04253801f0482074c0568402818f0dd418080c70ebe150a496c64b24aa1c4a2a1c3df070e24b406383750602327414a9369051e5c7c8e4825b15020024253961d184603d42018ca1047e06f479c8ca51e82150c4934c9d818e0e1c9708a80925b0e1c180892d0316299c8db91c92606385c0468bd91dc2019c3288701194124b61ef8387193a37742b0892c9bbb031c1ba838706022a0425392e1052a0a3cb8f8c230e824c5c07a864d0356100a64ec0c706ea0c043afc25f15c60a3402b820b003e10ee2538a80818f0f7c1c38301018e158421d875f125a000c002825f09c22b8c3a286372bc124b61ba8301125a319c146815900124c5c64e4c678e860974a66492d86ea0c04048811502120fe40de828d0e860ad23afc37504b2299c657808d02b2002477086c989be1d1221dc43b14ce46dc8e4802d1fa910ee3f183df070e031c33f8543124e23b2063c7e306ea0e1c18080c708761b246be875f0e82096412f902f262e44c4012897b10351d7e1ba83011afa1f8c1ef838715c61d1454b97770bea3c2caef92ff18ce16c4a1f875f1b46243441e892d1115319e2b085348d930c0439f874309c248545718ca100cd10ee3d78375060217cc4b886c900ae10ec146874502b24baa21dc9710f5e1b2402b85f30d9a1b4c1c3874304ba002498b86490d3210ec20c4adb9bba1f0a371c11918cd1b262f986c912e20dd41808295051e5c7c12d825f00124c5c79c864d024a06ac81f40c78f5e1f8c1ef8375070e0c042a186e30be625c436686c91c7a0a3cb8f91c904b6097c0048f39024a03f40638ada9c7b0e1c1ef86e30be61b244b887e328e21ebc18080eb00ae03c472d874304ba096c12c828300120254b2285d11b363d0471e8ddd1e722a2c08d4f398be600a46cc8f389cb71b8c4b8805701d61b342f9838707be1f8c2a1837506020a343a281591352002420886490c9a1a6c0c583431e82312622489128dc71b8c3f183df06ea0e1c1808c491cb63fde2f592149cb72fac3a0825b04b2097c72d94a92261396e3a1874128e20094bd8897b22fe366c7a08da31c7b20f444588d7118e0b5c7db4c49994227ac36f46e3894a126c71e86e30e821d0c624902e8dc7007471e80270da623d40f786d70936006c1c383df0f5e1f8c18086b515c6019c01692ff0dc538f61c386d70da6126c00e801b0fc61ebc35a8e1707be150c180800f234a31140f780290dc61d0c12d8e2915b7249c7a046e386ea2b8c146977700ce05241a180330e8a57442ed8f4108922f5447343df8d02294a1c3c301070e1224252849b094e396c1ef8375051a056400485f509b2106428493170dc64454529c7e714551b8e18083751e4a2b6a1efc387091212942538e5b17d60c04529835f1c7a001c0c281590bee44640a386db0d36471c3a284d709aa4a2c00781c907de0f7c6c48fe50dc5396e02d84db0a1d38f61c38489094a2fac00484d9137a1b6a70bd2ed236d1b8e3718f4094a70e1c180828f051a016c0ac8a5300112b6e340855e94a70e1c26c875c8dc711249d84489860237344f68e3c870f0c0412e825f070e002470b848914a610bc25286e318460184141904c94a712241c38e1717d61b6a244c3871c2e097c12e800906023f245298beb1942122436f8c230416018456d86de94a70c0421784a519421b7c611820b00c241321c3c25904b60c0432986810cfe0e1c2528ec520e2294c6508c2328520184833850521ea2cb47a08d6f0e9257b472d961494a73fdc52950718cfe129421a86db20e2356c529863d00c2003c9f043878d020e1c244c49b094e1222843c67f0db60c0431f863b039208fc815448984be09743a187410012106498b9114870f19fc340825f04b2096c12e8743060227b41c386db19421b7c0048c230482) (ReplayFast.packedGroup 6 0x22ec3f38a3319c623a435a85a70fce0c3c6618c0f11cd118e92d87e70925118619f8c4701de007a222c3651282338c3f387b50da612421f4c24d2fb90d4e0169314854742a4b6341f586ae2efa0d4c2f320ba059c0d1825920d62a1c049852317b5068e12c82f320d6008c08a819721b9029e82e82592996068483580a7005a577c84f9035085e18920d0c5eb15ea484c31140818cf2067433e80810f06155c2a988310016068445482e514da2da40a4912727e506862ab88310cfa23a40ce815510fe4fcc3b582d32c4a06940a48d35112a29641ce8f9111e105562ab87830aa65dbc33e8259224e41ac30e852318b10536af7812a810319f40ce80110cf20d4c4788e51029a0c1452f808110fe09647788d9f02aa05d415e82b9191e4bb4146828f02c21874aef84df089a36cc29941558cfa0c14a0c8ef104b223a447887631ca258943198efb087a05540b0861d1e42002426f84191a8614cc23f85d682ab449c6e093fa810323a447887630cf205dc13685ff033a00440bd84451eb218cc39187370e7206841188235010220c400582d3034a01cc0fa815481030c1450c8a5f11e23a5c03c8d3d1176020402084ef08c213ca040ca5f060a4dac05e8129024e0fa4037808101b20a8c4b68894834323a4478876302f618cc21e8f590e721cdc3918305143223bc52f819d0022068416988311d2e01e469e88bb035205240d1846308ce13aa0d4ceeb112a2c3c151834700de0a343a18536834305ec3b181a713920684005839d029220c47758894829b0d4c4788e510cfa23a433c819d115208e40d4887f27e60b340a68f58835322a433e819d002206a21a9c67d033a004433c9529115208e41a9887f03533c6c12c82f31de220c40d48149226e449a1a9c8a911d2067414b876b02f60b3440b93ed0342096c2f68aa10292137c27093f7001206643fe404b8ea2133c2a6835309d6430c02580451f51287e2718a1e985f07acad04be590fe2b565eb889494834b7c0118f3e82af055c7ba9608938f3f8c0498927821203f2490c6b716c9244e2fb818f1b7e192a322c6450a6d2386311862102d2290215ac5eb152e359415a482b905623b23afd16d00511cc6105816c8d9725eca0f46c98cfe3fda15ac2b518cd19063a1901488bb17cc37f8cfb1fe509c62f980270e0242920dcc1b90d0209c49b283d108ba13b62f9849b2396420a22ec1b904e24d9418086810f1617cc1c3845d094a13b43a1825f00121064228855c89db1b3c00e801b26ca17cc7f7806700662fc222ec1b904e24d941e880a3070e0c046f9845d051a3bf410586e488bb010469e86810f1614f412f806700321b945f5841b09da22ea1efc90f23d21e921e8c68114561f942ba85f301460e1c28a89a917e21d140048f39090638a425392e11be509c60dc85f301460e1c18086b506e627b4824835f1e56126c13884390e8a139436589a884e30d7c1a3939b039623ba0dcc0a3070e1ad40568f2b2736031c1a389ed20920d7c24d81b90d0228ac6f887e507c646dc65482711b36476c47887c703965692138c6810be610e472987448373031c1af8347070e028c0568f2b0d6a06e41388e4f11d909c61388c49121509c635a803f273652ba0dcc35f068e4e6c0dc88b9118a1e4c3d341b983724e6c2a5890b039735743d341b9889206e422481ca83731cc46ae88f9118a37f49b140c78602031c02981b90012097493a41cb84e2271a0dcc1b9018e10440e58283137909c64908c491185072e0dc844f1c2e103c2088451018e028c0568f2b070e0c0413886e70dfe1c0c31d8647195200a40e781cb0162090450b8b4f1c52366c8ed83de84e30c040dc80c70be609c4325828d081e113c00385f301460c0412d86b31a8236dc3209087047e422a138c1b9081e001c0c4911304b636da0dcc0c700a60e1c05180ad1e563a7c2f9830103721c040d88651030a002423f8ca7051906e60638053070e028c0568f2b1d3e17cc18083d10c9219443298681031206140dc80090d9200a4b908d43076e14f413889c723b6244c47043d19c2e031c1c380a3015a3cac74f86b50dce1a6437f8703005217cc18083d1051a1d0c6538bf687a3049c0298041273617cc1808159050600243a290b70996477426f8ca90ebe0fe41e8864d035e5c8429e8d3d09de11721e8c38b0d020f423afc1bd187d10ee1d5833c818f17cc1808295018e049c21d92cb036110ee06381270602028c0568c2309363cac902971f070e10ec013870108a640ac7008fef185d10eeb8f83010be600a43af8703047e06242ba872b03d20fec3f4803f26aa036c2e9931709c22b54aed40c78602028c0568c2309360a547959205169e0e1c74f85f3087608fc0de81ab0376192c3269255016e030437386ff1c2e00a48d88529018d10ee1808be50875248662488e0836319240d8865091c323dc80d8c3c8ebf17cc320872b005110ee18083f92e3e10ec1474641a3a608841d58028887700242f9825b04b210e465391d3262e1acc37386ff018f32a406343d18f8a0f421efc7c307a324345f988c6818f476c057cda911e102b600d801906e601749b486e481470c041ba80c70ebe028c36989710daa04a402e9357052a5c7c8e4825b04be002405687e30f5e03f405783f9247204441e880df09061caa057c23f037a06ec79c810f016d)) (q (ReplayFast.packedGroup 6 0x25aa250c5eb0612059c2c481d3040e323a1e8ce3713cd0aa61828fcb0a2a17ac7da800f0f9225440b3858917d631141e889e71cee54149ba84a10e25014e02988bb0ea223ba13fcfa51e55014e0ef80530c8a19f4341827f00f200441858b870aae1f9c3f08f1b0552272440a85971666258a2cbc05d0b2d27262f686cd1e3a386c4e4849708f21fdc81781611bf9272638f87210d561b9c481464580a63ed40078a530c8a0bcc4e48167195e0dec64749c99392191454382f300a63ed40539419206a06a24e4c64500a61f244a88c148c8b014c52987c912a23ed40078645139217ac7ba9015191f059c7ae4af991e2225443f89f9ad7e30aa4e4c0531f6a294c32287870fc2003c0ef8ced049e0aa2448c45126a5191632285eb03be0c2440b464580a609fc3e489511b8a2242154d5650c8a0aa2448c27f0f920c240ef89e70c4a101c78888168f93001c2f897c084ff09fc2f8825d0c1b0584bb7877f1fee0df451a89f90c4d09fe0ef827f05860c1417986830c1a302c42687270e3e272443f460d8cfa23a213fc67d0d0609fc3068ef115d223a40ef93708c8b1f046d38af884ff014c4a8867d03be1f243a2825f0012224413f87e10efa23c46d38af9142a191257cc71f0e42511213fc25f04fe2be414092e10f752be614a8af906fa28d43db427f8c3609fc3dc4af9852a3c74824842d0c4d22461ba87e715022ba4970861b05291f26029895117b5014e44882f304b2014cbb787c90cfa1a0c77881a320d6024c01c87448f932244029855d150d014e4488af905e61f2482e8c8f00ba014c51a80090bde3dd4310842d003d323e179905d2f460964b81828f00221ec45148a3f016e042c68b4a2980fe40d480980088f9322443e487c115f2096417981df0e3e1c8433e868300f2366c647919103463f849b5877d140628a2647c1df0f9222441798af90cfa1a0c03c8c8f06fa28d478e8ef10516014c313842d1e420022647c7c11b363bc412c871f0e420a347e18fab02d205840048745191e28a257cc25905e60dd43f38a0f2392281c686828d0cfa058457c855c912322441858da320f30dd43f38a531f561ee26d1c7c90f82077c6d3872129b2224418587c90f82077c2f5867d1eea2aec82e90711e22295c2d88d9b136626a4890815c94af1c7c3908caa9123077c44888050f92077c3f3951714061f046cd871f1b45224643d81df11221f241ce872129b2077c448839d0bd619f452b88d10d9a39e41948621209b5eecbd8900694af1c7c7cc47c99196295c33e904d0f925e8a826c7c9209941c62f581670b1228d43d88d36a09b295c33e8abb1456077c4024f2189ce175252bc1df209a1f2450188f11e4240fc52b8a1b22aa25f408c85d2a09b1f2450197a30ca61c8c38f895d271140fe3418b50a0573bc45ed501597e24c5c7884e318f6e38c43dc4ff78f721eec51a861b23ed3ea602e8fa89fab3d644234fc380a63ea6178828e9d8f3b1c3de4f9f807e16a27cbc40713cd280e7e186cd2086280c4fc80fb12c53dd636c85e09ecb17ac71f8f111e96113ca544f4189ce5f2a79fc5eb12a2137cbe04f3b80de3f4a790c7e11e171f6c3ec972f1dfb13042e94eeb9b361f32739c7e71a1939966cd8ad29cb70c246754e3d8cf238de0a48a6c9bfb25445504df392a22fd26e9cdd300ae03241478bad01fa0c14bd54ddd84b6097c8c291d89ba70c2c9504dc18d06003cb7644298dce10a26d4c0f104870ff4201821b048515a62f686cd14061edc07d801f041215a47394d9f8bda1ac4bdd8d33135e119c40a4d218be619f46768e790d9a077c4d786210f7a54142338e98994b1a046f84c9d8da61edc4e184a31d35323e003841523b1319e391842898c719f44cd4999abf256140a1899898b3001c2fb8e1c98ab185c2874c518bda188431197bb1a66311e80384bb0d5930fe2f68e8f154238fc1348d68977f371c71f4bbda4aa193470e94a929912dfe33e911f140916f601285bc964b096c1a14a739a7a1e924fbc73f0eab1ab425d86b08d871c0469046c18e7e137c26e86078d5a1acc24d84848877096c69a835f060a3304147833d08760d0c1d383a9005200bc07597771dc6036426a85530a6e347479d4601941a22ea279c2f5148d1106251850c884f0ee47cf426f8ab20c2c03080bc84a31564188878a82a70bcca6d8c1503be3ac47328bbc8267009401383cc802f239c2ee88f10ec6351c3aa84cf0e7a19540ce84e90456310430381330d861b0400b8e48826706742ee8755099e1cf41258655084e27dc30086c30d82005c279826f10cd005e099858d11e2054c00b8a7304a2110400044f38eaa181c27981490082445a248c2692199119e08185a703be219c45d85870206169c24887e108ce236477f84cf164a20c4026875916fd2c9647883130aae2acc67585c10ca6239c11588e90ec61774137c7590e7a27dc13784f288cf040c2d381df0b0e119c592482786860cf408883ce88cf040c2d384910fc2119c5df826122ce303c1898826981f366c47488cb11b23bfcafd4bbf8206169c24887e108ce366c46c88a91dfe38da57ac4e713b9296665087b8943329ac4a1873794d61f6c9328dd28923124445d4493899e2362248c1030b4e12440ef858711b2133c433875909de13ac026822b2b4620c2248c53d1eaa347a233c1030b4e) (q (ReplayFast.packedGroup 6 0x34f439b88ef10ce36ac58f88a8911b21fcb4788ea8e6f254493886c0886f138426f84370b9e17348139638886f20bc26a84dd0e861f6c3ef87e11a7a10dc7ec88ef130e1cda21bc7db09aa20bc0ab84dd0fc234f43ef84370e0a23bc39bc8671b56122e5d388a8886f137c3a18457131e023c871853882af25443a1888d0e6e3ba424591bd0052055c0c88fd882af223439b8ee90916055c3f0882f09aa137427084df0e7e0c5421b867d1d56279c29097888917138426f852b0b9e1f3c7b7443791b65aec3c98d3d00a64d546944157911a1cdc26a84dd0fc2169c69e8ee9098e20bc00784df12a21d0c39f868120fa25e40c28157086e14ac8e391bd26aa278c122848b0db607342548cdf003e28540628344942b014c64188ee911b254439f888d0fa22c1c50a8b83830a471a583d1b308a62d2250ac88d0fa2285426e84d50fc234f43e9882f09c20c5475596bb14da250c1e08453012214e2536c05314333574b364a158e7e1df42908648911b29ac8d9882f111a0c543c3867d14323dd245cc24918f63fda446c9510d0244d44bc482f8fca368c44644af905e22e4432887d095e212a4b1cddd10d1223644687e509aa014c26e84cb11d22364433887f1dfe093450a8dd522b2258a50ac88d10fe093426e88d91dfe13543f2805309961f6c8d7915d12c73214475488d8fca281c28f97608fef2e7c475460d8fee124c35a867d046618343f3888c8c1b1fdc35a873f0e86254426a860d00a61374265867d092608cc3c4888d05f223a446c88eb10ce21fc77f968e911b23a4454895d1f6221323fbc73f0e86254426a860d09aa137c39f82330fee1edc3c48aff0c4e052444682f919c631bc41888bb10ce526c426488d8ca620c44548a6d10991fde33e8653092608cc3f3877f0e1f13544748743106222a445d88eb12ba219c478884d1a8e347c02682db0ec638e443f87c507160aec0378c94892708cc2f686cd07d219f424980790e1e15a43f087e70efa206c38e895109be138444695050fee34cc4fb86ad090a1c5400d8499004608a406c868b2eb1223626f89510d9a3a6c831913d15fe323440a481b8d9a17b48a38e9b1daa1aaa38ec5330a6e045c6cb85d709721aaa387c49307d217b40ef8a030fc21dfc3be8a152ede25445508bdb0a6614dc12f903089270fa433e86cd0aa613540bf8aa10fc2124c8258de31ace077c4b144938cfa17b42178dff006e0024131814301221ac4356802328e50fa636682331cf20fa4248855309aa1e2c550827b02722fe44d580e318a112462f686cd0c4239e4676950503be3a621f4c5ed0d9a188473c842f085a102467681df1b3d08ce01888bb0062191c03c849300621a0c6f88e730c8e08cc2f7800f0922347c26f8053106222a4433804d05b613c420d86250292219c1f48b8310fe30d4a0d44918d06093c1848f2888bf17c497a423388be05d432388e9046631dc0c187e112a20024478865f04ca1d8c550962484671a0c018864700f2236477f8e73115223a422f8df10b1a21fc3b5875908ce08cc92b84910fc25d744788e791c41117e01886471ce61a0c6f8845f0e1e16343ac470f9be20bf400781d125be086c6b091c50011179e2f3973310bd16363418df10fa9117e40d85f10012117c119c03108ce495c3f081df1ce622a449888bb11e221fc1198aaa88bf0234bcb42338d0623c432388e9006201e446c88670bda5afc73988a91be220c447580530b7216ec267804d0cbe153427784f1098a1634119871d08be1c3a40dc0310d0612448e74647806217ac3238491103641f4004481b8c8e251c0ef80310d06119c2f58df1000e137c2288d81186a483c446881a928f1f8450c488d8bd63484366842d160e4a24254481ba0721c4c012881a8c8f17ac73986831be200c4323864d1c32483c4a3897902ea25440078ced094222a481c8c6f18ca00249a492bf1cb1191e323868308a617ac5ff8df1001e290417e803108a2279c0b3875998de3b22323c0310bd61a0c22889e702ce41f44a880091be205d40c58647035a34147e487590fc21d14248824b111a396643f85e7156223c2446c877116a223472c8c2aa07337549ba502184b2097c98b8c88a02b17cc7f286ff182204642e98a1b1b7212f45a44c5d8eae3172809c55316593c6678c88629b170aec15c8d8b0006065a7fbc7b9191a38c2596c5330a6e2cb408b91ed0a193f86ae288c69fa3093416397709f1f216c4208879141a209246dc87d11b6212c432882f1f1e22e2243c8611146121c4234fc39fa2218a7d5c053189d121e5bd888e80d301a42c1857f0972121c2fa8c649f4b1f6408c87d68c03219c42686011061022604480089eeb219c42688e711523d765bd88949de741b4463479d8f3a226c3d088de91bb134c2ae48cf919e16d446e4ed19da2236a4b4c68112d138de3f290f89bfb096c1b58fa7068600bc07587ca9bbb27144304dc5986e211a6d1d03914d65c7439b4a4b84b20aec525810902991186253904908c134de77e87d89a2f098495382b8993b1b9c68c4c8fa1ba40844ff4c899de61922634c25d1bb92cce1838d3695eb2f6c2e489512b91014e02988bb0e9623b252ccc890f7527261be8a5880a7014cbb288ba92d745748af8c6900511d6667f8d208ad332742b44645827e2bd2029c8bb0eb2014c43345978fe6) (ReplayFast.packedGroup 6 0x81c0e987e70ef6416c6be8b3b0302205a0ecc02b258e1564007859b09ae09a47c295d10ace1e043be904b0fce00fc3d880c30c5207643bd8d87050211dc3a28009028227740e78c8f18f107662cd84d72ba234e45628c8d01973cdcb7d40c381ee0824145837e80572afc13485670fce166c01f942926c2038c63585590efa1e047f1800f005610c44db938d01961ec478e80ed06fe267c104820502be1d040e9906b0185032e01f859b26c226dc9c6842f001e50a426b87bd20fe28d430f874501960a540048ba1027e073c061c81d201a3e32015c2690b364d8426b8eb51c5215f4304859b09ae09a4a1480e31d6a15f42b38c6b1c52174c25e84c10fce00fc09984ab0b624d842ac8fe30f021df406184e912f636043a0907f1dbe0aec3de802b068e23ac01f853d142a2c644508aed28fe07644454abf84d23fd42b349b78b36135c21784310bd638744cf8745027e11f6065800884d3166c4a088a911d611f42cd84d7007e2afc2a98559136e3e145688d391b263cdc2ec91bb04d2019480f8ac500320d04be581ee84d3166c0018268958b019480f9750936f290455f877d0aa61e7c2cd84d7007e28549b080cd01aa034c4db8eb50afa16c46c985d326ea12f49e293a31b02002255fc79f0b36250423e84d7007e285428480e308364d840668d39136e2afc5628af7163a00c475a857d0b624f1258eced30eae1adc62093d895ef0bfc61a835d0f152b163758869158a20fc018940a957f166c26b850926c203344db80d308fa03543cf86eb142a4e8ca8380090b6217d42038c350d961a0455f883f158a21a255fd6f91efa2d743b38880942b285401f893128f129b65d98aec936f10c451a9258830300242fa84d7007e3e140c0840f053509a626b803f01aa09a44db8f371b2617648dd8442948300fc805810315ee1eec2ac89af1b963fea50cc3131a0905ae3ed8a6902d650ca231c7e1228a338c1d684a708c52856498879c8d830d0cac281ee8a5f495c64886d9208900d613083bd0af61f64260972f0e2248741118f01068a0dbc01a80d8875308940cc4017837e02442ab84d500a6137427084df12a21d0c265873f0d8218ac00b953d06223b9455991db28c25e34433860d0022313c4469401112a02141d481eb005206640a3861b13ed06fe04889510e860bfc2978ad90021005e0488017037e0044297887e837f25443a1831315b221fa00bc6c10122155c26a84dd09be25440df8a151eaa18343f088bb002e236250ac1bf09aa1b04048855709ba132c14b862b00a6236443388a91dfe223450a87e1104623c250ac7850ad21a22411c76b2c791fce3b5862b10be21cc3f98abe8d8302441e88ca511d114be2ab84d509c20bfc6d043d187a2135426e88d910ce23a44548eff0a5e34f4411452f81220044426852f05fe21fc43388a905b2155c26a805309c2137c4a887430e7e08e4360867d140a0fa44f387e12eba04dc4788bff24aa1d9c50a91f9189e0d1c19e88948d8322a411c867910fe0b6426a822b11ce054436094470bbe23ac50a88f10fc201ea50ac39507a91b0645484d500a625441a38349112a251c78288eb185e334c0f581111f3616f4360452f90ce22a416c84dd11b23bfc048855709aa014c27089510e862acca0087891d560214043852f0456239c11c887f12ca23bc3f088f11e0a1d9c1ca88eb163a0f549658895068e36f40f5882687a3024426a805309ba54f41888ee51a7a23bc55988f111d219f45d888e68123135427084df12a21d0c39f83d1106222ec433804d012223a4387884d05be2834473867d13ce5d7409b864d0a421e143c587e707da0f94477833d12f33bb444a470f861e25e2048c4d51176347c4338831009a137c4a884cb012218343874091812223c43b184d51176347c4338831009a351c1e8805309ba132c6278895142a34f42774a15899620c426a88bb109a283447380530f6a124c1d3888c8e1f22ec029870e93c705244f3497992a225e429085c08c1b1a0c22f43d190ce024426a84dd09be1cfc45488f1106222ec6a3882f11de278c4268679141a239c1e88493109a19e4048860c93c7137426a8091115222ec4788d471062013468f882f11de014c26582330e1f08ac278460d8c1a19f43c1870e905f45c45d34823974e23ba1d4c1e507521d661a292290679147e87288b2895f1d0c39f8ccc886f46e441e415782ae20a464b882282af055c16f82db1089055e42f82e5107d024626e84d5105e055c0488437095e147c8d983bd12d617347fb87d70d6a1b9c3ac82332aca236ea9788a88eb331ec124451f8eb224c428f475982ae135441784dd11d2132c04884370a3e250c8ae8053111a219a28fc4d5105e1d62257c82f037f135426e81be886f1f840dfc8671a7a22a44778ef7174d02460ab84d509ba132c21b80910b9a1f6c96e87e10a3d024621b8157105e135402984dd09c2137c4a8874309961cfc22b81bf0fb61f7c3f08d3d095e14e40488ee32e5e1a2c50c88ee895f1f8400787810efa236c38884af14825d7409e81d31ef20914358801d090912be0cc88a91a7a23bc43384af0292051c0f58a6c895f3e4c25748db8fc21c1c28fc8ef11d2014c4338dab111906fe21b882f12a21d0c39f851f0b9e00a446d87d90f0a1e246df81bf0629236e26a882f09ba173c02987e10f9e)))) (q (q (ReplayFast.packedGroup 6 0x74c0a4802b11de08b4117c66b11cd08b64758b6111cd05c6116803f005650c4b5f8aad11cd01966a7837f08be003c2a986810056285424d8c59049200fc4778c59001e50c411d81cd19be48ac0b8801900ca1d042558827229e08ba032d43111de52dc70e864d000a101c03294c31f0512ae01f802719521d042fa8cbd08aa501c601864e847708ec1228027043a399ca46423b901e00fc654823b040a24b43a08cbd24fe501a124c68105fa092224dc45f1a9e0dfc0ba818b10ce00fc0158553142a0b6c24d8ca9095620a487888a4895700fc126829f156235b216dc5e7104a216c16d8876893722246e4885b126e21da243c85f072a21ca22fc6810f0a1704187802b07af00fc3f541d989ae07642c2918526290dfe2ac83130b810de626e8557010a3f7a1bbc0530f4909ae34082fd2022003c124cedd1612080c0b8422f90be178c439885d248e218a0ecc4e5000a0094442415399521f1202cc03f08ee0162033c74100770974810402b82a6019c2cf85a1136600ac03c803f0a2a19f42f586d90c42057c4d48745007625ec898840715fd00ee4d4803f0076101c4009130807726a411780090076161209fc40307f6042c7fc407f8eca232a034c5351e5e02e2033c067005601e401f851500d20764808813f00fe004474a87450d02062c004896924aa103c58041d98056019c03481d905fe01e401f85150e7e1d0c27184e50012064415e82b9010609248d481332d3a1f9c72b92c0849311548fc8f6e827f01a4033802b00f200fc28a901100fe1d1412c813e80ff0bfc01f87410bea3b8403f82bb057a4c8c31c82251f920f3209fc069005601e4808806705fe00fc28a8e9504923f2409f857d12f62c0209fc13f00b10926034802b00f2404474a80090e8a019c0ec82ff007e145433e8c7312be09ac3be87bb049228741bc89c3087109aea008cc50afe4354a2b41d985fe01e426e953d0aae3294043894b1f0e2acc00894010c6e3a52034c067005601e401f851500d2137465281530cfa17ac54b8fb52a22279c09c8f4a82a700ac6a740698056019c03c81d9143201a401f851503021f9c1bf406980ce00ac03c81d914321f9c3408e53062600fc28a90710bd6054c3a2826b0076160c09f806883b300fc654802b0a2a014c1bb951715de1f9c57d86b5150207621bbc03f005614541bb837f9952369c93f4377807e00ac029890910b219e41bb88fb0d46276a1bbc03f0a2a32a4a6980790cfa17ac59f87c92a0a26a4644857d097a52a2033c02b00ce353a0c0c181118d09a617e85c083e32a0c45a413f893624ca033c13f00ce13940158079007e14542f58e9517e21d1401d85830afe01a4405801b18c50606a3e8908827f019c272802b00f200fc28a80532a2e2bbc3f38a3319421eec5408a1d1386160c21c91770e8a06046378ef3027e313c44d8ad7111d04fe3b3813e83030be468d8a0e827f3e3c4404067805601e401f851500a6060477080672a2e2bbc3f38a330d6a32845408439199204fc3298fc32dde1d940eccfab18c104fe01580791dc2060401f851500ce545c5778ca108721d1427180090fce1eec664837714662a04a728053141e244c65481f1028e05d462783d680cf00ac03c8ee1030200fc28a80670cfa04fc51a8439133e1ef431187452a3e323209fc02b00f2019c33e8ee1030200fc28a805303b209a4003837f12f649542be858102ea04fc0c8975d09ba03ac0768ca91b4e0a4c62781571c0621d21bfc02b00f206040338269000e3b8433e837f199204e44f3437f830200ac03c806704d2001c80e42698cfa3b8400489a91c5215f4365897b08a2174a0ecc02b00f219f43238153135238a42be897b0ba5054e33e800708bd019e01580791dc2060401f851500ce054c65087bd01da16042c1902709ba138c6c9800926ea322c6518ca91706524a0a9c03f0056145403380791dc2060421c8cc90e8a054cb0c81d909c6524c0048ca9194650441e64153805601e4340803f0a2a10e4664874503b226a447a81850e26471a033c181005601e401f851506fe019c21c8153050209a21bfc01b1942361a0a9c181005601e401f85150872054c134c00909c61d720a9c18102a5076601f80231b262d6a0a9c02b00f200fc28a84390bee054a0c0c02b00f200fc28a81d90f7a2bbc0c08059003611dc6468067001240bc1348281861224f2134c03f005601e40c0805908ee00242fb81d90f7a14545778c8d205e054e664815322ad06060ec87bd068e00fc577802b00f21454340867d030209a4473949302ae52d439784870d6e4e72134c1d90f6e1dfc01580790cfa1a043de803f15de1454134418183b21edc3bf802b00f219f434086530f7a00fc5778515030209a66c3837d08ee019c004902f16b2277466494db22ad07660158079007e1ad424d80590ca61a0433e86df194208343dd877f13d61f9c0c0c02b007e145402988e716ea121a02cc0590f5a3b7c11740cb88a2360202cc4bb0e2619c40118ee11b3100ae01f8a1509d2135c2cd82690ace00ac963904b1f0a15643be95d103b21ef40658a350db2018c02c86590b62364c9ba8e6d278a29b448440cb8b36135c134802b1f0a57440ec87bd09364b1c2ac81811a72032c562418180564b1c2ac800f04d2159c3be859b03b21ef426b8f852ba2126c36f820b0f02) (ReplayFast.packedGroup 6 0x66443d88f58eba014c69e81ed11dd21ee0b08146909717b423887450f1641744a8855d0ebb35947834471835217b47e282170da23cac36786cd0d6a48ec9ab8b4507bf014c69e955b03db35743d241a98bda015c3a28fc50da21b3c1798efb20b641740d1906b007206a4004923b082a07b41e18ccb15e907b60f680290e0a1aca02bcf2b0d9e17b4238825b20be48ec1ef82f316763bec1478057035113962da887b072a22921efc5ed08e21b3c82f83df09ca37cc10b8f2b0d9a1d741c591db29b223c23aec8ef04b6476c35a8bad019200246c685d980a629ca272c25b0bda07ac0b08cd3286e209a1efc5ed08e2096c367923b20be1b3410b86d11e561ad45b78305051e244419f838b1a7a5dbc8ed8bf512a213941ef44718d9a085c8ed8f2b0d9e11c403188f10bb22dbc18289ed0e86096414a94610c3e359c2a98d9b27e1176623882171e561b342ec825905e63becbb945d991e2476c6d387eb29b217162a984d51c8e18646b3447188e209643668d230d9a085c35a805323b629ca238c0530d9a085c8ed86d11e561b3c35a85ed1f8a11c477d905b0b8a27b49ab828f1a7a015c0d487a528c2243c48095a52b221f122e2cfc52ee611c602991db060a0bcc70d955b0f4a1714238858b109619842ec4471a8c211c22ecc84b1ea2229a2e2d373117d16ae201875d07f913968ed94d8842f1b4401f80d5113613942e282170b551716272889b01aa00fc3688f2b0bda244c33e82172a8623d42e281b9060a3aac82e89a9001230542418931160215740088d830bb20434428c0f9016d171636880d51136139410b867d122600fc36687eb0a2a2d8a272c89b01aa00fc79586cf0bda2474a85825910a2305427284e3001205840c893fb23ee416c0a382f10d421a6cb0c85c502660b02428c6cd11de075c44d85ed123a542ca0b825910a223b248ec89b01aa1b4448e893d1266085c72748518e8e2934a0982c30cee485432e8850927b00fcb29493391360354368821700a62a94476491d904a226c06a86d11226505c476891d0f3d24c62719032923b1d1c853491389ba17b4489848320661144b7094150e55244e2f68cc90baa40b2484ce951d22002247ac4810e0233ec92a489b8d9a035435a888f9f7a23ba442c55911d9085e10b84d70bda35942ea800891035bc46c7889e88e3223c4638fe1117e5bc452d421789ae120c2178b9a81ab035410b810281ab23b410b88250d9a11c4a2980d51e561b3c35a85ed110a22043ad9453007e16c444d88f5046e52fa47ac75b0b62033401f9525046e590a44dc0cd068e30bc01f889b023223d44d885d900521374527899891eb04641a388f52b0a00a451d895691eb15ac19a89570d6608a4b70489b868e23d41a048859e5611c406a86cd007e514c3f48217019a0e2c442834706820cfc350874304c2160c44d88f592ae07a4b70489b8586207448e488588e21b34a2988250d6a220649887a6842f3cac06686d1042d209636688ee842f135c9198583090607ce4d58aa081ab11c479580cd007e1b4436786cd2a26085c06a868b185e496c07d857f0b0213742409309104a222445988c511aa07cc4854825922e23b452a887e81ab3cac0668a1f13561b4436682a301aa002482480f909ca3692238cf2b019a1b3c82f8c2f04b6538206ac2a3135212042c280ef01aa007c23880088f970bac4a4405b81f232442cd805b03fa1f2a40ec4a707fa0fec07a8207003d2006982934c8f5b43d425387b88ef71d0415e814120d51d7610d92cc8e5f018487a8303250e48146484713810e0bfc00894191e36500236dc05f0b3a142a137c061061615640088b43175609bc08486db0dbe02647ca825f08623c9456182908dbf3a5c5c346db84de0c2c2ac8bab021229f499d80988d470184aba46718ab21e2a323ceb51ab640243554609adee00222f3c5dd18b916862a1836d136a37822a1c7bb0b4a25520a8c1510eae2e62298c5f30dfe3f9460890151f4a0efc3af85d30972277a28ac67d1bf22814ad1867d0bd6156455d84ab9eca38bc5de449b8ab21e2222fc7e10f090fbe00384511e210a6e17f808705361d0c564895085370bfc2ab8e431296114c14d811907de1d048d3429b8e1a0a6a1f7c5571296114c7218119234e279413182650a850ebe98183b10c9a1b2c15b92e686f30dcc1fc429ba62e14c4651423b823250120d8c55712ea01e41bc80651a3a15d4014402d80f21e2c26b802b007e285486d81b10a12161c0168909121e08ec439402d80f2135c3c590db0a12161c286802b007e1e243f58ceb0362194c14d802d038653e4b708de3075e47fc0ba93b32cf6565a016c4d7148e00b4847429b8ca6335a11dc6b91afd06c603c84d70f16436c2849233005600fc3c487eb0f3e0dc40b48b3b15265184b2c81c283571a24032c059007e00acbc640599a9e00ac01f8a150d020dfc22f800f00ca2d4418491a528621b6c3f58c4502e206ac0e98059068e0d7c0d8823b120e22241a7889e847749e447341b19212264c47d405980b2097c60f4059845a058c91984d7007e002402c823b1f06101c2be9375036108ee91984d700c6141400f895f098e587a0d5c4d7007e09041f79233045a24b40d5828d172e0a548178059053508b63a08c1f1dc105c658483e7236d01963408d4f06fe003c032830f02e2)) (q (ReplayFast.packedGroup 6 0x13639f874309aa13844a884df009a0af415d81832eba0ecc035864100223c6c304406b92a21d0c02682bd05761b3c1e284e10766060c26a81bf00d604b426988ed1056055c3acc05312911b4679589f68d9f1d0c02684e1057a254426f975d09aa1cfc368828d0d9d1b463a1804d057a254427084df2eba135439f80f705221b3e0df8609a4c2279a13bc82513ed0136026895109aa021cbb781bf011e021c813895109aa09dc3ef90fb257e219c02986cf05c6251430446cf906a5584410427792a213541d983c31dce20c45b58a9d1646217a026c95109aa021cbb781bf204e023c02984df09c21d0c41c88c310de1b3c44e804d04ee22c45e883b3121643ec77682df10a91b3e01f8297077a354c3ac460990d623fc45f8a9d106917260ad91d68b8b0c041bc43a5804e008c2e985c8816b1b3447786cd042e0e8c69e86b501690e8e04c868300ae085c36785ed07460e946f885531bc63adc2178dff04e644dc7a98972874b015c10b86cd0d6a0e9404c8217061e2b84607459791d2232c26dce9d11e10e9646c8eff10ce453c47743a381321a0c02b86cd0d6a17b426d84d90012056c31284f719d60c3c47788671dee453a074c7c3275a53f204cc0e90d9a3cac04c83a3074a165c10b91db00ae17b43f585c510964e346cd8261186a363426d860881d31b343678f2b01320e8c1d280570da20be4ab280e910ca207c4809591287a319c46a486589aa154c6b386190f15212e2e288ef103f59ec40f40e985f20e9ca92925b01d2345c1fc4597813223c2243c8e52122231a1d1c3a301325184366821723b656c404c956528c2015c24387230ea621cc2cb886a890f026436683a328c2085c8ed80570d6a313c4788a730f8e085c7958d9b1d66154c6b38619187e22521d2c099042e1b3402991db0d6a34f4be643a39e56026402b821701c21b3435a88ef23b623c4433884d2aca1d4c46c88e910fe0e8c1d287a50b1e121c3fa86fd12b1121e11a8f4e8643121c42d4265821603f212fcd1f1175075643288e3179a229a0cccf4b081638fa097cdd50a650266366821701321ad44778d3d016b014c5dd88d881333cac2f68099016a44dc26a855304c6075205ac0990d6a17b4097855904ca1d0c26d84d909ee00240cc80b50efa1e0c12f87d70fb2408c04994f109720ef494c40b58012015c10b86cf0d9a17b47b9862502ae052409b80b483331c1c38291b306423dcc0cc43218efa1e0c6c587da84cb04bc04c80570da217b461a87451d220994004842f1c7e1df419087050d32116c702432193021f6423f91b2825f026479585ed025e1d1474881d59ace09946b4412f8d9a02641d48057042e3cac35a85ed0e86136c26c800903aa186427d84ff0f160bfc0cc812f077a32d2097c381138e0c841e2812e86431d0c3ef82c1253212e480341d581320ea40088f2b03aa017c17f8dba83ab136426d80990752015c36686b5064207521d4c7e5140d0c8626c84db00121d0c477819904be024c60b8321077a3ef2190c7d90efe37ba12fc023078a1f643ef877f1b150666ab2819883ab0024ab28057042e1b3c36686b50bda3dcc3128157029204dc05a81998dce236a05ac6b3090a12e495688ef10ce27ec44a4099842e3cac36785ed013244dc26a85531ace37fc2178037001225cc0a191cb12de1aca04ccf2b00ae02d43f281d50ab2017c008825f033203043bf881726ee30fc26d84d90012026408a868a84bf1b34795821700ae02d43f281d50ab2017c35a80f501e603a4288850b085e136c0048c2f202e097caad41d583aa232a04ac9d10129075643f88e9109a460c41840b59e561714ab280b50fb21b9ca3b88ca8333017c2ac80b8816b3cac2e2801100ae1b342f6838b075202d40cc83ad22b20edc01487050fae12e435981d506422404444885711aa460c41d4321912a0c84433458d919613265908b728333015c10b86cd0d6a23bc0cc901704bf525c3a981ca833317b44a187050fae12e425e89df0d6638140048335133902d679585ed00be44142ac87850c3618646b38a7d0a221d0c26c8009209203bc07a8147185e02e40f3918080af066412d825900ae1b4479585ed04be0c2412781671b8233ac81f86830b1a02d405480b1052a447431280ed2a0a260413fc7070e0a262c014425f8332097412f800904b609643a180570da23cac13f8063085e143c82480f5102e0f7e18287e5048509fe0cc825f04b2015c10b86cd0d6a1324185801104fe3f2c12c825b07bd09fe425830b1e56017413f80f326d602dc3be8fa290970c2c795805d0aae2acc06080f304fd132636682170332096c12c80570d6a13247c883de905335e4414884505a621da264c8170aba54a2238cd3f114906a60298b4c8333066402b86cf20be212c23881a90bda1d1426584c919a61f7c4a8875d0b624e645b993991642232a264c8f50d9e015c0cc84c920be212c0d485ed0e8a3f1410b8f2b0d9a0ea41e083bf0fa658ac014875d0b4e374c0048411082a130a47ac05703321b3c82f884b035217b43a28fc50fb21f5c1d485b12c5625443ae96e290971c1c382869b00520f0419e4199835217b47e2805710963bec3bf83050d9e085c2f68745143644bc36686b5033223d43ec87d70d660464938484b835217b47e2884b060a205a0ccc5ed042e1b3435a87070d36) (q (ReplayFast.packedGroup 6 0x2ac20d0c3770d7223ac35f88e70bda21342ab88310aa622ec0d081bf10ce274c61a82df12f106862a983770d7223ac35f88e70bda1b1436386b511e23bdc3d1855704b20bccbb78951186a22541bc81a111d241ac893876325f605a40aa8621085a1bf43e2801f01c238520d0c5ed186a0bcc12c867d03421884bb981692a0a0ebc86e8a3f1cea023c536437985e623c437386f11ca223a406586492ee64bec2298aec86ef154c77b83770f46154c2ab858711e245c408182a90d0e23ac35c86eb1806213433c8b651152223c17c8379004a023c576437984b20be403c814d06f24bb489c802886f3096417c810309ba009c2e184530a76427c966837915ea12ec2c0977722ee0dcc5e6437985f2040c6ac83790cfa2694a7d4c03a2e2040c44a8b2b11e11a1e2a98557055245c4081889500f223c42c380530d0e21fc3b38c49189d1a1e26e855300f2263434387032dc242a4556498d89ba154c03c8c73155a11446a146878be6137432580cb0c920644292868725a50aa63d1858722e20aa4081889511e201e426e8ac510fe0e743b3927f22e2040c44a887f073a1d9c03c868109ba1e3c2c385f30aea3324b70857f0afa5444240847b29c600a44c68c032bad0aa603c8681001e0c242bb87eb188a0aa4b708d4f215217cc8178cc8989317cc664902f0076120c2288c73194d2b165618ac4987f0bf425790111a0a062c3f58c4502e209242f58a3b125927364e695850afe160c25c8028939b034c4e645ab86ea16ac1464c339a72307260fcbc502d23b6c286828f085e40ba5e2c291178a0a52609c5b30b6e201a135c4af04d52ed65da81028a37111c2a3851a97fb19f426a8f3e97e326ac54b4bcd84b2342a5e2c7411d4e40ba5d9cbb3175b32441bd8bac976726745d98a3500c60df4287861f085e4d7a5d9c99d178a2ecc4ed91330c4d276e2f889da978b26742878bb38862361a5d6c5a5192228d40b48bad05261d048178bb1885e189a5d6cc9102d2169451a850717592eae297825b175632442cd87af02d23b1c1498bad8c4e4a0c4ed4bab84b626745428a350dae018ca998c550e892e6e2ab8a051d5617ac29a85cf1baa1f3c5ff8a971d16063c5fc8d3a972f1f5c3ec83bf1ba92e163b38c4e8fe71f043f9497fa3da59dc4bf4b839cfa1ca25bac0eb15ad216e07b8340840308041a047f390d61fcc42d40ff8dea03fa5b9c03d16812dc6114955296d7216c78c883e96c713446d643c7a9560f1c532870b0ca1280e3a28d4b0c8200cc967906485631ae41584569940615a25adc83f108e3dec4104b4d880e38fa460c8c1106e21b460988528097162c0254b458aee1f246444b438ece5312538c68114e12cfe2f98261186a3dac5ca906303d646a4984802926f6328a339c6732d9d145e26885b700ea145a59ac4a321012c8e1788f24963f154c17f82f31bc52c760db87849633034c4b64b01897a12dc2be4af78eca33d257acb4925f60adc2fa865095df29943274aed84b22ff2575c0610ab22d0c7a34ad99292242a56bcad7021e055a56bd65b021e0362568c74d28252b268a582b88b7719fc0eb43978b760e5c3e34ac59e2e09aa561c2fd17b12afe03d8fe507664052558c217155a1dc43114aad8be6242254ec37f04dd0e4e1c9811f07b504b6179825906fe156470580611e4e004405e8b431756020c1f8812c95270bcc12c82b913fe04548df4a7d85e609640c88a7c9507096480887450bea5b0a53ec2b913fe29ce08a809294db4b2c3574a5b9b225b0a52ac55921d1293e1f48bbc94772424854848312f638a42e949eb8cfa33b2235c2e5001617ac2358e3521611ce63308c750e723d62389c5570e2527966f1842f13bf4bec6ff49dd9e525c0c82e89db8bde5b0a4e8cdff0a19150e2a18d072085271e17e944a937f5eec40c49938cea53d23cec9930f39220644f8881007e35724dbc59b2c0d26ce1d982f507f5267692981611729264e01f9478930317d42fb95de92eb3cac4704973894a1b821c3c3871e1125be08b92ca92d3014c80d8b1a92bf1f843ec46398c7206444abcb950e890486172812092ab1d1c694471385361c4a01ac03f006924fe01f89728bd31ce42f44199972a0662264c513099124f60038f389267014c7244931a83a4fc248ece692ba5244e315974c9223135c5cd48f58ede3122472c2d9137d01f6089807c9187506c76448a7a05e5da2097c4df025d06ae0d581d68c1b001c306487b8f2a30ca437c7651c59219626e8e529097098c56c4839819e24fa40fc9512bc11c3e12e887a8db7135c36d428184ba0a02386c2591f511b3e3b28d0e89c7138c4af460989ae536a2e6cbc51355109e130842689c3096476742138dfe2dc206ec4d9042503268e6802a8013032400440cf819e0022028c0510011015602a8008807b00f40044037806e0022019c033001100be0178008807300e40044005800a037206cc00501b1037e00280de8007000c06e415780060362049c0030125023614d8f170e1e0be45ec826a809b013404685cf0b9a2994270408d809a02340ab84e18e1a13820abc3c514c902360268157011a138681a8bda89a720ec59a885682af01ac0078027004a5dbc12c804d14ea14d4973906b02ce0a342b08cc30efa2baa035c259009a3b3c043912b078a0f0c9928dd525ce17540cb8b850011) (ReplayFast.packedGroup 6 0x3ff409545d9a2e22c6a28bc0270046174c696418992fa08ec4af418191aa22dc61e88cc823f060446581890dce047c4ae81812d7e222c32788ef0dce25740c496bf007e222c08f81810c9e22a428b8a1511d61ae438b8867061619c42ec4517831222a40c496bf11160604373811f12ba193c47796bf007e236444588d70dce2574475887f10621bbc37685470eda326428b843d00423864473843f184e0d6c1ac858f0ff5235e0c096bf007e232c26888d88c9f25f44af87e1071604642e98027097a25ec50d864f0bee077c0ca8a191173232c43f953510cd222eb5f895d023e1b9c44588b900a65afc01f8d3d11de2c6c47548c184d229c40c582030aba1d040548b5291730624373811f12ba5afc44585e3001e080c0c08a1511de232c4548831109a151c23588e712ca219c451c2f304b229f46728956911725f44af87e1078604643c38029055612f432745e385fe19c2101cedd14e2062c17e8b090e820ae41018fbe8313060408f81891d965afa0c4c95d1cf6062481b88f087a317ac7844189823e257412881811cf61b9c0c485eb1c32192c21e817507a20b0c17c83050bc600fc465887f106223642688c9890e7189409a8e3e90b312f44be45e3907a235c4458ca921e2178a1e8c11f1f965afa157d6c3051d062608f97d72d7e14ac4334181823e06241e8895d03122164188811f055e0c3c18282c31cf61b9c0c085251c6e5aec44a8b5b13f2230242cc11f145e06247e482af1cf63f2c606452186222aca157c11f03120abc1e8ce470fca5afa157c6e7023e25740c485eb0c9639ecbd083051d1506264ae811f0dce2164477895d023e1b9c0658189055e0f4485e87eb17e228bc01f8d3d00a6320a1e8c11f031228bc6a742af8e7e1924290878a8313257408f86e707a221ccb5f803f031234f4157873f0996254432581351cee24ca157c18912ba047c37388a3055e17ac745864a9147257408f86e7055e032c0ae42af9a9e062643996bf12ba047c37380cb1c8e06243a085eb0bee0a6401795df2d8627a43e98c1d203223ba14cc4d50aa631ac59a850c8313047cb5f83d112ba1b9c06586490c960a644f485cf1baa44dc9698189205e0c5214cc4d512ba047c37380cb2b5222543258175058601bc15788a910fe0e34129829890f71ae443d487392ba047c3738859ad7e149622f87e112fa257c7d28a6b0a4a2bba1e8c8eb12ba047c37380cb1cf60a6c189830b0aae0f44015845f10e6216400b8f7d11f617ac70c864b08a63a2c45180232211228e2eb802913d2063cb6843d18aae0c2c4ae8e7b142a0f4443996b10fd628121e8c8a90dce25741898011061623ac08f80cb07a221c442b8f7d11f217ac70c864b08a63a2c26a8b9b010a5a4cb6843d186160c4c373895d05360b0c08f80cb0c56285443f83d110ce21344b2823911ce373c2f595a911291c5e5e988ea8bff096c5fe8a968a570c147e543df994229621e3c7e100563e84184903f1e4643d4574913b027d047e4ae811f0dce5afc4be83df1baa40ec3f0867d0b5622e45c3852b1b7a254480983c7115622bc4e288a2878f047c37396bf12be25f41ef8dd520761f845cb85ab1f4a22e429583c70bea1d0433e8dbd0d02194c38b8b592d8617fa38bc11f0dce5afc4af897d07be375481d87e1172e16ac7d288b90a560f1c3a08dbd12a2089433e95570d022e1c41489c90716194c3c188df165a48947f7834707aa513c11c87171b8914ae228852b0c6e4d4a46fc78305120a1c13e91ed1d121d1431b85369173047c37396bf12fa0f7c6ea903b0fc22e5c340867d1ee90f7eb5f86e7023e1f847d2897d0ba619f434085ab00560f7c45c81df04de3c8c50d40b98ab23aec02a80b89173194c340867d0dd3213447588e71d82219a1efc11f2d7e1b9c4af87e11f4a25f42d586810cfa174c1ef97ea827f3244824813e87bf009c3f081df1392301450d8dc30f761ee41ef8305027f081c09f45abad7e047c3f085ab1c16194c4ae867d0bff23ac47388bb04562ea22d5c6e7023e1f84b7a897d1baa16c401585ab0d020bf43c4853d11d21ba446f8f4311a116ae2d5895d0cfa239a2d5c11f0dce17fc4be87e11f4a5bd401484bd12be0ef444a8dd507661a245a485ab172a1b14475884d162a3df442f45ab8fc200ac2ae8a6111710e4e12c8a4b0b560ec40a6411f823e00fcb5f411f91d62574340884d12ba19f408f85df11cd047e08f839312ba19f4a188907106244146a749078dce236433e89070a7a54a44fcc8e7131b3df443349078cfa1a0432988e7131a3df44339529120e232c2a988bb04564d8a483c3050b62026c28984d1138221fc53a8a7d120d26363f287d692f33cc44654907822e46fc45343938dd623c208fc8eb12ba19f450a811f11de5e54473411f92ba19f434080110dda1bbc477884d11ce22a42ef811f1062223c1159290823f1a0442682390cfa239c46c8c2722e216442c7945d087e22541ac825b0fea256408f8681109a0b941c983db10fe0e2c31c90dc911f0c2c57546fd93b6183e307850c8d8f240437489068d8b2a0c75845c384c242dc2e14687ab2224022e1c4d7186a3a441519491084e160c79b80292646306a1f7c4b90d650ebe33e83ee86f321fc4fc88f086ef19f470841a18aa60ddc35f86b911ce23ac2f681a111b201e426e8103131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe66be581f310710c5e26b842f03e64d820ebc0d309ae075c21789ab03e6551478641d789ae5f2c06981d71e1a1d0412d90850d0608060e28627041a08020ebc03f11e2034c26b838b02320eec1e58b11139a32a433e8c4b235a2854a22410b81a60464a8984d7062e2cac4e681d709ae04640699513062e2cac4e685bb0a1a0eec1d58b11135204540858a730732157a595c0d30232544c08a84d721b6551421780d51356057caa64a7394422a5c22889aa862f034c1dd83ab02322c44a8989a909ae140c28389cd14e616ec00883172e4129ce26b80d31622140c2ce912921d207cc0ec49cd804a421458b85ef01a126a62cc853f02d241845c8850713b616ec312459f93525f1c3d887b3135e167c3108c03085a52424e4c4d713991b6655588a48c63156441841f991e2366c75f41a785160a1c0e941a59c661a0c2b4417d8b46324450e86d90f71012e0bd800b05a606940d3817d03f2012a28dc51b1066208422385dd0c6124362688b8091f7047c27242a180ee0b4c15041f183e22252450c8b310ae2b0447c489da0c612645844899857a29cc15c489782263bf243ac9ff21ba0f1404948438d6612e430345738ae623ea32bc90d113a21d44508899112e210c3788656921b24643bc88ff121a221c378839d23c1233e01f83750fc62722440c8cf11011dde81787768177049c04280ba957b2b5c29b4aa786ea090c2018aa68eef5cec14744658ede11943bb491786ea598440a92028eb31dbc48b87588cf7014c33d8abd109119ee0298fb729ea19ec42344038806081c121445d86163aac33e8abb0bd60f242508beb07a2059c838825b01625414252920511921fac22e86e094e30d7c12d8f7728d23752425c2fb1095238e03a8866919f35743d088e2904f22a442693f316d1172e0f581e3019e031423c801e853f008c012888b104d09c6595889483ab233c272418199be535435640cb81961a042f986ff0c960614324857504e21d0c27640cb853e1a0437f83130aea40dc2f9864b030a032c1bf8189007e34f4324818119fe32ec8e582130d6a23bc2e581d491933e5c31245cb8d0217cc01f86ff206e15d4325818501960a7c1bf81891a7a060467f86492396084c35a80531775060601f8d3d11de060445d8e010b950606464879303010a7e01f88d90dfe17cc538887f206e22a441886810dfe40dc2f9864b02ea15d40c280cb059e232c03b84d10eda2cc429e9057053e219a598c6810aea1bfc81b85f30c96061406588cb0eda20c403b8b310c91216677b88ee8313192442c818889db17cc37f864b0c9200fc3a28db709da472c3568525803a39d2065c5f30dfe192401f8525019625446ea8e6126aa26e41e5889517ee34f447787952ace2e9443347619baa1d82666c6ed1151330e1308cda997b1cfc7d64cb5975a143c218842f1e3a4d7a64cc9db0c49118623087b8992f002400f4c959baa3bf2647d04722313236130924a990709641ba93f898f709648a14c7980221564447826f0fce29825d1c4d50ab239145d1810d1d7531ce2d88e44949f35d43d249099a062b5a194c9090be61b343108e7903be0ca482649098d9a39e42f98ab31a661ab44c18703149e04d46a689a91211293e2f98a4e92df17cc22886510a6625bc29b4c678be64b2c32842718e8a25442088455096e35041384b4d969a479a2f0c5ed0bc13196817848898c71a0c4ee4c61890638a449e4c5d890626aa40cc5ed103108ee4bd823a98ab10bc27b95728c1f1cfc3074c51861e33aa484c5ed1211311e12c912b1f662e7260dc24d18e9303691992431e1a3b8c4f44c059b1a5b0a601c9a91c12202c2c14bd38e8642cc4a8460984b20bb430489bc975338a42e9857c9737188484286e096cf26745d680610a1d15ce2b9890c96b75adc3db459f88f61b4c2cf96c096a726a407d80f72052120caa64b35a27253b415d4b1d80aa1432584c0070bf6241a2b3c59b0f790fcea058753278d07c6a688e4a835b082477c40e38bda20643b884d72ae606b426b803f0e8a04e45fc80e30a1a1fac58e41ad8aa607c42b385ed10325eec240877108aa156444a847b09ae00fc4778ca9035a2a7c737920d10ce05a40b083f2953f056c0b283f3803e11f4a8941ad8bda2064bdd84810ee200fc6c98fff0d5a1c5433e90bd0c9a2fdc0d6831483e317b42ac88192f7611ec3b884d709d200fc3f587810b360fccba787450f7a16c46c98e691ee21ab43738b0903e22a7a584cda70e51240e4d494910b0659c44e644e589ca1f0a467c103120516d660c8ed1119e16d477788e29393272452c4aef873a3462575cd9b278913963e284e51bc910ce2f68217086654aa559c5ed1cf21b346998621188e1ac23e6cd9b19521f32558c5a519220db413081e31b1a222c5b3834313ee17ec017850c950731f444a49ad89b2142c284805f12e226b2248c67d092129b60308c1e949702946ff497f89aa154c9498537022e25fa502c17516d1280e02a850a93f310bc0f948df986a09846c68b9503d6241c4fb88de938b19f4235495d85e6096453e8a0283ff07fc357495b8222055a499c25b0eba07ac4d38c2e920f1ab435884bb0909237e4d1888a91af0cf47158827044a192a445d30906791bbe65487c28ddb0e543794075911a23a2038c07500e2256a327c7e7060a0dd41fd84030216) (ReplayFast.packedGroup 6 0x1d5c19087c6806f076423680530e3e1c842f58169131202bc217844b006e135427b897508be1e1455988f10fce23ea01bc0530bd602bc217844b086207643a281650ab200dcb27899e806f014c88e80110ab21e14128842f0bd6169464885070f5e057c01b8c89017201a401294a882cb014c2f580af085e112c236816903b206b42d28c910a0228d43c2878b0c461f9c0b28314835b014c05784310bd607644cf81ad0fce2bc20d6c0530bd602bc217844b08da05a40ec81ad00620c5451741ad88da05a402985eb015e10bc2258dc71c3a05d444a82db0e3e42b2057c46d03b226242f580530e3e1c8431090850c4a1b5c3668c91023e412c153850f035a02bc3dd42a78bd60a9a225c8552ae50a9e26c8d711729076620b88ec82bb014c311862102c210bc8b7410b882e23b4117815d08da014c0858a0b112a014c0ae822f03b2112c47882a7006211b438f89891cc9282e029815d0ca608bc0ec844b11e200c4236871f0e4226246cd89cd13e3047c3e149ddab6a55da4e6c0530bda1b343109063135310bc5ca95a89313014c26b859b005638a42c18aa1227e2052225c15d045e076473980530062194c38f87e102fe1e1c63b852f0586286c33c80231f4a1c442f589750e8a544470e8175089519e62e980292b1a1f6a153ce7311510766029815d0ca608bc0ec87e71c8e1e14ab285eb177a21cc2188501143a1eea0ecc05302ba194c117871f0e4219e4ab28329023e00ac0ec90bd145e02be3f080ae83b317ac029831510aa07642a98bbd054e1d1248fcbe911e107662f580530f0a0764557467980a6262448f86791089262632985e30cf2210248fc05302ba194c2ac845f11e208bc39083952aca0ca408f86f2917b1d0c647415d91de05745734855972a13540c88cbc8f7f018418381671789057620b87bf02ba19e442a415d91de1efca2c865300a622f45f5842f123e25d43df815d11dd25d60c28b9482bb0574a2c491fa8b2014c5f5842f205e135454b48bd882e1efc32f88fe8f7f014c34a911d0f2e18a41848c630fa91e5eb3d88ee8edf44740078d0d0c52527c12746f180a60c1482e8b950bd61b9c08f864b12ea2fd400c8cfa8d2b19e4426465d8cce23a20c2c18518b118a60b3905706122fac2828bc4882f105cb3145c789aa01841788555183d16ee17789dc898f35cc9fd44b1830659ca24ac627092a18a2247c0530e7e2e540b0862488ef17b4bdd8626882f1f740fb805308da042a1f0c91b152107de3a688668187030c313416980a6042e085816900a62eb41f0410b80a62eb40fb8053175a1ec408543e182161efa1ccc053064b1f8c50587b90b4628720b4cf1d08621b5c0b4410b946a014c4ce806302150c5e02f80fc853f1dbc19242118e860ba41738833191e213a100cbdb1c261f7c16082ef0c86065a0fbc0531b0e10c40b4c053133a2eb4287806313b6189c0b48161003e5b0c2548e050962131a085c10b0c3e143a0ecc42f2ae5046681789f081cf197407387970de21d8c25687c281cf1d8c5ae865d023241a408289590e8e1e5c3788c2d0d2a33a43d280e703ee123c3fa41198de21c6c1088b36821749740318cb481ab1b9c18c8e7c81a7009c17a92ed152903464198549119902ce26b802301a6034400381d90166096c22181190b0a105c3a240b383b2034400380d30166166c0158b11254a247a059c1d90166034400380d30046042c0ed80d50b624a9401f8ca9117a23c206ac0d303b200fc9d580d5296e2c442c381fb949e23ba0edc4d72dc234ac949410b83b202cc06a80d101a6008c26b810b2dc22c442c28d2b0b0e105c61a80232dc200fc9d594b714422fb4042853d07c230ea0ecc0d109ae298c24185f91c5248cc0f19589041a3d9a085c0d1000e034c011810b04c20eec221410b81aa02cc08541d78b0e293a085c8ed296e076a059c0d1000e0354069802309ae00fc1d58b190216110c3a080b304c22c44a898d2b0b0e166c2cc8361296e37640fd81d7024e04240ec853b04020fec2af803f0efa019414f42018a7a0b0c100830f0f060a7e644978c84034eac10041d787562c6406a80d301662c442cc8dd92a2607ec085803f0b364eaca5b802509ae161462d83610b0e0344003811b204a0fe416180ab03b214f43c08200815702ac052850c8167042c1d58b1901a2001c06984d7021a075c7148c0308ee143c284831724b6376400c81fb21d202cc1fc41d7807e171c068800702164a9408683ab01a6008c2218741163203542c3859b24661664a5b93ab06c237640fd83f90586075c885830f14723614100ca4f15b1075e08683f9007e171c01181d704020b0ca5b9417179d0806a12892c83af00fcbc6410b8756034406984d7090638a48ef923303c63762068c0d302162c442cd80d52a2600fc4d58f0d075603440f1829f06ce52dc1a3858711e22c3c477410b81a226ac26b8119022e490c1008e2881a3135c4d5802501a204640698345131220e206ac4d703ae042c06a83988403034c19f8f0d08f61a2c5a9801e81ab080406a89831f8e078c9194201885e17bc00381d70216034c011844304b6080418b9512840342142dd8200862f001c01184d7246607bc714850f1ece11dc4d780f724b60e220ebc0d30046135cbe581d72466544c7148119062e143c1cc84770906007c0f780f71ecd)) (q (ReplayFast.packedGroup 6 0x2404169817b08762cbc46a443b852e014c39084d50aa63e44478868714e61bcca5b843b2b4909f608589bf033a0a5c0ec803708da014c391874f0ea61754455885f0bda02d435887ab14ae13542a989d72f7609f40318bc48bab1d4c3a7810b033a0a5c33880e903b200dc23680530e4229b426a85531f2223c42ea8a73296e4004379839d08762252539c5ed016a1aac3a2917b18962c3425f85368bab014c2a984d514e621ac2f680b50baa275c5fa801923b129b601b88e90ea6042c0ce829701d2076401b846d00a61c8c38f872114da1f94478978d0bda02d435586b116d61b9c6ca8a5702ba1f0c0e18d9a94db014c3918b6b14be28ac18286890bda02d43588a572f762f1428286268217076408f810b0e463d6401b88e8937f03a40ec8037021629b408f89bf151e24024dfc10b14da076408f89be94e723cc3a7890094db03a424781d901d200dc085846d0e4617b405a86ab0d621b9c5368f59120129b6029875310ce295c531d1231129295e12d81eb12ad293e8d987d10fa6130a338c03703b203a43388053132a1e5a4f2c99500aa17bc4dd49958ab20c2c153467180a61564a5b830b00c219c44ca8281172a142c28684a3149e27b44f28c22949f52dc0298061132a0a042ac8b950a161434251908112ae096c1858671126a22142d6920713cb03d4b6e488f8022223a4cac053296e0c2c316c6890ce103a60ec862d01d22654029927b017222a40ef8543112a1f841c788f0932b014c0ec862d006e1c7c39089950a861f84a9841ff83fe47524e6cc4b079918b631680e911ce076408f80371e7a232a239c47311d118b60ec862d0fc203a401b805300621a2472349898d6e22aa316c1d900a626242a989951402077c01b810b11e21c7c474889500a6154c08f87230c5a10f45f685b12759265607480b893130764015899481d3076401b846d0e42262452788f101d2366c9e289891b3623c438f87210bda1b3456586aa932b366c01b88f10e424f120b4c5ed2c2e1ac473c89cd1ffd03a60ec8053006e11b40b489e514ae154c26a8031149e23c44c4871f0e4203a474d904b0a1a359c6488a35250601542f78e05089a1d1431395111a66082440d89e9010a2b5c014951b1329206e7b385d681d3293c0ec8053006e11b40b489e514ae54f42a984d5006223c438f8721085e37fcb6889d904ce369c40d8bed0b6203a240dc7210e3e206ca224a578aa613546f181652b4e37fc6f38b0c93cb014c26a8ba10aa62824018801117462792527c1d9006e014c3f083990a5e05fc5278031145a205c510ca21085e2c7a527c1d9006e23a408f810b0e462a8a510c4d5163e2e844ef43998fc6014c1cc8a350b4a2bc250dc06119221ecc378413fa1ea1f8c09f472f972a143a09fc72f027d13f627e8b94941741fc28749bf8e463d621a6c4d5069923ee26a8bda912317bcaac877a910b007473f4819842e206243bc5ed082f085c4df4037882e00dc4764829a102168c2854069948623c201bc0370cfa02e401b805300d220a40ec867d0efa21dc24792870c9e2a041038c9090ef014c0ec80370cfa1a0441480690aa6228c43b81df091d21de029855322ad21060ac8f7e905301a420b888500a5028e1ba80a30f791d5e12c8b228de30c1c99f469d877a1a7453746df972a5b0c28546d78be60972034c06903b10a9e03082a714d90c860308c1505e20a9e8c88b9480d300dc33e848f00d21e2401b868100a619f4672801108da28043f0888f0642228c36b805309ae0a9a36bc8f11b3628040ef8a568643014c26a86c50e8a4d1c5964069806e1a0433e8053060a0bcc185806903be455c26a8b2d06422242276cf33115101a601b867d091d00de0348037091f2b9c47740698dae00dc0ec846d00a617ac314815d00220ad436f848f0e8a2fd42ea902f085e4214312891104f60a0c85e850f243601a447886ff09da51ec359406988da1f043f58d9b0de201a2247c05309ee123a36fc05303b21b5c3148011056a17ac0ae86b5006e042c23687210f162a1c182827d0e862e5465e848f026a10c427f95330526083437092990dce1bfc4788da70de621dc5b2884084fb014c3a2902f04fa24e215ac6df09aa154c15a46d7806e1e5a12ec7010d6501a638f87210f8623c201bc03700d202e20b2ce47006228bc3f3831482bf1ebcb27897080d307640298069061619c2034c16500d200dc0ec83210e8a00ec0ec8069006e0594190874502be0974644843d10fe232c64d88308643014c3a085f70bea3394b6183210b46324421a92250f021432190c0530a16143c3c090090f6d0b6e013874522164952153c1df00a6166c015857d035a17cc6c88db882cb07640ef8069006e11b40298031030a0a9c0b2859b00ca15f42f98db882cb07640298a5303be057c5a887e100620592153c1d916a21f84029803114a6077c0af806908da05940d6c59b17510596478871f2005057e034803703b2014c2f18a1102be077c3628b51236e299c00787e102662dc4101415f806e02e2034c05310aa014c26a803703b2042c4ba806924f6294c3744069806e01a405cc8670eae239a034c05309aa076403489750ab232f40ba871f03be2254057c829215901a602984d7006e076438f845f0f0a23c475987e700d2077c6ef40698f0a1f9c029845f1d66239c478871f0e42) (ReplayFast.packedGroup 6 0x19e4382970a83a3037c2d886b50d721afc47588e70bda188c31081d10bda077407197bc83bb16c46cd87d72f761c1480341d1835a366c3ed87d707821c1433c41ad8206135c2e68aa081bf22a406f88cb0f4616c40d688e903a2366cbc6810309ae3cb44758aa1074617320e8c8cb035a23a42d887db0fae0f0433c87052b3506b677b85b10cfa239c4b28867035a05ac6cd41ad84b619f43408103176a135c1ae8db119ca1e0c28640df915216c444a80df1b36070c33e819ba8ba239a06fc8a9112a066c47480df11d222a42d885e50bba23ac473859f0d0656bc43f419b8ca616c4340867d109a239c11c8b5520e9037e32988cb0b6210a43eb405ba4f637ec4a681dd06ea016c0fe87af0d9a25c436986d500c647240cd891727ae2ccc181923502520c5c632874326ee143c05b840903761714aae8111035a037a0cdc0630d0a003c1fa903d20fe10d42038409000e1364398850b060212242af844907ee0744665819a889303f46128ee31b6e291429d43f59b12018c92e89ef052a143c285902f05860c041fa84070abe03f432b8ee319cd07f60ee8375089249ec3de8c910ace07f422b8573860625da2b3c1dd06ea1ef427e8bad1922159c02d894d24f651d44148741205e1ab435886e71896102425d80292846592c10e828304f614341fc853d1ff215546cd8adb0ae5226655488e8905307741ba87bd089249ec9eb84579b122eb43ff88ec80b70dd44a68dfb24f6096c1d88457275232440f188031bfa0f9402d8ae288af096c6fd86cd12e21b4c6e6806309120f947d38cc119a10ec626b859b2cc203347898c5d139107760ee83b124f6112447681f715350ec693d8d8902be505a0eec94d11e105a68e58457097e1aaa0afc4d51bf6253493d855502be20a41d88c910b46166c3d988d503ba05a4629943f113255ca46ac1e32b12241c8e5847f10362fb20b4c94d24f6249c0b4868d11a92266a1f947508a2252a1d8cdfb09aa057c4a6927b0f7a14249d483e307da28740ee8e8708622254a1f8927189d077626a882903ba1ef4284850b143a10ac24b805517961ac20eec30d09aa20a4484894d1bf632442d188990f6609040ee850700aa24dc1d880290bae508cb0b971b2396028429c43b194720ec48a64937889a32fa0eec30d09aa1dd405d81dd080e252c8a641ddada2241c0ee80291b7214d2414c5ed0bf217ec02a88291639249ea5295ea9213166c36d95692cc211ec50e4449a4f6194c22488d5929a49ec2f686cd1cf21884218842f143a26dc483881503fa3242456c5a31922166c4d79245115922662d18c910b36078458448978e7e142a42fc2fb2ab20af23d5c107021e02fa393c6891bf10f7e1ef87b88e430c143f28a271eee29c444b8e368e3f0be452383a712124bf237ec26103be17cc59f89570daa06440f590de8ce31f9c1828375154e410c07a8a588c1b0684aaf44fba09631ac6ff86471ab6333a053d04b014e31aa22ec4d50aa6412c6b385ac843316c45aa41b9881e13ea058c3050fce1a0c0b38df1001e527c0e996ed04822fac1e881b912e5015e341860d0612059c72d8219001e02c422e9117269e0a5481796f30c4a083421680570dc1056e2f6868301960e8c311862102b626a20a1c55309aa0d5c3a987a90e2e24dc2c385ed0d6a142463580dd226e10c4483814317f1193e2ab8eb700222e8c38944a19a66467a10cc1670d060c240e781d3043212848028b3b2d0d00ee5fe803b0e89167e2bd81a489f711348bd446d87662f44503895f1e16375429382271ebd0fa608f8c2a834b457c3eb84730fb505fe0bf81a48727329c4d54381804e008c2e9435381f20df4147416982fe1b340b48bad1b0e2054218837506ee1fb20b4c17f02d21f9c0fb88ec82d31b342f583530cfa0ddc0b497b106520fa480381850ace167c0714353a8a61fb40bf42638bd635c431141d9861e2b820dec5b10b02366a085c2f319061f9c32781bd072503a63f38e06814f29e46ff403781d223bc573810b10fe19c407481d9006e11b402980a70be22e8413184d506a602d483195d90d56585c35897bb027a189c21884ff09f6007c1f9843b05f20e0423982c11fc6249c04944739d4a273221dc26311310fce179919086a7014c0ec80a71742135413185f10ce203a401b871f0e4223bc1a982f302c24644146806309f213fc3c48af307e60ea44788eb31d710fce1798263070a1fac89683bd027a53dc51f40a781d2076405382f30f2d0d4e3a9940a814f014c01b81d90ce21a1c07480a70d063adc63183f30bda02d462a8620814f014c01b81d90ce21a1c5ca80e908da029c2f78e0517b61d1461a845b004e12fc6db83f2814f014c01b8b951cd255cc83595df014e185ca65843a814f19c4029803703b21a1c734906b1fc6577c5ca95730bda11641a9853d01d211b4287843b1de2029c5e697852f4603ec919801f093e1bf46cd847311951bf63f28a4f24120ae4307c345043e110a1a9c053172a1e2c3938e692ae6569c83586fd06a6183a393c0530bde10bc5ed8d568d0f2e542a98a211d6e17542f7842f17b6378a2eace6925f641aa085c10b087703a43cb424f9bce37fa085c10b006e10ec14b81d90ce2003c127884c88772b9c07488ee84fb3b144bf410b937e19c40ce80e903b200dc23687270e3e042c13e883b1166))) (q (q (ReplayFast.packedGroup 6 0xc14a9082912092187c7c14071860a1d044ed9521269e0dc430b90be80b3096c1af8bf513b65482021c67d038634d43088bf4802b013c02c4001809e23ac35c8099002600fc3f295290a56441446c853d0ca6041481b867d109a239c00a88cb046a08c42db85b31062304c010800b0bbe2d84212841f0296067c3fd80710002010c04e4105809e5c2a04cc0130132366c3f288670b623ddc44a83510ea6013cae3409980260264187804f00ca1a0c88e800f0ae248cc08f803f11e2135c2d886592a2610bc21896b5003e09c45d0847c813300fc26b8867009e23ac4268099112a0414090867311cd04869d185eb0cfa2efa082c03f11e2013c47584d7109a026444a8013020a23a437d812110fe05ec2f286670c5d037e3a080de824300fc47884d7002616c417c83a7186a098464681410242065c10f8345067a52441b092332945048602785eb00b301644734105a71a32a49d182f9074e30d45238261227217d4aac8bde813323c4433875300fe313a027c0130b625d8c6cd88f1009e135c04c8217103217b40d687712f761d1444a957308f640bc6548a9f03a1013e2d880132ec6366c08180790be6013c082889b0cfa30c2082c0130b625d8c6cd8103112a013c43380ffaa9e239a072c4af1559013e2d880132ec6366c02988f10f1e1e8c072902f0866239c35f8cd9009d039603c85f3020600dc50f90a9042e19f48b486208133239c04c88950f82366c3d185b109ae03942f9874501fe40bc12c8483215221fc6548599073a32746aa40ff91ce026435f8fbc81331f046cd85b10206397426b81e30132039677788e8813317ccad4848304ba1cac4c240599dde23a43e08d9b002623ac02c884d0132225408184d7131a0c14680409980fe3bbc47487c11b360164426866d11d6177c08f86bf00261e8ca62839f07d20c1443f8f990716041425690dd147e1fe40c88813114e101425687c11b36158c262846f0f21013e4738013060a1e8c2d88103013200dc027902f0ca60a340a48b771175026601f88f111ce3bbc4748013060a23ac02c85df15f6380445d84cd0ee5013e03c8103060a17cc01b902f051a1d14a958135197900de35e90a8802b16c45aa871a802700dc6cd804f109a236445485b106ae085446585b701c623a43b4809901fe1b9c3ef838b11ca219c009834b06b20d6c1fa88950fea21fc908848d054248ec4184013806e366c454804f109a23641ab85b101321b9c3ef838b02f22394433821501c6232c2d985b711d21bd4010880d0472004c091801502420f6441880e5132a38040d441238472048a009c2390026048a0bcc0371b360d5c10a804f0b62038c04c86e70fbe0e2c46c88cb0b6616dc47486f50042203407f88a9109a08e42c785910fea0d64091c3d507b20b940914099919616c401b8d9b009e0d5c10a80e311d21da446c85b30b6e22a442682390132163c2c88695088e18cc0bc80211d5e1fea071c5ed0cfa1bfc9aa8d491c322ffc67f91cb0d563504359927723a64ab40ca4099809e1a5407188cb042a00dc454804f109a08e404c82c3059a0b9443f883104b22654700805311763c8438d8b5f0d6a106c1bb88e92faa41aa04cc0e3006e232c1ab82150bda366c454804f109a08e42d8809907aa0d2c1fa889510fe2fd439c88e90cfa1bfc9aa8e1917fe104495b927704c5026646c85b30b6e17b46cd884d0b620e2c9aa92dd0fbe23a404c8707072200a443f8bdb21ba068c09a8f2107e613fc82740e3806e2364454879301c50e467ac83910bd2201a10ac03711b21e4c473874f0d7e1e94027884d006e23643c98d9b1152239c4b288670b6245c4465858f0b220fdc37387df071608545bc82c3059a0b9443f8831025a18b210ac03711b216cc2db804f109a366c454834706960d641fa88950ff621fc12d80210eda3c9c10a83d687ef013c4268cb111510f5e150883086af23ac08f804f03fb213445486b903f9013e02788e907ae239c34188cb06ae219c0b383f72b350d5e4548357009e23a44658769006e236426883d711ce10a43418793089221fc1268b990e7a05242f283f711d5112645480371196013c1eb88e708521a0c75b84490e2d115e0768ad6889314f42f680b50c42106c62a917116be22ea214c68300a61d4c88788670b761f521fbc5ed016a188a1ebc03711b21e4c45483d72f250fd61a3834b179a22541de8a6f16ea28fa1ebc3d70292013c59e88e887af0c2401b88d90f2622a41eb834706960a3412d889487af1afc93c404f8f46013c18b88e7006e23641eb85651b36032c61388ea87af013c01b8d9b019623ac08f87a3062e239ca1885df0f210c5e3148056809f00dc6cd80cb11521c5c4334047808e013c3f841dd8d020bf493e818b04d23e2c0078559015223043e882be806f00dc3d183d683a34db443340e3974e219a06fc5ef2922440a01bc0df0d22047c0ee88950f2a074445490af0e4600dc34940df91d622a40ee889503a2037c2d880e311e21f6c3eb8c110e0e11cc474887f1a7e21345a88fbc81c707743e08d9b03a222a444a87a3215e014c247821701c507760e880df115216c40ee803f020623c426b8785062e23ac72e8e8f0546161c2808b1711ce1d3c621431783ba00fc47886eb0f0e1e3c465876520aa0bf442681fd8d2a2d920eec5b11b3605ac3ed87d70782) (ReplayFast.packedGroup 6 0x27020d0c079007e0aa46244177855a0236274807311b2040c44a803f00f2011c0258867060a42f4755855d02aa02c4624837880e7012c43380471dee1d4427484cf002e23c4a94852b0e42157444a8f9111d6353c33e815511d255e443f404b84da09c402540579c6e1f9417c857b191a291c2609160809709b441880471dee1d4427488f1002e012c46c8103112a506c039887f00ae21340248a0d0eca239c0aa88ca80e70b247c0839d00e61d9c1cf84f480af02342ae8268808f015c45484e90f4605dc0d083170cfa17ac426804711b200fc3f58abb042a20c471e88c8834313a403c804711b105de27488e71152011c35f88d9020630e444a405791523bdc433953710ce22a427487a302ee015c46c803f020623c43f58895217a3a84426831305fa274c7a2887e82ef22a443384e900f207d446c40579152011c0fa8866808f162c77b8177008e1e8c00b88f10b161d442748057109a068470088cb000207b4474867d16362f24475923b0dfe33fa0f6c4cf164106860408fb4808f22a400b88f10b163bdc3a8883104e20d3c1508c3d109a1a54473800b05ca055441385ff1791005e0238867002e162c61088a8808f1e8c3e080170fd6162c77b8047170e07b461e88e90a2a239a023c7a3002e22a42c58ef709d220c412f8c3d11ce015c426804711d237ac3b181ed0f8a055449740479dee162c61e89c511cd005e023858b1dee005c0bbcc3d11cd005e0bb87c1099e158c77b875103421a0c33e88e90ec607b46278557002e22547dc88e30bda02d40f981b90e39068627485211c02232c0f688e90d9e1b9c70c843d10dd05de2c584cf0ea213a412f89d4808f162c3a88ef70f4a1afc4738b1b11d617b435a87a9068e133c0238831034219f41bb85e1083631a4a9080411b5d011e182858b0ea23bdc3d286bf11ce2c6c47585ed0d6a5bcc3d4834709d205dc023855703da23a433e83770f9217843bb8c69085a4d5a023c78b1d56011c1a8c1ed11d105de42683050a7a3804040878a808f13a403c88d922e2133c3a884ef11d2197c341884d0ec637ac0bb8e8109d201e446c9171099e1d442758683109a107421180470102219a0f6ce9d1195076618884e9007e1f9477290bd1c02315c46580012c51068602588f103b207b4138404b89d201e446c825f00950556274825f0f46055442682a10d060bf456188f12ee601e402588d882ab13a412f8831033a055433e81a108d622a20d0c67d05f23dcc0d08eaa82ab0d4445484e900f2236412f804b11e20554138435189d201e40ce8ef70f460f4c417886702aa18321a7c03f09d23bdc8b88c3d11ce20c4150827103da22a402988cb00023d2443f83f50f5107b6274803f22e21f94a9481ed0ab909c6274825f04e10a8601f8ef709d245c461e88e70f462fcc47681d91152015c417886684e300fc46c84cf09d245c402989d482ab00fc8b8805305e6013463d912d1791012e26787930b1630f447388e90cbe20c427480530f8237ac74e88cb02aa13bc4e9830501622134025808110fe06843c541559a1a21346f6883109d2097c2c584cf00a6012c277887f13a629840aa97a283db37b4182878714be055485e8f910e42047c274807911b2194c274805303da2c6c474953b106e012c429424fa0ca00646d4424981e204c211aca4106ca1c7a118c96310d90856bd18b4481cb1b9c55b811e813f41945a04045820601e417e8d4f01ca062c3408d0519b617cc2ba8037127a1fac08b823b1fd100862a6800b059e027c3b38045042a0e5c01042158b722f5a022c6f90de500862678959004236d461b8545008a36ba0e8ca93114d022e340808a836f13543624171861e1a040b88248825717cc61a40d38aa6135c0328273138e3a440e889df036e093c2158ec51e2a521c09580d31cc507462a9904b1bc6166412c8488835b297472141a98b7a181a0d1cf3b057d067e17c8571246630fa0bcd70320d5052e24286ae826b087c2344123826a065a082c3bd1de9026626a8553007e1ad4a1880990e0a1c1c0148dd5049e4a4c8258de3228e42744428d9117ea476204cd4310d6a00fc27d809909aa154c25184991bc614343558d910bf25b0a04cc45d2102191a03fcecd07f901c63858e471baa18ec949405980b20a642fc85fb00a9016602c8647049e261a02cc03f08ba412c00e8499169e1aacb0b87051baa00a404289e880870e043ef401580460f0422140018f4616c4009804f000200540218d9b00f2040c33e85eb134a01644338305145641743c580710aba02641bb862517364de4253858122ee01fc8bb84e3224a2bb40118d4d1259026603c867d060a1e2c2ae905d01323fac57f84a3080e27b400f870d1e21026682e948080ff00bc3bb83f111b901c603c867d134a17ac08183d11f8a2fac9bc902f085a16bc21c40598002010c6cd8103112a005403c867d009e1e8c4d288f111d6004c2d8834f10fe0be402c818b095e32e44084059808623c40008d9b0206225403f920c80870004029804f008623aa00ac04f11d60004029801511e2010e01f85d88003026402780130f4616c40008d9b11e23acc00a804300b201c4082902f085e43bc842899b122104160388059060a010c3c5905d0ede24d45b788e1020a5b0c2818505210a266c66a85811fc62ae4012802315da116c0ca892c820b)) (q (ReplayFast.packedGroup 6 0x40c03681df06a2236413081bf137a17cc27380110aca2d6c03482ff0b220eec1dc83bd005223c42e887010a8a160452c80f510a116465ad85f304c20ae42c7863d0b0101a60368199037e09844de856516b638042f9810303be0d4446c8fc300d23f94478858f0b0218f47ee8fd28b1f33f452c4581935e26d44e186aa8af3104431f8039058101a608188d907160ef4034456586a2004408184e7046a077c46c82610fc21dfc3be88f10ba2151415d838b07763aa45218fc28a8b38042f982610072104420a85450106319c96582b70d562cd4369950c8a8b01bc7e98fc2837f06641a88688833301b40ef8351020609847a0817f15662a842f686cd0efe19f47ce82bd007210542058e9a80db08d4036864f03be0d440818053033206fc12f8c352f9617bc97d85d526ce1e0492b85871176236426789d4865b17e434f8009068501b60ef835104c206fc2bc89bd00da1a242b2406d83be06fc61a8351046a1c4c0818261137a153c74785f90a8a1e0497d87b91c620dbc4e1806d2a9a0cb419982c11f5e1aba2b2c1df037e30d408182610aca16043d7904907be296434f8f0e8b03077c0df82610af22d6c4de87810a9d15e61a881df2fd5159661a8351020609843c387b10aca1dec2a28ca115ae0d0cac293268acb077c1a8810304c226f41568d768a8b3a3c27fc5f90ba90d4608182fd22ce14840ef823508ce15142a684ff16b60d443be8565046637c400785712cc21ef400c8f7921a115c61b6900521a1159e2b388f08acb148423385450a9a040c27f8b5b06a21df4478823503be459c17e82610aba15943d1826101524b7c0c182b710060914868882514510d4629084670a8a153408184ff11e223642a783508acf1e64a6c456591b21e6417e8c6d0575153e0ef81bf186a3a3c2fc92fb288224722a6c7e116b600d22a2c2fd020623646618045031634c4896838b11e2290c15688b68a4323bc00b88ba89ff236447887991a9e08cc57544f58d9e549a156c4e9002e23bc0cc82ac89df1b3c465419984c2077c2f5867d0e8a32cc0df8f41033108d63f38234811b023419e44eb800e13644ab840d09c7142452a850e898b00ac01a84af9b3612b69c68a152cf100d63f080348957330c37e448d8ac6366c08f88f10f321b3c9e2952706fe23c46cd93c504d6549a243c9db08e511f612c82bd21e641aa239c50f196a10c430f8d8688df17ec87e446993b6185cb3541798be217ac593955905e205e222ec0612939115e2f78bb0887316843d7843888931ef421cca8d03c63242191c7e320760c8a0bec7e302fa10ce3f19330885b161c2848d3c88531694456442599a61a2c089842381da055a00ac1130029107eb4e8cc485530ecc3f18f4d022e0aa220ec5f52366113c3284417a68e14ca202d05f0862189c0b0828b0e5d0fde1788a492eee3e9a1fac26111160fce22b834487d32e5400d84310a1e43a469c8bf9067d0f660f481e30b9600a423a9153192d0f5e33a8acc829b0e9c5118a9915ae25b2084c2ed04b24bb41fc814d02122bb21eacb95146e1b7a1e9c92328250f4633a8a7687630cf41a2836f15ad0e7e1308223044e109c19e845705810e5e22b833c84cf099c3fe4391802e23ba1c3c92312910dc65ca8c14852b0c0414a43618d621ab4625899086b7514c4d096ac86b302cc7e389ab29220d1479b8f1e869f16842cd834f1356240a1abc5eb070e1efc9474289945e13542a98de30a1a0a2464c434f8b360ec43d88fc6863f0374285850900aa017c21885f1133d0c5e12c89bc862710c45b342a99a6e2b92150c91b0af10a5665b81671e123ca490a86250d6a12943a1902f2b2610bc8328409080e5ddc00790672f36160c0518d8111024de437386ff05420a547f088790de6231a150c889113e259c487429580a6121c8cd887d12ce224a138c7071ba9093e3a5854f0f9501263a68048842b30cc28582150a19085e01485d70a6a47b4771850b0a1a344cac24215894616b407789ce83eb23c43c787a30ea609b418f8c4f138e32aa0b4c431085e135401f83a30bda1d140b4893e83db07ac66989a31611076649c81f2836317dc2fa973b16b1068614a828d049e40ba0bbc5eb0cfa12aa0aac1810d563de40e9414f90c623344b288a4811b256c1a140738c8a4ada025cb0708a6254457a853a808f1bfc4de9355160e2542022c4af05362b1201bc87f11d21dac426866127d9005e274804b045601cc0238751006e23648b8801711e23e447009358806f012c039803709d21e8c0468045119502360818895007e23c403c81b1053631245a1887e808b13a40818895007e23c402588e70d7e19ac1158ef70f46144c3b28c3d00021bdc2ca85930f8e2f9470a8045109a053c302404b80e6011c01b8ef709d2076402585ed11e2232c0008017296223644748103042e105ca82837680e701cc4658037008e0ab40ec88f10eca00047064073855a012e01b8557008e0c442748eab03b201e4478801711b100de02384e90f46003c025886700e6236401f810311e22254046872d099a00dc08f817702aa2bbc43f4177808e012c433807311b213a404684cd0f46003c6a78037820601e418285f3189233242bb80b10d02311481796e1006d0236274807311b201e4025886704be20c40238ef7011a239c61e81770c1221fc0d088cb0002) (q (ReplayFast.packedGroup 6 0x1c601a82f3002a00ac477806d247e0bfc50a826100d2135c3a2803f11e202cc1c583b9005201c40668d39053200040eb850b09d62c043c19491168e2e0a038c02b11de48fc50a809280db00d417c82f3002a00ac4778a1504c201a426b8745016617c42f585ef1442524403683b90052502c79b8fdb115101b62f785f12922110c1c080de806b00d4130801500d2135c3a2806d145e0d748258071025618dc0d5412b80d200540598e6325260ee40e340718be217ac448868680db01a400a826109ae1d1403685eb007e00ac4778001095901b600a802b11de00d450a826100d2135c3a280b300da17dc2fa86c5292248fc03883b90052024e0eb8f3680e3098489c844280db00d400a826100d2135c3a280b30ef601b41c58355028217f48df81ab0bc501b600a802b11de00fc9c68001046e23c201ac015005600fc17e8035074e5dcc3418681035500d68b382fd002a098403484d70e8a43ec22194910bde019200ac26100da0ef400a82fd22ce5f4c15d803508862b5c02bc01901da344201ac03511de01b402b83bd04c2005417e82bb00d25f4c5ca8d311b1a056cb2d95590112577c1a28a6f001e261c40787d900e2143c285841b0efa074c0a488e711d21afc32a860480e30d1c46c87930b0e010e24787a8806b01b41de80151a6201a43f085a10069005603683bd00d20984021807101261f844af819919221684260801506da2e3c014409380d201c45ca804300da0ef402b8261110a024c07d810521ba28fc56b8345043e065c4de844281270ef41308f0114de03bc56b82c1043e065c4de81ee80e3010c03683bd00ae01a41308429110a01c40958093020a29bc03e80ef02ad041607d8388812701b41de826121ba053451f407199a617ec0f589f2808701b41de805704c201c40218093020a334c34581eb130e03b49bd8a3f02df3eec0f6409380d201b413080431b1a01c41de8057172a255c0df89bd15425d5c6198c6b0a1e0e94840819713461a72021c06d077a01a4130809312ae05bc02192fb081a412a021cb950086596c7f1840d2659010e1a28f0d0886324c021416f80da01a41308957172a01c41de8057147e0aec17f8c33042a31ac2878781081a15ec3ec88391df9024e0368071077a098409580930582305c66e916301da01f40ab409380da01c41de805700d209840a6912d21ba0bfc619816f18d6024a0b7d72f022e4ab20a6c13d07e63372095c06d11b223bc3c98057077a01a41308ca30bee06449d19137225a43749278cc505fe0fd42bd869d026e1dfc1a395c30c4648fca264071877a01a43f0895f033215342d080710e123bf46628ca3254901b603688ef00d205bc0a681df02e62364255811f11e204ac27a41bf972a1564501417386fe09aa095c06d11de01a4130812b12ae05bc2fa814d09562e542a992fb13d214dc9528e9282df01b447788d911e21e64034826102de154c2628173192231b4401417380d201b44778261025605bc2a984c51b1a255c5ca81732cc21ef46568a0a82e701a40b7855300da23bc095814d04c213142d0877d0f021564007853d11e205cc835806f073d05ce11a81df22ce15c20b7c06d11de01a40b78031098a01a40b782fd0f1201b4477812b029a09844ab88d911e21e640b985a30f5e4204558417380d209846c6916700622e5428595df041d05be03688ef025605340348b95046a077c46c88f10f3209840b786890bc606fc6c681730a9e32442858d392bbe109c107cc6d2e1d06fe034826112ae077c2fe840d1bc613120b9c36d0daa078c10789dd048d053603688ef04c201a409589570bd608d40a6864f0d0d053603482610256255c2f58b95154212ba095c06d11de2364478879900d20984003812b0be2276475984d5029a05cc0f58277037e1b720b9d3c511e1053633e844a825701a403688ef03be236409584ab27461354246412b80d201b447788d911e21e640958031271a366c0a6412b825601a4130806d11de10a40ef97eb055a5394bef8172855b17ec133414dadee3ae2095c8d911e21e640348261032205043a28eb309aa4e34b7b88f10f324f12036c12b05f205340368c8d055a0be45238c8d074e01a413082b112ae17bcb2d860e856304f466e834526f60d8c0ab42ad80d209841d185ed12ae07ac1b0414d80da5d9a095c06d0f465e3403687a300d204ac1d185ed055a237a095c7a300da1fac63b88a911d623a4158884c80db01b4034867d10aa17ac61a406d80d205340368fed05f232340c88b9502565faa036c8d911e21e64036814d247e0ec63d3968d10cd05363d1806905e605343f58e0b145a15dc451439f91b23f4c465435199f2570c1a042ad80d209841d18a5712ae0d8438741bf873e1c52036c0690d6a2cfc6ba40698a4222ec0368069023e285408181bf006a23c46cd8d2e837f01a408182ac83331f842bd406980da0664034810311b206fc081895f181d01a6081806d0a8a0664034835104c21b9c1cf81970aca0b041aa83b105fe1a942ae874508be00e462591be8acb040c2b2439f87720e7a2b2c38b077a23c46cd87288a8b139c748419980d206640368261137a15940c4854511e106262f986ff0311151608184e703be0d4446c87c10ba2239c2a282ff0c011516130854505751596081806d11b206fe1c583bd11e2290c46540698332) (ReplayFast.packedGroup 6 0x25c0538459172a142caef8cad15421424840849d02561aa407181e912be49ec2e8813102a7130c08d8028812f00d477a80430256015400a89570be61aa407188d90aa64e5c04b895f24f623c40de87991d7d025e01a8ef500aa038c4ab85f31b1a04ac2ed8b951542025caa68a5b183a38dc0a9415b80ee18c20a9c55302a5025e2a988ef009e00d477a805501c623644ab85f3002a14f46c68043037e04ac2ed8b95154201bc04b81170fbe054c47888ef0f2600549cb887f17ba1b62021c03502560cfc1a38ef5172a2a8402a80e311b2078c2c38c9111de1e4c021415391de00549cb88d9006a21fc4b694b70f2630644868d5e82970fac1f887888257015400a80351dea255c2f986a9172a2a846c680e311b207a40f18009005e0ccc067801f1fde00a406f814b1922128c24f88ef009e14343c9853d0ab21164095414b806a3bd44ab85f3002a2e546c6802f00aa078c004801f01be2a841998fef03d2033c01486a90d3e038c46c81bf112e1ef4287853d11de127402784590f2604ae26185d11c6e053c26884c881c707a40f180b31cba48cc01484b91e6e4fa419d90b680ab00d477a805500d21d04bbc89aa80d33634a48834480ab00d477a805500d2024e6c6802f068901a60348055006a3bd45ca874104b626ac35984090a1215648748d3910b501a602a8035201e024c03489710b5901a677a8a8d0d5a417c4d7925b0e8217e40178c1c80ab01a402a8093894e12643574055806a01a4807805480d300d477a8b950a1e27e48ad4055806a3bd45ca80552b5247f46ad85ad0a1d015601a801f1dea2e543a085ed100616b40714035802a00d419b83390222363402a8b95292200bc0048aa100d201b40718093033225c42d185bd0295024e01a833900aa2e5419b8d8d005e255c5508015022201a403680e30012524404985ad08ea486435740e3a2b6143a049c035066e01545ca89570be62a844a1978c80d300d419b805512ae17cc6c6949111b22e545508009005e0e2c93d83ad00d223c45218c1880d331ac06f85ac80ab3a3c26a801500aa0eb465484d724f6476c4788d9b2ded015601a83391d1e135c19b8d8d0bf6256c00d8907022200540368607108616f40cc80e2806b0e2c00a803511b2015474781eb09aa01a423789f70dce250c4788ca90f323baa034c055185e07ac2fd8e8f136a01a486083ad06c61b444d387012f1901a602a8c2f136a3a3c26a81eb0bf6001c034803511b23eec04989430e0a210c071d487016a056c071409391de013c3c9801511e232a4b7b407183d6412444e4055806a005403880551b1a17e419a8093079601b4359840f08fe4a4c4a185d6812700d446c838b002a024c0cc8d9b11e232a456f409380aa363419a85f900e200d446c801511de1e4c04986b30dce01b41e0810591e232a4272409380aa00d446c838b08fe250c00a8ca911e223bc3c9804f0f8d01560388b9500d200d41c58015135607ccad485f301261aa41a1812b02a604144d183c1090a12e402a8587038d054e5ca95a90be623640cc8566825726ac5ca95a901261aa41a1812b0b4226bc3d98497209504ae2a989ab172a56a404986a9068601c40348035020a268c1df8dd5239614ca049c093172a56a42f981f3135601c40348035071600540a983c1033204ac3e980550b0e06fc27d88b880ab075caef805513d222e20ebc8d911de1e4c2ed8b952a9a0a6404b8559163a106c245886b23c621a2095c1530782024c5ca95a903e626ac034838b002a2e5c0eb954d0256025c2ac90811639075e02a88b8838f06fc45c41998fc216820a9c093172a56a44d58071002a16f408294271922054c0148115268232b44b8966106561aba0a9c2212b0a26d4357410580e200542de8b95135601a401a838b020a22e42a983cb042d04164d58b95002a01540df954d110a04540828a1281272e54ad485f300e2005403683c1189501c65ca8069006a0e2c00a887f24f60eac1d6815303e656a404985f307c60f7424d8a2d012e17440384153875a49ec8608d8d0bf211fc19a86b104ba02d4bc64093802a21fc1d6803524f60eac8608b9500d226ac0f995a9068617cc0f1869f0d52024caa6812b02a60a6404b41538ab210d46b5412b972a037c04b8559088206fa06fc5531e69024e1c58cad2bbe015400f8071096612f406f85030125037e25485050127207c2e8407193d2357c21b8d63183101a612d8d8d00d20d7ca908c2f0066296a034c03511b2077c477879307160054034873f172a1354617836912661b9c03683c102a623c2034c25b1b1a00547478bf51802296caa6811500d201b403881e306563fba038cb250d5e486482f406d930e3e6a034c6a9164a417c24c84970a1d00d600a803f09ae02cc7478069079e00d41108b2520be11ec8ef406989ae43044d884810b3248cc2c2925b03c64bc41a187412e5100d626b8e8f016600fc00a85bd079e3e6c01a8b110b06120cad481bf0be602cc00a80a70ba500d601f88f109ae3a3c1a788ef0f1e161c919929d03e6266491f8b28802b09840348015007e135c01a8d8d0b862ab4550859b2f1900d600a806904c200ac01a82f305f20bfc0388c3300da3c34919956280db005401588ef04c201a426b874500da00d417c82ff05e601c46198299247e28540668fe305820504a4881d709d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e147038f550d121c043818029016607b2050cd8d04b652dc03483311d1e015402180350ab2331c05083ff03da02cc052cefd05450286a5b88ef0f020fe404bc7eb007e06f204ac0430d3201a402a86e7002a3c4c06288d9130e024e4788ca91b362fba034c043006a02946c6825b00d21a6c1a0820d209226d4049842b085e1b92049c50f0a1203dc52a4069806a010c0528d8d1d1e01a404980970a1a143c05080950b41025e2158097003d028607188d911de1e4c02a804f002a363402186e70a0216b423c8393097e116c37f80aa81273a3c01a8043014a038c46c80691b1a096c2fc8055002a43a42ac80a111de013c065879301e2078c00f842b0a1226ec2c394b701fa441404940fd8dce23c443f876d2b5903c62fc83410d6227cc204850881c7038c4c140cb80aa232a050c5a1135a02563d98c9103c60d02034c035008602942fc8e8f00aa005403480f701f2017c078834106b21ef404a81e90d4e028421786e70196084c44c40cb91de013c46c87930dce02aa050c035008602946c68055072612fc22d80290dfe075a034c0350086029403484090d4e403c2874069803200d402180a51b1a096c2fc8e8f00aa005443f86b12c2e038c19788d900d2156400780a10332084c4c3870511de4e5c22d8793009e38146538cdf0a0203f408681250fb609143c0877d03a6032c0a740a180aa005401a8043014a17e40348559012a3a3c35880e31b1a0cbcb0b86e711e232a42e88d9b01421ef4ad6412b9832056c7e940a18a0203d41c9811b13c101a67478035008602942fc86b101c6236400c8d8d04b6015437380150a1607642c38c9101ea23bc027879300d20284055c6ef11e10286a5b88ef11b2084c4c3898b0f121e14344830f014101a66c6825b296e23bc46c8055008600545f0811700d25d8c050c793012754541d8406991de013c3738cf680ab010c01a801509aa3a3c02a806901260024052409389aa154c6b3801b0bf210bc204840712fe585c29b85330db604bc04284c10bad01a602a84d51d1e010c01a8069003e037c04980a1014b26ac5c495a881431354747805500d2007c06f809300861b9c00a887f1b1a17e4215847904b6412c1c989372c2e477c8748c910052236447780850f2627a42d8827111e241cc3e14093805e36342fc84792d4901a602a84d51d1e154c01a81e300d214246358093012f1d044d584092b1101a601a84d50aa6015404b836d03c600740348f0d1356260c2d64069806a13542a98055012e0db40f1801d1d1e0cc403485ac812f078c19e83410e8226acac48983081e2af202ac4d51d1e154c02180350d2e054c34d86991e2a255c5fa95a90682015400f89711e56081c47780970b0e02841c9850d08a234e402c888511e2357c2b6878f13d2122c055960e8143154c26a84070a6615b444240978aa613542848c6b080e34e429b8533014a028413897450f11015600c900f1b39010e01a80151dea2e5402a81e301c62364021874104b626ac04b855302961ad40a9801f1ace10bc203897f00be0d340958c9111de1e4ca5b83b082a7129c1d0414b8d56254c23c8d67003d025e02a804306760cbc4d5825b0e8200d477a80e303d2078c5ca80150296025c3558953137611e4207847f0302007c0148d670ab2025422488ef009e054c2e8811b01ea03c4287415391b223bc3c9800f002a21fc3ec87810efa09140e98d81029e4e5c065c51b11d1025e02a804306760cbc4d58741006a3bd407181e9172a00540a9802902aa101c04b895f087225c42e8850f037e03c404a811a812f010c4d58155080e01540f481530052052c19d825b0e8200d477a80e303c62e5400a80970a1e14242ac845b012a43a4124811b003617443ec80cb038e1b9204bc04313560554203805503d2054c014833b04b61d0401a8ef501c6078c5ca8015094e025c00f855901ea116c04a811b0ba21f640658b4f038f1df45a6415580aa1a8435a814b008626ac12d80351dea038c70281c702aa07b647781bd837a23620ebc5d1023506f63c983b082ab010c4d580550d4238140f18ca70856007c0f481530052052c19d832f04b61d0401a8ef501c623645ca801512be168421c81bd11e232a42e88799037e0254007811b01e2142c3c0877d02aa479c75f41c78086096c05c41bf8ab226b20a9c0550d42052c021833b065e26ac01a8ef501c6236400a815312be10e436981bd0ba223c4654950d0f32113c75f415380aa1a840a5804313561d0401a8ef501c62e5400a887f11de356c6d983930fbe113c4788ca9016a16d48c7414b80aa010c19d89ab04b61d0401a8ef501c607a45ca801524f638dc2e8812b0ab202540a5850521d2006c078811b005211fc3558393089e02d46aa414b802a010c3a080351dea2e5402a81e301c626ac0958559012a38dc2e8833b03d2052c28781530d5611e423f801f2f5a00a20a9c0351dea2e540a5850f002a010c3a0805503c6038c4d5812b0ab2025471b85d124f60cec0f486a1094e0e4c00f80f5023600a422780b5169d052e02189ab24f6356a095d27b1ab6025e2848d6b094e12643554043806a3bd402a80e303d22e5400a8d8d12ae2a842f986a902560cfc02181bf012e1b7c284850b21021274aef80a708b2071c4d18e37029617440a941c7806a3bd44ab85f3002a010c6c681bf00aa) (ReplayFast.packedGroup 6 0xdfc34087850a7a236400a887f119620c43b6807711722f741c585b10fb6366a01ac01510fe22ec00b88ef0086251c3f0816b0b6200d450c8c81119500d602188bb002e23bc3f0894708c600240ef8015006a5faa021c8bb002e23bc0ef810300120054021804f1cbe1f9c1b290c107be17ac33e8b7f05b61e34048404f9152005443f88f10ece0024027404391e222ec00b88ef12c2010c454404f823e0a92021c009142a047c00a86ed10fd00d628a83152179002601a88ef002e002445d40358012040c46c804f00d223c43cc801510fe1d9c01a804319c6015403887bd08ce01b2038c0550012040c46c804f00d223c43cc801510fe1d9c01a89510086338c03895a90be63afa038c9af0bf211e45dc874480db254475f87c30be63dac37395a9032a4c02034c7e1172e351413887da80ab16c402a806911e1015601a804f12a2010c67181df0012005443f8867115201543de87b908ce21347e888e90be63dacad4819508a225bc3be8c8880ab005443f804319c6002408188d911520e543cc87670f8a0dbc01a804f12a21b9c6f585f30e8a0cbc8fe404f80da0024081804319c6236400a804f08ce1ef45ad89af0fc223c4654879903aa3afc37385f30d561a043cc847908ea075422a80e4809f010c0048103009e01543f088e91c76084a02ac06d0012040c46c801510fe23c456e804319c622a2027c0090206010c67181df002a219c02a87e10f720d1c027406d8012040c2d88d9b00d325f43f08d450fb5013e02a87e1009d01563158068809f05fc473887f1152054442640438012013c5ad84670d9a077c01a89b512e2024c00a80ef0206010c2c78745099625441a1869b00aa38dc298860b272e0e2c07086b511b2014c43f88e91dfe01b403885dd04ae1cf2038d39700da014c2ee873d188227d412682552dbe20fc32d842080db2e2c455886911e6213c1628c7480ab040c00a88d911e21e646cd8ca91515010e4b8804f16b603bc36689b5002a1d0c02a869b068208a46a2806d00e2009426084bf008501c634c89ab0012029438a406d8012040c46c805512e2013c5ad80ef136a1a6c1a08d4511e21e641c586e7002a1f3202ac971009e2d6c0048467006a26d40498103002a0154036807100d21f644be833507de250a038c9ab0f6a0cd4860847f0d6501b602a89ab002a00d44da8009009e2d6c233897101de01c404981030ca2103c35981e9066a397c4af806c80ab26ac00a8035136a00240278b5b08ce25c4077807101262e5c980805480e304d495b834080ab26ac004804f16b6119c01a89b512e2024c36681df002a43dc02a840f0d121acc3c283350aae111418a40558e860024081801500e2025c3718054812f1d0c2eb804280e300240818015135600d44da8971012611fc359833500ab1114038404f806a26d44b880930012025c4d580a1009e009c02a40a1812e26ac00481030fc200543f386cd0d32028403880a588a23a7c65340a1802a002408187e10fce1b9c46c88f10f3221fc3b381d4812f1f9c3f089b5002a025c34d8e2a812f00d44da897101261d144a887e70fc200240818015009e009c03640938e820cb2027c7af12e226d401a8009009e07a401480c500aa26acad4833f0066099202ac7e70fc2040c00a806d00e2114402a407191b223c43cc887f0ece37ac781406d91e223640348055087a380457b88ca80d3366c46c88f10f3221fc3b38ebe809f002408188d90fc223c43cc801510fe1f9c4da80350c0e206c3598415081e1d1402783412a3a366c55588a8809f040c46c88f10f32005443f8767009e008c37181f900ab523c324404f91b223c43cc887f0ece299432881f9008714cc29d8557161900d60048103002a001c2fd81eb006a26d44b88cd3185e03bc0628b5b12821f8403681a8806b002408181eb11b2005443f889d08de1edc67186e70fc223c43cc8ccc8013005402186e700aa002426b88d9012600d40048b9509ae109446c805500860054477807100d25d8c65488f1009e1e4c565407180aa23bc027800909ae00d45ca842500861b9c00a80710fb633da038c03500122e5466988ef09ae23643c9868b01da0d1c03886b51e56025624787a680e300d40048b9519a60d9c02a88ef009e135c34580ed02ae009403884d90e86132c39f8015080a025429e855909f21e043be845505020a4486c864d0b19025601a8009172a1a2c26b805520c6334c0768157004a401c39f8071080a010c3738511050e0a2c3c582670c7a2262034c68b19a603b40b7400980aa010c37380351d1e01a404a89ab2b520024a4880cf0be61a944c3833d012e23c400a93971b3602842d195ac814326bc2d640979d1e0254034802f2b52225c02a94910086033c4c388d911e21e6400a85f3272e07cc373887f012e49ec27240978a7a04ac478409580d200d46c685f9067602543588409012e403c64f409780d2363419d85f9012a1ac420484791d1e038c12d84e311b2015402186e7002a16b4049c199012502560348d8d0676096c01a86b5012a403c25389711e5652dc47785870b5a310c3cf40959b1a096c03480950a1e14240758a54812b1ad40348d8d0662096c7478055008600d4215842f012a25c400f82070142142c87480ab012e0944a128107014a036204bc25b296e025c47740ab9b1a096c87494b70086)) (q (ReplayFast.packedGroup 6 0xa7403780bf023a0f6a015c009112a22a405988f1071e024c41880ab0616029442688cb099a380405a8041092200ac7384041871e22ec02988e70456434c47585f3148623643b28b5f09e2161c0208be915a61b9c2d8974721521ec406b40b59c0222ec02990bd11ce08ac86988eb208647442c393588167024c41880ab0616029400487e1014e42f46a740ab812620c4474806d0fc22e1c04b406d91d222a4004806d11290296049883118f220c442680931152002444a886705b202944748ea111e21f84705887f1816306a052c009112a20c42ac8093014a21fc05080b90cfa0ca422f8378814321340498009112a02ac473867d08be0282055c8a910ce00247ae40a780f64052052c5590012225414d82ff1c16232c75587e101720256ae588f0812720c44548009112a23bc00b88bb0ab20254426809311d2223c43382d9014a21fc17f8eab1d050296426800914c502865c288f0812b20c44778017117622a400480951129024e41888ef002e22ec2ac862b0012225440b888f10ce00445d188cb00021da404981f4812f20c431580090fc2028404b8816814344ecad196e30432226204bc84d0cc21f8446587690c56382c3938569023e59ba049c65f1196111c3b4862b007e23642688867001222a444a88ef002e2e7c45d88eb0a3a01bc0498095a23a066a049c8a90012225442688171c460bfc1d2838b1bdd024600488cb11d2213441887690cba02442d8800111de1f840d28b552cdd02462a384470ed200fc67988d880e322a428988e9002a21fc01bc01101222e8c03887e1006e219a048c0090e26230a046c0091fed00de004889511de154c6f19565011a05a401b408d823e2db446d4071945a391c510868880db2d2c478406985e61f8451687892f4643dc23e8523205501663cb8c4e806f213401acb7b11cd00be4788009112a0e3c7384015852e0054465803f00123e4426a8553006a00c401780a7110a00dc02a8b4f01f2141c2d68de30932364452d85f923b100de2a9868302d20a22017c031223a016200ac0151196154c0178c29061e2132017c76b0aa6002444a8253052e00bc3f0803108be28b4422868905860e3401b85a5192228d43dc820908ae1aec03440378aa61354285904b1496029a017c2970012225447788a911d6213443d85872096029c20d911d1226239a00ac19d052e002444a8015005e11c401ac00909aa154c01a85ed016a05a489b8d670a1a189c09c89d7229a2fe201ac55309aa1a2422f8a2f00b2015418a96e514b500be00a8f911195005632e88eb023e05ec3b58c7e802704dc4954009802623a401788cb005e00240098015272e197c22387f6805f00bc0098009002a00da017c009023e004c0178035006223bc6ba8c5f002a21fc47388e90caa1c64837876b1eb500d645d810311b2014c0098009005e317c50a801510fe133c00b88ef03be00d447e886d0ed62e0201ac01311d2005c477846703be005443f80350fc23d5c3dd834710ce2b3c4184035802a21fc00b88ef08ce25044789599115100be0178035117608cc1c84035805e040c46c80130012285400a887f023e14840ef956500da133c01a406d80a6238a01ac8bf27fe3f52017c0130012005426a8553005e001c2f7842f01ba359c0368995223a38fc0088071006a00ac2978a350fc21dfc31388f128c202343d583cb038902360098009142a001c06c951b038901c6286801d02a6279201ac9950b0e004c00488ef0b5a00fc478802d062200d2036c553005e1354217850d1ace17bc5fa90e8805f1354be5802e80d3154c26a8dda806b004c0048a15002a122c3f9402f805e26ac2a984d5001200d4aef850b00d2006407d86c080d3135401a95df01be007c9e084d5006a577c06f801f00d2154c28696d113560054ad3855302ca3a8a034c0352da21354aef800f0aa6142c28680df005e26ac0098009002a0e0c0168c0d03b6255c29f8e472c0a0f9410d8617039a0c5201ac55309aa004c6ed402f8aa613540098035005e596c4e8403589aa5f2a009c06d0cfa00d42f58069002600540908b9509aa32f40c78873086213dc3c2878b00e2496c1f2907a80e301b433e803500d2004c09085eb09aa32f443984f70f0a10c400a813509b22e54131874300e2002404887e126f2570c046409191ae26bc3f5407180d2004c01a84d70241010e021883080db01a400980092fd501a600a8013006a09bc12d8009142a21fc03487211a6a0d7c18288f1045a1d9c08f8bb50f861f142d88d9b071627a42a98ee31fae0d02034c1df0012047c477801303fa23aa027c6952805010e0008b631195004e01a8009142a1a0400981df04b6415c314830911de154c6ba89750e8a08b41a38094802700d40098681061e28bc00a9037195223c40048a1512c223bc00089f0802700d434080131c8e135402188ef001228549d1804f00d901562a984d501be09f4286401380e2010c47780350d0201540098975030a002450a8015235617ac01a80090a2e05ac6e3823b12f6174c1bb811306a1015602188ef2cf6002450a805500d101c602188ef00122854036d67b00d335d41d84055806a1a040c28975009f17ac0218681006a0dfc00487eb17e2371c39a83771736250c25395c307d1010e01a8015001228540158031023e010c3f081048087002401580350062) (q (ReplayFast.packedGroup 6 0x22a40068867005e21340108ea111e20114015809b006e0c52010c02f001a219c42688a9001222540208045005e00ac04d800d26160c52006c009008a0bcc0178817008a00ac04d802f001a008415a84d505e6302402a4021805e008447880091176005c47787e1014e353c33e85eb007500860048895008a0bcc43f802f115200ac3cd876700d2013c036817517d21b9c08f85f317fe1a54010406d805e00ac43f8009112a1d9c04d80ae80d3208c474404f808a0bcc43f87670f820024015809b005e2254057817506f213542a985f312de4d4a022c04f008a23c400488950f3622a41c788cb0eca1f1c00088ef1b3600bc426806911ce434c47594d90be616c4015809b16f620144338e8d12b901a602288f1009e002444a88a9071e1e6ca6c90bd0cfa0114478804f11961d94004889511520e3c01787eb065249fa027c8a9005600bc426809b009e01a4756867d04be11aa034c04500d9013e004889511520114478808d00122254454804511e20e3c015802f109a0b940278ebd10cd013e4738009112a22a402288f1005e2134015809b0d2a013c43f8767015e434c0ba88eb0042154c26a805512de296a010c84d11ce002444a838f21a623ac3cd8053117608ac6248020809f00ac04d88e7005e213412c804f00a608ac78288eb0be6332418b895109be19048798cc10d8643744ff8b710c0d013e01781b6808b00ac454802f109a0b940048895007e23643d08069008a28bc51684d50ca61f84477834b00e2239c4b28b79009e219c60583172ead01c60348045145e00bc426867d010201c2022c02b115200bc42682e50d2a002c502807b119600bc426802b013622a40048895008a1db443f807711ce024c58a40778cfa17ac70e8a931779011601588cb00f601dc022843d012e19f47b1409780f600bc01588cb00ee011421e8ff30136002444a97eb012613b443f407780de01dc43f82bf057a46cc734870908390116465802b0a8e011428c407b919600bc426802b013623a48c1809110fd01a6015809b1176005c47787e10f12157401788a91176005c47787e10f0e014c0048895007e23643d080450056026c03d88e90d12124c475957910fe01a401b407b9176005c47787e1217a01ec6a7409393fe21d40e84045808a1cb44548009112a024c4788deb17d1024e02288e9005e213433084cb1152002444a803f11b2134426788cb117628b43f088ef1a7e21fc0278037145e5d5c77888fa809f23ac08f90c8808b22a4017884d0e66132c01582e50012225402286530cfa239c027809311de0d2c4b28b7910ce0c5c60540938be619f4329802f0e5a132c392802b0136002444a874501261df43f08c4f062e40bc057817512de232c26684d111b2166c24195688127239c454802f109a1ccc39684cb0e4a00ac0048895014e23c4627838f0a860c5c8e888bb045621fc010c02111b1013e475811f12410116454802f109a08e43c3804511d6047c049804f11dd024e3968009112a1f8448f404591521cb400488950be6024c43f804502ea192c37386ff123d024e01787870f16024c47787eb002e00fc46c88bb09a2154c46540938e5a132c3928009112a062418b8c4e808b1cb401588a9005e21341728009150500be01780930156026447888a90056026c04b80b3008a21fc3b382cf00122254340800f18fa05d496f857506f102ce0048895011b023447440ab80a600c42474099807e236404b8093005e00ac04c80310156133c45d4099807e025c049802f0056026c4548009112a23bc00b834b1176154c2e08099039502ae473809b00621f8445d8d050f0e097c47486530bba30dc01888bb0fc21ad43db80a58b0e2f9a04bc02f0056026c0048309012e23bc01888c2812f002444a830910ce03fc049c02f1152002444a82330d0623bc3ca8017117613542a98a2f1d6e285c161887f1816506c4338a2511e200fc0a1402f919600bc47487690056026c004889501260bf404b803f11b21e8426880a511de1f8463b87870f12239c2ae85dd0156506c05c873c8157232c47486530fc21da42a185ab2cdd029646580a18002414204bc02f00122254478879b014a22a2049c009112a22a4015887f059e094c6058978805f00bc465802b01360024402868105fa341400781dd0f9e080a017c8cb11e21d94004889511520e3c93f8575119600ac04d8009001e201434082fd1f1500ae04988310056025c1bf80ab045602844658a190fc223c43b28009112a22a41c78e011176014c3408d4f16be17cc2ba8587005e219451d8745016640bc70e81750add02ce0048c60815702844658093106200ac04b8a190fc223c43b28009112a22a41c7837f13d649fa04bc0a1012622a4004889511d2025c478879b014b0e3ca6c40a18056024c41888a9001222546528f5711d21f84478808d9bd64232015c0931062002444a884d014a014c45d802b10ce02ac01f88d90fc202343d084cf0d6a02cc43f80bf0aae028447488e3171a05fc47340bf8166002405580930fc200ac052809711d2029c05ac1772fd502ce04980ab0fc22134454802b10ce0b6400488950692506c05288bb10620bfc735809711d22df485e88e6815700ac433884d1152002444a80419d4223c2015c8a9109a08e44188009112a0c2c00880b311e20e3c01585571e3621fc12982cd0ece) (ReplayFast.packedGroup 6 0x2c00687e700ab0dd45d687ba808b18ac006800b002e0c1401d852b14a628bc47888ef271a00047124043906200540ce862b002e002c0068251132a1a2200ac62b001a002c00b8305002a010c022832714be28043c5805524da01a40308e9701be00440e089ed0ae501a600b800b001a20840278436808b00540058017008a236449a8830808b005426d8043801a01e400b4015802e00340058305002a010c022803f11b21f942688a2d1091011600a872d0c5600ec478804514f5010e00a809b0c5600340058017009e01a447880432f1901a6006800b002e0c1401f88d90fca134401bca2d1195005604d862b001a002c00b8305006e01a43f2852b002a28b443f884918f609641d981b516de0232034c84d001a002c18280170c5600dc04d88f10086015451680b12f19015600b800b001a212460c804f8d061dba021c00d0016005c182803b0012225493d87e7008628b443f839d0e750116006800b002e0c1402280c90fce28b46cd40458016005c47780010aa65e3472d884c806f00dc01888f080870034005810b14a500de289862b006e02844774037801600342958055002d00c6289800d00763a74a5888d9000200b606488ee802f005c006800b060a14840648a5314020dd4a9e8c570ca614f445d80310d0200b43b985dd11d100b601688e680630034005852106ea1f9c0648091005b005c290800d00160c1483c4017801a002c18288bb002e23bc3f38a5306ea00b473981a10c362ba2016c8e70016003445d801711de294c06488d9099e194c1ba825f060a1dcc2ee85df001a032400588e911d62584338400b805a014c005800d0012225401888f1006e1f9c4b080432a7a313c3b3887f05f242f430088e68087003401b800b005a00c44b0805300e2232a01bc02d0a4100c6016800b001a002444a9037006221fc01b88ef002e218442382c700d227ec33e85eb008a05da01bc03110fe002c0069037005a410419181770b62010c188804f1aee00dc118404f801a002c1919041006240dc3f2803f005a17cc37f8fe51f4a01ccb4e86788087003400583232076410401890370fca00fc0168c290aba010c1db80730cf212f47f9800d0016410481b802d006202d2021c00d0fca257c03b81271df900c600687e5007e002c17c83b3217a3f9401888ef208201d2018c02d00a600ec3d18bc6805b00c4016800b001a013c81b817312c223c443f804311dd013e0278031005a003443388cb0172213416f807100f34414418407780fe100203ac00d14220ecc191895f0c7a0aa2038c009012a2252027c84d005a2bec006804f24f61ba2027c04f001222544778d5110cd013e01688e68063003402788ef005a00c493d97ea809f00b4006804f1f2235d40048fbc809f00b491f87a30016002444a88f10116313c433876710fe0a6c41888e729722132016c00b001a002444a867d005a1f9c3f288f1009e3ab413982f910fe1d9c02c404f801a00b43f288f10fce23bc0058009112a010c43f8797119601c4ae540438002013a016c00d001619f47238a0f10fe00b43b688ca805b002c006867d04a2391c85e82c3141e21fc0048d0d0bd62ef40ba802d11b222548a088f102fa010c477402d801a002c33e8a0f1a1a391c2f58bbd02ea21fc85e82c30012225401f88f119524502005c00b001200b40498075038601dc43b856b129d01de049800b001200fc478807900ea070cb70807b001a032401d80771262034c0438f6c8127002c01f938d001a03244778001001600fc478803b1c4900b6005803f11e200ec03d93c5001601e4006855300ea06ac01690db0622378a03ac00b007e23c400680c900f2002403a407b801600fc478800d019223bc03c80090b6200040e18075945e09cc17c81f08017002c00680750a2622ec474855300f623c400a83a910fd01ee2a988e9001a002444a87c10ec6024c03d8a090f2e5e346288c4e812723a43b187c1001a002444a80e904a20164341978c80f7002444a887f073a23a43b185532836219c4188de305921aec6ff407591b201ec03a970a80f700343f2859680eb002c46c800d117623a4465927b1c0e134447780a11061002e46c800d09d2005c26788ef0fce23a432f800b1c02232c3b48447173e23ac0bf8df5014a239a005c01711de23a432f800910ce00343f384e900a62364267803b112a37b412f883113a6024c47887630bce239c6868569109a01d4475800b05be0be45cf843d013a01ec55a96248127005c274800d11de1f9c474805300763e44236888c812319c41ef4069801223bc00b8634806f0a5c9dd80371e9201a2046c00d05f20aec7e68bb680f7003417c87410e8639a46f48a1d1c6229643dd80f5080501dea5b8d5f11de23c40048895189e1d8caa788f280e323c400682f90a2609a41bf86811a0a062c0c2853d001e2c2c0b8819f07ce068c46c406d94fa0dc2034c8211efa20ca02ad27b078d013e0048ad48077002444a87a10f3600ea022c3af13c501063eb96f51ba900ee3cf88d8806f212498988d0806b00fc46c402f85063012015c741036100860968a9c801b0024015809b008a0034465802105e62012010c02f109a22a4004889510ce0104454802f00560034465884d004200d433e854708d500d6017802b001a011404d8091062900860048895006a219a006c009112a)))) (q (q (ReplayFast.packedGroup 6 0x9d406b40d38bde034a062c7e30189045e2b185ac8227158c2d440058ac60012001c5630005043e2b185a68217158c27341078ac6121206dc56301b504162c188d8820715f446c41018afe236207fc59d11b1033606688d881fb166c46c40fb88f62362078c4dd11b103b626b88d881d71e8c4aa40e98bf206e2072c5bb06ad038e269807881c32b1c032401792a2005a06fcbad08e5011e900804681bb39a442f40d985e2311a06bc319100101be850806e81a740bc0bc40d18bea4c02067c2ed15d9032e2f58ce481930bbc5fd40c586ea1eb205fd049103902d6113903881670c0461140b18cfe32e2052c2fb014902be2f8870e815717ac2c440839012020a053d28d00fd0296043884b12a2062c94f82bf0e8239a4228930125e214ea050c087244d027672788f4802f5b4400b40018002125204dc0012079026600092e2812f0004b93409580024ea2049c00124c102460008d88811b00046c2408b8002156a041c0011161020600087ec80ff0004482407b80021fa203cc001121501de000855e80eb0004469407380021582038c0010d1901be00088fe80db00043424065800223da02bc0010d1d01460008918807f13546c8803f05de09646c692fb14b6553415d828f02224cd2027c92918e100f66ea89511f821f7a01dc55500be375a01bd0af1129002e00592f2805b19bc455402580024a3c44386131161005602988828027004c1de8261007e005401180250582305c10f8193067a0d145b980ed01b100960008015004e004caa583bd007e21641fa822303ca4ab401292fb12a230d4293840d085a07ea012c015007e009c1de83f5044601b200ac015004a3f3c2bd81171929009613083bd009e0cfc1a380130076098401f83bd002a00940a6912d009e0cfc1f68347058601440a28745006e004c02b82f1005a00a404784e724da00f4450402da49e00b202bc00104c200fc1de8015004a0534896804f067e0fb41618051028a1d1401b81370026552c18e808325ee493c638404f84c200fc1de8015004a053489682c300a205143a28037026e043c97b924f0002004caa58c71008900f652680d10a9210fc41b403b8002349201bc001077a43ec17d90270af6098401f814d160a1fba012c44300ca0e5a00ac013077a098401f82c1002a062c0c1844300fa2dcc02b80d8802b000413083bd05760b0c16080132a9600943a28141032e190c9568dd5002a4a8c6c28465008900960008261077a0aec16182c1002600940cb8cdd068e3494016c0012a9631c2012c261077a0aec161803f194625445ca867b000201bc4854013877a098402782c1004a33747808a6f043e33e4009802d032e17ac3a28627081600f2016c001009e09841de82c1004a3374780821f19f2004c53782bb058623bc0c582ef21320bec279807d0c4600541ad80290e7e130425f853b1b0a2932012c261077a013c1608025027a087c1998442804b00b401286b5068e23bc42c87a6805b0004012820d0dc212947138261077a0d1402782bb11de00fc0299459050a0a1c90c850f0c4a2e5401d807d006d00960278025005a00ee13083bd05760b0431e803b1f9d00b6000804f04c20ef40129099068a0aec160803f00fa00dc0cb8027005900960008261077a0d140768347009e0aec16182c111de00fc0128c0703160bbc17d84f3030601f4a29801501b200a426084bf007a14ec6c28001149a0632037c00100e5009613083bd068a013c1608071004a01bc03e898f0ba64ab2037c261077a013c15d8ca30bd601bc311407392d22412012c3bd04c200fc0128027006e065c38485eb12f64ab2038c261077a0d14160803f00e600dc03880271dd2065a039c26100fa0acc4dc4071800209841de82bb005b00b490e406f850a1282036c3812559013e1de8261007e013c1f9833c809f013c1de8261007e019411192ad07024bec29685ef186901a62f7840b0c4d019622181ef00322b5a028d37b006d013e130803f077a053489682c30be223bc0278087008a44dc000882b1499013e477804304c200fc1de814d225a0b0c5268045800223b2021c001282d00ee1f68014806f0cf42118344806300043f7402d87da1fba010c6ad07b21aaa00bc0512a990056000823c801b0ba441e400ba676128c22e9119246a417c904400986d62eaa000c00b002e002400a8021005a003444a883111960004027867d00da2134295887f139623c2000c00d0016005c01688cb002a0084418800f000221fc53e803702e228ca000c03111b2151c0008bc0806f002c00b8015004200b44514031802e135c005803b04b200c401b87448077002401f88f100022f9201bc015002e003400583050bd6019467240318016005c00a80210c12003200ac01511d100b600a88e9001a002c00b85532a5223c41828001001222547569057036e595a000c5b1002a00340058017060a23a400088f10fca0c8c51680308003005c2d887c1000227a40378009112a002c00a88e9004200dc2a99057036e21fc426883105a60402000c00d000200b46cd4037801a002c00b83051d5a01a4018c00111dd0056005862b002a0674022868900d223bc0188081000100c60188763007629ea018c031001a002c00b830511e21f9401b4031802a067431580450d1201a447780430a26151c00080310f3e3d0c46c4069802e) (ReplayFast.packedGroup 6 0x4c03680c9006a0ef41e283c3007e036c96f8117056e4c9208ac25902b20452047c13704b20aec96d808f005243ec1ea96c30a0a14a452840db826e006c12c88410a1e10ac97d942d2a9a55b406d40818282168c161810f008a008c150813704b21d14243813101021edc90c828b1b62051206ec5a300ee04d41ea40238282168c087825905861a8c0308757004604dc0ac850f08565564aa68a89016e06bc06e402382820c4c08786a304b201841618d4b02761d1408781410626096403082c31a96015c08f8afb0d46007486c8cc1008a168c9798149003603b493682b90716290c47891b3004625c44fb402384da317c0118bd5042255420a2c00f00da04f40e781872009050e5ab88aa82830114087825905863c743ab828f051a018c00f8163054104f6007806d03a504de26a8b95117a04d60c1843a826302043dd4115830643ec15e81c9022a086c1e6412186f61bc2087c04511520b4443f40af821e02bc2188c9127f9045e5fc8b4082231d042fd85f9055d043e2f58be28217504c0af8922810b049c51c8085041a5d2c08d41078e1609d2081c2cb008903be170884c80eb01d4171882c816b062c7f440418fc62f441d98041016a47fa00bd33b085e40bc26a8555267641dc251811723ee03bc0b0801681c72e4c9ea8e4480730bc482e80d8802700e400940cb831624b2057c5eb0cfe3422045c0f1152d01e6178806a80cb30548da85d480a74bb417b404782065704082403d9016316cb4281008047000400186b510ce0144a188065124627f4023802300f201943bc922d015e20ca011c6b5286227f403c806500a209643bc941315fa1d2494382110eae1a8c03087451e3a1ecc09d850f085617f2001c0010d6a219c001803d2fc60f0c96d8023004e096401a87072bba1cdc3a285f925f61754160821f19a21abc083801b0932036c3de82872a9900f61e192db0046009c35a94310e0e25acaee803118f60bb427f8f9c800700044338dd5000650c44b58031012e29d404789868007375435a825917a2000c03c8065007a1c4425f84b50976022c029913717da02440658c911b0e12a421585050bfa21041f040cb8122019403c86b506f6027c1f0405380a60194028825f2825022e25f806500a2021c72285390a7a2bf201ec6b5000601946ea803d1c8a027201ecdd500821ad40018bd104b2022c177809f0f660df480280cb226e01b400781a725be032404d803d080e17f2065c2590196546442040cb92a21d142fe841300e604ba04fc2ef04b21ef4657828f06a605640b189511922027a057c6b7014d022e5e88065011601e2046c25f15f9022e04883e080f3262445740039baa096401a896b000613546c68e9114b64becaa682010a7604448d983bd0fa212dc06d80191dad000e4b58dd517a2096401a80790e0a261c3e88fd90636023c15d82ef0246065c1fb80070bf604f43588107003604c4001827e80f3375412c87df255a46cc03c873f13ee25443558fff03c211d400f91f71b0d01e63ef91b3255a096474887450bf24bec29d8535096e01cc0ff8ed701b25cec378404b8cea4f42010cafb28250006010800111d500e68d987092402012a000c6b711ce219c0008039008a46cc3848c150bd6267403c8043808601fe33a8afc8073008401c808b00cb01fc35b8064811700e443382590026000401086b5011602342fb81912bea0ae4ae484fd237a1ef454282852502051a046c8670072022c12c8013124646dc57d8b950e8a3fc4065408b84b2004c8db808992462bec57e404791a21adc466403990ce096400980010d6a00d460a899d0216380401c82f1057628a43298afd008900e6000886704b2004c60a899d1c02014c01c87df204e0aec16181208073219c35a8001182a17ac12c8013006a267408580390c7a0ae41618759008900e64ce82590c42102c57f80390f7a09e415d400180421ad443382590002011c3ed87d9002650c43848efd182a17ac662831b2b920aec046863d0586057409040478d6a0ecc8d983c50e1229ac53484bd169250c460a80ab0bd62e54b4e80470022022c15582b71d51000600083b30061011e04882590ca219240c586530c72014c0719413008d01e61e191b308a62c1c01e8650805717dc2fa825905e2556494f802a800300844338259002600042f594308027480477487df237a0acc014400190ce0084000819103261ad412c8035286230545ca80130f9e00c409a810f14ea00e466290270c0601a42598ed92cfd004e0008191286230543ef87090c7a263c5d7840b011229d40184001a36e004c35a825900f21d14ae48b95237a50c4057816100024a04939407984b20ae417891b7026e215c41d8079049e231209bc25905720b0c8db867b008f1ae403f40218d6a219c12c85f30dfe1ab401091a30786387c0f385791379008635a82130dfe17cc0238fcf077a00845248134808f17cc37f86ad0426096401a8abf026a1d140238415026e46cc2df81070a4a572209bc5f30dfe1ab4109825909724b7423a91a923a6361c3ae80191f3d04d6018809714ea375472a412d849631bc1b2846082571e5c1cc80b8824b375404792fb0a661134014412192920112015c5eb0055047e2fb819115910476895822509c103a622880e881cb19fc072402188de008206fc99d01bd039e35c80e681af)) (q (ReplayFast.packedGroup 6 0x76077801a800b0014085401b8cea3932002c03b01c60ecc01a830d010e3ee48ff80a1295a4c946ea92c52576101c093811b00fa00748a38ce1000a11dc05b801b0366021201dc0490076038e4918073154900ee00988f11096254401d88e901ce23aa01dc67500e6504c043853d1c9e252c071803b1e5603a206ac1830b9102661dd8fe6802f45745cb894304e20262001c003002d00260048a7e818b002488640c18006482205fc0030d8d02c60018436815f000c28f40ad800602b204cc003013102a600480ea812f000c04b409b8006265a04ac003289101ee001848e80b3000c02c407380061e5a034c00300f5019e001888880bf000c459405d800621c2018c0030061016e001883a80ab000c462405380062402024c00311dd011e00183848083000c47c403f80121e9201ec00310ad00a6001848f008d007604e80448027000cbc6400990b2000e02280290006002401e80c506ea43d43f18035003a044c00c80f504860b0c33d803d0052000c00487e321ea031401a801d022603d403480f923920dd400c824313fa3e244678bd300821d1401f902f080e01cc00985370b9e2c32020c7410c2a47da01fc00300124104014803d0e8a09ec0388624803b00a40018009007a1f8c02a803f05860074001803f05da27f487a8c910416081c27e83750fc640ec19195f51bee1d7c3a08db1052500a60018009007a031487a8035060200fc0898003001200f487a87e313fa0c0405f83b5076e00a41d6837506a603e43a093692e3e32846dc89870fad00fe001813f13f900f60048867000604ac02980ef070e000c00487e31f12219c02980ef009205f4095803f008200f201fc00300121f8c7c4803f009210cc0be812b006a016c43f88e91dfe22ec47584cf1909016e00187e318de0eb4096405380120124029800302fa393a029c0030012016c0818052807f0024001804902fa219c820803f00b603bc33d405382562522024c101000600243f1805f00920ecc3ec972f17a2017409588671dfa010402980ef04be1192029c0030fc60ecc3ec972f17a23bf402084c10e22087419284d51942014c50e9049094a026c89490e9022d017e004886700ba03bc001812b2082248c232405d8012012402dc00317a21f8c1d987d90982016c02e972f0e223bf4050823f268633c44d9405d80061f8c17a83b317a21f64260896b22be261c6fa8cc5021a02fc15d909507fa3dc435884991439016e00182f517a241040c582a880930024001803f00a2040c09594f4807f040c00488670006410402f4023860604a402e80c0804315cc9eb81390e610026478802100122ecc06440098192019c01080d500b6008c004875b10ce012444a40098042035402d80fd00ce000c01180090a7a155401f8675012a2b44a054095816202bc05480b4807f0354010805b00ce2be4011c0fd01da025401f8a350aaa008a02dc0fd0006016c40a8a1d086203ec74d40d5819207dc03380d502161d6c0018c4f132603bc426885d1c1e3ee449140d580ce00843ad805b021603543cc87c318e613ba085c10302130f5c43340cb906222ec127884c80cf019c05cc25f00fd019e0108bb300cd02be17a85eb0cfe311406540679062219c1718066813f248c548405b8d9a000c057805a811b040c033c091152100f612f8948805f08bca094021800602e41ba8067007a239c048802f0e920082017c8e70e9219a41e9802f0006019c05c91c919060564334808d0006320c62f837502922f0c04f408d9fda46dc5338e1703161e741c589812bbe113c85d8650805f02e4046802f11cd041608e812322550236001837500ce00f63ab809c805f19a403380030172320c1ba802f007a023402d8002807b0bb412c803d25da042489c92cc807b17cc6608755007a1cc2017c66900ce02e400191c919060564017808c81bf1d6c052933c8173040406f80b900ce1d6c4738d472d7e219c7b4884d020a212c0528951035a14f459c41058cd20f4a080c8e7020a393c08041058172037c334810b0005040605c892481bf239c33480b901470244a09406791ce019c0828af880cf037c080809d00060c0c1ba93d700c215cc088805b014640bc6bd8cc100ae479c36a86b100ce3b0a051c0031bf6016c50d80a2820b239c06f800302023a1404e4101820624ea06fc091045e4164a42877880d301a400140dda3422132034c303154d015602a800280675c0c0b38069006501361778167009a44aca7740db84b20bbc36440cd92462bf2001c045000603265f988ba81870b4495740818e86105a001c045000601b6433874d05ba264a02fc9230735011e6e888e680470334011850f0a12017c03b403f8a120c7c218861924b1002607680090a1500f68d486d6804704144058100803b1f74638400981da011c01e8508800700245d68c91008a000c03081211152239c560884c8007000c0228009175a024414f4009801208bc0228003003a4bcc96c401d801208bc022800324c5004e29a91750a6500265d6899d01be121c0048063146a361c3de84310185000e161810f008a050401182a101ba05042d182c3021e011401182a1026e020412c8745090e176c00e826d0006004c117803f285a4b6c6c68245014e04f40a4814317aa0ba4419403f808a008c150810f0282003c04085a3058604dc12c8745090e) (q (ReplayFast.packedGroup 6 0x24a40738747006a003c0398001007d003e00c801b0586003c0068929003a001c008806b00090076002801b001a0064494800f0642021200cc005001e1efc00c8bf300a90066002800f0f7e007403f854b00310076002800f0f7e001c026806480330034a44801a801f003c00d800d01ce0056006808c801f003c00d800d01d600b407086bf00360034075807b006d003e04e8005045e003412c807b00160f4a006c00d0036003c03780ee801f006c00680e9002a003c003807900850056002800f001a001c00d82c300c246440748005172a01b40308a7518f6034c00c809f2ab210c406e8499083218fc0cb802708b5003e006801b01d20014003800f001a29d40438088801f0034003800f01d2006a007c0970009003633a8015000a003400d800f0f7e030a007c01b001a003ca4280f50122349a007c00f045e00f2007c005117a0184003801b05861554979933b01c6128c81789ed0166101c2b98129004604bc0dd83b507f10036002800700360b0c12c8a75001a003cb1d8005001a003c00f9399000e096400e8b38803f00140038259003a014463d8175076634543ad8dd5019e4b7400f804100a602fc870401f800a001c12c8d150766033c6ea92dd001e00d401480a8801f0014003800d00360b0c1d98259003a3734244800f2e0601d44ed8503011e01da007c00f000e001412c801d0041003e002800704b20074028801b058604dc1d990fb1a2a29d4092853d0ffd0036002800714ea021c33a892315fa001453a8087124619d43df87fe800f006c161801f001a0a84494800f000e19d4008800504b202d2003c01b003e00340078073000e00460418afc800f006c00f800d01ce001c494400f800a006c00f800d12520a8416180610d461d5c10480c1008e03cc007919100222e5403e400f800a006c00f800d054224a4030825901ce0b0c6a58057023e02da006c02b0172001400d801f00560094161800d02ce5c0cbd4809b08ae018c00796c30962011a006c0050036007c015802500f600348db8a6702662dc411780a11add003600680af05d202c2015c01f01da001400f801b0586096401c802b014a1b240c591b714ce08bc0998b710ca21154a548411005e0014351875701824cb201cc0c9000a096400f800b0f7e00864918b38803f007c01c8021019500e6010801f003600e45f993a1108d00e600d82c30072008447880f1008500660028259098e00649ab403980ce008400f8039124601cc57e4039800a44ac06c80930071019e010809c801316c40044021803e008433a809101290086024802100da0196491804a804319d4010803d92461ffa010c005003e006c161801100c21554979933b017a161c75a84a3010e27b4840803d004215ccbdd80a8805f24543ff401f800a006c161806900ca019c01785eb01ca19fc0558beb02ce279c06880c7015a1294203801f13da035c120905307f500be03d8081124600ba040c07b045e028c032801b0586027400284d500c21554979933b01c602ec2518741205e02044f680b308a21b2c09496dc80cf001403280db00f608bc051800500ca036c117807b01bd019600d806700ca030e07a806f8e8e19d40514065800a019c034801b058619d404880c32f5201bc4f6806500ee2bf403ac0052e0604dc4ed843102a601d2032c0c300ce024433a806515f9030e03380911671019e002867500261efc00a402d818600b201ec03d05aa019a07ac06705ae016a05acb9d023a44ac0998c8b032225440438a31016903c60028259173a321c89580870716064400489510b624b9a077c03d05d6016a076c10f003503ae02f82d100cd020e924854101060b9c423400d801a22d2073c05f05ce00f205bc01b05420214073407d80fa02da073c0eb000f001400d82a100ba036408e84e1000e04cc64580ed01de039c865803881cf039c077c0290e8e225451e90fe81db021c0788f608017002c00240eb9246039a074c84d05aa21fa073c7470cca504a071c0050aaa122483b84a32675033e0029635019d0346002867f0529028600282ef0316299c05280d1001e045497d403f814200fa063c0051e560dcc2f5867f018e0a5206ec0050a1e142c30e842f023102d600284e122560644532973b2ad90286454858b189900de01b88a88037006c024409f800a0c0c82e8b9504b2034c3a2409798f629d40028061162652ea046c895033622a2042c00505e20964351875700c20584060906b172a01f6287842f2ab101e603c800480eb0014470862702ce01c2039c66325c901be00282ed04b200641b995ef2f52090a032c00509aa0bb4037807120ba0192037c0052e06276c47d406d800a0c0c2aa82a680bb001408286a280b309b4002c045000a01b200ec3b3216900160228049003a0014046403b807e00a62c588ba800b0074433800500b2027a002c03b2616001200ec05d0206027c002805d020600a401d8867152214f472784d50ec2041c00e405d800a00ec43383b326160174077818b216a02d498c8741257e107c04b405d800a00ec985809e807700ec071405980e60f4403a403b8eb600ec02c8109020603bc72080dc8077001403981090586040c0528bd9012200ba002c04910ce001401d82e3106a02442a8403b800a01f4037400580e6001401d805d00a603bc4a2407d80e6251201dc00510ce) (ReplayFast.packedGroup 4 0x8a19d402487470146012400080090e8e00ec33a8007000a000c00586b5004a003a000c0010006007400585eb001a194c33b8023109900360008003003a002c045971280170274004c0050e8e001c0048929132500260028003000e000400e801500660032002c00b0d2a001400180cd0032000400e8021173a021c04c819125a60e2c1de89510a760024478400b800a000c00c8001003a00cc04e400580060004015801b00ca00a40168021014a06440b6400380ca000c727804a80070014000802f003e000c1a6877500e203fc2c38037018a1ad40134005800e00c400080050016004c00b8010801700d40094005800e1d1c000801d0016017402740038006001201bc469000900ce3648004805f1efc002402d8b8e0012015c757000900a63518004804f2384002402581560012011c3c9000900868958004803f0184002401d84b6001200dc367000900661788004802b0c1c00240119aea01ec01d400f92523932006c00b12462c0c9e84007800a000474280c88003001400d82c3001a0004150802504b2001c007874702ce5c0cbd4809b01ee0d1c023820501aa00cc5508cef014d003e00a80078002003400d805f05d2016a000c0590036003400c801d000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459800 : (runProg 6 (evenMask 217) (s2459800,get4 s2459800 0) p2459800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h64 h100 h112 h120 h122 h123 h125 h173
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u56 := (R (R (R Z4143 u48 48) u112 112) u120 120)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2459800 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3376,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1093 70),Z1638,(R Z2562 u178 178)⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,Z1301,Z1892,Z2682⟩,⟨⟨(R u7 Z701 7),Z4156,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,Z2154,Z2844⟩,⟨Z925,Z1529,(R Z2326 u125 125),Z3097⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4015,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),Z1701,(R Z2588 u122 122)⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,(R Z1347 u155 155),(R u70 Z1947 70),Z2736⟩,⟨Z751,(R Z1450 u157 157),Z2198,(R u57 Z2915 57)⟩,⟨(R Z973 u148 148),Z1550,Z2365,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z421,Z4033,Z421,Z421⟩,Z1200,(R u36 Z1749 36),Z2632⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,(R Z1374 u123 123),(R u71 Z2004 71),(R u56 Z2765 56)⟩,⟨(R u65 Z834 65),(R Z1478 u125 125),Z2226,(R u121 Z2943 121)⟩,⟨Z993,Z1576,(R Z2404 u48 48),Z3211⟩⟩,⟨⟨⟨Z463,Z4052,Z463,Z463⟩,(R u121 Z1255 121),(R u36 Z1801 36),(R u56 Z2654 56)⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,Z1390,(R u121 Z2106 121),(R Z2803 u120 120)⟩,⟨Z880,Z1509,(R (R Z2275 u100 100) u112 112),(R u57 Z3003 57)⟩,⟨Z1037,Z1616,(R u57 Z2496 57),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3390,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),(R u65 Z1673 65),(R Z2566 u178 178)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1309,(R Z1902 u69 69),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u71 Z717 71),Z4161,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R Z2164 u122 122),Z2849⟩,⟨Z931,Z1533,Z2334,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4019,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),Z1710,(R Z2593 u122 122)⟩,⟨⟨Z562,(R (R Z4094 u48 48) u112 112),Z562,Z562⟩,Z1351,Z1952,Z2745⟩,⟨Z777,Z1455,Z2205,(R u57 Z2919 57)⟩,⟨(R Z977 u148 148),Z1562,(R Z2377 u112 112),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z433,Z4038,Z433,Z433⟩,(R (R Z1215 u72 72) u120 120),Z1760,(R Z2641 u123 123)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1378,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z2770⟩,⟨Z845,Z1482,Z2233,(R u57 Z2948 57)⟩,⟨Z998,Z1582,Z2422,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4056,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1261 121),(R (R u36 Z1820 36) u164 164),(R u56 Z2658 56)⟩,⟨⟨(R u70 Z661 70),(R (R Z4141 u48 48) u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2117,(R u56 Z2807 56)⟩,⟨Z889,Z1513,Z2303,(R u57 Z3013 57)⟩,⟨Z1045,Z1623,(R u57 Z2503 57),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3491,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1116 7),(R u65 Z1681 65),Z2571⟩,⟨⟨(R Z521 u67 67),Z4080,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1319 u122 122),(R u6 Z1918 6),Z2700⟩,⟨(R u71 Z726 71),Z1420,(R Z2169 u122 122),(R Z2855 u120 120)⟩,⟨Z939,Z1539,Z2339,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4024 u48 48) u112 112),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u56 Z1170 56),Z1736,(R Z2618 u179 179)⟩,⟨⟨Z568,Z4099,Z568,Z568⟩,Z1359,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨(R (R Z791 u72 72) u112 112),Z1460,Z2214,(R u57 Z2923 57)⟩,⟨Z981,Z1566,Z2382,Z3199⟩⟩,⟨⟨⟨Z448,Z4042,Z448,Z448⟩,(R u57 Z1226 57),Z1786,(R Z2646 u123 123)⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,Z1382,(R u57 Z2076 57),Z2786⟩,⟨Z860,Z1488,(R u36 Z2243 36),(R u57 Z2952 57)⟩,⟨Z1002,Z1586,(R Z2429 u112 112),Z3246⟩⟩,⟨⟨⟨Z478,Z4061,Z478,Z478⟩,(R Z1291 u154 154),Z1879,Z2662⟩,⟨⟨(R u70 Z670 70),(R (R Z4146 u48 48) u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R Z2141 u170 170),(R u56 Z2811 56)⟩,⟨(R Z896 u66 66),Z1518,Z2309,(R (R Z3073 u64 64) u188 188)⟩,⟨(R Z1054 u69 69),Z1629,(R u121 Z2523 121),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1687,Z2579⟩,⟨⟨(R Z526 u67 67),Z4084,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1343 u155 155),(R u70 Z1940 70),Z2729⟩,⟨(R u71 Z732 71),Z1424,(R Z2194 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R Z949 u67 67),Z1545,Z2360,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4029,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u56 Z1181 56),(R Z1744 u66 66),Z2624⟩,⟨⟨Z575,Z4114,Z575,Z575⟩,(R Z1370 u123 123),(R u71 Z1999 71),(R u56 Z2755 56)⟩,⟨(R u65 Z826 65),Z1468,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨Z987,Z1571,Z2396,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z454,Z4047,Z454,Z454⟩,(R u121 Z1246 121),(R (R Z1796 u67 67) u100 100),(R u36 Z2650 36)⟩,⟨⟨(R Z628 u69 69),(R (R Z4132 u48 48) u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R u121 Z2098 121),Z2797⟩,⟨Z873,Z1496,Z2265,(R u57 Z2956 57)⟩,⟨Z1022,(R (R Z1611 u64 64) u160 160),(R Z2433 u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z490,Z4066,Z490,Z490⟩,Z1296,Z1884,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u70 Z677 70),Z4151,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,Z2147,(R u56 Z2815 56)⟩,⟨Z905,Z1523,Z2317,(R (R Z3077 u64 64) u188 188)⟩,⟨(R u6 Z1069 6),Z1634,(R u121 Z2531 121),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z1639,(R Z2563 u178 178)⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,Z1303,Z1895,Z2688⟩,⟨⟨(R u7 Z704 7),Z4157,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1413,Z2156,Z2845⟩,⟨Z926,Z1530,(R Z2327 u125 125),Z3098⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u36 Z1704 36),(R Z2589 u122 122)⟩,⟨⟨Z555,Z4091,Z555,Z555⟩,(R Z1348 u155 155),(R u70 Z1949 70),Z2738⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1451 u157 157),Z2200,(R u57 Z2916 57)⟩,⟨(R Z974 u148 148),Z1552,Z2372,Z3158⟩⟩,⟨⟨⟨Z422,Z4034,Z422,Z422⟩,(R (R Z1212 u72 72) u120 120),(R u36 Z1751 36),Z2633⟩,⟨⟨Z580,Z4120,Z580,Z580⟩,Z1375,Z2005,(R u56 Z2766 56)⟩,⟨(R u65 Z835 65),(R Z1479 u125 125),Z2227,(R u121 Z2944 121)⟩,⟨Z995,Z1578,Z2419,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z466,Z4053,Z466,Z466⟩,(R u121 Z1257 121),(R u36 Z1803 36),(R u36 Z2655 36)⟩,⟨⟨(R u6 Z642 6),Z4138,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,(R u121 Z2107 121),Z2804⟩,⟨Z882,Z1510,Z2276,(R u57 Z3010 57)⟩,⟨Z1039,Z1617,(R u57 Z2497 57),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3424,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1102 70),(R u65 Z1675 65),(R Z2567 u178 178)⟩,⟨⟨Z513,Z4076,Z513,Z513⟩,Z1312,(R Z1904 u69 69),(R Z2697 u100 100)⟩,⟨⟨(R u71 Z720 71),Z4165,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R Z2166 u122 122),Z2850⟩,⟨Z933,Z1534,Z2335,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z368,Z4021,Z368,Z368⟩,Z1158,Z1724,Z2594⟩,⟨⟨Z563,Z4095,Z563,Z563⟩,Z1353,Z1958,(R Z2747 u125 125)⟩,⟨(R (R Z787 u72 72) u112 112),Z1456,Z2207,(R u57 Z2920 57)⟩,⟨Z978,Z1563,(R Z2378 u112 112),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z434,Z4039,Z434,Z434⟩,Z1216,Z1763,(R Z2642 u123 123)⟩,⟨⟨Z613,(R (R Z4124 u48 48) u112 112),Z613,Z613⟩,Z1379,Z2064,Z2771⟩,⟨Z849,Z1485,(R u36 Z2237 36),(R u57 Z2949 57)⟩,⟨Z999,Z1583,Z2424,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4057,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1263,(R (R u36 Z1823 36) u164 164),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u70 Z664 70),(R (R Z4142 u48 48) u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R Z2138 u170 170),(R u56 Z2808 56)⟩,⟨(R Z892 u66 66),Z1514,Z2304,(R u57 Z3014 57)⟩,⟨Z1048,Z1625,(R u121 Z2516 121),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3670,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u65 Z1682 65),Z2573⟩,⟨⟨(R Z522 u67 67),Z4081,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1320 u122 122),(R u6 Z1920 6),(R Z2721 u181 181)⟩,⟨(R u71 Z727 71),Z1421,Z2170,(R Z2856 u120 120)⟩,⟨Z942,Z1540,Z2346,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4025,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 Z1172 56),(R (R Z1741 u66 66) u100 100),(R Z2619 u179 179)⟩,⟨⟨Z569,Z4100,Z569,Z569⟩,Z1360,(R u71 Z1993 71),(R Z2752 u125 125)⟩,⟨(R u1 Z800 1),Z1462,(R Z2217 u123 123),(R u57 Z2924 57)⟩,⟨Z983,Z1567,Z2393,Z3200⟩⟩,⟨⟨⟨Z450,Z4043,Z450,Z450⟩,(R u57 Z1229 57),Z1789,Z2647⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1383,(R u57 Z2078 57),Z2787⟩,⟨(R Z866 u2 2),Z1492,Z2252,(R u57 Z2953 57)⟩,⟨Z1003,Z1587,(R Z2430 u112 112),Z3247⟩⟩,⟨⟨⟨Z480,Z4062,Z480,Z480⟩,(R Z1292 u154 154),Z1880,(R u36 Z2663 36)⟩,⟨⟨(R u70 Z673 70),Z4147,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R Z2142 u170 170),(R u56 Z2812 56)⟩,⟨(R Z897 u66 66),Z1519,Z2311,(R (R Z3074 u64 64) u188 188)⟩,⟨(R Z1055 u69 69),Z1631,(R u121 Z2525 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3854,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1693,Z2580⟩,⟨⟨Z527,Z4085,Z527,Z527⟩,(R Z1344 u155 155),(R u70 Z1941 70),Z2730⟩,⟨Z735,Z1426,(R Z2195 u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R Z950 u67 67),Z1546,Z2361,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4030,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1190,(R (R Z1745 u66 66) u100 100),Z2626⟩,⟨⟨Z576,(R (R Z4115 u48 48) u112 112),Z576,Z576⟩,(R Z1371 u123 123),(R u71 Z2000 71),(R u56 Z2756 56)⟩,⟨(R u65 Z828 65),Z1471,(R Z2222 u123 123),(R u57 Z2928 57)⟩,⟨Z989,Z1572,Z2398,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z457,Z4048,Z457,Z457⟩,(R u121 Z1249 121),(R (R Z1797 u67 67) u100 100),Z2651⟩,⟨⟨(R Z630 u69 69),Z4133,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,(R u121 Z2100 121),(R Z2800 u120 120)⟩,⟨Z875,Z1497,(R (R Z2270 u100 100) u112 112),(R u57 Z3000 57)⟩,⟨Z1032,(R (R Z1612 u64 64) u160 160),Z2488,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z493,Z4067,Z493,Z493⟩,Z1297,Z1886,(R u36 Z2667 36)⟩,⟨⟨(R u70 Z679 70),Z4152,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,Z2148,Z2817⟩,⟨Z907,Z1525,Z2320,(R (R Z3078 u64 64) u188 188)⟩,⟨(R u70 Z1086 70),Z1635,(R u121 Z2532 121),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z1640,(R Z2564 u178 178)⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,Z1306,(R Z1900 u69 69),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u7 Z706 7),Z4159,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,Z2158,Z2846⟩,⟨Z928,Z1531,(R Z2328 u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4017,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u36 Z1705 36),(R Z2591 u122 122)⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,Z1349,(R u70 Z1950 70),Z2739⟩,⟨Z768,(R Z1453 u157 157),Z2201,(R u57 Z2917 57)⟩,⟨(R Z975 u148 148),Z1553,Z2374,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨Z425,Z4035,Z425,Z425⟩,(R (R Z1213 u72 72) u120 120),(R u36 Z1752 36),Z2636⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1376,(R u56 (R u36 Z2023 36) 56),(R u56 Z2767 56)⟩,⟨(R u65 Z837 65),(R Z1480 u125 125),(R u36 Z2231 36),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z996,Z1579,Z2420,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4054,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1258 121),(R u36 Z1804 36),Z2656⟩,⟨⟨(R u6 Z644 6),Z4139,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u121 Z2109 121),(R Z2805 u120 120)⟩,⟨Z884,Z1511,Z2278,(R u57 Z3011 57)⟩,⟨Z1041,Z1620,(R u57 Z2499 57),Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3469,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u65 Z1676 65),Z2568⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,(R Z1317 u122 122),Z1905,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u71 Z721 71),Z4166,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R Z2167 u122 122),(R Z2853 u120 120)⟩,⟨Z935,Z1535,Z2336,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4022,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,Z1725,(R Z2615 u179 179)⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,Z1354,(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨(R (R Z789 u72 72) u112 112),Z1457,Z2209,(R u57 Z2921 57)⟩,⟨Z979,Z1564,(R Z2379 u112 112),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨Z437,(R (R Z4040 u48 48) u112 112),Z437,Z437⟩,(R u57 Z1220 57),Z1783,(R Z2644 u123 123)⟩,⟨⟨Z616,Z4125,Z616,Z616⟩,Z1380,(R u57 Z2067 57),Z2784⟩,⟨Z856,Z1486,(R u36 Z2238 36),(R u57 Z2950 57)⟩,⟨Z1000,Z1584,Z2425,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4058,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1269,Z1852,(R u56 Z2660 56)⟩,⟨⟨(R u70 Z667 70),(R (R Z4144 u48 48) u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,(R Z2139 u170 170),(R u56 Z2809 56)⟩,⟨(R Z894 u66 66),Z1516,Z2306,(R u57 Z3015 57)⟩,⟨(R Z1051 u69 69),Z1626,(R u121 Z2519 121),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3746,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u65 Z1684 65),Z2574⟩,⟨⟨(R Z524 u67 67),(R (R Z4082 u48 48) u112 112),(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1321 u122 122),(R u6 Z1925 6),(R Z2722 u181 181)⟩,⟨(R u71 Z729 71),Z1422,(R Z2191 u171 171),(R Z2857 u120 120)⟩,⟨(R Z945 u67 67),Z1541,Z2348,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1176 56),(R (R Z1742 u66 66) u100 100),Z2621⟩,⟨⟨Z571,Z4101,Z571,Z571⟩,Z1362,(R u71 Z1994 71),Z2753⟩,⟨(R u65 Z821 65),Z1465,(R Z2219 u123 123),(R u57 Z2925 57)⟩,⟨Z984,Z1569,Z2394,Z3204⟩⟩,⟨⟨⟨Z451,Z4045,Z451,Z451⟩,(R u57 Z1231 57),(R (R Z1794 u67 67) u100 100),(R u56 Z2648 56)⟩,⟨⟨Z625,Z4130,Z625,Z625⟩,Z1384,(R u121 Z2093 121),Z2788⟩,⟨(R Z870 u2 2),Z1493,Z2253,(R u57 Z2954 57)⟩,⟨Z1004,(R (R Z1609 u64 64) u160 160),(R Z2431 u112 112),Z3257⟩⟩,⟨⟨⟨Z481,Z4063,Z481,Z481⟩,(R Z1293 u154 154),Z1881,(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨(R u70 Z674 70),Z4148,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1406,(R Z2143 u170 170),(R u56 Z2813 56)⟩,⟨Z898,Z1520,Z2313,(R (R Z3075 u64 64) u188 188)⟩,⟨(R Z1056 u69 69),Z1632,(R u121 Z2528 121),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u36 Z1695 36),Z2583⟩,⟨⟨(R Z551 u140 140),Z4087,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1345 u155 155),(R u70 Z1944 70),Z2732⟩,⟨Z739,Z1427,(R Z2196 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z951,Z1547,Z2362,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4031,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1191,Z1746,Z2627⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,(R Z1372 u123 123),(R u71 Z2002 71),Z2758⟩,⟨(R u65 Z830 65),(R Z1476 u125 125),Z2223,(R (R u57 Z2929 57) u185 185)⟩,⟨Z990,Z1573,Z2399,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z459,Z4049,Z459,Z459⟩,(R u121 Z1251 121),(R Z1798 u67 67),(R u56 Z2652 56)⟩,⟨⟨(R Z631 u69 69),Z4134,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,(R u121 Z2102 121),(R Z2801 u120 120)⟩,⟨Z876,Z1500,(R (R Z2271 u100 100) u112 112),(R u57 Z3001 57)⟩,⟨Z1034,Z1614,(R u57 Z2490 57),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4068,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1298,Z1889,Z2675⟩,⟨⟨Z682,Z4153,Z682,Z682⟩,Z1410,Z2150,Z2823⟩,⟨Z913,Z1526,(R Z2323 u125 125),Z3095⟩,⟨(R u70 Z1089 70),Z1636,Z2537,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u65 Z1670 65),(R Z2565 u178 178)⟩,⟨⟨Z510,Z4074,Z510,Z510⟩,Z1307,(R Z1901 u69 69),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4160,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,Z2161,Z2847⟩,⟨Z929,Z1532,Z2329,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u36 Z1707 36),(R Z2592 u122 122)⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,Z1350,(R u70 Z1951 70),Z2742⟩,⟨Z771,(R Z1454 u157 157),Z2203,(R u57 Z2918 57)⟩,⟨(R Z976 u148 148),Z1561,(R Z2376 u112 112),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨Z431,Z4037,Z431,Z431⟩,(R (R Z1214 u72 72) u120 120),(R u36 Z1754 36),Z2639⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1377,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u56 Z2768 56)⟩,⟨Z840,Z1481,(R u36 Z2232 36),(R u57 Z2947 57)⟩,⟨Z997,Z1581,Z2421,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4055 u48 48) u112 112),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1260 121),(R u36 Z1808 36),(R u36 Z2657 36)⟩,⟨⟨(R u6 Z653 6),(R (R Z4140 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,Z2112,Z2806⟩,⟨Z886,Z1512,Z2280,(R u57 Z3012 57)⟩,⟨Z1043,Z1622,(R u57 Z2502 57),Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3489,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1105,(R u65 Z1679 65),Z2570⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,(R Z1318 u122 122),(R u6 Z1914 6),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u71 Z723 71),Z4167,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,(R Z2168 u122 122),(R Z2854 u120 120)⟩,⟨Z937,Z1538,Z2337,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,Z1727,(R Z2616 u179 179)⟩,⟨⟨Z566,Z4097,Z566,Z566⟩,Z1356,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨(R (R Z790 u72 72) u112 112),Z1459,Z2211,(R u57 Z2922 57)⟩,⟨Z980,Z1565,(R Z2381 u112 112),Z3198⟩⟩,⟨⟨⟨Z440,Z4041,Z440,Z440⟩,(R u57 Z1223 57),Z1784,(R Z2645 u123 123)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1381,(R u57 Z2070 57),Z2785⟩,⟨Z858,Z1487,Z2239,(R u57 Z2951 57)⟩,⟨Z1001,Z1585,Z2427,Z3245⟩⟩,⟨⟨⟨Z474,Z4060,Z474,Z474⟩,Z1277,(R Z1874 u5 5),(R u36 Z2661 36)⟩,⟨⟨(R u70 Z668 70),(R (R Z4145 u48 48) u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R Z2140 u170 170),(R u56 Z2810 56)⟩,⟨(R Z895 u66 66),Z1517,Z2307,Z3052⟩,⟨(R Z1053 u69 69),Z1628,(R u121 Z2522 121),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3757,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u65 Z1685 65),Z2577⟩,⟨⟨(R Z525 u67 67),Z4083,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1322,(R u70 Z1938 70),Z2727⟩,⟨(R u71 Z730 71),Z1423,(R Z2193 u171 171),(R u56 Z2863 56)⟩,⟨(R Z947 u67 67),Z1544,(R Z2351 u48 48),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4027,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u56 Z1178 56),(R (R Z1743 u66 66) u100 100),Z2623⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,Z1365,(R u71 Z1997 71),(R u56 Z2754 56)⟩,⟨(R u65 Z824 65),Z1466,(R Z2220 u123 123),(R u57 Z2926 57)⟩,⟨Z986,Z1570,Z2395,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z4046,Z453,Z453⟩,(R u57 Z1232 57),(R (R Z1795 u67 67) u100 100),Z2649⟩,⟨⟨(R Z627 u69 69),Z4131,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u121 Z2096 121),Z2796⟩,⟨Z872,Z1494,Z2259,(R u57 Z2955 57)⟩,⟨Z1019,(R (R Z1610 u64 64) u160 160),(R Z2432 u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z484,Z4064,Z484,Z484⟩,(R Z1294 u154 154),Z1883,(R u56 Z2665 56)⟩,⟨⟨(R u70 Z676 70),Z4150,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,Z2145,(R u56 Z2814 56)⟩,⟨Z902,Z1522,Z2315,(R Z3076 u188 188)⟩,⟨(R u6 Z1065 6),Z1633,(R u121 Z2529 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3868,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u36 Z1696 36),Z2586⟩,⟨⟨(R Z553 u140 140),Z4088,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1346 u155 155),(R u70 Z1946 70),Z2733⟩,⟨Z745,Z1428,Z2197,(R u57 Z2914 57)⟩,⟨Z962,Z1549,Z2363,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z417,Z4032,Z417,Z417⟩,Z1194,(R u36 Z1748 36),Z2630⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,(R Z1373 u123 123),(R u71 Z2003 71),(R u56 Z2764 56)⟩,⟨(R u65 Z832 65),(R Z1477 u125 125),(R u36 Z2225 36),(R u121 Z2942 121)⟩,⟨Z992,Z1575,Z2401,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z460,Z4050,Z460,Z460⟩,(R u121 Z1252 121),(R u36 Z1800 36),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R Z632 u69 69),Z4135,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1389,(R u121 Z2104 121),(R Z2802 u120 120)⟩,⟨Z878,Z1508,(R (R Z2274 u100 100) u112 112),(R u57 Z3002 57)⟩,⟨Z1035,Z1615,(R u57 Z2493 57),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z503,(R (R Z4069 u48 48) u112 112),Z503,Z503⟩,Z1300,Z1890,Z2677⟩,⟨⟨Z686,Z4155,Z686,Z686⟩,Z1411,Z2152,Z2843⟩,⟨Z916,Z1528,(R Z2325 u125 125),Z3096⟩,⟨(R u70 Z1091 70),Z1637,Z2541,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459800 ok2459800)
