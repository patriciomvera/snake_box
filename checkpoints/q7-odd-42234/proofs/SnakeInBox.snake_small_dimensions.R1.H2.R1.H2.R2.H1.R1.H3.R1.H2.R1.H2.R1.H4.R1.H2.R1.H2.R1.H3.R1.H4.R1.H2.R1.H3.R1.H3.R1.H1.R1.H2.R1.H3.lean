import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2478879 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 190221820592219) (lf 7584096321)) (node (lf 99516071190675) (lf 101717107875993) (lf 123709622460577) (lf 3391835)) (node (lf 10805813397) (lf 69823350956087) (lf 68727060930667) (lf 16912523388)) (node (lf 100617059377319) (lf 15906480325) (lf 974899) (lf 15436283928))) (node (node (node (lf 7379382255801213173892) (lf 17047289982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916265447573) (lf 68725987057749) (lf 3244303)) (node (lf 3691192343) (lf 9150449853405433495704) (lf 129757943210180) (lf 3506539)) (node (lf 12819095703) (lf 140200551866551) (lf 139104127639757) (lf 16107233392)) (node (lf 89464347826477860678565896) (lf 132505178579145) (lf 2089213) (lf 128654135607336))) (node (node (node (lf 253969) (lf 138553095848026) (lf 253969) (lf 253969)) (lf 104465954168998) (lf 139103053717661) (lf 3457321)) (node (lf 88520954929301) (lf 35738222026805) (lf 132506789404901) (lf 3506553)) (node (lf 123708011454617) (lf 106115557171361) (lf 69826572574827) (lf 1638417)) (node (lf 102815948431523) (lf 120960776315028) (lf 139104127525053) (lf 136351522422836))) (node (node (node (lf 663569) (lf 16108011632) (lf 663569) (lf 663569)) (lf 35737953542169) (lf 140202833862863) (lf 3506491)) (node (lf 1270064574955225115) (lf 103916399665309) (lf 136905372803273) (lf 1187973)) (node (lf 125905424130211) (lf 119311039013061) (lf 1974385) (lf 16643981329)) (node (lf 3154468903) (lf 123709622493385) (lf 8523849793) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (lf 7084346957107568115856) (lf 190221820583962) (lf 3449251)) (node (lf 117110136283283) (lf 106115288703129) (lf 1013431976714698912) (lf 3408225)) (node (lf 14832345237) (lf 69823216672815) (lf 59930565189709) (lf 11275395112)) (node (lf 127005338427555) (lf 14966989007) (lf 1040503) (lf 138548666662936))) (node (node (node (lf 630801) (lf 15436775508) (lf 630801) (lf 630801)) (lf 101167217803412) (lf 123709890977997) (lf 3375385)) (node (lf 100615582834835) (lf 34638710399003) (lf 129757741613220) (lf 3482023)) (node (lf 1318945) (lf 9371810785588751548590) (lf 132507057823917) (lf 10200743953)) (node (lf 128105521160359) (lf 8855378520966094717072) (lf 2089195) (lf 139649252048936))) (node (node (node (lf 1433745) (lf 128657893703776) (lf 1433745) (lf 1433745)) (lf 104465886920854) (lf 1826911) (lf 3391797)) (node (lf 101715631349909) (lf 33539064504365) (lf 136905372803303) (lf 3375485)) (node (lf 11208532131) (lf 869299194305118384) (lf 140203907735783) (lf 14630469649)) (node (lf 3020251173) (lf 1540295950055702550) (lf 8523735103) (lf 105565330604086))) (node (node (node (lf 1712273) (lf 131957099724906) (lf 1712273) (lf 1712273)) (lf 66524279119897) (lf 1144036915530023070) (lf 3375445)) (node (lf 120407060603027) (lf 106115557138589) (lf 8855486620552901755048) (lf 12214902838)) (node (lf 99517413531813) (lf 972891882211803272) (lf 132507192107185) (lf 17046683665)) (node (lf 12819243183) (lf 119311307448473) (lf 8523751521) (lf 123157785346106)))) (node (node (node (node (lf 1351813) (lf 14631370842) (lf 1351813) (lf 1351813)) (lf 3959857203) (lf 53332555817045) (lf 3383707)) (node (lf 117110136348821) (lf 136901614280857) (lf 195720318353509) (lf 3391845)) (node (lf 2080595991) (lf 106115691405471) (lf 68727060930661) (lf 12886007872)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 8121032793) (lf 102265856147496))) (node (node (node (lf 1679505) (lf 138552693194836) (lf 1679505) (lf 1679505)) (lf 93696104730989123407855654) (lf 139103053766869) (lf 3162395)) (node (lf 819738705199775878) (lf 34638576050203) (lf 130857454854310) (lf 3473779)) (node (lf 106113677910173) (lf 35738356260897) (lf 139104127590573) (lf 12080021521)) (node (lf 8560118009301034123428) (lf 1531274456747122708) (lf 1925307) (lf 13423247412))) (node (node (node (lf 1695879) (lf 139653010145376) (lf 1695879) (lf 1695879)) (lf 31339772813337) (lf 6510338079) (lf 3522869)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 136904835915945) (lf 3359103)) (node (lf 1351717) (lf 869298094524989600) (lf 140203907735727) (lf 15301640209)) (node (lf 12684992683) (lf 5973385241) (lf 17114718431) (lf 123157516910646))) (node (node (node (lf 84672462880915) (lf 136355548954736) (lf 84672462880915) (lf 84672462880915)) (lf 66524279021593) (lf 123710025212121) (lf 3490133)) (node (lf 981886983952621714) (lf 139100905971885) (lf 199018987487339) (lf 14228168788)) (node (lf 6641602578041397330052) (lf 8560262142083443753096) (lf 132507057660081) (lf 100065759117336)) (node (lf 12819226791) (lf 136904298930329) (lf 8389599329) (lf 131953878499386)))) (node (node (node (node (lf 1368199) (lf 15705112682) (lf 1368199) (lf 1368199)) (lf 11363464596172608782356) (lf 68725718605909) (lf 3244301)) (node (lf 7822230220957683957892) (lf 136901614182553) (lf 195720318328868) (lf 3359083)) (node (lf 10805829783) (lf 140200686117047) (lf 132507057873069) (lf 15033491552)) (node (lf 57727112241189) (lf 123709085573321) (lf 16712007864) (lf 119858042454056))) (node (node (node (lf 1417373) (lf 15436824666) (lf 1417373) (lf 1417373)) (lf 93696104730988573316399126) (lf 123709890928797) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 11584825526706189451290) (lf 66528037642341) (lf 3375481)) (node (lf 123708011454623) (lf 106115691389105) (lf 9298240007368015970476) (lf 12482723857)) (node (lf 8560118009301034107016) (lf 119311307415701) (lf 8389501021) (lf 125356405981236))) (node (node (node (lf 927837191354318982) (lf 136354743648356) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772715033) (lf 8523603999) (lf 3506487)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 132506789388457) (lf 3178881)) (node (lf 55528894341157) (lf 125908377247941) (lf 140203773452463) (lf 15704342545)) (node (lf 12684992677) (lf 66526963769429) (lf 140203706269886) (lf 131953610063926))) (node (node (node (lf 46732801155093) (lf 139654620758136) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297269) (lf 123710025179297) (lf 3424599)) (node (lf 10805813403) (lf 1564735) (lf 131407546245291) (lf 1884293)) (node (lf 161631296618535) (lf 14027432133) (lf 8892402629997261095088) (lf 116558433779736)) (node (lf 106114751783085) (lf 1117015867454554264) (lf 8389402689) (lf 13423345728))))) (node (node (node (node (node (lf 1335429) (lf 15436611648) (lf 1335429) (lf 1335429)) (lf 132503030833321) (lf 1558297154291458074) (lf 14167657960940944228416)) (node (lf 117108257235091) (lf 136901614297257) (lf 1013431976714764496) (lf 3440987)) (node (lf 12684894365) (lf 69823216705591) (lf 62129722712141) (lf 17046741118)) (node (lf 127005338443943) (lf 15906611405) (lf 24831246386) (lf 128653061865496))) (node (node (node (lf 7379454313395251101828) (lf 119860995244116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103915996881045) (lf 53332555767837) (lf 3260687)) (node (lf 3691241495) (lf 9150449853405299277976) (lf 129757943210148) (lf 3285391)) (node (lf 14966579351) (lf 140200551833775) (lf 139104127639725) (lf 16644104312)) (node (lf 97318121824421) (lf 132506252353741) (lf 2072811) (lf 131952670539816))) (node (node (node (lf 385041) (lf 139652607492186) (lf 385041) (lf 385041)) (lf 104465954168982) (lf 8265136760400524181660) (lf 3522857)) (node (lf 119307280507029) (lf 35738222026797) (lf 136904835916005) (lf 3539321)) (node (lf 7084274890716363292816) (lf 106115557105825) (lf 69826438324271) (lf 1638545)) (node (lf 1053937981860438178) (lf 118761551593620) (lf 139104060407996) (lf 138550545711156))) (node (node (node (lf 1187977) (lf 16644882552) (lf 1187977) (lf 1187977)) (lf 66524816023605) (lf 140202833862815) (lf 3522875)) (node (lf 102815008792731) (lf 139100906021045) (lf 136905372803241) (lf 10201636888)) (node (lf 99517413499043) (lf 128107132035269) (lf 7584211049) (lf 16644186232)) (node (lf 4228243499) (lf 136904298930389) (lf 8523817073) (lf 13423296570)))) (node (node (node (node (lf 89070240841860) (lf 138551351017536) (lf 89070240841860) (lf 89070240841860)) (lf 8855234388183685070992) (lf 14967087323) (lf 3482023)) (node (lf 99516339658901) (lf 136902151184565) (lf 1013431976446263456) (lf 3440993)) (node (lf 14832607389) (lf 69823216672799) (lf 59930565189677) (lf 12080701492)) (node (lf 127005875298467) (lf 16040730831) (lf 8523800631) (lf 139648178307096))) (node (node (node (lf 1207006484530167824) (lf 128657088397396) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 103366241058964) (lf 139103322218715) (lf 3408153)) (node (lf 100615985504407) (lf 33539064422427) (lf 131407277777063) (lf 3359091)) (node (lf 35736342749209) (lf 9371810785588751548574) (lf 139104396091597) (lf 10201735192)) (node (lf 101716705222821) (lf 8855446076609906966672) (lf 2089179) (lf 100067638165556))) (node (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (lf 1515577) (lf 6510338139) (lf 3424565)) (node (lf 119307817394325) (lf 33539064504349) (lf 132506789404873) (lf 3391869)) (node (lf 11476967587) (lf 869299194305118368) (lf 132507192058063) (lf 14630920282)) (node (lf 4094009387) (lf 1777753) (lf 8523604031) (lf 13423263798))) (node (node (node (lf 10134659219) (lf 136355146301546) (lf 10134659219) (lf 10134659219)) (lf 35737953443865) (lf 1843297) (lf 3391829)) (node (lf 102815008776339) (lf 139101174472885) (lf 9150666052578913616040) (lf 12483338298)) (node (lf 125905692598437) (lf 1044949476249731208) (lf 132507192074417) (lf 17046839422)) (node (lf 16040468655) (lf 136903762026649) (lf 8523751489) (lf 125356808634426)))) (node (node (node (node (lf 1613957) (lf 15034024032) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 68725987057755) (lf 3178761)) (node (lf 6641530511650192507012) (lf 106115288604825) (lf 1603340847951945764) (lf 3424613)) (node (lf 4228112407) (lf 140200686117051) (lf 132507057873125) (lf 1638535)) (node (lf 8486322024707295297670) (lf 1712209) (lf 13872496543862660726840) (lf 105564391079976))) (node (node (node (lf 1286277) (lf 139652204838996) (lf 1286277) (lf 1286277)) (lf 93696104730989123407855638) (lf 121510733455517) (lf 3522847)) (node (lf 819742003801809030) (lf 11584834534455804051498) (lf 15571148966) (lf 3506547)) (node (lf 123705863954589) (lf 106115691421881) (lf 9298240007368016167116) (lf 12080783412)) (node (lf 8560081976655523119240) (lf 186922882998292) (lf 1794235) (lf 116560312827956))) (node (node (node (lf 1433759) (lf 15436906596) (lf 1433759) (lf 1433759)) (lf 66524279136309) (lf 8523604059) (lf 3359031)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 128108608430249) (lf 3383707)) (node (lf 29140078370853) (lf 117111747322053) (lf 140203773485287) (lf 15302008932)) (node (lf 11879686309) (lf 8120967257) (lf 17114718399) (lf 125356540198966))) (node (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 106115288719541) (lf 123710025212113) (lf 3539285)) (node (lf 1286173) (lf 139100905971869) (lf 1630363545496281130) (lf 14630821978)) (node (lf 8412490009117514285188) (lf 128656686547147) (lf 132506789224625) (lf 102264782405656)) (node (lf 16040452263) (lf 136903761928345) (lf 8389599297) (lf 136351925076026)))) (node (node (node (node (lf 145138219352073) (lf 16107765872) (lf 145138219352073) (lf 145138219352073)) (lf 11363446580124630417428) (lf 51133398294557) (lf 3260685)) (node (lf 7822230220957885309060) (lf 7084382990303170461848) (lf 130307766132933) (lf 3391851)) (node (lf 12819112095) (lf 140200686117039) (lf 139104127639781) (lf 15301927012)) (node (lf 57727112241161) (lf 132505178595529) (lf 16711876792) (lf 123156577386536))) (node (node (node (lf 1679517) (lf 128657491050586) (lf 1679517) (lf 1679517)) (lf 105015777091751) (lf 139103322218701) (lf 3227943)) (node (lf 84628054252196339615170568) (lf 11584834533905444192282) (lf 62129454227497) (lf 3408249)) (node (lf 106113677893785) (lf 106115691389089) (lf 9298226494919463764140) (lf 12483436602)) (node (lf 58827831877675) (lf 121510330671253) (lf 8389500989) (lf 15436513332))) (node (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 123710025195727) (lf 3522871)) (node (lf 1269787) (lf 106115557187741) (lf 136904835899593) (lf 3211649)) (node (lf 1315106069726691365) (lf 954875284611965060) (lf 8855513644349823500462) (lf 15704662122)) (node (lf 15906218149) (lf 53332287332377) (lf 8523849849) (lf 136351656640566))) (node (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719529) (lf 123710025113761) (lf 3490135)) (node (lf 10537361557) (lf 35738356244535) (lf 1071986469458493610) (lf 15704563818)) (node (lf 96218610196643) (lf 14832771277) (lf 1085498367919390896) (lf 119856968712216)) (node (lf 106114751783081) (lf 1117012018828214424) (lf 8121098337) (lf 116561118134336))))) (node (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 132504104607917) (lf 1558297154291458074) (lf 3219847)) (node (lf 99516339626131) (lf 136901614297241) (lf 8302034753247350751392) (lf 3490139)) (node (lf 14832378013) (lf 69823216705583) (lf 62129722712109) (lf 1187975)) (node (lf 127005875314855) (lf 8707854109071898132676) (lf 991351) (lf 131951596797976))) (node (node (node (lf 237585) (lf 123159530176596) (lf 237585) (lf 237585)) (lf 103366442524836) (lf 68725718556749) (lf 3227925)) (node (lf 1252030385236410391) (lf 1531963) (lf 1062977070777794724) (lf 3408241)) (node (lf 14966841503) (lf 140200551833759) (lf 139104396091621) (lf 16912539772)) (node (lf 92919941079177) (lf 132506252353737) (lf 2072795) (lf 136350717116456))) (node (node (node (lf 148437157003280) (lf 125359358771296) (lf 148437157003280) (lf 148437157003280)) (lf 101167352037526) (lf 9298167940976811278492) (lf 3195179)) (node (lf 119307817394327) (lf 35738222026781) (lf 128108608659657) (lf 3187075)) (node (lf 8264866511433774596240) (lf 106115288670369) (lf 132507192090855) (lf 14227767313)) (node (lf 1053944578930204834) (lf 120960574849172) (lf 2089087) (lf 139650057355316))) (node (node (node (lf 1319057) (lf 16913318012) (lf 1319057) (lf 1319057)) (lf 31339638497305) (lf 1008928926708908190) (lf 3277117)) (node (lf 120407194837147) (lf 139100906021037) (lf 132506789159081) (lf 11275378728)) (node (lf 125905692565667) (lf 128107668906181) (lf 111225344864161882050265136) (lf 16912449553)) (node (lf 4228243495) (lf 123709622493337) (lf 8523817057) (lf 116560715481146)))) (node (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (lf 8855301943827497320592) (lf 999920078253801626) (lf 3514795)) (node (lf 117108525703317) (lf 101716973658265) (lf 1013430876934635680) (lf 3514795)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 68726792478797) (lf 12214919222)) (node (lf 127005875364007) (lf 14966972619) (lf 974903) (lf 98967321215016))) (node (node (node (lf 1286289) (lf 131955623329876) (lf 1286289) (lf 1286289)) (lf 846777897163456660) (lf 123709890977949) (lf 3490073)) (node (lf 100615985488019) (lf 34638576115755) (lf 15973810407) (lf 3391859)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 139104396091565) (lf 11274616849)) (node (lf 128104984289445) (lf 1744981) (lf 2089147) (lf 102266661453876))) (node (node (node (lf 1302663) (lf 136354475212896) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 69825498701915) (lf 3473717)) (node (lf 101715631349897) (lf 68723570860085) (lf 132506789404841) (lf 3416479)) (node (lf 11476983971) (lf 869299194305052832) (lf 132507192058031) (lf 15033171985)) (node (lf 7315234853) (lf 6510288981) (lf 69826438225983) (lf 116560447045686))) (node (node (node (lf 10403094675) (lf 138554169589866) (lf 10403094675) (lf 10403094675)) (lf 66524816023593) (lf 6510338081) (lf 3424597)) (node (lf 981871590655615122) (lf 139101174472877) (lf 1925227) (lf 12885991488)) (node (lf 125906229469349) (lf 1044953874296242312) (lf 132507191877809) (lf 92369177608216)) (node (lf 11745452199) (lf 136904298930377) (lf 8523620417) (lf 15436562490)))) (node (node (node (node (lf 1122439) (lf 15302459492) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 53332555816989) (lf 3178765)) (node (lf 7822122132367603810436) (lf 136902151184553) (lf 1603340847951945764) (lf 3457381)) (node (lf 6375858207) (lf 106115691372719) (lf 139104396091627) (lf 14228185172)) (node (lf 1384489) (lf 114912858317001) (lf 136904835801273) (lf 13423149096))) (node (node (node (lf 1417349) (lf 123159932829786) (lf 1417349) (lf 1417349)) (lf 93696104703966975552176150) (lf 123709890928845) (lf 3277089)) (node (lf 819742003734659206) (lf 11584834534455804051482) (lf 15973802150) (lf 3539315)) (node (lf 106113677910169) (lf 106115691421873) (lf 9298240007368016167084) (lf 12214255633)) (node (lf 8560118005452542083208) (lf 186923151433748) (lf 1144052859522465978) (lf 119858847760436))) (node (node (node (lf 1695903) (lf 128658162139236) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 6376087583) (lf 3408183)) (node (lf 7969822186296669536392) (lf 95509714830349899919622172) (lf 136905372803301) (lf 3408255)) (node (lf 55528357437477) (lf 125907840344261) (lf 131407411994831) (lf 1884177)) (node (lf 12685025453) (lf 6510288921) (lf 17114587327) (lf 15436529718))) (node (node (node (lf 29139004497941) (lf 139654083887216) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974313) (lf 123710025212065) (lf 3359063)) (node (lf 1946378261) (lf 9298023808194401632412) (lf 1630363545496281130) (lf 15033475168)) (node (lf 8412526040113556504708) (lf 128657491869899) (lf 1085498367919587536) (lf 105563317338136)) (node (lf 16040583343) (lf 1117015867454554312) (lf 8389533793) (lf 138550948364346)))) (node (node (node (node (lf 110512261243017) (lf 16644636792) (lf 110512261243017) (lf 110512261243017)) (lf 11363464594523139899412) (lf 68725718605901) (lf 3162383)) (node (lf 1237015) (lf 9150449853405433594024) (lf 128108474179749) (lf 3441003)) (node (lf 14966595743) (lf 140200686117023) (lf 130307900350669) (lf 1884295)) (node (lf 57727112224777) (lf 132506252353743) (lf 136904768684216) (lf 125355600674856))) (node (node (node (lf 1679533) (lf 131956025983066) (lf 1679533) (lf 1679533)) (lf 101717107859607) (lf 139103322218653) (lf 3408169)) (node (lf 84628054252200188107210760) (lf 855787295844155546) (lf 66527500738601) (lf 3449251)) (node (lf 123705863938201) (lf 106115691323553) (lf 9298240007367613317292) (lf 12885426193)) (node (lf 58827831894059) (lf 120960776315076) (lf 1711436585126035516) (lf 128654940913716))) (node (node (node (lf 270353) (lf 139653278580836) (lf 270353) (lf 270353)) (lf 66524279136281) (lf 140202833862875) (lf 3391803)) (node (lf 50031738724379) (lf 139101174472891) (lf 136904835899561) (lf 1106053)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 9372026984762365821102) (lf 16107044881)) (node (lf 15906349229) (lf 66526426865689) (lf 8523849841) (lf 138550679928886))) (node (node (lf 1243022086335823893) (lf 106115288719513) (lf 123709890961569) (lf 3539287)) (node (lf 12684861595) (lf 35738356244511) (lf 1941613) (lf 16107217008)) (node (lf 100616656707747) (lf 15906513101) (lf 1085498367650955440) (lf 123155503644696)) (node (lf 132503030849705) (lf 1117015867454455960) (lf 8121098305) (lf 119859653066816))))) (node (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 132504104607913) (lf 190221686366234) (lf 3416479)) (node (lf 117108525670547) (lf 106115288703145) (lf 1013431976714764448) (lf 3539291)) (node (lf 12684861589) (lf 69823216705567) (lf 68726792478821) (lf 10201653272)) (node (lf 100617059360931) (lf 14027448523) (lf 8121147447) (lf 136349643374616))) (node (node (node (lf 368657) (lf 125358553464916) (lf 368657) (lf 368657)) (lf 103366442524820) (lf 123709890978005) (lf 3277079)) (node (lf 87421443301523) (lf 34638710399019) (lf 127558718357668) (lf 3441009)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 132507057823949) (lf 17046757502)) (node (lf 128104447402149) (lf 8265082710607389065360) (lf 2072763) (lf 138549740404776))) (node (node (node (lf 1302673) (lf 15436873824) (lf 1302673) (lf 1302673)) (lf 855785096552431766) (lf 9298154428528259072156) (lf 3375413)) (node (lf 119309428007063) (lf 68723839311931) (lf 128108608659625) (lf 3219847)) (node (lf 8265006124671624773776) (lf 7121298999747529801888) (lf 140203907735787) (lf 14228267092)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 8523735135) (lf 102266795671606))) (node (node (node (lf 1450129) (lf 17047535742) (lf 1450129) (lf 1450129)) (lf 66524279119913) (lf 1144037465621381278) (lf 3547567)) (node (lf 102814874558611) (lf 106115557138605) (lf 136904835670185) (lf 12080685108)) (node (lf 125906229436579) (lf 1044953874766045380) (lf 132507192107217) (lf 16912621692)) (node (lf 11879702695) (lf 136903762026697) (lf 8523817025) (lf 119859250413626)))) (node (node (node (node (lf 1220741) (lf 14228717652) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 1810525) (lf 3547567)) (node (lf 117110136316053) (lf 136901614280873) (lf 1876069) (lf 3375461)) (node (lf 6375612447) (lf 106115691405487) (lf 68726792478765) (lf 12483354682)) (node (lf 6715398561535624495238) (lf 16040714443) (lf 2039929) (lf 100066832859176))) (node (node (node (lf 1417361) (lf 136353669906516) (lf 1417361) (lf 1417361)) (lf 1499191) (lf 121510733455565) (lf 3522841)) (node (lf 711652314142883974) (lf 34638576115739) (lf 130857454854310) (lf 3424627)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 139104127590605) (lf 11275477032)) (node (lf 6789194545579406164104) (lf 186923151458389) (lf 1925339) (lf 105565196386356))) (node (node (node (lf 1433735) (lf 138553498501216) (lf 1433735) (lf 1433735)) (lf 31339772813353) (lf 8523620447) (lf 3506485)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 136904835915977) (lf 3441021)) (node (lf 93469629776035) (lf 869299194036617376) (lf 140203907735759) (lf 15033573472)) (node (lf 11611234469) (lf 8120901717) (lf 14093884494345342271550) (lf 119858981978166))) (node (node (node (lf 10403111059) (lf 139653681234026) (lf 10403111059) (lf 10403111059)) (lf 66524816023577) (lf 106389051217826615441096736) (lf 3473749)) (node (lf 981886983818403986) (lf 139101174472861) (lf 61030211084331) (lf 1638533)) (node (lf 125906229502117) (lf 1044953874766045320) (lf 132507057856689) (lf 98966247473176)) (node (lf 16040452267) (lf 123709622395033) (lf 8389599345) (lf 128655343566906)))) (node (node (node (node (lf 1237127) (lf 1884360) (lf 1237127) (lf 1237127)) (lf 11363464596172608782372) (lf 51133398294605) (lf 3195149)) (node (lf 7822230218758660702340) (lf 136902151184537) (lf 195720049893412) (lf 3539301)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 132507057873101) (lf 14630838362)) (node (lf 22542605918217) (lf 132505178595533) (lf 16712007896) (lf 116559507521576))) (node (node (node (lf 1679493) (lf 125358956118106) (lf 1679493) (lf 1679493)) (lf 93696104730989123407757334) (lf 139103322218709) (lf 3178789)) (node (lf 1253401) (lf 11584834534455803985946) (lf 1908841) (lf 3252619)) (node (lf 123705863954585) (lf 106115691421857) (lf 8855504637150434525356) (lf 12215001142)) (node (lf 8560118009301034123400) (lf 121510599237829) (lf 2072701) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 69825364451359) (lf 3424567)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 132506789388489) (lf 3441023)) (node (lf 55528894308389) (lf 125908377215173) (lf 140203773452495) (lf 1884305)) (node (lf 15906250925) (lf 8120901657) (lf 140203773386943) (lf 128655075131446))) (node (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 123710025179345) (lf 3408215)) (node (lf 4093878299) (lf 9298010295745849426076) (lf 199018987479082) (lf 15301910628)) (node (lf 1368103) (lf 13758980293) (lf 1085498367919587504) (lf 13423018008)) (node (lf 8781505959783715651750) (lf 1008925627771322520) (lf 8389533761) (lf 139650460008506)))) (node (node (node (node (lf 6198790635083801870468) (lf 16913072252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363464596172608667668) (lf 53332555767885) (lf 3211535)) (node (lf 2080579607) (lf 9150418326558640242840) (lf 130307497435301) (lf 3457387)) (node (lf 10671579287) (lf 105015911309471) (lf 130307900350637) (lf 15704580202)) (node (lf 89464347790445215167578120) (lf 123709085556937) (lf 136904768684216) (lf 15436415016))) (node (node (node (lf 918828892453732484) (lf 136354072559706) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015642742935) (lf 139103053717709) (lf 3424553)) (node (lf 84628054252200188107194376) (lf 1548349) (lf 66528037642281) (lf 3473785)) (node (lf 123708011454621) (lf 106115557171377) (lf 1957999) (lf 12886089792)) (node (lf 1342104577880981547) (lf 990910679573102740) (lf 16980484317) (lf 131953475846196))) (node (node (node (lf 401425) (lf 15705358442) (lf 401425) (lf 401425)) (lf 35737953542185) (lf 123710025195679) (lf 3440955)) (node (lf 50031738740763) (lf 103916399665325) (lf 128108474212521) (lf 1089553)) (node (lf 99517145063587) (lf 1026937276964839556) (lf 9372022478413690945710) (lf 16107315312)) (node (lf 8707709976289488486564) (lf 66526963769369) (lf 8523849825) (lf 139650191573046))) (node (node (lf 86321931657363) (lf 136902151184567) (lf 123709890896033) (lf 3359067)) (node (lf 14832345243) (lf 69823350956091) (lf 62129722712165) (lf 16644087928)) (node (lf 127004935774371) (lf 14832738501) (lf 1085497268139327664) (lf 125354526933016)) (node (lf 132504104607919) (lf 1794139) (lf 8120967233) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p2478879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fa368c16d098e129a338c671119a0862059c991016625b233cc0a104aa271c18089cf046517060338065051622d2059c74b005a00c405984530ed617042d084468c43135c2bf46078c4201122e0c969132102ce4c889af0ed6259c2c283cb008e1c1420785e30bce176c3af873f0ece10dc3a3874307de1cac2e084b70b2627543038733117202ca2e0c06900ce01942bf89dd0b8214fc1a682f90b9e1b5c36886bd00f219e439989c711721cda4dbc4c10941259e4d7876b132227344b3826f04ba09a439f873711721cca4d7c991005a00c42d08969088d26460168031088611144db89af0b421daa4afc6cd0d0210023adc4ff09251aae05080b88c2316341258297132208ca2ebc06700ca0c642a3c27f069d102e4f4876713ce102c207806700ca00bc01689eb0ec617cc2f885ef0e7e1d3c3af842708e21d2c2eb85470c221aac39b8319069a16b413982f68d571614355454780d2019c35c86c913ca1ccc4af84fd0afe15ec2a3875b0a0e1d0c26b875293cb092c2c28289050e1cac39783d70b2627943a146ab8d56160c10985ad0e75175e224806900ce01941a783510bae0afc2bd84fd0b7a26c436449eb8816265e4cb89a693d3102c0258047086210dc23249e78816012c0238467084e11a24f2c06900c612dc25e837106ae1d4a4f1c08f01b12786107821693bf055c24b49dd80d2019c2be49db89fa12424ecc0790435195e35e865693af18341d749d587ba01e44b1c9630b25274e03983b49173019c03288b893a317ec3af49cf8cf61a3432c466b8cee1b34356440b8096011c018802d0816111c2d084688c0f0f3c03380650d721aec30886070cea19ac4e383b10e6e01e43998273121a0d443b582eb139b176c3b349c78b1a271a4d3c9a70b2d272e1e4891d0d71272633a86110cd20eba4e3c0a1079127161b78742938719a42c680a10c2219d41e446958d2a08624e0c5f50e9d1a5648e86468c17182c34a84988da31b4430889bf8cd20eca4dec27f0e6d26ee14785988c131b3c3048693093126e64518492936f265c3b149b5831612d24d9c18b096526c6308867f080126be2f2874e935b1a3c24c49ab921616f24c6c20f131926a62678742934f1d0c2678756934b0be4181834d05ba1cea4d1c27306a1268603480650096011c24485a10b4a11a24cfc5090921267626485989337194c3698628933301cc114499787ce1d0a4cac757099222da4c9c2130b052646050872a931f13fc25c84908c2f185c022498d814208d24c5c20f0465262614781b8930f098c10882c1042d22de0348067116d261627f84909307164c4c0c6b912ff184435585828c2b1854015497d8b0a164a4bdc449091125e6265874292ef17c43b1497586260d324b9c079076125c62f8874e92df01e41d9496d92ae1d8a4b5c6070cd60eca4b4c3e10e85259e395896587de1d0a4b1c6c10c1a0ec24b0c319069d257e03380650be61cfc2de85db057e0b343b5834d06261cea4aec0790431256e36789598c1219b41d7495787da1d0a4aac15712aa193424949558b0201e40ab82650435254e0a4823d0451243e1d1890e92a309ec4a7c185036d235617788d4929b0df41bc84a0929715340c484ae929309ec1204947870600fc21e853a928b0dfc1ad494386fe0d7a4a0c81b0f2a12ec40a493f8a9a15f249ec75f0bd21daa49dc5a10b4a21e4226883e92730464090834c926f153c1cd857c926b0a4c0a080d692670fbc245493185d6089a497c549095924b62a688a69257132c2574929840e0d22493c1770969249646586ba92470a442cd49218522166248fc6bd0cf12476369867492370a1c47548d9850e236248cc2d70449245e16682b48c87149c01f460f8c1e190a31fc6bd0c7d2456347849692270d5c25049118a5615fa487c5270afd23e629588f8921b0c6446d488d911a192a485c88d0cd924261868242920f0614257490591f618f2481c1f100b12406264859691ff09e42cd48fd8516166a324c6cd0c9123ee366869091f314b401f48f78d8223d6346862c91e713842cb48f186a60ef2318c6c50c6123be27388c891db0bac139834a91d7081c1a748e986b200fa473c27904851906305864091cb160c32386d30d55238e298803e91c3134446fc2950b311b2e36686ca91bb224c32348db84e6090a46cc20706a1235e29f84ae8ca3183c32848d585da00fa306c60d0ce1234e34a86a90cdd234610d88cf8ce22336346864e91971b3433548c9851e1672326c89b0c99231e36986d0918b09fc2cc48c384fe166a460c35706e122fe2618596917b0f9c2cb48bb8516166245cc273116922de2a4857c9143228432448b585d60d42459c279048922c610882cd042d22be1f8859a915b02241e048ab894e128c1c08529007d22a625384a307020d6a453c54b00b1229628384f08d331b4c34c48a38d22228636686ba913f1df403c87b6913b01cc1d8489b8c161a5244cc0a10465225e26788468c3f187c33a48958d76181c33583ae8c3f184433446178c3e181601586050c2d224e3698652912312e424945238d76181c34884908a43148c290803e911f187c022488d8c121b3a445c28101ad22260c284b2910f098c3e4488587a6204a441c8810f92098c3d5488184a6095c3d7487f90c6214c25c886090fb21f41e783d3104921f641783cd1099) (ReplayFast.packedGroup 6 0x29463118a4f8d061002526c41f075d292e412844b1045292646783b0948f10442004a4584221a02521ca4304da098c3c64a438f26099c3d74a419482096c13387aa94831e34129878e8e0b0b043824a3f947e113c2298834947f21442258842927724ec4264a3d842608c251dc84d082620fa51cc09105d2089a51bca370f1e09c43b84a3784ba096c3b64a358fae141c3e94a3390ba12f43d44a318a6a00fc1ac84a88313062425a4445899612b21c6c037006611143134375871a0dd2517c2ff06061f22516c86f0a0e2172391c72310d2141c42b4a2b8022003c1144a29824602ba38ec9cf04691c5638e87148e4f048c05a4725897612fc42c402380c6008a391c5010a222152390c845082620da38fc77b01421f3a38ec3d307ae1df238dc3c302120ef238cc3d30da51c5e35184130da51c36004870c8e2b21341ea87868e271edc1e987c08e23006425a470f82ae22c2386c0890e1708a411381d902e51c261f38707899e1672382c21104be055c10b470189b61672005c6fd00151bee378870a8de71bb438446e18dd21c1a36ec7010e091b4e37a86d28d9b1bfc36646c78e061b1a362c6fb0d891af637786bc8d6f1b9c35b46b58dc61ad2359c6f90d651ac637b86b08d5f1b9435746ad8dd61ab2351c6f30d45016637080588d1b1b843464015801a0052011c00d0045007e006801e8043003401040598dba0162003c00700b10016002805880171c84005470b8e2a002a384c71100151c1e386800a8e0b1c9400546d38e32002a366c72300151b1e393800a8d8b1c7c00546bd8e26002a35bc70b00151ad6383800a8d671c7400546b18e36002a357c70900151ab6387800a8d471c5c005468d8e0a002a027c04f00150136026800a803300640054015802a002a028c0510015005e00b800a808b1a8c022461b8d46186a312c6b70c49191636386448c731b1431c46238d7a188a340c6cd0d5919fe36686808cbb1b3432e46678da619fa08bc667022d198e33386628c5f199c31746858d1a1a1233dc68d0cf5160e35a85828c671acc2c146238d5e160a30cc6b10b05045e3198116808b188c022402b8c3200aa30dc61b005519e62c6867893ab09a44ea4a1189ba237a4f7c27d13dd04be02e812e93db0a1c50849e980d227a24a2c0131289250e00989428047005401143a780d20e9a1d5c06907550ea603483a88127003c0494097801e025a04ac00f0129026600780988417019c105420980ce08220a1c0650285007e00a801e80430054010414580ca0512057c017015d02c600b80b0831f00640c740b5802e02d21adc01306b5026e007809a841b019c106414780ca051a0c9c0190325064600c819086bf004c1af435d80260d720bac01102e905ce008817282e300440b849eb93da27aa513c4dd0b3928961eb89c6925b007406b401b80361c543a3830f062201644148a25040e24b4266857d0736203a512c82900360c4c419882d0bc623844174a2382821232507c489090605041fd4a0782760d42453c391071215f2354c577071615fa00dc6a9040e20b4453801b105d229e2f185ad1065006e3548207105a006c25b82950b4e167c41885f5104a0fb440746a9901e006c25b88df105e20a438a87470b5a20cc2f185db0bca229c416469f8d521a7a0d2c1a506d51a6e0d184b28ceb007406c465382ee12ca325c6bd0c9518b6366869a81f303e41a5401b8036203a30ec3a30911184e28b8519007d120623085d88617104c4114309890215fa03ac57706fa15f200dca0f0f9a0cbc0ca8745140e092c14a8293050e20bc3bc87b30b0e083c2d6883307ae02842c986b90d821b4c34686530cea18b411983090616271c22780450c46187435186c50c6a184c00d80bb017a01d409748a79062209416e834d074a282c09c893f114d288609f834c943f0e541b5463b8d6e18ec0bc4a07940e28762738598940f20bc2d68a071065286e362861d0089286600e80ce942f14fc2564a1581421de2509c6bb0d231b343488496942305b448c4a0f84f609040c28828941b13742cc4a0b874a15f2504c44f0791281e2f185db105a20c410382dd0691190e1aa84a08a6b14a432145338a6600f429a4a05830a0902501c21306060ad2500c58d0b121f7a4ffc58d0f8d27f62c4886693f7062c124432b807600e429b43298656014c19449f9857a16c40f781c293ef110421f803e93eb10ec21e803e93e70f341d749f184520894083809493df0c5c055824293db16ac2d987f693d7210c2d687e6915322a400984a693d30df41d349e78426279617d823093bb138c4dd46ad8d5a160a4e6c1610945240e00c8902938b07f42a8857c937b003c00983c2935f084410787c693271634335c9930cd6271a4d3c83f07ce2042313c00f00260f12052c045014a188c3518626934b084410b48d3875e234c24b4321864209224b6c6cf0b79259e107889891730f9c45c466d8d7a19b2349c6bd0d25196e333865a81670a4c1a34031881601a4032802d006202cc4b3848b0885259e4b684370e9e26943b189d10eae25e44b349a58166269a4c8c06700ca0be44c889bd069d26460338065134925b6059840b00d201940168031091611124b3c0690166018c4e248b989b622e2466c95f0da923062628756917301a403188c0916b1d5c26287428e971494034806709aa)) (q (ReplayFast.packedGroup 6 0x3c00885ad0b521bac0e2821308e21b9c114822b05120cfc35a871708c2118c02c81f7014228940bb871c8e2f000400187170db911c63748003000200dc2d0838d0d9a1b7438b85ad0b421bac00080030dba0b343748213006e0e343668b8908921c9c23886f10d2a1b8c5aecb830ddd11c6009800f078a11c44de438d8002000c36e844907f216b435b86eb0b56083c1668b5d071a2d8435a869516d61bea1c6c00100061a8c1fc86b70dba1bd41c686f1079a2e1437182970b322d642fa800a8a3f0f545a84037818e1ba40018001006e0cce2d086dc806f000c00083330d6e147c37a803716c7094c12886ff16c21b8a01bc51f0dea16dc2ec83130dd6000c00083330d6e083c01980370b561a8c5b186cd170e1b8c0a08b8f1702121a5c3c20f170e1bc41ee8b84970f26f41f086ee96c7000400186a30b6e0c4c3758b610d6a2e1c1e58b62970f00cc009800f006e0f0c2cd84470676121a5b1c3e3170a1bc25b0c297115d147e001800106661adc28f8b5d8496094c12786ff0dca2d742cc451f88d616dc2ec83130dd6000c00083330d6e083c2f886ff0b561a8c1c686f1079a2ccc03c851f0dc5028e05183c88667003c008822904560ccc2ec475b8dca081c0d947178be21bd2077c4bb0eb5031e5b0831d0066000c00085a10b5a16ac2e886dd01de1a8c5b1838d0e2e031a5c2c07916650fe600780111709031e00080030dba1bc437a86e9001e003422580c707f2049c05880d9052e17c436643f9801e000c0008011026a1ad45aa86e704520d0411540c78002000c37886f50dd2003c00880c7026a1ad41fc8b55170d031e01a80330002049c05880c714560bdc1a54b638b5600cc00085ad01de17442d08b61063a015401b8139024e02c45b18b8f888e0f944de4b638912121c1f780c7075215b41a74b6196c200040018b6296c3000c0008b60971b003c0088b8b85d608aa5c4c24b04a628ac3734b878dce2e1614582289707003c006814107de03425c0c3ef0ddd2dfe1b586bc96fb13043594b7b897a2ac25bcc5ff0de92ac60ab8ab096ef13943774b73801a00445b94b75874a0dc25b9c20703712dc62568b6f896615340c74b6d8532166a5b5c3e313792da637c8a5f0ddd1a561e880790d2a271a5b3c3d10cf12d962c68898828f036406a8119028d2d8e2ac86b296c301642ab86b296bf0f9c3774b5d89ce1bba5adc4e70b392d66001800116af13243594b55879a271c30f8a8a8a3f0a5c28f4b538dea17b43764b518b1a028411986590cf6271a5a7c3ed0ddd147e553859a8a3b147c28e803e969b00ec01c853a969713841b842f385e20bcc01f4b498cb6160a5a3c3d100f219c41d94b45874a0dba5a1c3a509192d060b684a2967f23ec352475b95521d6a59ec11d02852cee13c82770e292ce65548490966f1d3c00380050da52cd613c824096670b3420c8ab296630a2448c41e58466079411a48e987820f0c08588e8965f00741b64b2d881e0ec2595c007002d2ca60a080d8964f05444584b2589c2207a591c3e311852c861ac89b6963f10dc21d842b00621bc446a87fa963b0e8c2464b1b951e200a58cc2050af52c5e21b842710812c561e783c8962712e43ce4b11817a2c3e317867c961b07541054b0b8c46197a584c141090d2576130895c960f12ec3ad4b0587da206a581c487160312341c483a88eb7055c3ad4a9b87da2a6a57fc3e30b35238e29788e295fb06840ab875095f3050413e834a8817102c57c4afb801e004c3788437078d102e03280690816123257cc06500d2122a57bc43707812bd603c83d107652bce1e7882c95e3099c12f880895df131425649f3884227ca576c4c3094505560aa849295af181456b470187e61c02575c26512b92ba61ab83c28e0f0fcc3834ae785fe1fe2572c4cf095901ee211807a95c7130429284a295c319fc2044adf831a12d20c3c18704812b7652286ba95b718341d94a77842629da399c733000a001c35b430b88420c2a56cc10501b1038608880e095af04544474ad5800e1aba569c0070d992b4626a88c4959f08142bf4acd82ae1262565c35709490c1e1828307111d2b261ab83bc958f2394387407b80f60ec2562c6230d9d2b0e27088129583239410c4abf8f7a15043df4abd909615044244abb903e133c4324ab9948a19dc1e44ab787e62a6a55ac80d05f61f7a559c67107612ac64bf868f09252abe121809d155b0f24555c6810ced068602d805f03412aa64bf868e954f0fcc3774aa58c8e2a8e108897e95430864327860d15152a7e42b854110a92a764028541100d2a6e26d859695330fcc52f4a9784220b2c54ac07b04312a4e08e834c9523001400c4a8f8982128a24ac8fb02ae1252546c5450959054e108815291a301e44688a8b87b625ca3aac7550c2d2a2625384a103b605c2164c94d074d054e1648153042d2a1e3fc827f0f952a162a08818950725fc3344a81831e05244544a7f90260f344074a7d87ce208253dc847098629742cb4a798986136c40b4a77860608ca53ac9c70fb129ce2d1881894e3130c2564a6f898212b2536c4c910a529ae18383050c2d29a6472870494cf0fac532c2850b35298e1f58a5694c3168c4374a5f899e165a52ec3e71025296e1f987e294b310444ebc9d70c65295e14b859a92b3100c4ac868294ab0a142cc4a538422) (ReplayFast.packedGroup 6 0xbac0268019002e013c0fb8207040a0b3c2e18225044e05cc084803f06fe2df425042cf8a4a05cc11241f785d6169c0fb8348847f040411341f78b420914196410f8aba043a094c5e50da5043e38886b28173027c1e4810f017100de1e481290171004e0008019002e083c10886e106421ab2006c319000709ec12340018006000400686b2801f1384553400d83ee1c0c3778037001a1bfc2678a5f118a0fb45a9400d83ee1c0c377800f0026003416785e50dfa1bd41d284cb06d507de2d0800e806b0fb452f400f8006000436e800f0dda17cc2fc86ff0dea2d3c377800100061b7400786ed0bf21bd42f986ff0bee1bf4009800d1541003e00080030dba00dc00787030bb617742ef86ff0dfa1bd413f86bd00670fb4332400f806e000c000800f001626f437f827f145600ca007cb570dea00dc18c800100061b7437187170dee003c35b81f70d9a1614019824b04f61abc25e81570b261aec32488b10df100ce5ab86f5006e0c6401a80330002090c2d682f706962be428f41f7806e09fc0fb88c511ba090411f824296af00dc00080030dba17c42fa86ff0dfa2d5c46249bd800600042f782cf0db91bc6271859e8dc7000c00086e30d9a0f3c4de86fa8dc71bc437183cb14ca00da378c9bd07a21bc24dec3cb13792d2e08f80ae96531aec47d898e95b7159c2444ad7899a241a553c3ed0b2d0bf604f8aa6822f037c17e8116954f11541e44aa1874a2d2a54ac139069d08fe01b803500060004057823f00a604640c8834f0992082a504c119069d25ee22983c88dd30e742ba46e7825a02e236fc42115151a8e22583c88a3f046405743c78b1228221c6c31914090b8e2f7800a841b07a410642cf8bc60f1a02cc1f1032100460f98190801f00dc007801104e608a201bc003000200dc1c686cc806f000400180590dce003c008822905221ad4351822b059e1ba401b87030dbe1b74171851f12f500de351803712f72d3c37a4129825225ea01bc001000600dc37685f906651be62d686ac8d470e345b486fe88630f444e3438d806e10c2167c0590dce092c515429d88320ec202cc0030002016414e86f5059e1bfc01b86ed0b2e2d641c642cf806e1bb414e8b7880b301643718aa7006e1bb414e86f5000600041674471899a12ba14ec6a30e06168400180010dba00dc376829d00b21b8c1f885f708e21bf236fc0370bc21bb2351c29d006e1bb4001800100b21b8c1f886f9120217ac005429d80b21b8c5c0829c85a30b4454a429d842a00dc02c86e30d460a7400180010d9a1bb42fe86fd0dde004c00684e516e91a8e007800d0002035406c8629823202d2313c4d10b39016601b80030002016436684318dda000c00085e70be60ccc38142cf8bfe1b3202cc6e9041e00dc376824d0006000402c86f5059e1b742188adb0df510c6169807908422a82167c0370dda016437a86e9041e000c00083d5059e1bec21886a3089619e41e3c5a10e050e36300800a859f1ba405083d50b1a00dc376812d041e093436f8079017218ac31488cb0c92224c48e8973043208cc0f283c9083e108c1678ad680b31ba410780370dda0934001800101420f1c1c6807907a2016434a867104321124207864f0d7a23d41f6862680b300dc02c86ec878f2d3c01b86ed0002000c36e82d30dd2083c1268013001e0f1c207867107861bea338c07907a219c44b943c7806e1bb416986e90142083c1268013001e0f1c378807907a21a5410c84490c9e23d4313c0b90252121a02cc00300020b4c16086dd0b4e1ab201bc0030002016401b862693870f444b9845313852b6e5af89bc92d702ec4cd823483ef0fc40fb466589c2167a01bc0030002199437f80370e061be435e84cf002600342ef85dd0dea1bf41f68b7491bb138c5b9471d831e12d238bc01300221be425384c50ddd1bae35d86e5841e1a02332c71700b2000c00086278b4e1b7230dcadb0c6510c6009800f08620f1216ac2d50c36199202cc6e9006e1bac02c871d0c4e1b8c381800300021b3436e85e50dea084c2c58b49000600045c686b704a60c0c109858b046602745ae46278006000436686dd0dca1bec46e86f5086e189a372c7030002000c36e86cd04ba2e3435b83030426162c00883dd00f22d24118896b0dca1bdc2928a8f0d6525ae00180010d9a1c0c2f1800a8eb725ac32a46e5801a00440bb86e50436192435d8593096e12f43ad46e582ee003400881570dca081c5bb81b291bb1794381471d8002000c02c86dd006e1c0c3748b8d0d6e1c7437a88dd04a2147a46ec6e3154e237228fc6eb0606084c227851e91bb003c0068001052e036406a813501691c760018001171a1adc375830304262d8c46e871d15f7169435148dd800600045c686b716c6162c0fb86b50e4f1a0432a88988e3b1bac1818213000600041e583f10d6a0fe62298b5083ef0a5c0fb438d8006000437d83e315f5016637580370dd201641c686e70e2e0fe437f4717806e176c381438d8e06000c000838d0bb61b321c6cb63059a1c0c18182130b16000c000838d07c60fc437886b5014201e4119858791ba08621c6c703000600041c6847196b2165a1c6c5dd001507de007800d165107161f88b2880b300dc38185df0de900de01b85d500b1031e311896c80b31ba40018001018e00dc2d0838d0d9a2e242c38449006a))) (q (q (ReplayFast.packedGroup 6 0x11e01680468ec709543b14695841e1a523a9c2510ea51d9e1088b328ec7162444c475f84222e1234ac2510d291d4e2c689668e9f0f4417e474b8a4e2c823a3c54d11551d0e2c4897a8e7f161458a47378bee200a395c02d000e001435946f38d3e2292366c02d000e001437945c180de2d2a1e3c5530969019e0168005000e1aba032c1230491012e3d2818510c501260168902808f001c366402d8e8617043a988c1005900c60b884a8805b00c43a7873f0b821d4c016876700ce1d7c3b1402d8e7e012c024804700ca1ccc2e0875300621d3c01682d309fa0f1c251874702a21084395873712ee193c3068b69075d1cae01684fd078e1d1c2e08753094605443a5872b132e1d0c2e08753050a1c023a5c73f0096012402380650e660b4c018874f04c201e410f88cf0dbd1cfe0258049008e019439987430b821d4c39f80670ec6136c3a588b90e560944462873691731d2c12585c10ea61d0c03387010ec51d2e0258049008e019439985c10ea61d0c033876311721d1c26d873f00621d3c4e8827f052e1cdc395820f07b601e43a58767005a108427e84a302a229244ec474b80ce1d8c2e087530e961684018893d0e9d27462e087530e86019c3b58762916b108446843c78e861704489875280cf22d4018874f00ce2742034c6bb0c922692033c06900ce0f1c2bf49f386ae0f123b5c4db0b3101962e087530e86019439f876b09b622ea4f0c213046925c6139831904811dae3b180310e9e25c42f2876a92e31d8c2d089710ecd27061818a3c916b170445a875280cb2704018874f00ca17043a980310e9e1d7e3a586010ebd2706018874f0bfe1d8a4cac2790b31262600481670a4125de12689e092eb13645a0473b829212ca049c00901250f1e2e0875309fa14941e3472f8a422cac0048058878f1d9c016c0310e9e25dc1e3802d0b821d4c39785d70ebd1cbe01889c08baf135445d43c780622d843a74063813a0f1a016c9710ec6262439d89f3009601240238733132a1d1c018874f0b6e19cc32885f90bbe1cfc3b585d700c61cdc3978975005a083c15f829715d61caa2ebc0310e9e17043a985d715a224f24c4c04b0092011c39989950e8e00c43a78421059a16f4367866d13112da601883cd0e9d2d8e03c825104312d862fc873e93e726543a38989806227cc3a7406380c60a5401640638b821d4c26e806700c626225afc08f051a08a24c4c16d13112a860b68287044925c60188970932f00c44bb874e932b00c43a7899712ed24ae0bb88d6916f130c2ce45c1916e17043b589950ebe1704495876a80cb17e43b3402f87a61a8a016c06700ca00bc0168aa106a122de3b180310e9e22dc4e849a982fa09024c8c28d07d2023c33a48b78b8222dc3b54979801205242904969841e08d24abc8fb092524ae018874f0bea16843b3475786322522308c54912551706018874f0b8217943b145c18e861d5c2e0874707ce01a403189788b8300c43a785c10bbe1d9a2e0c75712ae1cfc470872f0096012402385c10e66264430889a90b3118460ab824b04fe0a5c39b872b041e276432388930c210f1e1e683c692cb05240b94957806217b43a7440b837206dc0a48174806300c43a389690815044e08983c8806300c44b2840a80630eb4018876700ce102c4ab876307f617bc2ed875f0ed61d5c265854914152d76261859896b3095403c82d3041e161c44c4b5784f628125a9c16704552d3e20c83ae91330c0444c49a1898e2222018c9a1085600c2595c22900d614820d4c2490352090a57cc507092525e6267836e92eb019c0328974916f1d5c4bc88b695430d3c18982f6952319dc4e3495792ae102a518c0d901ae01ac05a4a2b811e0f024fbc2070aed27d627189f1850616624f2c4ff09e1016612280590485251e1148225020e251a4dec2df05c200fa4b9c229044a128c25381070702251e0ee803e9193134446448f9851e0a4400f48e987a225ca471c1f5065a01542ae48dd8706042c01f48d58b860f1424f822a91a70e941f084829157133438bc183095d1c4639b8007000a1b82381c2070afd1bfe37e880b0bce21ea37ec5db0be6203237dc80b0fea27943ee46f9811e089a37bc4cb15191ad63958007000a1ad237ac20f049a08c2377c58d046602843c042f38aa612b2000c00105e51bb60008b2a8dc70004471451d80021472369c00111d11b360008a908d6f0004518404f8002013a026c0010099005e000801680a30004028401980020062357c0010e211a3600089f68a6b000429a4613800227d22dfc0010c25148600089f08a3f00044a34321800223e211fc00111a907de00088aa807f000401f410f80021482078c00101e2013c02885a30b42043a0efc2130d01071e175833b047d03c600082eb009a013c0fb80f105160a2413986cd0d6a0c8401c852d0b46170c16785a7081e0d340e3814503be11fc21b815102de15fc37d86b1096e0f744694321800207dc139828701e20bac026804f0d1a0c842e188f90a4a16842d38173065a08ac1a2c10106990c8600081f704e60a2434680f105d6013402789f502520d34167c5a10b4e0cb2094c105028903c60fb828b0d9a16941758205068a169c000804d002a1a34078812911f21494295856f0ae216fc086809106be2dfa094c0010d1a16842e186c713ea04a20fbc0010d1a) (ReplayFast.packedGroup 6 0x32ae2f88ca98be61ffa653cb370be2240a652cca5194e212c2f587fe994f17a42f68806994b214443a86011019328e43885e9109932862f385e3100d327e1448224993b0424085822a990f01546434c9b81421dca64cc5ab192b16945ef4c21984220b2492c925075d2e3e64c8b8f1929326640588770bfa21ca64bc3d7079e1de264ac8710bee2022649c2770451324616682c70f5d323e31b822697bb07d45ee4c8d9916213c2f6880a991717842ef87fe991309cc1134c8780ae0cb2642c3d3109d320e4de822a8d7b001435e4c81800a17bc5694c7f90ce17744304c7d90ce21842ee886498f7094c3e54c798bb6208262fc58518be21e263bc55d00cd2afe1e7880e86ef2afc3e2435b86ee0d6a63ac637045531ce02b832692cf259c3d64c718bb62192637c7df04a61f12636c2730e15309e6138c6b900e17e4425471d89a21c72443c0050015220644087db049a2022440c881110d31a62f2884a98cf21d442885fb10f1319642e886f10ea263c43c4c298b0a162443c4bdf98522f7c43c85dd10e1318e439880b0c02213a61acc331869261642d886d130a21ca630c03b007a0bd262ecc6118ba21ea630cc2f10ea17dc406435d86f20d725efc5db17bd316e3918c5b10b5317e2c2858b0fb5317643985eb101530be2ee8c2e98b721b427f8872987330e44334c5990ce162c3ea4c57879e20ca62ac8851039314e624886698a31edc2ef87c4922f084448b4c4f8c6e31361398224989716144314c498bbe211a623c3390af5311614486f8970b30045c24c439886310662088770bca213a621c85110f217c443d4c418bb6177c4264c3f90f6113c4274c3d90ea113c4254c3b8bd2211a61cc861186f17ac4014c3590e621ec2f4884e986730c443a85df109530c62ee85f510a130be43a85e1100d30b6227884c98570894115828d012930a6439887b0bc621da613c5f70bea1ffa612cc250ef20f544124c25879a0f443be4c23983e2182610c7fb0c02209260fc5f5108d30762c687d498372e4443988770bf6213a60cc5850b1a1f6a60bc36106f20d6a08fc11f00de02d260ac4c9125d304e01d803d05ed304626b8912981f232c606c3dd075d1b1e00386c698170de41bf848c981307ec603c315069d301610384cd036d300e2d2887a98031bf440485e110f12ed601f863717692ffe0af8b3292670e944994bfd899a12b25fdc01d07de03625fcc3e117e92fde0b4822c83e307c40c74bf5898a1c6a5f9c41115152fc60fd81ae97df155c2584bed8156091a238c54908e11d9e03c87e10ece202a5f5c3dd0eed2fa644c84b297cf12d42a5854d000d2f9613d8bb297c7061426684b297c308fc2e14bdf8bde21d24aac4ff12a92f760f4857a8d8f00143634bdb862e01241398315127a09125ecc54b0a9a24f25ebc80d0bfa21d25eac57d0aea075c1044bd38a9217625e8c27514092f3e0818142979b17cc4324481831a011c2ab84809797153c44c46ed8dda17625e4c2e902892f1e08480948ddb15442a786ec978b007c1b746e784ea1b9a5e1c03f06b20ef2290c521012a00e40b94bc183a6082a5dfc3e5170e0f025dec1670451108e0c68323048107862ab85591279056e0f081c902b5107e149814101a50b565aa80a113b21a542108423083e19640ac82d49777079c1054bb98a86286a5dbc4cd0e052ed604582269767061412244078832101a31bc2e905ce00fa0adc1790c6e056a5d8cbb10eea095c3b84bb184de09743e44b3d891a2cf42414baf87ce23ca5d6cb070c9a1c3a5d5c4cf0b312ea60b084a6974f0b6c16c803e974b214c25e879e91bb216c25e87a6805b00b446e48f9805a23e24b9c02d12e5000601680008ddb00b437646e3805a1b8a28ec02d0a391b4e01686d28d6f00b435b4007805a001a002c02d00091a36016868c8a6b00b429a4613805a184a2dfc02d0b7d147e016851e864300b4190423f805a08fa0fbc02d03ed007e016801e804300b4010403f805a00fa087c02d021d2e8e265854b09612e8602384b0885f00b4219842f007d2e7e08186f8973b00b41f7828d1322023c1e1813d04520f041bf8169007d2e6e2d085a510852e660ec817495a700b45694b97872226d25cac02d0d1a14e24a3c02d02da2d042538381128d26f601689bc9727022c144822695ab00b456a4b91972217bc2f8884a972321342fa8870971f17bc2f98806971b07cc0c74b8987820f141f0835c970f00b421a8439007d2e1637f88768e3700b41ab8ac90942129c38d838303b600fa378c2950de12e0e26884ae9703176c3e14b7f888a1ec25bec4c1095d2de626284ae915713944554b7784ba1eaa31bc6390c6d2dd60a0848a939713942bf45939396164a5b9c31d06361cca5b5c20506a12da60928488924b24942c94b61805a15dc2ba82050746184c11f85c29697029c026494983022522599c17f03692c860c684ae962b0c0c524c6810daa173a4e8c8fb119612442dc83ae932f00b427083a507da199414b8295003e0dba4bdc7ad04261eaa4b3c7eb02ae1e4249ec02d000a1bb2185c30b104a106441a46e78302090232cc07904c21b9a01bc20f014201e41e8825116ca195432c88cb11ea19ec1d8840f006d161e2c38b64920700b400380050db90d7e1b6836f06f20d7a460c15711a122e600e81b8915700740db489983e6)) (q (ReplayFast.packedGroup 6 0x1862488c3ef026e121a373c3a112210b561e682d483531b9c0d44587841e161a492c58512492e4e1748b929b3b139c1f98d9c85ab094416a461b8b0a186a3b1c58d0ec500de2c6803683530a340d4496f984a25ba5bdc58516f5258e2c28962924b0f3c4924955897625525acc58d16b119661ed86589ba3132c49749d58b0a27524c5c585131506be10081ae9b9f14b458c4c0984f630225cac383172929de2c58a76945f0a945174db7865e36da4a4c3151291220610a88809b9b09cc4984c2f8b8a30ba6e5c3bb128900b60ee802c91730a4c45c4c3d902617b43fc4a75984a1e1461e8a749987330c3ea4dc98fc217b43fb4dc78afe1aa41d34dc58f6e1ebc2f687c4819b16940664d959b2a1efa6e1c8250bbe20ca6e0cdbf02da06e40da81fb032536fe0b389729b7b0dfc250458780f209442c34dbb87e236726dcc3f10522167a6dbc24d04aa1dba6dac1d30afd36ce0b388a89b630a443804daf85321c026d6c82518e317e43fd40cd90ca03346384dab87e2360614b859e9ac3084c1668251168d31c62d58c7e8e6f1cdc4304c53842609546b040cd98a603344cb8816819b314c63880cd19232a9c3f140cd9b560334142828304f220a464887bb0f3e1e041088d80819b1fb460e8c531b56092c63888030faa0bec1098da916922d943c08817074a24cc066836e8613081c0db81b902922e640ba835103b60c226d5cc5318e2167c6d4c3ed102d093612682510ee9369e1f9881698a716ac6294da5908e368e2fc88029b432c2c501476384261a0432a87629b3f076401f40fb80da03ec04a4d9d853216726cdc38306f615fa6ccc2cd18a1365e4238601100536563d786010f6d364e4a1836898e316946384d91908e17b44014a6587e629926c7c833104a17b43fd4c718b5621946388c7e9b1b093c13287709b170b342de4d898d9216f26abcd570f1114f61c1853c910f001c4434d8799821c2a6c2c1d303aa08aa6c1c8250bea20b2696c0051a5926660a889989b0309945a34365811e0a441f583649aff0fc45324d7d82920062638cc711af7138440b4c718b5631c26bcc1d303b20d32171c007000a0b8a4b1c3cf12c517fe2ff88029aef1f742f887d09aeb1fd42f887e899b333644234d73874618da6b8c7f10bde1fd26b7c8610bde21926b6c24f0f8135ae0508259046935a618d831d15a5359e2988165095135963fd87af13b21dd26b1c2130f9531ce02a8c729ac30bec5b24cd18b0a1a022adc05500a6156a0d4ccd1015606a26afc11b0242035a116c28702be08b2647c287191d35760ef87d89ab70c6c18e89029ab308041a34d57906223a43e145518aa20c6c2ec4d5584ce1c3a6a9c3cf1061353e405884f0fba353c3c44d5184260ad26a7c12d0d55353609f84889a970a4c1a7442f807210ba6a4c5e310c1351e12987d89a8b200c13187ba9a870fbc146808b027a19d25f8c3d3108d05ee0bd8bf09317094c4c54d418202040c1134d3f87d228aa549c125152534f6035816300b134ee29682ed0b8534e62f388029a6f002404a41af850e05a40d7492985f20bfc181880912521f6a69ac7e904221eda494c23f04f624a2699c207050e18dc1a44d31852634be0a083509a5b001c3584ad5800a2b52695c3a1070934a60a089329a4f0b742e14d2582ae2be2638c8670b4a31c25f5cbeb101d348e5ed82429a430e8c01f4d1f84da09bc3b6473f88921cfa68ec0a9002d31ee63d87b09a371ecc12987cc885f02442174d19859a08441594d1784ce09c43b7445988b2173a68ac7cb04b61e52180c30110f1344e2a7857a885f10bc1e24d1185122ed2569c00515a5340e1878d029a1f124440a42d390120b4c3e04a2f945e2ad2686c9ef19a1342e23f834c87b3203c1ec881298d3178c6344d0985160892683c4cf004534163e884210f991a5641687d90d2a1e12681c1ff069932366468d0190f621442fc880c99ff0f443bb4ca197ae21e443885eb10112f5e6508bd699fb33ec43c88090bda213267dccfb0bce17943ff4cfb90a217fc4064cf98f66055c3cb43018fb60c044044cf784ae096c3c94cf587120e442bd4cdd8f7e212c4168cdd0fb22d543c24cf398922192629cc5310c933c64298cef8a0e217a676c507102933ae1c884b4996732cc3d34495892a1aea674c20f01dd337666e882c99cf0b5c6224ce59002141c4024ce38bbe204a670c18d0481337e429879f10061c143dd4c63984e318a66ec8730842212a66dc22b044a0a4404a4cd98be2219266bc0ab12793356136880299a70f5c3bb4ae795ce1f8a35ec0070d793346023893d048d333e114833f045501be0378016999b0a7c1a74ab5956a1fda665c7f50fd210843f24cc986021f82616cc2d10f1331e23d834c998b02345df4cc3938e1e0264bc9c70eed25be41287b712de1df207ecc97105e0f443c340f981fa03e21a2c10706891abe40382fb0fb1062610987da80cf019c0c486ae998301ac00b4cbf84261f524c7c98f109132f612982690ee132ee41887c312de1e2265cc559030612d265bc169044932d63f083010f8d32be09c8b4292f726bc4bd4c7198e2218a386c54d195d18a63fa83030fb90d9606c870d0c5203521b1c36506c6120a659c1570f8532c62a88caf83fe15ea656c8610a82217a655ccab109e21dc2ff880a995732ac40485f91099) (ReplayFast.packedGroup 6 0x3b0c0db889918360e842bc838106d505ee00e829302f61aca232c293040e006445541af814e0a4c00e8935035e11942338dc106de0db41d58379040600fa4c8c169040222e2233cd9d08ca029c00e89351d86306c00e8e6a82f7057c0bd800688cb029c00e829301aa020404781af06d32644078435f88ca16ac23341af8526022c0d4c13b0ce9030e0d7803e814f0d7c27384e501860a4c05380ab01520da4647808b01823adc75a8eb903522f7a75cc399073e24f418a8ebe83532dd418c846103513ade4c88cc09d6b0d7c6e0c4e71d85323e053835f09ce139406182930cea37340a08c1a890b17bc416436981860da2053c0c3014e0da604783c31a7e0dfc64740a786be139c27280c3052600740538a310282030475a40a786be030c149801d014e04d433a808b1982048475f812309ce137c2728369090930ae75d83b0890b264460d4369873e0da44a184849323057c1758c2a86bf3b140618293003a3adc05581351b8226441af4eb781863ae4149801d01023ada762c0c3052600742698bff19823ae275fc6371ab200fa0c1c18303f606da062c2071835030e14983f307de030c0628ebf11b23ad275fcebf052603141f783f305d63b0c60d8207126e22ac48d831d00913b0e2728c1a9d8302a44d480169d7f030c1f783f305263af64988c429d770c2c20888409d730a4c00e867506de0db409d837917ef18dc5fb803e9d6f005c05a815f02fa06d275ac93118353ace1ca836b070215fc60d4eb186360d3a757c3ef18353ab6053813514313aae26284a09d4f0e2c1c8848a973f024414883eb173e03620f5cea90942015c0f58ea70ae93aa625086a90afe3a9e1b082c898d331a46334ea58b56219a751c3cf0ff53a863e487751d3f084c393425584aa1e1a74ec1d703ba0d3274dc4c716813a662c289809d2f16dc5e64e958b6e35ba362c005000e1b12749c79304e21dd2372c6bb0b0a1b92748c6b912f9352e09a8d4a9d1f188c34e84f094ff0f2c52f8a7e9d1b2a6440d4e759cea25f2745c4d113751c9e2c687269d1305fc2384e87829a063a0c9c8b90292064a742c7d904a61efa741c1cf03850ab615684f69cc700140038e17098a1af2589c72510e2398c42b47258e4a2c4c3d24e819036207425c881488a307dc0b5803e8147114405142c38586181273fc4cf0fc539f61a4834f174e18dc0ee810305ed39ee3b68dd50f1d39e60bb84b09cef09e42114927924e08c273ac4b7096139ce42488450f6e2c1c3cd4e7187622092737c8450be2216a064c34d01920d22736c129069939ae1cd836e97df06145f74b2f87d22cba734c6110e55399e29a8c109ccb0a0400e8e029cc712f43d1498d8f121f0c3ee82691319398644088830f812ea626f8ba896ef32f45bb876e9c171314705492d852624b272fc12d04aa1aaa72ec8730f7e0b343f8471789a61c5a72dc7bf09721ee2584c3e51611080e101816903713966137878082cb05942514e57851a251a5e6cbcd1005395643984b910b502ce09a80b29ca721ac42c850710ed394625e87949c9f1c143268b069c9b13442cc45c18b82092212fc25f0ed9392e64d87c69c93020c1e14e478d962a42722c3e71c87139c2cb4e41902e22f626d88bc9c7f0c6413f82428a4314843854e3d8fca1f1c21887729c770a443834e398eee01e43d84df39be6166271bc94b000d38d670d8e33872212b2718c1eb03ce12ba717c1ed03de12ba70fce1f105937966f28832950b2a1440d4a9f953e2172716c73b094538a671488309c5713245464e29879a213a713c2970e0d15760fa855c9c4b216c43987dd0f4e33a43e14e23902617a440d4e21896612b40f9855c97d32fa40334e1f8a8220aa55ecabd10a138762a0881a9c3712cc44c84ac9c330e3c2564e17803212ca457c291115d37a65d3834a819b138c6dd40999bd2163c2d98099019a1eea184c4e3061236ec0104e1583b605d2709c10106a1384640d85eb0ff1383e32389769c1b00840dc4b63841e2d8a705c4a703b612826fbc1ff062a37da3acc7590c2d38263a886169c0f09444ec4e05852a138c2cc4e0383fa06040db4e018afe15d40f582089bff141c3de43ab86de0db41bc83aa999308cc53b8cc89bfb1fa441287ff0efa1edc160895c8137042404d4a0d850628326fdc7d30fae13fc3ec4df982d6128a6fbc34f0692040c0a248c18f5223043c542d5841e10c433b867d0c9218bc16a4df58b2e37ce14b83f68e030a5c3804b0f8cd2247466148f98a4e190a32cc03b007214e226ec03902de07da237c4dd051e251a22ec3cd0cb22c3c1e440cd819a169422e8c7d102e13841f683a50b3e23e41b74393872611ba6f8c28f143937564e389cf18a52aae55589c6978b0a545ad40999baa37a422e845b08be219c6f88bc5042a31fc04c88169be3200c2f08bc58b4a219204cc09909c20fb41d286f1178902666d58141052e0fc433284e3004628c406c80d7015224f404c81ff062a0d12184c29506121bc26f7c80112ba1dfa6f6c9cf0ea537ae2be89e993d215da6f4c8470b56219c2d285df10c9379e2fa88608ccb0a5c1f986649bcb23a43c54de38f16271c3ef49f189ce27c26f0c77d0bda1e2a6efc2c104222574382876c9bbb13846edc3f30b2d37661be83aa9baf1df42fc87749bab03344314dd3840205ac45c469f8d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x17b44234007902a13fc40c4005800a34b4731872a800b001c002872b008e005436383c70d8a019c0058afb1aa22b4c1238333165225f2033c015093e1b1a00ac01515aa35445698333000e00142e285db0bce1b7436680f10e66099c03386e10d6224f625e888782ae1c46509897c80cf354456985e3110e1cac002854500cd1b86395800517d2130463b46bd897a3492356c3e11689091e00a8ad51aa22b4c49e8007008e001413686cd0496096c12386e08bfb131c2594015802a1b1c00686cd1aa22b4c2fe8887093f011c73486bc802b3544569800d0bce1b32006c015166e3544569800d0bca1b1a006cafb0019004e20888d0801b24f4023800d0e2200546a88ad30666001c002801312fa094c3564013808e00546a88ad30b0a001c00286bb0e563014005849f0dba03c439980130d0130161038611099a15246f546ad8e6603c465342e3874a13941b740159aa22b4c2c28333000e001449e80470d5a1b1c0068711002a0b8c399801304a6260c57dc047096e12cc39542e3800e001407889031aa20b8c569449f9aa2320200ac01509ca1af200ac207008e001c0028015036e06cc14386bd074a0dac2bf849f1c291ab6356872a8d6b081c2728a0a8d5b001c00286b50dba1ab457d46b59aa2176c56946ad9aa22b4c1998007000a005402384530bc6176c44386dd099a081c60285a712a20a4c356871113261ad26a8c72b000e001435e84cf1c2d091e18c82468e330fb438c43338d7a0ccc1e58a5f0e551c662708b4481a3023409e80d08667001c002871900162b4c2f185ef06661b1a66dcc0b07791c6656983cb0e56001c00280150d7a1c641d284cb06dd32de1f08437159132d6147899c991f213c2358c8c915b048c45680ae99071f0c2f787be86f30de41bf848898c320cc210887a8df71bec3fa82130fb92dc66f58b7117a927a649f8e310a9a27a2059c99d04f202ca5c6cb8d09652ffe36b85ce97ef1f7c419878b101a1fdc1e88dd4978b0fb45e248a3897a25f44518af897b31d242d5876896e30e9c01e820885870b141614ab58b6628fa290cba312790ca65d9812117b212c216fc70b00d6148207dc5b306d102ce05884c9117602cc2d38c8c816702c426488bb016638ec61280fb0b4a267451f824b0266053411bc7ff0fa237543f4414d826628bc0a68dc8844317b43f0414d984a3a8451f8dd50bda1f7a099c78b0efa17b43ba40fb899222ec0588c8c8167132449080b109920fdc2cb40b1899202c439d84c9132a26ec5b840b1899226ec4ca8b7109922a342cc824b0b2e0f8c4dd89951b7222ec00480b1095a12cc29f85490a9622640bb814d0266088416f845f0b660ca407d822b057e31840598bf701b608dc517cab5145e32d211bca01046e1f243ef85e10fb908de11b86550cba354451a87f697ef117c206847d024d28d63f085e10fe9286651a87dc846f28f464d823681f703ec04a8101024d0b7e264859707c622ec6dc89bb0b320024110899504960fb41e585b505be01cc07d809505c20be450c4a2d945a21ea5d0c8371082141c41d4a199402208440884530b9e1b5c336865707661f3450a823685bf08ac64182df05e90886110822b05e2000417ac3a31c01088611080950212170a099c5490a7e13242cc824b0b2e0f8c1f683cb132a36e43ab88bb0ace0bd42d38321087a04cc244844914322dbe40687df0f1637543fb4a1994021f8c51785cf0dae195c4cc87ca85eb13f40048b4d19b60afc0ee82f50b66208440f85e10eea1f243fe87fb0832114c72385bc8eaf13243ab81670b2e28641f683e311512866537854909921d5c0b38a8f0a4a22ec646499b901610643fd4999945e28f23abc4c908de26543ab493f9c6224fa3abcb6f14dd0b8617082bc830306043ab4991882610024a1c7d10bda1f22359ccb7007d190e050858d07aa1a8a2aec3eb1c91119e1f1859688cb05bc01f43a18a4a304210fc151043d0dce20c8de486d30c2c420884f082220c20bdc75307aa266c72f417589a22222065c999076502ce70c837280ff048c1af4019803a0dbc1f483ef003a0a4c0c180a700fe02cc0238135003208040bd88b88033029c03f817511720cd400e8293030602cc023831d1b3a006401f836b0702250c2e18c42816706dc0da820102e901fe03f831d1c3501fe6e9801d0526060c03f8ba1009a032c059407f9ba6268400e80c50526060c2ae807f0b460c4448188870bba1b1a00cc0470196006203fc01d0526060c19681350242033c026807f016702cc01f41af807e1b8c32140c5803a0a4c0c18207180a22e40238135018a05ee0ec8350818b007405382070526301445c817f018a00fc6be80cb852601fc75640c5807a0e840ba80b386aa0daa053c293003a029c23380b309a6060c5ff80cb007e03141038c0502f6011c09a80cf010211920bdc3a1143e152c1c08578818b06bc1f980c51d5d032e05984d3132102ce05980c588ce06bc1f480c501020da2062c293126102ce0d786b30196119c059817b00ae0fbc1f98ec3018a064c45c822313451ace23380b302f606bc1f783f3052600745fb8ec3018a3aca233c0a70526022c09d8a188167029c00e8293026a033c02981af07de0fcc76180c51172064c11183170165064e149801d032606da0bdc1af07de0fcc149801d02f602040028bf703f6) (ReplayFast.packedGroup 6 0x9a43b68a430282290412580a90f52176c2f187a70f46301c4f78005073a2dac30986ed09112dae1768b6a8ddb0e741c88dcf0c261bb270bc5c3066a33d2603c1ff180d1bb66f587948153050418c834f0b421e9c2f787a303fe27bc1218005015211843764e138f36381e2f885e51be71e9c6f7c5a10f512e4e0a0828905d60d445c982050642184c6f04deb82820fbc2464de5886e170a5c6cb8d09591a8634286a081cf039c0264de185d6170a6e9c0df01ba185a6e4c0a104b2271c4e78a7695b3022c56c408181020132399c6d70cae1cca6e0c53f14e133e63c887930f32112c73d456f933a214a27cc2eb064215bc709822686c313545478eab120200d41b08ea90aea12cc27c81d319f205c26dcc039088507ae0f581d30411363e36685250bae13542cb84dd1afa3aa40f582089afb184c70085c3074600026b2c0850099350e2308d429aa30d2c1a881e90415350e23180049a831a143304d2d84223342194c185099a0ca45024bed85022fb267dc26904a221e44fa87de99f300246be84ab09450f361e68851153620821e6c3cd104123ae2618df3117d0f362d2884308960f3420883ad09b61c0445d88c511d61f1267bc11b02320922664c213169228f2653c8350bbe210a55ac125000928761f58291011e035222ec411108505ee0bd8e45106505ee2738ca70f8a2a9c4288a1d05060a6414a87df0f16203403c8a0102f602845178ab508b9329e1478e4d10cd3206268881698ef26c43344c058f5e1f245aa877497ff18043fc461f8f6e1df4474861f0861021e043804c97df083c703490b92160a725f5cd4102892f3e19b8bce97530d5c5d44be987ae1e125ebccd310392f565ea80fd07962fd440e4bc3970e2f0a5eac0fd07962fd46694b9d894612840b78359007d2e0e048843907812da60ed817296cf131c4a349ab97d62072471c29d083226aa34dc123146113e60d6869a845b0c44002410f807e110c1008d30809f0a1c08782eb12620894040804e821f0bac0af828709fa08b44988225010a01ac087832117ca16842d384f911c62d9c34d834896cf046c6438e1a91c70d441a581a311c612ba116c2eb16ce08b40264b6785d6057c04a81010b462d9c46c84c706552d9e17582870b46089c4a380950656350446c44f991c205b40a884b709a6207427c885d168b178c42b44f997d626e427c897d166f1e2c12e87de96531f64560c25d0f09057e14386b307020e0c560815f05d6013c1124afb82722da41a54ad58a8221c227cc5e30fb21e1412e897c82bf1acc1c0838315821b44143804d02fe057c0a78ad30a6613e45c185a917bd2b4e266820703612b0604483c49553089c1128089009f057c026c04d009d1ace1438a390c6e1aca027c051009e001228bc517074615d2527c5a317be2e1462185450d6a2082509cba706220d324cdc14107de24b24ccc4c9052e16624aec3f1120123ae6f2861f1bc5220e4178419107d11662a6854b00090c1e2448487074a0fea168c30708b2223a123c23f069505660a6824d0b8a28bc4d786230b061a0432f86d70ca2196c33b85cf05a2332471e82c1056a2694123811102b21dec39485a30f06293c5dc84170c2905364d787cd0f921dc43e3826100f20b0456041338b8a26bc51f8d8f0266250c40185c516ce3782099c5c5147e2674125814d02661ffc5b387d08e671fb440187d518a61e02395c84509761e6a37fc83709761e62370ccab0b4233f236ec3bd07820d4c362c091007d080e36287c90b0a080c3d7820f0dba203437f85a70b4a1f8451787fd08a61a0432a86d51332173c0bb853f096a200a36ec2030f5e1f24107858f0b4216a44058b8f1956201436e846308c21744370880285c70fbc00e82e28dc300143d785850e8e1e4c537880115521af236ec7c90d8a080c3d785a10b1e2e3c2c286dd0bb20be440185ad0fc21684405820f15461a043238655147a05dc2388b7d0f261c3c40042038d8a1f2410187750dc2203437f85a50b4e1ff43f08a2f04260f5c1fc46e18b1e080c3ba85a1171e16b43f086c50f920f5c109872713260be422485d90dbb152440146cd8a4a25d224fc149031d080e10187f90f9216142c785ab0b4216b42d487fd10162e3c65587e1100a084c366849f173a20043fd899b0a0e275c2c88b388d9b0e9440186c789961524111c93f17a9080e5eb8cfb0dfe080c3fc86c70f92169c3f082130b0a088c4c086cc84471e4c25b84bd0446137440046cd8d8a3a8c4be4223874a0fbc3098e01091a04f419042038f92169c3f08213101a1b142c2828d0b06196c4cc8a7702ee02743fc801d09ca0fbc6a1820301aa06d419086130446170a362c6c50ff11b1e04783e515ed1b16362880d0f9233dc4418bb10496161400e86c71016169c3f08a2f04262f5c67d84e507de350c1d282030642184c2ba84830c4614fc2248bfe8d8f1bf4362c7c919ee220c5d886c5096e200c72b8801097224bc40346c58b5a1f842d087c919ee220c5d8824b1016084c2d488050b561ff42c2897f0d1e19a4362822916be01cc3fd8ea305391b160a8816d15f22002358c323064a2fbc002449f89be395a1e3c29311d50cce43585a910f1091e4ae8b630f9103c61928004808f08541608217008e377c67c4067842a20040ab88e51ac9011e6f78826802b09e43ef400b90ce)) (q (ReplayFast.packedGroup 6 0x15761a8855d069503a66308850812b03a4026406b9b7e3594113405180d601443df406b8422068a028c05116821f644388dcd05d6089403985a30b4231a45cf85c303b62fdc29b806b012a0df46228afb015e0914430815f12c92fde175852f0dc605b409f824706a20c545e04095844a076c195853706fa01ac04a8deb103501ae004806b16d22ecc4304b9f85d6089420784370c2620b40e9816902de0d443d18857028212f43c2827112c52d0610981a38b4e1fc2028c87117be01443ec8213034501465ef8871183601443df8211034716b46b8405196820904028834f027212044304051973e0b9c120890d03ce2eec6a18bd11352068c2ec85a90ab62264028806b04512e7e120834903ce08940d18bc096830c6418987d904261fc250ec38306960d2408281d7007d278e2c284bd130515760f48bc086cb131c0278b408523023c1488023173e15741b283590df2367c114455d943a0a441f589e30232157405a4b49811e324a558ce8d10c12a5e107815712fe383a543c20f156129f6189834a94d3049470d4a4d8b1221d2467c8cf11d128d604781469453138c2cb408981120132313c7630c4e28a470285ab14fa0f8c1f38e2294531d8c31383e30b4a16ac64649a588b212c2313c4d10b2d0a661f582990c4d24ce2688dba8ec726943b185ab0b4a24cc0668c8c934b16943b18e05013213446d589438b5630d2498c5a518691d8e4998e051262026426885ab0b66169444487630ff620c42f088328ec7250c3d787c50f5a1dbc3b187aa928728bc4a187f70f1621ec6b087de9287250c51a85e1059a1fec3ba85870f91250e3c487f510161d8c3ee4933813216ac2d288e118b924c6745809882530d441a4811b02511e860058ca48ecf36cc5c640838106013233cc2991c9919ae30087fc84bf19ac3ba825f0edd19ae335826504c21e4a335c7af04d61e3222ec7fb0eea1ebc3b387fc849b117441942379b6e09343d742218f0220e44238bf30f7506ae108863282a7090c12081531451056605781f302a700240c8414d88fa1bb2051c43b047d004e01e8039088634ea005c00b099235ea005c5a10b4a169c2cc859704960f2c00583e307d628fc00988df13ea27740518943145e25ec0a687270ee90536500897b0bda1df40a987e8802716942d0859700160f8c51f83eb07ce0f2c2cc85a7002609e4145814d046e1df20a6cb6f19f21f2c1108dc90eed004e2cb800b07d616942d083e30b32004c13f85a707ce1f2c3f18a01147e1ddc1e5866a8147169c2d087f70f16264c3ef40138b2e002c1f183e70356004c2c480468027169c2d08c3d0f8a21743fb80ad101a29a43d4400b8b2e16642d385a50b42002c1f88291052e0fcc1428a3f008e2804517897b00263642023c5a11041004e50b8a488017002c2d08821002616942cb83cb0b32092c2d385a10356011c46f89f512f628bc50089311266028c0ac84530cf205320acc7cf02a61f9a051c5a11402169c2d287790efe1dec2298158808f002c3bb800b0b4a16642cb83cb0b4e16843f18047065e09fc50080a282a72d24099c30316c9028e4088a8708a619aa023c1ab0b4e002c00987e3102a1ec440789a50ff1004e005859707ee166412585a70b4209e405887d5051628bc43389330eee1d8c3f1400b8b32092c2d385a1001e004c13c828b016628bc00589328027003c2cb83cb0b32092c2d185a70b4a16840d580a3008e2e6c3e2885d10a202b43c587a9002620ca051c00f0b2e0f2c46f89f50265011e51f824b008e09fc4bd8a010c6619ec71e897b0c6625fc32386810daa19ec306806707921c7c3d0876f0ef21dc43b687290efa054c54b80a30606293430a8bb90b9d1e864c987ab0fa22fcc3e640678fae1fbc3d08dc90f05011e023858900cd011e2e28bf71b8a084402386470b1225fa5fbc5ed0fd1019e3d787930fc208440334bc780aa014c2af401382ae004a4d2c589154a377a4d1c79104221e324a2c647134901c6038804c92673a843f048c196722052099ca3f126204cc5fb43b7863a0d32056c7f704221f1200bc0ad002d0d8646087c483d718cc33d8cc2835713542cb89a3079624cc26a8525094612842d285a10b4e363c2cc81ab03d609fc14b833f12f6170c20783b7128a0d8451f8a010f02275c3f2866b0f99268e49984d50a4a128c0e984a107c6184c2e1859903560cfc60b8e009267149426a857f0942165c75483e3182d24c63e2876f0f5e1ed43d687ab08a6375247cc1f303ce15da0f5cea903d6128a456c0531bed1cbe26b88f88adb0e0c0ed85bf0a6a14ea23ac24311da04645f540859c2624cc68f8793015228dc12584750f52176c2f187a70f460bac49882250ada08143098de1064214942b88d4d010a259451482448adb0bac112893113460d240e3813917b60c841ce8de11bca15ec3098bc708b234f223ac9331a3e1e4c51b80a9049638c40c3c3190482061c6a185d917a6153c44c8191027205241a78c4f0e5e15b421a8488830f0c6448681ff0aa2301c0c3834908f611e40818475196222b429a8b69165524ce49987930bce17cc6f949338152381c3cd89330f52176c2f187a717261e8a499ce070f36092c4998e318f4617bc2d087a69267050470c8d4312661e5270cc1ff1d6102a60548e1296d71e84283879c8ddb2dac30940a98f1a) (ReplayFast.packedGroup 6 0x240c72980b70a9228b42ef85e108c2286467240b78b6e02dc516846d0bbe1182236c5b71206394c39184c909fa1ba205bc7230b6e240c72984c912ba11842d6846d17b633ac4ce892119361c8c2db89031ca6132437e8bdb19d622ec65a80b692bb1c8c2db89031ca616ac5d086fd1c0e02c42d68b2519d625ec2368419059a25744ce8c9b049619c2481c5b712061c8c2a485db1459240e481872309fa17c423086e98dd215d22bcc4630af1240e39184cb14d91bf639184fd14da1bf438cc54b13fd1bf63918a6d09961bf422c8b2100091bf66788df3003e326c2db826b16d61c8c26586fd19d6360c38c8e5307ae356c3568b2500f20ecc46586bb12fa12f448187ea9ab716dc6ad47198e461c642368bdb08c1360e3918d830b6e0c7c12185ad145a176c729871904fe323237ec7230b6e32c472986fd04e6367a37ec5b70e4632c47298d830486348c19286fc9be7360c2db8dfd048609f41428df29bfb0c542db86071be7394c6cfc5f319c9360e39184cb1366005c39184cb09fa1164258818d13fe0012678c5b70e461c5c13d8ce5050617cc7294717830a2e8c5028bb30242001422c8716985715dc354855e97b716dc678826b042a11ac61585ab17b62e8266fc21519bd30ae2db8c2a99e31c8c27185f911be33925edc461082633ac16682110e462f6c5368665175e326c3388b24996309e44ce4c2b8bbe28b205bc0b7053602c45edc4610bf23392374c723074a29b22b7c4590dd215ba50cc723132e29b2481c5b704d60b3410885b90ce115e618e8bd28adf116400281ff0aed0e9e1bd83a68a0f11642bc44618a0e2112135c24b04d615bc2308b6b196230ac729825b143233c45ed890311b52f6e62d8cf104d611845b58c2b1ca6096c50c856f196227bc22c84fd17b627fc5364d5b9cde17c4283c507109133c6678846099db0fbc5a14c2b88c215bc1358c2b18b5332e4f7863a99631184135856f18b62dac67582671ca630ae3328a6c964b20ac283882694db33b440c44618ade09ac62d87a708c21f0c1338a6c88c31e9c2b7826b18b6118450c825b14db29b472949038482062c68e446198b6092c135856f14da11845928d230156240c603814118850c5618a831700092c9640f8c5b164a015422c8864964b316c27e89ff10c9118662d824b04d615bc5368e530b0a13f42d58319121a2e844f78241013a118459280570a9e064452d8953109e3214039808f0d4620c433b88cb18552c9644c89030bb23864658847b00fd11862118461000929b6332881e8adf092c62d856f0f4e202c1368e53133a21922b7c24b18b62dac536880104da15bc7294a6d96d6092c62d8507100a09b4729899d10bd09ae5928b6b193609ac6728b2519362dac1388e530496316c4ce8cef164a2dac64d82711ca6316c6658a1914da2312675cdff0f712c966658a190f4e1e241388e5304ca1f0c62d8b251329332e66587a704b21e22665cb6b04b2326e3c185070efd324631b834b069204fc62ac205007d296e6a185d888c3316c2a48a5b17a6216c2d687f50b562e8427e89ff125e11841c48cf519d61334264884f18aa2c644b287a71ca62fbc50c8b97192208443e18ccf19822432648c58513c618cc125867b1b3d2fbe109825b13c5296e62d854909fa356c40f89ff89960e6c2ba48f98a9213045478b7d11f2127a1dbc139076d25a65ba8cb11a85259e26689f68fcb05041e34707840a3a742bf463b88b212b2303c2850e0d02e63f687e3099e02e43e38035118a37f20cbc27f0b3d02e63f68e7f14b622ec6f987e512ce1dcc1e88c9b045e27fc66587390f5a25ec03c825111d219a43398893123a18bc328896903ca02ec05c8bef0c0e065c31d4a5b8fc211b43f8860119221fa24b3ca5b0b2d11b623689010fd911b62368df30fc6332c1f9877307da1fa43f287ed0992360c3f088bb0f5a2a2c3398651118a38144b387c688db37cc3f18ccb07e61dcc1f687e90fca1fb42648d830fc222ec3d68a8b0ce618bc334891d00f20f2c5688b5d0f8e38f4125846d0d55381e1f189009bfb1f846c1cd830fd122ce13c818b048222cc6fbc121015d332e66587e51be71fb43f18a5f87ce297a6e2c14902e1332e1d68dc508d6104466585a50fcd37166e287e89bbf13542cb4d838bf218046c1496792ce2fba52bc3f314ad360e6c187f48b3b0fac2ce4dd5828209f41a74dc58fda00d43f14dbb8bc61fda5e4c1850491246e1038319121a145448d81191791145618c827b0691003610383a509ca1ad42bf85150a4a14b4190851f1a9a04fc1c88a93069a07d40064db7921e149411f8a8f0b8605ac3094bfb85262fea6cfc2431b2302743514d8f92fa1aec47d84bd092d360e00587f08a3b14745ce4d7b81120f1269ec16f06aa34425e1caf7011a1b8c5e1816501050b462c482d098570eb4615498d8b0a2632634cd351bf924a600589288267084c0994a7f94fe21f2075c43711a5025e2c78c68809b03ac026406d80da0132004c009012d03b600480ec815f002405740b5801202d221cc32500910efe046843906ae0efa445c01d111533e62fb881a98c320f442085dd108530f6420844b109d305e558878497ff1f64416883d138710644e14b03827e2c0a5fbcd83106104b6427880b025a1e225cfc81b17fe204a5a0c87b0fea1f743d38dc90f11))) (q (q (ReplayFast.packedGroup 6 0x300e0338ba1153e2a144628ca4974316ac6014a9f974216846568a4d0b2a0ddc0338a8510de2af43ef8a01147e05ec54f87a909fe12ec54387c5117638ec2d38b6f8f160f545b74cad9b8216525d0c53f0b2a29c45d04bcb87ce2fd25d0c37710da30f45428595149a297c427883106d22e843e188bb0c02202a5d0c7dd0b1a08545aa8e251b3a1e22582c5a118c5293658285a1149a318a582c067104129de6fa8598949b165447085950a7e29c4526459d852e1672526c941150a22ec46280068d2b1f7c5008d6a8b2b019c433859517420dde0338a8510ea16842d5883d0022212c60b8c6307aa112c2d680b9118a264c3ec41a39176241a033ca850b8a019c60b8a4d06ee21cc2d28bcb0d2a1f6458280a108a60f2433e865b0b32092c53b81a2960b2a1454ec3cb0b2d1a560338cad0b8a2a144628ca5006a206a1bbc0670b8a2a1454e8e1f19d60ddc61785c718661a5413f8b050b3d1a562e285b7156233bc63085b31cba1a52677c7d91386305a675ca85117630ba672c0890e152a762e28a8508ce30ca033c54100ce3394436406780ce17ac54e40678b4a2f2c2a08cad150a1664462859711c20a5c1e584530b4e019a5e5c83d0a8220ea065c8fb1196032c24b4a85979632b42678a8497972f2c2d08b6a939f305c41e884b0fb237b4321400790361e5440a80070f96273c3d84c9b8f36212442287d10f6e13fc4e7c58d150d045e32189cf16c9027e04f811688eb11d44c2831717d52f2e5e58c9b103133962fa85dd109200444374c9b9796207c64d80111796206c2fa881299372f2c70e8bcb1041309e3ef83e311fa280454387c4983f0f8c47e4bdb8ffa104c4054bcb899e2f2c430407f802209fc18c85d902a6090c02b807e9797133c4328ba1995a219c0088c1e96d7219c59ac4cf10412cae1668b629623123c2c78a33149e219a4f2c54113c9253e269894e946b0c6413e81411baa0d2c0ea8bbb04812616175855d0449241e4738b8e8da708a40b786d3044d239e2db8c5d0022309a456c68d05e21a340b7822b0d1a0eec6b38088806300f429780308ecf27a45b847378dc6170a38ec5b3017119be41e8c1717e61efa2b5c0a11622271a008c0110ad6165c26d88bf102d15ae337856b002223fc3e5866f0ad6004447e87f90ad622bc2d680b9002219bc2cd824b0eee0bec74f466f802215ac47e8597001e133c39b85958b4221922b5c56b102e16842d4856b0b5a22b4008859709c2166c12580b9046e1eec430885f10ca2eb43cf456b8b520044480856b11861684337886d0b2a21a2337c0110ad6230c2cd824b006a240411b866f0b5a02e438e87af100e2eb4405471d8b5a02e44838e4f103515ae2b580350f9515ae2b5866f8022165c26880350f2915ae48385a10b1a16a411b80110b2e240425b856a8b2b17dc402456b98b62a1a12fc139000908de4298035102900462d08da9046e3a2c2d680b900220be41f183f10ad60c6412f87790f9a1e5c10982590e4d097e6d480110ad60c6c18e80050aae08dc14583191d16097c03985950451097e6d4823701620fb4745825f128216a41e583b30cde226c4c2825f079636a42d483ed046e3a2c2d58811076619b436780110ad60c6c18e80050aae0a2c18c80b118b610642de82bf044a165624f84b48ad736a411b80b107da3a2c12f85a907c60fc41e5856b04f222cc38580730ff2250440783b30cde226c67c89848ad700442d68da90ad6165463983270092156425a45958022014c2ca8da9046e3a2c1f883e30e3a174c25a849f044a08a40838d368e3b174c38e456b8ba612b212fcda9046e0fb41f18b5d098609e43b342379b5216b405c801107da0fc41f183cb046e0c641918325000a155c2d0856b04be16ac473881e846f16b46d4801105f20fb41f88a350f9625ec59588e1046e1c9a595c72704b209443c64a3587da0fc43bb40118b5a0fb4008881694131eec41c847790521d7c3c040118022282405c83e307da0fc41e585ab08ee28d472688e70f2a2c966c6876f04b21eaa51ac0b9079616ac51a4b218f1a1e643cb875f0ed929b65368a8180ae014c70d4a6d950212ca23bc011141202e41f183ed07e20f2c2d58477146b092c473c8110f62203c3af877691832c8452d44778b3209042118a34802300442c683e307da0fc46d48e8b0f96265413c88e71166130c16f401187c611dc50480110cee1b2c2d583cb07da16a440c85010bee232c40788110ff2106414e828b041716f403982bf044d00461e583e307e200441f687cb0416077c05c420b8caa23020d3c13906960d3c173820a80232cd44ca827911ce027459583c9034e052422482df0bb22d7400848c1941211dc05c85a907da0fc440c88170eee140446087cb1cee2cd44ca8a358956296a460c8170426314c3fc828b11762d7425b88c094130fb42d0881e8ecf3a2c3b3447787da206c6d4854914b617642648477127d241e01a87b0915b0fb4721456b89a2241a057c4c904fe22b418c8e3f0482054c0c885d9015e15ac5044a2d93fe23142648a19975e205a4ffc7d514be1f2a4e5c28d146925860408d1d01a9257613b86f892432f14184490381060352391c2070dd11bf65c388d28dd30e944e5446d970e2c22230c287040e0c644a4896114b6090409c8bca816f118405b885288c333bc05bc7230b6e) (ReplayFast.packedGroup 6 0x152448b4439887224ca460c83f0be61ff221cca2913ea0ddc52e8575095e23041ce843894bb2b5c27683770b561b2c16684c1016e29742de841d14f62b7c52d4a7b8cba0be4534cd190376071252ec3730c9220fc3cc8d55106d28a61b98211141b306434049f586e608442d48cd110d5269e2bc856e92670dcc48bc21111cf312c34048b789b227da0e2c1c50cba346448b81bd1ba51c8613e83190aa217642a78d0c86ef16ac1b9837709ab20fc2f8883486ef19fc1bb8413089610021bbc3731a5a21321b9c3730d960b341bb85bd116e02da1bbc377002213541b988fb042a22dc39088e707d6104c4258e7311c2211a390c37309aa0ddc00887210c4e19244998a2d14c638141178b6b11621c3c59584130f3124ce1bb8c15042224cc4fa8b6e92670dcc49948b78b520dda1f5c8350bea20f21bbc627116e0fac00a83770b2d189e26a8373116e1b2c1668627134e217400a8843106610642de8511145221d24d3c4d506e61b2c16685b7134d189e26a8373116e1b2c46582cd0b6e189c4d3c01106d216f42d480b68c4f0f2c42184e3969e20ca26ac8b70c4d0fae45b86490b6e0f8c61a83eb0f160f8c428801519f622c42fc815109c620321b9c8b70c4e2e0c45b86cb059a13541b98011141a20d44d385bd0bf213f42fa87fd142220f447c8838934f283445b8b8306e600442c785b7134e0da252ace3314d1283645b8b8306e600442db8a0d06d2104c52e4a0d8c921b2c16685bd09fa28345ae84c30946092c5934a0d89aa08445b74373919616dc00a884306e630cc7028c8c86e70f8c1f883731065135645b8a0d09aa15844738561002209fc5ae8c2289ab1354568827f16ba218226ac0110c9208541528c6b09aa166452a824b163629ec6344b1b8c9222c40a886cb059a16dc2fc8bdb0b7a13f458d4b839706230c2cb84d511cd2e0e10888bf16df30743404a27852a289a5b5c215164a1e3c128876c965705440ab84e30f3524ce3248cde916f08442c48680838b34b43b081c50e7a08762f08769002217e43a641c5838a1d1469687610c9222dc10e88b102a2138c39681570ea222f43a044e38de2138c14a820707d60f9c70648b79a5a1d843ae866f8bea1774127c76900221d3210ec24b008601040148025004e26743aa41c5842207146688760838b232c10a821d038a1d342fa86df0bf219bc394873d0cca1d020e2c043008200a401280270eaa071400887690bba1d742f0873d119613246d588e90e5108761d6864907fe02645ec85e10bbe177439e874d0eba087426480791b561ca20e2c3ad0c92108420c874d0e9234b43b08099043a01cc03c872907e2071445f8750838b0fc432489330e5a1c3c382824b049e1cf439a81c51a0e065a10ec3ad0132010c0208029004a009c1668211043208741258b2b0e520fc445b8e0902ae24cc3964b2b875a02641328b2b0e5a05d439a4b3583fe0504697834f005a2f72596c03d0072111a313c5ab002a189c7524a0d941a0052582c0150f52099c43c4abd8fbe096c3d44ab380e62cb246ac5c311aa02443714a9f99c2335c1214a9b83b2041c01f4a8598ba293652683ed11f92936526828b14ae0f341758985044a2fac0298bc0949b22ec2678cf3002924c65ff8c16924703a445acc35006a31f2403c785100e314c3ec48a598ba03a62d380e8849b187c41240e99536169426d8015017203a412688c5147e30942ca85e90fa21c763cd8dc90ef916563d187851b921f62126ca9b0f4103a626d83f3154e36043d0401581d200542d1892301d32294126800b10f62294410859510a21ea445a880d11e62b4433283cb07ce1f7c6c6878b106603a4107807916aa2acc51f82cd0e3922d6005887b0b2a17e442848a5914a22d40058595191922d64528595194922964108a570f52217445287c502ae20842ca88510f1609941ea893100162ebc43d8833116a1b7c2c080ad041e19a42d987df123a210c13f8d91121124c600a85a31247165461a48a59042219c26788bb1042219c267899510ce16544108e3b114a169468048a5901a214451f85f916de169c43d47a18f423232369c08f0da50d8609c8a1286bb003c55384cf002230e2126c7c50eae219a00ac8a5002a21ec437885d10ea13fc126883306c20f8c2fb880d1646165c25b859b052a309c3d4401590de21d4452885d09fe0934419836106ba1f141f18597096e166c2d3824b002a02e457b807309221a5c328821904360b040ab880d052a1ea21aec361049a20cc1f18923049a20cc1b083e3114a23f421b886717060ef401a835d167922961268833117a208234ac69911490d861268c3510ce20cc59a8360879b0a2c175834906a2046c0e3814486c30d8465242919c760a421b0c5a5118a167447088bb0b2e1f7c3c587a90f8a28fc1e5820f1bc619f432d84b302ee1a52126c3ad0b2a21445b58931049a30d465288c50fbe219c47088bb0b321f141258297041e0d841e6885c926324c42cac5951041005605c8213002a02b22cac03510cd0dde268886680cf0ddc00880670b2a00d4410437786ee2a7c2db859511c2241a1bbca9f149a16545428b0506ee2af43ff879b0b5616b445d88c5106a02e452f8a7f15321edc59288250ebe1df21bbc3770bea2a7a582ca9f0bee0dda54fc067150a2e8454f8c03118a2c12358c6b117a1)) (q (ReplayFast.packedGroup 6 0x16c396824f11c21cf2127c1870ec2093c2fc8738830f061c39b455987ba01e430d418793ea15643b4863f030e1d3231fc05b0e5a18fc2acc5590e8118fe3b483b70e8118f61ce80048c1f10d458e45d587ca2f0a1dbc4e5074a27146a186b50e46081c2a7800502720edc0168488830f17c40c3454d840e15322e8c16d0449159600e82930282266c5188123024211b41008d4a8ab3016c39685e50bce176c2f1874d0e7a1d943ae800d8e460034295823e8a9b0a4c455454184f60ca225dc3a31c320c746a1800509120e0c68944b58a5e37820d0c4d9121d067e309813f064237820c0c3190302296a0c3c5a10ec902fe0478b5f02d22efa030c6ed1685017e1758c4c80bb09cc0c387211a860504603405b8082010c013802500521d5401380290086009402085d10eb2065402f8061096a05442a68e0900ba1d8425e805b0eba13fc448869711f6183c35281a10aca096c13682710a8217ec39a873d0e521da451a874c80b7009c0148041008600942a68e0900ba1d8425e84b502a2016c39882670d222bf202dc05b0eca009c0148041008600942a68e0900ba1d8425e84b502a2245c39e82eb017e068431e864111f61afc2498a2909fa0f4c2e1874d172610dc07e40bf922e1cf4138872917261d342d085e50ed1016e01380290082010c012854d1c1201743b084bd096a05442e8875900be016c57c86970c1e06840cf824b04b609b40bb87350e7a090418c865c80bb174401380290082010c012854d1c1212d40a8805b00ba175431f84bb0eba1d04007874d0d4e18ac4808a9914be0f2c3948745017e01e42ac46a79196002c3b28a9914be1ca43a286df0ab31564398463f804e00a4021802500821d6402f8061034218f431f88fb0d4e2be43b2800b0eba019c27f85648bab175412585988e731d94005875c8a9b15343a0456b886e14945f0454d832a12d439c856b098a12cc22284590a9a05242a48769093e1d843a885e70e921cf43b28139062e23b4473cd7902e11d462f2874c8ad7003c0058a710e9a15ac3b24739898a06543ae87370ec229c425981f31796127c49188c500221cf4300874c8e6f1d742f785e311e21d922b5c5490bbe1da225ac0270052010c01280410ba21d6425a87310ad61d8439c876511ce1cdc3a848e784ce055c25e86bd120a068239bc56b0ec21ce439b47498bb624bc3b44739896a1cc42b587610e721d7413380270052010c012804115c638240ab84bd03421a46348863c8e73178c478456b804e00a40218025008217443ac87390eca002c3ae856b09fa13fc57687508ad7174439c87650016019c3ae84b50e62239c2b5874d006a1d022b5c7390eca002c3ae85a50e92180439e844b0ad5239e01380290086009402085d10eb2017c03084b7098615944738e088ad7016c02e85990b2e2314125829707961cd42b587288e7312d4398821d0e721cf2473cb3f160d1ce6337875d0992239c3a685df0ed22f642d688c50e721cd44ce81c5052e19dc321872891cf003c3a044b5896a1d842ac875d0cde1d94473873d049f17ac300824e91cf0bac68445598016132405888bb0eca1d342fc873c896b009c0148043004a010425a893300e615643b288f51c1212f448b85db0bde17c439e87690eba1d3447b87290512239c31b822491ef09c450688f712f9239e4738740941b016c02e8271017d23d62ac87378eca176c2f787690eba1b062a48a6e8ab324cc03984b500b6017450689170e7a0bac11282890e5202fc31588f511961b0451487510ab202444568736945312f44be4a0d849609b411282eb0e79124625e84909267245c39e893317161d92499c9170e7a24cc3948271096a009c0148043004a01042ed85ef0be21da43ae874d0af211642d68739045231d4667827300ea1cd4260821313c63822499c93313eb1cf448bc5f3122e1d92499c2890451239e0a083ef073e37ac2458b351a8512d625a88e70eca08ac175873d122f179c478c5a10ed1239e1e5858f0bde17cc2f8875d0e7a1d34114822b18ea0a241738341163a2e1c07e45d18b461d942e88a8d0eba17bc3378760914f17a400a465d8bb61da22e8c5d10ec2175626787408ba317443ae84cb0e8117462f185a90ed115661d98744896b0f5c1e78745011e1ca223cc2891a5d10e6100803e82f700fc5c388f0802b00540bd8820883b14d42948cc486e71c8c016832587c22d0a0fcc0cf01a60fbc01141e7828234bc0e4c39d0d5215f4453802d15b507161b981c5185229120e2c3250b6e0dcc5c78373064a34b44388377059a0a940e28439049616ac36585b7042a140443185bd081e220c0e4878702822c241f28d430baa0f041a7834b011a07e417b41c98496094413287db071a1e920e2c649059a084410c807311620dcc1928d2d10e216ac41f83770cba1b2c10a89f50a02218c2de840f083a220c1e083c507ca0f842ac81e700ae296c17c8d19039207120f3cd6914b6176456f84b5197211e40f38ccc8ab315642e88557000a04e42448379075110e62d4886a866738646a1432588720844668821106e60ddc36582cd09fa16f447385ab107e1074431833300a6296c1928a0c866716ac1b9883f06ee1974199805714b616a417c8a6910d50cce1b980050e8e1e9425685c506e623ec25b84c110b2349419948e78a92239a21cc3730872) (ReplayFast.packedGroup 6 0x16c019801107d5016e0198011106a002c420874904c21ed4066879906c21dec13282610f6a002c420805b00661714066879901d220dc2d489eb10760cc6387864d1a49098641c800b108200cc008883509920cc202dc033002220d406680e90b1e12dc37f805b108209843da833191761d22130c0e9019a1bfc41e80330f3220dc40884b7107237743bd899d04962ebc008858f00b60da44118841106a055c19888d10b5a23144d74033806620f43358753106900ce3358835002a15842f58c610ffa00cc13088fc8067168c41d86f1006602e4066879901d220dc3da821101dd1bc62c4801486c3199440840b18af60e741d18361000900ce2d885a70cd620d437887b501621ff4019881081631bc43da866b106a005441c80b10bd620f2378c83b0cd620d4378883d0ea7003c40846f181d220dc00a80cd0f321aae583868f0d322792335c0150b1e19ac2f4805a8cd721042f6c5df0029033606680150d5620d433585ed0ff903362d080cc8d5724cc41c466b852a393441c426187da2042066c66b04c20da40088c6110721344335826106d2004400a8841104603a465a80cd0f6a1dec35583ed11120c243e78b590ff91aae335826106d2004400a88410de2273a130c261104619ae722881084c309843bd8d9d1021098613087b51be22042130c3d104c10cc63fe85e1138a0052130c81109ce237c3fe88e90cd219cc449862f0ca209844f887ce84c3098403c86ab0ea60cc45b140e9907219ac00a80e90ffa17b44998834939f17843fe466b81d21ff4335800b1082271600885f9106919ae41e8011106a19ac074c81101d2284445e8ab709b61dec45d88c50f6a1f3c5b585a1041e208c008884106d219c416689638b5a02e2074c839142224cc4b1800b102222f40744963994e2102499c03510210d7e02b805306bd18fe52987c0812f319c04b8ca2816b02d46cb800b10c10e861d0863e8d4f1304546403180760d64018809381260f1231fc5250e96130411f856b0d4d11d63bd844b0ef90f3608c8242835b002c13c805f079a06b423a444189be1104371863e925f1df4490c775122f180460b491598ba0044631490586b208fa357c7bf0d5e273a47bc43f0a560d4c69544658642170c346820502510a3e175804f0b8610fc359422982da232414786d1077208a2191c465189d03c619180f091eb00b41e248f1812231d2455c4d715952246046810c8ec3019c3b0488f87ae1e023ebc3d70efd1da643587bd04a61f5a3b2c5a718851d8656a886a8ebb0c642ec4759909a30b422585ab107d1d56080808d053e35423a8ca410f4a35b43ed474d82ce2cc23a4c5f90ff91d1645e892280670a2c5e2803315091d063d185dd0f4d1cf63d385df0f350b0e6248014804b009416142d1804a0b4216ac02505a9029601280a48e7300945dc4735804a29aa398c025111d1cb60128a1a808b0094022402b804a00aa302c0250c09185601286148dbb394440a46c5979a218a2ffc2451bee09021b3cb870d8a2e220efcb8707c21b720c4c4531b91034e3e887c90c0217e43ec800b0fb902d642385ff10c501860c487f28027004c2d08060810b020411340618026021439882890b0a0d9c03081410e5a02d40ef8d70816b0b5c53e4061919601842d580a70512163c1b48c1b016a1cd473784bd19b2034c03982290e16052430840d38b1e21f406985f11ce11cd62c78738816b02d43d34367810a004c03080a70512163c35d83670e6a1ce660d84d70cdd1cd614480a7010a004c03086bb06ce1cb439a897d096e35bc6df8b8c86cf0d9c39687250e6b354c2f78af28e4b163c4be87250f4628a442b43678b1e21f4737897d1452237405ac5f10f3501861f4808f188a18dc1a983c28027018400985a50e69004e03087310b1e02d41b3887d0e72310c05387a90026169c68887f70e5e2fbc42e47398b1e21f40538735002617943cd85a71a221fa43978bef10891cd62c78c4286cf0a242c7808f1d7902d604b806180c2163c05a8bde81a7258c41840b580c21cd41cf83ef0282302c1b3828900c21cd41cf8deb086a05041f7848b081e021405384b70996135c39c807301a6048c05a8d868e6b0fbc31b8c450e6a050439e8b43165a344239ec58f17bd1cd62c787351a52325239cc96310511cd6144858f08b6117c0028c9907de05041d28b3516851cc614487350fba1cc46bb473580c21ce43e8406187de0182042c08504b61cd43e88d770e73179439bc5a10fbd1cd6042825b07de01843ee82890e611cb60a0872c8e6305042ed85ef0fbe1f64396c3331a510d461a881d71aa11ca60928468810b029c04240618282029c144806113091b7e0a08cec86e70e9435a845902720dcc35fca9309151a9e6e385c3040a1a32352c207099a36da348c2050c2519be39784dd1a21197602e8a348c830a1c2e884d902da0ba40fb463f959605ac346461782820f9469483a5064a350c4b48b8706363a72127c4cb127d08764bf8914830f13944fb405b907a002c41f4043826a2d2c49640418bba24c2014c7ff1c0a212a013c617004b009c01280290082010c3aa81870ec2016c39684d1137618fc1278765043a19bc39e875d14222482127c24f030e1d8402d872d001623843ae85eb0e7918fe12785c500b61cb40c3876109a2237c3d0424f8ed2061c3b080110e9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23246ce861e86ef0da42db894286d3211c40984e1153a0da460a885086d3322c1bb805b0052204c27086651176227c14e8669123a0da21bbc3ad0052204c2db85ab0b6602cc05c87b70c4e19dc6468665184a0da627086650efa271c46287d086bb1c04409424d89b6231445d8029049a1f4214bc5b7118a241a11bc453149100ce00880af00660d7400a800b065e3842019c0af0b4e02bc1ae80b90ff20ddc11b8815002228042d280330016168c033801506f6114c3e583030b9e1b5c00880150b4a00cc2298297123e330c1e58cff105210dc1b4890507790dee50884c308ce29b211bc0af06ba1fe41bb88c514f208da1bbc0110b4a00cc2d180b906ee22ec1c48d6306f50e2645d88fd0516123c14b800b00be32042748985116611f45b48de086f7004450084b70016019c00a80b908a60dea1bbc48f0b46002c1bb846707c62c8c25b859b052a001a1bdc48f167229241818dfa86ef02e440782970eee002c2d1881b0f62206410883770f2a2554077437791c2205a1b4c467086e0f8c2e1849b07790a5e008800b07e222bc6bf8ab116da166c500829706f60ddc1b487c90f261ebc10780ef0b4620121b4c00b06d22ac21bdc3f10b360a5c008800b1562005445f8c3686ef0fc42cd82970022002c55880150bd620021aec0af001600d41f6859b06ba0a5c558880306d300442f5801486bb02bc1f680fb11860d7207dc3ed0b2e139c26d8011006a002c62c80fb11fa168c3ea88530f3e21843dd8ce910bd03ee008803518b2169401980150016169c2d18a2f00ce114c39985ce815f207c1b4800f06f602bc1b4837710ca02cc3e1881f09c220c407d885b10f619943c4800f109e30fc1c487a7071623143ee438b87a2372416a43899c0a0da21c3c7390c290dde1b48baf103d0da60578c3510ca00d440f428387ce2d6a07dc81f06d203ec1f68dde81f721941b487570f8622f441882830fba02bc4278c3f1c520ddc1bd86650f122d0407d8b5486f702bc647437786d202bc7028c8e86d302bc45a4283917a1dac14180af10ca0da4452800f19190da613f8ad113421c2449141ed91e6289c3a2412d83da3a1a057cabb015e1e9c4dd87c3103e39144188011109e16ac1b48d9d0f122a2c339862f07b601e42cc89f104960a546a740af90ca2aec09687dd132a065440f80110b56297c1b486071aae232c34488c5002216ac40f8c3d14be38a41b480af109d04b60ca881f10ca2a6440f80110b5630f452f8e2910620da455d884f00b61e243218b55123e1f0c34588bb015f245409683930d8d01fe03f85a906320044057436d961a0d2a1b0c78510961f643df864306ee19da146c5271b79098601f86370212089a0dbc6450e6106a6227844b002a16ac02d41598b5a28fa014c1a9005236942db8c8d182a241a014c1a9065e056461880150bbe00a42db81a902b228fc61a80150bbe06dc45d8c51108e172c39e826114be19942d98dc30efa02e469a82651b3219c42c388c51a0909860d48159043b338c00a41b78352056400a85df0b6e2b0c61a4159835216ac02d844b102606a42d5805b089611240db815911c21e6c5e985ad017216dc52f84cf1c4e2fdc61288bb118a11d43db8b250ebd05660d485ab00b6112c42340af94ca09fc46289f1015e0904121855b02b106de0d485ab00b6112c42381a906360c7400285ab00b6112c2ab8ae5102506a62db87591722310c2f88cd91ba2204a0a3c31d1a95042e04681a88193042c02185a1086e0f2c2c785a30b860ef41c0814701920cac0808b428193163c02185a1086e170c1e583bd0702051c2d28321007e32840eb80c917d2178c0aec3d70f1503266f58b0901920e243944147886e0f2c5eb808d064232840a08b011611042e02184370216170c371808d196e334a085c0430b4210dc1e583bd06ae0d6411f80d58ff2179c41040438086163c06a8c1a8087042c1e980431a6a169c2c781b68087010c2c7810b0e260f4c442887d0796051c0ae83c2843712f40ab821c828f163c08587130086099c1e9871510fa2214039808d1cce21140ab821b028e191a0e7c5a9188506de2d68c4282bb0d5c4228157097a125c34781478b0a25fa021c3cb0b1e21f41e9879b00861c540a3888502ba0d4c0dac03f011a0f020aec3d3110a163c43e879b0e2a057459741a9852606a20a3c3d30f36051c64283cb110a163c38a815d108e306c00e8e6b018a32a20aec1b70f35051e2c780430dc234ec06ac5a1012d010e2c7871500860a4c37040438b1e1c54442801d07a621f41e581b5008600fc1a9837b036e0dc2021c147079622142c7887d0e2a042c38983d304c2211c4258201003a16142698bf5129e060c45c80e906da21143e881cf02ba076c0bb83bb041e094c02180d5000a027411a836f0caa0e1c1c588fb09f6263a130c1470b1e1c54442801d079613945f88e6b0189051e2c78715110a00741e5887d036a051c1dd83d306da06de2698846836b0234082867482170f4c2c7871510fa22141e5810b0f36007414680a7036a34fa085c58f10fa1c5444281950216163c38a888500261b820dacad91395042e1e58a2b16761b4c04786f919261c2c1e1810b02c60d4c01f417d8156222a066c01d0502033401f80e902fa347448140e9836a074c0db40cd86a60e541b8405b8066016c2d0884080b7) (ReplayFast.packedGroup 6 0x89a27dc287128d13a60b084c71665139e103834911b227dc08d8458892f17bc3ee44758e6e1f72237c46f0fb211d43ee80330fa217a439b44758bba17d43ef80110fa111be00587dd008227fc3e6435f8a922df40f8818f06be2f4a230c535163111760b38084889f06f401344178a922b5a1fbc52515c613040b78d7c87e716f460085ab11050fae68f8e9281870e741d18d330c6e236408d813f0092030a13bc14104ee0b5c186834a83db07b4019438383fe15a452d4377876e205a02ec46100b90cee00888630b0a0c4c18d831d06320ddc3f68d43000a1f540a0833d0a9e0e7410987810afa097425b833b09060f2c4c1433b86ee04fc18d831d000a0e7419e8d1306422194008853510a6153c2df83190faa218c0a0878104ba0cec19b856d0a3e08943dd83eb0f3e1ad440b437786261fb418c87d504260c6c18e8005073a350c17c801110c61224245838306ee0f943c0825d0e4d0e0e18d831d000a0cd40168d1286ef0c6c18e80050a9e0e746a184890712219424583cb06261fb418c801110c616ac1bb879f11b2081c69887bb197a28221bbc5ab06360c74002839d1a8612242a7838909160c643ea83130022218c1f9838304b60f2c3f6821305f22194223837702121eec113828906721bbc2be865b096e1b0c4be43f38022218c18c87d504b620a418d831d000a0e746a1848b079612242a783130fda16ac41c857b0aea311c19a84b7029a25f443286bb06ee232c3dd829d00e6089a1f8c7230fca0fea1bbc3cb042a0ddc50443ed840a284a1bac3a507c210dc24680eb0b4634ec09f803f06ea23da1f5c1570a32217c35e85ad0d2e1fb432888b082d7135c1ab83e1074a0f4c1b8816b003d0f6e2f1886687871b8c04683c287a70f845c38ac887a3033473280048777105c20043958526281a1c9c27307460e7418a8c9087170e945a183899b9e184a1bbc3ef102d0d761038d30836b050421b83e50c1e34ec0da4309900607b600885e10029034e414804181a6004400a80410bc21fe41bb80d3002200542ee8041075a07b43b1835d06121efc498817510c107b60f680d3002200542ee80410f620a2c1c9881a86f70b7c69141ed81a60dec1f881ed06ee02dc00880150bba01041d6881b0b120e2c20c805b013216cc264899d017223141258627071219543bf81330fa50e2e0698041002200542ee881b0716083c1ca87ca8717034c008837b002a0f2c1c5439584fe0e4e4ce8816871716244eb4389842225fc3478acd0f290dee020881701a6004400a80410bba240440d437781a6004400a85e100821fe40698011002a01041d6837b0132016c1bb8ddf0bae2b441e583f108a6330c33b88cb1c720a721bdc041032e034a1bbc0d3002231fa0f6c0d30022005402085dd03da206a1aec0d3002200542ee804113ba206a17ac03d05e90a6e084848c850b04dc05580d683db38ac40b41a386061c9a0cbc4c3118a0dea020c0d3001e034c0088015185e16dc069801107da068c02080b9002a2f1414285dd0e82305c1d686270caa034c1f68011002a099409983d10ebe1f6402d8197099e0262020c0d307da004400a83ad0b6e16cc00781a303da0a14020829787da230a142c0350f7507b60698011001e30bc00a41a391de2a12069c1a301a6379c0f641a3852e16b40d1829b0052138445d83ad1bba309414281ed017217e43e4830b93261dd214dc0d3102d068e0f685f50536068c55880d3102e1994401429b8bf207b20d1c0d30f76068c1d68c25050a034c01482970b56016c0f68b0f17e5068e3c080d381a60a6c0d1835d075a30940148285052e16ac02d85b7061633744ce85ad049602e44bd8b2106ee1dc43bf876f0b1a2b1a1bbc75f13261eaa069c35d075a034c45d88fd099e0fda069c35d075a30940148285052e034c6eb85ad132602e214dc4c3053622ec2db8757120d0da60b38b8c853700a41ae8285052e07b41d685b7053623ac2fa8dd119b90a6e0d1835d075a00a414281ed0b6e0a6c4ce8368834713442db8377196a068a1bbc35d00520a140f6842111c217e460243698bea33721aeca9906ba0a5c1d6830b15621524264867914ee1764719835f16e10d76142829703da2a6433c83690b5a1524264899918e61d9a185c5f503d90a16185835d050a07b44ce83698bea2ac21aec30b052e07b41d6835d184a16ac2db85f9122a32c44ce824b0b5a11721aec27f11862eac1fb430b8616369c14b830b03da0eb41fb8da300ff27c403f430b861616dc461890686170a5c2d680b911fe16ac1d6881709c2167c1258285184a2822179c5b7120d0a5e2f681ec849b174436883550c6d07b61d6881306d20bcc1bb824d002a248c6d7877d113e0a5c3e885e10ffe07b41e58029137e2474218424d86d20bcc2db824d06ba2452126c5ab075a0c2c17983691096204c126838a86ef204c17984db075a36c414b87d106ee16ac185838886ef0bcc40983690b6e11bc542429790260bcc26d8369052d0bce4098897108e0da442588450a22204c1d6837706160bcc1f9877d07261edc474866d0d9e16f4166896318610e4e1d683770616204c17983f3071226543e8438980520da42db81a30c3d0bce1b485b7186a0da442582f30bee065c3ff42f3875a0ddc185836910961f4417983890e56326c47e838b8bee1ffa1c4c0291026)) (q (ReplayFast.packedGroup 6 0x20e42a484b482c7016c41f81630f6a2044391879904ce0e9411d8d3b0b8637ac15f82dd05de1dec1ba87e7104608441ee8aeb0c921aec4be8a29096e06bc41b423b90220e943098205097615fa0d0c1250659067e30e8be0821f081c0d0406980d220e40cf883d05c2130411e857480d3043c0cf883d04760b84034884100b620fc29a813f069a0e0c25a42e1906e2044187819f107a058c3da83a50d6a1e640ab82e10d761474189c4fd12ad0b8611d806910820d5c0cf883d021e016c41f8a290bb6210c52d81ff07ae0b841a6430f833e20f402d883f097a0c4a11dc19f107a08f4034884106ae067c41e810f00b620fc0b187b5047613f4016830f106e14d409f82db091a1f9c1e581c50d76176c4be8843096e0e0c2be430f833e20f4187831386be1e62187c06910820d5c02d883f02c61ed425e815712ae1aec4be83cb07ae1234170c1410ef508ee0cf883d00d22104087805b107e15ec0ff8a5b096901a60cf883d00d220dc29282e116c101a6087819f107a091c034830f047611ec2b8834c861f01a40cf883d021e016c41f81630f6a0e242e184fd064204fc1a5834d091a092c10383cb0f320a8e51484bd092901a60cf883d00b620fc0b187b5057e0b7411f87e708760e8c29585750af612dc10383430f3212341338157079601a44be4247848e08fc21d83a30a5612241a1857a848f07a411d83210ae2288211dc3a316c22f842b98d0a83d30e242e18d4d0641067e151884100b620fc2f18b9a829b08fc1238349027e10e2087c05b107e058c3da814d0476094c133826910821f3c3cc877b062a043c2e9819e821f10dc21e861308760bb4087419f9bd620420a6c05b107e07a4421842f03d2210c0a6830f033e20f42bd857d0a4a14ac1908837047e04fc2b6855b0f31067e0f4819f10850c3e0f48843033e08f441e422d861e08b20f4c14d05f20c64189831d0636350c3f380050b421f3c02d883f02c61ed44208d2d0caa1aec4c585d3066a15f425b897d07962dd438f414d83d205342cf831d000a174e1cc88108b3f210c0a6805b107e161c2b9857116c210ba0a6c05b107e053441e859f0ba317bc420459f9736161e0cf883c866b0a8c41e414d867a0cd40f4805b107e081c3cc814d1a86210c2b68837085e0e2429285c28adb016c41f81630f6a055c25e85db10820e242e1848d09fa0f2c4dc8a28885f176c420414d840e1e6419e833900b620fc0b187b5091612241e5814d108212d402d883f0eba0c4c3e787e7038a195435d856d145205dc41c8b7d106d058e41c805b107e058c2ed8843085e20f46e888108adb016c41f858505f20c4c51e87e68aa30e741d180050c6e154418d81ff198d156e26688388aab1cbc09883171921154e1038287069114762ba84bb899620e225ac5db10850936143824c885f0a8c0b1c8411736058c0cfc05b0bc620fa0b1c84102c6017c3e784b5106e016c41f82eb107a2e4c5c58225050e1e640cf80c901f9067e2d387e700b62fbc41f4163908212d4175805b107e2e6c0cf85c3162e184c0e9816902c6178c41e8b9309761f3c139839305be373c2bf8245095601620cfcb9b00b620fc21781db096a2e4c0cf84bb16d225943e782730bfd12ee0a884b5106e0bac02d883f1726169c5cd877b0fce09740cf87990976146e4498132897712f434786b91452124c27e8de501f9067e17588d902d2067a25ac05b107e2e6c25a816f0c263784292842e896b016c41f883915c610be2f1883c87a300fc30984b4878b0e7c6f543ab82820f94307863718890d5e1ab823b0496016c41f85ef0bb6230441e884300ba1f3c12e825b0ef61e640a087e5040e236425d863686bf1ad4408435780b6135211dc23b0f6904d61f4810b026a05f400e80cd075505f61f484e507a104d609a817c8477016c26a805b107e09a43bd82530f9e099c3cc82630ffa050402d883f0bde176c604883d0476210a1a2c2071a5d0c7e48e873e85c3135c40842a380b617bc41f423d874a204211dcd430e4105fe3e2808710661e2c03c801510f20f743ef820f16ee317c262875b0142194c11a416182fe05842748339036507c62e98aee810f131448980870a361c6c1f38bf91886021c2a98aee834b07c415e40878126131448983571c1606945ca89f31752021c262871b06ae382c0d283e717f206bc60d41a5812613141ab84a7122629bc2fe8567034904c622c8aee8127131438d83e717f20d5c25389130126149409881490c22310a098c131098a244c04985250e360f9c5fc835f188504c604986c1098a244c04985130a6a14941ab8e0b0ab604c45448091085e0f142da80ff03e20b8411d831f08b22df20f8ce2f038504c62628913012614d438d83e907ce0d5c25381670316252c1518b7d1746001418a81310ad20d1447a834c812713141ab8e0b1226024c371868d078a021c2d089b3098a1c6c1f3891301261b8c1ab8e0b0d1a0f1429784a71942024454d87548127131438d83e9003e0f9c1ab8e0b094e244c04981670ada147404883c5005a041407f822700e2155411e81f117760d34150456d898a0d5c25381671c16244c5ca8d7a8127131438d83e9003e0d5c70584a7122637145448555172a19640494555898a2fe41ab8913096215546ec836a8ab7131425983571c1613142538913030a062c6e2808911ea) (ReplayFast.packedGroup 6 0x2ec43ed82551011026600387db0fe6264c3c34093800e207203fc0070b56016c3ac887714761002033c00710c501061cf836a806b001c6554033800e296c60d401b803a139414085ab074a0fbc6a182850916120c1b8810506fe05f4223401585d622b446a401186da0d3a007c1290b85002e3df833110d1001e00380b5101e01040198813015e002c40d88a7016a001c40780410611001e007800708de299400d827f0b32133c03f4007816a003c00384e10022168400a80ae800f376c003401580822fda003c01b117600441848c25000e02e402080290ef21ecc04989c6801f02d400784db154e0054491800b06e90056508801a801f02d400789f10036231401a89fd01f6026400a801b09c2034c2db8a57006628fc08b814505da0bbc5dd817505f206b42d18067149106b600380b9042234d42f487be82eb006c13f82430872151a0a2c5b70066006c13f81750b46170c1a8832b028a0c5c1e6417582522eec01e8db8822f309404c805b003609fc122809d022e1d0c04c86771196088208bc00701722ae43d940fb803627c452684e1118900d600d827f1755003e05a801501f600d40578041022e003c2ee882c822f02d41af403588de005405a801b000e02e400585a5006a295c4708a7f147e16542f4871c81f7006c08b80d314ae03ec00a8007017211bc1098a010d0219dc61d8a74822f006c005899706e902d600d8007017202d408b8813002200cc5918a63183e0f8c00a846f0b361ddc4bd87b10606092c0e2865516c9045e52f81170022211a08bcbaf108e31fc01940b5803602d408b83e71185045e00d80b504fe11ac08b8a6314e623140d68817000e02e43d882110036002c40d858f11c22d743ca881501de16240cb4117803602d413f80af102e26742fa881a816b006c531846f000e02e42c780b507ce05d42d2859b14be092c08b81a98606065a08bc05b08de001c05c8213022e1e020bac3e700362ebc00380b908d602bc0ba85ab00b623f42fa836082eb11ac61a40b588de05d42c68007017206a42c78795016a1ddc05081b700b61a8c6e4867705c219fc2d08991015d06de2d585a51042177c05741758036381414a82831036229c00d8e05052a0a0c0ba881a832f16841704093838a19da00dc1ed000e02e42d582790036024c0db86af052e05d62fa83088127024c13c81b7032d024e0ba81b70516024c02d428b851609e414b81b7052210446104291851606dc13c8c210c0e06dc1488279052e06a44978c7715150a4613c801b036e3652145c28b10060a2c13c88610c020a5a145ca5f02eb05d413cc00b015e01040db8dad00160a2a114c5ab00b502d61ea87768037006c401829706ae006c0db80b480370a5c00d8229015e01046384229836e002c5cf800b036e001c00d8297045224bc61280b90352133c4ca899308dd08a60058e3b02eb06dc5cf40938b561e8200dc01b14ce0a64148401b852e006c1ea8775085e245a00dc093045205d413c801a8453001c14b81a908de02e4114842f061508a6237829703520b0c4e3892081270a5c0d482290eae024c233846f192e0b0e14b80070172163c33e865b100e17a416182e088cf130c4ca442f80160d5e2fc80ae861316840574297836e1e8414b82c38b42245214bc1b7001602bc020882505170a2c5d78c15102d0a2e0db8c8c83db06dc3d041bf81be0ada0dbc0330b6e01040f689150ff6381c401401b91663392003c01b0b4e02bc0208007143220a200dc5a7015e006c2d68c32816723342e7401b800e00cc18480410166006c14a8afe8167001c01981b70166119c25b8297183a16c4237879f037e02dc5438852837f001c72080b3816600ca0dbc1bf000e06dc3dd80330082001c60f8828837f06fc00580af000e16b416141b7836e001c401421d82963a0a0dfc5a70b5a30d20dbc32f03da16b43d04197816a24520acc1b7037d02ce0208829000f16b40cb85a7015e30cc00580af000e02cc2d68087032e0872003c197051602cc14b846f000e002c26480af0b5a00542c587a118a2177c2ce89010b660564107877d07962aaa003c47b0166297c4a085b105160a5c00341978166381c2d38357010e065c48a43578b6202cc703828b08f60a5c1ab84b7099e001a1abc46701650a2e14580b3183e169c217428b8b4e02bc1ab85ad051612521abc5a706ad11ee47080b30b4e13442cb83e306af16b464640b3816601041ab40b3816611ec05780330016308223dc0b30ff6163c2f082e1002236b2059c01b0b660a5c237858d101e02cc3d9820f08f6003c3328a4b184a2854556447b901e00d42d38bf68167169c2d680b315090a5e2d6829706ad10e608c8144852f11ec14b822f145a10e46194495933a30ca23dc015191610e614b8b230b6e0c24217ce0712290a5e2d680150b4e02bc02083750bc21fec14b880e86eb02bc1afc0411b85034e06980ae86af169c057433581721fca170c01510f101a6122897900b1016e034805b05c201a441a805b107e17945cd430f84e60902170c4d5108101a602d883f00d21ff42f985e710821684421423d874a1b1a0d7c3a509ae15f2034c1af00d220f402d883f173617420d7c0690b0d058e13e8a9e80d301a40b181af0477159c2b4852b064208fc21e813f069a12240fa8125072200120b1c163035f2104034805b107e))) (q (q (ReplayFast.packedGroup 6 0xfd403181118b4e0cd203dc1ed06da275a031c48b09fa0a2c284850b091e0fd41cc8501054e018c150807b035a0eb417081ed06da18cc33d83c9013a044417c82ff11b60a42088c6230d060a5452485a50822009a03dc3ad05c2142c284829505620b2c2a181ed06da188c0d5865f0c1a19ec03d83c90c0a1cd4398811105750b2e158836d0573188c34e84f685630eb4170850b0a120a54158836d03da06ac306807b0e690ac6277859d05c10a8650082950c461a0c52385a4825709940be406380ce123c17084cf054a018410881ad075a0a541758c8904e6017c2e1812b05421694207810912be03b433b803d12ca018c12242a78a02123c1cc83f5051613f40db84cf0b4e0cd415885c30d1a08141538061042206b46228273001d0a9e2478399099e06dc1fa84fd0516140403382b10b861a34102840f0b4e0cd42d282a105c2142c2848295054e06b4622800f049609cc500827f060602cc181853f082a195449342a7891e0e641fa84cf09fa0a2c28080670562170c20781b70b4e0cd42d282a105c2142c28482b90596185415384ef004e1ce439a868701be198c15d42a78b4e0cd42e1840f0b4a0a841708405054e1672202c28b09ee1a8420042b989fa170c3468205087e103c2d383350b4a0a84170850b0a120ae4202829702ae184410b89b10c8d1846125834905f216761b68a48880b0b845f189291402292215cc4ef004e350415c42b18b4e0cd42d282a105c2142c2848295057e0bac0d68211056213bc15c86610d0a101215cc2b90566037439a44058a86142c284840485630b841b68211149206ac31186850d3a13dc158840886eb06b41ba82ed15ae0a5a2ccc2b3057600942cc44158cfe11342a18405804e10542ce40278a86101406f80dd004d167620486050b33037c39841bf89de06fc39c4501891e16841fa43bf8e32024a1ccc28b04f213fc0ba433d8516140413c431d86361ebc0d685f3063900be2c2802e82d705ac1df8e6682d705ac1e9852911550c6e18d87b7035a17c418ec5a10f850c6e2ce831b06321ec43dd86110af2120212fc27b040e252412f834e86370c6c2ce87b10f760e941278d4317a50c6e0d68b7307322ddc30b831b0f7616642ab8aef0f610c6e25b831b1a862dcc18e85a90a9e0e742be8575067a0814244851f0f6204c43dd43998636350c5b987b107320fbc5ba46178c2e1aec31385ad12f5185e0d6897d035a18bc3df83d7079e1dbc3d986170f6118be2b0859d8b421672313ccd10359187e1af827f19920cd22dac1b703da296414a427584ea1c5a273c2e30ee904ae26684e6813f04ac04f4469898a19ba1ffc3ff08d1111e1ff85b488870ffc22340ed87fe110a04ac3ff01d9016e04a805a886710cc02d40e581ca016a22fc45f00b5116e22d805a885b10b402d442b8856016a214c42900b5109e213805a8b4b169402d45b38b66016a2d7c5af00b5139e14384e68acb0fa42b241a780a6069a00cc4d30031115602b89e8819b0fa4066409f88aa027a30ec4cb1995181e01d8b028c03263412a417b87c205ea228c4d908a117e602e891a818b134c0624163862a058a085c3e9021517de2658e6a8bdb134c35845e989a622222c5c58b1381177e1398d228bb300b450e43bf87d20efa2ebc54b088903461f280d08ba715245be45d18fae05d206ac0d5012516ae44780668b3f2c4417044678b52119a2cecc830359166e64282548b33396c0d645979d460a422c7ce6f02e916366a280668b13395412a45879aa609522b8cd7704fd15b66ba83348acf3364033455b9ae20cd22a3cd6f00cd148663d80928a3b346c0db44eb98de0b82270c8dd04a9136e51982e08407080c14844d582362f3a054c0a9052d083600e83ef050a0832131c45915ad08360c2801d09c103a652184c30496135413182690eea200c10687f9003a134c074420d8986290c26a826310062b5c1068458881b103402d44d59486130c12587af04de1dbc26d84d50f6200746a284e189a62ecc0748e030a41136e52184c3030a351226acd450986098c137876f0156290c1258bb2841b290c261824b04c609a43ba80ab1766200a074c185129e03a41068a0480371394732801a89a31f0c12a826310150fce3ea825d0f01001e00383f287e3001c1f844cf800e1b82264c0070ed1130e0038e608977001c3a844b5800e2c4a24ac0070ec9122e003875888f7001c31f4061800e0182237c007194101460038050860f001c1834467800e293a21cc0071d0110be0038bd687fb001c4d543fb800e2f521fac0071ca50f9e0038d688603001c18042d3800e0b4a1f1c007171d0f560038cfc879b001c5074375800e22021b8c00717bd0db60038c2886d7001c6214097800e025a1b0c00718c903f600380fc86bf001c60c4357800e312a198c00718810cae0038c1a8097001c025430b800e2e42184c00717090bb60038af08587001c38a42a1800e24ea14fc00707e90a6600382a0852f001c3d24295800e2132148c00710110a2e003886a8507001c14f427f800e1f6a13cc00710e1095600388768443001c1fe41ed800e21f20e7c00707f506de003882e835b001c3e0417d800e1e1a0bac00710b1051600384ea8253001c43f411783660a4c0104105800e073a07dc6c90cce01fa069c0070d8902e61eb8788816b037430a40af800e) (ReplayFast.packedGroup 6 0xc54087cbd300cd03e604183150006018c08785ad00ba2f4c19a81ad06ae03e2087c3ad0006020c03184fd021e06b417583930c6e0fd409381c189120f341a18620824f0dfc4db8245121e15d40ff855e821f0db415f808300c613f407c8335174e0b741fa810f052e049c0be800900f20994207837f11d219cc1228651043e1292093c16300cd03e610a8083062a000c03184fd054a084455186690c8e070457a817d028209f46ea8c07040a001417b80ab01f2049a0e0c3ad057e08fc1d1843b0912120c0a083f102fa2bac14b400380c6020c27e800303820fd20e1c315069907062d081c102fa169c19a85a502ea0db40e1831504be0ffc14b8139024623b412181ad0496084455181570c8e085c4ec82bf1bca06da0e1c17d0b4e0cd41ce8cf50722081c1c482971bc2170c0d682bf1546055c13289448383169c19a85a108922e4c0a0827d13de06b43768c0704222f840028b1d06da385c1e58aae83230e9426b872f0afe1a445f04003848a000a0a9c3cb144610ba001c063010613f40018066823b0e741c88574800715bc52a81390246236c4fd800311ce128a001c185000501b61d28092801316cc27e8d2701060fd403180090b5a01b44d084d9040e2524615406f83fe07cc2bd406d974e0e8c036870d00cd01b65d383a30b5a01bc2448139068601b2037cba7061a01bc19f890902a6048c04ac4c10add01be1d1890f0af633d4260855e8013018c04184fd1a4e0fd41868009069a04fc09c806f012a0af40e0828280df0c341a6813900da01bc122857680df015c44c81ef049201bc15e406d816200142a580668013018c04184fd1a4e0fd4036830d040e08140ff800902e2070c54782bd03221702004c2b1027e07fc036830d0566001407182bd021a087400484a309520ee408e42b3873a35345cb806685630814141c2b1007d01b6186827305ae24641a4822702de059c0ff81c300da0af20a1c245028508de22f81d382720c1a0e8c39d08b612220e6c283069506f60be86df012503d62f08290810703d42d980f50106169c12a416d9a0600120a1c56f00cd020e0a18063067a02dc04184fd02da019a0d4c3a50c4105b6260856f00a62a3c24f84b28287050c2db8308829f13641038139121e284a041c0b70286020c0a7806682cb0be43f2414f85c2114c50081b7083209fc27e8e9b035a083c52841438b5a03d207bc3a51c0103d603184fd0286053c07b83f501ea041c03340f594020b8407b8255029e050c0308335010609fc031828b0606160c331816509de03d45244165860616ec15940f58c461b5c2c1866312fe19a4286850f09de06f42dd85b9140611240db82d10c0a03d41d880fd1a52024a072c0e50819056e128817c81ef050c031814f00c20cd413f828b02ca05d41af85a50352160c331850b0a1216dc2b0832f08d6056c15d82b301ee181436d860282b716dc2b0832f08d6065c277815a82cb16dc0a18063029e15841978061066a09fc235828b09fa16842d282e114020c0c0b282b902b7292422b815a82cb14fc03384c116c1056e0de872d0db2180a0a7c061066a09fc19e82550b4216941708a010ec20c0c11b4143829e050c0d683350522056c1fa825506120d7c0e2865504fe0bec37a81770ba6019a0adc5a502da065419a8291028606b416084c304fe0bec030828b0b42280455186231992191c32f8977056607340ad850902c905b619a8291028606b4160827f09fa05b40338ae311f205445008aa512ed05b614b833505220b0413f817506be2a5a0a1c27f066a0a4417d8061010606dc031828b09fa050c1fa8175073216842d285090a162804311897f0cbe19a40b282bf0b86103c309806702da074c04983a5099615fa0b6c9d30455059615a82b301be0374227414389fa050c165814e8287050c0a7c33d04aa1684237414380ce05b403183f7012608f418440838106024a08ec2050ae62e1c35b813f0919041e26089a68107018c27e83e1072e0fd41cc80eb086e37941d283bd091a0f040838353023a05ec5f08a9b028607440ea8083029e15fc2bd84ab00cd01a639784dd1769018e033806302ea01a417086c100d20b8403dc33d0b420952034c405036e1714034829502ca104403d448f803a024a08bc207022e2b4a0b2c5a506d5052e54784c102ca052c71b803f01c60af2026c74b009a11762608a8f0e762e32026cba7151e13041868a811c5a087415e804d03c71164537415983c6056221fc4c71bf110560438092880b018c0ba83c981260e5e043806685972a3c033406980d2133a153c5ad066901a62c0806302ea0a5403482cb036e0a8419a8061042206b41cb825508420a9c0f6848b12be19dc351809d121a0daa1cbc061066a08440d6827d05d6117402f43238e9a0212165c06900c605d4165833500c2084413e81ad0da60fa404942cb80c605d427e85a704aa0cf4608809280d301a41508060854f08a41b542458982019a034c24504aa0cf40318175054e06b4034863705631cbc04942a784220cd4150c5ad092901a61228255067a018c0ba8273191208940b384fd12ea09cc6b28323198202242ef8069072e152c260857484c33304484424580c605d427e85a7066a08440d682eb0b8606ae02f816f02da059c6e6827305d622b4130800f06fe33042508069048a13045dd4063891e)) (q (ReplayFast.packedGroup 6 0x43e05a818680fb10dc1f283bd06b22f8203dc07b04a60c743e2810f00f6094c18e87c500fa03c62f287b680fb01f4290401981e612ec261824b003203c410381070a4103e610380f90641041e00e84e50816076c0dc40f380f62ddc0ad81ac81e303c404980f3020e00642d08532820f16a407940f5852a09e42fa825481e712ec00c84c30496025c1f7809f0b4603ca04fc141013e14ca079c01d02820fbc4cd8a311abe048c243802d1ab214f204fc1190a6e0df404f40e1803a19d449684e91981006603d801904a60c743e280e1021d03c603d8253063a043c3e240e1863a1f142928b80803313f403d81ad041e041c2758a010032144c26480e10b8e3a3a070c4fd0032149412a810709d6092c26184bb01e206b403d820f04a2280429a85270a26081c0be813b01ea1324198835d057e051c2de83c7045a0cd40e286d50caa03cc0ca85cf083a14740708b0b1a3103862a181bb1b42106421286150c6218e40708142828f06b403d820f020e28045624019820e00641b8414382f208e200cc07b035a09440be80f10976130c12586e30a5e0bbc0a18019087a34c40fd800515f604844cd83a8803303c40a18dd9012601ec0d6825102fa12ec261801d09be019c0b080188287130c03d81ad04a205f4371813b05de092c1a541078b42130c07883e70976092c08382070a4e39f2083c4c301e20f9c03d81ad04a205f425d824b065605041a785d903f600146a1891109120df41d440f1820e03c208cc20103ba34c2083c07b063a094c049807b063a094c033855715dd03c6078810708d6025a083c10709d603c4087c5e31d09041e14a84c300f606b4128817d0282015425d824b091e28c41f7809281f30bbc1ca40f180f612ec261824b040e136429280f101f2041c0d6829504a2079c0be41078976130c103807b04962ddc12981e70f6d03e6275846b066103d617c8303068e2e9c19a40f1863a094c49b809280f701ec29040dd847e0bbc16e832101460e8c6438bdd156a067a06bc27f0bde178c23a408381ae1a6c243407b84fe2ddc04187d100f6179427540b58a9a139410381f30326152c06240b389ca081c02b839b0a0e064a03dc27f16ee12ec00e84c3049601ec10384e50a9a051c49b81b9113201d4024814913ee39f42928e1480f709fc5bb827f010601ec3e8408384fe01f474284bb0986092c04180b3073e053424b40b396ee12ec1f7801d0faa134c1b7409f8c261232041c3ef049612ec00e84c3028224d40908a3080fb2ddc17184ba80f711ac04b831d0bf6351a032c21504ce02a2031c5ad0fe90026004839900c60f240db406380c6019a015c4530055018e0048399067a095403180930b421314710406380120e6419e82550106018c14584fd00ae024c03d82e10ec2019c2628eab1342128c1aa85a517820444170845306da0eb413c85030a0a01f42f585cf05220be439a8dd501fa019203ec2e108a613f436a846f17c2103c4af407b801201ea032c41b01ba2562025c3a50af615d40ea84e504110026033800907ea29bc00480030a920c22004c00909fa018c2e180830b42000c03282e503b20bc40ea833515c606b40ba807d052e012c37484cd036206cc140802080fb0a44382864706da2a8a032c06300da13f40048063010601f42bd857f08b212ac67b8489024a019203ec4fd00c6000c00485c300fa020c04f81fd000a02cc0928123179102ce244811902362f2204fc4fd000601bc700407d80ae0e742a5857b0aea07542668208801313f400483bf00cd00ae17f80b2804f13046da8a8e80130024041806300ce009c2d08d430a920fd40c68b7c804f018c001829100121124013806708e6103c27e82e106da00ac2d3833505fe257c36a85cf0a7e15d4037c4cb0125009e114842b004e0b82004c00905c2020c078810e804b00f401c844280130024012802b84aa000c07a40278bc20952012c40f00c616842158613087a169c170836d066a114c23d816f048a07da004c009036e103c001829100c60a2c1fa81750b4210ac284850b05c20db42298a510b4e0cd417f895f04221b542e784ef0a86009c34186870cda198c01282b7037e02d2012c2c5004a00ac3988625076a027c03e400980de018a001c009036e018c001806f886e0fd40b580928007018c00481b70006234c04940098006018c04183ad001201bc07c8489073a0c541a5827d060d03e600484fd00c601bc2e183f50272050a037c0090006018c03780f908fe07a409c845900cd03e6031806f0c2608140418009069a03e418a40db8afe1aa423f81c280df103c00483ad00c6020c27e83f504aa019c03784c1020e15bc18a82e102720d341a58205049609f4139812702fa06b407e845311d21d7c33483350cce26cc20180db0349049e214842d007d00261d6800300c613f4004839d024e07041e6848907ea34a426a8343047e1b9c1238363071e0e12093c00901f3019c037c063073a13f42a583890aea13041fa400981f2018c0db800905d60b9c1fa83d3012500260db84fd00c6002421b8b8707ea019c0ec8a8e801306dc00484fd00c6020c001812700de2f841fa806709822a3c71681d9134205c2037c3150746304c244824700de07be09c84588013000c0318ba705b210d4236800880df0c541978247047e2c7c2af83a3033e01bc1a08240824f) (ReplayFast.packedGroup 6 0x407e80c9851205044c240a580a2178c57983cb086e0ef457b83cb00022fa40648141181608fa028c051014a219a06ac15500020bac55040a59a92014602880a50b4e21d42c280d513421ea40aa84bf0f8a02b4582898281ab029400080510b4e1fdc43a87df01aa0064075897d097e1ea4410817f018b0a4c06240eb84263a6206ac0510b4e02943fb87df042621d42c280d50f5212fc12d898281ab0d9400040a580a216942d380d501d604ec4d0815502d2178c032822f0b0a1fc42298d2d0cee1aec36a874312fa12dc256853f0b9e044c18280a502f301e455189be82d3178c3df415580020bac02f827302de157409f83d0827701442d285a70b0a178c3ec87f102760c0c22982530dca25f425b81550dae285c2e741558cae0516329858a827700042d285a70f7e1fc422982eb0276378474d86130b2a05bc64f413b800214c4297804f1a221652075c5e31059014602888671a92014609d80510b4621d442e84b90b0a21bc27f85a7015a2ce2028c0eb027601442f187bf00ca17a440d4051968a0354075813b0bc6000441687bf028a206c207815500a209f413d8785096a27520a2c00110360554028821104f61fc425a87250f460b7435d81570626170a075c5a3028a04ec00c85e310ba12e4075897c828b051409d801901aa000441688570fb21efc107815593c61e8c30d807300f21e140a08bfa829b148c4be413b81aa000417581450276373402f82730bd2157409f81411a6e007c5b48de108fa11fc6c9413b828a00042c280130b4e04ec6dd814d0fbe217459b82130972260a0a6c5e30275035606a8cb7028b05a440d40d581aa0f6c43080d5828a03542d38585029a05542f485e30f522984056885d02e703bc3e241559042178c0a6c14501aa169400085a70b0a21d43f887bf0422114c556897f013a1ae45f280650e49051606a8001086e378402f81db03be05141ed881a828b000402f828f028a26cc0b941298dc62f8206ac5a50b4e053406a801500fa00644bd83db02a903560a685a70b0a04a406a801912f6260a06ac001029a04a42d382eb188a04ec6dd8cbf01aa092c5548a3682771f64560813a829b16942d3814d196e005400c897b00fa05540b4c5e31041055643a87d90fe21e1418183f880fb000403e83e50326175200ac015000105362d285a7029a05546dd80190b0a178c42e87c509722a8c748415592f600642c288750fb21fc43df830308a62a8c6648a490d7205dc29f8e74829b00042d382eb051e311451b813b1b76035c2f1821310ba04f64f187a8827721d43ec87f1060605e209bc69f09e503de1078a5881ab3a644be40cb8a7e2bba000c5a100020f52013c50b02a900062d1800100ce000423780d50b4e169419a82e106da114c5f1829105fe0a2c01386d50b9e14fc025c4450125009e316809302760e94265853f04450006025802710660f3c0138867004e11bc00085a70fee203406587c5009620cc29280d515c613040a889870c9e18341d78889081e170c0ec80f71041032e013846f000204dc4334001804e219c013885d009620cc40680d508de2f8c26d814d0f520f3c4be86bb11f6232c32485a70fee1c143e289db10420e94265857f05ea35f40008d851566170a013c5e708de032c06a88030a4a2b8c09b85e7098226844d98171004e0e943fc40df8d761ae43168681118e0ab42e740cb9a7211bc2d3804b0196179c3fd88010f5e1f8407485970422278c30d879300f2139c3fc40cb88de03542d285a700962f8c2f388010fc2165c3c9845301960be406f824b07d62a7c2eb8ae681bf28a44f186bb055e2b82065c80108de03545f18793097a114c02587fb0b0a04f412580cb0daa037a09ec4530b0a28a435c88c701bf173c29f84450ff103562d180d505c20a2c180804b036e0a4450085a700c2160c31986630d0a1694030833508a601b41dd85430b3206ec20084090836037c1c340d581aa219c69c80d588de03542d38a0115c6054410185e70fbe1fdc10981370f8a23944c341378d9a0fda06ac46f01aa012c2d38a2f027a2034419885d0fbe1fdc1e7825704262fbc3938136827b179c10141378f520b8c3c54101844a05a430940eb8d7623ec1b0405788be0012025c18d0b4211bc1ea81010b4a0f9421b80eb074a123409e813706420ffc6f280570722012a080c43707c204020c9c49b078504061d28b3d091a04041e0418d8b4203520bcc7f10f0a3a7c3ec41618a560d9a0adc77704de1fe20a6c80d04da1ea20a4c7f904ae1f2a08ac14107ca183a089c1150225051e0c585fe80df13b40048e8e80db09fc2e28a01066a018458a402b80ce01bc03685a7066a184c296842b081e15fc2ba82050a7e0a442e2836d005504ee276800909e103d62548dcb045503ce2f2882080f700fc6888227039e0a6a00cc07b0976130c07a801901e61484059806681bb03743f24109866e321c19685c3074e2f72058cea7016103d609d824b098612ec079852100f6051c17080f50656020e114801d02820fbc33a8083146204242218463073e2dd207ac52101e612ec261856500f604ec07a414780f604ec12a85dd04f104ee26184bb01e60064290813b0287168404b413b8276028c6f5839f047d03861f28cda818b05041f780e08167031402a80b2827734c42e182010c2503c618e80f10f89)))) (q (q (q (ReplayFast.packedGroup 6 0x27c1e787cd04fa1bb436f8abe813f12f451486bb11f6277c00081410f5609f404dc6ed0dbe1ec2038c00d00e21e343cb876d07ba01e430d85a7134501c600680e10b4e01c442a882b0f7a1fbc3c184bd07ba055c108897d11422762038c5a700e21dbc3bf87730422086a038c5a700e21ee441387eb07ba05e204bc21107ba260a038c00d01c203f425e8a290d7623ec4658027127a1ecc3d6899f181a013e20d86150d72247422982fd0e72037a001c04f00e200542d085a5013e0b8404b80710002013c1758c450586000402782eb00e2000c13f85a700c20cd4622809b049605f41818295089a2d4204fc0710002013c1758003001a01442d085a701363114125809f10ba21443ef87a90fee1e2c1ef8bee813f17943e887e90efa084c0d140718b4201c41708071036e0a5400185a50b4e1044226806114a101c62d0800d01ba0144027809f00060034038886715c613041b44071813e000c027807104b61794000805105d614942e1840f0186169c41287e9108e2b8c260816f051a34441d7877d0a3619a204fc0010006013c06185a7001a027c06ec79b0bca1ea204fc09f10ba1f7c5f787f6813f01c404f85e517de1fa2061cc2500260f62038c5e50fa1013e2d080c3009e0f2403840c38b46013c0d682e1052a000c00c800902ea09fc107800d052e169422685a7066a0c0c0338a87096e187c0bb88d7149101c60f6804f00060a542d2827f036e03dc0d6404f80a2013c00080c30b420e8403840c383da168406e80c30b4e000c4bd85a514b220ca06ec5e50187014402785250b4e000c4bd8019001a1f443f48847098223e442886810caa0512027c0430006169c4bd85a10032003404f804f0bca04f204fc17f10b902165d28982800700040a1800305d6017c139809f010a000405a83150126175c033409f8286000c000827300be0bac04f80858a4a059c2e180850355027e0a18001000609cc04d85a100e2027c0798812816b0004139805f05d600341878349040a259204fc00104e60034265861d0bae26cc1bd407180e2211a04dc00105d6311451c84648007050c00080030136027c1d08066813f169404d81ad0b4e0cd410885b48137050c001809b013e0c742f287c4813f050c001809b0002027c2d083a100e1027e00680650286000c04d80010b4e169404f8ae302a216842f280ad10661044468878b0c3a208204fc09b0b4201c204dc0010b4e00343cd87b71a6a099c42383a115c620940a888130c3a25bc3be86730ca22762038c5e510cd000e2d380030b42003402780430bca21743e28b050f5202b44f1404f808621143cd87b71a6a099c4f14003835a05d408880010286003414b81570b46000c023caa313590036006800f8b420db2006c159001a003c2d08192801f011c0008159001a149426c8703139a168c10388b70b4a065400786e7018608fc2d085c3030e1104076809b08b203fc49c8070808f00040ac800d0a4a136438182070d5209ec18a8349129a08fa006c1590002027c006804f008d027e0ac809f016a003e2d0800e816b168405a40c3800203e408740b58186010c04f8159009e169400088510fbe1f14225820f0c6619ec05a8de28187013c0cb40b590ce208407c80b2813f013c0ac85a117c6219a027c5a7026e05640278001001a171405a8021013e000417588d90aa6071c061813906422f74167409f8b4a114c0ac8001009e00342e28137016a10bc103897b03d6133404f81770962269429f823b027229245db82f9074608fc1a6409f92f6006421781b10d02027c72540b581ba000204fc6550b161f2a027c5a702b2171409b800f009e16944bd80010202133422986810cee12b42f28813016a027a007c00105d60a1c46c8553038e169c08d83210212000410384e50dce043c11f800e826f00040ac8be3036605645f181368367003440b4137809e04062f28846809f1714000815902ea06e40db81b304fe019c0278101035a083c319860d15ea05f406ec14101ba0d72027c06704fe06dc0ac8001052a122c0f681370a7e259c07c804f02fa06b44c982d4826f122c09b41b982b200042d385a5066a114c0d9827f0606019c266828f003201b4495861e836705645f1806682b3014403381590bd205520acc0510b420b842d187610b4a114c09bc5a700d9044e0be820f036e03f403c86810b061c9c09b86770ca2044c1818219039605620d8c4531559065629286a90591064e00084d90b46149445b86a50325061e000820709ca1b9c11f81871856170c5e381f51cd9064e0008207047630ac38181f5074608fc6858be0831b04e418b834e82ff17944224173841e38e430d4169845a0d320aec4cd0c32332444d81770932054408b415580a2024a080c001050e0bac02781011bc101462d08051012d04a6043881a81df0c5454f40a58ef209a43d9409f8fa228943be405180a20f2c052809f0252315a04fc0a500a2315c052885d10ea01442c28a610b4e027c3d4815502d21f1405680ee82ab029404f87a90002169c3fb8a6110ba21d42c287df042605740a0815502e50576052815d00a1027e05285a300a20f2c04f815c82ab05540004129800210dc65b83bd0c0e0d6409440e19a2e02a204fc4370002050404f80e117c105a621b800105d6017c139895d1bc228e40ed817b085d055614489848277) (ReplayFast.packedGroup 6 0x1f7c0f382f9045a083c0ae87f681b702dc36e814c81ab000c17185db0029028e02880030002028c26880c98032010403240a38002028c171881e814b0a0404d40a38002216c2708cb30e21026e006820c800700040018229063a16a42d680fd013609540db817d00120cd420c8079059a242c2de409b8002000c07e85490b520c7404d88271062029405b82a30be61e5c3fd86b5101d026e11485490b5a16a418e80590be6026c20b897b0ab21dc43ba86b502e5026e02c80b701c2026c3bf87730eda08445bd409b88321d7c4ea87eb097a1e4202cc0010f121fd403c82110c35000e000836d0006006402c825502ea06b40db817d05c209fc5ac8291013615140518297040e13344b3857d0b7e0e7409f80b51ac20cd205ac2db02d1028e000820f04aa055c06184190b5d026e107817d01fa002414581130d021c9c2e68a9080fb176c42e406f8002207a02cc0030002014402c805f9066176c418405980be176c3c580590fbd017e00087dd0f120166107855880a300043e185db0f89000e0018036808f1784170403780020c22001c003035a010401b854500950106103827b031a098a01bc001051606dc0be817504aa007c04984cb074a00dc2be8575040a14ec1c08040806f03f429f8459062e04e401b845f060e1c1c093403780f20a7434a86688007000c37b882100630004015c5db103d000e000800318f2207a007c207099a2542001c0fd001a0384001800f002b000443d885d0f5221bc0ab88a2801f00340708001001a003c00a85db10b5005600080fd0546176c3d3400f800203f405b885b09c2221c3d34003800203f43e187b9016e000a006c4cb040e061413d818d1349000e07080470f190006007800d0002000c0158031019200dc001802b002a00340188051052e169c06a85a504fe04ec19a85a105c206240be4031800200ac1758003006e14940c88de10c2605bc07a402b8002000c01b802b196e00c42b581548063000c01b802b00fa10dc0068030805700ac02881ad0b4e014419a82110b46168417087610b4601bc145402b8006000401b85a1001a0164170806700562b8c2608d3b0e7605c202cc003000200dc02c85250322003422e881680b3003401b8003000214940c88059028209f44f78c070dda2afc002819f1c2e04742248243096e02743d880650b25016601b8003000214940c885a70fc600dc00180010a4a064402c80a30c26081406d84b707fa0034070897d0d722a8c3d84059806e000c0008525032216942d085c317c20e8c0e781c1163a04e41a18cf507fd00de04d80590b46003425a800902ea169c01b8061167100de01b809b00b2168400085a305c21d8400684b5051600240ba805f02a2124c347869909e1016600180370b4a000404d800d052e169c2d08b93016a0cd4170817d00b209fc07e81888137000c01b85a50002003402885a70b422e4c05a809b104e21743f5877f01da1f4c02cc05901bd03b61ee81890f39037e0008de11a762e4c006805f04e62da44b285fe816b000417584371bca34ec0b0409b806e000c028800117260bac00680b50136092c51b8271044a01646f08b6909f226cc3c040b5800600dc2d2800100a22e4c07e85a70b4200343d487910eda114c4c9878f016a0c543cf85d70f29026e0018037000201445c980fd0b42169c2d28a290d72247404d840f00b2037c3e387f70ee602843a140df81fa28a44f18213112a1f3202cc43d00022e4c00680b51b9a09cc1c983151a6e361c1c4854b00b1026e0288003006e00045c98de109fa03f4023ca290d7623ec2484037806e06b40ba85a7066a003414b81570b4600240234037800600dc02880ed0136003400081b501c2174406f897c81db000421b800d0dba01c41f08cae81bf026c3dc85a715ba1faa04dc0df001a00dc000800300a206d4070801f0b4e026c4d1876d0d020f5c35d897d096e1ab436e409b801a00040018051036a03840ab84bd0002000c0da85a701361dcc1eb8d8e8137000400181b5086e084404d8321027e0c9421789e28137055c00084371a76170c5f082bf05de0e8c10b817b0c92054c04d40df806e00040018051036a1dbc2d387ad0b461ef4006878d0b421f1407085a507ae114c51487bb01be14fc5bf40378b4600da061c8cf13b1027e07e83c5012500de01b805102ea06b40cb805104f2003414b86ab051500de2d1803702ea06dc0d6800d052e000c00085a105c200ac04f82650379027e00682970002000c015811102ae0844551864713b206f201bc0370b4901c625b863b174900de0068037013e01c46f7409f806e168442e4071806e00340388065013e1684419409f897a01c41e7888680e30c743e240378002000c00685c500e200dc3c68797041e1e541d285590eda050436f83ef0186028c21e861307120c841028ea70abe2f741a6403780e208bc00c809f0f72209c01b85a70fd50376116800502720d2a01bc0030606214c01b881501870fbc0614037800600343bf80970dba0e9401b409f8b4e01c4117897b0436027a061c00102821b7c1d284cb0716184c11d8ace813f1ecc3d683cf17dd026e35d8a2880e3000c006800100e2050404d878f04fa1bb436f87948137000c00080710282026c3e9827d0dda1b7c40a409b800600040388141001a027c12580650135027e00180010282)) (q (ReplayFast.packedGroup 6 0x42c4414d800219620a2c0010b0d050e0008570827b00042b6413b8002156a09bc0010a8d047600086288227000465d41118002304a087c00109c1042e0008b4c8213000429c4107800221b2082c0010fb90406000825481ff000440540f980021f0a07bc0010f110386000883081b7000443940b98002213a05ac00110f502ae000885a80c700043d3402b80021fd200ac00b10a6000400585670016005418e80010a8e00040698377000216a442f88650f3e1af434b86511aaa16b43f64015802a002c06a401d86ba04545d3401580022194005c0010006002c42d858f0bb617cc2f7885d1002215c02880111029002e000800b020a000400585a906e20c242a280150d6a00ac23340158002002c2d483710612000c0088c79001616a4001800106e202d4184400b80020054005832b01e6000400580150b5a15b418e801d0be22124055879a803b000400a831d001616b42b682110f4e00042cd89e28017005418e80630be617bc00580b905e616b43f881c50caa206c2d687f10b0a134c00e85e90f0a1f64050865313c102e620b820300a313342a48579040e15f43a3863c8017000403185ef0be6005418e800300a21e8c25a800b0b5a156a028c5ad00a220143f080ab0f2501462d6801100a102ae387864d0d7901462c2879500a21f8a031c001002a0c742c280db01560f8c2c4806312fa207c00084d3003a02e2055c0010b0a16b4744841712f603e43408e150caa02ac37d817708e102ae2d6897b099a0edc0558177022d036e000886d002a0c742c280030f4e036c4398b070d1e16b4551855a81b7000406d823d103d036e00080b5903e00461f08010802b0004001836b06e20c2405a85db0f8a0054103882107c20dca00ac0150796004441040b580020c241b8836b0b0a000c3e1887b01b615043ee820f01c2164440f80b50042109c3c480a1036103860008371061215042c280e101ee25f2070c0010f861bac3ee40db80021f0c184837106d6000c3d380e105460f2c40f801189960e9400880db170e07740eb857d08b204e435f40e180020382031c0010d722a8c03140fb8a92259a07cc0010a92003c40f40cd88a62892055c0010fba18040b28230803b000c149810b133600742b281830156033400240f7903e008405c40e189fa207c06dc4cb00220e945678b86816b0c940f786b481070e74019c13f0169004626583e10dbe32bc00f84590bee282c0ff8004801f0e9426585748007003c033800100060cac000800f04aa000c041824b00320dc417983190486108c0198b5703c204e400840838002003c0ba8255000609e428881b7035a0dc417982290b52106414580c90b5a0cd41668bad01c20a5c03c817d0526024c2f4808281670004195400f8002003c41880030909003e0008003001e0f8a042c00107c5003e001800f1d2a0122007c00f063a0214052c24b00320e3403240858002000c00785a918b616b4114831d0b0a156c108897f0d921ae404284191b15021600085890b0e25f201ac00106e1003e0008371000700040078255036e000c14a8421035a02142d485ad00120cd416680fb0b7900862a080a50165003e06d80e9003200d43d88065102e003c010818504c60c5c5f640db806a2054001803507b202142d4806f01b603d640b80f38a922ff201ac003006a03a400c824b00b2019413484e5040e0ca404283190a2a26a45cc88b90f010166000831d06d500d600080351062000c2f88824806b0004001858f0002000c01a800300b203c6000856681db00041b54059800607b4265800301e2161404285490b5a03b402c86810ab21aec51485f10f3603cc3be4059800201644f187a701e702944fb40ed800208442b6408580020dac001c003010a019a070c21901bf22342de40c984220a9a052c2070526041a042c0031052000c40b80010192216c2c280a50006037c2f98801063a0edc03280e10109037e18e82110b5a1faa064c003102e000c05280c901be2e941db8e9681bf0294064800301be038600083cb0b520e9411480fd0be6165c6f58969004a147a06fc31d045210644ea85f3063a1e0440180df076e221c3cf40df85c6019206ac5db10cd0326000800310c90296001809b90ce01c62ed804980022192001c003009201c403ec05f012501c602482e1035a05d4001836d012601c413f809b05c6024c1b6829702ae151413f820f074a132c2ba84fd00f9026e000820f02ea095400485e112fe0a4434786c90dbe103c2de82bf06ba2b3414b40718092024c1b686f7000201240d681750006029414b815704aa002404d8051066a01c41698609000d028e10786df081e275a04dc0010496095404d829705da1b7c038840f066a0b345518d8880fb182c30c40718dbe09f40b1830d0bb21c62028caa30c8e1c3a024c00300a2017c0378abf063a03242a485ad0be601f43f58801038a15e435d897d096e01c4257820705261f940f3804880fb0c742f9805f019216a406d84cd0ff215e4103829303ce386a02fc5490b52132c1f783a5049e15f42ba8d4303ae147c24140518002017c1e780d500fa035402880c90146176c233859f0f5225f449281570d7616e44ab40d58146000437b881e81470f3c02880a30193032407440a3814601f400080a3016e01442c2800301aa036c2668be30612176c10382930fca) (ReplayFast.packedGroup 6 0x16b419a85a901920a2c001833d04f205d45d68297008e10e4032807186be2ce2032c31916ad011e020800b0006005408085ad066a16a41458279035a05d45d6829701920cf42f4835f0c462ce434e856309e10056033800b802a010418d80a5008200742d6831b0b0a000c09d807101b6011c07081450016018c25f809712fa03dc0758a3501ad002e0238071028a0104070831b003a005400589a100de031407b8079137e224c0328154808f011c038c041063616b4001813b042208a42c285ef00e220b457980d080e317bc00180150252002a032c1770bf9016608c843e808f0054010800a8083000c01a401d800602ca00ac1370007005400e800302b2010414883750a92011a020c01501d2000e02c801d002a006402080a90006013668b812b0359000e00a8019003a0164020824b009a05040018c0700220f9408a802301b20a140468459000a00fc1ce8205163212340168d2e80b3133c00a8019003a092c2a080a900b204040d6829504ca05f407682290b5216b418c872108260a2c0048335059a16f454f86cf1c661a4c25b84c11a4a05d202cc01d002a00642a0806500b1007600a858d003a01c418e80150032020c05680a900ca04aa00ec0150b1a007400a8071063a02c403280668163005400c824b063216b41038515069e04440818450803b133c0338817002a0064038831d00ca000c134801c80e3019c3dd80ed002a09a403280e90f02081c00a80190fca0d740a0831503920e7426c800307ca3a9c246802d0af500763c084e50269005600a801d0d820d5c00e80150d8201c203fc549074a07c41278a5a80e3034c00e801500e21b040334071803a005406f801d002a1b040638071003a0c74114807f016203e407e88290faa1e043cf8419041e01e405089d5018606640ce896a81f30cec40b8141074a0fbc36f8969005a0e0c1a640b180fe031c00e831d04520edc2d68abf01620cec3f240df8d820122063c01d002a1b0407840a38be2204a038c01d063a16a411485ad014601c408080c900120cd40db82cd0832031a038c01d002a1b0400e80a3063a012411485ad00e202b407e80b188ee1fb2056c72104fa050419940a3814601fe03380a300fe0122051c0150d82007203fc01500fe01c62f88846803b0db401b80a30f8a02b400e80710fbe20cc05a820f01be0b82051c071003a02b405180b1020206b40be81b7138609fa058c0fd0162176c2e580e101ee041421886771196044a051c071015a007407680a3035a06dc13f820f08a6040420c8a508147176c07c814501c20414051806e81bf0f3c068c41913ad01c601b801d002a01c407680d103c60c5c09c8041098212cc0c588e71151034600a80ed00e2078c09c80d10d4e0c5c02a84c10e5e284c5d38205007e038c0d2818b029615a45bc40d1802a01c4026801d01fa02b406880b501be1f12068c0fd022e176c0688334822f03f407c802b0226084454140d1835a05f43af81b6809b078c02a8162803b00dc03880150e9602b4076816d0272007402680d1029e0c445d381cc81a3005407680ad00e205b40268087003a10bc0688165002a03b4056807102da007402680870265034600a80ed015a01c40b6804d003a021c08b81ad01a20b8208bc97b085e045c056404d82721d2c26080410d4e0574509804d0ad212b200ec01d0d4e0572058c0b10bb603e4107810482cb0b8414b817d066a062413f413392f610bc08bcc79016a047405840d1866a045c13f40b18bb603dc1fc8104803b05ac00e80b1004604e4099811507da0342058c3e5026600740a0811500462e9c0688d030a520814058800481bf1fdc3c5875f106502b62d980ad035a005403880ed02da024c0808335059a084404381b701be103c338816481bf021c22f82e10202037c2f081d3052105b600a81e300e105960be80df81be00da056c5b301590586260845902c204fc0b24161898211640b081658a6a15d42bb83a318a9058621682db03a205b2056c03702c21f143fb80ad002a01c40b2878b104202d41668087168e20ca0b2c161002a03b403880df1041058603880ed006e00542ed806f023f13041d285d7127e001409c845f091210b40938535159d037e1d28d290dbe117c216812708b21182038c86700e2019a03fc16b102d0086043806e802b000c03f80150042037c1ab811f02d20d5c20b835e81bf0db4010c015035a040403f802102c2037c2d68335038a19540b28169847a024a0b2c5ad066a152414884cd082e09fc73c89e682c30054010807f0006019c08fc05102c1020e18c825f0a9e0602010c01505c201fc0d681750202000c06f803702c21504010827f066a083c041801d051605f439386190b921bca010c0150a82008413f40d1970e050408a8ba7007e034408f889082670c340a0811504fa37a2010c015020206b40e28655026605f403f80030042045e10784cd040e04040e283030caa08c41198b6502ee02740be811707ca04546988a9b083d058600880928107151410384cd12ce15f404185be81bf0054033407f802a06b40ba8101052a03b411484130166133c2d4800900fe0d5c1af85ad0a820cd414b82cd01be1c3a03fc0c9004b18cc342807e80030004012401b8002006a0aec001088d056600084d080ff000403f4157800209aa0aac0010c01034e00080d282a7))) (q (q (ReplayFast.packedGroup 6 0xd1431b83a300ea366c22c812507990206031825b02090156082825d01ed00c601b809b0016092c0768541006200e4077854b136a002c1258d1d000605042a0808103f100c604d800b0a8200c42ed80bc802f000c37b808900aa005a018c09b0c3a00c205ec06304e203da05dccd50f3d02de07f826d00c5024672c8802811b000c1d581ff040a013c09380051ae60f3202bc00307260504603804f091210a40938637040a11e2027c45b00ad00e63d482710f1500ae3cd825b0fa100a63e8825d0ef9009e3cd82710ef9002e01c800b0056009c0278085016600a4037405380060a1c5b3403b80ca0242014c00301b6161403480f707ae00a41268063012212fc01d8104805316140a9897d0d761ae4340891d042600a4082404f804e002c01c8dd100dd009e005806f0006002c07680b5006e00d4015803900220514013807f08d201e403180f7011a062408240278006002c01a803701da00e405a802b004e041408e801304261c9c07b4027815600440a280e10b0a003430e86f700c6043c07b810714521aec47d88cb004e267c606804f081e187400884cb046e18ea01ec003098201fc02988f91b66059c29a852711e100a6032800304522434048809d005e02e2005c039007a002c01b86c105e5002e014800b00b1024606380028017000c01e8029007213040058db300a631e2005c003007200a401e86a7098202a43a5800b0c6e00fc0488b5300a60572051c4c109420d6c0514053800601fc26085d300ee014a052c00304e6029418b834a814b000c2608637129a15d42a5801708b1006603f802309820a7c00c40a389821284054809508be04e40528379007d01fe00184c109f5014e0c7805308aa154449f400b80061d2c31b84c1015200fc0488b53001610cc11383c10512088201ec03d0052016e2f987f8807b00a401e80598bde206a01ec00300b200f4114807f016e00a401c80f30dba028c02e805b157e25f435d88fb11961b2c05e8419076616f403982bf017608aa05ec8270f2e2fbc3e64059800600f401480390b0a02f421c80bf018a0164217897d0d7604ec2f78d5d018f09cc18c8971034e1202062c0bd016502fe01480bd087200f401c858501660164032842f12fa1aec09d85ef1ab902f601e807f005200e404586dd017a25f435d88fb016e02fa061c2f908922f4a05fc6dd1a1d022e001815f01f50016001828908f205040ff820503a20d2c002812108be033c1e6808b1a4102f60018043075610ba05dc15110322be440a40b18b5200d2056c5db09c501fe2d4803c80b700a43f1403d98f200a601482f3000600a401c858500fe08a401e8087098a093402d801307f604ec2f7882d0fb2084c068405b800609cc18c8971084625cc5e0830b031a120201ec00300fe08a401480390b0a02b4009803d01fa04ec2d485ef016e215c41687d90832084c3198bef12fe18343d186c9053a0a1c105403d800600e4014807f015a004c185813b0bde215c5f487d903be00f45f7805a815b000c2f68971031609cc6c3890c80ff00a401a407b800613147558d3d094500a60018039099600a41d2807b015a16a42a4823d00fe093c007857d0bda017c6a18a5b03ae1bf4193811b0a3e0c1a056c07b006d02a626e8002814b049c22f80e4812f09d4001407b807237440018029007200442c2807b002603f42ed87f70f1620cc3ef8213012e2174052808d08322d3c334866d12da084c449866716ca0aa4203408d8006132c26e872f007e10b404640a58b72275a04bc00304262fbc3d48727050e1ad410382f9152a1162046c00309961374397803f027e004411b81d108b200140ff81ae8113132c22c856f1416042c0ff8205007e00141c08a1e8107000c35a81ef11b10046001801102be1c8a03dc0290072003430e801101fa01e42ed87a91066217426d8a2913a21aea03cc00304e61552014c4cf0006010c03c80130be204f40a1877d0052264a03cc03901da132c267807780061524486875d024638d200bc0170bbd01a60018013014e197201cc039026d016e35987a280b3000c1f2808f0512050406c80bf00450136001808f07d22ba2023cd1d121901164b8890d0006023c4a98c6c80830c64760890c8073012474b80030072026c1148585065e190402087ed102e011c078846b00ba05ac07e87810f3e1f54414821301421a0431586550cee079411a874f008a066c31a80bb017a01dc09740478006005400940418072026c0788817045205ac4148419124900e6069809b0082000c04d85850fda03c402e87d504261a0435d8817007225f2020cba5102e0edc078403b92fa084c4c04039802616aa00ec003007600e409f82e900f5002e020801d008e000c1ac849d0015011e00184271af501060018427027e0ba4048810d16a6016a00ec0030a6a2e7200cc00304e636fc4b04015800609cc26b80688017022463a40038016000c042400b8006002c0238019003a00540208065052e28d40264047801606b40808003008208a400a801d0b520cf406485ad066a0b340238083036e10642de86cf0c9622c410c815100f205f404684c700b2128c25383810211023600580030082007404181b7035a16a406481010b5a0cd4166833d045210642de86cf0c96086403c817d146a0d7c31140838016005420a8047801604040d68041002a) (ReplayFast.packedGroup 6 0x14fc1a5802f00d9007e0058011003203f400d801701260e941e5814116862cd402f8d29099600342a285b10a2e068404640178026002c006835f002206dc00a841903da03b42d6806113ad00360058093001a006404b8037047a133a006c00b01260064265861d00ee26cc0768017001a007a00ac229006e002c049800b004a05f4010827f04520b8400a829704b216cc19a80610345005600a80190b5e009400880830d6a1c8c01584590a3e08da012c00b002a024c00d83a51a521b7c59a804e8043002c00c8043002a015c2a08147003e005c0494015845203b2008c00b0792002c012827f004200540be8011052202bc2d6833500c20bec39340118016009413f8021002a05f400c85ad0116018414b8259004e0044217872701860262013c00b002a009401085ad00c2002c13f817d06be122c1618aaa804b002c0108015004a0064267841702d1009600c8081008a0274021818b00d1008601b800b01da00640088092802b002c010801900fa00542674021806e005605b805d004200941af8014804b02dc07640218062006404780890a82016c4f7802b12ca2f9a00cc00b00cd005600580610049004e080800b80160084009801501b6054c25f8063008e021200ac00b0b5a00dc0098039004212dc005802f0b5a02d400c8047015201bc043872f00a200fc2f280b9002a175c098822d0066038c15e8569025a2de200ac019004212dc01c80a90026002c023806f0e5e00fc01780870b5a02d402885e5017201ac09f8d03151e06a4013849f0672039c00a40198026002c01c85ad005e0084087804900dd004e00585ad006a004c039800a8027002c00985ad00c9004e01084b7003202a4397803f00160134055805500260a640354065804212dc00c803901521cbc01f800b009a02ac04d801307f6031c07683a5027e340c2ed878b0fbe20cc20c80a1015a009c0538065113a353418f8668815b030401084b7003200e4054872f007e002c02680ab00aa039c0c781a5174608b2055c0190136002c02885ad006d026e00580390032021c039c5ad18f1015600585ad006a002c2d6803718f2002c01c802f0093020c0764039801616b404d4021801616b401c80210092004c07b80e107ba01544be86b9123a004c08280f7016a03340634049804201cc0288036804300e40398021009200e603980130016176c01b803501da011c01c80ab1066315c4be86bb11962d3c06340ab82d62082028c00b005e004c02180ad00a20982039c00b0b5a00dc01a8019017e02d400980f7018a03841ee80ab001603b406380c900c602f451486b9123a033c08280431212051c03940cf8032004c06680f681930064005802f010601ba062c00b0b5a00d400585ad006e02fc00c800b0b5a032400c80c501690326008806e818b00642f280b8817f012400cc00b0b5a006400985db006e00d4076885d0f16031c06280fd1066106406480bf0f510326005802f01062082063c5b3001503160088820818316c400540bf807228a460786ba8033006406a400392e6000a05dc393000502de1d58002815b322400140a796a6000a04ec971000501ae0358002812311a4001408f92ba000a046cc91000502265a48002810317e400140759b66000a039c2df000501a66c3800280cb3274001405d99ce000a02dcc6d00050166688800280a32624001404d937a000a023c9ed000501164868002808709cc001404185d2000a018c08f000500be16b800280570b9c001402982de000a013c1670005006e14480028027004c00cc5ad0015005600189bd13f22de2009c0370006002c16b82890646002c2d680350006002c00980150b5a006c00c80808037000c00580150b5a004c07682770bb62af2009c01b00de000c009861d0091006e001800b002a16b467382d70036008c36e802712fa1aec46580ed08f202b404640278006002c6738abe8037000c00585ad0026006613b80ec802b000c005828905ae0d14150400b8016005400c815b0006002c00c8015006202bc1f585ed0121006600a80850016005400c80b700b6002c00a8019004e00c411e80ba8033006400d800b002a052200dc015010a005417184ce8033006400a80848033006400a8031004e006c0424027802a133a00cc031082e205a00ac003006200a40058015146e02f4013805d0031009e0058029002a02f42f88026803317bc03a4015800600a40058089000600a4018865d0166000c01480310cba00ac01780150032205a017c003005600a4018800b0496023c0268bbd1a2a011c001402b800600a40188229001600ac040890d0cba010404e80b901c2051420889c9005d00ae00180290062002c015865d00d23452015c0290016010c2f8802a8087000c018890d008625c418c8045005208a4005824b0b52055c078818b18da01cc06085f10696209415f88e2808b000c01480310082004c68a800a8083011400140298016010402c805500ca00c4014800b00b2010402883f28053002c02c804100aa17c401440598006029c0378003014e016400180a701ea00c2032c5ef16510106001803100ca01042fc81368083000c018800b04960102018c031006902260098d1480eb1e1413887a2806300dc03a803100162af42ed808080eb00c404d800b049603b403a8b370bb6015203ac003040e133405383ab0fca)) (q (ReplayFast.packedGroup 4 0x2c19a400f8b5a003a00ec0150032000400b803b001d005e00080b2802b000404240118452003e0008034801b001c005828a8013001c009800100160cf2003c00101610016000800b04f1000600c80010d8200dc00c8001000e0024002803d0af204c2002c00b0126004c00582e1000a114c00881b708320034004827f00020064048800e800b002c006800904fe00440038019000201fc14b84c10152049c00a8023014614d4020813f000a0c1c0be8237089237240b08334802b001c000811f0031003600580010022006407e8091012500260038019000213040088079008602ec03a801d0a6a025409c80a4800f006400086c101d90006009800b002206dc00a841900020a4400b800d0b5216b40048335058e256c00340178016005c008801901fa01f4006c0370003002c00c800105c2152402540018016024c0058013002a114c00f800d04fe00440db84190002003e0be89c908610006009800b001e005c1d28019002a007c006835f002206dc20c801b0dbe000459a89d70a3e018438c802f01b9003e0058019002a007c00b800d04fe151435a8297001e05f40c485b10669003e00c8545001e1464265851700b1007e0058017001a004400a8019079603f400d814101262d0c2658d2900be000422482e1003e147c2b7800f024a) (q (ReplayFast.packedGroup 2 0x6c0a08093098a01ec001814d06a200a401f802d013d0026005801300220034004801f003a003c0db84190d061a7436785bd080e0aac27a401d8016024c00c80cb0009003e00c800b082a001600e8009001a003c002835f1d1d0016002801d0016003c004856300e205d2007c00f003a002c030401f801e) (ReplayFast.packedGroup 1 0x980110016003c0db80090cda10641d78019000e00040058015002e003c002805301fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478879 : (runProg 6 (evenMask 217) (s2478879,get4 s2478879 0) p2478879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478879 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1200,(R (R (R Z2297 u37 37) u41 41) u61 61),(R u64 Z3284 64)⟩,⟨Z450,Z1409,Z2479,Z3735⟩,⟨(R u70 Z670 70),Z1541,Z2755,Z3936⟩,⟨Z929,(R u70 Z1950 70),(R u57 Z2922 57),(R Z4026 u51 51)⟩⟩,⟨⟨⟨Z189,(R Z4112 u36 36),Z189,Z189⟩,Z1307,Z2341,Z3385⟩,⟨(R u43 Z484 43),Z1426,(R (R Z2588 u113 113) u122 122),Z3808⟩,⟨(R u71 Z729 71),Z1573,Z2787,Z3972⟩,⟨Z977,Z2049,(R u125 (R u121 Z3132 121) 125),Z4043⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4138,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1370 u89 89) u123 123),Z2374,Z3512⟩,⟨Z554,Z1482,Z2674,Z3863⟩,⟨Z784,Z1625,Z2808,(R Z3991 u36 36)⟩,⟨Z1035,(R (R Z2166 u105 105) u122 122),Z3204,Z4060⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4154 u51 51),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1387,Z2416,Z3595⟩,⟨(R (R Z602 u5 5) u9 9),Z1513,Z2690,Z3902⟩,⟨Z875,Z1836,Z2859,Z4009⟩,⟨(R u7 Z1122 7),Z2260,(R u64 Z3268 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,(R (R (R Z2302 u37 37) u41 41) u61 61),Z3333⟩,⟨Z457,Z1413,(R Z2485 u128 128),Z3759⟩,⟨(R u70 Z677 70),Z1552,Z2759,Z3946⟩,⟨Z937,(R u71 Z1993 71),(R u57 (R u43 Z3011 43) 57),Z4030⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4117 u51 51),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1319 u89 89) u122 122),Z2357,Z3432⟩,⟨Z503,Z1431,(R (R Z2592 u113 113) u122 122),Z3830⟩,⟨Z739,Z1582,Z2792,Z3979⟩,⟨Z986,Z2060,(R u125 (R u121 Z3142 121) 125),Z4047⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4142,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1374 u89 89) u123 123),Z2382,Z3564⟩,⟨Z565,Z1486,Z2678,Z3873⟩,⟨(R u65 Z821 65),(R Z1635 u128 128),Z2837,Z3997⟩,⟨(R u6 Z1063 6),(R u43 (R Z2193 u41 41) 43),(R u64 Z3220 64),Z4064⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1391,(R Z2434 u107 107),Z3707⟩,⟨Z613,Z1519,Z2696,Z3910⟩,⟨Z882,(R Z1847 u99 99),Z2889,Z4013⟩,⟨(R u71 Z1144 71),Z2264,(R u64 Z3272 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4104 u36 36),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1223 57),Z2330,Z3341⟩,⟨Z466,Z1417,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3776⟩,⟨(R u7 Z697 7),Z1563,Z2764,Z3954⟩,⟨Z947,(R u71 Z2004 71),(R u64 Z3069 64),Z4034⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4121,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1344,Z2361,Z3441⟩,⟨(R Z524 u107 107),Z1442,(R (R Z2643 u99 99) u113 113),Z3839⟩,⟨Z768,Z1590,Z2797,Z3983⟩,⟨Z999,(R (R Z2140 u41 41) u58 58),(R u125 (R u121 Z3149 121) 125),(R Z4051 u36 36)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4146,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1378,(R u43 Z2389 43),Z3570⟩,⟨Z575,Z1493,Z2682,Z3880⟩,⟨Z845,(R Z1639 u128 128),Z2841,Z4001⟩,⟨(R u70 Z1091 70),(R u43 Z2227 43),(R u125 Z3251 125),Z4069⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4162,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1395,Z2462,Z3713⟩,⟨(R Z632 u69 69),Z1525,(R (R (R Z2721 u37 37) u49 49) u61 61),Z3918⟩,⟨Z892,Z1851,Z2901,Z4017⟩,⟨(R u71 Z1153 71),Z2268,(R u64 Z3276 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1292 u58 58),Z2335,Z3375⟩,⟨Z472,Z1421,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3801⟩,⟨(R u71 Z717 71),Z1567,Z2783,Z3964⟩,⟨Z955,Z2042,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4134 u51 51),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1348,Z2368,Z3498⟩,⟨Z550,(R Z1453 u61 61),Z2658,Z3858⟩,⟨Z775,Z1618,Z2803,Z3987⟩,⟨Z1003,Z2158,(R u64 Z3172 64),Z4056⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4150,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1383,(R u43 Z2401 43),Z3578⟩,⟨Z579,Z1509,Z2686,Z3887⟩,⟨Z863,Z1736,Z2850,Z4005⟩,⟨(R u70 Z1100 70),Z2235,(R (R Z3262 u123 123) u128 128),Z4073⟩⟩,⟨⟨⟨Z437,Z4166,Z437,Z437⟩,Z1405,Z2468,Z3719⟩,⟨(R u70 Z661 70),Z1534,Z2730,(R Z3928 u51 51)⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u70 Z1944 70),Z2908,Z4021⟩,⟨Z1191,(R Z2272 u107 107),(R u64 Z3280 64),(R Z4090 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R (R Z2299 u41 41) u61 61),(R u64 Z3290 64)⟩,⟨Z451,Z1410,(R Z2482 u128 128),Z3737⟩,⟨(R u70 Z673 70),Z1547,Z2756,Z3938⟩,⟨Z931,(R u70 Z1951 70),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61),Z4027⟩⟩,⟨⟨⟨Z190,Z4114,Z190,Z190⟩,Z1312,Z2342,Z3386⟩,⟨(R u43 Z493 43),Z1427,(R (R Z2589 u113 113) u122 122),Z3823⟩,⟨(R u71 Z730 71),Z1578,Z2788,Z3974⟩,⟨Z978,Z2051,(R u125 (R u121 Z3136 121) 125),Z4044⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4139,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1371 u89 89) u123 123),Z2377,Z3515⟩,⟨Z557,Z1483,Z2675,Z3864⟩,⟨Z786,Z1627,Z2821,(R Z3992 u36 36)⟩,⟨(R Z1053 u69 69),(R (R Z2167 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),Z4061⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4155 u51 51),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1388,Z2418,Z3596⟩,⟨Z609,Z1514,Z2691,Z3904⟩,⟨Z876,Z1837,(R u64 Z2864 64),Z4010⟩,⟨(R u7 Z1124 7),Z2261,(R u64 Z3269 64),(R Z4078 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4100,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1212,(R u125 Z2305 125),Z3335⟩,⟨Z459,Z1414,(R Z2486 u128 128),Z3760⟩,⟨(R u70 Z679 70),Z1553,Z2760,Z3948⟩,⟨Z939,(R u71 Z1994 71),(R u57 Z3012 57),Z4031⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4118,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R (R Z1320 u89 89) u122 122),Z2358,Z3433⟩,⟨Z506,Z1436,Z2627,Z3833⟩,⟨Z745,Z1583,Z2793,Z3980⟩,⟨Z988,Z2061,(R u125 (R u121 Z3143 121) 125),Z4048⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4143,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1375,(R u43 Z2383 43),Z3566⟩,⟨Z566,Z1487,Z2679,Z3874⟩,⟨(R u65 Z824 65),(R Z1636 u128 128),Z2838,Z3998⟩,⟨(R u6 Z1065 6),Z2223,(R u64 Z3221 64),(R Z4065 u36 36)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4159,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1392,Z2435,Z3708⟩,⟨Z618,Z1520,Z2699,Z3912⟩,⟨Z884,(R Z1848 u99 99),Z2892,Z4014⟩,⟨(R u71 Z1146 71),Z2265,(R u64 Z3273 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4105 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1229 57),Z2332,Z3351⟩,⟨Z468,Z1418,(R (R Z2563 u49 49) u58 58),Z3778⟩,⟨(R u7 Z703 7),Z1564,Z2780,(R Z3956 u36 36)⟩,⟨Z950,Z2011,(R Z3076 u58 58),Z4035⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4122,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1345,Z2362,Z3467⟩,⟨(R Z525 u107 107),(R Z1450 u61 61),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3840⟩,⟨Z769,Z1614,Z2800,Z3984⟩,⟨Z1000,(R (R (R Z2141 u34 34) u41 41) u58 58),(R u125 (R u121 Z3150 121) 125),Z4052⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4147 u51 51),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1379,(R u43 Z2394 43),Z3572⟩,⟨Z576,Z1494,Z2683,Z3881⟩,⟨Z856,Z1730,Z2843,Z4002⟩,⟨(R u70 Z1095 70),(R u43 Z2229 43),(R u125 Z3252 125),Z4070⟩⟩,⟨⟨⟨Z421,Z4163,Z421,Z421⟩,Z1402,Z2463,Z3715⟩,⟨Z633,Z1526,(R (R Z2722 u49 49) u61 61),Z3922⟩,⟨Z894,(R (R Z1901 u69 69) u97 97),Z2904,Z4018⟩,⟨(R u71 Z1155 71),Z2269,(R u64 Z3277 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),(R Z4109 u36 36),(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R Z1293 u58 58),Z2336,Z3376⟩,⟨Z473,Z1422,Z2579,Z3803⟩,⟨(R u71 Z720 71),Z1569,Z2784,Z3966⟩,⟨Z961,Z2043,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4135,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1353,Z2369,Z3501⟩,⟨Z551,(R Z1454 u61 61),Z2660,Z3859⟩,⟨Z777,Z1619,Z2804,Z3988⟩,⟨Z1013,Z2161,(R u64 Z3173 64),(R Z4057 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4151,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,Z2410,Z3579⟩,⟨Z580,Z1510,Z2687,Z3888⟩,⟨(R (R Z868 u2 2) u17 17),(R Z1741 u97 97),Z2855,Z4006⟩,⟨(R u70 Z1102 70),Z2236,(R u64 Z3265 64),Z4074⟩⟩,⟨⟨⟨Z440,Z4167,Z440,Z440⟩,Z1406,Z2470,Z3722⟩,⟨(R u70 Z664 70),Z1535,(R Z2749 u113 113),Z3930⟩,⟨Z925,(R u70 Z1946 70),(R Z2909 u128 128),Z4023⟩,⟨Z1194,(R Z2273 u107 107),(R u64 Z3281 64),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1204,(R (R Z2300 u37 37) u61 61),Z3320⟩,⟨Z453,Z1411,Z2483,Z3739⟩,⟨(R u70 Z674 70),Z1549,Z2757,Z3942⟩,⟨Z933,Z1952,(R u57 (R u43 Z3002 43) 57),Z4028⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4115,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1317 u89 89) u122 122),Z2346,Z3415⟩,⟨(R (R Z495 u3 3) u9 9),Z1428,(R Z2590 u113 113),Z3827⟩,⟨(R u71 Z732 71),Z1579,Z2790,Z3976⟩,⟨Z980,Z2054,(R u125 (R u121 Z3137 121) 125),Z4045⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z4140,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R (R Z1372 u89 89) u123 123),Z2379,Z3519⟩,⟨Z560,Z1484,Z2676,Z3866⟩,⟨Z787,Z1630,Z2833,Z3993⟩,⟨(R Z1055 u69 69),(R (R Z2168 u105 105) u122 122),Z3211,Z4062⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4156 u51 51),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1389,(R Z2430 u107 107),Z3602⟩,⟨Z610,Z1516,Z2692,Z3906⟩,⟨Z878,Z1839,Z2882,Z4011⟩,⟨(R u7 Z1127 7),Z2262,(R u64 Z3270 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4101,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1213,(R Z2324 u105 105),Z3337⟩,⟨Z460,Z1415,(R Z2487 u128 128),Z3763⟩,⟨Z682,Z1561,Z2761,Z3950⟩,⟨Z942,(R u71 Z1999 71),(R u57 (R u43 Z3015 43) 57),Z4032⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4119,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1321 u122 122),Z2359,Z3437⟩,⟨Z512,Z1439,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3835⟩,⟨Z758,Z1586,Z2794,Z3981⟩,⟨Z990,Z2117,(R u125 (R u121 Z3144 121) 125),Z4049⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4144,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2385,Z3568⟩,⟨Z570,Z1488,Z2680,Z3875⟩,⟨(R u65 Z830 65),(R Z1637 u128 128),Z2839,Z3999⟩,⟨(R u6 Z1076 6),(R u43 Z2224 43),Z3231,Z4066⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4160,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1393,(R u64 Z2445 64),Z3710⟩,⟨(R Z628 u69 69),Z1522,Z2700,Z3914⟩,⟨Z886,(R Z1849 u99 99),Z2895,Z4015⟩,⟨(R u71 Z1148 71),Z2266,(R u64 Z3274 64),(R Z4084 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4106 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,Z2333,Z3372⟩,⟨Z469,Z1419,(R (R Z2564 u34 34) u49 49),Z3780⟩,⟨(R u7 Z706 7),Z1565,Z2781,Z3958⟩,⟨Z951,Z2038,Z3098,(R Z4036 u36 36)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4132,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1346,Z2366,Z3472⟩,⟨(R Z526 u107 107),(R Z1451 u61 61),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3841⟩,⟨Z771,Z1615,Z2801,Z3985⟩,⟨Z1001,(R (R (R Z2142 u34 34) u41 41) u58 58),(R u125 Z3155 125),Z4054⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4148,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,(R u43 Z2395 43),Z3574⟩,⟨Z577,Z1505,Z2684,Z3882⟩,⟨Z858,Z1731,Z2844,(R Z4003 u51 51)⟩,⟨(R u70 Z1097 70),(R u43 Z2230 43),(R u125 Z3253 125),(R Z4071 u51 51)⟩⟩,⟨⟨⟨Z433,Z4164,Z433,Z433⟩,Z1403,Z2465,Z3716⟩,⟨(R u6 Z638 6),Z1531,(R (R Z2723 u37 37) u49 49),Z3924⟩,⟨Z896,(R (R Z1904 u69 69) u97 97),(R Z2906 u128 128),Z4019⟩,⟨(R u71 Z1156 71),(R Z2270 u107 107),(R u64 Z3278 64),Z4088⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4110 u36 36),Z187,Z187⟩,(R Z1294 u58 58),Z2337,Z3382⟩,⟨Z474,Z1423,Z2583,Z3805⟩,⟨(R u71 Z721 71),Z1570,Z2785,(R Z3968 u51 51)⟩,⟨Z967,Z2045,(R (R Z3102 u122 122) u123 123),Z4041⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4136,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1356,Z2371,Z3509⟩,⟨Z552,(R Z1475 u89 89),Z2662,Z3861⟩,⟨Z778,Z1621,Z2805,Z3989⟩,⟨Z1019,(R (R Z2164 u105 105) u122 122),(R (R Z3183 u58 58) u61 61),Z4058⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4152,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1385,Z2411,Z3591⟩,⟨Z590,Z1511,Z2688,Z3898⟩,⟨Z872,(R Z1742 u97 97),Z2856,Z4007⟩,⟨(R u70 Z1103 70),Z2239,(R u64 Z3266 64),Z4075⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1407,Z2474,Z3724⟩,⟨(R u70 Z667 70),Z1537,Z2753,Z3932⟩,⟨Z926,(R u70 Z1947 70),(R Z2910 u128 128),Z4024⟩,⟨Z1196,(R Z2274 u107 107),(R u64 Z3282 64),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1207,(R (R (R Z2301 u37 37) u41 41) u61 61),Z3331⟩,⟨Z454,Z1412,(R Z2484 u128 128),Z3741⟩,⟨(R u70 Z676 70),Z1550,Z2758,Z3944⟩,⟨Z935,(R u71 Z1988 71),(R u57 Z3003 57),Z4029⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4116,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1318 u89 89) u122 122),Z2356,Z3427⟩,⟨Z501,Z1430,(R (R Z2591 u113 113) u122 122),Z3828⟩,⟨Z735,Z1581,Z2791,Z3978⟩,⟨Z981,Z2059,(R u125 (R u121 Z3138 121) 125),Z4046⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4141 u51 51),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1373 u123 123),Z2380,Z3563⟩,⟨Z563,Z1485,Z2677,Z3868⟩,⟨Z789,Z1634,Z2834,Z3994⟩,⟨(R Z1056 u69 69),(R Z2169 u122 122),(R u64 Z3219 64),Z4063⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4157 u51 51),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1390,(R Z2433 u107 107),Z3620⟩,⟨Z612,Z1518,Z2693,Z3908⟩,⟨Z880,(R Z1846 u99 99),Z2888,Z4012⟩,⟨(R u71 Z1142 71),Z2263,(R u64 Z3271 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4102 u36 36),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1220 57),Z2329,Z3339⟩,⟨Z463,Z1416,Z2541,Z3775⟩,⟨(R u7 Z695 7),Z1562,Z2762,Z3952⟩,⟨Z945,(R u71 Z2000 71),Z3052,Z4033⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4120,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1322,Z2360,Z3439⟩,⟨(R Z522 u107 107),Z1440,(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨Z763,Z1587,Z2796,Z3982⟩,⟨Z998,(R (R (R Z2138 u34 34) u41 41) u58 58),(R u125 (R u121 Z3148 121) 125),Z4050⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4145,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1377,(R u43 Z2388 43),Z3569⟩,⟨Z574,Z1492,Z2681,Z3876⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1638 u128 128),Z2840,Z4000⟩,⟨(R u70 Z1089 70),(R u43 Z2226 43),(R Z3237 u61 61),Z4068⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4161,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1394,Z2457,Z3712⟩,⟨(R Z631 u69 69),Z1523,Z2704,(R Z3916 u36 36)⟩,⟨Z889,(R Z1850 u99 99),Z2898,Z4016⟩,⟨(R u71 Z1152 71),Z2267,(R u64 Z3275 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4107 u36 36) u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1291 u58 58),Z2334,Z3373⟩,⟨Z471,Z1420,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3783⟩,⟨Z709,Z1566,Z2782,Z3962⟩,⟨Z954,Z2040,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4133,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1347,Z2367,Z3488⟩,⟨Z527,(R Z1452 u61 61),Z2647,Z3854⟩,⟨Z772,Z1616,Z2802,Z3986⟩,⟨Z1002,Z2154,Z3158,Z4055⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4149,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,Z2398,Z3575⟩,⟨Z578,Z1508,Z2685,Z3883⟩,⟨Z860,Z1733,Z2849,(R Z4004 u51 51)⟩,⟨(R u70 Z1099 70),(R u43 Z2233 43),Z3257,Z4072⟩⟩,⟨⟨⟨Z434,Z4165,Z434,Z434⟩,Z1404,Z2466,Z3718⟩,⟨(R u6 Z641 6),Z1532,(R (R (R Z2726 u37 37) u49 49) u61 61),Z3926⟩,⟨Z898,(R u70 Z1938 70),(R Z2907 u128 128),(R Z4020 u36 36)⟩,⟨Z1158,(R Z2271 u107 107),(R u64 Z3279 64),Z4089⟩⟩⟩,⟨⟨⟨⟨Z188,(R Z4111 u36 36),Z188,Z188⟩,(R Z1295 u58 58),Z2340,Z3384⟩,⟨(R u43 Z481 43),Z1425,Z2586,Z3806⟩,⟨(R u71 Z723 71),Z1572,Z2786,Z3970⟩,⟨Z974,Z2048,(R (R Z3103 u123 123) u128 128),(R Z4042 u51 51)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4137,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1365,Z2372,Z3510⟩,⟨Z553,Z1481,Z2665,Z3862⟩,⟨Z781,Z1624,Z2806,Z3990⟩,⟨(R (R Z1025 u5 5) u17 17),(R Z2165 u105 105),(R u125 Z3192 125),Z4059⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4153 u51 51),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1386,Z2412,Z3593⟩,⟨Z596,Z1512,Z2689,Z3901⟩,⟨Z873,(R Z1744 u97 97),Z2858,Z4008⟩,⟨Z1105,Z2242,(R u64 Z3267 64),Z4076⟩⟩,⟨⟨Z448,Z1408,Z2476,Z3733⟩,⟨(R u70 Z668 70),Z1538,Z2754,Z3934⟩,⟨Z928,(R u70 Z1949 70),(R Z2911 u128 128),Z4025⟩,⟨Z1198,Z2276,(R u64 Z3283 64),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478879 ok2478879)
