import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 119860593524939) (lf 110016382146554406048989228)) (node (node (lf 647175) (lf 15301640197) (lf 647175) (lf 647175)) (lf 132504104607917) (lf 5839151123) (lf 2072757)) (node (node (lf 14429708439) (lf 868369) (lf 14429708439) (lf 14429708439)) (lf 68723839311925) (lf 6241820701) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 119860995244116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125908377215173) (lf 65428391780423) (lf 3522869))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 15906480331) (lf 61030076833839)) (node (node (lf 401425) (lf 10200743943) (lf 401425) (lf 401425)) (lf 11363446580124630417428) (lf 52232641372183) (lf 17249018041)) (node (node (lf 7969822186296669536392) (lf 126454038577176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091037) (lf 6376087583) (lf 3162383)) (node (node (lf 93469629776035) (lf 14630600794) (lf 93469629776035) (lf 93469629776035)) (lf 118210990497987) (lf 136904835916005) (lf 3293509))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 66524279119897) (lf 119311441666201) (lf 14020088513050138345532)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 1153027619828400288) (lf 1585318752055590944) (lf 3473689)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535120453641) (lf 132506789159081) (lf 3178833))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695688745) (lf 62127843418185) (lf 974947)) (node (node (lf 117110136316053) (lf 12080021521) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 122060556427466) (lf 17249050817)) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (lf 46734412128323) (lf 59930162520101) (lf 3408169)) (node (lf 15503581351) (lf 7969930299079227113608) (lf 62129722712165) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3506535) (lf 548883) (lf 548883)) (lf 1400875) (lf 5167996997) (lf 132507057823917)) (node (node (lf 1433745) (lf 868357) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 51132995625029) (lf 1135043460841767092)) (node (node (lf 10330428900450345598996) (lf 16643981329) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570810909) (lf 68725718556701) (lf 3547567)) (node (node (lf 864779649745649808) (lf 131955623329876) (lf 864779649745649808) (lf 864779649745649808)) (lf 8412670172895966150788) (lf 13208400238163494748198) (lf 3244351))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (lf 11879686315) (lf 14832738501) (lf 132507192058031)) (node (node (lf 1450129) (lf 12080021511) (lf 1450129) (lf 1450129)) (lf 846777897163456660) (lf 12618104419007622332438) (lf 136904835801273)) (node (node (lf 1270031589472165906) (lf 138548666662936) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 174826577051678) (lf 52232909938719) (lf 3293455)) (node (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (lf 127008023060679) (lf 132506789404873) (lf 3227975))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243499) (lf 14966989007) (lf 141303419363561)) (node (node (lf 29138736029715) (lf 868359) (lf 29138736029715) (lf 29138736029715)) (lf 66524279021593) (lf 136903761928345) (lf 17249050813)) (node (node (lf 10805813403) (lf 117659824472116) (lf 10805813403) (lf 10805813403)) (lf 5033730115) (lf 193520221159456) (lf 3244315)) (node (lf 56628003282983) (lf 1477224663142154248) (lf 8855486620552901755048) (lf 3391829))) (node (node (node (lf 1286277) (lf 11275378728) (lf 1286277) (lf 1286277)) (lf 62126769446957) (lf 114912858317001) (lf 1007699)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 122060489179290) (lf 141304224686273)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 1603340847750594596) (lf 3522857)) (node (lf 10920724719606218145828) (lf 8560262142083443753096) (lf 68726792478821) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (lf 11611234467) (lf 7315529805) (lf 1135037413527748780)) (node (node (lf 1695879) (lf 16643981317) (lf 1695879) (lf 1695879)) (lf 31339638579221) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 101715094462613) (lf 92369177608216) (lf 101715094462613) (lf 101715094462613)) (lf 12953559221) (lf 139103053766861) (lf 3227913)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 56630151028807) (lf 128108608413863) (lf 3440961))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 1695823) (lf 16040911023)) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (lf 12349390998) (lf 122609976533143) (lf 8255266907)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 11806208975238511067168) (lf 14967070879) (lf 3227925)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 127008023109831) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 16040714443) (lf 141303419314353)) (node (node (lf 46731190542357) (lf 16643981319) (lf 46731190542357) (lf 46731190542357)) (lf 16711622837) (lf 1794139) (lf 17181819102)) (node (node (lf 10805813397) (lf 12080463924) (lf 10805813397) (lf 10805813397)) (lf 13356277955) (lf 6778806307) (lf 3178789)) (node (lf 96218610196643) (lf 128106595147973) (lf 61030211084363) (lf 3539285))) (node (node (node (lf 1679517) (lf 12885991488) (lf 1679517) (lf 1679517)) (lf 91882494649641645491191824) (lf 1080978823360118928) (lf 679987)) (node (node (lf 10256524826167014998022) (lf 14362001425) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1540266) (lf 8389369947) (lf 3187075)) (node (node (lf 14966579355) (lf 119860189937736) (lf 14966579355) (lf 14966579355)) (lf 97926681115943859833552900) (lf 130307766132933) (lf 3326251)) (node (lf 97318121824421) (lf 58829979607107) (lf 68726792478765) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 100344827939109294114947140) (lf 62129856929839)) (node (node (lf 927837191354318982) (lf 139271) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 14832804037) (lf 206716307161144)) (node (node (lf 119309428007063) (lf 116558433779736) (lf 119309428007063) (lf 119309428007063)) (lf 12685058221) (lf 1135028616360984732) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 136353804124246) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3359043))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (lf 15906349229) (lf 7449747535) (lf 62129856946225)) (node (node (lf 3422740499) (lf 14362001415) (lf 3422740499) (lf 3422740499)) (lf 35737953542169) (lf 122060220711062) (lf 68726792364093)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 869298094524989600) (lf 6376104017) (lf 3211543)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 136904835899561) (lf 3195211))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 16040452267) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 83418980732527781374738436) (lf 10200743953) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416524441) (lf 104576584816600607743361050) (lf 17181819102)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 7181459523) (lf 3162407)) (node (lf 15503532199) (lf 119311039013061) (lf 109411845445267746617638954) (lf 3473751))) (node (node (node (lf 385041) (lf 14362001413) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 5704933443) (lf 2040021)) (node (node (lf 118208171548823) (lf 15301640209) (lf 118208171548823) (lf 118208171548823)) (lf 1392794) (lf 51133398294557) (lf 3260675)) (node (node (lf 4362346527) (lf 131954818023496) (lf 4362346527) (lf 4362346527)) (lf 117111747289283) (lf 15906676933) (lf 3391797)) (node (lf 128104984289447) (lf 120410416455883) (lf 68727060930637) (lf 3424613))))) (node (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (lf 8560118005452542083208) (lf 119860593516738) (lf 110016824881924623630434348)) (node (node (lf 647215) (lf 15301910628) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 6107586627) (lf 1876181)) (node (node (lf 7895918115861830975622) (lf 1187946) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 8389369933) (lf 3449251)) (node (node (lf 106113677910169) (lf 125358553464916) (lf 106113677910169) (lf 106113677910169)) (lf 7822338331541218279556) (lf 13208400242012121219142) (lf 3277117))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (lf 4094009381) (lf 14027432133) (lf 13503521126143666798638)) (node (node (lf 663569) (lf 10201653272) (lf 663569) (lf 663569)) (lf 11363464596172608667668) (lf 12618104422856248672326) (lf 16712016057)) (node (node (lf 7969822190145161576584) (lf 10201415704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138589) (lf 6376054863) (lf 3211535)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (lf 127007083520195) (lf 128108608659657) (lf 3342661))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 35737953443865) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 4093878293) (lf 105565196386356) (lf 4093878293) (lf 4093878293)) (lf 9445602263833815416992) (lf 193520355475488) (lf 3490073)) (node (node (lf 8412526040113757855876) (lf 138554572243056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535120437257) (lf 136904835670185) (lf 3211601))) (node (node (node (lf 1286289) (lf 10200743941) (lf 1286289) (lf 1286289)) (lf 62126769446959) (lf 7583965261) (lf 974931)) (node (node (lf 6641530511650192507012) (lf 12080783412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 122060556427418) (lf 17249018097)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 55531042021443) (lf 55531981545509) (lf 3424553)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 68727060930667) (lf 3440987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841543503907) (lf 7315497035) (lf 1135039063399366860)) (node (node (lf 1695889) (lf 1089642) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 46734814781461) (lf 8121147495)) (node (node (lf 10330428896601853558792) (lf 16644186232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11658630518499183001628) (lf 121510733455565) (lf 3383707)) (node (node (lf 864779649745617040) (lf 136353669906516) (lf 864779649745617040) (lf 864779649745617040)) (lf 8412670172896167501956) (lf 13208400242012120989734) (lf 3309887))) (node (node (node (lf 1122437) (lf 3424627) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 15906480325) (lf 16175194319)) (node (node (lf 1712273) (lf 12080701492) (lf 1712273) (lf 1712273)) (lf 1507494) (lf 12618104422856248573974) (lf 1153058409375531192)) (node (node (lf 1270064574955225115) (lf 98967321215016) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1581121) (lf 14967070935) (lf 3326223)) (node (node (lf 29140078370853) (lf 15301689444) (lf 29140078370853) (lf 29140078370853)) (lf 118211393151171) (lf 132506789404841) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 16040730831) (lf 132507192074449)) (node (node (lf 46730922074131) (lf 1106026) (lf 46730922074131) (lf 46730922074131)) (lf 12953526453) (lf 1117012018962530504) (lf 16980484285)) (node (node (lf 10537361557) (lf 119858847760436) (lf 10537361557) (lf 10537361557)) (lf 5570601027) (lf 6913040483) (lf 3277083)) (node (lf 56628003266595) (lf 1477224663142137864) (lf 9150634525732254580904) (lf 3424597))) (node (node (node (lf 1417349) (lf 12080021509) (lf 1417349) (lf 1417349)) (lf 62126769446953) (lf 132505178595529) (lf 1007667)) (node (node (lf 47830433718291) (lf 13422960712) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184537) (lf 1810525) (lf 141303956250817)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 1603336999258325028) (lf 3162411)) (node (lf 10920724715757726105608) (lf 1663051) (lf 59930565189709) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 11745452195) (lf 6241755205) (lf 1957999)) (node (node (lf 1433759) (lf 16644087928) (lf 1433759) (lf 1433759)) (lf 33538661834789) (lf 1531270608053633044) (lf 25233924214)) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (lf 12953559213) (lf 139103053766813) (lf 3326217)) (node (node (lf 3422855203) (lf 126458199326806) (lf 3422855203) (lf 3422855203)) (lf 56630687899719) (lf 131407143297191) (lf 3473729))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5436465227) (lf 1080995317645164718)) (node (node (lf 3422724115) (lf 13422878792) (lf 3422724115) (lf 3422724115)) (lf 1360022) (lf 122060287959238) (lf 1702428837122228314)) (node (node (lf 14698143899) (lf 117659019165736) (lf 14698143899) (lf 14698143899)) (lf 11806208974138999439392) (lf 14967038159) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 15435907174) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7896134315035445444742) (lf 136905372803301) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 12953526441) (lf 104576584825608357357961290) (lf 2097390)) (node (node (lf 12684894365) (lf 131953475846196) (lf 12684894365) (lf 12684894365)) (lf 13624713411) (lf 7181492323) (lf 3195173)) (node (lf 11342766243) (lf 110514274869385) (lf 59930565173323) (lf 3359063))) (node (node (node (lf 1679533) (lf 13422862408) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 1080978823360086160) (lf 13651140118577370775602)) (node (node (lf 10256777031044682629126) (lf 14362484822) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1540250) (lf 6241869853) (lf 3195139)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 112713432342723) (lf 15638241477) (lf 3178801)) (node (lf 101716168335525) (lf 12175256455500821782594) (lf 68727060930661) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 14027432139) (lf 62129856897103)) (node (node (lf 1187857) (lf 1187847) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 14832803989) (lf 25233924152)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058205) (lf 1826911) (lf 3260685)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3490115))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 5302214727) (lf 62129856716849)) (node (node (lf 3422773267) (lf 14362402902) (lf 3422773267) (lf 3422773267)) (lf 66524816023605) (lf 119311441764553) (lf 1711436586065690716)) (node (node (lf 1946378261) (lf 11275157544) (lf 1946378261) (lf 1946378261)) (lf 1153027620096901296) (lf 6376005665) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 16107044970) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 128108474212521) (lf 3244363))) (node (node (node (lf 368645) (lf 1106053) (lf 368645) (lf 368645)) (lf 16040452263) (lf 5436465225) (lf 9445818464106941382832)) (node (node (lf 83418980840616371454885892) (lf 10201735192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16711622825) (lf 122610379350171) (lf 1949918)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (lf 42336097181763) (lf 7181459491) (lf 3211559)) (node (lf 11745419427) (lf 128107132035269) (lf 109412288176133265261412394) (lf 3490135))) (node (node (node (lf 647185) (lf 14362386518) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 5704933395) (lf 2039989)) (node (node (lf 14429659287) (lf 15302008932) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 68725718605853) (lf 3285391)) (node (node (lf 35736342732825) (lf 136352864600136) (lf 35736342732825) (lf 35736342732825)) (lf 125907840311491) (lf 15369543845) (lf 3424565)) (node (lf 128105521160359) (lf 120410282221763) (lf 68727060930605) (lf 3457381))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 1679437) (lf 139104396091621)) (node (node (lf 9961593105864873607174) (lf 15435874309) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 6107586579) (lf 1876149)) (node (node (lf 1253401) (lf 16107044881) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 8389369885) (lf 3482023)) (node (node (lf 106113677893785) (lf 126458065109076) (lf 106113677893785) (lf 106113677893785)) (lf 8412634141899923931268) (lf 13208400242012121219110) (lf 3309885))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (lf 7315234853) (lf 14832771277) (lf 16175194343)) (node (node (lf 1187977) (lf 11274616839) (lf 1187977) (lf 1187977)) (lf 103916265447589) (lf 12617996332616565440534) (lf 16711884985)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472885) (lf 6376054815) (lf 3244303)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 118211393167559) (lf 128108608659625) (lf 3162439))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14027448523) (lf 1657386792527724592)) (node (node (lf 84672462880915) (lf 15435874311) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023593) (lf 119311307448473) (lf 17249050861)) (node (node (lf 6241361941) (lf 109963242962996) (lf 6241361941) (lf 6241361941)) (lf 1597507) (lf 1585318752055590944) (lf 3522841)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (lf 1477224663142154308) (lf 9150666052579048063176) (lf 3342673))) (node (node (node (lf 1417361) (lf 10201636888) (lf 1417361) (lf 1417361)) (lf 35737416605737) (lf 7583965257) (lf 974899)) (node (node (lf 7822122132367603810436) (lf 12885426193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 999920078253801626) (lf 17249018049)) (node (node (lf 4228112407) (lf 12885770304) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 59930162274341) (lf 3457321)) (node (lf 1384489) (lf 8560262138234951729288) (lf 62129722712141) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (lf 1342097980676988962) (lf 5436448837) (lf 1135039063399366828)) (node (node (lf 1302663) (lf 16107044869) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 51132995510293) (lf 8121147479)) (node (node (lf 10330428900450345598984) (lf 16912449553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11658900736126696652828) (lf 139103053766869) (lf 3178761)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 15906611405) (lf 16175194287)) (node (node (lf 1204243) (lf 12885426183) (lf 1204243) (lf 1204243)) (lf 1507478) (lf 103367511432038389123694614) (lf 8389615723)) (node (node (lf 14698127515) (lf 105564391079976) (lf 14698127515) (lf 14698127515)) (lf 11806208975238779568176) (lf 122610245099679) (lf 3522835)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 127007486173379) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 13893198023) (lf 141303419347177)) (node (node (lf 46732801122323) (lf 16107044871) (lf 46732801122323) (lf 46732801122323)) (lf 12416622761) (lf 1117012018962530456) (lf 1153060608667254972)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 5033746499) (lf 7181475939) (lf 3277089)) (node (lf 10846892702916925472774) (lf 114912455614661) (lf 9150666052578913616040) (lf 3473749))) (node (node (node (lf 1679493) (lf 12080685108) (lf 1679493) (lf 1679493)) (lf 91880723694654925561987088) (lf 132505178579145) (lf 811091)) (node (node (lf 47830836387863) (lf 14227767313) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 6241869909) (lf 1157563659344281792)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 97926090784102505085681668) (lf 1603340847750348836) (lf 3195179)) (node (lf 10920724719606218145800) (lf 58829979623499) (lf 59930565189677) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (lf 95669055742114) (lf 7315497029) (lf 62129856929895)) (node (node (lf 1695903) (lf 16912449541) (lf 1695903) (lf 1695903)) (lf 33538661834773) (lf 1531274456545656852) (lf 206716307161144)) (node (node (lf 119307817394327) (lf 105563317338136) (lf 119307817394327) (lf 119307817394327)) (lf 12953559197) (lf 995415378645057692) (lf 3178765)) (node (node (lf 2886000675) (lf 14362165334) (lf 2886000675) (lf 2886000675)) (lf 56630687883331) (lf 130857454854342) (lf 3522881))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (lf 12684992677) (lf 5436465223) (lf 1974385)) (node (node (lf 5570207763) (lf 14227767303) (lf 5570207763) (lf 5570207763)) (lf 1515577) (lf 122060287959190) (lf 2072701)) (node (node (lf 14698111123) (lf 119858042454056) (lf 14698111123) (lf 14698111123)) (lf 141300197728441) (lf 14967038111) (lf 3326229)) (node (node (lf 88255274378863047984037892) (lf 131956831289446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486430125394151096454) (lf 132506789388489) (lf 3490121))) (node (node (node (lf 237585) (lf 57349) (lf 237585) (lf 237585)) (lf 16040468655) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 12953526425) (lf 104575551798932480008470554) (lf 2097374)) (node (node (lf 12684861589) (lf 136351522422836) (lf 12684861589) (lf 12684861589)) (lf 13624729795) (lf 6913024067) (lf 3227941)) (node (lf 11745435815) (lf 119311039013063) (lf 109412288176133265261609034) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 14227767301) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 5839167571) (lf 2072825)) (node (node (lf 10268893331) (lf 14630469649) (lf 10268893331) (lf 10268893331)) (lf 12617859226) (lf 51133398294605) (lf 3219847)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 117111478853827) (lf 15638241445) (lf 3211569)) (node (lf 128104447402149) (lf 12175328513094859710530) (lf 62129722662989) (lf 3375461)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 13758980293) (lf 62129856897071)) (node (node (lf 139273) (lf 1105937) (lf 139273) (lf 139273)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 17249018089)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091061) (lf 6376087639) (lf 3293453)) (node (node (lf 11476967587) (lf 125358956118106) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 130857387475110) (lf 3178821))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 6375989323) (lf 1657386792662171728)) (node (node (lf 82814444134824463330082835) (lf 14630469639) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339638497305) (lf 119311441764505) (lf 1711436586065690684)) (node (node (lf 2214830101) (lf 131952670539816) (lf 2214830101) (lf 2214830101)) (lf 1153027620096901280) (lf 6241787937) (lf 3326231)) (node (node (lf 8412490009117514285188) (lf 16643981418) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535120453701) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 368669) (lf 1187845) (lf 368669) (lf 368669)) (lf 1071953480082866342) (lf 7583965263) (lf 9445818463007429755056)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 16711622809) (lf 121510733373595) (lf 17249050873)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 46734143692867) (lf 1876069) (lf 3227943)) (node (lf 127005338427555) (lf 128107668906181) (lf 109412288167125515646877738) (lf 3539287))) (node (node (node (lf 253959) (lf 14630469637) (lf 253959) (lf 253959)) (lf 132504104607919) (lf 6107619411) (lf 2072805)) (node (node (lf 10671546515) (lf 15435874321) (lf 10671546515) (lf 10671546515)) (lf 35738221977645) (lf 6241820749) (lf 3326211)) (node (node (lf 4362346525) (lf 138551887888456) (lf 4362346525) (lf 4362346525)) (lf 125908377182403) (lf 1062977070777794724) (lf 3473717)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 68726792429645) (lf 3506533))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 5436448843) (lf 132507057823949)) (node (node (lf 1302673) (lf 15436128358) (lf 1302673) (lf 1302673)) (lf 8855301943827497320592) (lf 1744981) (lf 1745077)) (node (node (lf 18143619768341) (lf 16107315312) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 68725718556749) (lf 3514795)) (node (node (lf 725166411895472272) (lf 14227947604) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670170696942895236) (lf 13208364209366475784230) (lf 3211583))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (lf 7315365933) (lf 15906513101) (lf 132507192058063)) (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 12685090997) (lf 12618104422856248672278) (lf 141303956185273)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 9298023808193998979228) (lf 52232909938767) (lf 3260687)) (node (node (lf 55528088969251) (lf 138553095848026) (lf 55528088969251) (lf 55528088969251)) (lf 127007486189767) (lf 136905372803303) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 14027448519) (lf 141303419363565)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 136903762026649) (lf 17249050845)) (node (node (lf 6241624093) (lf 116560312827956) (lf 6241624093) (lf 6241624093)) (lf 4765294659) (lf 193520355377184) (lf 3162395)) (node (lf 56627600613411) (lf 1477220814650114056) (lf 9150666052579048063144) (lf 3375445))) (node (node (node (lf 1679505) (lf 11274616837) (lf 1679505) (lf 1679505)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 1007715)) (node (node (lf 7822230220957683957892) (lf 12886089792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288604825) (lf 120960977551514) (lf 17248952513)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 55530505183301) (lf 1603340847750594628) (lf 3506473)) (node (lf 26940786663461) (lf 8560262142083443769480) (lf 62129722712109) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (lf 11745468587) (lf 6241787981) (lf 1135039063399170220)) (node (node (lf 1433735) (lf 16107217008) (lf 1433735) (lf 1433735)) (lf 31339638579237) (lf 1531274456545771588) (lf 7986798679)) (node (node (lf 10330428900450345582600) (lf 16912621692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11658900734476825231388) (lf 121510733455517) (lf 3211529)) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (lf 56629748359235) (lf 131407277777063) (lf 3408193))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 8707854109071898132676) (lf 16040911055)) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (lf 12349390998) (lf 122610110881943) (lf 8389615707)) (node (node (lf 10671579283) (lf 109962437656616) (lf 10671579283) (lf 10671579283)) (lf 11806208975238779568160) (lf 14967070927) (lf 3195157)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 127008023044291) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 14966972619) (lf 141303419314385)) (node (node (lf 29139004497941) (lf 16107233392) (lf 29139004497941) (lf 29139004497941)) (lf 12416622745) (lf 1117012018828214424) (lf 17248936159)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 97322144410151951708749891) (lf 6778806339) (lf 3359011)) (node (lf 10847144907794660253702) (lf 119310502125765) (lf 61030211084387) (lf 3490133))) (node (node (node (lf 1417373) (lf 12885426181) (lf 1417373) (lf 1417373)) (lf 91882494582086001678942224) (lf 941365585509941392) (lf 811059)) (node (node (lf 47830836371475) (lf 14228267092) (lf 47830836371475) (lf 47830836371475)) (lf 9150449853405299277976) (lf 6241869901) (lf 3162371)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 97926681079912863791333380) (lf 15906709733) (lf 3309867)) (node (lf 10920724719606218129416) (lf 58829979639883) (lf 68726792478797) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 7315628109) (lf 62129856929871)) (node (node (lf 1695919) (lf 16912523388) (lf 1695919) (lf 1695919)) (lf 29140480991253) (lf 14832836821) (lf 206716307161144)) (node (node (lf 101715094462601) (lf 109961363914776) (lf 101715094462601) (lf 101715094462601)) (lf 16980123837) (lf 1135028616763637916) (lf 3195149)) (node (node (lf 3422871587) (lf 131955757547606) (lf 3422871587) (lf 3422871587)) (lf 56630687948871) (lf 130857454854310) (lf 3547567))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 15906218149) (lf 6376005711) (lf 62129856946257)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 35737953542185) (lf 118761685827734) (lf 68727732019293)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197630113) (lf 1004422578034032798) (lf 3162391)) (node (node (lf 99517145063587) (lf 136354877866086) (lf 99517145063587) (lf 99517145063587)) (lf 8486466157489772093574) (lf 132506789388457) (lf 3162443))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 11745452199) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711688377) (lf 104576584825608357357961242) (lf 17181819102)) (node (node (lf 14832607389) (lf 138550545711156) (lf 14832607389) (lf 14832607389)) (lf 111063963566275) (lf 6913024035) (lf 3326245)) (node (lf 127005338443943) (lf 128107132035271) (lf 109412288176133265261609002) (lf 3424599))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 6107603027) (lf 2040037)) (node (node (lf 10671562903) (lf 14630920282) (lf 10671562903) (lf 10671562903)) (lf 12617859226) (lf 68725718605909) (lf 3227907)) (node (node (lf 2214846489) (lf 13422641224) (lf 2214846489) (lf 2214846489)) (lf 125907571876035) (lf 128108474179749) (lf 3309873)) (node (lf 101716705222823) (lf 12175328519692063703115) (lf 62129722662957) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 14832738507) (lf 61030076833871)) (node (node (lf 270353) (lf 1187975) (lf 270353) (lf 270353)) (lf 11363464596172608782356) (lf 1761367) (lf 17249018073)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980091053) (lf 6376087631) (lf 3326221)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 113812943986883) (lf 132506789404901) (lf 3227973))) (node (node (node (lf 1237127) (lf 3162491) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 7449731147) (lf 1657386792662171696)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (lf 66524279119913) (lf 136903762043081) (lf 1711436586065559612)) (node (node (lf 4093911069) (lf 136350717116456) (lf 4093911069) (lf 4093911069)) (lf 1153027620096835744) (lf 193520355475536) (lf 3408153)) (node (node (lf 8412526037914533249156) (lf 16912449642) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 40136939708425) (lf 136905372803241) (lf 3490125))) (node (node (node (lf 630829) (lf 1089553) (lf 630829) (lf 630829)) (lf 1450033) (lf 5436448841) (lf 1007735)) (node (node (lf 117108525703317) (lf 11275477032) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 122610245001371) (lf 17249050865)) (node (node (lf 4228128799) (lf 119859653066816) (lf 4228128799) (lf 4228128799)) (lf 55530236715075) (lf 59930162520133) (lf 3375401)) (node (lf 15503515811) (lf 8560262142083443769540) (lf 1941613) (lf 3359067))) (node (node (node (lf 385031) (lf 14630821978) (lf 385031) (lf 385031)) (lf 106114751766697) (lf 5839151171) (lf 2072789)) (node (node (lf 14429642899) (lf 15436226662) (lf 14429642899) (lf 14429642899)) (lf 35738221977629) (lf 8389369941) (lf 3350935)) (node (node (lf 4362346521) (lf 117661971955796) (lf 4362346521) (lf 4362346521)) (lf 117111747322053) (lf 1892455) (lf 3506485)) (node (lf 8560118009301034123428) (lf 113263389532354) (lf 68726792429613) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1972365cb1111fe1bc433a890b0d02238c33e88fb0cfe23bc3db88e705760bec36486cb161e20cc380877914ce1f24418870b1002240c2a680ab0152022c04486d50da6184c31985850b0619740e28b1311d6170446f81af0546034c15582b30232236a589c369072623cc29588f708ee13b42474b118de219d4485868111c61edc47386c90cfa23ec58788350e06208441987010fee240c2a6867f11de02a405286d30c26189448385e10c7e2bdc2b4826b11d6068c46f85b103b20802533c6650d161a3414f829d11fe23cc06981af11b6237c07d8a66961f0aec34d47b78de20c5c3db4b0b8e2a01823dbc7b70de12bee2d485ab11d6237c0d78a248f6f02a405386e1067d1bc6481885d0136243c3568afb11de1a0c34388fb11c615342f48b0b106220cc3858701101a1fdc42386bb0d7a13c4281850505f60c1c03087150de21edc17882090bba175c21f83f30692159a586c0a9014e0ad419c4b0b8d0e238c33c8b0a95f7240c48784ff15f61a1447186ad0152029c58688330e02211c35d86bf15ce178c17d88e7120e1b9c19f4b0d8d0a238c33b8b0b92162c2634d869305760afc34588e711be2c1e47f8b0383b22b5a57dc90f09fe240c35688fb0a9a17a457d890b0cf6238c35d884b0e061f2c3fc8b03160b2bdc4754b03897e132447988db160311d457fc0d309212bee487890311f617a42a684ff0d5a1aec423884b0e021c0c41987f915ee2bec4754afd8c4a195a57dc8fb01560294349869b0ace1a2c346835911fe23cc1d484c107c6236c57cc5b10592237a57bc3690acd2bd6528856695e70d641f146ef8de21bba578c39309452bbe11189ee95d72bac41d4aed8cba241a575ca5309212ba615d834111cd2b9e18086be95cb034c14f4ae386d2159c3fd848e95c319840d78adf148a15a256fc66501a606bc15e82a095bb21043db4adb86a610741c44ad983b20812314c62903ba165a56bc2d30555189e1d8862695ab10a41c14ad388520e22568c06500ce02ac308865c8a270af4023810e8a23144c28846d98c5a1b62567c3a70b292b3616a82ac959712f425b4ac98b52165a563c68d0d322ae43b24ac585060cea561c2bb14d92b0653c82a2957f281c3494abd8a361b523d9c8250f65189e3138594957722242f488809573291c4194ab78e161f4c2514ab5838a0aba559c0e905591f5e41b87d69563214c3e94aa384d607ba54eca270fe92a5e3468a6f8aa629761c9858290cf297444880e914de0b0454b886f004e0094433866505421de43808a5990661a6a433c2ad05a60acc43381c514b12a5e1608a9d004e00940118665152d2a76160802500462a8c5534a6f81d221ac54e8a5d11220b1c0128023154e1c1e3a1870710761a6a16fc2df14dd2a8e3a1870710761a5a395c029004a2a8a37fc0850dfe1caa54bc2a10ef21c0439f8aa694bb03a454b8a5c955f11942a34a879002214c3d64a5d81d229740bf867b10d62a1c33a8894950f0c045434aad8f9221243f54aab8ce2124a554c2fb06792a9e0bf810e954b0d441da4aa389fe1252550c13505f1181e3038074953f20f40f587698e121da23b1c8370ec52a6654c86be953b296c4374a9b8052009c51b4a99939e1dea54bc2b505592a564e787ca9527152c2c14a918a961622547c1d90b2d2a360938a7895172a043b04a8987521652543c027004a008c08782a315061cfa542c7030fd92a0e4248778950321243fb4a7f907629f63f9874294f71c0c41a474790821d1a53cc2fb05e529de1568a75866a0bca539c31705e529c63788747025129be141834094db1a3434b47658052009423a84928e0b1c143b24a6b85a60ac2534c6250da5299e0ec82b294cb0b4c1564a638d7e29864198a5f9092211a52ec86f05ae0ab2514c029004a28a252dc2cb05592966013802303d61a6451aca350ec91e06384878094af0ba4141820494ab18943684a538e0e1f3a528c4930ff71fec41287cc949f0a84526c7cf14971fcc3bf4a498f5e291e42487c8948b27f43be4a3f8a9628fa521c5831483289c4184a3f8052009c2b58a070d3128f641a8837104128ee29584b894730e442c14a378a9615aa51ac82510711d76417875c94670714518c0e9056528be0e282b28f6b1c1c3da4a2d872e128c221858294570ea42cc47a9905e1ea2293c68f08fa149c1cb84a2864b0b2c1924a2988ee124a502c6250cb50d0e5028778864b0c941a14a2790a62002512c3690ad5288e2a58568944308fc1064a1f869210241f9836f143b1edc420879c943718c422a8098943315342f085d6942f15342f485d4942b2114509c8531019284637186d0941f07140d04a0d8d920bca505c20f05e9282631586df0da1281e3fb8a05909220ca501c825100d274e4e9800a940314d436d49ff826a138a4fec7050ff527ee253849113f31f4c38587c693db002c0d889ec8a23144403a49f78dba1b52391c7230e2f018437ac6f50e2d27d630a858493e71bc406686ef8dde002a4f8c0d513df002c4f6c0610dde27ae420871493d3084417849e593ca1c824f3c6dd0da5279642087c093c708bc17849e186220bca4efc5f313bb0c0435e49db875212ca4ecc68f0b05275e1cf89d587fa0d5a4e9c0850de6210c39149d18e4602124e7c7031095273616c8122939703ec25b49c98d161a524e3c1d90b31) (ReplayFast.packedGroup 6 0x1afc54684d6968f0b0434b4b3382fe150c53bca850d3527ee1648b3311bd20d637086d48fe31fcc3f847f78d5a178c35d479587c223aa3bcca150bad1c2e00d81350f2903864fd80e1173d1c0e10a82f08e032e5c2a1449b964e242a070cb87010e227c5a388e70e02038452d810301862782070c701168e239c5c388f30d1a126c48389fb0a3613ac05380a501c20b8409284c5171d1c065a388e709d61fdc5cc88330e02211c5d088350e061fb43bc88310e161f4c5c388f30d1a146c04580870a6e150c26d890f11c629dc16a88db05e60bec35f86690cd6129c083829e94ef243c05480a7068229dc19c4ba191c62e644198701108e20c438587d3168e239c3fb890f170e23cc346851b09d602a4053808b010e0ad437885370672136c53bc2fb0d7e29dc33480e9094d2e665c38b9911e52d1e5c388f30d1a2e84423870110662d1c47182bb0d292d1e5d088470e0220cc5c388f30d1a126c48389fb0a3613ac5c08b5714da23ac46d84c5168d2d6603380630a2d2d1e1638b5911b603d40708b4697431fdc487849b120e13ac5d086bb1747178c4814ba18fee2e4e5ca890e8937146c3fb8b930dc6242c37388e709d62e1c479868d16ae236c043808b0a6e136c4fd80a7014a2e8424b849b02492e860328063059e0c9c1794b938fee2e1c47989fb09d62e4c5cfc67912152e4e48780ab01521a3436986130c4a2e4447f89030d5a2e4c32e85df173b1aec5cdc8470e0220cc3494b938d5a1a345c98b998d1a1a4a5c9c83110661c2c3808801108e160c35d839317252e5e55887e8972b1ab44814b938bd223ac2da88fa9723189447f855312051fde5c389fb0116021c3fb4b8f970223aa5c6ca2710892076429881c9717150c35f8b8994be1faa5c3c9fb00ce018c295867f0a2d2e1631986d2970718542a9858297032da4542869296ff17844814b7d8d9618fa5bdc10b01d212da5bcc61512052dde18e82f0959703ec5654b7594d223fa5b9c1af14452d4e05480a716a52dc61ac83e093f7019c03189fb0a5614525b7c1af0ad52db62d3865a96d705fc2a14b6988ca14fa402c83710092d9e0d7829d148a28925b2c0fb05aa048a5b1c0d315d72bac34c4b61814e029415a82c111b62d7e07d812293f708044fd4b5d8dc22d6e05480a7068127e6347847507260da425189f9091d2d6605380a5056a0b1c09188da96a70c5c19f43258152029c19249fb96ba23bc4798b53121627ec28d84eb16b6239c5ac88db16be29b441987010f922ce40698a5b11c52d7e05480a7056a0d025acc68d014e02945ac4b5b8d1a029c0528b5a96bb23bc4798b5312161a344fd851b09d6029c052806700c6146437088e716b72d5c46d8b598246047415a80c70d2e2ae459c4b57858e05fc34b8543150b2a1441a4aa3835e2a8a5aac26b03d92d4e03380630cea14625a8c67b11c527ee477851b09d6019c031851913f62d3633a890a93f723cc0748475014e029434689fb094e031c3e98b4d0e16238c41880d311b6049415a8698969b03a447984750d1a129c3e9870b0f8e20c42478359168e006c07a88db169a23ac1b48b4f8d0a23ea5a6c8f30d1a02ac052808b113e0fa41f083b915f21a625a3c0a7014a021c44f8b47020527ee23a868d13f52d2e55888309693085417c4b47859e04925a2c26b0c7d2d0e1b4848e968311d41b484ff091d2cfe23a848e967b1b8c36a4ad98152029416d8ad8964f0b5c5934b3b8a36184c3684b3988ea124259bc1770a8d2cd655f85688e2b01841f98add0e292cce05480a5056a2b62598ca070ad12cbe0ef859c8f2b0ffc27447098e121e52596c47509fe124454a86c0965705fc0844b298d82273e4e787f8964f02a405386e506812c96232863c964711943224b21940a23fa58fc68b0d252c7605480a503b207f258cc6ad16312c6e1b385668df711fc377430f80c21c6c37d8783061d2c662f486bc962f11e423d89ee962b15342f5836b0acd2bb605580a90bbe17845764b118a9a2bee2f0856695d305ec067810894cf002c3ad86f390861bca391c723010927ae03089eb0eb1281605580a900ce01943128a050c22195a406c223043a0cca3fbc50d0a6d1ede29586da8de302a40538ae88d97184c369420192061bc433a86810cfa242c47188fb0f6e239c15d86cb14ce23fc3458699106220cc385870110021fdc406820111bd2036345854d015602a40438063035e288c2ef85e1120e1b7c32c86cd0c2616140e282f30daa0acc06184db026d0806378868111c619d448587b711ce0aec33e88fb14ce23fc345869910661c043fb87c910621c2c40089030a9a19fc47780ab0152029457d85850b06071440686df1622080432e81a30bbe288a406c6f10f6e239c3658a6711fe1a04471867512160aec33e88fb0d161a64418870b1002240c2a68afb0b0a071441987010fee203433f80a9014a022c04489070c66178436d8569034607f458a8a1904120bc258ac6b111ee14ac16c84cc9627129c4794b118b821b7c4758b130da92bee30986150da61b7c4834a05815602a436f8a0494cf240c33e88fb0a9a19fc477868111c619d448580ab01522bec58888330e021fdc5334b118d02238c33a8b0f12152bee2a680a9014a068c0d788df03b208042d585b1120e23ac2f08af7140e2c22533c5690bbe17844838afb0dbe)) (q (ReplayFast.packedGroup 6 0x182005c6fd00151be637c800a8def1bdc00547438a961d0a516c68f14592d8e1608b6297d3152c5f44ae985722ba2568c0a915a12a5e30a8a96947f1a2c51f4c1985da306a609c2ed18252f9e16a8be68db31b9c36c46f1856a1bc250dc043143509c6050827084df02841374181813e060206cc02501b1036e01280da84db028413641b3804e06ca0dac027036903ce01b80f281e300dc07841cd807207320e7c039039d0e6601d8398873b00ec1ce439b80760e6a1b7c02906dd287e0148a1e86db00a41b6404b8046012a024c0230091119e0518466809b008c02640d7804a035a50bc6ad142d2f961158c1895b302ac5f24aa580862a9256ac03115a92b4e2d78ad8944300c45694473815611ca1dcc04307710ece02183b2876f010c1db43b580860ed21c3c031070d11be055846e88e302ac23840e3805a038a072c02d01c9039e01680e6850b02a4142418b814e062a028c03d00a1014e01e8052843308645104187814e061a081c03f02050e0e0188382850f02a414341c3805e070a0c4c0a70311078e02081e2871300c41c4438580620e121c5c0310715070601781c0837b00bc0de41bf805e06fa0ddc02f037505a605381689033107440c4adb80622b6a621c1570a3231060398326987f0ec42ce48258caa112c32e4813904a204a423c8470d2d30f602781248ef720dc3bd4c3b9066203e424880e9873083c12e4847908e20ca61bc17105e530d60a286be8e431c84042422f845e08521b8c3c907960d1c1b84c338a0a0c2435f4c31819e0c2414f471d80c21f9c38e4c2f88fa128a616c66d0acd30ae3568c298bc61af2613c4f11301109e32a84270cb5309652f87d498471c3c379c6f300151e863f387a08deb09b403086f50ee93086030836d0e321e7e417879e983f0bec1784c1d8bc2261a60dc5c309921aaa60cc19d0381305e027811a982b067c1784c13809e13240914c118d5e303e27886ba908f212442386bc981b170c25f86aa9817119c4f2c9e5010930261c6880682d305a40a4818694ff29fc0864c0794821a4a403c45907c11f4e47788b705a60ab415581d50fa6201c4c5481d8c7a200640e8800900f1b9460347d385a60aac0ec8985116e1f4c4bf88ef03aa0ab408080990d1607143498839104a201c2998c08980f1b4c36a845702e602623e9c2d3055607644c2868b03a607540e282ad01d21a4c41c8831104a214c40387d3180e05bc17982f906260852603c8b711de02646038c098db6184c2c28553130d301e28d852f094e301623e8980980718fc35e860d94be207a304c3110671181e30486068c17182c039860c98031ab450c4bff8d5a261a5fec26d010a1c843b947a590821e925fdc1d905552fe60ef82b297ef0e4c3498b4b09552fd642587ed0a0a1afc09f854297e7096410a4bf18cbe19ac34b834305392fbe2918547086a128a5f6c33505552fae23286150bc618f25f4c68b0d2a29042c44be781ee0ab25f2c42708dd2b8e2a58ae2905320a43394be38dc629a25f0c62d0da52f7e23b8b4297b31b8c3694bd78a6a1b5254ec1af153a2dca5e1c8d301312d862a5854d13651c864208720953b291414e481986a60ffa3a1c583153a159a070c51517861d0c27580e1120e243c485868d16c1038647f80e117791f2642088188a2b23ec5eb80e11786242c28a88ff0e8614344778475093e1a3405580a509d62e843e4835906d2133447583e107d2163436d47c98e86145428688ef08ea2f0c485868d0156029c05284eb0d262e84419883106b20da4424885311d61f243e98491018e08041f0811d071a2f625eec08501e21c9c40d873a97af14542868bc30e8613ac485820117ad2f6e15a8b5c8ff7123c3fd856a97af23ec5eb88ee97b303a42544bd78a9611d43468b1f174220e44188359104a214c3ca88070fa6162451984a897671a3c5d94bd586d20f14524ca49091d2f4e424884717a3240c5e7c6ad0bd21aea5e6c1c50b112f2e13586448f2b02ac052838d07261e525e4c5f306d22a5635d8a95091d1f2e41b87ca978f1fec2b34bc397862f1633c88ee978719d40338063090e14623fcc8370ff11d0e3a1890b178603844fb4bc38e86242c03180670cf214625e0c54b16dd1ec641b87b08e871d0c4794bab815602a42ef865d0b3e240c2f488fa8e871d0c48380e117562efe36f86d497571d0c48380e100c6019c28c8bbf107220944038bab0c2618945c888ff0d16160c1c6849709652efe349868b11fe2ef631286da977728bc2c4474384021d0a44fc54b0be62bda3a1c743121e227c47f868b09d62d865dd8692913f038425a80fb11b603fc2598743121e218444f84eb075e007c5b0869b177720cc42488470fee240a5b0c2b516c20b2447188df036e2c725acc0c305e51d0e07085150a1a23bc5ac883b0fe61d0c25a80fb11b603a441a88e702fe0b1c08480d317731a044714b8796f2160a5acc69b096a20d407d8b868a2b018c03385150cfe2d625dbc583176b184c36d4a558dbe29525d9c4a30b062ec650187d8975f17a44814bad94c21a6a5d5c0e10db52ea636e86d0904720944114ba787262e9623283c497431a4c5cfcab9091d2e6e2d9865c94970e3425947cf8f9e292c14f4b998bc22e5e2a685688e4b1c940424b8f97361fda192c2c70582239c19288e2970f236c16388e6951b) (ReplayFast.packedGroup 6 0x1d2692c55105121ca24f6c1a913d9348e0e282aa9a430c1c2ff86bc9a3f1544144879a9a3b0b441554d1780761c5c68b4a4d853e29342484d1b8a66346631786da9a2f110468ac16713a1344e0ec82db04053446619866b1861343e064828b053d343618082b90ef61fe4151829d019e032433782890ad215ac2fe85ff06be27ba4fac55313e9342e00a8017007d3426051809d079623a2683c47709ad32ee33f8cba86870d0c14f4d058cf219dc4c14d03908a1e5c2694d0187a20d441c24b99835e2e6267fca4d092533f6411863c99f700d401c88c1035e07aa67cc0a30142190a67bc03b006e12a267ac5530f3533ce03087c493e727cc5854cf186d617d463944f589ea123a677c2bf056e25a2676c0d3092533ae2c1866d094533162328b6908be151c2828cc499d31fb45fa845f1615339e2fd86bc99cb1f5c3e58c81020e2ce2671c359167d33865c486ba99bf0b0c0bf833099bb155c0e3858499b70d4c20e838499b305d43f8854499af1c4438c4ccf999e0f1266ac463082a18f2669c477091d33460be81450a852b9615e8ae488ff11fc25148cf8146233a667cab10f59333623e879a999703a46404cc988ea128a663c5ad15111fa63cb87e8998b05dc3914cc3888e11c238dc71b09c133064de854d135d05062328b690282151a230c4610bca18f23a6c047078d1c6e0b884e68303060438d874c997f151c2078542997b07842ce40c1829603040714cbb8d0626c265cc5a3151132de0d282a0996b17fc4214cb391c6004c00b80150fe52c5e64483690bfa069c58b848e984f13fc6134cb185aa317244cc3f50f7a018444c800a995f059c29189d0995b00544144c5398a60362655c84f0fe2150a22fc50308bd32a60578481094d219e012802310ce042a653c679116932961c0857c994703ec0904ca193161a0c4d74c9f834a27ba05bc481016e129a64ec47b019a124264dc54d12a1325639089d118de326c64a8aea993703440658b0b06c21bca64cc5510a9e1bca64bcc6f15fe325623c847b0de5324e3bf8a7d14a61df43d989fd01a6011c1b48c890a2614f41e54c9181aa033458587190dde1c440e3804b03d5323e07d84c1075212da646c1df076231e2645c09d014207ba644c369091e19b45124c878e4227445858c6f06d61252642c47b019a2baa1b0c47906c2123a641c3690929098631f863d04c2233a640c475094d31fe0bc832e98fb11d43944c7b81aa0a7a63cc0170026010263bc047079531d62fa84630c7931ce0d7856c98e3113c40c4c6f8a0213f438b448b854219b4245856a98db06940d58b16949f034c5278afe98d711e423d86ee890b121437b46038c06018440b4c6991fa23143914c67897a319607d84b498c707240e389d298c313bc22fc45f0a7d317e0ba833e98bb03ec1564c5b937611944bb4ab7956e20c262cc3931765315e398874898ab0df41ab4c538e621c62628c0a3013e151a627c9910a3a267247bc8f7002e004c00a87da989b0dbc00587a2989713f4624c36b091d311e4a5851d129131164c0851d12fd306e23e84a697ef2fdc16282bb12552fde49682bf12852f9627889a491af14cc29a801691a7112422983e6919f118c22e8722919726544cb89930d5a18542eb43d987b20f7432b48c782e204da461c25904b6068245fc1dd0b3922ee2d4859488e7112423948b78d5e1ab44d048b389e22682457c6150ba922ae5b085e90acd229e41387e1114715342b34897912e26ec2f489ac913b05cc08148978bc617cc4d5487f81fe0ab2430c04300821672424c19d1091216e16e891290af0b7448f485382fe0b0c1994849845606ea421c1ad144521063458bf6803f223c00f483790f620da417c877105d20b6438882c9057225c4154829912620a2413c88b104d206e439881a8fe721b43f947e790ca1f9a3f2c8870fc91f8644187e08fbf21a43ef47db90fe1f6a04cc86101311efe42f87be807b00ac01e403390b200ca3c6c0210f1920fe0178be480a300ac02840538056014a025c09d0095012604e8048809b0274026404b806a012a024c0350091013601a804c8133216c04c4017802e026200ac0150131004e0098098803f233c00f48379176007a417c8b7003d20b6457801e9057235c00f482991a6007a413c8cb003d206e459801e8fe722ac00f47e79146007a3f2c8c7003d1f86461801e8fbf229c00f47db917e007a3dfc89d003d023e047801e811b023400f40438086007a020c041003d00f601e801e806700cc00f478d90ae007a048c091003d00fe01f801e80c31e34030400b8f1a002a3b8c78d0ee11d5e3c687568e7b1e3439e47138f1a1c4a39ac78d0e6902163f380848e37206c38d46fd90361bf237cc81b0df11bde41786f68eab20bc3aa4731905e1cc2388c82f0e211ee642187b88edb210c3b6475390861d4a397c8430e5d1ace42086b28ed721043b5475990821d6239bc8410e6d1ca641b87288f372124414479990921f82393c8530e4d1c7e429871e8333214c0cc479790a61f7a05ec79701791d163cb874488331fcc20c434f8fe60d3a3a7c7f30fc91cb63f987da8d6720fc3594673905a19ca394c82b0ce51c9e413867288331efc20c434f8f360d3a38fc799069d06663a78198817b1cb405e40858e52021238dc7270109018638f80608e331c6403046fd8e36))) (q (q (ReplayFast.packedGroup 6 0x19ec3f982b7057a20b44328d4901f621ec3728dfb957a320434788871af21b4a6fcc36511060044006800f1a261f942a58a810b7e170c00f887306d2159c6fbc5e1104d344e015802f0b5e344a147cdf1051e20ca6f8cb1f110e0ad4008800f001a2fec15687df05921a4c432868d01f620da147c36511060ad40168011001e00340178df11bee21944188ab1056a00b4008800f001a00bc6fd82a90fe60afc434828f0cd619a46fe8011001e00345fd87e51bf220ac6dd88269bf337f41568ac59ad235ba147c2b5001e0034008802f005a0aa43f982bf10d237f45238a8106ca220c42f885900422fec6fc87e50cde19c41458289051e0a44511856b0922105c1b184ff0a021bdc4158719158a17dc00f4dfd8d162fec4434dfb8022003c0068ccd062e20aa6fcc36511060044007800d17f60ab43f280fb0a9621ec23a879a999b0bec1b2888309fe1afc361865f0cd617cc44786e7199937de15a802d0022003c006802f058e0b046e0882c9beb11d42544df397f621a26f8c871057637164368681055220ac17d8dbc9b8321b418882a886cb0044007800d0cee20a46e286931066297c008800f001a19f44158365003e1a0c43b84ff1b813716008800f001a19dc414868b0d1a221c41b8dc5056604046bc8def8b3a12c436d4dc5801a0044007867710521a3441b868b110e346c0f080990a6a040436d8c9f8b2612e21b2c36510f60044007800d0cee20a43418877193e37bc3f2868b0d2e20c45588475005e00c44198a5f1b8a21c46f9857d0b6a21cc578851b1ba71b6c32486d49b8b0044007800d0cee20a4341887706ca21ec64f8def0fca1a2c34b8831156220cc52384750cfa20ac34287f31ba613fc57f886505aa0ab41558d6f03c6146c36c436586ca327e008800f001a19dc41486850fe60aec15f882d1ba621a21b2c011001e00346f8882d1ba61f7c33b88291bde1f94345869710662a0c52f8a471b8a1a0c43b867d10561a143f98031005e30cc27f86bb190a177c2be85b510e60d94658886486cb1a0c43b800d001e004433e882b09fe1a143f980d315fe1254338847906ca327c1504df19b8a0044006800f1bde1f9434188770cfa20ac34287f31be220cc52f84ff15cd3716006800f002219f46e2882a9be7003400780110cfa20ac34287f30bbe2774356888a9be30044007800d0cee27244144def8022003c0068677105219f441586850fe600c4017859f0afa177c44586ad1bda21c415d89dd109629ec53688370c4a165c0f08627140202626f6c6e714d137ae15582b305aa040a6f4c17f01a604226f3c6d31bcb096c0f14de384d60c046014de18dca0a1a6efc6bd1bbb297c3c74ddb83c60aca6ecc6ad0d7d375e15582b301f60bba6eac6e70da5374e16985b71ae13746008800f001a373e30a88269b9b185431f4dc9849637226e5c197031e0a724f5c9eb03993726120832c9b8f0b341554dc58d5a209a6e1c36915ee19b42494dc18fee209a6dfc2fb0022003c0068dbd9632209a666c6d30daa360c6b18ccd111536ee3568cf49b7313dc35786be9b6f11dc27b84909b6b09ac23286429b670bf40d5829c817b033405e4d47823a351c25a4db18b56165a6d7ccd7009135e63178d789b5b297c5734c9f90be216401081ab193d31ee17f8c7a9b5700c4016849c9b530c0406984ff053e1dfc3bd8a53109612443348ae69b4f096417c4da58be61b0a649c0d31925368e37585bd0d5533fe0d78cfe9b4316fc6b84d9f8f3a1c3402580d306d936760a1800d001e0044415832b10be21640108227061a1e1438e84150ad615442a786ef0cfe033443b4d9b8bfa31cc20986ba9b3302c40944ce7860e339a6cbc549021e11940264d9581a6217c0108b630926051c2098783861a1bf43c14ac58dd22b126c9c43f1b230d241f9430b8dfa1e0c1854d8f8e4e20c26c6c31705e1362e12a82849adf03a407d8d6e9b130cc409f832c9b0f10342078b3e9b0b051c0a18b389b070044007800d1b0315344134d7f84f209726bec25f08b219126bdc51d16d135e631880989aef07541584d7583620bf414e4ccd8022003c00685350a6221ec3ed86b11999157e52f86bb148e1e6c2af848e9ae300ac0178d709ae706bc598cb310d2935c614182069adf320443d4d638c5a18ac04c4cf1835e217c42c802119e2358c5124d6d8a9e15443774c93835e324c150428780d600ac0178203040e094c1434d6b88f611e44f64d698a3620d267fc369144a0a843368cfe9acf0044007800d0b4e16fc3f28bc10fbd359613581e8994700b40158ca29ac7153c2a889ee9ac30e4c4ecc55313b1357e092812102d60622661c031005601b41f28cc307d135760bf8b011ab72ab42a14d5986d206bc3fd4d578dca20b26aac6e50da9354e6708b689aa317cc00f4d4f86d60d8c4f74d4d8e4e21126a5c44f09cd3526016802b030603dc08d4d4782da0622578c68f15e1276630a89d89a8b17fc18186c2972f06c45cb4d4380e201bc3084bb18d1e12a45d8858893a70e541cb89d299db11d467647cf88ea034c3e784929a830be411683269a7f0bcc11682f89a7b18f451e86949a77091c0ca820c9a7309ac3214d3786020adc0d78d2e9a6b2d14699ca81103d34c6182817b066534be3fc877b1a5b15a4695c66f053934a6204836c9a4f138c2748157083e) (ReplayFast.packedGroup 6 0x21dc19b8829022a007c34d88331502297c08d887313e621b4154868105f620ac2f98d9e823721c4008800f001a0cdc4148361022a0a1c3ef828f0d3620e441188311562379443b8d6f10f61a3423a811b0022003c006801f04d60d944418031005636fa6b7c011001e003400f826b06ca220c018802b1ade36fe1f184591bee19126b7c36511060044007800d071a0ea43f282ab038a2fa255ac45907c504560168011001e00340178dbf05521fcc08a88370022003c00683371052379443b8871051e37c4156883b14fa37a24f9c3610022003c00683371052379443b8871051e0d94441802b005e0da434d88331502291c54189f310d2080c0ec87e50a962bdc51281a9036238440698dfb10c904566df800f001a0044017802d05521fcc1b083371052379443b8871051e00ac23a8a6d106620c45408a4715062ac408a887313e621a410181d90fca0e4c55a41159bca21dc008800f001a0cdc414828f14da20c455884750d1a0d8408a811b871a2acc25441158022003c00688290d1a127c43b8031005a00ac1f183e508d6133408a811b01ee35bc04c851b1c1b18b436d4ab58d1a0a3c1b2888309522fa40748ab49b7f36fc36f82ad0da61b540b98d629bd30044007800d01d203ec6f487e69b8b17a44454dbf801a003c008882b066e20a41b288831be220cc52f8dbe86c30044007800d066e20a41b28883051e00b4017869b1066297c1b08dc48d6f197c33486b71741367e57b86670d790d861478011001e003419b88290d3620e43d9870510662a0c5238a8106ca220c6f2887710e221640108e0d111e367c43485c10b5621cc3f283690a96159c51282250352384406680d301aa384c208841706c20f2c377870d0091384e42f885900421c5c585870f0dde01241c783c69c232a0c523885f10b2008424984950ce231ac20b8c7b1615367e1b2888310be2164008800f004200340d789f3103616a43f28b73146e0dac1b18c8905160a2437786f719220a8c17e82ff0e3132461b2888306c60dac0d7885f10b200840698d9f192208840f74c8986ca220c0d7885f10b200841508db301a632424f9c365110606bc42f885900420da45128c8918e619b433785510a9e105c2498c7b1b6627ca706c28f0022003c006833710521a6c4198a8106ca220c70687df1c1f2e644134e0d851e0044007800d066e20a434d883914062fec3f282ab0d160d94441854b0022003c00681c51b9f373c2c24337801e0034008867b0fe60d944418de510ee21c4016802b1c1a21945a083370992045443d887302360da407b867510560c0427f8b3f0f96212c6d2888f0dc6358c3694e0d801e0034008867b0fe6379443b8871051e034c0bf82ad01d2042439f8a471c1737e4704c675105537e627f8df89c0f12fc700c89d0da937fe13188ce9bf336a43388afe9bcb19e4008800d001e20a40068011001e1a1c6f88de51be719fc4154de5801e003400887f31bca21c26f8c28f0d353796180836511060044007800d179b20cc52f8dbc900f11f428e84a6822b0454156433780d200b40158d5e851f0044007800d051e20bc33c88290d0e1fcc19b82bb10e10cde008800f001a0a3c417867910520ad434387f30582219415f886906ca220c015802f1bfa37c43f2854b163e2f3441c8a03066e07f40e28589100e131425e8873072621ea403c36511060044007800d051e20bc33c88291be21f9458f883914060ad434387f3057e21a46fe854b005600bc1608865179a0cdc0fe81c50b120e3441d87f1006200b40928ca31b5605d443d84eb07261524403881a866f00b40158283066e37940924df1856a0044007800d051e20bc33c88290d0e1fcc15f8df2979b0044007800d051e20bc33c8829056a1a1c3f982c110ca0afc4348365110600ac017854b163e1a2c41c883b14061fc46f884c5097a3794439887b05060e4c5e681fc9be30034008800f051e20bc33c8829056a1a1c3f982c110ca00b401581251b5605d42758abd0a853796008800f001a20a434583651106152c2bf802b005e131425e88730b8a21ec1c98bcd04050a3e147884b0fae29ec6f888931bca0ad4008800f001a37fc70088689bcb003c0068011051e212c53d8df1112619ec3f987d70fce0ae46f2882c9683130c651428f96821f54007800d00220ad414788930cf61fcc6fc8871056e0ae443488651c03344c3f28e011bf6170c40d4dfb86ca220c2a582ad055603a407d81c510f611d41c98bb09bf32d043ea82b5051e224c37282ad01d237946a480fb1bf621ea6f2c2b505560ab4372800f001a004433d87f300d21f9c15e88691c0207e41a0816b030d2d06007800d00220ad414788930cf61fcc5a0882d0dca0ab46f287e7057a21a46fc81730da9379615a800f002200345a0882d05561b946a48df90da635e60078d791bc9362e6a482ad0dca01ac35581150da60d046b18d8a9bf30ad40078011001a2d0441682ab0dca075436a86d308ae02625a0ca47001e003400882b50cf61fcc1b28883056e0ae443488651bf237843558c190cea130c439882b168221ea702c4ff167d3806008800d001e0ad45fd87e5055a03a4700887b1bc21a3c701cabd190137863718de09c030ad415581d5055a003c00680110cf61fcc07d81010fce026415c85331aaa20b26ffc2b5055a03a4007800d0022)) (q (ReplayFast.packedGroup 6 0x3427f8687105d01ae1b28883035e2a045418b73146e0a8c150822705fe0d82034c0690022003c00687df00da21c42bf806b0a5607e436a86db0c26358c6bc801f056603ec3f3811b01320bec3edcbf305e1046e147836511060044007800d0f221e4c53d88230d362d1444985f30dba20aa04cc011001e00343ef885304d6223c0fc8d630db501a60068011001e1f6c2bf802d051e01a40fc81370236026443682d10d0220a4415868b0d5e29e442340998022003c00687df06ca220c04c8a4516e5046e00680690afe07e409b8011001e1f6c016828f02361fcc04c877f1506294c419869b11260b7433c87e710ee227e069847709da124208dc00d0022003c1b288830d02046a04cc011001e00343ef802d051e0d94441828d035e026416e86790fce21dc0698ac086c30d94441885f004210541b1828716150266036857f001e375c0f1825705f101b61b288830a9600b41478011001e003416b82cb05a620a43f987df0d1635cc0368099106d07e600780930202376a08ac101056502661b288830022003c00680990a56045204cc36511060044007800d0132046e5a0882a813301a40068835118e29ca036c36511060044007800d005a0b5c414868b0a960b2c3f9828f05a61f7c6b981af163e20cc5408a37082a20c4558883914061c1454182d50fce217c010849f01321f6c036866b17e21abc150822702863674585409986ca220c008800f001a02642988115906a1b5441586e71aa10266008800f001a1f7c1b288830a96040c15981c51af216140f486d30c721b9c447406d86ca220c2a5847d1a3e1e6c145851d094e03b42bf885f10b2003c01084a7094603a44e982b3047a078a016c1150022003c006802d055a0aac08d81f9105237c44188ab106c201b436986d502e635e2036c1c5051e0d94441803100560044007806d001a1b9c04c87e503c62fa404b838d113d02666618031005601b40f080990db6164c317889f88e20f8a04cc0e90022003c0068173095e227c04c4361822a0044007800d005a046c0fc88291be220c455882ad01d20aac1b283610dce171c0f0858f0db605cc04c8d1b113f14bc43d87db10e71a344034361822a003c016811b03f20aac1b0888f0b52379a1b0c2ab06ca18d42e3858f0da507e600782ab0dca07e42d68de683f31b94156800d1b16381c355411b855a00b4006811b1126170c6f08c19181a380208dc36511060044006800f022a2fec3f2802d0236007c2a582ab038a37f46f88839140637442c2411b8b8235c2017c173055900b608a828f06ca220c016802b0022003c006887306c220a434d88331062291c558889f10ee0da408d887b0d1a2cfc265802f09fe21944158ac50241046e439889f10ee0a3c08d8011001e00341b088290d3620cc08a89f3194607e2017c36511060da4147869b1066291c540811510be2164008800f00420034017882b0d021fcc0698dc3092a124c20b85010cda35ac51241f98022003400787e700d20ab41558101030e00bc41586e10da60d040fc8d78805f297c5238365110600b4008800f001a00bc27f8ccd19060aa406987f293e7227c1b082ad01f6133a44fc28f02360044007800d06c220a434d883314be04544f98b7d055a12bc1558365113d2df6007800d00220d9433f882b05562df435787db0a56227a5bec00d001e004433f882b1b5613ac1b288830d762d062f4882693e72acc08a89f31a920044007800d06c220a443d868d051e046c34d883115620aac40387db0022003c006882910e60d9444f851b0a5e210404c81e1110d27ce006836102360d9408a82ab055a227444fc6d50db61b9c2c785c486c3046c4398115051e0044007800d06c2222e33c882e86c30d94441800f001a004433d87f306d20d843ef888b13e61ff4529889f091d27ce1b2888306d20044007800d1ace0cdc639801f01aa03342fb8cf086c30d94441800f001a00446898da10fca007c232836106ca220c1b4800f001a004433d87f30ffa294c3da83c5072620dc5a087e701a6125444fc4ff1c110d8644f8e08866f06bc67f866f1449046e439811b11260d9444181150cf221dc1b4800d001e004433a882b0cf61fcc1b087df035e0a3c27f888b066e1fea445c3651106003c00680110cf61fcc3388475192620dc5a08864866f0d9444183690cda123c3e689fd066d0d861b2888300560044007800d005e344c6d082070fca007c12f86e50cea19e441588770be6227c540881f16f9046e08a828f06ca220c0158011001e0034017869b1072280c08d88691bfa080c0ec8d71038a1f9400f854b1b9d046e08a802d005e3704439811b051e0d94441869b10721c144198a81022a06bc19b888b06c215a2445c365110606bc4398011001e00342ef888b0bd220ac37489f3110e0ab415581c503c207a412f8825068205ac04c49f386ca220c6918be9077e07aa1b0c3651b06220a19bc365110606bc008800f001a36042b5428790b2008414582890ddd046e008800f001a0d94441801f051e1a6c4198a81023620bc3438e0f0fe5046e147836511061a6c4198a5f148e2a040168011001e00340178369023631cc4368681055220ac17d8d9e82370d9444183690022003c00685f30bee20ac34087f3035e28943368493019a03546784115851e0d94441802d0022003c006802f1bca) (ReplayFast.packedGroup 6 0x34046403f801a00fa048c00d01210106006804080870034021464b801a2182303c00d0c0d1446006851080eb003403a406981a605fc0088069021e325c387804c89430e3423a80ab014a291c250849311d6144e1ac820107c112865238b3908ea124c1b488fb09fe19f4487444185a62d72215c79d06dd0d2e52f879b0d7630cc1a5850309fe30821b2c42b07090d3e67e8838851f17cc51141ad886e345204cc3010d8501b61b5836313d900c62548441094d00b60d681a713dd00ae23a8493035e00441b182a1054619bc1458d850ad21bdc113871880430034020803f056500460d482890541003e55c8492801b0034008800f06ca220c016802110ca0b3c3f982d90fbe06bc16a887105ba20a4147869b1066297c540802b110e00c44478a690dbe20ac1808dc503f100c60068011001e0d94441802d0042219416787f305b21f7c16e8829051e1a6c4198a811c1d0086018886d0d020082035c6df0da50086008800f001a00c4436882b013201b4018886d069e1a1c43b800d001e0044415802d059621c4182806b051e0b44414836511060b343ef869b1066297c5238a8110be216401086bb0cce19a42b485670922069c1b58363019627ba036c00d001e0044036882a869f0034007801110560a3c016803110da0b44414836511062f3434d406b851e0044007800d005a00c443682d110520d9444182cd0fbe1a6c4198a5f15020b2c43881ad00d620ac2ff830303f31af4067c6670ad101ae018868110d900c6008800f001a00c4417806b019e212c1a781f910e10d3e1b28883036200b41478011001e003416b88290cfe20ac143cd21060e2fc2067c02d051e0044007800d14f607e441682d70d3620a2035c00d0022003c018882f019e01aa132c16f020507e6006800f002200c441780cf9be60d944418011001e003418080cf109636f2067c1f914f600ac443828f06ca220c008800f001a1a6c4498d131a6e1f7a035c28f0022003c006802d105a0b5c414836511060b4c3ef869b10662a0c0d78031105e01ac15080cf01920044007800d105a37cc1478011001e003401682d710520d9444182d30fbe1a6c4198a5f150206bc42f8859004207e42b486670aa2153c6cd89ee83f30034008800f00db0d945a0888280d70a3c008800f001a00b441682d710520d9444182d30fbe1a6c4198a81035e00c4417866f0ad22d040078011001a37ca018c365110600b41478011001e00340698031105a0b5c16988290fbe06bc34d88331502291c5418adf05420a8c33786710ad2124411386b91b2900c6069836511060a3c008800f001a00c417e806915061e3c419806b0fbe099442940318656034c1b28883051a0414016828f0022003c006803103ca06bc177806d0fa21e0415183011c11046e1b48a51066d01b61478031065600b4146810503ca0bbc008800d001e382a018c28f10d201ac419883b14fa00c2035c011001e003401682db1be220a2018c0d306ca220c42f8021148e2a0c03582a118f606a408d8a4715020d9444184931c2230b2015c02d051e0d944418011001e003403688710056079416d82d9059a20a43f387f3163e20cc41d8a47150629f4018887701a601a403582a1001a0044007802d00560b343f9806d10e20b6c41482d90fce00c443b836511060a3c0f28b1f1066291c41d8a7d1506034c034806b18f62a042a581a903f238442b341f986ca220c42f802102370dac1b487170e1e0134553406b81a60d94441885f004219c4249836b06d20d8c143870d161601340bd810e80d30bf40d882a280630d944418011001e0034016802b05b620a458f883314be0b343f9806d10e219fc41583011b7900ae034887b0d1e0044007800d0fbe01b44388365110600c40158a37090e11d44f9806b10522c7c4198839106220ec54087b315621fc408d87e7099a05fc0fc881b069e128c6048546869f0044006800f06ca220c3ef806910f628dc0358829163e20e43d989f310662a0408d87e703f2206c24384cd0afe00c4015851b0a3a0d3c1c683e107ca171c327864b0da101ae034887b146e11d43478011001e00343ef806d10e200b414782d105ba1fcc3f380d302fe01ac39f87d50fd6144c40d84a10d5213fc41586dd15791aa601680310056128c2a3838d08b20f8435483e2894301a443d8011001a003c01682dd0fce28dc16887f301a60a3c036887102fe1f7c035873f021203ac076847506ca220c2a588030faa28b40d7868f10be21640108d5d0ff612841b18c630b1128de008800f001a20bc33c800d0022003c41787df00da21c4016828f06ca220c42f802110522c7c4198a8114be2a0c33f882b146e041416787f3035e2dcc18085fd0bfe0a8c5f8829d18660a2c6294a37805a1a1c17749f380da21c4016828f0022003c00687610e0a20e434d889305a20b743f987e701a601aa08dc365110601a443d868f0022003c00687df00da21c42a5802d051e0b7416788290fe62c7c6b981af106628dc5128a8302351d361b08c8087ef09940d681e886c3146c36d434f80d221ec23a836511060044007800d0fbe152c58f8839140620c45588a2d10662a0441d868f051e217c42c802109522fa42c180ed01d6072463189d106c60d3c3dc8567081617441fb41f987260da43a6411b80d610541b18c91050e322204cc011001e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a045b880e111d6126c2c888f68ec730b4247449b86ce242c24d80e111d604142ae80ab014a27ec3b18625120e240c34d8833150208046c08b1086cf0d9c5a8476381560294033859515120e8c266838907d10d9e24d80e111d6157405580a5120615343b1890b05820d9c46f85b1140a241c34d85e110662a042b382011b011d8e2ae80ab014a019c2d682011aa20fa21b3c2bd093623bc07088eb06ce1ffc4fe878110722b7c34c449b81c223ac0448087011619e4485890311ee32dc0ec88df0d0e32cc57c8367835e153405580a9173215a448385df0c4a16a432b40e181c229444838a671216126c473836715a6237a2b2c36909fe2b021b3c17f08ca026c42e82c3008e09ac2b281ed0ece1c143b18a7d0f6a1e4c410810f18ee0f244298cdf0c8a190c0a18367044e093c68b449b8936299e528890708ca299c58b88e717b61b8434d883910462dfc365863c962f29444838b7f14a2241c232817f058e1a6c41d87f10a8e146c41c8823176a18f2533ca51120e1a44232890f0be6299c47386ed02fe0b1c34d88391076208c3f8863d1676151a533c55d0d220eec5288a6716061732533ca51120e243c2f9846513f61a6c41c88230f6618f43098595071a0f240238a8f11bd29462ae8a5111be16ac5024a5194ce1e2448586e711ce0b1c34d883b14fa20e4382883314be291c540817f0dbe243c070804707ee043408781eb015e06bc5288bd10136217428185050dfa1ccc06d4a519136026c42e80d109fe294458b86ba94cf1e244858625015602a432d85ab11be0b2457c80a90156189432d85ab11be19642ef8ca30ad22bdc53388ee95f327f4574c8390d35299e0d7868711c51e263718b6c8eb715440c78568839f19d448740e195f223ac070890b164e2b4c47388df039e184c312890712061194135854d0c8620843fc84851789073e57c88eb01c2242c56988df008e2c9c47381c50b3a165c1c685a7120e11942b283c90a361ec45d48821121e17cc5e540e1996e29640e7808b0112021c3ad88e7038a0aac1658cb3035e32dc0828a811506038417d8335062e34ac534890f186a15a2070c2b30aba15fc070808700c6022c03382f316b204dc081852b09c234cc1ff475b95f223ac0e78047196e07140bf869b107629f4518810c8787299c0e641cf91be07140e78ad711cd073e0458089010e237c6c18cb3196e2be447581c50afe226c42e817f0d3620cc41d883d150229f43f88709056603a4084810d15d2032406988ef1b0a092c0e7875b0eba32643c483c302ce0ca21e1c09b10ba151c65f83c30e3206c42b54d8582fe0cbc180867f121d360e0e28dc6996f0ad41648cb695f3071447bcd8312162be46c1890b0d3620cc4188a811562361451888f69b0b2b245b8c90701560294481820116e22c4247bc55d0afe038404480870116019c1c683a9074623cc34684ab100e146c47b83ff09c1360e56489070112021c0458b2715a616b447388df0b2e09ac30989030bc218fc41087f905560b445cc8cb29b030d641f44d798bc218fa6b8c54d0bc22cd2564c625159135be05480a71ad70b4c19c4d67859606f26b1c1a316691e863d087769aa30f9c1a883888acb011c161817f04d611942a387ed0fde1d8c3d8882303de31dc2b28b229a97088411383328823105c20885489a931c5c387804a9a27344c0e04d33875e08042594d278a96161268ac2b91bf1344e05480a5040e066c1024d0b86aa0ed257ccaf913f533fe23a8ba08a130c1428486be99fb029c0528063024a048c05f80e690b3098c42c4cf38bf609a431f479585b20ab208ec831156220cc523868b014e02943ca8b390952031c074811c96db02ac054862516d933c60cf82f899d71d8c0f74ccd81a60a8a5cec5f31739110e5d18906886f10dc221863c998701340874cb797f6237a4e3c5a5138d328e2a6890283f716742ca81fb0b99324e0d78cb299230da46034c8d856607ec1564c078d26281c2b54a978d16301c54b4bd3963e2f4c4194c89972a1aea63cc13505ed314e2f48568986b17cc48343099506297c18482a317e230d2604ccf308cd2fce3e18466958317cc5608566952b178c54a4b5d8a3614745ae4bcd9bba0cba5bec4ff0fed2d7627088f6968704d42734b4197d613fc40f8a5f0fed2b8e23283690c7a34cc2b34ac589fe0da457185670cd22b064fe884d0d752ae605480a7067d2ab624d88e68c130a2465b41f188ce151a0dec0a9014e18220a5c1bd029627820dec68500de0b2c15482ab05e20bcc0cf8149037a07c419c4aa78bc21752528c669168521ee3568a5f148e19a427f848f193a035443d86c2948b0c6418d8074946f289c5588cea8a5b053446344858bc22bda098c52d0262138a216c42d02ae01d2241c483090927ce3fc877b1a5615aa4f6c5fd1635117e22f853f0a86116c09f872291271b84447c6310da515b601480270ad9221e1d1804291072a0c52f8a4705762b9c1808099193a19ac3568bf10d6e31ec43dc22500da105403088170c0115862b08d2a90ef1a545038b1090e3352c271486d81aa21a45568b388fcf236c00a801700261f9a434c17d0a02150a432c15501c5218630a895090bf1b5444e82b290b309a4391428783620a1a23fc34708fd00360068d268ff70034685473f801a3232354c00d18f1023e006808e811b) (ReplayFast.packedGroup 6 0x236a0dec68d18ba23ca089c6931215033e07080650c6a1bb400888db05c206f2032c907121e2ebc07086e711ce242c06786931066297c04480870116019465983011632240a032c0e11216033c349883314be20c455880650c92004446d82cf0db62944156851b0cd203a407d8b12819f019407086e711ce242c32f868b11fe16ac46f82c5064a1a6c4718a8910650196485855d00ca1a2c5904065975e242c07086e711ce1a4c4198a5f00ca237c162832511c623dc5e840658022236c2ae80a9014a019406782d91a26081a067ca5f1502004446d80a9014a0b941038a510346033a070c90b01c2243c089826f11ce1d8c46f82c514ce1a6a544ca5f14a1299e5d7883314be2e545284763975e004446d82e514ce20cc41c8a5f1406294432f86671ac61d8a533c01111b61a4c58f868d11fe23cc0ec80fb055d294635d88f789fe1a1c4774763814a02a40fe81c5163a23fc36986131a4d044e4878baf0022236c04d8089010e21740458cb30de2044c4738301064a237c34d883310622a0452f8a83156207e44ee8099034606c432f86670cd219ac27584ff0a06141403086fd0ace0a7c47787a30e660d6406380d9093a002405784bd06da23cc254839311fe0b6458e4325860206bc69b884b03f227744fe865f10721a52089c01111b60b545ad40e192160c9447586810226237c0458089010e32cc07089070de21a6c4198a810ac32e6448141138022236c16c81128aa3291c54087628227022c04480870d0232cc37885510cfe044c52c44a183a60aaa089c0c7011602240438cb30de2004446d88ef19fa130408988f3055e07140ec88ff09422fa22a8c08b0112021c3408cb30de2004446d80a7014a305c09280e9098a130434d88ef11e620c43468ab11c0514565a58806864b242c070890708ca157428a80111136026c044808710ba022c33f868111de32cc1b486f1161220cc41c8a81148e2a0c3d983cb064a177c2fb86cd05f6158451281af03520124386870f18d631bc247432586d2004444d885d15ee31cc6e185510a9e01240668c2281c32dd43458b1f106620e44188a8114062ac407088eb0afe19fc47789030a9a157428a80ab0152029404480870116019c340820119660c941c6849b0742160c1c4861307d219642e085df11ed0c9605580a507ce0f842e0835916de237a070cb1f10662a04481854d0022236c0448087011619fc340820111de32cc67e8a25035e0b6446f4011864a243c5d780e111fe00444fe8839163e242c4268a510d7613fc5e24a5197260c96528801113fa20e407088ff0cea242c19289c894a300444fe883901c223fc52886dd163e242a528c01113fa213441c80e111fe0224043808b121e2c7c48586e30dca241c473867b1966277c15c866b1b522f123acc2fb1a1d09be1888ab884870cbc199824304dd034653c829e80231d6448780d10022241c07088ff0112021c04589030bd21ab433c8687121632cc34582c1108e0bec18088e70dce2ae23acc67f01a31574068851511de004448380d10dbe038447f854b0cea242c192868b0d3220cc54180ab014a1d644758a510ace08041ac83e90b82237c5b98bb894a3240c36f8089010e022c2ef8aed0d9a170434082fb11be32cc0d78ccc8eb323bc008890701a21b7c07088ff0a9619d448583250d161a644198a83148e0224043808b15ee0da42ef86cd0d020bec65980d315560a7a068c8ef0022241c07088ff0a96243c06886e3175e144c2de8b048a27157456840d191de13fc07088ff17a6242a008c0d101c223fc2a58513121e17cc2b3828f0c6a226c04d8089010e022c33c8687121632cc3ac8b1f05822dcc0d886ed106620e441d832b14be2a0c41187f11a22299c0088cd508c6104c30e861b0a9219140bb8bfc91ef2dcc46f40d191de0804289890f01c223fc2f9854b158a23ac27f856706c60dac1ac828f113602ac052809b10ba0f841f4838d11ee242c3458b1f173a20cc41c8669148e297c50184910d86162406580d10eb62bba47bc089010e022c2e1867b1926237a3acc0e111fe1a2c289890f0d2620cc5418a5f0a9617cc2b3828f0112021c0458cb305820a1c0d487590132140c008835f14a11d660458089010e32cc289890f01c223fc34586931066297c54182c11a2217cc5b982871072208c2a5856711ce299c00884130d860bec55c40118a26243c07088ff0d161a4c4198a5f15060b0468882871072280c2a585f30ace026c42e80610f46004447b8583068e0db2008c513121e17cc07088ff16e61a2c349883314be2a0c1608d1110ba026c14380610f462c2c3ac828f035220e4501854b0ace187430d801106da0d1c0e6858894cf1a2c2f9854b013621744f6846516461c5c69e87750c3a09b2528c89b0136217415c83011a1e34444f74513969a19fc2894a058f3a27ee3ac81cc91ef038447f868b163e20e45018d271046152c57b863d0c7e117412080108a2723bc07088ff0a9602ac05288f713f62dfc289856693f7038447f854b11d6121448148f781c223fc58f883914061a2c2a5838d170d004607088ff163e20cc54180d3002220ec53e8a470d16226c04d885d16e6288c0d88c97192a1c3c0bb8cc2893723cc23a8367871a0224043808b11e60ee4251835516b9038607088eb06ce242c24d85b10b52237c164869b1066)) (q (ReplayFast.packedGroup 6 0x24243328db318f626f413581af0bc22e643ff8a810ed2207c0f78bcb0096118c66b40ab935e06bc332865f0da6184c31289bd13822e643fa87ff14261e0450c829d0153082460f40a783ca1a044aa867f131619f44d782ef124e1b8456f8a690efa26f44e089fd17310226008868d0d1e26dc49f80870b6216642cb8a1b01120acc364816f05e5029615a868d093e1994330836916ce1f3c0338926813700440098017002a192a045c011056a1a3c33186770cf219d416886a105b61a9435182dd136226344dc8957128224a40288adf01a61dfc08d8a5312fa124c1ac83e50113004436a86d31436164c0b982b2810f24fc0ec89b680cf0b7416c89330d1a24fa031c0150d51011e15b83bb009607bc3828ae88023022c42e80870112026c44d801111f6011c47585611966018c33e86770d06243c48588ef04de0c0427f82bb0bbe07e43c8884b15ce1a6432f86670cd2068c112869715d620cc41c80d5148e21ec501848f0bf20d6438b87190afa1e1c3cf85bb0b460dbc46f88ff068e09ac2c48333065a07240bc832880cb1d143e84063955a004447d80630d0623ba031c8e700ca237c0318441121d018e27f80a71066297c031808b0112021c2b08cb3002223ec02388eb0b7602a405282d31ade081c17d81a305c1018e27f808b0112021c2b08cb3014e20cc52f88311562291c0338063090e1ad428c801111f6011c47585bb015602a405282b505822c3410288db05f6076467e81bd0d7e1304334849b15e6123a053c01111f6011c47585bb0152029405382b5040a076458f88fe814f1a5c3458b0680cb022c04480870ac232cc47382bf023a0d9c4878b0904de177c03288ef09fe022c04480870ac232cc02388eb002223ec05380a51066291c0e7857d06b2033c59f80d311e6236c2608b64839f011c475801111f602ac052857b04020fa208ec8e7002223ec02388eb0b6a241c08e801111f6011c47585a30b6a022404586e11709033e5418a470116022404385611966226c04d885d0926125433884fd0a0231b415040478c0a144c023890b0dc6073a023c6050a26004447d80ab0152011c34588ff0b3e2bf2023c0cf11ce011c1ac801111f60224043808b0cfa1a0c3428693121e23bc659883304de13fc35b8dac839f004447d80ab01522e6a067cb270996243c1378443019e073c47140cf819e243c265c0110cfa23ea1c7ca3d0d35033e485801111f6226c05580a9014e026c42e826f0bbe033c48386e70de2196432e8bab0d36184c5c885b711fe20cc41c890311be1a2c52f8a83140617c435685ef19ba160c619838f07262c2c37788f319620cfc3ac88da808f011c00888fb0cfa243c13785df0afa068c34188ef09fe19dc485808b0112021c3428cb3015602a4584883314be1a6447384cb120e1b9c32e469985760c045f88ae6808f004447d80470cee242a023c047002223ec2cf86058996241a1b3c36711cd132e00888fb0cfa047648780cf974609ba023c04711e623fc0678907152e240a067c01111f616dc02388f311fe1a341dd8089010e022c06785611966047434c42e197e21afa08ec833148e1a44479801111f619f4341890f11de132c27f84751602047446d40cf91be0afc16288e31ace239a023c01111f6033c48385b30b6e242c46f8047056a0b241704047808e15844714047819e241c00888fb0b66242c2cf88ff0d1616dc46f889b0136217434c8833107220ec52387b3140629f403288ef0cfa243c27f8883190a239c65888db0c0a034c0238aff071a043c33684790b120f240bb845b18c5181647783bb11b6133c069804716f5144e00888fb0bbe181428940cf819e242c008867711f5033e00888fb0112021c04580cf14f61a6c2b08cb3057e1a4c46f868b0b4a23fa2b0c011169d144e137890e819f004447d867d019e2e8c48740cf90421194137863d0c8a243c1b3801111f6239c13588df0b4a033a1b3c6e116a509be03288ef09fe07e44258c8883f3004447d86771216022c04480870d0a32cc53d8b08839f1b9c137411381ae315c094406580221a0c47d401180ca19e4032867b002103862a58ac4819f2de447f401180ca038436e890f11de13fc3718907039e1b9447380cf0022236c0448087011632cc67e809905da212c69b88de81c30194089878911fe152c07085130b7a23ac48780cf03f22b1447741f98cf20192089c0650cf20384487890700ca073c0458089010e044c65980cf0022236c4778cfd09fe0ad417582ed11ce237c1808099035e34bc42541cf819e019400888db098e130c26488ef11e623ac27f847506d22f242478667178d044e33d806481c319d403240cf80ca2ebc0e740658022236c48580cf0d1a23cc07d80e100ca1b8447386df120e0224043808b02260ad416782d90d3632cc46f8839035e09ac3828a2f03d1044e00888db121606f4067c0650022236c06781130cfe080467e41138d020192067c90b01c20194349883315021b7c483801111b60224043808b059e0b64659856111bd0196070801111b6019431a86ed05aa022c0448087019e32cc07080650c6a1bb448785f31216004446d855d015602a405380a506720bec0de8113106620c45408a5f15621af436181f90cce19a427584ff034606bc2b388ef11be0d641038763163a17141b384c507c11d8e00882e198ba) (ReplayFast.packedGroup 6 0x13c22c89410a7e09ac15b8ceb0fd9052623b84ed0a96243446a838d0292266c28e886d1766128c3ea87d71502291c3f68b3f193a14fc03686371445052623b84ed096a31940748148824b19d437186e512d61a7c350869d0cf6255c33c898d024a14ac4d3818905591e260bf8d5b15fd062623b84ed01d231740a4c92915fe019429641258a3619dc33a89b1138625ac33d89570cf226344cd878912fa0ab4074817319021f543ec87dd1502291c54187050e8a14b4494885d024a06240a9814905e5217615b89410556013c0ea88d30379049642e80c7187a04944a08045154521760b9899b08ea243446a8895092213b427e89a7005614bc4a081bd0d6f0754155452d81a60ae4595418b8312062c0a8804f024105560aa8326823b14b436986d50c26115c31686b70cea06f40b88173023a0ab4416c2db05f2067c0f147cf82e61e1a35bc6750daa1adc29a81bc8f1311d41c9836908ca333c578452d8cea26e44e189bf0c2a1b4c36a84570c66096412d811d0daa14ac15982f105f203fc29647638a661a961d284b2837b004400a8017002620aa08ec0110a3619e433a898d133611d44dc86771362152c15582b305b61a9435182dd00a2227462c801b12fa0ee41f283e708460e22044c6610cbe19e433b86750112047435b899112fe266c3b1845308ae112436984ff0dc61a7434f89970aca06f23b1c0890cea047435b899b0cf225fc33b89910cc2197c36a86db0dc61a7434f861308aa112c3bf899715c613fc0dec96f037a2b0235bc5330daa1b6c34f84550965047604486650cc619e433b86750cf61adc37286a10ec61b6c155811d1362266c4c6895712d614ac3ac8c5d134e075449484ed12820b0c0d78a4e823b004433d86770cf2047404486b70dca1b8c34e86a105561d8c36d869f0cc2197c156817300c6075444b87891292254c4a6894718ba12c42b284ff00a22b044a2835907c91e2633286790cee1e2462e87cf125a24544b08ae112b51f3e3328679105a1f3c498482d8cbe277442587f90cee2dcc68283010cca197c4ee884b0ff21dec5b98ae5123d1f3e17089108f1326444ae899712660c042f982b715391d8e35b869f0d421b9433286790cea19ec367876305561e1e12d80628ec71d8c3c3899a8ec71d8c3c3c10109691d8e4bf894912ba0ab407b82e112351ade33c86770cea19ec36986d50d6e26444bf899b12921d8c12d877f00c605cc15682db05ba24cc570891a80c70044031477f8bd226523b1c0110cf61adc4a48675133619e44bf867713221b5436982ab05660b6c16e81731266217c48d801315c218b444b46b78daa1adc3acc0110a6a235c00a801300411ade36a852b0da6096412d82f905e2053446380c305650476044865f0cf219dc33a8985132626e408e86b70daa146c29a852b09fe02ac4cf862d04b2225c35d88450de31e5c683812705f11ade08e86751372199435b411d8cea26e404489930cf2261433d894f0cca1b4c37286a112c60b8462e89208113197c33b867b0d1e022408e894f13521bc436986db0dca1b8c3508963136a0aac15689df0be605cc42580ab03aa34dc49c46f18d1e19e44c2867b129e047404486650d6e1b5437889b50c5a02ac0b982ad05ba0b5c49082e112c51bc634780890cee26a433c89850cf6253c2f9868f11fa231433186610cbe13fc35d884b0ff21f2c2488c9d167e035403685688d6f19e44c2867b129e1b94350896305560ab4170825b124203dc05546a9858a2cca302c5ed172d15ee2f98c028ac31ab454a402d804e00b2036c02700d9144e01d89d2899700e4631449b8d1e28da223c2bf1ae5060604f8180888722146344441858e2cca1b3c54d154d0b8615c8da884df0adc6d942658a9a12120d6c0a3035908063468c8083f70b4c6bb41f9869234a20e7c44d1a15047633b868f135219e44c280890cc6197c08e845508ae112c31589b30daa26d434e869f09fe2f2454a8975037b0d641ef411d8d1e19ec4a78677135219e44c280890cc6197c36986db0dca1a74371869f08a611244b189b509fe277c5e4884b12ea1f2c67183de819f0f9422383e88157004400a8013002e1f92045c011002a004c00b882c81131a3c044808b0cea26e400886750cf6255c33c898d0cee26c415682ab17f607840ef8941015618bc31286a9137e270c07b85e115c224a2055c0110da61b6c34e81730b2a114c35440a5959e026a045c68d01121a3c4db89c5014a25a4045868112aa19f424f82ad0556021c67780ab019e283408280a781860992052c01111261b8441a82ad05561b4c0b980a68117004434689c50d02255433f898b0cfa26bc34789b70112198404581af144a1ffc3b4878115be249c0528be711261b8415586d3014f077c31786a8814b19f44d7868112aa06bc4b48cef055602ac0e286df03d209ac4e0408b8d1a1a3c4db808917f624fa044c68d0d1e127c04589b7138a19f433f8681135e262c4aa808912f6029417d80a7010e019c08dc2f3056605bc5ac8102814f19f44d7867f131625ec1b4868112aa0ad433081af014e289416a87fd150225a43da881f01561b7c4e0846504d60f14321838d0c2607ea044c68d0d1e26dc15a83bb0112029c08282d512d2033e346867d135e1a044aa867f13161a3c4db80ab0dbe2704067877d13fa2e644de40cf9122))) (q (q (ReplayFast.packedGroup 6 0x1b6c15982d911392ab62a68b190bd21de2216c6d30daa096422b801280230044216400d802200323fdc0110ff51cfe008873e802b004400a40138022004a00bc011002d235e00888d68c0f004430345118022144250dc01114350146008805080a700440294075802201d2555c67d0cee2712553c11f12aa1a144d74aa388ea363c5364a9d8022018c0098017002a010c2cd4a9585b22d7a287c0110a1e142c03a4a8988fa14745784a6785762722528cd8f139129162a68c52946f0b6462e4a198572343a4f8c011002e32b24edc0110a5e14c45e149d98de61c5c144826e93a70044522490f8a7e3344604490b89fe2f3a483c1790a4a32aa1efc0110b5a0f8c1ef84c900a1240e37688ff8da61e1c15948fb8c1a18f247bc6ed0da923ce17882590db523be07f82b291d7024c04b83b30036040a473c6310db5238e08f89550d1a25240ec82b31a36040465986311bdd226e2cf859682c7136426981631b311b4631586d0823f19ec08f895090bb11d45e446f182f2233a08fc67b10ba047c4a9867512ae19dc4a685e91136115c3168cb30a62252c608867b10ba115c08f89530c5a32cc298894b0c2619d44ab8677129a17a42a686ad109a211440986f111bf08242eb489b8cf6047c5ec895290bb19ec08f889a90b707842cb46f18cf219ec4a3885b0a3619d44ab86ad0de1216e33d867512ae19e427f8946823f237c08f84570c2619ec33a89570cf2251c33b894d09fe21745e78631109a32cc40981711802082417c411f8cf619d44ab8677129a19e44a384ff179e213c3f8884b0f9615343568565128a18d44308949023e338c42d4861897e218211fc4ff179e21344098c011046212c3fc85e90a9a15a431e863f0322117411f89d10eda086246fc8df10bb19ec33a89570cee25344a780890c6a10942f4854d0d5a21ac33c89471152238c4a2885d09fe2f3c5608403109621341ac83630ff220144118813051e349c2c1863f142e30040d18193043607141c681e707d608240d0835703661fcc3a880ad0ddd238e33b867b129a153433a89570d5a19e42b2894691bf1b4c33b867b129a153433a89570d5a19e44a3869d0b2a13fc2b28bcf128a213c66387f1023d236e0cd8d7f0385231e11a82f090f70b5c155485b8cf219ec4a3867512ae13fc23a8677129a2cf44a9887b0daa1a7434f83df128a0da42b08950823f19ec33b894d0cf2251c33a895709fe25245298b3f06d2251423a84910e5a0e3442d811e91372cf44a9411f8a86129408f81070992244a42dc67b0cf2251c1c6872d08ea146c42d84a915661a8436a485b81121b5436d86a10b260aaa08fc0c70a8612940ba810701d2244c42d811e90f719ec33a895712a619e44a384ff0cee25342f984590836252c6088b8910bd21864ed812490bf147429f485d8cf219ec4a3847508ee25244a584bf0a560492226c96312ce25844ad895d0a9613fc2f984750807353435d4125824a1b6a0ffc06f0a31049633a84b3096a1b540ff812506aa1134372867b02021c7c12c83ff00e201cc19382f083ff047425986770806225c0ff4403896611341aa84028fbb0da45d2471f8022004c3fd41ff8cf6047437281250cf2309c3ee884b0f961c7c63281fe8e3f19ec08e86e5024a19e461387dd109620141c680890e3e26144c48b83130d1f7635d86af129602644af471f98ca20143e5811d0dca022433d871f0a962eda3d8c54b0acd1c7e4a789631a2a2482212c95310c2253a0ffc6770cf625344b0891f1a2a3412092c011096a1a74372811d0cf219dc33a867b0312106c27484e102de030c2758c43112e04941f483a507421f743fd41258d421a74372838d023a022433c86770cf604944d489ad1a0a25cc5a089aa824b04944da898901c225e2092c5f3024a253c4c2896312ea0264232836910961ec41e241258be6152c0928149128e256c04c884b109a1fe44028d3710460a3c2c489311646068c0e2825f03fd05262f980e0824b25144ac8099109620145c18976823b022433c86770cea19ec4d889b9131a255c44a88d5121a152c08e86e50dc61a7434f896b138604940a489a7084a25f41b484650e3e266c259838d039e0f1427087af09d62a04523855117aa289464e84950bee17d43b1c479035227c2212c6750cf2047437180891372049434e869f0dca25ac4e18149134e106c33b8189136219ec1ef83e9084a11341aa83b9096a1114271816f018606f401e83ff00e201cc19387ac888b107c1ff4425871a26e44b58957131a13a427084eb188611143b1899b137e18542f08b830e86200c1b18a470849111622284b5074205bc06181bd0fbb00f43d6c21305e111161c689b913360ee41a284250f8e289c4ec89be884b11d4022854b121a235444a8aff16722cfc64e892901aa01b4027894104d60adc0f7875f144e2ac42c484a3145a1494265441b883613a4270814f084a146220dc445083611c238fc4750a960e4c1b48465078a2f543d787ad09d6140427e8a81148e13842b5849307d606a40d880cd0e3e27ba0c4cadb09d213840a784290a31052633b8675136219ec4ab8679131a13b40a484b3133614744fc8d5d12fa24a40c487c70f9a291c55889fd0fd6201c2a1853f01d205d422c8c1307be25041ac8bc083133574494886d121a235459f8c9d06b201b41f283df008a) (ReplayFast.packedGroup 6 0x1a2c332865f0c5a26cc4da8c2910961dec14e81a311850e860fe868d0d1603444c983bb0742025408083b509710e8634580d100ce26141dd81fd07560ed405581d515ae19fc068868b0d1a264c072869107410eae34580d11366025c05f894f0d1a264c033898518ce248416081fd0d221b6c36a861308aa18ac57989b50fca11940e9869b15ae20e437688230cfa18f42f089a8863b12ec35241fd8d160344033898503fa09fe33f89b883fb1a2c068868d13260eac4b181fd11ae075456b41fd8d1603443468993017e253c03389850756258c13f81fd12420b0418e801b0cbe12e436d8101162626d434d883314be2c3213fc2d303fa007417d82ab05e20bcc0ea8169067209fc10a43ab8d16034403389850cfe0eaa242c2c117590eae19580d10d161a344c98067130a07f4490831d003602fc4a786910cbe26e418083a10a3614ac4cf817f16650e8625c86db0daa040458986ec863b0d14345806701a2261447e88c5110a1a344c980bf129e199433083ab074225d40fe892105821a0c33f89a913721a6c4198a8114be2a0c4f6828718622c2c24286db0b4a258c1808d0f063a0a722d2c2d315ae0ab40808786890b12c41d288d6863b06a437741fd81f6319c16c8d7711ad042e16c8b4c81a31a3459d81d915ae257403380d116761a344bf867f133607645a489970cbe0aec1808995175a30a2079ca7b0d35034605f88e280cf1a3405f806712921a2c4a78bfb056a076408a80d1128a19845a4895316421a6c18e88330c622a0454785a5129a12144a8406780ce0ad45fd806705820aec345868d1326258c658892080cf1a2c346866500ce264c07980e901f6040407f8921021604c44dc82e112c62c744da80d30d16198c27f84910f96212c0fdc7f71365042e06986650cc614cc29580ab133e07542768491149e1f440d187450a5a042c4b1804505a609e40fe41318d161a344c980fb124203a434588350e0e258a079c68d0d16019c4c980f30262006c5a881fb01ca14d457941fb876a14cc58341318d16019c079868d1326121c34881310a6a12d451b84ce82631a2c03381310d1a1a2c033899303f60e960ea82b283f7005c1d58af681e71a2c03381fb01e604c63f281d3056503ce346868b00ce264c5a883a50d1a1a2c03389930a6a056405681e50cca198c51b887f12420b4c4b1817f05c226e45df89b501e613ac2768131133d03ce0698aff0fa2291c3a287eb0212365c07987370e190e9600983a515e52d460ea88ee83f71a3434589930cc60e8425b84b915ee28ec260851b03f6267c490896309da1e22515c67d13211c1e383852c81a316c40ec8a2a80cf076434686651676019c159816f01ee246c06980d080cf2cec34681d903ca199415982ab00ce246c08180d30186034634d8833150603425a7c4530db52d3607b82b0969318946d84b3b9642076408a831d0c62167415984b111cd0ebe1d780429657040457c4b2183b203f2579c0e50a66004a07ec115056623bc57c80fd007d08a63d4871881fb0ebc2ce40e581fe12e205fc0bf01ca040452d85350d2203f411488f691bf1d5438c422982020ab416682b30a6a1b6c11483198a6a040464f40fd817e039429a8101055a0b3415980930db618940f182a71829039634680e50d02266a072c0bf0d1a1a2c4c987e90632237c4ae8a5b059603f40b582ab06220392154c6e70dad039619e83390dce2bcc037823105521a1c07248df8d1a02fc34589930fd224cc18c891b0cbe237c36d851b02e214c44c7817f09e2150c3f58a5f14f21afa46fc68d0d16264c330865f0c2618944ca89970bc609ac601863f05f6207c40788df05e11fa61668bfa863b077c00a862f187d0a1600b8013002a20da05fc0bf055a0b3415a82b314b60c64146868b0d1a0a1428d87e91242264c4b185330a56018c4cf825702fe1a2c18e82f08fd3146c0e281e100c618bc299852f123621e4478895d1266263c0bf86d30fd21ad436f899704d61a6c2208839107a13cc27787050e1207a4199880d061d1fa64ae899b09e21102142c0bf055a0b341598a5b050a078468c8062850b1a4411486d50db61bb4315878684531b6c12d81e3033e2dda05fc3190d161a4405f80ff050a2484114896302fe2cac28d852b133e0c7417981270fd213c459047e98cc6197c2a187e909ad0c7632f82fb063a26e4599c4f117152cae36a86db16262c9e34086ec84530b2c4f08311055605a41788c150672095c114821496431a044dc4b1d8dce2c4c36b43238646061a58bc6db162718b431587fa961b30a44d94b098f0e1b6a583c4550db52c1616686b6850b02fc57c8def017e03fc0f08d1b0ff502fe18c868d123602fc4ae8b050d02266c28d844109fe1a1c4bf40bf960a146c18c8103017e1a3434589931236197c58182cb0d0224cc57e899b05921c7c297898f09e21a6c419883b14be1fc435f854305f605d415483391bda08c41424b058d1a1a2c4c98af90db52bf60f082aa95f318bc318871e95ef235c25c43198d161a3416782ab055a317407b80f5132607840ef80630c5e1b6c2978af706320c6c09b8b4895ef0bc4179813700de0852579c25305092bbe5f086d30c561c7a576c4f709b12b9616e82db00a12946345855314a12b4e18a831300e92b46190831f00e92b3e2f08994958b307c35e4ab98556)) (q (ReplayFast.packedGroup 6 0x2cfc4cc4afb9502297c35d8afa96b727fc5ad84e096c3004c2278b4296bf1afc27f898718522622433c98b137a219c4e24383883a0d4c1c1486792f626dc5a089c090c7219c4314b5d92ba25644b18d6112cd21c6331804710e227125adc81906a602425acc3d106a20eca5a9c0c302052d4650388aa969b262c4e2899908ea21c257dc9b1137e2bec4e14b49912e1af259dc0470d252cce1e88351070d2cae4b0830112992c864be89bf1372266c54b89c2963b09ac4b04b0d912e2c344d841a184260682586c9bf0bc2270a584c9b113862c444df48019ac220045f54151929e25244a88d611289003e007869281cf0484091815101cd2c1e2a9858495e7011c547899895bf262423a8996959f261c2a9898491c713fc4714a8f808e1a3c4db4a8d89fe260a53cc56b115625440d7893a94e314bc2704a4f936a0e4c4bc4a4196c226ac2a989a890e327044de8871131528ae27f8ba091df153460348e3974215844de48d79322265c588899490e313fc2b047d192ae25544a98951128e13fc5c7478b93ba1aec27f895a855f0ad4157477f82de0be20f5c1af056e07aa3b1c0471a4e290434a4697808e1a5a3a2c1c90c421612378c0470be62cd2352c3691502291c58a8a25193a12543b1848e8d1b21c440c84e68cbf2cfc2478477131d103e23e851d09450ec6162826b00cd03e625984b5076203e438f438f82fa05fc6d743298f160ca2198c13d030102fe378833080cf0e3c59140478d1a197c05f8067008e103c4a48933057e1a9431287451baa257436986df13361dfc4c8859f0b2e16540f08453050a14c44c784f106391dfe34680bf081e252435280470c4a37544ae806712661b4c36f899b057e1dfc1924745808e2ef4352c6a50db6103c34689970fa21d1456789908e8b1f44346840f132e19f43a2899a8fa3103c34680bf1292019c49982bf0fa2266c34d8833150228ac33088e28fa323bc425868d081e1f4446b48ef8d1a019c2078933017e252415f80f291c706bc2b448d78cbe1af460882fb131e30dc29782848fa31ad4352868d00ce103c4998047017e252415f86910cbe025c04981e10a6e1b4c376869b1066297c35e82fb05560bcc15982d5026a040a3a2c5e313291a96207868d132e1a9402386310c5e0a140ac89950c26019c49980bf12920afc45c88f110f2197c3a288351336178c34d8261906620e452f88231866339c13047458d1a103c4cb86a50daa26543098067126602fc4a4869112ba1bb451586b99732178469a46a58d1a103c02386310c5e0a140b98bf90a791a2e4b784650d3628f469c453d82e20be461b822d845a0852242c17114e5103e02383ab81ca04c629981310d9e1d640fdc1e1056603f425888be82631b4c07285330c621d62072c13101ca1b6c2c988ee82631b6c4738b2b17f20ebc57b80410565011e34581fb136a011c4dc813107561a344c98067017e1a4436d86d50c5a18ac37384ff015626140808c6704970bbc15641fb8d16011c4dc813109d60eac05f894f00ce24e415f868d1326198432f84f10d36267c41984e10f6e297c40783eb0c2607ec35c85d5136507ee32f8b0c808f1a2c1d5883512c6019c49c8bbf136a09ac09880bf129e0afc47e88850cca1b6c309869b106620e441e8a8310461c241378d39081e14f4232833312ea0bfc33f87170cfa261438789a9035e2b7c023413187561a2c0fd89b902622efc4da413182621a2c1d581fb137220d44b1868d132602fc4a7806712720afc135869b107620f43f8870910a60cb4199892102be319412584c116d225d2098c68b075607ec4dc868d132612144cf80bf129e019c49c82bf05f629e436d88f3026602ac22a845109721384098850d130907ee34583ab017e253c0338939057e1a944b186d50dce26d434d883314be07ea242c0bf0d16253c0338939057e296434583ab090a148412586a512c6297c36a86e703f626d2352c68b017e253c0338939057e197c18ecbad15cd092e34583ab017e253c0338939057e23144428665137220d44b1824b047a2efc36d89b50c2609ac34d8833107220f454188230e1209bc69c88cf0a760bfc199424b8d160eac4dc883512c602fc4a7806712722efc36d8665057e1a2c4da869b10662a0c137883d0e1220e43828823148e09ac46288850d1a264c33186131a7214ec2328333066225d417f88cf049607a414d8491130a0c7431944858d160eac05f894f00ce24e415f86a51242121434d47078dce1b52242c833107612143f889b90a8620d40bf89628d4b1a2c3468993075602fc4a7806712720afc47e88850cca198c32f8c67130a1a6c419883b148e2a0c3cc84850fe2124464e848f09ae26e42a1853f027610340ad883512c609bc2d2ca7116150eae05f868b129e019c49c82bf0d1a264c28d852b133e0eac4dc84f1090a29620fec1fd05f11216331865f14be1e6454643ab8d161a344c985330a6a02ac05f894f00ce24e415f80d1136a26cc34d883315022e641d0c67d135109fe2768afe83fb095c15940d18c5a01aa033c0bf0d161a3403380d1129e264c4c281fd0a6a14cc29580ab133e075451b8ad71242258c13f865f060213c424286be83fb07f4346868b00ce03444c28993017e253c633892105820e844ba84bb063a12d408080ff01562c243f28ad712c619fc4dc86db0602) (q (ReplayFast.packedGroup 6 0x271211dc08d085206fc2b98388837f136c69f850e811b02341a9823b0cea1384046835309ce04b438d86cd047606fc297852b002e19e45d7857306b20b8c1b985ad00ea16341078c1e85c7172413ac69d111d09565ae8964837f02341a984e7025a1c6c366851b04760d64297852b0dca1b4c00b82e3111e184c12a837b148219e40df85c30fa62ee417d8a8716ee11d461a8bb3072625cc5998976837f0dec00e81bf0b920dcc13a42e386220b8c178825106750dee2bb837b04eb2b4c13a807491c7083c03a46cd847602341a9871b0a5e1d0c00b423b811a0d4c11d84e08b8b0a0c6b5427386ea173211dc08d06a6139c096823b0ae61c6c1a8852f002e09cc3188cbc84e703442e285c706e601d418f82730d9a1b3c0fa45b3928e06bc49842af8b6625da11dc08d06a61c6c1a8852f0a56005c2b9823b11c60dd42e28bab0b9908ee046835309ce04b4295871b0a5e005c1a8862d197a15cc28d835915e629044f48b65034608ec1b982af138a266c4c68b3b08ea20c45588ba2855f2bcc5158adb137a26dc4bd82af13152b6e3498b510b7108ee03a820f04ee08ec4e9868893d315cc316837506f2172c03a8273041e075412e48a784a608ea3f9c989184633fc4cb4275841e09d22dcc9770b662d2c34945b3930e26cc4ca841d88ea2bc2157c5e901c107d610781f50475074613c81d0811b0abc04684e10ae619e456d408d855e19d404643878bc230b2046c41d18e21c6c17d82af011a16cc29780150e8615cc2dc869d187e19e411a83870b86070a3a1c6e317c116e633c8c308b6731c45a18359104e1fcc048882b0d5a14ac41b85b3003e16e45a485e3139e229a20ec2af011a19d43a18b5b13d210723a1c35918e22d0c38d852f0a561d0c445c7ad00291d0e41387f3105620dc35685b3003e16e43f0854d158213fc44545b9904e007c2f186ad011e16842dc87e50c661f7c30a86d31bc6355a2d9c5b30b7a169c37187e110361f9436985e907261a3c309874287b72ac42c4866d15e107460e8825c870b2fdc34a42af855e15cc346813318ae0e142e08cdb14e20054316821303a209ec12e438598ae1a3409982af0ae60e1404685cb07b62e942978c5901a2005262cc68d025a0d645c6862d04260bc45c8832704ee076c12e4b918c5a1b9c5c84c578ae60e142e385c507ba0f445bd868d02662e942978bae974f26f44e28b33135d0abe2b98b5b18e22d0c1578ba70122023c01f871b06b22e3436f88fe974f2d6c6388b431052011c41387e106b221dc00f441d89c2138c20e812d00e90abe01f8041055d192e09982f8870b15cc5d385a90c960e12629c8ef114617a45ca464b8b52336c5a1835914d229c4312852b0dbe2d643258b8c974f15cc3468133026a2e9a5dbc45308ae16725d3c359174a14ac2978b59174e00543188bb6985306840ee8014974f20a4020803f0fc2007c4138047055e21da3bcc6ad0bc61de46144a87974e2a1c5b84c3f8daa1b4c29788c30c6530c62d085ad070d2e1e41487f30fc21f7c5c3882683eb07d412e4b95972a2502563cac710e9308e5fe8988978b0c04614408d8d0e0232510c9610bd22592046c08d0ae62882046c08d07ba15cc1c3408d8cf602322c6ca41161a16342b389fd1502213440f8bc5128226e44e189bf12d618545a24bc596321b0c57dc4ff130d16365208b0d135226c44d6893712c226ac54686ad0c2a09ac57d8c22811b15cc1c3808d0b521a042c688e2966722ac4e78b18811b15cc61883590d022d0c1c48405070e30fc2e0808d14822ccc5388bc516f62bcc5b281a316cd2d96515856b180e2d944c584ff13892d9e00a81db034128ae4d88991151a2d9a046c829105e1f7c3f2808f0fc200cc3df882b01220234023854b0d2613fc5158833180e19a423c847b148e297c016849502861afa61fc5730d022ccc5bd88e2986b26d44c289b317e215820d0c1a1002930c62b98ada89cb13940814c2d949e265a611c81f0c7d305e5f88984977b2ef44cd4bfd89fe270a5f8c4ff137116365bd858d0f6d2e9e4dc899b13862e9c4be4be981ee1c7a5edc98d19fe266a0b2c16513a10446155811105652f664df89951c0a261a031c0630e3e0ac25eac5e30c7d2f4e061803e89cb05cc0b784e497a30bec5af427584ea08ea110c643044218f25e2c5311ba528ae4f88015037a28ac4174bc383b60aca5e0cb4b19012ef627f897e97730cec19f82e702d1237e46f81b2828b003c0a28ba0963b2c7449b4bb78136192e45f864a86870d0c34a4baf972e2d4e0ea82ab05660b645a94bab8c62075c2ce4ba58db6206427048e3961a0d645a68871170a1a4c4198a8116122a342b388a30cda26ec47189869033114440c47fb80261fec1594ba3933626e4578897c973707841594b9780261fec03182b2870b336c1c2842909c12e560d78956972714345104b9184fa19625c6c52f0a622afa5c3c1af11dd053e274814f0a312e165b28b85130626245888986970b2d9446b8b6719fe26f458889c096ff2e346b04b7b8a5612ca5bcc6151bc52dde4b7899513262d044cb4b7592a61fdc4a8415182a2254a5b8c9bf12fa266c4dc8d6113852dbe60389b0957f06f44ed8017008e005400988270fc217a455f88a296db16745204afb961a2bea5b3c98319fe26ba5b2c7fd13fa294c41c86931316) (ReplayFast.packedGroup 6 0x20f45408a5f101e280c55887f10e1231440a283bb0b820b8c21c889511aa26e44d8896b131a266c5bd894110d211d464082c50e8a28b42ba871702ca2d822bac5ed108510e63568309110223044d48937130625845158991151a1d1423a85090a7e376435d8a2d081a089c5c943098d5a2f3c4558b190bd22914014841305f6051c11182f11616082456e85d71b261772171c0470d2620ec3f88831156220e45018833148e2a0452089ab136626fc4b289871276265457d8b5d08ea0b1451f8b38828b011c3498831156220e4501883314be2a0452085cb0b720c941718309028a2ef2192cc7712e50c2658c82fb175e0bca11dcc890a56146c36f8a41008e18d411d8693106620e4418883b1502291c5418a0315621fc46288309077617045fb83250872225446a89b9136225ac4c6895713362dec4a08c5308ea00ac3028a2d091a243a21cc0470d2620cc52f8a8118fe011c3498833151a2f6a192c9bf12a223244448965130e2bec4414309808e1a4c4188ab11066297c2dc86a50aea2ef463b8c6d15b61ab42f483690f16251a11dcc890a5614c4297851b0dbe193404686490c9e290431a8487167620cc41c8831107629ec5408a5f1506280c55887f119260eec2e0830917ee0eec243852b0a36011c11d888111f223044d48937136225844c8894d0d5a0c044ee8ae717ea17c42f784eb0e3210e448f84c5093a031c0888609053e07141458589072a1bda11dcbf70a56146c023823b112a24344b58957133625045ca8605088e2dbc2f5847f06da1e8c03082ff19a20a8a11dc5310a5e2c645228bcf05f6068c27582f305e2137c096842f00ea08ec10787fa86132fdc5408a41008e26ac4d989bf12a2240444489651276265453c8cb5064a06bc23f85fd0611324e2e58baf191a34fc17982f90e3e143c193825709ce01c455c801b07fd322632486da98ff291448585b295f72bec4df42e3979e26344be836905c51a965208bdb0d4a26fc4a88901119222244b28883130d2f6e44088f9118226c44c1896111062532352ca5f15022f3c44a88d5121a26344be8bdb12ae17b43524c779352260c20e899098e7184c31680ab002a004c00b8285103617243f041459372263423a8a2d13622c5448688d5112a011c4be8bdb17460e4c52e83690bda14942c4824d028a1c8a636c9b9083a2632634c5310dad28fe6288a3f196a28b44874c639406208c30e8d27048218fa610c0cd00d92e962a58a2300da159a5cec9630576253a5abc3f907f60ee21a5ca5f0d7a0a4c1a546c38be613fc3498b9d0de220cc3348a4714be124414d86c286130c24610443996ae05fc28185050a8e1c5c3e1846708722e925c9cb0b0e2e1c843e181791725316609682f298af083c178448b95022a0c245879a987f028c04f8548986b028c04e88f107260f22618c605139e3482616c04907952f6e4d889b912fa26341b487b097b314fc38b84350f862f62463c1331a7e231a59bc0610e2e1f144e88467166d2f664e8846702f215125dcc04b03dd2e9621a85829727119c2a44b7b931a0dac1718417882e159a5b2c03b007216225b0c717061e31fc4e84b5d86d617f42b3443d887a36425adc1af14891b364078a5f179e1b3450b4b5181d2043256ac8331072203c4118a870baa154c4ba8b2513692a1e4dd8c5b0c7903d607a803e941715542c149f1857e0b2448949d795a60bca272c2b305560b5427248c78a1e138a2bac9f112f90e2e1ff8b42834316d42db855d118e1a0c2ba8685011a374c297853113ae0e2c00a81a117c2084c60a86e705f21fce0968326871714bc29583b70a6218d44fb838b0dce2f845b0801700410e2e17d852b15e6146c193812d05f2085412b82ab05660ad407487f3071627144de896912aa328435684ff19023094573438b95e61fcc34985b9106620c452f8ab1190212ac1c589848fe7266c5de87f293ef0bc41798215026a137c1ab808e93af14ac29783b70a6234fc09a84df06ae2d9c010438b93ae0e2c6ec839313e313fc4b648c78d061a140ff89f10dce310c46349f197c227a46e984db0a620be400a821493d314bc36848c7918e0bca4ebc97d0726266a463c4db1ba5229e17c825d02660052438c4e309c204b41fd80748d9b13ac1f584e08d2b04d44ff8d3f05e613a42878157083e1462006cd3f001a0bca2c6c9d7012115de00989f08377231c0dd43fd860e1afa1eec3fd002d07fe03981fe87172ef434a423b982a0e220a7c235064d023604684290716053c24c8576829f0e2c11d808d11ce1b6c3178819029e16341ee8b928b1b08ec1c5814f011a143436d88190c5e239c2d18ad507bb005c09984e8871708ec2c689f70d9a15cc046842904760e2c1ee8d0109d60d645bd8af31ba62e122c6c6cd0ae608ec0c443d192d20c044aa43898712078a1c1c46512d9053e2c686cd011a0d640a783dd07a22dec275837a829f1b3411d808d08520e0c0a747f393322fdc34ac99911e222e443c897f1292257434a888310651c6e583858b072625da366c499011917262a58a5c8b1b08ec6e945778b4216b41c5437395a60bd211dc08d06e6144411d84db0a5e14c418f80168713095c453431f863e282a1bdcb4d10e22f6c3f986931066291c52f87f717b10dce046842906e614640ab84db05e50dce0df808c86a734dc42542e397b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc38b823f195d217630a89be90af34fc10a481d8d5a26ea3c9c46510b2190a3c5c68f072a282a0d5c70d1616012c0d581ee806319dc018453986020ccc3c7879314be208c04c85390c811d5e52f80988e9b14c436a473b82f2151a254ca81148e31b2018c6750061113630a8465103a358220dc2630c7d08fe01d803700722ec2018cc97006225244a38943129a255c4a984ff115223844a88b75084a241c11f436788ba18542a5868f08ea2744467876d0f7203544368c6f15ea10f43e385d9144e34ec4fa42f78a961a3c2c28a050293152c3478a5d0b0631d41ca836c8063047464b8bff0062290444b81490cd21ab427f89bb136625944d588c91202026442587f90f960a3c3ab85668293225c21884d102921e2c4d48991151a26b44d5884d08ea15844118813135a26ac44b8beb0533287c11141498a5e022426882f705322ef44c9899702922b9c2f9884b0f9634dc68a89331236170c20d42f78862258c43788ad089a259c2a584ff05120a2c2f98ac10f160d8c36d884b109a002c30987f910261ef41b389648533022423a843109fe2b9c425884d109e1fe43e587d71a4a204c3f88e051a2a1cac6378491193a33dc5b0836306d2002c37c87ab0f7a1cec5ed8299073603c425442998a960a6436d86131376225c2ea403197fe022464b80310cd21ab44d98965132a26ac27f83010e9a0bdc425474d9b4a26ea17bc4ff0ff21f2c3eb8c6f0922327467b89bb05330c042f98da5051e2e9442882990e122dba018cbff011200c44c88961151a2b9c42587cb0fae345442b82ad055603a417b825b0e9900c65ff8c9700622ef44c9895d132e0524573854b0be6212c4268ac11a6e1fe43e5882306b224cc1478d150b86068c48d84c9009e0bb41038d7d07d100c65ff8089192e11d464c8885118a258c60b89b506022b9c42e85f3165a212c42780cd01a61f2c3eb8d250fe238145b0836300161be43d5873b01e212a4018839a99332ffc23a8089192e326445688e5089a259c14585f30f16212c3fc87cb18de2e9264cc3010a9611d427f8ae7109621443fc87cb0fae349439487091c0a34543958c6f167232746258cf706c60a4414b86f716de0a3c38c8925196a0b7449e82ab055a075417b4bff8112325c4c2898313122ffc2f9895b13be212c4028d3712620b6c15581c513ea261a17bc71f0a620bda416c2ad105a0aca20fc6a505390bde049813309c613a420f8c4303fe0bdc1ff801d0429325e3a186e313d22cf42988b96992b1b9c3838be113b50d9e1b38b1507e5324e16c8d76992316fc4fc4ad98cb62b6432a4c8985d613246d1482f8026005c4174c858c2a209263fc013002e005440d482f802a20ba63ec615130d31de64e8ba498df0354280849098db312c576871718de2cde06a849095db17dc0d88a228697009c1a5483f907e07021c7c09f071d0c6e23b8aec817b0a2c05e414b8636052a034c2b900d100ae3b2802a91b7314459b445f98a2117a18ac31518b11a2e162868a907f20fc46d4c69808e34f238dc68f0e350e160238384978b1ab45e24b5381262d4a1a1c047068523be02388ee871f008c1c741fb8c6207ea598c0471661003e023800e8a7b024c29e47598a661d62551c047154521b6280886c980f011c6034b35808e2cd2423c047108d2bae0238aea98a7011c6424ba1808e2e8256dc55715b530c63568c3094df1a3c53745c98d1e17223a2c5530e8929763478a5c955b1ab45564aed8d5e2bb242fc4ed10bd30d60238d7090ef011c43b447b808e324205ec47b01792e3e0238b8e888f011c2234b81808e2e025b1c04716c530861678c5c881f011c207473f83c21cfa5a3c047168d10f6204843c97b710246c84011847200425d3c7171616274456d86ee97270874112880d0a7619125bdc0d50a022ce25b7c09f01420cca5b0c52515c705e42a14adb8c3a072c2c24ab58c3a37242c24a918c36274253cc9c1136e242446889af0bc22e9251fc9a9130a26d44d9882512e928ae1c68ab4904b1784571465d8cba209423746fb89021bea4fcc2ed0d55243e2b2866d1791106e264804f0312106c1f448fb932225244ae89330d722652457c94d115717844a84843930e25b4400897e8ff723ec35d4165802605920a4c99712de05244bf47e185c631a23abc4910d4b035461046938eae06ca324caf318fa26622bdc2630c3a15ea304c98912ce254c29689248b73264c30a8996882f25342128d7912a50f0e2098416861725342a5894e85c7025404986328447154c45741a184460c2a0a2c1451ba614bc298823b0cfa19340d041a7883e13a20a2c145034e374c06889da834f05146e989db0c5a37540a28dd313b626f411e852b15e6146c4e289b7135e152c48484d105c60c2434387eb0faa17a435689990a962424448898b08ea13fc48589f91902128c2a18403109625ec05c815d0ff217042898a45034e24fa171c969138a26bc4de85e90d5a2bcc4db895507a227745d3884b0ff21f5c4028d3705c624fa184ca8114be203c18442e39332234444881e50b8225ec1c9835f15e22a44240875b078505160a286e705c61b522bac6e717c110e647e8c3511d105160a28dd305c714bc298823b95de23fa0b2c015002e1f820a2ca41008e18d426886df1912146c29785310a5608ec14686870d2620cc41c88311076) (ReplayFast.packedGroup 6 0x1a0c01982390cfe1b6427083eb01362c3459d88391046280c5b886db0c262a1c3568ad4847308e40198e0c847319e433f82178dda00cc36a4141967620e43d9843910761fc441188331502290444288c512ea26cc4da89a908ca17845c0814103ea19142a383c30c2e05e442c40338a5e08e41a78679013614c40a2803305ea15da019c34f013619e40a2852f0472143c29585310a3600cc37382810c2209dc56c4033869e026c33c81450472143c10b84eb0cfe0bd4298852f0a56146c00b80ab050a004c63f8015037a022c1c988270f1a00cc3df86ad167620c441d8a7b09361fc4674861f0c422d8439042f58a5e18b417a4379963e281c3d842398cfe14ac28d809b0cf2134411c8683138a26f41bc89ae8c2318b4373827d15b10de64bd89b713320e4c2a9890915e60c243ea8803095628cc2c44239869e14ac298852f0a36026c11c86e717c21b4c13bc0ab050a31fc30983930477126c4188b3a847309dc638868d16861a0c343812d069e026c33c81450cfe14ac57985310a5e08ec5d78b970d9e0de4237823900e90de61ac837903fe222c5c342778d0614ac33c8687069e026c0a2867f0a5e0edc298823b172e1b3c326846f0c2201bc11cc2770471193603981ff0c95184629780750c2204b432b84e707fe0be412880168c9714bc298888b13ed08e632b823913c506260c4896a869f1a0c1a74571904e007c41b881b0fca2004415444d937a27044e285e308990d3e33c809b0a56146c2b884eb0a1a16441a78b3b107220ec50187f116e214fc3568c5a8b2326f44e089af0bc211322b8c679013615c4297863304b2184c295867f161a113459d88331072297c4118a03150e2dc43568ac48ae319e404d8a410a561b4c2b883590cfe2c342268b3b106620e45408a0311ae159c4d489ad12e635844d5444d92f626644de89c1089a26da2b8c679013614ac298852f0a3615c44ed801701560a140098c7f002a2cec1c98827003e20c430a849a8ae319e433f86ed0c1614ac04d84730a5e0edc2b8859105e6176617c85cd866a095c155459189be04d4217808f15a61eb22b8c35709be0fec4eb43b39362255c22389408137026c29588c686e7199c2ec43658ae202321aac6e7111d075e0eb8596869f2c341a7897b1382354c4e2434f967620cc52f86bb13862e044be41f58bc20d3c59d409b918e06fc298852f0c9607d43128355013619fc5f0808f0dce04d45a182f307fe1a1c0ff435583ea1a9c312801714d21944326864f06ca137c1aa82f904ae16721b2c08d06ae139c2178591025a30e403a41f5918e1a0c29786a70cf217340fa8b59011a0d945d5801683eb14c42978b970d4e19e42e6852f0c62075c0fa83b30b3907d633c888f06e61a9c2e6863108e62eac1aa84e7025a19fc30586ed085e2b4c13c81f500e90dce287850b0a1a136c10783730dd91a9e35388c791ce1b6c31788c7172d20be0b28577037a285c61d8b3a8e1711bc32b46b7937a26bc2f489c485eb143c28584db041e09dc2378c1705e91a9e29889d48bf7075c2cd432f82fa0cba2d3c0a7056510b615b891080c714bc29886b700c5005e2978531002d0b463568b78824b2cac09242758ff20a3a01ec013002e00f20c4c96712ca178c4b3896512c617ec4ae4041808214c4099874d1aaa1b740ab82f305f21c2c0cf8d1c82af04cc6014041806201042d386e30e8627a43128a9c808300c441781890082006c09a815715420bcc297842d172e1b7457e82d1071506265fc81df15f20aac2cb86a70da501060188041031214bc13a8b96808300c402089d58a5e2e5c318885a905f00c43728d55111e20962978b968c97007400a83b30c6222fa2d0c0150c62192a1fcc631011e0e8c2ca4189806216b42d081570062239c0c48017013620bc0b28c7f003e184c413854d10490626018862f012227545d4818882af00c44738019026a27fc00984e90c5e0fe45d48156808300c402083ad11ce005a1d6c62f075a165260bc0110cad0e2e0ff8c430715300e049885697ff137c1fd8372978f114c22b85949763265c56f84a2974b137c1ab485790ae0be25a8c25704b2165a43dc87b1361069e09a81a713fd1c2e62184e283ff01c4620415783fe146410a815718f1069e0d3870a80830104021859893ab0eb44ea403f802e005401f464b8b2e07740cf864b15392cf616d8bfa914f16643c385948fe70b6c35b4233914e0bc417c82330fe52bd611c82f0947f154c2eb4a278a962f1a307c60f0471287e2c68377012121c605382f8846f08dc0e0469f98ae01d231cc9ff0426083c438808e824b2c3431c89ac806300c42958b3d0a56049434f86d482a709f40a94a0b9112232448087229103220446088f90e4500fe021803f097109ee13d81d5040928162f48950920f0f9c1f2842308e106d63a881b4888b13a422284e290f726fc4ab896b13861ae44a0486f85b63032421cb5109711f865208a3e868322bc4a941c3846a070a11cc239064d061e16e8c5c82a70d0419d8153030d00c601887e10dd61d0c4f4874d172d1f8601886e50fc21b54369852f0f0e21ea3c8cddd10a518e64d48961126e26c44d5826b0d5a1854601460f80e201bc30740318cf600c231bc9851312210c4c645fb889a256211fc3010c3a1e443f6884b16de026457386390c6e17ec2fc8667065a)) (q (ReplayFast.packedGroup 6 0x8341c3801f81c610ec45140178da61bb40218017003d010e28884db063d007e3768a0d0a561bb423980130a36137c362867d003e16442178b3b06b220cc41c88311502280c55888d704aa0abc192814100662c4420e8978802f216c26e86d308e6005c046803d803e10bc26f8a0c806725fc4c4896d1ac2261200fcad1039d005e36286d28027005c2878013069e007a00bc01309c6007c17a80130db500562d4814480271a1c0df852f0a620054009801b003e19fc019813516860bcc1ff846d08422e440ff40158d0e14c4297867f006619e400a835907022afc00f862d1baa00540198375011e007c316852f0cfe084c0ed8232802b14c4297851b003e19fc0198679029e276c00b81bd002a209c01e868302c900f600a803d00861ab4659854d0bd2111c3ef85c107ca0f8c26284590fce2d1c160883b108e1fc417d83010a8e022c0ba85c4829f1a0c0a741dd85b2013c13d414f837e007c3168dd50066053c24e852b098a22740fe852b0066053c24e84c5113a14c42978679175e092a0a7c14f01822194179414f8cfe037c0a78d4105e5053e06f85310a5e007c33f803309be0774189808f1116053c5b343138cf219fc295831509be0c4c1ab4315937a25544d789c50d6e0f444db8b1910961fe45b98b53127d0c4e1c68a410cf214ac579867f0a6214bc2688baf02222fdc0e28697106620e4501858911fa17220eec4ab15920774047425d8be6254a11ac9ad123e24dc58e885312c1084617186da803f1a1c00f41d18c720bc200fc01f006619e411a850f0a16143424b84990db609740e886950daa1bb456981cf05e218cc108858c83a318bc23881d084bb04cc69f4235803e00cc27084e302661b6c22888190f0e08d4060849d0976169a11ac01f09c604cc36d84e108a21e1c40c8033098a17320e8c8e71436005401e83e0803f1a0c00f41c384b21b4a071c3730bb5007e3438679003e26f44d789c10a9a038c1ac81c309d614344e286ad1581070e0718c7100660dfc1ba83590cf2007c4de868d135e14c42978b43025a20a403a888b05f62b4411a89c518522cca071c1bf0cf2007c4aa89bd135e27042a6852b1332276c48480330776121c268867f138a038c309863104b22bcc4db8c3106120bc4401881f05f61e2c6938c7516662ab41b68d3b0ee21e8a071c679135e27042f089c50626038c18a8679136e18542958af3135e17844ed83130a9a2424298852f09a2097441483090426222c0e888030386283c69343158cf2137212ec9b70c2a2bcc2f0854d1212134418a83091006207c69385830c7e07141c6825f06ae09741fd88e281c719e44ed85310a5e00cc36980e307821bb2189c6ad0a9a2a845a1813504120fac17985dd05f6204c4268b1881c720a40eb888b038630a200fc5310a5e00cc1dd8679090e134407186130cfe0c4c00b8013002a059400f882703ea20bc5c6845d03f228745ed43138d0e06fc07182591542038c3188a41006619fc298852f0a5613941ac837506fe1a34047888b05f62b4c1898833175e0e12189cb0d1502297c2b38b09062626ac4d68bc512c110ee21d8bda89cb038c33f84e48b9b044424e44e584b20bc417c812d09be18c452085310a5e1e1c30980470a56146c2688b3b106620e441d8a030fe231442e48583071a0d5c04788c309ca053a2e4c9a913660c244dc40e3837e038a209c4e707651036209840d0a7d075e2d881d689cf26fc2a689b089570e8c1ab43d58b8e01441f140e38a6214bc5cb86870b92038c56981cf98b21a7a071c6d30b92073c295803300e60dfc07184e716ae1764325431392a2254c615895681c71724039883f00660dfc0e783130a6214bc295851b09be04d4071835716ce023a071c37f085e01c41c683d5093a038c5208047167620e44188a0315622b3408880e9038a12ac2c489928b9319e433f84dd8dda1b4a0e7c67f0a6214bc01986790da61bb41e084dd07fe2b4c0e744dd8dda01cc41f8c29011e0f7609a8aa10b9a0bca1e0c375074616741ab825717fd0c4e33f860a839f2d0c445808e81370b3c1564091935225cc52e8990806700cc04d8679012225ec4de89b70cfe271435681cf192a270423286150bc62fac40f880f04460fac27084eb0ff5073e1e0867f00660c4c1ee809b09c2138c4ff81cf02662c5c25c43c1812219e404d867f089a00cc1e083dd869e143a1e0c0910cf2026c33f844d0066138c0998e0d0aee08e631586da842f0e341e088428123085c11c850d012213ac01987070f6e184c26e86130d060f7226ec97d137e270c23281f519750c4e33c88f68123026c01982390a1e142c10b87070a1a1a5418984eb16421b6c17889d711e6184c319821109ba11540488c5507bb2c3459d88331072297c41186bb0d5a2a1a10bc2390a1e0f7410b457193662f3c4d443dd80660d3e36d8d3f05eb18b43158133172d09de4ca89770b9226aa10bc6790472143410b42398066026c27084e3039e09dc11c84b9018605bc58987b684731a0c13b867f0066138411c84e302660f744ff809b0db6011c309862b18e600540b281bd10061b3441342778472026c01984e1039e138c17a84b902de09dc38f42f5813619fc11c803309c2138c4ff813307ba15c400a827788a21b6a11cc033012e024c11c82770f6e1b54142c78704b20a065f682f084ef) (ReplayFast.packedGroup 6 0x14bc077808b006503be478894912ba050415d8a588067005c295862d01de00cc1c240ef802e004c068851b0a56004400a883310622ac407782ae828321e445c894912ba2ef4441899a81df297c523852b0a5e0edc28d847517461ab427f8e050d7e0d6432682fb039d00ce0ea8ab8802b2bcc4c5897f159e256c4c2896d128e21041c98ac301d220e45018bba8023005c31680110b3e216a008c017006603bc00a862907f218b409a8aa105e609444e9846d0cae00442108b4281df14ac00b81e1055600cc5cd82cf0c5a23ac65e40c5811e16741ab825709be0be2045c01b002604d4068838b05e500ce009801701a21a2200bc0130082005a015cb9912c1005e0158033002e1a1428d89b7002614ac4cc898b138226f4579801f14be26bc4858681138900ce00b8685006500f65de87f7133500ce295802b15e6004c28d8a41167620cc41c883b1502208c50187f118a200cc4c9887912fe26544cb85b912ba264446b8c8510d22e0c0fa8c750bc20d8c22e863f073209a411440338026146c015852b167620c45588af3002e0a3411e852f006600f46648201071a03a41568b05059e171c2668051120d00f659d88391406208c4198a81130e256c4c489851306178461a8b110c2a27d40a48b450c7e1d6c3d182690d2500ce59d883b0fe231444188ab11072280c4118833150209541928141055e2a6c0198cc910d22c5452785e10c2a27d45a2863f0eb609a44f5402b802e18c459386d2802f00f400b89bd12aa25a44e089b70c2a154c009898b0a3614ac4cc886d08ea2bcc11e84d11766007c52f8007178a2aaa00fc7d5100603146404007938226bc2f089b70c2a24244488a81101e29e43028b15000e018438e87bd0ede083400f40178a5600f457980170776004c28d84d10056022c4c489971376259c4a989b5158620cc418883b15621fc466480ef111a24140098989047a0a2c144851316c219f45fe40ef8a56004c56f8dbb0cfa270a045c0130a5600f4579851b167620e44188a031562022c4a38951084a253c4a48b0714660802045c0130a3614ac59d883b0fe220e44118833148e29ec2688017077600f4015823d0116261c4ca896513662dec15d867d130e11d4464888915f626fc29f8b61047e33cc467408b8026146c2958b3b1066297c2688017077600f4015808b12ba2f1433e899a8117004c295803d09a2146c00b83bb011600aa063ca2f13e9022e0458b3b10622ac428d820101d214c4297867d1205022e0098b3b1066297c4ad8bc50cfa2632015caf3167620ec3f88c5110622ac441c8a0310662a0c5238a81148208f40458989119a223456f89971376259c4a989ad136a2ec45bd8c4b094e28b415d860517b2236c074802b124a324c49e408b967620ec3f88c5110622ac441c8a03104620cc5408a410116251c4a888a910d610944578943129e25344a484170b0a31d43c5849b10d20e5c100826910b21d6c58580ef0ddd022e59d883b0fe231444188ab11066291c5408a410116261c44488c9132a26ac4d986c316f611d4664820115da0e5c62583951616282c35980ef1a3e1bba045cb3b10761fc46288831156220e4501882310662a04021808b132226a410080c5946627d2045cb3b10761fc441c8a0310662a042f08b110c0a2c542b683630116264c2dc895d170607d4434845d16161e941cc408b986a06a459d8833150217842b68b150c0a2c444188ab1101e291c23a8cf7199208043528b7b00da2c2c077876b15ba321c1068617003d010e4bf895b1306261415d85e116e630d443b861503520bda01ec631002e0eec009852b0a361b4c376867d007a26f44e08955133225a44d7898b10da010c31881d7127d010e2f08475121222445cc81af056e09ac3fa87fd0ffe2ac452987690f02312c0f481ef038a010c3328ae104de3522021ca31190100f600980470c62005c1dd852b047a146c59d8833106220ec5408a4715062ac43f88c51007a2624466888d15be265c4dd896712a626b45d88c4b18de0aec302838d17b200ac062893c805706bc015848d11dd00f6009851b0a562cec41d87f118a220c455888390e0a20cc5418a471502011c31886d30dda005c021814f09fa00f4464899512ca25444d5847509460e34045893b018b16c42fd408b857606bc135802b03d212340e28b6d180d00f6009851b0a56053c2808b3b10622ac44198a81008e18c4298852f007a16841fc80ad1542095c2cd838d0116332446b408b808e1224251808a807b004c28d852b029e140427e8631077616c401e8bf7167620c455888390e0a20cc5238a81008e235c5888ac708ea320425188c1129a24dc58e849301d20e3467681ab018e03340a881350189054645f8b870b3a0d140e286ef034a07a201ec6310da60d64364803d18ae0f5c325414f967620cc5408631130e251c4c18b9903ae24c2046c3f916a22a82045c8b9129226440368c34808718c436986ed0a56011c0098b8506b2146c59d883b0fe214fc22c803d80861b1401e4017847a14c4297852b0a36004c00b86130c621e1c12c808b15e61f4431b844d03122c8415d82b316ee1a5c0748bc081172bcc26882f10cfa0bec568859114822cec3f08405106620e441d8a811506203c3d98a030fe210e412a815104ee16140488583057600cc6e58a9b0c0a21a4585876b15ba))) (q (q (ReplayFast.packedGroup 6 0x18bc006cb970266003209ec38f0795023600980410126025c008808d0daa0a1436d408d811a004436a86db0c5a1bb201ec03d132504d64ac87dd12c100f64ca8997163e298401e408d80221b54364808c811727144de86ad13162424468849f1382022c5a68b7d0bc6148c292884d0dfe204c3de8bdb044503464da89b916fa26ca063c9870d5a2614476887513122c7c2f18615106620e452f880f1046280c3fb8b5f044618fc31e878b0a06141410f84330e29007e59d8833148e1d9441c8a030c2a27d400f883512c1007e59d8839104633e44198a47150230d42f08b15031e18fc0f3821d04da1bd43ba8b7b0ea606ca003c9b71382185448488d1112211d44d785e1000e149429189d10952207c63a863d0c7e09a442c836718de294c40a4007936e154c4e0861508ea127c5798bb3003e291c6378006818b11843c940ad967620f43848839104620cc5238a81186a31b45c981b2811b074462b8510802f09ac5dc4011802214c44124015806e2f72008c0130022005401886e5111d0056008852b0a36004c00b8af3002a26dc0468c95011726f44e2898b133227045be8a5f003d005600b852b0022146c00a8995018a034431686e704fa05144cd84270caa196c35685df015a116415a808b0d2d0316009852b002a265400b89930022265c58f883314be023401e4015802215d400a40ad95a60cea045c8331076297c3f886bd0a8e0bec62f40158a56005c579801300220cac11e851b011602b406288cd1376308c4e189b50d5a154c23a8b3b106620e4418883b14f6291c5018ab10fe22fd459c8a2d040200542a140c58656031446489b315f62c7c41988311076291c55887f1167208046648543020e0e5c0ae8330818b2cec41988391062280c558820101d2297c5be80c7137102b6008808d8dc20c5c0e182f081170cac00984d110ea23b44c38acf1312261430a823b072e0e54045867d131a2c7c35685e3106620e453d8a5f101e208c5fa87f7185617545ea8503043e1c52045c61513062cec2f08c35106620e4540882314062c4431f89f5029208740f387a104d9005e009852b00220d544498017133226544cb80ef0079018e1b1802d1489005e0098011112618c444783550a5614c4297851b002e018c4de89c1169a27142f186ad09fe1aec425884f0ff21f2c3f88b39081a150c5b4813d12f6022c2d083dd07f1022e1ac890911a216c42d1893f135e2e64522836312aa068c016808b185202b4443406380c629b415a8afc80c7005c28d8062811722fc4f081350189018e318804710622ac4664838d1979005e009801111260d54195823d0a6214bc28d898b10ea23b44c389890fa6263449886ad167620cc53d8a8114be2fd43fb8c2b0a060bec445801700c6260c2d1808c80c730d45cc81a0802f2cec4198a5f18560bec41d87f11072208c2f188b511da21d44b683831646151c31e825f04ce05d430b8339198a0b5448c4011802e1d0c008401582ba041c0c04011802a0eec295801115e6005c0098635047a146c068806311a224244de899912d226dc4c589c50aa613fc23a86ad0116255434289af1216212c42787cb0fae1fc46258cc90a7e2d841cb8c0a811713fc4db8999121223444488af315ce212c42787d70c921fc40a78cc880c7004c00b80d1002214ac2688063132623c44ca895d177a266c2a986ad01b22524342808b1321036615d831c80c7004c00b80d1002a0eec295801115e618d428d84d100c61a1459d808f08ea290411e8833107220c441d8a81148e297c3828ab10fe21d94664820119ee314406c8141072e05444b289ab15f621a45ae8d4517b105466288a5f148e1ab41848961151a14247028dd916c21034181888082832fc42b840d981d208f44df896b137226c44348397162a0e9415682b312820ad416781c507ee236c494408f91da261c5678985131a260c045cb1f061220ca031c08b070a29b415a80628117004c28d80170c6a14ac0088af301a2036423a8015077608f441988311076291c55887f11992080467b8c51011613fc702853f0a86103421a846702ba2792045c0110a562bcc00b80d10026146c31a80d91066291c3b288311562332423a8cf710761fc4628820101d20e345408015077608f44df895712d626e44368397028226c42978bc301160acc047825706ee2e9417c414f872a0e5c14582890a261bbc5b081790f8213f40f84141962a181403087170f8a2744233873a81b321d447688b5130e2b3c4ad8985128e263418082bb15861ab44238833106220f453d85f10bde2a0c558870917ea1bf438e8b0b0e661ddc06c872709460a2c14483950ddd036633884810df60a7414f81a501b205fc12140ef909600ce53d8b3a802b005434080110a5608f428d803301de224446889bd133225a44db897b138a13fc20e86ad0faa1f5c52f87ed0d7e2d84181845e81df004c00a86810a5608f428d80ef10f222e44ca895d12de2ef44cd86ad167620cc41d8a5f0fe21afc2a1830302f2117a077c033002a004c340852b0022146c23a8685167620cc4188a5f15620abc5d1890b064900ce00a80130d020044268898b11da261c567898d167620cc18486851305005600880170a56146c009801501a200cc4de8999136e25ec4e283d1083a13fc6128dd88067004c00b80d10a3614ac00880150c6a) (ReplayFast.packedGroup 6 0x263a12ac8d3120d092e2f98c10848705fc2a4423f92e617844bb423b983a260a119c2a1053a050c11387828457103424742298d6233d210cc4d908161aea0bdc17b048505de0bb845e83fb16fc52b40c7818e29b20f8c1a719a6269a0f3c4bf075216b42598bc7114e05cc25b41db87de187c2ea41d794c61a5a0e8c0071341050600388f4826b297c52386af08ee36e435d848f044e050c20a8b0b0dfa018439987a3102e07440eb80d7052a04d40a0879a83af0024059855f06dd07465238477091e1054357879906d20d74300813501ae02cc058879b0ba60c6a09aca47091e105464e81350ddd073e5e789a08387001c0de41bf933613c44c741a1800e02fe0d080bf12fd06f64ce89a7036f17a44d041a792fa0da44d841a1817e30120c2c91b16d62572032c065021d055669f815505e505d60d785f31a5d055e511863f0eb608740f388de828b309c4d384ed131905066b685590c0104d668f82890c02156c3cd4133936a13b428e82ed0cf6254c33a82ad138603a4357847d0d1e152c64087d5148e297c3cd8db7052a1afa096c4d10992131c4bc898906d213b432f412b82e6045208cc3a306ee0f8a08ac0070a6d03460c28c3c819727044db89f51379031e5a58200817f11dc23a898e817b268c4038996811b147404640ad836e074c101408f85820a2c06482a0811b20cc418883b148e2ac43f88b3f081e14fc1ac8a2a80d31f3452387b30fd60f2c1c7854880c7285451f403d8ede083200fc76b0431004e2f18b1500c6228a008c5ef0be21c62003c0130082004c01e898b000e023400886db0daa184c03489c509fe26f4356801f0c5618bc22a89c10dda26dc51d8b7d0bc6154c07d884b109a249c3e588051026175c10482f105020c440e2895515fe198c58340698daa1b6c03486db0aee02b4041c319022900f60098083003e001c00884d10db61a5436a8d1b0c56114422a844b0dda13842748a3b096613ac093812d01d203ec28c84cf080a10a41dd808f0aba1a142c6818d015600f4466888d124a254c0698b4705822bac4198c5308f2291c05f403d831a004436d8613007a1a5c58f82b513e2128449c403d802602ac2ae8833107220f45238a5f1046280c068803d0076032c5ba872b16fa02f44918b6301a6031a065c8951252255c5b180d3017a031e23c80bf989a1252055c98d130e2e3c4c4408f8db6184c04783d5017e071456b408b8b3e1652041c011003e1b6c36a806988a21b1c270403d808e00f42c5866d0aaa155c01c848f092200a466a8c4d01963274489403f826a259a01ec04714862cea00fc007011a00440d3803f0266055c00e8444801b291c541841f091d001e00f800d000e004c268806915e626dc64a89c5137a26644c589c1169a022c2f18b7d010621344098c630155007e0068013000e004403486d50dce00f4006806900221b5437386db05c6001c34a8deb038a184c00984d1003e02fc0638b3b00221a5404686db0c6607143098047002620cc41c8a5f1406045c38d8585143e199c5e88c14822f011c58389be818f03bc06840bf808e290459d88331072297c501858501a101a6006808d00221b5436d862f172e04cc034885703be2fb2055c6ad1682178c14c400d800e023400886db0daa1bb4315800c80d304cc179401f818e2632003c011106a007c009814100221b6c5df868112aa184c4c5896909a219f44e089b7137a266448488d111222bcc2c889af000e0eec2f086b904c6318c49f863f0f9a1d043be882100d2201449389f505b2348a00fc011003e02fc08b80ab177e265a08bcbbf12cd02fe5df89ba8157007c008814115e602fc50480ab0db6184c22a844b0d02254c56188391076280c53e801314de2c1c4bc81c505560acc074860905b2045c08c83e707c20d942e340bf80220234056c6db177e18ca055c08d002202aa021cd89017d007e31a814115e6023400880130db6184c319845508961a0400f894912fe25744ca899314ce20e441d8a0314fa2c1c0e282ab056603a4296891b05b2045c08c88fb126606f4345401f80260504008868115e60514021895b12ca19f458f8839003e06fc4b0404380260504579808d0c6a004436d8681028a184c58f883914061e2c4118cf90c6610c422886b509a2010c4c389510576068433e8b1f1066291c5bd84751192222441c8a03150229044d58aed18962e9c585828b0d662a8a021c01302822bcc046863500221b6c34081450c262c7c41c8a0310622ac4319843108a213444fa81c505560acc15a80e9158e010c23a81a1040204ac33e8b1f1072280c2a98b6513ea208c67c8833150222bc4a68b4518c61d6c05689d082572c7c41c8a030aa62d9441181810f1633e44198a47107a2dec0ba85e5174e2c2c3a3812a8087004c58f883910662a044a3867d1406208c0218983037f178463141bd87ce0d941f041458c6a023400886db0c6611443098013130a26cc4b18b9d129e06840a241a3845608520a2ca6d1066291c5bd8839104623144428181028a0e820d0ca6d10761fc45b084eb14e1062617e832c82572dec09580bc815726d436f874d141202aa0c0c2690bce18fa056c753015905d667c87650c7e18f46c3885882cb03dc04d4151807600dc6fa88b8829f179c133863e82931e6c4198b3a828b17840fa8dff0c7d0506008808d0db6)) (q (ReplayFast.packedGroup 6 0x5de0bb85e9112e1b9c55e8227800e2cec45988970dce20ec3f8853f08b2089c36a417782ee26ac35684390d6a2cec4198a5f000e06f427886bf05f6225c37388391406011c3a2836705060cea0bbc9ab0d5a10e413e86b508622cec4198a5f000e06f427886bf0be2111452080471072280c5b2883b0fe22aec19f81770a850cfe44b86e71579048606e812082bb1474278815c84fb225c38386b5000e06f427882e3112e1b9c2ef851b044e11642248451034e1d6413e862d0caa1704097842f0d2e0bec41d8cd9067d114628d849f022a14fc0b687ed0fd629ec52f86970d7e0ad455442278a361ad400381bd09e20b8c44b844514822aec22685df17221d640d38b3b02bb20cc418883b14be2ac43f886bf044e1e64023847d094e04fc2a18c3f0f36135c0ae80b90b4910e62228438828710c435a8445167620cc52f8a4714822aec17181bd1b7213dc23b8db702922e840a180b3052a0da406b89ab11f21cc400843b98e860ee45eb8b96889b17f42f789aa88971a841564445912e2f8c226851b0d6a001c0de82e30896069c22288970d6e011c6ea8a2109e2110406c842905960b3c3f482ad025e03a428a869a889b111436d444b888a04c436d44478b5607642cd44458c4a225a21dc11511cd10e64d485e9136510be35a812f03ad0e1e44b86e3070d10b614e89ab0bfe282a14ec5f10bd22202097c42f025d069e4ca85e9132104be0d3812f085a0d9c16582bf053a1ada219c9870bd2260a218c9770bd225ca0d3c42d025e2c3427389b1128210bc4ab8b95057e1adc644897d0cf226340d38a250ffa294c21883af023910c64c6899b167e001c0a2442f885a2c343738b0d056a04bc2168a5b17ce0aac610842f0c563752217c78702561b5a216c42f128210b44b5442f86ce10bc4b082c5056e2a9a217c3670bd22594216c2c5056e10b2097c12f08520d9c15e82c9085b047c35b42cb940a2532097c94112520af44ab82cb06ce04bc214c9230bd2247a165c941125204be164812f0d6d052e0a582cb055a2784213c42702de0062213cbd302de006a210c4f1082f14743808a8886a70d4c4ee43238352105c68f424588ca2c943228437048a1c8216fc3690bee09a42a8881f164505ae14186e714b60cec16f816b06450cee169833a883f17dc17e81b11a5904d652381351b6d107616c84c10509105e334866d0ce2122a205c3bd091d0196032849087af2d945d34157804a0f5a02fc05f02ad030e00380c2824b1ad4092421182e208421eec04707b9076e2a981da826f0084601412f851a047a010c12f004103fe07f802081bb0374010401b803604da00cc019026d040e00c8102880b0b0c6b243ff926a13dc49843fb89da2b8a1fcc04f13990abe4d3851d133504b609682ae85c3257c170891c87ef04b4492427f84fe26121f1c60d16450f864b5817f12510abe157896687bb11d455b8a6c866311d45cf8a6c854719c424841478a3a0a8a09fc13f028e150a099c61306e504b633a829d12ce04b433c8031134626244e184f7066204cc1f04331903a270a099c133053b0bac37282ab0daa1b4c5f384570f0d04ce264812d053a0bb433b8679135a00c409989a2853b19ec4a983310cee26b416e893d12ce04b44da829d0547001c4d1429d835e0adc1808905119a223435784f115ce0a7442588450ce20a2414587f90ef634dc4f98797196a0a8c2fe83d70a3a31744cb43d789ae134c09d834913dd04b609683318cea270a096c3dd000e268c1d784f107ae259c17586790cee26244d689bb179e212c3e5812d07c60cc21f2c4c907c716b435543d7800e0f5c4d143e18cee0cc433d87cb076e254a1eec00713461b9436e896713860f5e35784f105ba0aac33b81d9135a24f433d895315ce225c1a943d5969e165214eca9905390ede4258ae6875f0b742618c65139621fc1d784b117f104ce33c8989167a0a140998996803f007c3ce423782fa151a0e0c237038201cc32e4321800e19d4171c8b7076e26fa061c6d50da6115c171863311fe096417882f90642030c09b43cb856e277c1808175109509b657f848f04da247a1e0c3c1122a10b448943c187820af415c892c8783250c161892a877314cc36843b78d62269a1d3c95b15fe24521d1c9c312d624a418e897c85031abc14043a1930e248c4d0889f12a109fe490899f04fe253a1c5c985147e261a1c3c6d505ba0ab40b98aee8707326c4a64381972e04543168a1086e71b9436941538126054a1b6cbf7056a24ac160891118ba24cc0038935008e2b3407488070e5a20ec59d4367927617a449b43658dc220d45f3835d821a1b4a1aac12b055909b61368918869f001c623418b8daa1b4c171810d88ae045206dc45302e62e5a057c10d021e02bc06d40e78992013c2e180e71826006c0c580950772241a0abcaed0bee055a19cc6690cda11dc4d189a712e215944ce433192f22f7c4d643258fda1f5c5598806863f2a045238c76863b11941214149808e052218dcd0318210c565a5869686270bac26186aa8623262c27b89a486130e9c45d42f7953e1a5a17ac007131d0abe4d1899712a624944e1851d02fe13c43578cab15cd0a66003895e850b013c63280fb152a05b40c5428188ca13c43fd427b91b223744848c1911d109de63e898884db0da448b426788fa135a12fc9811672) (q (ReplayFast.packedGroup 6 0x23a464488d9057a034c032433f80ee01e402b807b00aa016405084430a96356214ec11f120201dc03c807b00aa0164356829d073d081e33f88ec8143015c03d805900f2015403b8a0b067e23841c08909057e0edc48683b911f20f8c41c870500ae01ec02c807900aa01dc5058207120a028404e81ed038a189444d43e3857e1a5a1dcc2bf035e2d6c5458c8a840f028405185e3040d0ede19f88e10702242415f805700f6016403c805500ee07f633e8881035e07f21c0c381074719d448643818642015c03d805900f2015403b8a0b07020e8c33c88ec874713fc6708c3e873f0c0415b8ddf16dd0e0603d807900ee016402a829d8cee0a7219fc3390cf6242219cc05700b201dc03c807b00aa1a144408681121a282c59d883314be1a1c48588ec84eb1a0448641fd83fa1a5a103c2750d2d07f651a8c8a806700cc3f641c185d21bac14185bf03fa19ec103819b03810c6e4d18db913110c362a5899085cb001c45e42d1975a1aea053c2d9014d0a5614a82a284fb117428f853e84eb28f4322421f8a420fea0fac45d0c2e07d200bc1af057e005c113821f1ada06aa00bc71d0e321e143888017061904ce57e8be9055904964d084f7130d02961258275109500be04b80930875004e09280130c2609f4369885b014a1a8401786da8027184c4f38125050a04cc33c8b3d0342001c1c08145002625944ae895912d609345b48b890fed004e0a2832100260b444c389bf179219dc4d542d1828a0b444988933126a25045be8b891af50b46232826b05a2266c4d382af1af61fac3f787991046134c2e88bca85a3178c172401392ee22c4474896d12de24bc4b8897d0c32185c2b0851d0bc62df418d884b108a213c1f883ed0ff21f2c3cb87f11672135c43483fb01621c84009842a8597178c607428584fa049430985950b2e1b6c29a873e84ef0ce41364255948e1f2c3f5884b0d760e8a092c613024a279c16541258c2604941b98254824b19e4190861307020dcc19f8007077219ec2128ae710961fe430a83b712460c044d086b504ee049423b82ed05a225dc264867701122c3452083050e5215a414b8b2d050a2652168c3e3070109564d9839f070209f4309811f07ce0bb41fe82d10992013c3f986db055a036c12a43fd870219e41f1c277000e0ee4190890f07c50f9e49c8381067e0c841e583e38cee0c121cfc3810c2a2484003899f0cf60e7a1dcc8b309e218544cf439f823e0e0419084f1076e1fdc425884f10a21f2c3f88709113e0e7c33c895a873f0ae41cf43b792a2259457382b9109e21443f88709073f184c180817f066618ec36d83878a3615121c0c61306420fdc00389a313ce270c278867b12a60dcc4b38ae710961f2c68a867913110d9e3a5812909b10cfe4b389650c2a258a13bc27713090c164d489ab0c2a26b2172c3e30fed0b464ba861512ed0b2e4dc885d138509f6309869d0da50556023822914b103060608154849b147414c4243808e147440381070a85089e2fb8568842f13c41fe41d793460fdc44f8952824b15fc180832b051a18d40eb85e3042e30ac46e88a5126224d442582430ff21f2c092828f11461a946db41d78d6a0b8c31a8987044e24ec15b83010656075c4de828d0afe0f2c33b81248487212c53d8a67042e19dc49f422787fe13dc4d189a1042f178c16841c38c3a2a420d3c977185625e20bbc87111fd059622b812a825f1ad405686b7044e1ad4056827d0d6d02b612180ac81db11f429480ed094d02b610b8177088a290421c8047015a1ad4097883914062d944198007037a2aec44b8635026a0594219413589ee04d20bbc44d00ee01e403d842c82cb1ad40bb8a21015a04bc4198a5f000e06f417184f115ce0cfa056c6b5000e06f427882e302ee28840e18431112e036416582430852069c172804f0b8207740568165172e0ab423580f5073e0f9a0d3c6b5000e06f427882430852070c218804f112e170421c84c5098210cc0d3808d811a2c7a121c6b5000e06f427881771442110429086b5000e06f4278821702ee28840e18abb089a225c31a82c702fe110434b851f107620f421687f10e1201e42a48d4b1811085e35a81771442001c1718305037a13ec077c0ef0d7d04be097869683871ad400381bd05c611140e186b702ee2884023843914822aec22688970c6a13c459d80d9106620e441d815d0596297c50187f1034e1afc5b28c3f060a085c09a86870865085e0bb8a210d6a070c35b8445167620ec3f88a7d1072280c27880470872290422682c702fe090c220845b0a36148410b842d0b1209342c1433f8d0e0b2a154cbcd0d7d09f633d82cb0d6a001c0de832102ee09f451041c38386069c0c3867b05961ad400381bd064205dc510842904fb19e421980d309ee36dc3e583b683870e1c2148177144210e435a817f0842070a113c387085105de35a80910d6e111444b86eb06e61d0c36a862b02870ee41c0812b02e220b2048c8970122146c0a186130551050e048851b02ee1114520843904fa011c2188b3b1072280c52e8583034e0e342148007028610cc25e84b2812305dc214843904fa2cec41c8a03008e11145208897000e089c19f81430bd2184c31684330122160c3ac84bd14950cfe13e86b5167620ec3f88691088a225c2ef80070dce06f4278853f08b2194c32c82830b95) (ReplayFast.packedGroup 6 0x4018826083db00c418741c1806200044ec41ad8002120a016c001006200b2036c001006201b20b5c0010359054e00080311a190546018851282830004635410f8002233a005c001001503e600086f881cf000437940ad80021bda051c0010ddd027e000803113a1024600080310e49021601880010e4102060008031010901fe018871c80c300c4030407b80621c6203cc0310e2d01de0188b0a80d300c42654053849a257201cc44505a100de4d789c5137a1adc5948a44806b268c27b8988800b11dc2768aea800300e401b8005115a00d44688001118a22a415f8b03114900de029803700ed014e02988d500d220cc52f8c1105c901de02988d5000a22b401a809111a101a601a869711a101960568c10806f1a0c01b40538cfe00da01cc687006d001601b803511a200e415d80048073014c45c803511a2011c18a803880af076416c82aa80a700d4468805311420b1c04040538002231401b84bd18ce07ec02b403b875232e42d1862f0b320c644534037806e22e400083ab118900de24f88b5006a234402381510e5a20ec01a8b3b11a100d601b803b00a622e401a8ab10cf222d423a8064806b00d445687c70002231403488b1000e19ec37288bd115219e445a889f11420bac1f24039806e201c1724035823e1d7c00088c5007200d433b88c1167a07ac45240698cf222d433b88c106d2014c45c8475006e00ec33a88d51c0a1f1c5588065894a147417240538cf6014c4568065114201dc45282c3000223140f388b10cee230401c8035115201a40f5407780022cf44624053800223140f3806500a622c433b8077038219d446688d50872001c1428281117901de4528001118a079c458867711820194450867b11520af467d80698ec22a0433c88b501a60cda032c001075e2312001c5af13f100062bf800301120194001800100ee22e401c803516ca200c4058a810ed201e4460807b00fe22940348cfb03d60af44568313114101fe5b28079118220243da8003000201dc45c803500760b6c33c8c0d116a22c41b483c680f7047c00140798cee000e03b88b900f2228465880791142234403b88b9115a000c15d8c21115101e6468807900f601fc4568081806a00dc0bf8a7f0d2d01fe03c832b00f601fc04f88a480ff01e431a8047010201fc01c803500760bdc34b88390e0a280c0f685890b16087413885530c461f243b9409f800201e4082807711720b4c0a9807d8eb21b5203dc10505820b1c16488a9115a05ac4524079808e233458f803b00f90006000807b11a2011c01d807900fb20e45018b83119101e603d8b1f11a1000600086e7119900064568001115201ec4688077117201e403d800391a2011c0014079858e01e2002c6871151000603d88d1008e000445682bb00071a5c41c8a0300ca2d92000c09f0062001c45e86e111aa1abc27886e7119a01ec468804701020014001807d00022154419883914be1e645018c11042e0b2c6198b650bf2226437e866d06cd027e03d88d100ee22e434b8b47057e228451b88a480f719dc460854b00ee22e401c803b000e1b7437188bd11aa2334125884b100a0a142c340799842228203bc007117a11f43478039006e00ec28e84ad0fb2280c032858880d301a446688c1114a2dcc2f9867511a901a6460854b0b7a16fc45888a5035e289465340658aa6232202cc14504ed015e3ac80f880ab141c62440338062008c01a87228063050401881fd121a01a447880331212027c051832509e215143f687cb0cf223b444f811e8063236410388ed03fa24340198909021e00c447a84f700ca2374176807700f2015c03d805500b2110c03488f10d1e027c051832510be105c3f688e904f61f5c33d86e50dc6039a103c0330cf224220fec0330cea2422073cccb01cd01a6019890900ca237416d8033121219e40fe88e5021e00cc48488ed006223d410388e900d20cfa103c8ed00662424087803111ea13b410381fd11ca027c0518675023e24343578ae7109e1fc4371838710c1081e0fe88e50066242403b807900ae01ec02a8059021e019446e8c0d0cee19e4474888111da00c447a806986d2015c02c8065014613b40348bde83fb01dc03c805700f6015402c80331212019446e82e9028219dc3728881181a23a433c88ed06d213b423b8a491a11043e019890900ca2cf446e40a78c2a31a204ec2ab014e0aca019c1fd11ca0ce4470827500ca237404e809f0d2e00cc41d883d064a29f438488f1053a243451b88d9021e034c10343258a3a050213ac2b5008e027c051814104ea23c428e83250a8d09d60fe88e5057623841638c2111b107f60fe8275121907f60fe814084eb35a4019c09f014600cc2a341fd89e20e7c59d40a197ce2bba032c07700f2015c03d805500b2019448480a1121a0e0447282c504ea07f44704275814209d21cfc83b0fe230fa1c0c0a1121a0194484839f057e0e021cfc0a1121a19fc476814109da0194484809f01461a5c41d87f11ad21502050c0651212050403b807900ae01ec02a80590142110c2788c3f150a2c7a1c0c68111c101961d1814109e21abc032890500ee01e402b807b00aa01640518677110217cc3fd806500250cfe33b88f8853b0c045b7406580ee01e402b807b00aa0164050809d013e0a744728677023e19e444088ed006223d423b84f7067e))))) (q (q (q (ReplayFast.packedGroup 6 0x14e01f802d00a21b4c1d782dd0d9e0592028c03f005a0b7436d862f026500b601f802d026200fc072802d8cf600fc02c802d17c6001c0018db90d6a04b41258677165500b602c867709fe014c42787f1007e00b45f18050805b13fc42787f100a6061429f84590a86001c001847710961f2c24886af108a1e5c26b813b09a6123c1a4840906b202c43eb87f9007e11940528661005a05fc083895900aa1292016c91f0be62cf4488802d0ad10296003800308ee1f2c24783590fae3394664891700ab0e3459e83de80a30fdc5b58966807f041435a803f00b2014c003800308ee13fc33d8677023e0224096805100aa0ab407480a480ab1abc1808b2b12c601542f9854b0526100a052c6af08ee13fc6dc8b8b1096211442787f90f961f5c40287970fe21cac2478c9d18de201c26984d704fa10341a482bd132626440ad8aed04e9014633b867b007e016408282dd05b6014202cc2d70dca059202ac96712c202944b14051800e000c028896712c2258c4a1892d035e0292028c3c1000e000c357847709fe0144425884d109e21443e588230fe21c240eb80550602345411a81751221015627f8913125621ac4a6817f04d617cc02a8549015218fa028c6af18221afc573825d165500fe0c38677000e000c357847709fe121c35a811f007e12fc136812f0286041412a403f823e001c00186af09fe121c35a80511aaa12cc1c686d50dc6218402c87cd0f961ecc4258ae7007d01460c8816b0202047c0038003090e1ad4299875909621d0c15581d504ae1e1c0288c1f0da61a746dc890710961f2c02c419182d6047c00380030d5e13fc24386b50d421a8c16b8ae50daa04bc299875909621d0c483825500b105ae25a85330a6a112c47f4129816204ec094414386e61b9416b86d505560ab422b87ce823b1b8c36a8a690285008601082f28027047459e86770cf605ac37286e3002505ae0b580070cf2079c0a2898d055e266c0de89290cf6255c6ae819112d506f60b58c190cee0f9433d86d305d61894009419185ae0dcc31783550da9004e009887a82d705ac3718a69023905b600382e282d7270c4be80070cf205144c68677136207c43e689fd04ca26fa0a8c9c5137a27044db85530c2a1de20a3c3370db5014e029851b1aa9048629d833281ab1db404f4053957a1b8c0a38007000613c40b585e300a603540b6826b157a1b8c00987f7109a208c320853b024219ec1a7412184d60adc29c40df829a109a06ac00701aa19dc62740d5967a037c0f2800700061abc55e86e300a61ad42a580d5025a0d3c2f989df0602212c42688450af61fe440288230f620a3c54d8437035204842908091013e1ea40d6815101be0734009858682a31abc1a380e707320a2c14085810e4d0486402847d0a521a3c39481cd051605442c440d5800e000c28e828d167a037c2a5855d03ca001c0018abd0dc6014c35a851b132e148428f81210be60294426882310260c34048875501aa06cc0c888ca81ab2ed467940cd819a035401840df81be264a0b6c0df126505ae4ca80df8a3a001c00140d181be03420b2c6d5055a059436940d185ce0342090c99b1322265c12582f4803f1ac430a8223147e18fc00f81f88223013c16c8075172e075410282790222357a067c0f707f101d602782d902d601d4067837502da074c07a812082db080c118820482d70dfc23483e88247234c095811502da048a070c1c31a71000e00180e081530b0c5b580a91a62337c1818079049e05aa054c7910d79000e08f81bd002626844d18677133a000c49a8b990fea27f4509884d180202a461541bd800624d433b899d0cea269c33d894b039e257c19081bd06a5073e37186d51bda050a082c6e302861b52001c6750cf2051400140e18cea269a001c0030cf22602001c677133a041448e80e1183225c41b48675134e000c32f87cb1096073a001c677133a041448e80e1183225c41b48675134e130c64880030642290456089a281c3038437189a281c319d44d38105123a19dc4ce84870be62cf44cf80e112e21b944af811f0132212c3fc87cb051e1ec410b841d04bd05a634089a6820b047c0828675134e0a7c0e882fb05d21b9419e816905e5074633a89a7053e034c33b899d0642074442587cb1602320c4c789710dca21ba0e8c677133a1b042f481d0853f034c082895f05720c0414f884b15ce19ac170429f8f961dec2488671053d06ee42481ba82871b4c22b874302850cde04b809302290736048875d03990cbe583871b13290c9617c825710ad098656e8076818b05f40bc80c4848309041304147828e265a18fc3ef12a10c6641087ed155e0c4c591431594ee2da2189c17904390c3e09786ba861b187420d42f79332147400389a485db02b40484189843a062207cc0f90e950b9617f832e85a7252423e894a857b0c344c94031814601da00bc08500ed00060188001002d04d600080310269070e00080310385091600080310489055e000803102ad017e018805e853b0004018831e850b00040188d4e846700c4119427b8062237a006c03100020032021c001008500460188010818b000401880c4802b00c400a4277800200c43c9427580620f5a138c0011899098601886f4849b00c430141ab806206aa10ec0010062216210bc03100021a92103c031069507f60008d6c83f7) (ReplayFast.packedGroup 6 0x20cc540856903520aec43b8a83083e203c0678361016a184c3b58add041a10f407140cf815a267400189a5007a257c053894b00aa20e441189a10bc210dc28d80bf0012199c4198a810ad206a415d88771506107c407809f0eda1ee4106843d176a038a05fc619083502d6056899d0006269401e895f014e252c15d805510662a04541841f107a1c2441c882310fa059c1b082e50c2631d403b40b184d6011c55a8333016205f408780e0815b01d433e89a6814f01d40b4407f80f22fca03ac8b70011015600189a5007a2c3c4af40098012252c02a80be801f19b42b1800e80ab0154004894b02d2309c03a8003134a1a5c4198a5f036e1aea02ac0090d0e252a004c04500fe269c4d080090142268c2f08190801300f44af8003134a0aec43e8009051601544d180a18dbe2efc01f81070da500262a9803d12be000c4d282bb10fa02b44d189c914a218540538055106620e4231845d001202d440788230686088c0c082ff014102b600189a50dbe00fc4c7867f02c901562a980471392185405388331072118c22e880f1406088c2eb8b8313ea0d341f9819500a901fe03f89a0811f0a2c056407f807a257c180808f133a1a0c03f408f96322984047407f8d6a000c4d2803d12be051406c403d808a00f44d3807f0dc21b4c36a875904b2363203fc03d134e01fc3748317177e1b4c61b810c80ff00f44d3857f0dc2062a01ec03d1346026c3738dd5020e1b5201ec03d03ca000c4d2814b129601d44e488391406208c4198a5f0656011c43e89a1116e27d430a80cf17aa339c6198240807b000c4d2814b129601d44e48839104620cc4078a5f10fa24d407a81c70392268445b8615019e178c0a78a3f186601fc01e40f58006269403a89c91072280c02389f51341033e28185ef05a1026e373870701332f843ac408f8006269403a8696808b01144cf4019829a0062022c003008a04c419b811901322c0c6f6809b028a023c48e82d5159a033c15580db089e077c07a8683075a09cc1ab408f8232269c04d85030a0a051404c8ded134604ac4a58b03126a000c03a89a510fa05ac34b88331506297c14381af00ee023c0fe86f08137000c4d280991bda268c08c89a700ea1a5c4198a5f02f50266022851b0262263c00189a50232257c04d894b0132269c18080750d2e20cc52f868302b6267204cc003134e269403a869710761fc44188ab11066297c523887d130205145bd8d1502a6080462980990d322d8407882250e6e01da04dc95f0006269402281310232269c03a869710622ac44c7851b0d0e26040a28201088203a404d891c8257000c08c89a700ea0114098898f0a36269452d80e90d0e031c4c04119808a04c408c895f0dc212140954119808a04c419b8119056605cc06d8af90b3904660c281b1059e24740bf828d03b224d40e281750d6a011428d887d030e268c08c826b107220ec41e87050fe21c242028cbf0666203409f81ec8363076449a81c5000626940ba80450262263c4a58ac310721c140c389a304d607a40d781918cfa26720c3c6df14d1061600189a502ea0114098898f0a360ab407480c7030719fc4c04175808a04c415a817517f624d20bac003134a0b14164895f06ca247208cc0030d2e2692022c00311ce1b5436d862f0c4a2e5c02282ab056605bc17983350d921bb2022c003134a1b6c473862f172e18944d189a10c2607140ec81df0b1e24d442b813702de0ab415a869b1072208c38281191296296c4af8b45008a17844ce41198006269436d86251346076449a88e70c5e2e5c0ef885702de0ab415a869b10721c144118833150204dc2c781c502b22684309887d17322674022895f106a269c17185e303f5011669c8b551b6a1164022811912e104ce0e287628223003c14b856a80fb16ec03e40df85e2034606f82f8819f0b5409940a184c20fca03ac075014202fe342899c8143000c4d280a113022cec4198a5f12162682050c68700eb0ad400189a512960aec15f82c1126a247405f88b70006257c4a589a501420eec26280d1019e01d44d181110b6216ec4cf899d02ea17cc0238b3b06f21bc441981b1040d044626280d1019e044203ac4c50b8201d2067c183019d02864af818512be061c4d186e701420ab20c3cc5d131e000c4d28971152e268205fc003134a0b0448e82b518ba000c4d282bf126a0aec4af80bf030b2c0c4cf40bf817e263c4c08003134a0afc49a82bb12be1ad40a289a105c6154c0c2884b0fee1afc4d182fb05061b9c19d4185808e1f2c3948291167105ee3fb89a082eb152c0b5c68313390596551898082c7263c0b28003134a041c36a8bbf0dce269c171895f0602036415d8163108d05966ea895f00062694561883314be1b4c36f89a705c603644ee8163984e1a0c097415f84c602020adcb191341054e28382bb06621a5c20a8757106505461e881508277186404f412d89e22e3a095c35d0da9041e315810d025605c429e8cf10565039635787e310960862058c32d02be0cca054cc2b0249008e011802703dd02060408328814b248420e897480eb01d40ee8b9680fb06e465240598602212c3bd8a1905721fe45b9854b10a21c242b3815313da0d7c0d881a901461dcc0bd807680ab02b43dd405387ea058a028c7971a0d00fe5f0807c805b014401682dd007e014c34e8bc70265)) (q (ReplayFast.packedGroup 6 0x5b430380bd015601440458759003a2fe40cd80191ba615f404a84b9096a0f3c1da40518026026c0638011017a0534303812705f60ab41598007012e024c5e1825b04a6078400d86db0a36035406885b5076a12dc02882cf0d0e133a028c013000e000c0b682ef1596309c35f80ef108a01444c540d18cae15f421180d108de0f3425b40d5854a06ea068c42307b211ba055c2b30156022c12d814681570be409382b3000e066c00c81711ba615f41ac80aa8117078c312808b0b3e1b6c229853d153902f60a68607024e0bec15682b302da0e940ec8c8d03e615f41ac806f01571a0c038c0070006309c0d086bf109621143e58797091e311426b406f8eb212d436d84b9079e18ac5524011800e037c0098011000e01bc04b825904ae094436d86d3055601c41798bed01560cdc07f8685096203ec0ff82ef080216dc1ab83770af21c2a055c013000e004403782590da6095c03882f317da1bb2038c013000e004403782590db6094404b80c700062f4c213807108020cdc09884b10d060d5c613835906ee15e42b9846f0cae219c0558477174101be42b821500de109a008c00700c6084c00840638efe0062008c209002100d60038697106600d4092896501b2254201ac80f14be001c001806309ee00d42f1838a80c72dd435f87f70602259a008c013000e00f415582b5031a031c0b680d50db61b5430980bd01b6040407d8b970c561bb40a5833505e6049c213813900c61a0c0038c2700061a5c419883b148e297c53e886307422dd434b883314be1afc18386bb0f321fdc00889b5035a055406884d880c7004c4de8be5136e27043fb85e300c5036e0098007007a0aac06380d50db61b5405e803195e600c205ec0130c4a2be4376816f14e900c6003803d05560ad40c680e902da00c434b88331062297c55880db132a06fc05e40db81d2001c4038002817b03a400386bf0fee0bec05e82f30c5605bc5cb40318026001c0018891137a26645f282f708fa306c3ea87d70f3200b426b84d30be2174c3cd8bf5017600c206ac013000e00f415582b501d2000c0b6851b02e61d6406d810d02062cbc16a82cf15e6033c4cc8be512d22554573884b0fae306a067c007000605b434b88311562306c4ae8949037e0362063c013000e000c4e28047019e035436d80c70032084c0cf875905660aac4cd810301d20b5416782d9100e2d2c1c240c7818e0acc19280c701aa1b6c093851b00260ab415a89c50d3620cc3cc868301a7001c001816d131a051468340c7800e010400980e901aa1b6c28d89c5000e025c06f825705560ad407582f317a6109c0388401018e004c4e2800700061a1425880fb12ae3154494898d01a60012075c00701be095c10780d50da62fb40758685064d03ae00980d50da6001c04b80df04ae2fb44b582ab056a03a436d851b138a01c420080eb01f6031e34180c681d7004c28d89c5000e24a419b844101fe12c462a8144818f266c063898c81ab033c06a80e301d6369c42b40eb800e109c037814d0fb5038e0098613138a0acc15681c50f0e0ad431789b9022e280c41c89c881ab033c0038019033e0354159401985e2006417c40d58026001c01e82ab019e09645cb862b08ae1b5406a810305aa1bb206ac013138a001c00180fb125203540a58957167620cc523889f0d06263206ac0130dd903461458030819f004c0038093019e05cc0b780f702021b5442b82f3007a0aac5f686ed0026013434282ee819f0acc06786db0a7a05c467840cf80260ab415a82b3038a271402389bf0c26033c09b8bf913722c1c5018ae8819f004c15682b30126007429e86d5019e18942c9858f138e020c06a80d1045e0bc4070c3350dd9035600980070006266c23e89c506b20df44c68145174103462be86850375033e04a801d0a7a1b5415682b3012618cc0f186470dce374c16c81f3009a15f41a88af6816b004c30989c5055a0acc15a8132815f004c26e404d802627140f28635125225ac163899b008e2254003800308fa0f841578697088220c441d883d09e613bc2768ab114fa1fc438480ed094e2fbc207854701d60e3405a89b915e20e5403f8467101a1f043e187c5010a028c39787130aae072c1058199009a0a2405740b58c4a111a056c23f12f1029e0038002811305f41894075833a068a02ac0d5041900ae496802b12c90116276895a8083215c213806f029a1c0a01ec19f01a23052009c679002500b652f8c10802719d4009802d007a050c4ad403d807a19d4009802d1a0a24c402080030d5e047c1e5811d131100f633a82db17f60414009802d0cee260c4c485f30082000c35781450d76212c3eb8805002600b433b8983167a26142a5808905b60ab40748b3d130a0aac0e287f30082000c2c286130db61d64403897e80630fc41f6803080130aec6ba4003814e252c00189a300ea269c36f803f02c5000e056899d014e252c02a8839104620cc4078a831502000c4d2803d12be0aec004866710fa107c4d088770bc215a40d480bf016a0384071807703ea033c30a804481c7029c4a580550006269401e895f057621dc41d87f10819038603a89a7014e252c02a88331506000c4d2803d12be0aec004866b18f6060a067c76b15ba08345ed80e2816b00f44af8003134a029c4a580551072208c056899d1342178405f80090cce) (ReplayFast.packedGroup 6 0x1040318209007a006c0088003137a33044e0803115ae00d2018c013138202bc1e886130ef100b6009800700320084020803d0556006c0a582cf054e046c3ac88f68043001c00c80df04b21b6c19b8013000e006406f825705560ad410980510022006c586800302da03f452086ed15ae052c01083b3003b13c4168401b8026006400880070006006c0a58687028a007431680df0db6095c28d8337055603ec03789c50d6e25a4493802d0fd62daa00ec007008200f415582cf054e0bcc08d816f0eb208e45cb401b8026006400d8011000e05b4344801d006e0104026862b172e0404018404d8026001c00c816d00221a2400e8037008200f415582b5025e006c07480030db6375428d81730eb200e45798103019e212c16c89af136e24fc4aa87f916e500de009812f0036290431a80070006014431680df0dce1b6c1048257042600e419b82ab1096213407f80fb09620ad453d88130d2e22444de89af136e25544b489270bba01641f5897b06ea0d5a00ec01300221a2400c80e9000e000c44a89c5137e26c42738957003a014431680df0dce1b6c12b821312d6146c19b82bb01fe03ec2578697068a030449483e100e220cc41d84eb09e613bc5408a7d093a1814084835900ee032460381a90145007600989c5003203a40038041007a0aac15a869710622ac400e86db0daa18ac3738b9701ee040402682ee803b004c4e28047000e000c28d87591836266a00dc0070c4a1b6c0b98131066e0454020803d176d0066008800700060acc15681c5056a00645fc81d903c2215c093801b003a18946ea86db0a3614f43ac8b9706121a5c41988391062297c3cc8705156200dc34380391362139c4ab899b12822e544b5897d03d6103c1df8c06807304bc6084037800e05b40a2803901a5007600980370daa004400c82b300360ab415a81d90d2e20cc52f8b0d000e000c00e86ec806f004400c82b303c2006c15682b503b21a5c4198a5f161a2fe400380030a7a1d6408680af003b052c60884128037004c159801903b2004435b89c503c22fe442b812702da006c00e86d50043004c4e08011000e000c01a814b0dd90076009816d0022006415981e117f2215c09389c50d6e006c4e081d9000e000c29e8759006a04340a580ae8037004c00380030c4a2f9436d8c110a361d6442289990f2e099a00cc013055a0ad415981c50022001c001816d0036067c60a81d305f2006417d82a702e21b6c3098065004226bc5f2893f12aa06bc01b401b8026006c0088a41055a0ad415981c502da215c0f18a65003a0b345868211015e2e5c30980e308aa115c25c8af300e620444258b4905f60f4459582f10ec608242eb89b280e7004c4028a7b0d2e032a00dc01300220ab41598007012e024c0288bc3074a096c12b86db05e20be419a82a7029a0bbc0ff86890036037419b8007159612f41da8d470a2e0f4c24e4071802224a4220896b0dce2b5c58683b280df0ad40b6814b059a1a5c4198a5f061e25044b586a9125101460498097000e1b4c47f825901bd007600882ad059a299415981d300de07dc64680510a7a1d64083801d022901be6a1822f15e901460098a65055a0b6416682b303b20ad4008800700061b6c309862b172e0564032812f1822212c53d869707a20142032c9b1016a26e2028c013000e000c0b689c5137a26bc35b89b712d22f9449386bd155a05fc42682a9102609240ed8080806b004c0b689c5137a26bc49f89550596273c5ad40219482011c34b88331072297c501858500ca26e200ec4490cad0046009801d05e20044159825700ea305411782f3024e0ab415a80c7000e000c0b686830d0a00840458c2703b2323416c8a650afa0d64037807103420f4434b8833107629ec5238a5f14fa03941d0827f091e3044431855302ba25fa010c0130d0a1a0c00e82f100220acc60a8257042a01d41178209055a0ad4063816d00420e2453280af02a2184c01a402180261a14341801d05e6049c00882b305e2095c15682b5018e001c001816d00422e5c68d862f03421b6c057851b159a309c26b87e30e9e1f2c53d884f07421a5c3fb89c080430044159801d05e2305412b821500e6001c34182f3018e0254010853d0106100436d859306ae0d640098c2706f5007600882b3003a067c12b822c803b004415682b3003a014403e8bf903b2078405480ab172e1a1429e860f066a1b5203ec051003a0be400882ad056608442b786850c1e299419a8acd013602ac0bb4051803a004403e805101530ab4159858f0da60cd405740518026004400e807d191a0be415682b3000e084400c81e3012e014203ec01d05f2053417d8011055a0ad415981c5018e05b405e83a503b20b3453281f304220c9c057857d172e184c22b845506b212e4054807d002603444de8999138226dc4bd8b7f1855034634b88331072297c50181a701a226ec4da8a6f132d03460098af318560cbc4d940a9800e068406886971066297c35f80a90635034600989bd13820c442b0898a817b007417c80110566026c05580bd04221e1c08a86da817b004c00882b3015600741568bf903c22e5c29e80e10da902ae0038095012e00640f1862f07a9026e17c82b3000e020c00c809b012e346c0f140838422020c500409b80260ab4028c0e111fd007617c814d05f6004415980c7000e))) (q (q (ReplayFast.packedGroup 6 0x42c0378789006d006e03280630bc200c2008c23b1311000e028803d000e296400d8003002200f402380a712a20e0c358879b08fa0eac4a4401d886a11f41cd87a70f561ee439e80f1016e135c26a86b1080e0fd200dc003003a2514028803d000e250c2bf8047014e1a0c4a38477000a13b434b8833106220ec5238ab10fe2123c013853f007625242078ca908fe10d400d4027803a2514001803b069d0076053803d00a2001c001802712a61894016851b069e29544ab86971066297c01c8a0111ce167c00e402d807a01440038a77004e00b4053803d00a2001c4a1804710d6150c0bf803f12ae1a5c4198a5f026a024c01c403f8006009c0c38952805b029c01f802c804f254401e801100a2001c4a180030afe21ac05384650d3620e441d8a7b10461ecc3f8802718c20c54557823709da05e40bf80430bc2179c02a807900c2185c38787a31b6a01241b840438632185c5924027807a1a6c41d87f110721ecc411846510d6148428f851d004e019c1d88245017e1c3404887a900b60c74021804907da10641e4835b0739016e27780aa804f147c01e869b10761fc441c8823106604b44ab867f004d01562f385e502fa031403c813a804f119401e86b1008e21ac4a3847709da1e6c2a485cf01890046028803d000e01540538011005a255c34b8a6116e90046028803d000e009c0088832803713b401e800512920d3c1ee824310d20e6c06b87350f55004602a801100a200f40038943014e19f44a88953129a22bc00d803f89da00fa00dc03d0d2e20e441180bf107a1c2441d87f1150219bc2b4819310ee203c3cc86710cd621ac00d8091013e1e7c3b6809500b601fc26985dd1726083204ac799148e19c433580bb01660a8c26c807f87da07e4021c4650152019a00dc03d0d2e20f4384883b0fe219c4337866b10d605e4290880d0a8a135c00d81610085016e1b1821f05d90156338866b00a200f400389430006029c013883310761e643f88055128e001427680b3043e006452a851b0882135c434811280ab014401e8007004e20cc52f80a70cfe255c3418038802319c43358051007a001c00180a70a3e00444a9895107de009c419879909a6061c01640278d2e00f2008c051007a001c008802701e61f8a008c011129a029c33e802c804f029c28f86710cd60c7c269401188ba029c28f86710cde19ac028803d000e250c34b883310722a043cc882311562cc43228bcb0c7a064c134843f09a60f0c008401b84d6098c134803d0d2e20ec3f8883315022cc42b3819303661d4404281790a4210342a1801189e6009a001c03d0022029c4a886b10006006c4ab812f005a0b4200dc0a7003611dc01fc67f128d006e008800300a2250c02d86df0d9600f44a78011129a000c34b8833008e25440538229013220ec3f888391406203c54080511286016c36f863500360c2c4358763152601542f585ed007e19fc4a4834f128e21a442f839700fd01560cb86b10ad202542eb82470436015204cc03d00061a5c41d87f1014e01444a1867f043e251a02dc03d129e2534185804712a610941a086970ec62cc44198839031e2a044118c6300b62d140d989fb0ea1006e01e801b140620e404c401b803620e401e809980061a5a00dc9fd0035017636f8099177d006e008894d0006017400c803d014e1b7c33f803f128e0684276801a80bb254401e894f129a011c4a98425068231a45c183bd1621000e02880030079004633e80108067119469c863d0c86098c019839100ba14840488711015e02240bf8cd5185902be2a48411015713cc10e403388ca190c13182211a720f241e28cd5071e2abc2a485210a3e13cc01940a98112152202ec4650a8e3184044405180321b8436986d508ae29cc0288171172d016e02e805a80bf29cc00c405b80b6017a011c023035500360068a4c81370aec20f4025804a0332014c0290509009e013827a812f00a413840958d62076a046c4ed17bd013e1b68072800f2fdc00182bb000e258c15a8bfa800f000c15d800712ba000c15d82c1122a28dc5fb400780060aec0038959167620c45588a89014d001e5fb800305760b0448a841d000e03a44ae8047163e20c455888070531001e5fb800305760b043ca891480072fdc15a800317f6253a001c08d000e0b4c4a48003069e011c15a8b1f10622ac4027408d97ee250c1638a371225013e25380e90561000e24f834f17ee011c0e281d9173a000c4a28393167620e44188a0307b5000e5fb81d912860b1c489800312a62e740e28047163e20e450189f512a1000e15a8bf700322e7400185c1009e1b7c20e81230da9000e5fb804f0b8213042628949128e001c00184ed0119024e34189468027004c17b408b80261ada043c01315e5020e0098a8e80fb004c0434075802633ba039c013127d01c6009889080df004c4b44065802626f2031c01313810166009897a809b004c4cc40418026262a01ec01312a900de0098926806b004c4db4031802626ba016c4f112ad008660d847d017202dc339874f09ad00763138b9680370da45d0401980260064008800702da006c5868021008200f403182ab04120ad4016801d138a26fc27383b30d2e2b5c41980af101e184c2eb401d800e00640108041007a0aac15a801100362c340b68031000e00740014031802600b400380190042) (ReplayFast.packedGroup 5 0x291c23b84ed091e26a401f8a29008e26ac1828a5113ea016c66a82951b920142000c0110d02001c00e8003014e1ad434b8833148e00f401f8a2908ee20ec3f8883914061c145418a81008e13b4002889f043e0234629848f00da0d8c00b801f001200340078667166a093413e800104ea24e40528060803f291c23b84ed091e0d8c01e803f14521e64335802d00aa1d243dd851f00a5005e523803f14521ac40214011814219fc3408003000e007434b88331072208c501883b0fe2256c4c48983014e2a043d98875130a2a0c04d80171312260c4c38011003d00763408007014e19fc2bf8025004200a44b08697106620c441d8a470f322ac43f8821f003a0eac4c84029804219fc3408187000e00ac001400f8d2e20cc523803f1502011c0078d1f02920a2c014811080571a5c4198a4715020094053802f008a259c0158057074d00be05386971066291c01f803d145220ec3f8883115621e645418a810afe00bc04d807709da227c002821f18a6123c10b801d03fa30d40198995191e248a017cab10afe029c10f83ab003a265a010c67f0042260a012c3ab0341008633f8681000e00840c3898880431a5c4188ab1130e30d42d983ab03b225fc017809d0042215a007c66f0d2e20cc5418a47008e00f40048d1f0a9e009400782a080c320ec3f88831156220cc3cc8a4712c6264c10f801d89da123c24880470a3a103c439885f048611fc205801c80ab291c64e8a4708ee123c1b18d1f01f2015202ec4fd0455016e3cc86b108ee134c02a83f1005a1d2202ac477148e0152021ca8100861814523854d008e0c8c0a0879b051600a4249829711dd01563cc84910252341a021cb1500850146440821d04420bf40904049805a01ea021c60500ed00fe23b84f9166d00f623b836b09e900ce2b4847b015900b6144808e804f039c05180b10369005e2a5804700661874232802d004e005a010c0a7008e201c0748bf8802f005c2a4854709e601e4010403b8a8614fc13e8463002d00e600182b5056e01f4155402d8bea2c6a013c54b0c3628e2010c521013d007e59d8c3506f220cc41c81a9101e208c00f401b8032006c33e8030802f05f40bc801680371574045801b0cfe010200dc55d0116006c035802100ba0132010c0a709da157403286b1003617b42f5854d093e004c03886130c5a1894315803501062e5c0ac802d0faa200c0138c2f0042149c039839500d21612016c0a708fa01943588a470f321e6c59c848f1a0e02cc0ab8127031a300a013c55d003601940458625006a029c24f801301061f5423e84a701d2200c316862b172e184c276854d0d02161401e81c514d6)) (q (ReplayFast.packedGroup 4 0x1a0400180010062001401a804109da291c01f801b05390016000806f0d0215fc01c80010cfe1a040018187014e0104018806f000a1d843c787eb07560134009886d00c613b413e806f043e01c402680131af6357442f8543006e118c044805700e606bc0f7802303d2012c0428dc90e1e0bf403c400786d2356423282df02790016031857f014e13b423b803100de01c45238a83007e00f444f808d193a123c01b806d06c6015c039826b03821c3c39c87a70756012c026801303de1d7c3b38ab10fe2087c13e80f107361292000c681000e000c053867f0d6a007434b88331502291c541801108ee28a401f8001008a25844b18c4b193a123c050854b053a01b41b18967044e01241194001814e1a04003801d0d2e20cc5238011145211dc41d87f1008e000c00089a909da087c0028bbf1356146c02d8228800b029c34b8833148e227c48f847709da123c629883b0fe2087c00289a9007e28a441e870910622ac441c8a030e0a208c5418047135a09f400580090cd600344c880fb146e0acc49b8b1d038a09bc2c481e9068e069414d8026801b13b413e8477091e011c28e887315e211fc02e801515b6025a004c8391046029c419883b0fe2087c27689ad04fa20f43848a030011002e2aa855701ce002c0e187a319aa09dc1b74009935a) (q (ReplayFast.packedGroup 3 0x29c33f804109da11dc03786810006018c008800b00ea0ae4027803700121ebc3f5881f001a107402c8465000e1522006c4ed04fa087c01a801100e20134009886d043a003a005c67f014e1a04001800100de00c40028063008213b400487610f1e1f543f5881f043e09f4005800d02fa0b9417f815f0665003603180a709da01bc10f800c802317d41b58a270079003e00d8dcd00c90036053827d00e2003436d851b0eb214fc11e84630102062401d400d80e2184c63a821d003618fa005c0a709da09f410f8071009a021c0098d5d10da201c42f803701d2118c15682b3043a0b640e28073035e07a2004c67f014e) (ReplayFast.packedGroup 1 0x190142000437080c3000220d437086d308ae224c5cb817100bd000633e80a1000200c400280350a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h48 h52 h64 h91 h93 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1000,(R (R Z1902 u69 69) u117 117),Z2776⟩,⟨⟨(R u7 Z294 7),Z3925,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1204,(R u57 Z2080 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u91 Z519 91),(R Z4005 u117 117),(R u91 Z519 91),(R u91 Z519 91)⟩,Z1494,(R u48 Z2342 48),Z3331⟩,⟨⟨Z760,Z4114,Z760,Z760⟩,Z1733,Z2611,Z3570⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R u6 Z1073 6),(R u70 Z1941 70),Z2819⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3943,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1293 u58 58),Z2188,(R u122 Z3091 122)⟩,⟨⟨Z577,Z4026,Z577,Z577⟩,(R u93 Z1517 93),(R u48 Z2386 48),Z3382⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4135 u117 117),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1774,Z2675,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1976 7),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3965,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1391,Z2258,(R Z3183 u58 58)⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1638 u95 95),(R u48 (R Z2457 u44 44) 48),Z3436⟩,⟨⟨Z896,Z4162,Z896,Z896⟩,Z1806,Z2692,Z3689⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1170,Z2023,(R u57 Z2920 57)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,Z1413,(R (R Z2323 u105 105) u125 125),(R u127 Z3294 127)⟩,⟨⟨(R u7 Z700 7),Z4095,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1698,Z2548,Z3509⟩,⟨(R u91 Z942 91),Z1847,Z2754,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3791,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,(R u6 Z1912 6),Z2792⟩,⟨⟨(R u71 Z302 71),(R Z3929 u117 117),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1225 57),Z2122,(R u122 Z2998 122)⟩,⟨⟨(R Z550 u44 44),Z4009,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1500,Z2348,Z3339⟩,⟨⟨(R Z789 u112 112),Z4119,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1744,(R Z2618 u52 52),Z3609⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1949 70),Z2839⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3947,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1316 u89 89),(R Z2194 u44 44),Z3098⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4030,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2395,Z3388⟩,⟨⟨Z854,Z4147,Z854,Z854⟩,Z1780,Z2679,Z3645⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2890⟩,⟨⟨Z424,(R Z3969 u117 117),Z424,Z424⟩,Z1395,Z2269,(R u122 Z3197 122)⟩,⟨⟨(R u70 Z661 70),Z4053,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1647 1),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3445⟩,⟨Z905,(R (R Z1824 u44 44) u52 52),Z2696,Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3906,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1178,Z2038,(R u57 Z2924 57)⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1419,(R (R Z2328 u105 105) u125 125),Z3305⟩,⟨⟨(R u71 Z714 71),Z4099,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1707,(R (R Z2563 u52 52) u58 58),Z3515⟩,⟨(R Z973 u52 52),Z1851,Z2758,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1035 93),(R u6 Z1921 6),(R Z2804 u117 117)⟩,⟨⟨(R u71 Z310 71),Z3933,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1272,(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨Z556,Z4015,Z556,Z556⟩,(R u93 Z1508 93),Z2363,Z3353⟩,⟨⟨(R u1 Z798 1),Z4125,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1752,Z2630,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z1958,(R u127 Z2850 127)⟩,⟨⟨(R u1 Z373 1),Z3955,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2214,(R u57 Z3122 57)⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,(R Z1612 u64 64),(R u127 Z2424 127),Z3415⟩,⟨⟨Z863,Z4151,Z863,Z863⟩,Z1789,Z2683,Z3654⟩⟩,⟨⟨⟨Z188,Z3879,Z188,Z188⟩,(R u71 Z1139 71),(R u71 Z2000 71),Z2903⟩,⟨⟨Z434,Z3973,Z434,Z434⟩,(R u91 Z1405 91),Z2276,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z670 70),(R Z4058 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1670 65),(R u57 Z2497 57),Z3488⟩,⟨Z925,Z1828,Z2703,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3914,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1187,(R Z2061 u112 112),(R u57 Z2928 57)⟩,⟨⟨(R Z495 u27 27),Z3995,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R u48 Z2332 48),Z3318⟩,⟨⟨(R u71 Z727 71),Z4104,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1718,Z2579,Z3525⟩,⟨Z978,Z1869,Z2762,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),Z1926,Z2810⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3939,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,(R u122 Z2160 122),(R (R (R Z3076 u44 44) u52 52) u58 58)⟩,⟨⟨Z563,Z4021,Z563,Z563⟩,(R u93 Z1512 93),(R Z2381 u112 112),Z3375⟩,⟨⟨Z814,Z4129,Z814,Z814⟩,Z1768,(R (R Z2644 u113 113) u123 123),Z3621⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u7 Z1968 7),Z2863⟩,⟨⟨(R u1 Z382 1),Z3959,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1387,(R (R Z2222 u105 105) u123 123),Z3178⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,(R Z1634 u95 95),(R u48 Z2437 48),Z3424⟩,⟨⟨Z884,Z4156,Z884,Z884⟩,Z1798,Z2688,Z3663⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),Z2011,Z2909⟩,⟨⟨Z443,Z3979,Z443,Z443⟩,(R u91 Z1409 91),Z2301,(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨⟨Z686,Z4090,Z686,Z686⟩,Z1693,(R u57 Z2505 57),Z3498⟩,⟨(R u91 Z933 91),Z1836,Z2723,Z3721⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3919,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,(R u57 Z2072 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z507,Z4001,Z507,Z507⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2336,Z3323⟩,⟨⟨(R u48 Z749 48),Z4109,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1724,(R u122 Z2584 122),Z3564⟩,⟨Z984,Z1880,Z2767,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1001,(R (R Z1904 u69 69) u117 117),Z2777⟩,⟨⟨(R u7 Z297 7),Z3926,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,(R u57 Z2081 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z522,(R Z4006 u117 117),Z522,Z522⟩,Z1496,(R u48 Z2343 48),Z3333⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,Z1741,(R Z2615 u52 52),Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R Z2830 u63 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3944,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1295 u58 58),(R Z2191 u44 44),(R u122 Z3093 122)⟩,⟨⟨Z578,(R Z4027 u117 117),Z578,Z578⟩,Z1519,(R u48 Z2387 48),Z3384⟩,⟨⟨Z845,Z4136,Z845,Z845⟩,Z1775,Z2676,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1392,Z2259,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4050,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1639,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3437⟩,⟨⟨Z897,Z4163,Z897,Z897⟩,Z1812,Z2693,Z3690⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3903,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1172,(R u48 Z2025 48),(R u57 Z2921 57)⟩,⟨⟨Z468,Z3984,Z468,Z468⟩,Z1414,(R (R Z2325 u105 105) u125 125),(R u127 Z3295 127)⟩,⟨⟨(R u7 Z701 7),Z4096,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1701,Z2551,Z3510⟩,⟨Z947,Z1848,Z2755,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1005,(R u6 Z1915 6),(R Z2800 u117 117)⟩,⟨⟨(R u71 Z303 71),(R Z3930 u117 117),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1226 57),Z2126,(R u57 Z3001 57)⟩,⟨⟨(R Z551 u44 44),Z4010,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1502 u29 29),Z2360,Z3341⟩,⟨⟨(R Z790 u112 112),Z4120,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1745,(R Z2619 u52 52),Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3837,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u70 Z1950 70),(R u127 Z2840 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3948,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R Z2195 u44 44),(R Z3103 u123 123)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z4032,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1587,(R u127 Z2420 127),Z3390⟩,⟨⟨Z856,(R Z4148 u117 117),Z856,Z856⟩,Z1783,Z2680,Z3651⟩⟩,⟨⟨⟨Z163,Z3876,Z163,Z163⟩,(R u7 Z1127 7),(R u71 Z1994 71),Z2891⟩,⟨⟨Z425,(R Z3970 u117 117),Z425,Z425⟩,(R u91 Z1402 91),(R Z2270 u112 112),(R u122 Z3202 122)⟩,⟨⟨(R u70 Z664 70),Z4054,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1649 1),(R u57 Z2490 57),Z3446⟩,⟨Z911,(R (R Z1825 u44 44) u52 52),Z2697,Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3907,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1181,Z2043,(R u57 Z2925 57)⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,Z1420,Z2329,Z3308⟩,⟨⟨(R u71 Z717 71),Z4100,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1710,(R (R Z2565 u52 52) u58 58),Z3517⟩,⟨(R Z975 u52 52),Z1852,Z2759,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1041 93),(R u6 Z1923 6),Z2806⟩,⟨⟨(R u71 Z311 71),Z3934,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1274,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z557,Z4016,Z557,Z557⟩,(R u93 Z1509 93),Z2365,Z3359⟩,⟨⟨(R u1 Z800 1),Z4126,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1754,Z2639,Z3617⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,(R u70 Z1097 70),(R u7 Z1962 7),(R Z2855 u117 117)⟩,⟨⟨(R u1 Z376 1),Z3956,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3129 u29 29) u63 63)⟩,⟨⟨(R u93 Z622 93),Z4038,(R u93 Z622 93),(R u93 Z622 93)⟩,(R Z1613 u64 64),(R u127 Z2425 127),Z3417⟩,⟨⟨Z866,(R Z4153 u117 117),Z866,Z866⟩,Z1794,Z2684,Z3656⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,(R u71 Z1142 71),(R u71 Z2002 71),Z2906⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,(R u91 Z1406 91),Z2297,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z673 70),Z4059,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1673 65),(R u57 Z2499 57),Z3489⟩,⟨(R u91 Z926 91),Z1829,Z2706,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3916,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,(R Z2062 u112 112),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z500 u27 27),Z3996,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R u48 Z2333 48),Z3319⟩,⟨⟨(R u71 Z730 71),Z4106,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1720,(R u122 Z2581 122),Z3545⟩,⟨Z979,(R Z1874 u5 5),Z2764,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z2812⟩,⟨⟨Z315,Z3940,Z315,Z315⟩,Z1286,(R u122 Z2162 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,(R u93 Z1513 93),Z2382,Z3376⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1769,(R Z2645 u123 123),Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u7 Z1971 7),Z2869⟩,⟨⟨(R u1 Z385 1),Z3960,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1388,Z2251,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4043 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1635 u95 95),(R u48 Z2444 48),Z3427⟩,⟨⟨Z892,(R Z4158 u117 117),Z892,Z892⟩,Z1799,Z2689,Z3665⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3898,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1155 71),(R u48 Z2016 48),Z2910⟩,⟨⟨Z446,Z3980,Z446,Z446⟩,(R u91 Z1410 91),Z2306,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z688 7),Z4091,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1694,(R u57 Z2506 57),Z3500⟩,⟨(R u91 Z935 91),Z1837,Z2724,Z3722⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3920,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,(R u57 Z2074 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u91 Z510 91),Z4002,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1481,Z2339,Z3324⟩,⟨⟨Z751,Z4110,Z751,Z751⟩,Z1725,(R u122 Z2587 122),Z3566⟩,⟨Z986,Z1883,Z2768,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1002,Z1905,Z2790⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3927,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,(R u57 Z2083 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z527,Z4007,Z527,Z527⟩,Z1497,(R u48 Z2345 48),Z3335⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,Z1742,(R Z2616 u52 52),Z3603⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3830,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1946 70),(R u127 Z2837 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3945,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1306,(R Z2192 u44 44),(R u122 Z3094 122)⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,Z1520,(R u48 Z2389 48),Z3385⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1777,Z2677,Z3642⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3967,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1393,Z2264,(R u122 Z3195 122)⟩,⟨⟨(R u6 Z651 6),Z4051,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1640,(R (R u48 Z2459 48) u64 64),Z3439⟩,⟨⟨Z898,Z4165,Z898,Z898⟩,(R (R Z1820 u44 44) u52 52),Z2694,Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3904,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1174,(R u48 Z2028 48),(R u57 Z2922 57)⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,Z1415,(R Z2326 u125 125),(R u127 Z3297 127)⟩,⟨⟨(R u7 Z703 7),(R Z4097 u117 117),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1704,Z2560,Z3512⟩,⟨Z951,Z1849,Z2756,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1025 u5 5) u29 29),(R u6 Z1918 6),(R Z2801 u117 117)⟩,⟨⟨(R u71 Z308 71),Z3931,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1269,Z2135,(R u57 Z3002 57)⟩,⟨⟨(R Z552 u44 44),Z4011,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1505 u29 29),Z2361,Z3351⟩,⟨⟨Z792,Z4121,Z792,Z792⟩,Z1746,Z2626,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3840,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1951 70),(R u127 Z2841 127)⟩,⟨⟨Z368,Z3953,Z368,Z368⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2196,(R u57 Z3110 57)⟩,⟨⟨(R u93 Z616 93),Z4035,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1609 u64 64),Z2421,Z3410⟩,⟨⟨Z858,Z4149,Z858,Z858⟩,Z1784,Z2681,Z3652⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z2896⟩,⟨⟨Z431,Z3971,Z431,Z431⟩,(R u91 Z1403 91),(R Z2272 u112 112),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1653 1),(R u57 Z2493 57),Z3472⟩,⟨(R Z919 u27 27),Z1826,Z2699,Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3908,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1184,Z2049,(R u57 Z2926 57)⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,Z1421,(R u48 Z2330 48),(R Z3316 u112 112)⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1715,(R (R Z2567 u52 52) u58 58),Z3519⟩,⟨(R Z976 u52 52),Z1860,Z2760,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1053 u69 69) u117 117),(R u6 Z1924 6),Z2807⟩,⟨⟨(R u71 Z312 71),Z3935,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1275,(R (R Z2143 u44 44) u58 58),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨Z560,Z4019,Z560,Z560⟩,(R u93 Z1510 93),(R Z2377 u112 112),Z3372⟩,⟨⟨(R u1 Z804 1),(R Z4127 u117 117),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1760,(R (R Z2641 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u7 Z1965 7),Z2859⟩,⟨⟨(R u1 Z377 1),Z3957,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3158⟩,⟨⟨(R u93 Z625 93),Z4039,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1626,(R u127 Z2427 127),Z3420⟩,⟨⟨Z868,Z4154,Z868,Z868⟩,Z1795,Z2685,Z3658⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3895,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),(R u71 Z2003 71),Z2907⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R u91 Z1407 91),Z2298,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z676 70),Z4060,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1679 65),(R u57 Z2502 57),Z3491⟩,⟨(R u91 Z929 91),Z1830,Z2721,Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,(R u57 Z2067 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u91 Z503 91),Z3997,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2334,Z3320⟩,⟨⟨Z739,Z4107,Z739,Z739⟩,Z1721,(R u122 Z2582 122),Z3546⟩,⟨Z981,(R Z1875 u5 5),Z2765,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2813⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3941,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1291 u58 58),(R Z2165 u105 105),(R u122 Z3089 122)⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,(R u93 Z1514 93),(R u48 Z2383 48),Z3378⟩,⟨⟨(R u65 Z824 65),Z4133,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1772,(R (R Z2646 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z391,Z3961,Z391,Z391⟩,Z1389,Z2253,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4044,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1636 u95 95),(R u48 Z2450 48),Z3430⟩,⟨⟨Z894,(R Z4159 u117 117),Z894,Z894⟩,Z1800,Z2690,Z3670⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3900,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1158 u95 95),(R u48 Z2019 48),Z2911⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R u91 Z1411 91),Z2311,(R u127 Z3291 127)⟩,⟨⟨(R u7 Z691 7),Z4092,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1695,Z2541,Z3501⟩,⟨Z937,Z1839,Z2725,Z3724⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3921,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1198,(R u57 Z2076 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u91 Z512 91),Z4003,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1492,(R u48 Z2340 48),Z3327⟩,⟨⟨(R u48 Z755 48),Z4111,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1727,(R Z2590 u113 113),Z3568⟩,⟨Z998,Z1889,Z2770,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,(R u6 Z1909 6),Z2791⟩,⟨⟨(R u71 Z301 71),Z3928,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1213,Z2117,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z528,Z4008,Z528,Z528⟩,Z1499,Z2346,Z3337⟩,⟨⟨(R Z787 u112 112),(R Z4118 u117 117),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1743,(R Z2617 u52 52),Z3608⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3833,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1947 70),Z2838⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u122 Z1308 122),(R Z2193 u44 44),Z3096⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1533,Z2393,Z3386⟩,⟨⟨Z849,Z4138,Z849,Z849⟩,Z1778,Z2678,Z3644⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R u7 Z1122 7),(R u71 Z1991 71),Z2887⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,Z1394,Z2265,(R u122 Z3196 122)⟩,⟨⟨(R u6 Z653 6),Z4052,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u1 Z1644 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3441⟩,⟨Z902,(R (R Z1823 u44 44) u52 52),Z2695,Z3707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3905,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1176,Z2034,(R u57 Z2923 57)⟩,⟨⟨Z472,Z3990,Z472,Z472⟩,Z1418,(R (R Z2327 u105 105) u125 125),(R u127 Z3299 127)⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1705,(R (R Z2562 u52 52) u58 58),Z3514⟩,⟨Z952,Z1850,Z2757,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1032 93),(R u6 Z1920 6),(R Z2803 u117 117)⟩,⟨⟨(R u71 Z309 71),Z3932,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1271,(R (R Z2138 u44 44) u58 58),(R u57 Z3013 57)⟩,⟨⟨(R Z553 u44 44),Z4012,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1506 u29 29),Z2362,Z3352⟩,⟨⟨(R u1 Z795 1),Z4123,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1749,Z2627,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z1952,(R u127 Z2849 127)⟩,⟨⟨(R u1 Z370 1),Z3954,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2203,(R u57 Z3111 57)⟩,⟨⟨(R u93 Z618 93),Z4036,(R u93 Z618 93),(R u93 Z618 93)⟩,(R Z1610 u64 64),(R u127 Z2422 127),Z3413⟩,⟨⟨Z860,Z4150,Z860,Z860⟩,Z1786,Z2682,Z3653⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,(R u7 Z1130 7),(R u71 Z1999 71),Z2902⟩,⟨⟨Z433,Z3972,Z433,Z433⟩,(R u91 Z1404 91),(R Z2275 u112 112),(R u127 Z3245 127)⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1661,(R u57 Z2496 57),Z3477⟩,⟨(R Z923 u27 27),Z1827,Z2701,Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3913,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1186,(R Z2059 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z487,Z3994,Z487,Z487⟩,Z1427,(R u48 Z2331 48),Z3317⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1716,(R u122 Z2578 122),Z3524⟩,⟨(R Z977 u52 52),Z1866,Z2761,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u6 Z1925 6),Z2809⟩,⟨⟨(R u71 Z313 71),Z3936,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1277,(R u122 Z2155 122),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z561,Z4020,Z561,Z561⟩,(R u93 Z1511 93),(R Z2379 u112 112),Z3373⟩,⟨⟨(R u1 Z806 1),Z4128,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1763,(R (R Z2642 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1967 7),Z2862⟩,⟨⟨(R u1 Z379 1),Z3958,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1386,(R (R Z2220 u105 105) u123 123),Z3166⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1633,(R Z2430 u112 112),Z3422⟩,⟨⟨Z873,Z4155,Z873,Z873⟩,Z1797,Z2686,Z3661⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2908⟩,⟨⟨Z442,Z3976,Z442,Z442⟩,(R u91 Z1408 91),Z2299,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R u70 Z679 70),Z4061,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57),Z3496⟩,⟨Z931,Z1831,Z2722,Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,(R u57 Z2070 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u91 Z506 91),Z3998,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2335,Z3321⟩,⟨⟨(R u48 Z746 48),(R Z4108 u117 117),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1722,Z2583,Z3550⟩,⟨Z982,(R Z1876 u5 5),Z2766,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u70 Z1940 70),Z2818⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3942,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1292 u58 58),Z2170,(R u122 Z3090 122)⟩,⟨⟨Z576,Z4025,Z576,Z576⟩,(R u93 Z1516 93),(R u48 Z2384 48),Z3380⟩,⟨⟨(R u65 Z830 65),Z4134,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1773,Z2674,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3865,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1113 7),(R u7 Z1974 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3962,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1390,Z2257,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4045,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1637 u95 95),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3433⟩,⟨⟨Z895,(R Z4160 u117 117),Z895,Z895⟩,Z1803,Z2691,Z3677⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3901,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1163,(R u48 Z2022 48),(R u57 Z2919 57)⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,Z1412,Z2317,(R u127 Z3292 127)⟩,⟨⟨(R u7 Z694 7),Z4093,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1696,Z2547,Z3508⟩,⟨(R u91 Z939 91),Z1846,Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3922,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1200,(R u57 Z2078 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u91 Z516 91),Z4004,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1493,(R u48 Z2341 48),Z3328⟩,⟨⟨(R u48 Z758 48),Z4113,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1730,Z2594,Z3569⟩,⟨Z999,(R (R Z1901 u69 69) u117 117),Z2771,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
