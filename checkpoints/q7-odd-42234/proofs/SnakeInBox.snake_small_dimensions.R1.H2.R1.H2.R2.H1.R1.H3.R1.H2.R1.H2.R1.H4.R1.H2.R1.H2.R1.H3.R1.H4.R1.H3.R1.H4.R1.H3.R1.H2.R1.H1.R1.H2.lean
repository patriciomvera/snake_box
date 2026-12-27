import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 270353) (lf 3342667) (lf 270353) (lf 270353)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 32437673615379) (lf 1187845) (lf 32437673615379) (lf 32437673615379)) (lf 104466222637226) (lf 123709622509781) (lf 141303419314353)) (node (node (lf 123705863938201) (lf 17046757502) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 9298167940976811344028) (lf 141304358756543))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 7315267629) (lf 16912449588) (lf 7315267629) (lf 7315267629)) (lf 12175256455500821782594) (lf 66528037642343)) (node (node (lf 29139004465171) (lf 3342685) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396146674501730326) (lf 125358687682646) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 2214830107) (lf 14362386518) (lf 2214830107) (lf 2214830107)) (lf 95509714816837451367415836) (lf 8265118743802991411352) (lf 827477)) (node (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728433) (lf 69825364451359) (lf 70926889590897))) (node (node (node (lf 6198790635083801870468) (lf 3178801) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136281) (lf 15033221216) (lf 66524279136281) (lf 66524279136281)) (lf 118761551593620) (lf 61030076833839)) (node (node (lf 8117414157133615939732) (lf 10201653272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244511) (lf 122060556427466) (lf 17249018073)) (node (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 8265145767599913156766) (lf 141304358969537))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (lf 1695823) (lf 61030076604459)) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184537) (lf 17046683750) (lf 136902151184537) (lf 136902151184537)) (lf 66526426882133) (lf 1974385)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 139103322218715) (lf 139104060407996)) (node (node (lf 101716705222793) (lf 136349643374616) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 141302345490641) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 12482723892) (lf 129205167055019) (lf 129205167055019)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3359063) (lf 1319057) (lf 1319057)) (node (lf 132504104607913) (lf 117661971955796) (lf 132504104607913) (lf 132504104607913)) (lf 1712209) (lf 110016824881924623227781164)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 136904298930391) (lf 9445818464107210014896)) (node (node (lf 8264866511433774596240) (lf 11275477032) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96718788228421268288241712) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 11879686315) (lf 109963377180726) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292327) (lf 136353804124246) (lf 12819292327) (lf 12819292327)) (lf 8855378520966094717072) (lf 139104127590573)) (node (node (lf 6241394717) (lf 15301910628) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 52233044189259) (lf 2040023)) (node (node (lf 774711505958748292) (lf 15033573472) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933595480224) (lf 140202833862875) (lf 70926889525313))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 118207768879251) (lf 3539307) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638497305) (lf 138553498501216) (lf 31339638497305) (lf 31339638497305)) (lf 48934106488855) (lf 69826438291503)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 122060489179290) (lf 16711884985)) (node (node (lf 819750800968704134) (lf 100065759117336) (lf 819750800968704134) (lf 819750800968704134)) (lf 117111747322053) (lf 1843297) (lf 141304224751841))) (node (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (lf 5302214727) (lf 130307900137643)) (node (node (lf 119307280490633) (lf 3506553) (lf 119307280490633) (lf 119307280490633)) (node (lf 1116998273120780440) (lf 139653681234026) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 53332287348761) (lf 111225898279995991998988336)) (node (node (lf 35736342749209) (lf 15301927012) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117023) (lf 121510733455517) (lf 70927023595583)) (node (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 9445746397716005191888) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 14362001460) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262138234951729288) (lf 1612345848116068390)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 14227914836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 123709622493337) (lf 9445818463007429755056)) (node (node (lf 2617548835) (lf 12215001142) (lf 2617548835) (lf 2617548835)) (lf 106115691421857) (lf 53332690001999) (lf 70927023841377))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 954848892909928580) (lf 3539297) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (lf 1744981) (lf 62129856929895)) (node (node (lf 12684861595) (lf 16107217008) (lf 12684861595) (lf 12684861595)) (lf 864795044787617948) (lf 12765570287955624935450) (lf 1761463)) (node (node (lf 56627600613411) (lf 1187942) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 123710025162911) (lf 70926620958785))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (lf 15906480331) (lf 1117024664621449416)) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023593) (lf 131956697071716) (lf 66524816023593) (lf 66524816023593)) (lf 12617996333166656798742) (lf 140203907735759)) (node (node (lf 10805829787) (lf 12886007872) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 68725987057755) (lf 2072701)) (node (node (lf 57727112241161) (lf 116558433779736) (lf 57727112241161) (lf 57727112241161)) (lf 7822338331541218279556) (lf 106390194929471084095537184) (lf 141304224555201))) (node (node (node (lf 1433735) (lf 3457347) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 139650862661696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 100949364644900102929465414) (lf 129758144315562)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1414164371881812010) (lf 138555109113976) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53332287332425) (lf 132507192107185)) (node (node (lf 53328528777241) (lf 15704580202) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 139103322218709) (lf 1720445434923302974)) (node (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151171) (lf 9445746397715736690848) (lf 3514795)))) (node (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 3020251173) (lf 835636) (lf 3020251173) (lf 3020251173)) (lf 50032947060803) (lf 62129454243941)) (node (node (lf 10403111059) (lf 3440987) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912858317001) (lf 139104127639757)) (node (node (lf 120409073868947) (lf 13422862408) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 136904298930377) (lf 991285)) (node (node (lf 11476983971) (lf 13422960712) (lf 11476983971) (lf 11476983971)) (lf 106115691323553) (lf 69825498701855) (lf 70927023808577))) (node (node (node (lf 79790579942186610048679940) (lf 3457321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 62129453998121)) (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 136354072559706) (lf 35737953558553) (lf 35737953558553)) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 14832378013) (lf 17046683653) (lf 14832378013) (lf 14832378013)) (lf 1135012671898615964) (lf 122610379350219) (lf 8121032761)) (node (node (lf 56628540137507) (lf 16643981329) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 140202699612375) (lf 141304359002337))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (lf 14832738501) (lf 1117024664621220008)) (node (node (lf 84628054252196339615170568) (lf 3482023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 15704342630) (lf 136902151184567) (lf 136902151184567)) (lf 999917878962077846) (lf 1144046262788374734)) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 53332555767837) (lf 141304224522429)) (node (node (lf 89464347826477860678565896) (lf 125354526933016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172896167501956) (lf 141302345490653) (lf 141303419248833))) (node (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (lf 16040730831) (lf 68727060930667)) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 66526963769417) (lf 141303419347177)) (node (node (lf 106113677910169) (lf 16644104312) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588751548574) (lf 139103053717709) (lf 17249067247)) (node (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877828) (lf 130307766132933) (lf 3227913))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 401425) (lf 3490127) (lf 401425) (lf 401425)) (node (lf 106114751766697) (lf 136352864600136) (lf 106114751766697) (lf 106114751766697)) (lf 16040714439) (lf 68727060930661)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637210) (lf 119311441764553) (lf 132506789224625)) (node (node (lf 123708011454621) (lf 10200743953) (lf 123708011454621) (lf 123708011454621)) (lf 35738356162593) (lf 9298167940976811278492) (lf 17114718399))) (node (node (node (lf 1613957) (lf 3522845) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 17046683700) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 62129454243913)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 14362132566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 4093878299) (lf 14630821978) (lf 4093878299) (lf 4093878299)) (lf 106115557187757) (lf 9150593986187843240088) (lf 827445)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 69825364418639) (lf 70926889590881))) (node (node (node (lf 7379382255801213173892) (lf 3211569) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 136904835899593)) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542185) (lf 128657893703776) (lf 35737953542185) (lf 35737953542185)) (lf 120960574849172) (lf 69826438324303)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 122060556427418) (lf 17249018041)) (node (node (lf 100616656707747) (lf 17046839422) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 9371954918371161129118) (lf 141304358904033))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465227) (lf 1630363545496281162)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 131957099724906) (lf 136901614182553) (lf 136901614182553)) (lf 48934106603545) (lf 62129454063665)) (node (node (lf 14966841503) (lf 15033171975) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 123709890977949) (lf 1153060608667254972)) (node (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 123709890896033) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 12885426228) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 1450129) (lf 3408215) (lf 1450129) (lf 1450129)) (node (lf 7084346957107568115856) (lf 119860995244116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53331750412361) (lf 132507057873125)) (node (node (lf 120407194837147) (lf 425989) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 136903762043081) (lf 8892402629997261095088)) (node (node (lf 8265006124671624773776) (lf 426001) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268288241696) (lf 53332690034775) (lf 2105473))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (node (lf 855785096552431766) (lf 138552827412566) (lf 855785096552431766) (lf 855785096552431766)) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736280084) (lf 835589) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 51133398212635) (lf 2039991)) (node (node (lf 1026915284114751620) (lf 15301640209) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9445602264933327044768) (lf 123710025195679) (lf 70926889394241))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (lf 1540282755513507910) (lf 140203907735787)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 69823350956079) (lf 1810525) (lf 141303956185305)) (node (node (lf 819750800901554310) (lf 102264782405656) (lf 819750800901554310) (lf 819750800901554310)) (lf 125907840344261) (lf 53332555735073) (lf 141304224751809))) (node (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 130857723322570)) (node (node (lf 101715631349897) (lf 3539321) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 66526426882121) (lf 111225898279995991730552880)) (node (node (lf 53328528793625) (lf 835591) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309487) (lf 139103053766861) (lf 69826438225983)) (node (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 8302034753247350751392) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3424531) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 14630469684) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443769480) (lf 13208364209916567142438)) (node (node (lf 1234000593027235859) (lf 3539287) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8855301943827363070096) (lf 128657088397396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 136903762026697) (lf 1024121)) (node (node (lf 2886000675) (lf 12885426193) (lf 2886000675) (lf 2886000675)) (lf 141300197744829) (lf 69825498701911) (lf 70927023841345))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 14630568026) (lf 31339772813337) (lf 31339772813337)) (lf 12544200349672429617172) (lf 69826572574827)) (node (node (lf 14832345243) (lf 16643981317) (lf 14832345243) (lf 14832345243)) (lf 1135012671898730668) (lf 1558297154291458074) (lf 139654621479094)) (node (node (lf 56628003282983) (lf 15704662122) (lf 56628003282983) (lf 56628003282983)) (lf 1450199766641705027) (lf 140202833862863) (lf 70926084087873))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 1117024664621449384)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 136354743648356) (lf 66524816023577) (lf 66524816023577)) (lf 1540282755446259734) (lf 140203907735727)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 53332555816989) (lf 8389501021)) (node (node (lf 89464347826477860678582308) (lf 117657945423896) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412634141899923931268) (lf 106390194929471084095471648) (lf 141303956250849))) (node (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 116561655005256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027448523) (lf 130857655943338)) (node (node (lf 7969822186296669536392) (lf 3359103) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414164371881811994) (lf 139654620758136) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 66526963769429) (lf 141303419363561)) (node (node (lf 53330676293661) (lf 16107044871) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 123709890928797) (lf 14093889002892771967038)) (node (node (lf 58827831894059) (lf 117659019165736) (lf 58827831894059) (lf 58827831894059)) (lf 927851487757353094) (lf 9445746396616225063072) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 15704342580) (lf 7315234859) (lf 7315234859)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 84672462880915) (lf 3490139) (lf 84672462880915) (lf 84672462880915)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 123709622395033) (lf 1024101)) (node (node (lf 93469629776035) (lf 14227767313) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744817) (lf 52232909938767) (lf 70927023743073))) (node (node (node (lf 79791760533807327459983364) (lf 3522857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906349229) (lf 136351656640566) (lf 15906349229) (lf 15906349229)) (lf 1679437) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524816023607) (lf 138553095848026) (lf 66524816023607) (lf 66524816023607)) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 122610379350171) (lf 8120901689)) (node (node (lf 56628540203047) (lf 16644186232) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 122610245099679) (lf 141304359002305))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (lf 15906480325) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136901614297241) (lf 16107044966) (lf 136901614297241) (lf 136901614297241)) (lf 1777753) (lf 1144046262788374702)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608588390430) (lf 105181121517887267174711324) (lf 140754468831452)) (node (node (lf 128104447402149) (lf 10201382936) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 123710025212065) (lf 9482770506747171700960))) (node (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (lf 13893198023) (lf 62129722712141)) (node (node (lf 32437673631771) (lf 3473791) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559963) (lf 53332287234073) (lf 141303419347153)) (node (node (lf 123705863954585) (lf 16912449543) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 139103053717661) (lf 17249067231)) (node (node (lf 102816082665643) (lf 11275124776) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527523827993837576) (lf 130307766132901) (lf 3178765))))) (node (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906181) (lf 127558718357668)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 132503030833321) (lf 138551887888456) (lf 132503030833321) (lf 132503030833321)) (lf 16040845519) (lf 62129722662989)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 136903762043093) (lf 141303419117745)) (node (node (lf 123708011454617) (lf 10201735192) (lf 123708011454617) (lf 123708011454617)) (lf 70922862583841) (lf 9298154428528259072156) (lf 17114587327))) (node (node (node (lf 73735) (lf 3408159) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 102266795671606) (lf 7315234853) (lf 7315234853)) (lf 120410416455883) (lf 62129454243881)) (node (node (lf 46732801155093) (lf 3375457) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 128657222615126) (lf 105015777091751) (lf 105015777091751)) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 6241361947) (lf 15033171973) (lf 6241361947) (lf 6241361947)) (lf 106115557187741) (lf 9150593986187843141784) (lf 696373)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 123710025195735) (lf 70926889590849))) (node (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 131956428636256) (lf 35737953542169) (lf 35737953542169)) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 2214846491) (lf 425991) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 999920078253801626) (lf 16712016089)) (node (node (lf 100617059360931) (lf 92369177608216) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 9371954918370892693662) (lf 141304358904001))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 5436465223) (lf 1630363545496281130)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845495894168) (lf 136355146301546) (lf 864792845495894168) (lf 864792845495894168)) (lf 53332287348809) (lf 111225898279995991999184976)) (node (node (lf 8191210140627843104918) (lf 15033491552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 121510733455565) (lf 2089087)) (node (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 141302345441489) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 837765199746654370) (lf 13422362676) (lf 837765199746654370) (lf 837765199746654370)) (lf 7969930299079227113608) (lf 1612349146718330950)) (node (node (lf 1712273) (lf 3424599) (lf 1712273) (lf 1712273)) (node (lf 8855234388183685070992) (lf 123159530176596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 102814874558611) (lf 1089588) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 123709622493385) (lf 9445818464107209818288)) (node (node (lf 8265006124671624741008) (lf 1187892) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96718788228421268019740704) (lf 69825498701915) (lf 70927023841401))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 12684992683) (lf 117659958689846) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 66528037642341)) (node (node (lf 702645114753925252) (lf 3490145) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (lf 8855446076609906933904) (lf 9298240007367613317292)) (node (node (lf 10805813403) (lf 1089638) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 52232909840411) (lf 2089175)) (node (node (lf 1026915284316102788) (lf 15302008932) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9445602263833815416992) (lf 123710025162959) (lf 70926621089889))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 118209782161559) (lf 3342701) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119897) (lf 15301656676) (lf 66524279119897) (lf 66524279119897)) (lf 1540282755513507862) (lf 132507192090831)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 53332555817045) (lf 136904835801273)) (node (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 106390194929471084095537232) (lf 141304224686305))) (node (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 6375989319) (lf 130857723322538)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638710399019) (lf 138554572243056) (lf 34638710399019) (lf 34638710399019)) (lf 48934106505241) (lf 111225898279994892218925104)) (node (node (lf 53330676293663) (lf 1106022) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 139103053766813) (lf 1720445434923434078)) (node (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 9445746397716005191840) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3162391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 15033172020) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 131955623329876) (lf 33538930286613) (lf 33538930286613)) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 120407194820755) (lf 12885991488) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504365) (lf 119311307448473) (lf 991333)) (node (node (lf 11208532131) (lf 12886089792) (lf 11208532131) (lf 11208532131)) (lf 106115691389105) (lf 53332690001951) (lf 70927023808625))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 12214648886) (lf 15906250925) (lf 15906250925)) (lf 129207314768067) (lf 66528037642313)) (node (node (lf 17044108140563) (lf 3359079) (lf 17044108140563) (lf 17044108140563)) (node (lf 66524279136309) (lf 128657491050586) (lf 66524279136309) (lf 66524279136309)) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 10805813397) (lf 16644087928) (lf 10805813397) (lf 10805813397)) (lf 1135012671898730652) (lf 1558296054712582170) (lf 2039929)) (node (node (lf 56628540153895) (lf 16107044881) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 140202833862815) (lf 141304359002361))) (node (node (node (lf 1286277) (lf 3506487) (lf 1286277) (lf 1286277)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 1080992018976014504)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524279021593) (lf 138553766936676) (lf 66524279021593) (lf 66524279021593)) (lf 14967054551) (lf 140203773485263)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 53332555767885) (lf 141304224653533)) (node (node (lf 89464347826474012186542088) (lf 119856968712216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670170696942895236) (lf 106390194929471083827036192) (lf 141303956250817))) (node (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645356941328) (lf 117661166649416) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14027448519) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414163272302936090) (lf 139654889193596) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 53332287332377) (lf 132507192074449)) (node (node (lf 53330676293657) (lf 16107233392) (lf 53330676293657) (lf 53330676293657)) (lf 7084410014100092207262) (lf 139103322218701) (lf 14093889002892771967038)) (node (node (lf 58827831861283) (lf 119858042454056) (lf 58827831861283) (lf 58827831861283)) (lf 963883583311200390) (lf 1876069) (lf 3383707)))) (node (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 16107044916) (lf 3288703013) (lf 3288703013)) (lf 58829979639883) (lf 57731273498697)) (node (node (lf 1220629) (lf 3539291) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861798) (lf 119861129461846) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 981886983952629915) (lf 14228168788) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977629) (lf 136904298930329) (lf 1024085)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 141300197744801) (lf 69825364451415) (lf 70927023743041))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 138550679928886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 47830836371475) (lf 3506535) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 120960776315076) (lf 69826572574767)) (node (node (lf 14832345237) (lf 1187847) (lf 14832345237) (lf 14832345237)) (lf 35738356244535) (lf 121510733373595) (lf 13872528070709319761976)) (node (node (lf 88858040197222780681601030) (lf 16912449553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 140202699612367) (lf 141304358969585))) (node (node (node (lf 918828892453732484) (lf 3522875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (lf 15906611405) (lf 61030211084363)) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115288604825) (lf 16643981414) (lf 106115288604825) (lf 106115288604825)) (lf 53332287348821) (lf 1144046262788145326)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 123709890978005) (lf 140754468831420)) (node (node (lf 128104984289447) (lf 128653061865496) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 123710025179345) (lf 9482770506746634698944))) (node (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 13422608456) (lf 106114751783081) (lf 106114751783081)) (lf 14966972619) (lf 62129722712109)) (node (node (lf 50029859676187) (lf 3506559) (lf 50029859676187) (lf 50029859676187)) (lf 103916399583387) (lf 66526963769369) (lf 132507057660081)) (node (node (lf 123708011454623) (lf 16912539772) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588483047582) (lf 9298167940976811344076) (lf 17249067199)) (node (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (lf 99135754527527676485877768) (lf 128108474179749) (lf 3195149))))) (node (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 12214255668) (lf 129204361715875) (lf 129204361715875)) (lf 128106595131529) (lf 129757741613220)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 139651399532616) (lf 132504104607917) (lf 132504104607917)) (lf 8781650092566125297862) (lf 110016824868412175078228012)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 119311441764505) (lf 9445818464107210014928)) (node (node (lf 7084274890716363292816) (lf 11274616849) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222010417) (lf 9298167940976408625308) (lf 140203773386943))) (node (node (node (lf 188423) (lf 3211553) (lf 188423) (lf 188423)) (node (lf 7315365933) (lf 105565330604086) (lf 7315365933) (lf 7315365933)) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 139101174472891) (lf 1794139) (lf 2089209)) (node (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545760) (lf 123710025195727) (lf 70926889525345))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524816023605) (lf 136354475212896) (lf 66524816023605) (lf 66524816023605)) (lf 1761367) (lf 69826438291535)) (node (node (lf 4228128799) (lf 1105972) (lf 4228128799) (lf 4228128799)) (lf 35738356211743) (lf 120960977551514) (lf 16712016057)) (node (node (lf 819747502366670982) (lf 10200973336) (lf 819747502366670982) (lf 819747502366670982)) (lf 125908377182403) (lf 9371950412022486253726) (lf 141304224751857))) (node (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695688745) (lf 12885737536) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 1630363545428901930)) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120780456) (lf 138554169589866) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 66526963769431) (lf 111225898279995991999184944)) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 139103053766869) (lf 70927023726655)) (node (node (lf 8560081976655523119240) (lf 11274715176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151012419) (lf 141302345441441) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 14227767348) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560226109437932765320) (lf 1612349146718330918)) (node (node (lf 1204243) (lf 3473751) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 120407060603027) (lf 12214255621) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026797) (lf 136904298930389) (lf 9445818464106941382832)) (node (node (lf 1335331) (lf 12214255633) (lf 1335331) (lf 1335331)) (lf 96718788228420168508112928) (lf 53332690034719) (lf 70927023841393))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 954846693886673028) (lf 3514795) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558581) (lf 123159932829786) (lf 35737953558581) (lf 35737953558581)) (lf 8855446076609772716176) (lf 1957999)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 1558297154291458122) (lf 2089143)) (node (node (lf 1368103) (lf 835601) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 140202833862871) (lf 70926621089857))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 11879702699) (lf 12483084346) (lf 11879702699) (lf 11879702699)) (lf 14832738507) (lf 136904835670185)) (node (node (lf 7896026205551489900678) (lf 3285391) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953443865) (lf 128658162139236) (lf 35737953443865) (lf 35737953443865)) (lf 1540279456911376406) (lf 132507192090799)) (node (node (lf 86441664369572614550798358) (lf 12885426183) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 53332555817037) (lf 1153058409375531192)) (node (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 106389051217826615441096736) (lf 141304224686273))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 139654083887216) (lf 34638576050203) (lf 34638576050203)) (lf 66526426882073) (lf 132507192107217)) (node (node (lf 35736342732825) (lf 15704342535) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866551) (lf 123709890928845) (lf 1720445434923434046)) (node (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 9445746397716005126304) (lf 3482023)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 3288703019) (lf 15301640244) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 1908841)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 4094074917) (lf 136353669906516) (lf 4094074917) (lf 4094074917)) (lf 101553901283135817486237712) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 13422362629) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 136903762026649) (lf 991317)) (node (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 141300197744825) (lf 69825498701903) (lf 70927023808609))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 128655075131446) (lf 12684992677) (lf 12684992677)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558569) (lf 131956025983066) (lf 35737953558569) (lf 35737953558569)) (lf 121510599237781) (lf 62129856897103)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 1135011022429847708) (lf 1558297154224209946) (lf 8658034777)) (node (node (lf 56628003266595) (lf 16107315312) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 122610245099727) (lf 141304359002353))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 15906513101) (lf 1117020815994978472)) (node (node (lf 84628054252200188107210772) (lf 3457393) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288719529) (lf 139653278580836) (lf 106115288719529) (lf 106115288719529)) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 14966595743) (lf 14227767303) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 68725987057749) (lf 141304224653501)) (node (node (lf 89464347826477860678582280) (lf 123155503644696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670172895966150788) (lf 106390194929469984315408416) (lf 141303956119745))) (node (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 119860189937736) (lf 97318524526761) (lf 97318524526761)) (lf 14966989007) (lf 62129722712165)) (node (node (lf 7969822190145161560200) (lf 3408255) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371814563866) (lf 66526426865689) (lf 132507192074417)) (node (node (lf 87045020344130017658339344) (lf 16643981319) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588751548590) (lf 139103322218653) (lf 1720444884026638398)) (node (node (lf 10994520702001000833058) (lf 123156577386536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 13134568226422339960868) (lf 3178761)))) (node (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 4094042157) (lf 16643981364) (lf 4094042157) (lf 4094042157)) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396149973103861782) (lf 123159664394326) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 1286173) (lf 14362001413) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 136903761928345) (lf 1024053)) (node (node (lf 88255274378863047984037892) (lf 14362001425) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728441) (lf 52232909938719) (lf 70927023611969))) (node (node (node (lf 110512261243017) (lf 3326251) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (lf 6241755211) (lf 132506789388489)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136297) (lf 125359358771296) (lf 66524279136297) (lf 66524279136297)) (lf 120960776315028) (lf 69826438324327)) (node (node (lf 14832607389) (lf 10200743943) (lf 14832607389) (lf 14832607389)) (lf 35738356244527) (lf 122610245001371) (lf 17249018089)) (node (node (lf 88859811084653856798556166) (lf 16912621692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 140202699612319) (lf 141304358969569))) (node (node (node (lf 253969) (lf 3277117) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (lf 8707854109071898132676) (lf 59930564976683)) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184553) (lf 16912449638) (lf 136902151184553) (lf 136902151184553)) (lf 48934106603593) (lf 1144045712696787118)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 123709890977997) (lf 140754468700348)) (node (node (lf 128105521160359) (lf 131951596797976) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 141302345490649) (lf 9482770504547611443392))) (node (node (node (lf 139273) (lf 3293515) (lf 139273) (lf 139273)) (node (lf 132503030849705) (lf 128656283091016) (lf 132503030849705) (lf 132503030849705)) (lf 16040714443) (lf 68726792478821)) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 66526426767385) (lf 141303419314385)) (node (node (lf 106113677893785) (lf 17046683655) (lf 106113677893785) (lf 106113677893785)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 141304358887615)) (node (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 130307497435301) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c44687c71386136c046808b13620f94265888f1122236445788bb11fa1d3462f870d0d1a30b44d9474d8f8e270c046808b011201ac03686af0dbe1db43bb868d0f3e0cec38889950e9a0eaa446c58b136e2fc424a85cd115223944468c0299130f94643c4cb111e321646c88bb0c19320e31189b099031a746134c41811a022c30b8c4098ff2ea42e84c7d82ea1ec42e88ba5974a1cf2456c8af115930a60088119185131ee0ba8c3b0ba231e65e788a498d731bc6358c3900da01a42b385710b8131de3b68c758dca31ce4798c7191ea2342635c72d18d631be4df8c6d8e3e2632635cc3900da01a42b385710b8531a6358860c98cf1eb424a84f90b9903360448087055a0aec1698991130a033428380f498cb26ec631c71913191fbe45d87ef10a60a72630cc071359317e046808b0e1e1d5438547ed91721fb447c876c98bb1b743354c5b931231660da860e98af13c462ac4950b99314e3ce8349173a2f5a628c8f9189f23944284c4d91f2312e47288b898931c5c4ce4c478d6a26c2622c891188722bc42a4c418e221a744d8861b135930fe38a89ac974b2e944714c3d8e4a267261dc0bb099930e64ce8725131930de13786e6986b1acc3b64bd98f3e2f62619c5670a8130c61858760985f1ac44d84c2d8c2e308c4d84c2b8ac21d7a614c4390a912dd61a18b74984f1edc3ae4c258f6e1d6a426c50f109921b647f838b0fe71fcc4364c2387ca308635f860c983f164c3b64c1d892a1b9260dc7b3092a1bb260cc6bf0c1d305e38a89ba982b02ec609c33d053d2136390899c902f213447a881698231ed43ad4c0f82de028c06b47e591de1f92606c17310132024033421d844608741c74c0b81760a82604cbc907f12c6e47a8b1a91131afc4444c078e462632602c1750ba91fee186838a8fc71fec02647e18fc61f82601cbb1136130060f881f50a6614bc07f8105083e106c58f487d91da21f219ac3b7089a0f5a199c33500ae0cca5bcc7cf17fe2dbc3518b7897ff1d7c3ae857b17712eee2518bba96df0cbc5b74bfd88ae114c3004bfb97f62e0e2ba8b8297f72dec3ad875d0aee2dba5fccb3d086d2fde22c83d097eb11641eb4bf397e627fc4f7862313f52fce5f986390c562b6a5f9ca810c4a29f25f6cbe90d4e1aa45f64bf1936e1e6c4e14bef97d21a943518bed965201745f5c32f0ebd2fa63ad875d065a2ca25f3caad0a0a2a6a594c56d16512e8609c845d17412f9611c805c90f3236443c4be3879a13125f0c23700b922261a4876e8feb1fd444484ca906b20d43074bdf8fea22d43084bdd8c021d5425e4bdb8cea1ba25ecc59317af0d243b84bd58b262eb45e9cb5309952f46472888c979f23d44444bc18c422d361f2860c921f243c5a647eb80ce1fac408490f978202ec395890e979b0c641794bcb892a17525e4c8b511ea21ca5e3c6c70ed92f162c4877097871a7c02e483b8fe620ea5e0c729123d185635a8614906f239441b4bbf879a18025dec6a30e212eee34f871097731a8c5d04bb78d6a18325dac3e50c212ece35a86190c1d2ec61f284ca975f0dbc1814bad8b261dc25d5c76d17532d8c4524ba784ba01ea5d2c7ed11512e8e433884991e221225d0c6a500b9206e457881a973f1afc30a4b9d91f21fb4428829c97370f2425e4b99909a23d44324b978fda238a40fc8ed103d2e5647188e510d12e4e3b8846f0edd2e461a4829c904323bc4104b8f864e0c0a5c6c6bb0ed92e2e3fa88f30ee12e2614483aa970f2cd43084b85966a183a5c1c6a70eb52e061e7805c90731fbc41c4b7f8b4a150a5bec75f0eba15e42bd8b7b8d5201725bcc5790eb52dde3cb8b758b1a1dc25a6cb4d12652dce2ae854296e30b7c14481ea96df0cb402e4b6d8f361dc25b5c3c709792da61e6857109792d9e3ca86b50e7a1dbc5b2c8df16c723d44794b4b8c1a2d2c46f4b6191c6239446a4b5f87c61832418c8dd10612d763dd875a96b70f3420a47f18fe221ea5acc6930eb92d5e34e875a96ab1ddc5a9c88d11ca23e25a8c6bf0edd2d3e2cd83eb09952d3638c890a969723d445a4b3d889e2cf25a4c6050c06116c350805c968f082c3394b458cee19925a1c78d0edd230647a88c096831144117805c967f074c41ac8b511ea20d259ec4510eb52cee0fd83049673030405f8b12966f214c59ac8d911752cce18181630a852cc608c8542965f02ec14f4b2d836a0a72595c6070c0219140d44b298ad60172593c32b16312c9633686730476114402e480990121ff602687e78fce1ff2591c6b10c1d1f863f08000964310d43384b1f800201343f088ed0ff52c7647a884c963722d43064b198d361a6402e4b1788662c562de8540885f0d4c3b743ed87da10bc1dd4b13837206ec588c00100ce1f944778808961f20240334aff876e19aa57ccaf914d6289c57e8b0e95f32bfc51c8adb05761cf430b8af90c4e1c5c3008a81079a2c1a57fcb0f05762bfa587c73d0c2e2be431086350e2e180454883cd14f92c3650c862114392c2e1638a2696130b444f44b079522188454a4b0589b62bdc25e83cd16072c0c54f84f914e92c0e27384eb14f12c0657e8a2715ff0b1c5034afd856a0aec5054afb95f22b4c56e861915d52be657c8acd0c422b4257cc61b0c5a2b6a57bcaf715f22a242738a8c95f313cc2708a9e95ef2a5c55484dd158d) (ReplayFast.packedGroup 6 0xbc06843d180460f42147c08b051d06b601081ac831702240c541c78062071a0e5c03103950f5e01183d687a7008c1e943d980460f620d5c021035506a601081a899c702246714ca3889a328a19ac023066923ce114828e90a305d4162838a8ea7267448e875306ba0d7c1b18a9b10a21e2c479828919d22a64193875f0eba347c5dc82df0aee2a5c3cb8a8c99d30a243c58959133a24743c68791152e2a3416f864b19d21d3a479c8510f161d4c1b18a9b133a247454a878f0f362a644798a8c98e300fc07a485190a231c267ec4330a8121464ce891d05be214414487d51a4133a628e8519008607ac0f68195039521464ce891d10a22a343eb8cff153223ce1938d0d0ebe283c66186a9195d214667e8a951a021d4c1ae8a2b06c62a6c19d8a910d6a1ca454485930eea23cc47a88a511f2239442882df064e1d7c507854b18aa29cc6858ce89a4333fc54c8d1f864e2e841d64d1d82fe0eb2677c70908f21c42674c9d1160f0acc5974753960e29cc54887530c2e267448e86230c4e187454a8a97151e0a2416f87d5074a0c94191805d17862ff438848c791b2231a66fc03f01ed2c1e583832719f92c1e66f8ce905121d4c30b899d160e2a5c16f8d0b0e9e14646774ce999be33a41d2484b91ca212a66fcd01152e1d4c66f8b06918723c44614d1b825a0e9a68cc5931a1d345e34a866b089a180268ac15d0605344e25185ee97431d745d0875e8d1f1a3c348805c9a2319d43734d0584060c02403c80700cd33de24485d499bf1f3c3898a9891af16643b847538ea631c2401c04d1146200a3e0c59d09951d4e4ce891d05be1d4c6828cfc8ea71ca45448cdf14e61e2c3e087d50f961f5c54d8a9515322a3427284950b2633dc60f88fb11e6236447a88d7114a1b943a985cc9a1f02ec15982a1188a1342682c3270eba1d7c1d283a7046a117409c805c99fb33fc54c4cf78f821f5454d8cd71529337e66f8ce985be31c23f2c7e500011f9e138804d0fce210a673c2090601337e6828cdf0c8e283c6888c71133a1d3c28c8cf719dd337e6388d11151e341466f8ce912b2267448e87270c9e1d3c5488a9b0a322a34673826505122a54687879b0d6a33f2677ccef074d339e1d283ab064a0c8c6718189061201d46838ce703c934466828d0b18e1343e33a868315323436193875c9a17193c684c51f0e9d341e0cb81aa9a0b34046384d0383320c02680ca0f0f9633ca67fc71f141d33f660f8cfb98e61b9a67cc03f0a3e03d267bc32719e533d605d89d099e71c7c54c4cf18372183a677cce3060533b635f876c99d7082c1804ce999ca31c2673c199039533963948a8899c70544096818899bf1cac638ccdf152d22d63728c71116922e647c86b50c3222e2670c4310775337e38c8a0e99bb0f2c3004cdb86120c040988b2499b3019c40387f697871a845e14cd78d6a2a4245cc8e51172183a66ac35305e5334e217876f19a30d0c51346ab80b2015c3554ccf8ace1d7c616c5430a8208ec0988b3d00b90de605d8c2d19950dde1bc807506ed333663a842e999702ec27684ce999332143b74cc791f21dba662c57b0af20172661c5750aee0172660c05900b60cc265fc0230c0932f622b84a699770adc19e829c9973068c3014cb78e42283a65ac62b0fdf06d43f7860c974f00c45d34cb3803e008c2604cb184660cc2657c725195b1c8c5474cab8a0a12fa654c727194f1cb45544ca58262151a403c8ed100d328e1db84389943007c09d8bb8993f2b543918a20993b007c01184c29937285c3928a8e9933324c26546ed84de1bb25adc51316b5221e472888691672394459481991ca2062642cc8511f5310e0278c6f0ace30e243dcc4310f521de472887690af21bc42b4c9785ba0e8a649cb35111d21ae028886a98c33004332404f809e318262ac4e518a932465cb873c98b713fc39e404f809e31ba5adc64316b5013e0278c6496b702340438b5a8b0723ec211c6eb00a3236446b404f884601444d98811136e160c4d28c6b011a0224043804f00a61c9c3958729138626c44c889a10d66167464885f1135215fc5f88c3511f2239443b88b91926316c20a8999192b188c5a64c5b8c2e191462d4c93877a0f34646899899231c9c4e189a50e5226842ce89b1084601444d98811136e013c029878b0eaa1cfc3e48c350c0226a42bf88f9077a0f34472899910ee3236311890389ca238e1f2849507f10146028890300da014c349866b086e004c1db8b2a884701ac036842318c626ec39386dc88471abc2c189a518d60234044804f00a6152c34e8c8d0cb61b2c4e189b1102226ec47189a90afe108c27c8999191f18fc5df48e38f9a17c2408c69d011a022c3e3863d0e21108e2c6893d0116021c03e87970eda23e447b88f311ca23c447a88b911c6225c45285cd0ba2323c39e82ad0c1e18342978533035e11941d8843d028a108c44088631022019c0d989890c8207aa647c6170c4e18041e68998991b1a74046808b00d601b436f87b70e2218f4632474d86861dba2c1c74d1376160c2878c3899171ad41f28c5f97a61db2620c0bb057230ec1a48c2d988a0a7a3a6c74d0b05300e6208621136d22ee14f8b390539202e4058066911b0b344c6474d8e261c5c4df85711339160e4d2804f00a615fc2c189a909b6152c63189bb0a2614144cc89a10b16)) (q (ReplayFast.packedGroup 6 0x13325e9c5a317a62f1a5c7c5670eb61d7c5c78c2c9b0f286c3598a1c9b0b287435a8a189b071d7c3ae86a9165136062c984cc9aff1afc5614d7d958a1acc5614d799af22c645f44d7b94e20cf451f493194d61ad4533492f92521a4c34e892f0d6624c26bcc56d17d535de100866c9aeb0c340b6838a8063003400480309ae7199422086669ae31a5c3034ccf8d7e2b7a342c68509261b925c7c32f16de2cf422d8547171e130a450c04d1142156a616c75f185a1d6a652cb190eb932762b3875f0eb608ec64e8ccf194a1a4c353805d026204ec2a384c31adf11f46514d6d9ace0bca652c5670ebe1d6c11d8c9d199e329409d805d167a151c5c7c097171d329611d8567193a12fc261851308b60f4c02e83b7194935ae3148a189ad31acc2174d67902623fa6b2c6b5085d123e2aa848e9ac7125427d85cc9ac3125435986e4935f26bc4b588089abf06cc0d88b109abb141c25e4d5b8a9e123e24785cc97fb2ff42534d5984de0e226abc26f128d2fe63498bf9198a1d6a6aac1b51831354e571849514fd2fe6354875d046e08b4303866d0ce20f1c23f8bf89aa322b42e64d4f90b6226460082f09a9b353454684df14f1353626e84e514e5352e5a9876c9a931fcc47f4d478c7a180a6a2c35316592f96302860112d21a9c5f24d4384de0b0c1c44d4185c21d3a69fc353053d34f61e383ba86af2b3c35f8acc86ab0d5c1aa88089a771afc56e4d398d7e286258fc105163d34de24a83fc9a6b34c42bd857916322dbc3ae49a5934a0034004800b10b934ce137894098c320744608c60904320840834d318eb61d7c1978b18970b06d45c24d2f9426162c508482190422c3a696cd2d05a20b1c4f34d2d93da0b2c5054d2b9a560afc1658a069a57279c15a89e89a5334a46958aaf0b3a2a7a695c58d0b262a72694cacb155a162c55e4d27958e154455c448188ee12042094cdb8416336a692c493091a2022691c0bb09a1348669089e905aa2722690c2c1057e271268fcacb0aa22af2686c1570311342e5e1805d079e181a683c25b04be066a680c20b0d1e19b267fc68f0cd533a603c847d0ce6252c1064cd182c2033a60fc1750ba51a0e60f8682997f0d0c1a98a26983f1dc44be8cd097f725f451c8c35146d2ede3588662971f057408d4b6780da01a42e2468394822f5c512467f8d062b8c33f8ad09303008465f497d86a61dc24bcc0750db925d624286dd12e301d42e249658de61be4335496192c2259427c84ff13ad259653c84fd139d258656389e109f62a0a043c96512c10116043804492db25b44f482b9138925b616782b713911a0e33c8683159d25964b28a9f09de275a4b4c4c1027a12f24b2c4e709fa274a4aac3b7078625524b0cac7155213a44f0495d942a28442738a1e92b3016408d49558cd6252c35649518c0e250e0cb894285b7271c16d8a06929b10d4216853907a612f24a5c66b045e19ca4a3c175059e0e3a4a1c22b0351250619e82b7036a0a7449bcb99071124b63e78d1e92471f445fd49098c422d9a47ac791183d23c630c8bb6802b24c400a48ed924223b2472c91d11c9237648a88dc91b3244446c48cf926e233a457c927115d228e49a88a2913724ec44d4897925e225a44ac9191129224648688909107241c441487f925a21fa438c92910e121be484886e90c7244c431485d92462172477c35d171d00b600e802c81170084674407b849e022a022c01d0089010600e804080870074021403b80fe00ea01cc07f007100f603f803c8077009401d4039804a00e201ec02500790036006807a8017002c03d4009801201ea00ac975002923b64ae801491cb256400a48dd92a2005246cc94b0029233e4be8014915f259400a48a392f2005244dc9810029225e4b88014912b255400a4891928e0052441c941002921fe4b6801490e325a400a486f92860052431c94d002921764b0801480e301c400a406f80de0052019c033002900c60188014805b00b400a407380e60052017c02f00290136431804c907f218c41f40679146019a42cc8a310fd200646788008fd3233c3f4400191ba0002416c8dd10591fe646e87f8907b23bc41e482f91da20ba40ac8ed1029024e4728092904b23c444b482391e2216240ec8f5112904ae437812a902721bc42e480f90de2072238c8af08e12036457889a900b22bc44843b391b20eca238c88308e10ece43883b2829f20940a7412b904604aa049c8130125019e407806690032034033404d900a01323ffc7ff00991fa6400804c80031fa40004b39804e2ce2589c02916252e860448ba097df1f3c5f74b058e6a2c12607c2c5181d22263cc888897831ac45e04cf985c6342a13ac2e319f109ce041827284e3020c13a4177810205da0cfc08304e1006e00d819e8187009c06141bf805206fa0dec029037900ee00b803a8073005c01c4497810a125a01ec017007933a61158d0691e71f2c686408b811623ca65ec08d19792fde0118bf697eb008c5fa44ad811a12b21fac03307e90fce01983f287ab008c1ea4045805a0112257c08d095d129e04684a68957023425544a9811a12a2056c01f015902be00f80ae8163007c058428d81160a32145c08b05150a4604582908527022c14941878112061a0c6c089031901060168040808700b4021418981120622067c02f019d072601881c881a3) (ReplayFast.packedGroup 6 0x59c0c5815502a2008448a8911055e001c002800307161fec1858d909c73141c2604cb38046241c003800500061c9465988e49c6b08241844dd19ba200e2659c507196520b6416801a9b230c0c431492f84120dc4184491d841e0c1a1a3c2af068e030414f4919972a0e2a448c8911c711fee157833d0ff5244e359876e9123008c4838007000a000c258892f1c7d217e07980f702a60342011c007000a000c0118e4e8b2316446c84023800600140038e3f000e00140018e350042245401189271222001c002800309d21c944728e6910ba162c62087271275008e0018005000e399c71f4021800e00140018e5b126a224472988cf1cce244c0018005000e394c4678e5b126a224472c893b1222008c00f8021098238e2010c927000a000c0038891004223b42828e388043136c19387cb0ebe152c0028003000e224442f89070a2e147c48e80211231217e2c98007000a000c15980bb0e4a2394734885d099a222c4498857053e209442f481781b2205c1504e71836a39be1f28d0e9cdb1f54324874e9cd71b0c4034e698046007c730c567098537ae2c6877110bf14cc19d80f906051fa63f4885e9227001c002800312263982497c003000e001447285111bd5244e0018005000e394c4678e59127624444488e69124e24bc15989131c6b23b439288e50a0a32ca497c003000a001c44889071cd624a628b8e388043008c010875d125e1814494492f8b261c84497491392260d4c2c98e349cd7007c00e800305c21ca407b80f302f20342734c0050006001c4488e678e4a001c002800311ca143c6f54e6590ae0a82731ce3f1121398672d88a29c6b13a471a4e5f8b7e150272ec3e51995396e00380050006391a72cc007000a000c4488e57800e000c00287271c9d395619383009ca71c7c4864d75868235d262ac58b18a939461c68127071130c633a8c309c9f1c644514d0d85ba3432726c7bb0eb9391672288a287c3168c1f04dfd830a17b42f7851b1bf9392e2c58e329c93228c723c7191121391638988ce9c871c5c4514e4182c605741824e3f8e3e233a71ec3e518d138ee5d88c7918ad11d62088475082938e6392891c925f185c0038005000624bc644887e9c6f11f42a34e3581760a7c42a8805187524a639089289c671ecc62a4e318a0212fa717c6970d2a0172716c4cf1c57324c3084bc997920ff2714c1b501760f9431580371996223c4498839101e215c0eb80db07060a8a5f2c64908292df61f483eb162121ee3958729155a1d0c1568be51c3621ec4f282e305c229c45be8e238e4a2a6a5f0c75d0eb6180c09f8be096fb2b8451f8a05036a270c49d87231c462b5c54383e50c56184445f885716fa0a7243dce1b17ca2b843958a3f0e522ab43a182ad138624ec43d8a710e461c947118ad715362a1c1f2837916fb0cf452c8b7d1c4f0ca41958cc500ba116c3ad4e25993a159c3af875b06520cac22d805c90f72f9443d8a871c471c8c3928ad7079a2a6a43dc729155a2b841f28be5077a1cac51f82ad05c20b7c4f28a05017613b40da862b006e0a8443d83fa9c4312942094e1f876a0fd270ec4a50be52f9670d87470e92270c49d87230e4a2b5c5f28a9a9c371c7c57a433986060c2411683389c330c0c116830883ef091c0c981f69c2f09bc31b86ea9c2b0a7c1248347100d25366fc855d1b52150c4a685469c27055c0c3436f86de0c02457c9a9001600244574249853e092415043dd87ba133a5c0c4bf098204fc5c04e118c8e383e01f84108bf717ec2fe845e9c1b0f246e64e0b801600340174e098c562b72703c4ff09da2aa2702c59d1541380e04a80ac98bf0a1c38646bb8f9a1d7a1f0c6bb07c2317a700c0db1bff203c4494dfd88e612a26fdc23b066137e62ae84be9bef15dc3af4df58bda17cc23b84a89be7312c5a64de78eda30d435a8ad893031f5c28c8c6b0c862604491857717d534c669885771bcd37c604280830dd537be044808d188617ba6f6c6bd0edd2dee3538b7a9bcb04d42f94c6b98d637926f5c01f004624742b884c498d702240468c6b0be537a62b884be9bcf34c4652832d19853796044808d0be1378e16582c314d93786286855d1b15377e1678175071937761a989089bb706c43074dd9876e375e22683d29bab36a42614d99868636626e9c3e507f137463fc87fe9b8337041fc44938926111c3724dcf879a373628184bc9b97141c25f4dc98ace12fa6e3c5671b1537162268546990b180c303864307a12f1e36383e3190a2f1a6e1c3cd098134960428d249b832f3c4394dbf8e5628d24d7c92b135d207640e88a49b7b0d0c6a1c30d1a8536ee1a1877088eb11d42554db98a26362a6dbccab1b52150a400c8010a8136d634586009b67181c4a186709053154c4144db1868636be18688509b5b125462a81290ba91246248867b0dc936ae0da8ac0905303fc299480182ba151a0bbc177100220a2221c5d5088617426d4c12f012e02b269bc02b004a34dc4a94da78d261d826d2c3b908f60fca6d1c6930c0d368601c83fc9b3f055c2e24d9d8a2a362a6cdc44b094d36660ba838a931b2634004800d001622426cbc00b10dd365600588a29b1f363c51d4d93850e0eaa69dcd3b15c9209e4138b0f02ee364624585d49b1f164c3988aa88033006400b890f01b136361e686089b170f3425e4d898122))) (q (q (ReplayFast.packedGroup 6 0x26544c489a187ca26761fc8b1b10e5265602789a909ca2622029c07d00a60fdc1e883b7009e26a44ce84f104ce270c0a38995136e1ecc24a806b00d201b462389a1134a26cc621872916ce15024d9cc6d137e099c066804f028e1f7c621875a934316342a68bab0b99099e0668c631376099c637493d82da3032413c6351781099e6218c10819b051c4ca89b71d8e26cc13389bb0c6a24f44d080cd185e209a4d0c07d0c6a013c4d484f9092a0ef44d089b117832f041f28c08927b31244dd42678e4e310c76389b30cea013c4d48267136d051e02789a918ca24f461c86751d823b1c4db89b3092a1ca44d08c83028d31d631e87d50e2130e66328c4318da26fc5f8c7cb0eb52d865d4892884cf12544d8862304cd262639489a0927b1c9c63249018b1a15442e64827809e26a427c86751d8226dc24a87ad0dca111e5b0873c80fb319403e8c4318722682133c9b70d62013c4d4806b00d201b44e18bf10dca234c46888c316c6198c61a84170b12163474d407d80fa26c20a3c9b7009e26a44e18bf10d6631d4764407d80fa301c4d6804f1352180433a8ec11d8e26dc4d984950c461ac471e8c4b11aa1b943d68bf10e4e26ea03ecc631376185c75f89a1180e26b431e89b70c8a26244d8807d0e4e270a03ec3e5009e26a424a84e5127a01f4480879b0b261ad458d88a511a221cc6d685d50dd61b941fe83f904ce09bc1358447006e073c3fe8613104e2cd40a388fb0ee93b262c98c349d8f301c4d6869318dd3b162728bb09d87003c0564ec1980e26b434e8c6e9d7f310c63189bb18733a3461c4d618c72358275ec0b318d53aee1e384c284470d2473e421f8446087c0e947e98faa3502190c7e90641336666c80389d73145425f4eb7841619b2758c2d10e7938963dd875e9b030884113838e835b06b40cd4c6b89ba360261fc2b70c3e06d43078c17917e215c5c84c038e8a12f24c2c79f0b1a2f5a4aac68d0eb522360e581e2909b37cc47c404f809e31ba3fac59d176114261e3895488df09a4712446787ca1fd443940f788ce11bc372404f809e1f24632408d86922cba044c4350a81013e63585091376013c44689850a223122027c509137630fc28489bb01ee270c75b808d0112013c2f7858918d6136c34e8693136e26cc3ca8c3511f22e5c75840f79d6e03dc02785091376023404485ef0b1231ac4d88c03109a26b434e8693136e26cc3588ea313321434624484d982e142675b808d0112013c2f7858918d6136c2848519134226644d88bb1111e2cd475c884d13593ae61f288110d2626dc4d9862318d13ade027875a9d6b1b743364eb3802202b2027c561009d3ac638b873d133a18d428689989d5f08841c44ead8f721d7a755c567009d3aa670b826f0b960e3a753c119060d3a9626180970a853a8e2758c889d432cd447d88f49d3f1c7c4c64e9d8c4630726f7c1190a8d16be38c898c81ef26842d78dee812b03dc07a809501a13a6e2a089a49d33104c70f84149067019c41981bc9d2f0a243844e958cee198a6ebcaff1bad3a4e5128a591aaa29426f6c20b0ce109161228dec9d230c0c184813f045a0172747c725140d203640688fc9d1b141425e4e8b88ba04fc02e4e899d0a15dc6618bb91d0f0ca43ae48218a6e14bc0a5812510413a163af875b06562ee24c8c9910016002400688d8964b04fc662822d16493a0e3e782890e213a0640988c89cff15747184e379c6e150a441c9850016003400488829cfb0abc14e455982e615642e84e7b827602b273cca0d143a284431183e5190e39de3588a1a998b310c6624e7593ce28645038a1d1416282450a894184de1ecc4a04e73965a2a8a734c40517ed389613688088007000c7124e278006389a705c0031c152dee0018b7a9c5f000c7174ca58006329269ac0031a692f860018be09703000c5c04c2d800630b26c1c0031b0535e60018d7897d3000c5f44031800600c25c7c003171d342e0018d0a97f3000c5fc4d018006340266dc00319b501c6001807099ff000c67f406f800601ba017c003005d01ce00180728067000c0194ba180062e82496c003125933160018cc49787000c5e14cc38006330a347c0030d1d2ffe0018bfe9773000c5dc4b7980062de25f6c00317d9248e001892296df000c5b74bef80062fba594c00316512d060018b409693000c5a44b2b80062caa02ec00300b92c960018b249633000c58c4b2780062c9a733c45b07a5396e3588c889cb316743b64e57897a130c28a80ac9ca7113421b4e4f8262046a721c571096f1f343ad413d827a15fc25d84b7081938fe115820c9b23390c4724d3182720622659c71711c924ee24a8ccc926b164c26e8c409243000c49049298b261732493c7b90eb524863e88d30922b0b5c15540d78176035a488c64b0e9d24362ce8c34920f02e42cf84cc91231674266415182da202202ac59d0ee1008e2c584cc8043150400fc4850cd5000e72d89350e56000c486400589c630ea001c021122a244444889271cae24ec3cf83490006007c01188ff0fe60012011c9111966248401089151cae24ec4488bd9124d007e65989211122249c72b893b004224544888c4f11f22f62001c023120e24a4001401d84de001e24a86ea800b24444488023120e008448a82af00aa007c00e829f016605440774003800e00140018e4e82a3) (ReplayFast.packedGroup 6 0x287a7b5cf6b1edf1c6477e4f6d8e2a2b527b5cad30e362bc27b4c11102760c1a7b3cb1305393d9608887290a8616ec26a80091b2a3d943b08713174d3d96004813b131a12fc7b1c72511c93d865d38f5f8e3621c27aec05d085a33fa6fbc25d06f902660ac809901a10cde02c805b066d0d4638f8a22869f0d3c1a88b0e92471f446fb89229eb706cc360860e9e8f002c7a34f599c6e328c2a34f578ace360c3ad869316f604c409d8f559c6e151c65184c29ea71c34383824f045219041454dd199fe1a3c6eb4d598b16139c265486182e605d46e8435b80ce21841ad4ce999d20e32223c7af09f2111c60d4b1f81fe2c7a168c7af05a235627a8c15d06123454116820e9e9f2d747a6c75f065e2dea7a5c4c112d202b22ecc5df0bb212f23d0c7a115dd3d26129870c9e8f0024006889a9e8b29c43d78aee9e871c3c383823505153d0621a8ed89e7f0034004800b11d93cf61888d249e771fdc01e4f3189fa18dc7988dde9e73117402e4f3783d607a4118828e9e6b01741e784bc9e67144477284be9e632e5439e4e9b8b563a6a10cc6cf04fe1c2a00dc191048e086400d4f2f9756174a796c22f06013cae16f83a5074e0a0c09c805c9cd71b14735482b8d7e26da37cc7010df208f20dfc5430a820444216805c803706fc415801a9e5316342748c409a0b0ca46824ead8ae23ab2793cf27139a0aec4e44f2785a60b045134e138be6384c2f44f25845a08426efc7b31bbd3c8e0d186049dbf3b7c3b647ed8d7e1fb460c4f218f9634d278fc2f11e3b07bc3364ddf84de377a78dcf19155539ce5168e7313e53c6638f8a10840f081c0054f178ae2249a0e1c1c30cb13c56192832300b93c4e3b08f1186563c3e194805c9e1b1d7c3ad832b16f53c2e20d880892f301dc4bc4f098f6e3c145ff8f0786523312782c7b71d093a263e68e889e070f942ce8a769d5f089c7574f0191ee208c66a4eff83fe0c0277ec715142d3bee3898a20964b1c6c38f8a16809f013c5924e8b809e3a2a748c04f1d213a260278e889d0b013c7424921809e2482001c04f0005389e0278e2696f7013c5bd4e2f809e38ba652c04f194934d60278d3497c3013c5f04b81809e2e02616c04f1859360e0278d82993b013c64e4be9809e2fa25c7c04f171d342e0278d0a97f3013c5fc4d01809e340266dc04f19b533fe0278cfe8017013c0054009809e0022006c04f001924b6027892c9787013c5e14cc3809e330a347c04f0d1d32860278ca097ff013c5ff4bb9809e2ee25bcc04f16f12fb60278bec9247013c4914b6f809e2dba5f7c04f17dd2ca60278b289683013c5a04b49809e2d22020c04f0081010e027804280bb013c02e4b19809e2c62593c04f164d3be602785690aca017277bc58b17613bd616984ef0e793bce3ff80fb10153656027800d1b293bc62c58ca89ddf2bbc1a48a6a9b5736ac5184eed86920a7a664c6b50c463322775c5ed0be211542544ee9809e2c643364d97809e00346cb4ee785a61cf268ac1631a293b96027856f0ae60172771c72115313b863ba8edf989a183a76ec79d1db70d243ba4ed98ce219ac12d820c91770cf415d88ba9daf09641064ed594821e6452a4d79809e1f2c6bc4ed3809e1a7466e8be09d970b7c50c872914223b2c506864f0e9e1f2c510871b142e3b3c768c71d141d3b3e02783cd1b161804302896908ba08e402e4ecb8e4e288c4888a1d07ca1ad4311860d009e0b7c3938a231222287435a8b3511f63b2c3a78645142e1c6c5108ecd142a1c845078571097a1d6c3af845b16dd3b3645e880509ca164c5d84ecb8fae1f2c50a88f514413b262c98c8a9d8f06d4315861092230b7c3ea89109d830f9427689951d7f324c2684eab88f60ee421b4ea3802610c41074e9b809e10b402e85630216150a61ec15918791bee2f686fb0bd539de0b18e3f82b6150a71ecb51143138a6101866c9c2f19345ad4e0b942e1c6c5104db18582281a415c82f105536b650684eb142109ee13d870c9b37058c2f74d9985c6337a6afc4731b350316062806e9a730d0c5054497887a125a674c16d1a49320e5118c7d9a72286a637c44f087131b626e858b0b9931961578c1298c71c8c5264c49855e0b0c4f44c47941628241898e749887057c1ba4c3d8132046a61cc04f0012382a617ca9118231c9450c4c0d943a39dc50c4c09840a0c02603c473089612aa5e0c16704e906360c5818d026a00fc0794ba7809e002c0068009119d2df6208841308a60f5a5b3c03f03d92d6e01f81ea8063097c0278030938713b44e1408d857202324d8c4fd13611b6e3cd8ec88db3013c097805c8b031b6403c86da8afb15f402c858093870adc71449bf80562df24ddc0291abd209e2758826936f189c75149b38f3e36620bbc08102ed26c61698c7c8b2313942c849ad8f5e385a4d4c79f1b61123e278848e9333121467449958c4638f24c4c5011bd121ee393887a832f065c71f4811809e002c004800d10fd099e027800b0012003446e406d809e2e9a018c00b006101ae00981a880d306a4303404f80da01ac034898d180e26b4027899918c626ec5ad8c3c828f0c9c3af40cd879a130a03ec3530539013e0278c6e80a70d240da8e7c809f301c4d6804f10223192027c9b704ce270c4d886b50c4601f40278147019a31bc0298eab0eb61f7c4d48495077a)) (q (ReplayFast.packedGroup 6 0x3b0605d8ec09ef31c7c50f42918e362bd20d6cfc700ea06b4009800f1eb2046c1548059104e0f4a0d6c1dd00260a440d685fd1ef20974005811702c61514651842d04160f44336863f0db9097612e8fd1840a066a7bcc37106e6002a0d6c29103ba004c1eb833507aa016c7bc8163001601b41028efd0c9e06b27e7c78f1f053de67bc8a8e9e4b27e45668acf14662d446268d548523077414885fd1e4a328c7e3800b02c63f1c71f800a9f9b34ac39e4fa78ee21dbc7d386b51f5139d61858e750e323f2e3928a969f931c945224fc784c209643364f259e4a3f240b18fc69f9315140858fc7801601b412c819a8523004c1eb8335054a01641484f2585220a960b1815b0a890a46007811b0a8d077614882a503ba101403b800f1c6e12fc154c12f0235077603b829100f207741bd82a51e4a17f41e78f87055216dc23e85a7090a19ac7c48fc58c7a3f0a154ccfd00ee01e41bf800f1c6e046c395873100ae08441544fc39f423f0638f8f999432284450a8a23143a283476681de96072c0c5418aa909ca2b1a7c6c63d1f133e647b8c71f1ee13c9603b82910026003c1e98059023638da771ca150f22288a58acaf515ce1fb456f41dd854a0a4403c8077001e16f458b85411c6e109408d8057025e04c4096821103ba209e20284be8aaf1c8c56841dd80260f4c2fe85570e4e077432c477d892a209a0efca191422286c4ca8a0c83bb066c397877d03be07741d683748aaf19040e4c19b0e5e0722152c29100f201dc00986171f1a17f42ab8425086632141e88405080e191c31f82a51f120dea152c72d054a249c7b942a793f6293c5338d4314310a96007833b15ee3dcc3b0875b16ba1e2c1ba8f25033606bc15382a51f3a2c5454a8a971dc63ee27cec0f301ea04d40584b15962a3b8c7dc8f7b8e4a287a771c8e711d62cd43f98dab164629a450d89fd1a8629426d5cac1149e299c50c8daf13b52c563928a1c8fb736ac4fb45579f1a17f4148807900ee004c0078b1506fe0dec3ed8c8505b2016402d811b0a8a16242db85a7090a19ac108819b035e0a9c5f880590c861914022863d001e185c7d08f8f1f3a02c477180f309b6155a771cf7d0aaf155c38e8a930fda2a422abc55715591f6e1488f8d00ee01e458a837f06f617f419d8f7b0fb612143358ee307963e267b98f8796de1d82771c01307a2070c7e047db80f201dc009800f0e62151408d805900ae04c409683d1080a100c32385eb051a1d8457b87db1f6a0eb477182ad1f0e2bc44848aec9f0f2bdc7c389091f113f060cd805b04213dee03b829100f22c541bd8f8d0bfa004c007833b0c2e18fc5f783d100b2016c08d85450b1216dc2d3848515ee3d747da82111ef61dc40cd88f9035e2f4477187ed14fe2ec45524fbf9dc61fb4572871715253e36148807900ee004c00783d7066a016408d8f8d06fe1cac148807900ee0cd4007801307ae016408d8f8d06f63dcc7dec76107261d6a7c6c5bd0a890a4603c82911c6e0bfc7de85fd0c823e327dece371f770bec3b08b2498472b3c5508acd184629ea7b6c7131ed90e561cb83950e193dee7dd8f7b15e13eee3c6879715912c965928c9e9f7334b439e4fb595e63ebe38b8a9a9f332bc438c8a209f2f2bcc7c5c71515ad3dee3c88ac68553066c15487329dc72b746fec7171521379e57988b38e32288a148c0791ef638dc17f82910cff17f42fbc6451f2d0a467bd8f991c6e0bec3b0811105fe3b8c007833b077a185c6fe85890b6e11f42d38ded1f6a1014203864f079212fc02e8291033a1cac64f8faf0cfe3e547c58de711f222cc2fb8acf159a27e45198fb7836a1fb27dacb251f432a147d08aec9f672a84566899514f53eae38d8ad09bfb3dec7cc8e3705f61d8408882ff1dc601e403b8013001e0cec1de86170a82105c212843307a601743948405080e193c25f8291033a02b4395873f06fa327c6fe8fab1f5e19fc7c58f951bce23e447b88b3118617dc5678fb18d66198a7d7caef15b62b8c57689ff158a28e435f81b50f223b827d5cfab1f5b2bd4555859315913eae7ca871b1eef3ddc5504fa99582164c5514fa795de2a9c2c98ac4852301e403b823d05220e541cc835d012a02b27cccf7b00f2004c7c886430bfa19141e8844d1f313e961f28aa49f472b845338ac1154627ec56c89db0db635246ef4fa195ea2aac5738ac915be3b344ca4f9f8d7e321a2abcacb150e2a6c57085571c753e765778adb0fda2b8a7cdcadb07ca2a027ccc54705fe3e5e39581c903353e4619a8f909f2b2b5c7c9c72314453e462a382fb0ec22a3a7c7cf8b15de1e445624f8b8f1e3e2a7c6c19b055207227c5c7a715953e0e577879314d53dee77180771f0617f47bd8e37079a0f3c17f82fb0222066c02e81c31bee08f414186589ef73b8c7bd85a71f023dca7bdcf7b1ee53e2638e8a969f0f2a5438b8aea9f0b2aa42c98ac69f0738dc17d87611ed53e063b0875b064e1f7a7bbc593157d3b8e2de8f7b0e4e3dda547ca8f1dc62b527bfc7a90f4e298a547c71b0e3a2a3a7becf7d1efe27442748a8c9eff137427189d69efb2a7c54484f513a53dee7bc84251e253de62a282fb0ec13dde7b585fd1ee638dc1e683cf05fe0bec0888659033601740ee823c9eeb1c5c5074f739ee61c7c578871715313dce5108f718e26287a77eccaf1dfa) (q (ReplayFast.packedGroup 6 0x2aac56f899515d939de03682d11c8a159c7c64e4585a217f40368459190a38fe5ca8de58e323dd26ebc19b00e137163dd8bec9b232f3438b8cfd958e2bac3d98a6c979b2a5454687b314b92d0e5a18b959ef62a5a5a1c717152a2a344f889d114ba2c5e1698f30933b121400643198e36293217cc30d05f10c4e18c8313141525061308f4885a301b416888ed8ace2c9246ec8dd15921e7c53748dd8f261e4453147838ace3daa270c4e10e621364651815f0def01e41bf44e189b230f42a44333801a00245d3800b1ebd0be652b8ac9147a29bc56f8aed1282280a152c2a50a91056e03b815b19461522168c06d066a2fd400882a5151e15842a481630f0a3bf439485c500f21cac1bf42a58266056c08d406d80da0ccc16882a50bfa3f1c17c84e1078e39dc1e683cf0f061bdc7de807311ba18f425486dd0cda080c02e873f1eca1d142e28de5097d1bde3c18fc7166206fc2a1807304060bec336823d0dee1b723c1c785037e080c3c1866c85f3369c194832b05f201743bfc44d0ce1138619982a51f8e0b4403688ed02c63ef4270864307823642270c8ed02c60ccc1528fc709c201b4800866b090a00343bf88dc91db0ccc1528fc70bfa0b4403680891662150471f88e500e610b464287171b2913863c282d1066601b40448b311ff10a961688dc5054a39dc16884e1202a3ef4199806d11da0efc7ec48ed9bb2151c17f8670904f0ca459247818e3e2872270ce7705a20ccc03680891662150c038887100e60bec3b0871b174d0a96168833300da0cd41528def0a8213843358787090a00341ea80731b22192436e44e184c22bfc03842d1866601b41de88271f8e0b441e38e77079a0f3c2708781104e0b441e3806d079a39dc1998fc7077a0f3c27089990012402a46ec0091c8913867e3833b0c2e150c2a08b1701f20aa408d843310c612fc02b8131025a136c76b87610cda233c35784e1113626345e6882311ee2d0c451877f8c7a1b72270c6af162e22542a084330e5a1dfc36588ed102212a400a83e50bde22bc24a899c85a30ccc4138fc700da0b440b18999001a256432184e08f031d6c7c3878089c3058c7fa42d18666209c7e3806d0676185c0448959080a0ffc32383cb0c8618fc71f8b1711ca00bc43788a3002a13644768ff909c2369c3ad8f8706161e2c46e8fb9172a0b4258bccfd00112566800901107a1209e199806d12b239dc80a88270ec21d6c80b83930f031e041bd4827a02a01b419989591cee405c58b80091c6e121415488271bad2c5e80a806d0666256473b8b1706fe3d841df80730e563db27b0cdd90a8e046c02b8ed8962f405403683331cee2c5c7b04dd79bae19aa80bc5410a8637641548826a02b3f1c19950139ede3e3e5698723143d256619a82a51f1e25644cc854092b30cd44ac8546a023016c76c4f8f84c219aa199c3331f1e37163b082fb06520cac6e2805c9f1f01b47c783330676185c7f883c71eb23f8c08c87851c8a18f4322872b11b2233c44d8897002a21bc43f878f201f3e44806cc4d16a1402e74f88ce9feb00340048d909fc72cc47f485409f7b002423e8dee86670ccc7de8ff51f1e3eec7f883cd1f121cac1bf807919463f8c39485c50a1e12fc804c2a91eb13f8e7f190078e52143c7e24f799ef22bc2802cae7147a2b7c6aa8a029fdb3fb457a4e93949e3a4c4f550038e3e2e9a7ffcfff15351e363c68af515e21e545764d879b0e288a800c44d076e0f427fdca4f0d6a294a7ddc7271f113ed65628ac1158628c47c889f686673fd419d8fbb06ee0dec03c8ca31ff61624199875b0ec2151c3c5830b01f20aa4398873f0b8a177c6e48fb50ee223dc4118fcf0e2e0bcc5224fcf85e62952199cff51f760dec03c8ca300da094c12c8f8f0bfa3fc41e383cf00e20ccc2a34f839f063f3c3d48a709fff2a1c26f8aac9ffb0f946644e5b95d22a1c5778aad1cb62b827fdcff51f760dec03c8ca30a810cce087805d066608f2482caf315ca2a0c5548add16a20f946268c20803300644824fbb8f0a3eea760ca93151228ac5398a9113a23b0454a4ff9919e1c744724ff794be296c533899514d53fd603b8ca305493fce18682f29fe33fc454c872514413fc638f8ed09fdf1c745224fed8e3a2a6a7ddc72f0a8615040ad8ca300f20dd27c7cfbb1f1d3fae35f87769edb3db46ca4fe999460edc0394f8f9f1e39dc59287611eb21d6c15481310726372408d8405002233041e94fe39fc615127f3cae7147a28845558adf13c61afc5838c510eed3f9651f82b514453f8e15484be9fc300245d387131b29333e6678ae69ec300340048f609eff3dfc53587ab15893f7e2018453094d3f7600480149fb713c454f4fd99ebe233a7c8c1b516453e3e7c88f8e96172c2c51d82af14d92c2e57e8b0a9faf1e5c5624fd595de2b2c3d68af292b30034004895907ad3e3e5478f8f17d20e4c3b04f8f866a15045478f8f06ee1cac77e4e4f9c9e1d827e9c13118793e3e3c0875a8f1b1e34579878f15d50aa604b82a884bb2bb453787b3159107767c78af515da1e6c564406d83ba39dc005806d04ba3f1c7e9425d8bfa09727e9c06d1f773eec7ac41ad95ea2bb43ce8a6e80db077473b800b04b201b40d685fd033539c65428ae715be2aac57689e31d8228f23d0cadb13fe2a0451c89df1ce22a9a3c6c78d0f41) (ReplayFast.packedGroup 6 0xf3c7ac8b6f01f222cc38c8a09141631f47fec3431ada1d327e9c5a50a81256680988751f121d6c3b090050f1640543208959079e00845b783f30fbe3f4c82d8a5515062b745798aeb14da2aa41a18ffca0b71d6c3b08b6f0fbe00841f98fd30f1622cc82c871914160d0c62150598e32282282bcdbb12621db280ac75b0ec24014185878b0bfa185c32c8bef0de62594336900103de08b468581310276150c6e4858920ae29545798a6d068640546dd505789b616247dc88df16c61c6482aca2320a728246dd8a0aa00b0f3471f4f838e9a282a3c3d005189a1e1a703c2b1143d1c0e8278af287571c0c1d544ef9f06381c2778a74a013290c1a18a5a85ff1dc417f86bf209939fe8048e7ea0931c7c50c4bfb97f64124528505195da2b7c5558a8517ea3ff273bcc9111f10b4652a8e7705a135ee6bd8a58a09f2954482834314d94136527834314cd412e7c28af2a04340843b65049986a294a823c0ab097d41160558f32804310cc0104dd784f208f2103c2071bad007e219801ea03b292c2c98a46a02340741544fd38b4a14047e94959a0020f444ac866b0ce2409402c800f202201dc36e4fd38a863f4c26c503b9cea16ac80e85429ceb10cc2d385409baf19b40188dd70db921d68098f891b8a1d6c3b08c25124e1e2c81d872f207a1cb407c830b077a185c73a8874a0872bac57cc719143921d6581887515f241064738b35207f1c640ef4fa595b229fc6a98fa507f139d61e686471ce940f62a185470b7a328a81dcf890eb61dec81d4dc19b823b1281dcf890ec21d6c2a185410262113402e822d0ef23ba243acb0314aa2a0c5638add15522bac5368a3b092a0f9419e83f910ea208c7e7503995822d3453c48e3941a28544718a18a06f2a8c61d89daa06b1c6450a42218dd6088437250338216017272fc5bf00ee397c2a1844d19461b2c6bb5031863e2902817c6cb0f11374e5148a31145a12546e94b4b87ca2d2a68dc1311a3540b659a8ec69ce7291c5168a5f067a39ca815ca29176228d26e9ca291ba628d2814ca9115122a347628a72a04f3f2450450118236081c2428544a01f409421690110cda07f480750258cd6096c3385023856a0b344e45021a0421ad451c897d14a54086527897d1469407e0e0819aa03b01d436e8d76a037045403750198e3e285280bca410692289280acd6705e14046103866c9aef042c08a8d7700b9403e02e820d015201c2805c5411f7a151a6bbcd7700dd3fe65558adf17622a127fac35314553f867ac8dc91f7b05741544f8393a613ac4e74f7b958e278427a8a9695fb2bf45858a069cef0d4c51d4bf594ae0d4c51e499d880a100c2f4478794ae2b7c5738a3d0d7e10ba1e9cdd907a611642a042ff94a20d0c53442818ace2fd2109c2810e19056e19e8a6480db01b410987871cee0bfc0ad8f7b0bfa0f1c39587271f0626741be88f31fe13e367c686b50d662b627c6cadb0d7e2b8a4cec99d06523fc27c1cb291fe13dee03688ed04261e1c0368f7b151e0ca439f875c9ef72ca45474e778f0e084c03684591cde3dec73b85fd190a3be439382e69ef701b422c87871cde39dc2fe8c850e4e159c2ae86431e931ca47e14e7780da116447683d69cdf18f432483d2933b0964129823c923b0dac48e42ff876e19c47e38aff05fe15240b1899c9cd328cc15a8a169c8b080c3384d91890e0032659caa50b262b0a0adc16302b5311e1e686588f471e8c5648af10f6229ba3d2caab144228f458389e28f471e8c53687ab158d1e8e3d187a514c50b9e7e382030cda19c421986dc85a32bcc5728a0115ba2bac8078a3a854b2ca41948d82842701b422c833b05a217f41098fc705ce0a943c3863d0c8632142ae856703ba1ca4621871f1ced310e5118a1d143228347fe8a109333292c51289eb14b228245218a4f148e272c0da859309ca39ba152c013054a26640b1800c968714e433584850db91e1e03684079e6238fa173c21300da101c39382e689c3311c51044078a721e1c33542e780da0b9c2ae8f7a85cf01b410982a51e62084c168806d17ee39a420386470c7e0b9a1bdc00b06f50b9e7e384590e5e0b9c1b48dc50b0e04cc2a484331fc10b9e19d82e706ea310c0aa80f51b222d0a1bdccb31b290a9600884350549084e168806d09c239141e083c71e92084c394837b1ef715847f8437b82c6171403c837b1f8a3d863e58bec87370e6c7b08ac50f3a298a7b0c79b0f3e29aa1cdcacb15de1ecc538437795360d963928a2284273d241688e45002613840b1806d0bfa11641b28f89165215842e2807906f6084c5f68b6f073608f21b2cf4905a239141e383c109c2058c03685890bfa11642a5833b0b6e16940068fdf04b2094c7c48b2906ee08f41b2875912823d847ea8f651edb2bac3cd8ac69ecb1e643ca8a6a9ec3379454b8af315062bac56387711752315a7afc56300b9391603682d11c8a15741e685671e923d7c3948fc49ebf01b47988e449e931e14270437786ee0dfc5f68b6f0736096411e44e180da138400883b7054906b67c181ac9cef2a145558adf15da3ff457a44e185a201b4722855d0ad212d42b38f491cee3cc40ee83cd06763f1427083db1ebe2a1456f8aed19922bd27afc3510e3e287450c8cc914191bde03b86f69e933914393806d1e63159c7c441df83be287276bcae7150a))))) (q (q (q (ReplayFast.packedGroup 6 0x151c1ea82fd164a162430b85fd033606bc202871f162910165118a190fda286a1eacd6f1bde398a146c20703820a040368761051a3f8c77f9068851b35bc6f78801051a16f47318c0900150a366b78547022220046f78589038a0f5418081ff040a002c2db85a7164a1cfc02e83bd0c2e191432183cf0e560a340228fed016221d406887450e8e3e3407983a50eda21dc7d143d59ade37bc2c488971fb237bc44d86170c8a1cac43f886f1f6e2362103c1c105020f542028b310a82150c0df811705fa08dc393844d1cde10cc1038827889a39bc21980711d6910160e08fb503930f540368281104e072441981c900da0a04226853f066a376478a8405097e0ce609d8338839301b414081c10c860724800844d0a7e0c2478a82030e8a0ce409d8b8087ab0a040368ceb0ec20f545988e6287ab070439383d490e72f7c43948339bde3f621eac3d500da0a0462e853f06050f563b081c1038b18f459241c187aa0a040e281c0904f37b429f902c87ab1d847c441c5839211340e241c98a8e0bf433841c59e223e220e0c1c10f161d6c7e841c19cbe40f4724818f038a0a040368617039216246b7854710023f4441381cd0c9a0f543b08b791c4e0bf437987010382002c23085b71f2e3dbc4bb89b915ca29b456e890506960d341a488330fd907060e08262904f3f4414081c91ade151c08881c50cae209c3b04fd1838a2c920e4c2811c92071403681c89cbf07145928761050201b40e28e49039235bc2a381111cbe19427dfcf8d0ed9084e36987c50425397e5928827865201741e48efc839341a40ff88270601071614086170bfa39240e286410c7e07247c4875b0ec21e2c194832b1a1641a4800854705fa066c0d785891f7e0dda0e4c2811cbe07242de85a90ef63f7c7e841c98a8241a465181ff00f207220e2c2811c9217f481e8f891f021d8419490690b4e16942d581c50e6541a62a08543089a044402e5067946e0d24534503d85023924036903d0a821dec3ad8f88a07b40f4088844d00ba07fc18083291f1139261408fe31ade37bc724506586521d8267dcc350d6633ea82dc1ff03353e8e7d18ae0a0a31c8c438487790ee23e27d1cadb20623e8a4e1cae1140a2a1c5568a3f14e2270c4f2503b95b61e3c5704ec994fe2b8c7648ac29ddf3bbc51c503194ce0d2451a502d84160c22792ca3314ca0d247924fd180163f4468382510e19071600581c51fa1151608b85ab0a893f467e8800aa02328ec536834912092fc66f68073080f19ac81286dc8503101c17c8bf105023ed639f875a92e301e44b84c3f95be2b545768a0314de28f435a8c3e9f4b155c50e4bf1964a0be620382f917e21cfc7ab4dd3947227a46a18a2697e30be420386430bfa32145fb805900b62fc4198876090ef21dc6258fb51f4a308460c8dd31f362a9a6e9cc4b10ee374c81681b507ca27ca17cc4070c8618f482d8ff105f2157439587290f0d403e52b8adf15da280c5108a3d17ea06d435a842f05622e72803c71f143a28644f389c7140e06d435a82bd06a62e74217478783ba13848288f190e3e1e1c50684e514290c4e38f8a5685f33fc41e784070c86191431e905b0c2e0be4189900720c612fa189c31309b6141428781dd09c21e1c5648adf150a2bb47648aaa8f0f3c6438f8a0d143a28647648a1489c30d4457a43138e56008425484bf013a40442a185890f0e1e2c0ee85f30b4a061427087a10f1e2b7c5428a031556288451e831313c51e865408aa7143a277c27687a089c3138455647878e521e1a6a6c9e718b2281a3c3c0212022150c2c4809d008a1e1c2e2815702c2353417080f49a9b40c46a68ac915be2a14555881715e935368188f190e3e13845068a19142a205e2728c8a8f0f008480885430b12027425487d7207617cc0c18185015a002480786af0f0e2b7c5428a0315562bd45108a3d17ea278c1f282b106f11e1e78c84e10eda23e438f8a0d1be62862270cae1140a2a1c5118a3f13ca0c4e0da8037056202ec276881685f33fc41e784070c86191431e85fd20b6185c0d682f909c20c4c3c38af48627353438f8313143a28644f38a0b1a66281a831d00b1eb2328c82fc0770551401e321900689c31cac20342f98e521cac82f85170a1e266417c84e0a0c3279c5058cbb140d417e01084bf2022150c39584a9008a1cfc3a3905f09c217140ab816101ea266417cc71f05f1417e010903b0be604d40c380a7040e398a62ed02500423172631cc631411417656687231431416e3938406a0632a045628aa7143a13943d0502d94fe3e444f74fdb8e3e13827bfca571a9b1c7c5044189874a0ea4170818884bb3dfc12e48759a9a29d47ed8a8885f30be45374407880e21d280ac5671bc9268675889a0a00b1fcc6a14ffd8e2e29727e9ccbb205a214a65dc1b5197539fe18990311411268638b89f092b335243a6487590ea25648098f890eb61d84802830b0f16185c80a8a5515ca2b7457986bf1cfe2b1c4d083cf1eb22dbc07c8ffd14d926865798ae515ba1afc5418a55077a185c8008a9709e226843208bef140229b4827874d11f2312c6aa8f018e6228ea4d0cadd0d7e2a0c52a830b0c2e2bac24a89a11552151c2a080f90b121cc461a8f01147539fe579878b0fa2413c7e98ca3200201dc73f501590ea25648098f890eb61d84185878b1bca) (ReplayFast.packedGroup 6 0x38fa0ffca8d092a29ca036c27b003e02c422c806d0c8640042a4813300ba3fc4194873f1b0501b61ec85fd04f6007c058845900da315c594856d0ac20ca46c187df120a0ed41ff84030bb616041bd83c1185207fa1dad00107a212bc72283b50b021524243811700190dee29e848683ff0dec08b81ff00dd1be62f183a887b318f42fe827b003e02c422c863f20020f441da85490266045c02e8c570652360c37f86f307b21be262bc27b1ee523b64f881b514550a06828898c84f70a04393827a850302c4476827b0162157462b85671df201b432183c70502176c7a44c5784f618f447680b08bb7391429ec53d1c31158e5378adf15ce222451e43d983f636421ebc033005e136213dcf310161071e3928a0a803f071c393801e840f1c9450a41c78162116400f827b17d2081c03685390ac60f641eb864f038d158e00f82070162116413d8be90a7201b42fe8645038e321229cc1dd091e0e6a0e3c0130f1614e42b085630b4e176c73781ad00ba101c2c081c697d318f432483d884f7007c394801f0e4e02c42ae856704f52ea6116867096872b845028ae914e228fc52c8f91166e32ea103c2070e52007a59dcfab15d92a3e3c08aec840f007c393820693432a84211c723142109e630b86450c8621d4211827920521c94471ce79143109e643a8279111e2f4443c8b351152238c73190390e4a38cc5394423954e2a2454f8a7513e6297c62b849504de108c4554877969a0f9475f427995b63e6c6434207816209e42b382070bef32bc5078721142d123e3e58be8840f02c413c856112e2159c103801f0b12185c3218b430bee3e343b688f917a23e64392902884f3081c00f80b108b209e4247897110ee0f5c5a18efe90ef123c058827b9df209ec1df8279040e185c4ba89a11f421c6c43b8acc84f702c429d806d04f52686058853915fe19bc1018280891f09e4058855d151d09e6103801f016214e422c864304f225d4335848f1dfe0f42247c0b10a7601b41e38ef904f738641404279816215747f841c784f21cac1d481c7045a098a103c0b1003e18f422c864911da0f620a8ca4313de29f45148cbb14b5007e0588f650ac209ec2dc801f0f162cea00fc01f04f616e40588f65040e05442b08f450b12152c77e83c11bca2b1c54b8aeb15062bcc62b8ba91f7d09ee0a880b11eca15842b68b29040e1164036827b1342123a59dcbe919d5123e3c58653091e2b1c57587b314da0a0c59d448f8f162bdc7ea85bd0b7e003413b848f16772dbc1d48d0d07492bde3ca8fd693431e2c05885610e072fb42acccfd091f40d43d887ad14d509ee7a28efd02a202c47b285611e8a007c10385890a960ef41e08af704f62b1c54b8aa915ba2bac71d8a8284f71c5c54a8a9314e62a34544877d152105460588f650ac209ec0a88bef19d505467a28efd003e09ec03680b10a763d9459482070e063c3c4d0823f042a15847a285890a96185c1e08bef167624cc4bb89b9158e2a5c5798add150629b417f84f1178e23f4456848f0ab205442e84b3b9eca2fbc32082070782007c03680b10a762ca43818f0f134215847a285890c2e2cec17f88f90e2e2e5c4f88a73151a297427c8eb0967709ec7a28fae93430ca459d470384f602c47b2856116523d1400f82070a76116403687030f1633ac5b782870752209c6cf427b81623d942b08b29040e16f42df87b71fbe0034369827a8e073bf457b85890c2e0f043208bef1c32397c46f870313423ff27b2cf451ee5259627c8a84803f081c00980b10a721164590801f204a39bc00685bf1e8a3d9476c8057045a161c20389650eb93d961018b291ee53d1610380b10ace0f1c7b54207816214ec22c806d1d220a020ffc1ff061102c61038fb501613bfe77f8a8e9e1f16dc2dd800c9dff0f047e24e6f8b4e16ac0064e639fee29a2058c0b11fe20f1c5924e4f8602093c1d249059e2a241402e48dd91ba2bd456587ab14e12c5626f84e3139d19fe3b686bf0cfd081e05883b700222c5410385471002393a72fcb63179e0bfc5438aad15c23ffc5d84c0b9456302c4e8415b82b6293217fc2ff0ed9396e6eb8af31c932bac3ce8a6c9baf3d947a24ceb99d62bcc536879f158d33ae67587990f2e298a675cacb0f6229c2611ca97155230261f284df190d2f7e3b083c31e1d2c5605883b70a8e04441038bdf162a0f0c77e4b1581620edc2a38111162a081a5efc3c5162b3c3c3b0499d8ee219fc61a8eee920b07ec6eb489b94760d24536482788ee121438642078162081c7b5467f94d22f5c51b4207878e3dca0e0c8010042409400640b185020704103878b0eb602c4598854120d21134737872703ba209c4ce8fe3194637640ff80790cfd209e1408203089a39bc03681ad104e0c8c67540b183821c9c05843d5942a1c8c55f41c9943a1c9454a40b185020704103878b0eb607246b78547022220046f7858900da398c1ea81ad03ba169c2d2800b040a0c0478a8b250c2e191432183cf0e5601143a287470162026407987a11ce21e3c2fbcfff1cb50f560e082070f161d6c0e2428d8f222b0c3ed8c191581081e0e08281040e0a341ea85410a863f8c8348ca305fa0ca411b80790bee2c921eac1c11f6a0f5243fc72315ad160e2c1876c90ef2a8453d8ad718463b3455f48339d9a2d321eac1c10e4e0a0414682071ade)) (q (ReplayFast.packedGroup 6 0x1440588c1909221bac11083df07c6090c0cf8841105e21f40de842103ea199a182cbed0fa23efc398904a848f076c7c48193143e2fb43e88ae515ba26e4499855f1f1a226c30b865914021c9454b85671b8e373426184db0a2a3e145548da913c23efc3f68c870a8638dc47c81b1036617145e8814308d9064e0ed8ae504c629542af8aeb15ba040414d8f8d0c2e29b41a1874d11f223dc47d88ff1896208c02887f30162306450f89b912ee24cc30b8ff3061a350c1788a01048e064c0f88647037a2a0c418849107c63bca168cb290ec1076e080855f1f1a098c7c4889b05a20c5c18288f7118637942b384c32016105c38c8a1b0cc619d416886470abe3e2418b8bed0fa2098c08086171bca159c44d84bd0e323e643b0839303b6162420281af09ae2452182cbed113621347df833b0b12076c5bd8755060924765718ac31aa61b920edc89b123a1d84197893b03b6181a49dc915187a150a48ecb29034e181a18bc2d10c8e157c7c4889b123a23e418b491d9896379438c85671eae077c25e85010fbd14f6625903e862f157c7c682630e323e0c50442d18abe3e341318f891136185c32c82d10cea2dec2b6831711ee230c6f284c32016105c38c866314350c5e7df8589060b3794261812f0a850b4616888f9172e37946e384db0a2a1cf4165c7190596279a168cc231f7e162480a8761065e0cb46f28ea50a7904062af8f8d04c63e2430b830515ba2bac52a82d115ca28ec1a981cd0c8e10bc54188f911ee23ec6278c4b10460144058860f19e212441ef83e3037629544dc89771266287c37f8a6d17da1f4456384950dd608840cf88411086201c3f087fd02020c5c7e746ff9fe631940a4809116250ed63b08d830ac21f7a182c55f1f1a098c7c4889b0c2e0c1432386ff0cea2dec2b683b517da1f4438c8a09143a281c50a893b14191bfe7c4855f04c60c143238f8d1136185c80a875b076a1f446f28719097a282450e8a19140e3e6426d83530a0e2424160c2c1138d0ed657e83b511f22e5c39e8de509b612f21daccd307690c1632c8d2b1bca1c646e38a09143a286450384db1bb9098e7c4826316f60cac2b681110abe1a4c35486750c2e30a43238305060e0c0c12c836d123a38dc00543059b063e3437f8aeb15062b945bf8923158e125437288d311a2230c5b186650ede07bc1824b7f8fbe2dfc80846ff9f1a1c645f78a1b11ee1bfc2a34bef97de3efa614cf8904c62dec19581110abe1a4c7c686a90cea185c32c8c2915ba2b94183830303de0cec3328b5118af231c47d4c299b0630a447785878b0e1f7a614cde50e32160450c89e7140e16240da840497df16242a1455f9f12305c34e826317de18fc320889b0c2e157c6118add14aa29b450f8ae5158e413c1a187250d7e1dbc54b88ff0ace12f428387f313522782611cd2d1bca1c642b384bd1412282c63e84db1cee1d322afc69d0c0e157c3ad8d83046e2ca260bc69d0ac212da236c4cd016e26fa063c0c7005d03de07b846d11aa312c6104b4b8d6a2d2a5f8c7f91b412fa62c08ef91ba92e2e50682b514512cc650782b51455294626d84df05f22a5a16ac09f13750b2e16582d5138d226e2fc801e91131dc43b68eef0d6a40c2426cf8d0edd1cfe1918f2c8dff105c46186628bf723e46258ed70e3e077a2edc89b15e5160677c854287772a141f28aaa854b1b443864263803e3e241318607054a157c1dd82e71652369c195805d085a37bc5f842e7846e0b9c2ed8da68abf190437983ed928619b2152c2a50eb50a4e1948b2884c7379c37f8f8d1f12007c30b86070bf62b7413186470346069c5418b290eb63e043b0832b00ba157c4518b310bb216242d28c2284c717ec5728add1f12007c30386ff0b02185c32c894304c63e045948237034a360c75387df07da228a131ca011286287c2b0875b0ec21f441958329052629b46f1805d03521c0424f81951476117c212826306da0dac00545fb9f12007c30386ff0e7e068c0d38b290eb63e043b0832b00ba157c7238b310bb237922afc55f085217842fd473f9f12007c30386ff0cb21cfc0d28b291f02161e6f08de487db250c0d482371d4e0fb42c3836106be003237fcde71f123a245f78ceb0c7e190430b86ff15ba2b945008a8314da287c35f8de30e0228ec3988f85155221343b64701836a305c6aa46ff8c82007c7c4860712863a2444481a5032a2ca43ad87610dfe1bcc380832b00ba117c212826305f6150c0b185c509aa12f46f2490596c62e2c7d48b511965098e1848263022e002a444c6411f12007c39fc607035208dc80a87608b0f06a411b894306010eee21a83bb0cd6120c203455f8a861504088842900b9113e08c8b311c320c0c2a48ef907fe04fc22785868a7b3be472b43ed87da01ca257c3231a06416a08dc943023606a2247c0091b29121e7e38ce687ff157c7af430586760c121bdc4330d9a19aa17cc55d097909ee39e871314060b544f1427993ee2b0c6aa8a30823708dc18240b195ba3084572406d801a045c2a4401f84f617dc1bd872701620ffc2b0827b00da0be41e0801f06f615b41db85490e5211645f4848f0022046c03b854b077a14e42038f9906ee3e3413c8725151a164c54443ff84f63fc21ecc7450e7e3baa1e8ccbf1af50ed65288a59149e29044448a2480db01b4393837b84f6) (ReplayFast.packedGroup 6 0x27da80aca9115122a6c4e88a2b1c8e29cc4f888ed07ca21f27a4c6b50c463d226ccc51f1b31401628e9004a0231c7c4e3500585c61d3a7ffcfe30572271a7fecb49178608c43884ff7a0023fd681281970ce12eb65468a8914ba2a6c50789d1068626a46a48bac9a831f5c28e8d40982b0ae460a440b866a102c1dc847b07e93fb61ed848908151a46388870f0d221b7a7f1c2af0566273258dc7211465071622e84550e21040608081c5163632742b3874b097e150c25e812f003e2c648314b1b82021c9c58d4fdf8e4a2a427eec72314c93f5e50587b314292c6e08081c50bee2c6c3e4856118561d6c5bd8fd18262150a58dc1c5020217dc3948f610c7a0e6c32286430c2e072461783770d6a3f4452389eb1486292c52083e5092a09bc58d88d10dd53f4643a8fb51fa23f4e508872515113f4664583e50b2633241a18a629f6b3ed45394fb7985615845b78b3d0a813ed63928a0c9f5735244d44cb78e4632da49bd04915bd0716080872703891e1e49b8e7c838b04043948101164a190c44d81c51fe23e8c39587868dff0cf437f488d95da1ad457a408b95a21ad456b407b811607f403d888c9f533e343588ae89f4715747c2c50f09793d960058fdc97932f243064c939926184a7a4cc4b169a2a226cbc0091b2d3c3e45f82bd1ccb02ec732487d999602ec15e887d11250eae3e986490c96011417081850a3a03d42f8809502be0eaa76cc4df09da27425eac3e517a93ac61f284e5190d07160e281009c8f3fd4522435786ae2b5a381ca930d7e2a6a368cacd0e362b7a32bca57150a280c5378e491479194e349875a820304043c580b11f12371436886571d621c0c329465782021e2c7c48dc50cae18fc77e4657816204043c58f891b8a1b4432b889b1b061a747238c249b8b159c61646d18da2191c77e46d19f1204043c580b10da23ac438186509ae31a9c2b5875a8da3190477e410182023de408080b10da235c47588ac715d63d2476c8647150612540e68dc514da2b7457286b114aa26e449986171eca3c3c5548b03169a0f9445b88bd1896208c3f888ad11aa0ff437284910442218433a85d70a96150c3b080f906163f3a76cc10114021b447a480b11b8a29b46b88a5515ca2bac30b872f15ba28ec6cf8b371f2135c67a4889b020229543688aeb15ba02c47c28dc514da287c1868d71140234cc7aa4d718d26181c6b881a316523b642168ed69f0b04047bc4f8390b63fca7b2ca6d1ebf0cf47aac72f14753d260808f8e9e5b23044684e798d5206943034afd88fe10e2080c6d11ede3cb457e81010cb127f656c8a69146e32ec4fe41018a86226c0808de4960b08dc1984afd81623cb47c486d11cf23ac47b78f0f160a371430b86470e5e2bf2597caa5165e27727a2cac302ea277257ecafd1e83410439e4f2da02a3e22787c72d01613bfe2b381c09de71aac3b04eeb85a6271a73ccf890da239e432986931136181c4a18671085a405476bcda70a8608dc75fc13100b939e67b7889b1cf23792758c5610f7230b2080c10109793a9e7478a2a9d370ffc74d85409d4b08ac5904e799ae23be42c084c30a8210b436c4d71834e35c2737c15502be03d272fc2830745395e30888bd100a2ec26cfcd9f15b939261f28fd2889f0dcc227806e8da31b4444d80b11f121a746128c271c8f2ca471fc2370c0d37b6476829d14553776365868b1f8e19b46d0c1970c0d252e219894a86f71a3c1bd4d9f997628ea6cbc00b001a21c26cac011087136462b08c2c8da336447b588311df90dd6397807700f21b441ba87889b2302c43db8f6a9a1b27e45328cbb14650dc61b88cdb00e107062a182a90985032621a81c0805f03240174d03966a014435c860f04861b9a67ec147171d216642c842099cf402c2614cbf91f2313c046485990b22112436c86d16a132ce58c856d164e1d7a61ec4bf097a36a47ac44f789fa13dc5464c29980e12ac23c866a9847285427e89c6859b282416689ca84af095c0cc81ca9833145425e41e3846e08cc0f14bef815637e25bfca67058e286213bc69b00f609dc774867108fe1b724a5c94b0769294615a829e92771c6c555491599421d6a457c259060521f642b82a29063159c5ff89550eb62ee465081311ea920be0f786668b0f003445742f99e2a0be22afc17b0551135e0098f4083430684100823c88db0b740c283ac83b710b46f640b183b602c47c744058d8e0fac30643b59df206fa18bc0091b2d0c16250845e85f30c0c180811104060172131c02b00521842123c50d05f1076e0588f6e837b0c9c3b141938f9a1d8a080c4c30a2a36a2058cde71f1202c43c58bed19d6305c6eb8e4881633e2444d855f04c602c4349860702022b745758a550d6a064c32381a3034e2a0c76c8b29085a369c3ad8f8700ba1f7c53681310e9a150c47c85890b4a2f445548a511761064e3498a010326287c4a187250ce22a5c21685671f0d064e52a8aeb14da1d341a188ff200a287a080c89b1f1202c4349860704c604040d181a71db22ca46d3842d00ba04ec59484c31bc9040644d8f8901621a4c303855f0cb2040434989430ce210b480a8f8682031a4c1da82371652161c3ad40b184c6157c7c486170a4e3e34080829b03b62b745758a5515ca064c1c08bed0fa22b1c12381cd0c8e2a0c24a830511f223dc47d8c4b1186))) (q (q (ReplayFast.packedGroup 6 0x1dd2497c5f70e6a418c15347758bee1cd41538a91141e1dd47a488f9125e1ad454d8e2d19e524be52e8775151a24bc8354f498e6a0a9c2fb8a910eea3d2435a906ba0c62a6a7a4cc4f0e6a0a9c2fb8a910eea1b845078a5d151a418c54d8f4914e6190c835862513e241cc26d8f7d05c61cac01f8a2b055e2e4477681af01663cdc13a907780ea0632839c59317a2313c3d9899b1236132c1f583e90e562e9c515492f8b2624ba838c9f1058628ac4768b90a0d717dc39a82a720c6297454d8c4b189e2a44507899b12361cac51584050c1a0fa45d350639c5a3fc2435c6e710d60e3a716c7b51b07360c6b8cd711e211dd654a8f911fe105c60b885d0870723e446a88a90baa1dd41c186ea974f0d2415780c0925f3b7445ac72b14551b5e3588495132a188c45a467384d21b9a2dfc02b004e00a471642938eb60a4c3ae444f974e01b61b9806c86e30dc408c892e80db045c81680750b7e113c21a806c86e31b5c1048371086a19ca827c7710eda0cec3578cda9fbf1464321874e927724ec5504fc98a3a0252329c5f70ca63e9e7b08ff08ca7194c5044ed3856e2e42329ca0b00f616a45118343143216242fb8ff10ac21f2460b86530eb630ac7698a1d143619d45bd8777026223dc4618bb7082e151a769ca23190625546c242a7854e09467698a1e83d307b40f4825103950a9e1538ff11ec217da153ced314323b4c504872b054d312647c8bd118d50a9e7698a111da601ec7d38fc90e4e0f441cd8589144628545058d85143a281c5ea84dd188228344e38c49054d3f464ec8a331f9730ec6228c148e3b1c745104fc99fe23e442fb46578cae2aaa7d3ca0f1da72eb47e546538ac21f243294d9985be193c3a74caf95ae1a4c5744bad9fbe3f247698bad0b5216247f88caf0f9215843ad875f04760cc409b813b1f4e1c946cc42e58e9e1cac1724d9994ba2a2454d8a9506861ad43bb88f911fe313c62587f31b7a27c46cc8c9514e536666cc872b1fa1387628c8e1ca0832ab43c78aa69fff010474c4ff790f61d3a65ecc45160d1c3e3878cbd0e112eb67ef8bad1fe232be7b08cae9fc30b8428f8e6c995b00240068fe0975b3f246568ed30e4a2eb2624c51f007e193c24085c502c2055c13a4895801200340058894975b162452e8a95179a1c9c54d834320ae2eb447c88ff0fe61cac6244fe180162392656c72519593f168358aac9f531a2c7e34fa79f2232ba656c71f153232b47c8c7c70c7a41027b3c6450e9d3d4622b84aa9e3b34942ea4ef78d5e3c72769c07b1f952ef62508bbc90c31d947d340818ace218200bc081002d2c5e3d68b169d17058c7454ec98c7e3b4a6dec79d1b79187630e8b4c9d4718947c84bf98dc23ea25c1cf5717f1248e3e8892317062dba060c29f018202fc7b34e3b8c863f124cec76513391e1e157878697ab13945ea4bd389e238ea1f5c3eb17a5340e30c8d0287570eac6a0470185861c02727c35f1c9d21867f08c64802f005c43044478c6a111a745c0751ea135863cd8d6086eb1edc1ba4e538976418a480c791120131b62a68c6c97df14445f74dab89be2ec21b8c6d706e136462728ef687a30bac1e84d6787023ffa632c567097913be39a84ee986301e47514c2f876e394a5b3c23b1d150cd63fe87e3161e0cd43f04b2985ba2d9a4fec6930c05102e2ca816d0ba10cd635c81b7836e183a13bc6b7161d07260dd860e8343164c676407b9fe20684394807a83431f246c8407b9fe227f403d81010bee1a4c3008ff70c0501ee83987271fe227f46bc904f073604042fb86930c06068403d81c9128619b4357872b054d06866bc839b204e06845d687251b0906866bc872b175a334c47c90711fa501ee03d86930c02180c1e581a716523b5a03dc2e30a3e1cac01f8cf91af2102c2b5856d16521d643aa8277034230a403d8415066a19c24fec7290e5627f2616c3430e9a359c7f9440b8a3e1504603840a96872b845a18625140927f6813904f0e4e30b43c58ff10f961f241bb8f8d18620f4466988f911fe313c3f98c2f039227f462488751d92297c5168a11197631943fd8dab13e53b2626e820693fb30b43c5904f0e4e3fc43e583771f1a334c47f87f311f20f4461881c9189227f46f6c725142127f6616878b1fe21f2c3e48c310e4e413c1bb83d1039217dc6f68f8d19a623dc461882311f2313c2a1854101f2026420b82f306161d8433a8b7b176e04b44fe82751d9131266278a5d141e28ac6248f4918ca1fec5398dab81662f02618c729204e413c616878b1fe21f2c3e4907303921c9c5d68ded20ee3e9c47b88ff0fe630c46d550778686071a618c8c310461c9450d85430a8203e420b82f318622eda83ac725138d41ce3938376a0e32f443929061942a271c50380bb18d540de81b8a349fa32a2452e89d1182a28aa6f6c72b1fe22ca461687550f961e2c8278727020217dc7e8837703923e34153d02707a2334c47c88ff189e1fcc1538c490e4a4182624ca5d141e31246f64fd1834e180a7dbc56118561d6c11d8fb71fa20cc2616cff1185a3fc4080856b0ada17dc5bd8be0a0df08cc836c71119de129a827cff10f8e0404827506b94be1e7c54f505b8e4a3f5e7eb8a1c973336bc5cc8b06a09f17dc820cd710d3a2f8267accf5151140fe81f862b0c4627fa81fca810c4a27ba81eca311976) (ReplayFast.packedGroup 6 0xfe453e863515b516e669883a88b2b1454707444fa0661602044c089142d0f4e5858b01143d0ce63238f228203408c6d889c6802f005c3938101079a3e3c00b8101079a3dba080c101002e1c9c798833886e30b74638433998322e3a06bc1750572035a080c72702023e220adc339060504062dc8100822b05ac69241018e4e404a044ca3302b62762036c6030e16093c0cb40178e4e113c03685950202005c1b883d30112159c7bc4089811215042a1842d0216045402e8e2f0efa228a1e9c727089e3e3a1b8c59500da040400b8727089e0f4c7bc406d889e165400b8727076a0dc42de877b00da123a5daca85176a2aaa5e4ca43149a18745234783832e19b2227c713089e1c9c3c18f88889f165400b83b506e216f43bd844e971f37542a147838b2a040400b85671b8a150c044854107a610b40858b190ef235da3bdc5670d3641921e9c5671dfe02241e983cf1dae27f22d4c7bb1a6916563938f89002e159c3bd8f570eb61d7c58c81310276151c6ec8e608b2304ec17d44ad8e32283200bc5a9002e1e2c6e28fba87f318843138a808383189c5a640178e4e16a400b90a71f11005e0e087271ef207042d487270ace37143db8543095a29b43968a8315ba2bac3118ae50d622b1c24a89b912ee2c0c55490ab07ca265433e867b179222f462587f1115a23541fc8007003a0ef413480171cc217542c88da90b2a034c66c41c18382159c7dd477d834a180a0e0c7270f061cb47dd87270b52070408090af207a0ef438c9035141a284450d8a1d0efa28625a0cf410e322c3217dcb7b00ba1d8411b8602838316a40e085430a82044408b82fd16820bec3b08b7b1edd2d061808f11084a16ba17ec2fd16821d82256c7bb1b8907065c787271f1201e425685a90a82328c03a85430e4e39840e0812f012e3dbc5f88b7b00e2181c30081a30cb140f626184bd20161494055903c8b5316a45c7c7270f0742947c445a98e4e3e242d485b98ef63d5a2d4c7270f0616a43938f6b0b721dec355c75b0ebe1aac6fd45b98f762e3a2d4c7270f061c9c2dc85a90ef63dac0a38559215f3dbc5728aeb15a619dc85550ad9c4e1d7a855ca8315522b945638aeb0dae2b72637c11518dd42a631a8a7a8c5f18bc56950a78f723712852c7b710612fc65bd876117e233ca64bc179192d428e0b9838aa143427c04a494b9c3e114a36ac2c3138916f62de86d51295427e0c58135027212fa84eca0d0e4629ea84dc0a70981426680584be9733295c5378ac9147a278c5108b991555425e38f8a0a970f06d4315898d1cfa2e1c42950958e462852849ca67139a297c52d89ed1e1e289a32bc65715bd42460018c64a11f159c3af80031cf6130a787c3e51d8e06d47874fb78f923eda255c45509554236627829e9bdf2cf46f7508b94de0d2451e4c6b98d60c22844ca1713b32a845198b0713b1421e5568a23147e2c1c4f24c0b98162a22842ca63146239f450a50838d66315e3318c570edd42065448a8d14ba2f64515507f94ea29e454086db14fd41f63e581469afb35f45654b5b8c9e0b8c5ad4d718fa6192c8024293807e0b8c7ce407b9db6194c2d2829300f5194e76d87351ae2194a7ffc7d70a3236646a08ffe970b189461b478795c22bbc5388a3f1446281418f826f036a1e1a029cadf15ea2bb451e8053140622344298625170935c66b885f6a0f7289c3ce8a389ae33b6c7f885611ae141e60da86b51739418e4c6831704ce003440889910e02225a5d6c87b1445194e5d686529f930b840c28fc89ae31f246b8875ea07b1514300845100b930ae3118c208a8b181411c860085273fc43e4856118560a4c0a3832b1e22115c59e85ef0bd2151428e8186a01b292c81e8a62915f22bc183405395be28845378a0300a628f27e9c45504f31c443838255051507a656089f70c5609e20d5c1ab03d13e9e0d78b9c9f231c7c50344538826104422984aa936726cc4e34e2d9c5a29a27a2ca5d053e283a792c349173931be2a48c6f0a853b6e39482a69c5b2b0c7a28d530ba930868068c209c330abc15b89e69a131c8c5034cc7989e331a679c76108be3c4214fc2af053d32ce5198a370cee28e2656c37d06012fc62148f1097b732cc14943c5878a18025cecb9d0edd0a9e15385f6965726343bac72519590a9e7d382a68e3b2b345688ad713f2189479245cb8c863422173c607003e180a153c2a71fa5001e3118006854f1dd41538c1085a3152c1c4838d0616172c5ed8760854f17dc39a82a705ce0b447f843cb90f22fc440542d18d5e3e4471683cb15de3e3434982d0879738b47c886af0bea1ac435a8bf9195e0b46168866b0cda4004101820b16550b9e3ba871d038d0b463498e2d0c8627f430083cb05ce3c44168471d8eea1c741034c6b9c32083a38ec735054e17dc831871d11f217dc76d8cf3144631ac830c72b140d3b6e46e8f910735384638f8aec925f12544974c6b8b263b6a497c46f0dd51c765e887750bee1c74370892f19e6285451184dd0b2631ac76284cb016628341ed864320c2189470889e6a0c31b8462590610e563532830cbd1142a164c7628a0d0c86137426583db18d602cc708ce110e564182708c2e3007e147c13a8e11082606341e58077095541ce1f4860ca0d706bc7a4c0751e6d3cee79d80da8e3b1dd42fb8cf3143a3e4438e4cf38e4a)) (q (ReplayFast.packedGroup 6 0x346625e875b0ebe116c5b74d038b3a322a67ec89b1f45337e0b080f499bb18f43f44cb39d422d32656c50f1bf131fe0f982f098432bd42c68aba94df29bc4f14bed94c628c44eb8c15149529be5378bed14792ff668f8af497f332fc5ec4bed95ea3eb465f8bd697b7278c5018ac914de28f455d8a85155605d441f8037017638025d3c54d18fd2e5619d8301168b35ec1e89016967f29043c98a56965f28bc1a48a6096472aac3c98a5e8b4f2bd4446876c8937169c24d85e8961315c48564ae797ae0d2484688f893873c4418148f194a629344788a4e91432284518496599a6405c3b748a1940e272451389a91449220650a8a6314620d2414f48599a9236ba41fc0bb09d2008a3c6c517213509b65e88e5c843b1a7464740a58636193c162838f043a09b414c8aef014a2a6c2898ff70f8e386a1f1c3df07c62c420b8c55302e11a163ae875b0652330a319ca59148e28945258a091a32272a316c1610b81171602e8b7b19b9072e16e803f039607aa2e0c5c1002e17122f0c17f19bd158e5758add16462b92058c017016111e623c84850be1135e32184af8a263b3a200c7291385095623d860100f20954200870688f718046778711080310045fe42a7856e06d459f8c5882532bbc53887b30b920a9c57987df1f5e360c3a88bdb02510a9e2e484c7054e159c6dc8f9487af28fc52c8a23098e0c3419e872507ae2a6c3c58c9c87af288c84389e5189e21a442843118e3e284a160cead124e094609d8b7a848f3a9426b41299ed604a47a241f781c21362094c0050252159c2a08dc50a8607dc07d8c07082e005c26d8c651b92328c6ec844d1ca641a423d8f870cea1cfc19d8da91f2e420c56184e7154a136405880e1082504a60948715159d04a609480051b8a159c2a1854103ee2bec2b385410e2a03ec2a1824704a23ddc73485031b9a372422683bf1ca62b3409780971f0e01741eb890904720cec257425181f6159c2a08dd918ca1c547bb8507171d091e61a88f9172e1c54734873c83ef005c3ef82471bb2319428885011e4e07dc54089df15de29ac51c8ad1154e18cc62d88df163a02320fbcdd918ca144479384db082e005c316873d11c2230c0fb8a3f146e32cc7d841f79bb2319426d85111e4e1cf446f8b1d0a02105c00b81f715d2419c12842478ace005c28682471b92328c2268e53025e01dc03c8f1105fa32b2128cdd918ca144459741f783ee237c5b188e1118604a4359876f1d2a0d2453241f78e2a2c2439e4129802e3e2a002c017000a1e340948af315d61e6c3ce8ac714da248c1884129802e00143c6878b1bae2fb4188808195ee3f52002c00504a20b0451d8b95002e2bcc575858915ca30d447c8bd115e2248c563808109b604a40fb8aeb0ac32a0c264c62315b904a626d84b1002e2bcc61a88fd115a23ec02888f917a21acc4dc89330a4e04a424a8a8303ef140c28a81f7155102062b3801718ca37240408f591f0204bc5bd412982521732160caf904a2001416084c912463dca264c0fb1f110b061608de488432fe457042c19f1209442648719161a281c25885890a4e3e347df88f911f623f45cb8051115a10845068dc709b61454160873c884337c450d890b142a13e424a8c6702531b942ea81290841132600b88b2884319ec33e88a084a300147b78af104a20c4607d8efc84a32b9400b8af30b1228ec1c08527158e2bac3598ad3186a23dc4618b451d2a23ec02888f9189619dc57d8add19f61a143728d0311e23a8c10b819f091a0ec442c41f79876278207dc7d10ac233f2002c589002e02c407d81f715ca2bcc51d8af115d62b744ce88f917a2312c7518a010842188c54183110b4a169c6f08aa9152e00144f0851b007e3a642f08d8304a1108600b858915e6267447c8c4b189e2b9456e8a6d0bb628ec4dc893318420c442d28aa9080a0fa45d38a1e8623005c3ef8f57172907de07d8589002e07dc5778aed133a23e462580170e2e1c6454a84210fbe3d5a0fbc0fb002e02c40fb8af515ce28f45378adf0ac60d2415d862111f230844848c4f09b63dcc77684c9155616945648ecf12c907de0fb86210c6a29f41888de11bf90c4600b87df1eae37f20fbc58903ee169438b871906223e344ce88f911f6313c62580511be2108448d8a5d14562a445448349057641cc20280c0884316946f081de8623005c5708aad15362fe44db8de1150d07de00b87df1eae379207dc589002e149c57d8f6f126625dc4dc8ae515e628ec57585db14da2b4c56e86b10cee26746108ee119f6420c47b88fb037609b423483b11046230c0288b450dca10f42108881107e1fac02681f701f60c4466a47a994ae294c3d48a409e8b1c545684f41801a3d9244bc00d0012002c44b4f3190463fca791c6a10e153bfe7a28a2a9ca30ef425944f789ee274427989d69c1f403456041c98d7207226d8c7c5205d35de8398b38965306d40eb41cb965206560ca81ca99d328e415a8a1c99b339446744c7186360e2260cc26d0cfa1b9a5f8c11116f5133e0158027099e256a135c67d04d61b9a585c6350c6e27ba317c62d15d62b443198a808c5b18b43178a828c5b18b48544b09857629924f4cb49034e01724ecc2bb16111246248892e8b7b2b043138a78802f005c03d85bc914727147e589e88b7b005c5ca80171bc907fe0ff8a9487f3) (q (ReplayFast.packedGroup 6 0x169c56f4b4384160c1a1b3c36906ce0022595c3cd067113be2778aa913c213b454149a59dca3cd20a9c1530bd526464f286b313b913de27b8f7a86c30d84004417d95e62aa43ba8ab880e71f440be8d9b074d01c63598aea80df01bc03980710011146e225866a86e3061428d8370832b192c28b872b008606540f5498d8b3a2aea490c7d116de0e9a472ca2b151629145448c1318a2015246cc50d1b15233e2888de8914f01545a9889081f7355459b80fa912f3be467348958ae21d7a126c76d049a1dc2441c2dd171121be27385d090c7191c5df485d8b3a3022342c68516f615dc195875e906716747cf48118eca1efc7fb45d78d2616be3ad860108b22f822c3c723156113ee0558dfa89032a845328fd11499104e5a18aee86fb116c25e433380f20df218bca8b152a28ac67a86b50ee90afe25e84bf08b61b62149c56700f50a3e45388a5104a2d8c6f542818e422742133ca4314ea273c5398481145108d60ba84fb0bad03ee15f8d4480671ac45c2402d8d2636ca00ac235051d003658c876080171eb45e540098b5e0a4c006800b0012104c00a87291e7e00cc40887271e8e1e6c3ce878f0d6a161c13388cf005a36bc44a8623169a22f440287f510ba03ec03d402d8016003400483170666002c004800d08260054408862500661c9c7a3878f119e1e6c2c3879d04ce248444b898d0e523cfc016829b1aaa06d41588fc9117e39944414033931a00cc2c382810f92400a140c00b0012003414083338e562362140c3330502099c18b82c30e4e3d1c140826706920c5c0058009001a104c00a90791021167e0da8b9c86671c9c7a380330b0e1ca479f800b001200342098015052600b461c872b1322204441986b50b3e220c67c82e3200a22547ce86451a060ccc848885c8b3f1c9c7a3828104ce0d243948f3f198e2c1a0a7c10302d20d042cf80b91e62053a16ccc990c250a0639388630066161c3eb87291e7e002c004800d082600541498f47050235043a78883055a0b7c16c83171322263405d88111e1e06d444a82a110a6215459a88050e4a2ecc44888e51be2365a3bac8910b3a352a140c7290066161c3eb800b00120034016872b1f921dd444a864305011dd64088f470066161c3948f3f001600240068413002a0a4c3ba8d0310ba423c67e8fd88eeb20443948f3f001600240068413002a0a4c3ba48638e4e3d1c419c7291e7e002c00680090066161c2878519112a104c00a829310221dd603d8d03134906fe2b3877b037d00ce3ba889500160024006898d20a226342e48413001600340048033005a190c22985131ec51dd63948f3f001600240068413002a204431187271e8e1ad441944138e52003400580090826218c44a8649005a00cc2898411079a0a02209c72b13223cfc005800d001200cc0168863112a21c43ba82670b0e2394209851f110624d470044138016003400488e5006600b4431889510e2161c324877504ce1cac4c882930826122403d8727134a3d1c2a6879f16c22612431c7750e5600340058009005a2cac39488631106145c5c3886f1ae20b8c8504b878e523cfc40883e50e5626443ba82670e4e3d1c1a48b8690c71ca479f87271e8e2cac3ba82670e562644149800d0016002405d8e9f119e1f1c41889a50b3a22447e58bd110c623e474489850b0d1dd63ba898c96e3192c5b847758eea2de480148718a3221c2149c5af0e5616bc62982931c031c9c7a34c539c02220c6298f410012002c00685af0e523cfc0168fe11f922254272858685270024005800d09b616bc59587291e7e314c7a08033005a2634149858709ca22543248411079a4142149c5af1c423804441898d05c60024005800d1656314c7a082930fa6418c38f88cf1c5315c44aa4e219c02220c6298f410b5e2cac14984db001a002c004802d187203d40798e9f026a233c0c587cd0ae235c44aa90629c03314c7a080090016003426d85af0e523cfc019802d09da13a444a88710b0d314e62988950b5e00340058009005a1cac3938729132220447a38f3f07ca1394276858711063f24133879d06923322629c00d001600242d78b2b09ae0a025bec59d18a521c63248e208e0b02ac0c080ee891f3ab42b8823b124d0a4e26d800b001a0024019802d0c2e2044149848f0c36189c3108e008527204430b84db001600340048033005a30e438280150c32188c3128d97112a21bc20883cd11ca0a4c44184e30e523cfa382c7291c52225426d800b001a0024019802d0c2e39745be881110e2187c437872b1222104c25285871e7e1c1427488829cbb38a444a84db0016003400480330c2e00b420984a50b0e104461c83cd0e4e01ec47285c309ba136479f4e299022003400580090c5621bc3948f3f09ca13b42c38d71110538067a08d97112a104420983cd094a239427985869bfb35046d44df98d3a30925b4c50d16d137c66f0885c9baf2d940d04dc780ae080c7744dc58d2e38a22d7c5af091d29be32787058a2e00fc67c82e3214201dc03a8e990e0a385c0cac19503d917a655588dd14dd0f662888b6a87571ca43958d41030a0eac7e4807707b112062718fca830f3a6403b84810bd217c409c81869b5f1f5c28c8d9897532d9c09f860708b20edc5d4805c9af7268c00b89c09aa3164c2c58a3f002e28ba6a4cd5111f9347e35a86231965) (ReplayFast.packedGroup 6 0xb8c2e587290afb06343da857d01662b9c54d43779fe20de418b8bcd151a28ac52e807b15162744672858b1e5231ec7e58a9b0a960ddc5224317952a2a4403d82df0f96260439387290b962a347be8a9b15121e6c18b4379941e3fc45158a7311ca274415989d114e628ac03d8a8b1522022c393872915362a242ce83e51db23b041bc8c410d3a391c4798a5c91cb3fc4322807b15162a4404582e30e522a243938a9b0e0623943a7878b0f8e1b343118a9491cb19143948a8900f62a2c5488ff107ca1c9c54d859d01162a4c26d87410a3a132c4198bd10c4623e454a90810d3a0a2423d408b81163fc243accbf0edd1e0e515872919ea01ec472469991da28ac15e8a2b13a22a246058c45107d07fe3458d468117022c0ff85f707831a4c5ac875b027e017411b8ba9190907fe3da87c715362a5466b81ff0d2617da0ffc07b0d32185c0ff87c9011617dc4fe860110ea0f04617893900f211fc3c146998f922a343e38a950d3212340ff87cb14ba1ed454d878b0116246c4cd85f70c8627f430083c1127229141a1874d11f21ca43958c4f18962a245488a2b1dfe35dc307493990ea01ec78884371b4e11fc14783ec8d3317dc34c8a0e90eb19c47fa89431e220a3c6d3469983fe1f2454687cb14ba1f1c54a87b515361e2c045807b15222a2c2be876d11f223ec47e88ff1896014445687f30c1e1bac0d7826504de27c45ad89d11352307c522854b0b8b3c446d341ff8f8e29cc54a87b515361e2c03d8a9115161ad431186cd19c9022e03d8a9115163fc42e28a730e4e1ca454d8a8901161e2c3e387c9152a21d4681408b83fe1c9c54d807b15161ca4544859d0e5617147f8869900b61d6c59e875d1986022c338830b2052291472381ef1116208c17841ff8e4e2a6c2e28ff100f62a2c54889f103fe17dc49ac6990eb6160e59e8459005907fe539862b0f161f1c3e587c90afa2a540ff8a5d04de1ad42c148b598e61db22e2cff100b601642fb86430b8916d62da80088d9b2d346268e588b2317d432d86cd116a18041e7871f15ea207c2b38dc90b22369a45ac8b50c02180c1e783c7034e068c02e806f015212fc2bd8e1a916b17d432d86cc903f18043018ff5128630bc23f866c8d9b1c7c6578af489571b343678008866701dc1994453966e31621fac66d08fe19c21ebc16300110dae1b58e3486cb02ac09f84be84933c443e385791d09007637085c914e20e6c00e412998ba113417d8dd8814b193c511867f06ca2a6c394872b0a263fdc3e387cb175a029401f90a100ee12ac4a584bc814b0d9454d85130c9e288c7fb87cb14e21f1c577878b0e5628fc3948aad0cfe2b2c4f280a502520f5a052cacb02ea2ab405d84e9055e25fc49c8abd1a5220fc63d888b11262f442a9884910ae1fcc4548249068e029478e418d8a3e00fc3278f9d04ea00440c6807707ea114a33fc7c90a323fda2bec7c90f6a2a342c68a9a86ef1ed4786428f8e52022e03d857d020e1d643da878b0116152c694867f1efa0ddc390872514ba2a34545828f13a11c867be89c7142a284c505828f82ea0a3c2e8467f80f615f408387b51a521f1c3c5808b0a9619fc5078a1d142a284c5058a111446137439087539b0a3962390c8f911fa2f4445684cd1c6617440598bc1141919fe395807b0afa041c3da87c70f16022c2a587250cfd12ae2558e988cff0b8c6948a5d15162a545158a8915362a4415788b516fa2b9c327803f0a3e06bc05980f520ee3cda27ac6b51cb1041e0838207020e022c394872b09ea3a3c0e38ded0e4a271c49a85cf8e4e288a27ac10700f615f404587210ea61ca4325872b19f221d439381c709ea28d451f8b1b145a40ac3cf85d717a223e433f44f586ca13d4298c98511f22f443928b871431041e03d854b01161c843a987290c961cac0e682eb141e29745468a8b1456041c67c872720522a6c5e888f91309041e54482af151a266c4ab8f7d13a233d461d81751882222c4498bd11fee209440788571152148406b80db181e0d1c12485cf07ee027c01e87f7103e201c08384630a611d4e5b687530e563a3a5b6c7530e42022c2a58b6d19f21ca41038725143228747eb8a0d17a628425b6c7290ea61c84045854b1efa081c83a8ded20b61c9463d8a0a916b29cc5458a8d151221d47258c7917611d4e45a8721011629745e68a910ea60d243b9c72715351d4e5468a0f0e4e1ca43958a9b151228ac5738bd519ea33e4539472180f61cd43908a8d151616342c58ca915351c863938720846b1ecc11a47218e420d9211ac49504691c8603d84f50b1a081a045c07b0ea6022c27ac7251425022e3a9820700f615f43a987cb11e611741938f2b06c6022c2c6836481171d4c390807b0a9615f43e588f308ba0c9c795833b06c60d7416f857f02720eb41448c1109ea23e41b28cb7011513d627a8bd10e4a3a9c61d8a23143a36147658a110f361dcc28588fd141a22b46b147218ea641d43a9807b0afa1f2c479845d064e3cac19d836305be15fc09c83ad0512304467c872910ea34a45c488f91812304c4478b3516da1c840458caf132a2bba045c77701162d647c64b6d950e2db45404c13899636447cd8b6d150d30265568b6d154d2e265e88725170f28346d58a108e7f15a403d430386061cfc099805c970b143c4d284bf16d62d86054806e8b4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c70780b30ae21c144aa8bb9184a2d147ca872318fa1dda0e3c7c7106201ea027c1ab0c96192429487c705021c9c20081c704922d14103878304ce013c47c8c4f17da13940a8404f8f8e2ffc3bb86310d5e013c4aa42678e221dca103cbff0ae224546f441c78d4a26841338e89193634240e38a7313a227c47878a90838f071c298820684cf26841338b1520290a060d586490c9614a426d880d0a423a24133c28104ce296a140c4811a122684140905d1e1e424c45189ea901b136c294850f04921204684848118c61c8c38142498f8e09245ff4783968a291c54f89d31f8a284452f8a2d10b22f5a3b9c9e71422281c50485b3138d1a965098725151519fe03b80750dbd153650a8a091366282a0d5c1ab0a9a2ee43e3867f0ebe32841978e850d1a14a4393872b0e522d1406a8831097e144c28785170802266431888f9189e02242d741ab8a9a1f1c33f875f19421a94294872b01aa12fc28984c30e92145c0218e67002606aa04dc09b00dd1c864508a3e8e231c8c2404703942228546978a0b1f96271a044c0890e4628445058c15138d19fe2a686a5198a0352318c7270e5234a439587770c621afc5338dbf158226145594631946e29a45618985156917de1a98fea8a9b1f1c3ad854d0af203522a6c7c70eb61d7409f805d16de3c44119854d0b9f15c406a45cb95461674559457f9c0a2ac22a6c7c70e121abc3958727168a1ca4294906d0a9a15fc69485130e9e0ab45d6877711f223fc62787f30b9629bc04488a10e46271c505808d1421172e82e85af165a279c39189f88b5f281c3918a328a9b1f1c4188eda8a531a7431e87c70b5d0a2e23d828b0c050dde38a8723143e0ddc1a4906086ef18c433b8c370e4623445b18e3c860711745b38302832715c40c9430f867e0d041878f3c85db09bc0ba86b1006621ac46988db11861fcc33282ed1bbd03561bb87250e2e035450f44e38d622b7208ac5d1022a173226ec7d10ec5035606a85f6851f35246dd40d58e523fc414783770e4a284426e89c709c614a44f3867f142a1a6406a83c10f161f2c3da8a0b144609bc0ba85cb0fe601ec6ef894714260d0c185854d0e4228222e5c8b10ba2153403d8a1281ab1c9c1bb87250cfe285434c85cf1436137429480411422271c271828f14461e6c36d85cb11f223f44438bd1115a132c1ed807b142615346368d630ba212247da80d51ca2103a34cca111a5e164c00b8a228cff1c9c33f45cf86ee1c9450884dd138e138c14786e10b9d19fe7f887c90d0a0ddc3928a11144619fc1bb8725142213744e384e30a52279c7f887c90d0a282451185b320c1173e32188e28b6702ec15e8c3b188a34fa294c3770e4a284426e89c709c63fc414786e10c8a16cc39585d7140e173c3428a090e4e288c6c383530a5219fe2c4859d1f6e284a2e7c3770e4a284426e89c70b661cac50380bb1fe219142eb8a1b051e28542e785cb98921b6a2d9c3770e4a284426e89c709c63fc414786e10f161f2c3e487b51416285451181750b2601ec6c28a13174e1db226ecff1051e1b841bb87250b66279c32285b5142a172c3da84dd1445172e32285b519f2175c3938f988b6b1f2480244dd86ee1c94508807b1426167414786e11b0a28641718ff10b9213743cd8775191602cc7da818d0f9633e22d9c3770e4a16cc83043c1926a0f022d9c3770e4a173c14783770e4a28442d98fb50c721b8450c807b1b0a217450945b386ee1c9432187271446073414783770e4a286431283770e4a01ec5098a1905360a3c3708d850b3a353459a88fb0eda3b743cd8a0b1a8228522bec80d0a5d14a65aa8c3a8a17058c2e043798f3a1d32147c3770e4a28742fb8ff106ee1c9438b8a1f0c7a1f1c34e875b0eba0a3c5b784590c010a3e34e87c70eba1d6c31e83791d120ca4788828f1fa50de634e87c70c7a33045f0428b84aa08c414543779bca022a18bc67d03e2199216accc3124d0a9e13782a6830f163461a416b8eba1d7c3548cc2820f16cc2da408b952e022c549807b1522041c0c38a95062e0ddc54689f10c4a1c9c394872b153634a4476879b0fd9036616480db01b205ac16a43779fe2248c2fb4317952e061c54a810713e22a440458a9314ba0c5c5158ea3117e215c1bb8772862f1cac54b4187830e0c5a1bbc9f1145623b476943179fe20c5c3958379020e2a444768a2b0e522a244f8807b1516022c2fb8a0f0c7a1a741588ff70e4e1fa44798c0b1c8e0dda1bcca5d0e522a2418b810700f62a2c548808b145617dc507863d1fee1c9c838834906ef314454d87030b3a1dda18bc72901162a4c03d8a8b09b62a2408389f115220c5c539862b07ca20cc3b94317820e01ec5458a910a32147c2858a8d0e56274434c89f0820f041c2fb4235846a05d429485d483c331cc61a41078e56041a0c3c7c71fe1041e3228ff106f20c5c34e87c7020e0a2416f8e6d130211ea083c3791fe20c5c3e38cf90e521a74515864500f62a2c52e81070a3212947ef871103c2061a083c9d115121f1c5468f7d0b163ca47e58a9b148a041c612431786f2283c7f88a2b00f62a2c54a831714ba172c5e6837705c61ca42be8cf886ef3fc45078379152a0c5c52e85cb06ee1ca47be45cb94560abc32287c90cfe1a1480283490f3a1e0a1bbcff106f20c5c52e8a0f145601ec5458bcd06ee) (ReplayFast.packedGroup 6 0x1a4c05485918e6a3e22054c6930d162a3c34985910d2e38bc05480d5002e3be405585691d72145c2838a8315e22bcc56e8ac71a3e2aa2054c0a901a91dce5fa87a48e1f1ad43878ac881531a5c77c80170d261a2c2c88f891b721ca40548af515922b7c446870f95562a147668c948153412434b80a91df236e400b86930d1616440ee86750e961c3c1a8474b94b2290c5258d1f148d1c3e35a8db90e1e23ec028871f20323a74506470f8eda10bc2c48db70e5603822c8c0af0e21043e087806e87ff068c80f40af8d2e0ffc057800f170a01ea057c0af0d2e1a5436c8cad00f502be34b83ff1c5e150c2c485a50e5601ec5f78cad1c5e04d434b83ff1cea02a400b86950d261a2c0578db90a1e33f425485f30f161f5c2ab8b45188640845a288f90e3e313c3d245578b22288a054c6971c5e0444388807b1df2155c5f78cad170a02a473d8b428aaf155c71781110d2e1c3a388c6931f111c3e77c85471c6e19a418483071ed2058c5c084d50b81155e71781110d2e160406a44fb8b1a3efa094c57b16f5000e06a8a1d0f02000c55b81291136155a094ca1d1c22145c0018ab70ad2005c3c0870f012a159c58c8128800728743958a39000629ac15787810a2e1e0c3888ac510222bbc3948aa70b3a13ec3a589ff0b6a384227dc5170f1606b42b88b09097e225427d875a8e231e0c50e872b1472000c53585170e1e2a0456d87731b221c423b9cbd111f2261457787731fed1e0e3c1872715dd1e362b8875a8f07000c5358781143a1cac51c85170e1e1d943c1878b073606b42b88b090f1a19146f480ab0eb62c64355478d8c2e2b6c4ff86550e022e0c571478394d628e43b28a1d055e1ca4553859d0e9627fc3228556800728740018e108ad302ac2b484be87571ca417083aa80071c9c57782e10f02287428b870f15022b6c3e587291a6a000c3a78aa715c62adc30b83e5106613943918ac512462b423c0c5170e1e2a0456d8783207e1e045768c65156e1e3439387cb0e5234d45778aa715c612f41f288330ae21394562478d8a2e1e045768c65156e28743958a390f0627fc158870f008a1e3441887c7015621643a7865516f61b5430380e30eb921663c587c90f6a2b14577858d0e9520c63c189ff143a1cac51c870f15022b6c4188853166a3b1c7cd8710906329ac51c89ff05622b6c0da8b9110f52036185800c875706147e48cdf07551f1e71c885e8f07287428b84bd12d2155c32285451e7218023b9c7b51c2114266ec85091cce19aa3a5caef15b628e477788890e3b314459647118e522a9a387ca1d01aa135c2ab46d78dae0ca45938cc50eb51b5e3af857b1949182628b80950ace3724055800c8a532b046bf8aca8707192c16f89110faa0a24289819500f21c3a1bbc1730ba909d604a8b24831714a44e48a07058a289a0aaca0b0692288a070ca311aa228b2008c0110a923fa47a54011802201dc63740ad875a0e940aa8d30812b01ec02780170962159c04a8c9d0f161f2c3e480e118ca398426d85170a26402c20b82750ec219d405686a917d216240c58ae915de2b2c5f38a870dae2b820c5cf8d1f7e23dc47e88c3115a198c71640ad8ace02540708e61201609d43b0845118ca145c0278da9031602b213ac0e118ca145c04a8e61193a1d2c3e5804f0eae038c3048567201636a40568cc1031738dc6ca40e382762c12070c095193a394c3a08dc8812b159c02780170e2241f43e4809514d629a45388a6301c2297c36d88f91896038c63285131cc5038e2b3907d012a282c7ac811101c503862b3907d012a282c2828e8d1956038405580e38ee63f7204ac567012a286c0718517097a372405587730e462b3a071c7110f92025456180170f16013c07084db0a0a144c1c14095812a013c7d2856701c6145c25e8dc901561dca071c7110e8203862b38c3c812b1c443a08094815b02b473d8ef2812b1f1c38887c90f16159c83e804f002e12f46e48f590222046408b8da903161dcc1bb80950e56038439482751bb215042c48fbf11f2312c3918fb281c31c8c38e40959b92159c25e8f591b52038407187110f92045c83e811103161cac394809486ef1acc0278a1706ee279c39487831f311f1e2b3801714461f1c25e8f5902221dcc43f47c7802e1c443e48acb0962136c28b851317ce2794543817515c2005c38887c9159612543c585670dae265433a8677117a1d8456b88ad1e220ca42ea83cf0b122fa21c1cae315d22a9456c8a7f1aa63e342c986231be60e0a3c1c2750e5603423b9c3cf16f63c4a388c29300f642443af85171e2237bc84747058baa31e461d420f860e22bc10746d59e1a33143548e868d4b1f2434246318d6a3c922c3ca0b13ce288c6c285758692167a298d03b15bd0b3e16789cd0daa271a167c2cf05920b144f642cf94160b3c4f345299ace3f8c50545218b1a33b2140c41d1e15013e395804e838f0f9472b404f884614a4394804f038e26843938f950b3a0a02240c9f50b3a2812211cb7901a910067878a1084cf12c406a42498aea2dba0d5cba10759013e39481ab0c9214a484e80d5049206ac3258529009e27e45268aa1146629947248acc809f108c294905d1a121f1c29481ab0c96192402281c7009e035428b824904ce0f94763872313cd0a062c38a1284cf2cd447d88bf10ae22f440283e51d8a)) (q (ReplayFast.packedGroup 6 0xfb450989cb1442184450f89c7140e282c70c89e70b3e13f46c28c7d0c6628521f6c9cb1442184450f8a07141638644f380170162288c2cf8d8518fa1abc3468f6f07da27f24e5c6111ee113f6505879913ce13f44c288f9172e214e6b58fb88c2303544f38a07143206d402089c7141638644e68a170c3e272c3938729144621fc50880bb17f20a8c50a8853166a184430783db10e236124e5ca0713ce28644e589c6939b28644e384d71397283478787291421167e3b2887f1416281c3cc859f1431161e5058765143a1e742c349c995aa1e3c5684587941628645038e190b0d26ce6278b2c93031c7c20042778d7209da4b6c5710d55252e38d8c9e8803281c50689c70802279a49ec04f164924e6567899515a1210e61b874b98e639621abcacd06ae29ec56b874b157d20f641e884291e31f4c287874e91af0d3446b4883803e3e8a152c49d0f8a0a9243ac70919de1b7a3dfc51701a91ef622a84a68e9732cc5504107820e1e22363c5cd0ba2111449e46338f9a38a22d1ca09031a1c6452a45a18d8e2d7a2bac5a1069a1dc228fc1850fb2220a189c5a31719063606a872b031909b67a88bbe831b293c0c689eb144a09b45298a090e4e29642088a410a3e272c63184d714863c3c189451f831a318c28b851f09ae1d2c52544118d6a1e742ba426d84da282218cc5170fd106360c683138e52291a0c6c72b031a282417189cb05be29045278a2504da294c3938a59168a1e7435a887484db013c189418d8e56318c52784d7148618cc3c58729148e06343de87d50fa629645a28bd5149506366318729148e18cc3c584d71486293c3958a2514a6063452587bf0fae0c6452c89cb0d6a259413688f8831b318c26b872b144a1c9c2638a53149e29642088a41031a2fe44e5463398c6135c521872b144a1914527874f0e521c9c26d850f0a2e291c52c8a4b1396010c1f28bf90c6629040d7841116e2294a3f2cc791b211ea628789111fc21d2e02283aa8b6b1f242b8850f1a31147e28f804f0c7a295c3f485171fdd147e8138a53149e1c9c26b8729082329643cd8a430b92291c3a584e514ae340c0868a48831b1044393818c882310443938a5888230c6417187651302145c813418d948229643f28319149625b45248a4f009e24e447c8bd108221ca45238d911486135c0c64411949e290452c87e512da292418c8a4b009e24e447c8c4b14a61ad452688f117660f6c0d7872906320b8c5278bc9007e147c3278411129601e479b4319948225b45248a4f1ae2294c3938a590fca1ad418c8a570e561f242da89650e5233e432288f918962f2218cc75101aa35c43d48a5714a61c9c52c83190d6a135c3948a43148e188c366496d949e01ec4b68f7f1333145c2b482e3012a18242b38c651b92426458c80e30662007c11989fd03da00fc6ec498194ae1f747b3831892db145c00b810d1222295c52983190c8a135c3948d410e9515d616185749273163445a418d948a172439482e30e4e291c0c68ebd14b124d6393905914a9173e3dc85cf0eb524c609d8b18925f159c7c387df0eb51af635e834b0edd1f961c08b3f1daa1e740278a52869f00043f2880b069e31fa19acde90ae202ac5b58b7b134a1df4053426384c60cd2248c7b30921119e272846692371ecc49742d18f660b4248ac7b319b120464088bda81130bac04448898eca2222382c4e90e0918c63ce8630851f1e7c14748f3802e317207dc62901f522363cf8b74801713e400540d789d2035a29cc5ab1d350b062b882c0839318640e44119802e14e2040c735010104366bc809480df04340374113822601ba053c0a700dd034608c806e812f025c037408f811e01ba007c00f01a120ce6398c1c8e23155c388470f815615cc5f14697979e332a34acab715761e3c55e45a795762b242c58aaa8aaf000c06a425d9842169a001c72906a212bc32286971c5e1a4c345825d0006145c05582e30e4e3ccc3a787dd1d961c7c57a870f15bd09761a884af0c8a02a434b8e2f0d2a1a4c345825d111a15cc2878831097e0afc395872702762d0c0d688e51066155a12ec72b04b923b643d8a8491b71c7c55d425d84ba136c1a884af01521a4c345872703ba236c5628aaf158229e454f8d031595236e345869301520d44257872703ba239412e84db11b62adc55e8ab314ee347c54e48db8e3e28745118a19141a340c508425d86a212bc05486930d160974765872703ba1c7c472425d8d161a4c054825d06a212bc32287270bd21f743a78bad10673c6446d888911f22f44419901109da21ea472caed15ea2b7c55d8a8513c62aac471c4ed1a0512be32284ae91b7167418848b58eda415c7fd43518e560d42451c00313bd0d4606a84d70d161a547178787111a1c9c05486930cea0d42446c7d70ae6143c0c18df486a32fcc0ee835115da2bd456f8abb111a2a144518ac886a307745f983510e3e28745098d85141a2854451c58d116a30723c3c6930e4e1a2c3c388a10e3e21fa3c3c1ad00a61e1c451893114ce282c4f68a270562167a451cf911c321c7c2c38a189143422c57a487f82aa281a43dc71f141921ae055851701dd217e50188599556278c7878a84906740dc81584cd176202ec4e748318ae62e12408c96d139a27b415e8a268f8f16743d2ca2d0692297a3c1c6b518b11e064468ade8153) (ReplayFast.packedGroup 6 0x268c08680950ace1a5c02489830c12145c4cc8f110eae372453481db014d0126282899f056226e402389a301aa025434b87c9134e04344c98d7b17f21cac4c7404781aa0ac44dc804f136a017c030804900c6011c02589af1206270404186190c4626ac26b8996810714144cf84e100be01840248063008e012c4d78083010a1172282c2b10e5226e2270c2b113721e4c02f80610092018c023804b135e0ac44dc8505137a013c4da84e11326240c4e0879b134e01fc4c38daf132e188c35a810d134621742da899a92070ac439389b88a0b0ac44dc8505134e1e4454d4505856226e403f89870a0a264c54e89b50c960b7c47880d484bf1a745b781928397097c0e548a58a060f344b443358a220cd2181c28905ba385a0a3c327028e0c0c3ae483580de0172418c5111e6602ac4d247fb8c822eea3cec71f137901fe03f89b905631c644c5407f80be01840248063008e012c4d782b1137a013c4da86250e4e270435a872b131e262c0da883500fd1e4e394899e88bb1ad422e42b18e3e262a03fc05f00c201240318047009626bc041807f05622ca2282c793153513863ce8a9a895f09140cf4413a03629ca1e5c0a901622efa148c28300b906fe08889cc8007000c06a401d8c02180c1e781a3034e20c402e4003800600743e484e0803b000c287801d175a1d3c3228f94814b068c0d38b8480070354526841315de06fc565801d15c21ca455680a515ae191400184af0c0618045118a870346069c1de83c7079e3fdc311805d12061e2c5b08879097e22ac5498cc515a102963948ae101aa29342098aef037e00740e685f50c320a440528f21150e0f2c5498c651bb215042a3909912ea04445a38a5d01a10f2e55683e515de2b2c24a84e514e225fc4e08abd1a5214146c88c8702da05d444786b90d6e0f2a34bc6d7193906fe06a851714461cac0df450595962af46948d9118f2293a0dfcae113ca28fc26d8acb096214142898be7150e1a5c4528865158a29c41cd81750e3e1fec57a8a59009e104c5278589037e34a2568cacb157a2ff462a4ac59c461c7c57a804f1e42104a34bc3e50d2d2aee5e186a1208916c62d88008956b02c455c436792ee24cc58842a58f861e241b382a5093a0a1c1cc8ee50bdd2ac6365866c955f190474b4aa188fa30bc3034a9d8f1e2a6e39389c0952f1f4469a458580b6015c2c24a939526005c2704a9581a20c1a549c56701a92a460b880b704c50be61af9025085a0be24efc9df05cd2a3e40085c10a812a363498b590bae368c3ad8ba90c8e2fda545c0d51f123dbc288857116d52a262ae811714e716ac2a14a6f9cb210bc52bca110e62281a524c0a7098128160098648848f159c3b04119802e04645028247012a3f0a502c017003a06347b0872b1277401c80747dd846e04ec02e424785ce1cac00b824712761f742b38dc91397038c3b0493b85ce3fd439582470e5210b400b8c9d13963be425f893b0db216024e5c1a71fb6014a123c5050e8232741738ff5048e145c21680170bd224ec4e589df8346069c02e810f0b0124ee1738ff50866005c4b881971d6920de0878b611eb23982404c6cf0cda07f47ae47878eda1e1c3b7457f927615fc2ce871b15751f1e4ef8a6b1472305455347878f8e2cba31cc19700f230ba135c62511f223ec62580511eb609ac404401d803a290c7ca401d949a29243958a3f14462814158872915962a1c55684e515de104c31c849514ae2b840da83e50e462b5c3c3801d0c0e0b9c1de8d291b8100765028a7104de18e40ce894303a619b441b86af11aa0072534c4bf097a02ac52ecb1917bd295e20980d51e4213821cdc8dd009e0e6a527cacb15de0e6c5e54a4d809e1382524ca2307822bbc0278e1a8e97121c36e43c18dc2104c7c98ad70782138236fc50f1b8a20c44d243c18f922e0c1e046918e3e403a324c66d0ce211fc21b4519949230fa241cd070db911763a586ea84f3424403d422980b6117413c40eb81aa293428c86490fa61d3c25280eb0982039c5f240eb8fa619243948a4d0a321d3c2528727077e0f24241887101ce03ac6568f330be208a403c80750b8d08a67a18479086e1a4436f86f1045219c2241ce1f00f2120c7a14a4d8fa6192428c82e48e3b1d9414d8a0b14322844509887f13ce1e4c38e805494931c7c2c34a4389ae0352209c4131f291aae2b887c90b6a3e1485686aa88271cac1338a9b1486143c27087c914463fdc32286a50b6a104a521c26709c22b2c54d8aef084202545708a43140a02943948a87155a34a4522c6231d61290e570809515962bbc21086250e522ab46948a431d622a1a521cf9309ae2b5a520c0b9016e2c4251acfab111910867c68420944b228c55b8ac5154e287451c8cbd107d27c628b909f014e03ba210c72708422bba4f6c0ab098927ae51c8a3718d228d24e8ca31159635f421749cd939a22bc2a1854708fa00224e6c11716651fd627687f493971c7c1f648b98e32282a381c8b909e918ce3988b008b3f13ac3ca8c8a89fb0f942768d2280d3016c353806887db0fb44e58a2113ce184450f8a190c52282c50380d51ede13f4511859f18b222fc59a885711ce32ec50486d50f161ee46118fb88b3f288450f86af0b3e30343db869d0daa3c5c5048c230e5a1c0a2cfc71117061edc33689431b46311c4fe44fd81aa))) (q (q (ReplayFast.packedGroup 6 0xc1c04d80ef20da1d0c0628cd10022033a062c7290e56031418c90a081df1a447cc409980961ca432984bb096a076c1e3889b00260b9c0d38045034a08c402d8021012a1c9c39580992036034407789f105c203ca077c11920da1f542f4871f0c21012e00981db05ce069411881a70042025439486530e4e000c395804b11363d641e3809701a212fc0c687410a2e11ec49d4013804202540ed87290ca61c9c001872b1df2004c173804b11363d641e783c700ba1b640878111021612fc0d1818d0e821d2428b893b04aa0a2c1bf8d1a8027076c01087290ca63be404a80131eb20f3c1e385ff057e01743a087490a2e043c08880ef19462a3a077c1610e4e000c0c683530e561ca403c86f70422346c0cd85e9031606bc38f8c831739004e0ed80210e52194c77c80950e4e000c39584c3097a1d043a287490a2e18145c78da90b1225c42a38e370012114421c816302ae1f740098c6b074e2d145cc82ff031639fc47f871f0fe61532025cc030c010086394865303b602a40778ef900422a3c21680c905ce08a4022805d0e4e000c3958943035219b409c818d009616042278ed7013204b4255886b1275012e00186af008a25d42e0862d02ae013c435804b0802286209cc3b50222142c81640ef83b61ca432980a905ce0584393872b034e08c411581a5046e19b43388b21048e1abc6af8a95000606341a980ef18ea1a4462140ef8cae04e438f80ef056e282a0edcb250e52194c02780950ace1a5c3a08c651bb223cc2a3869b057d058639380030e521cac6df8161147a013c51c86b505b606341498653021a09e40ed8cd311fe1fcc0c6810d07a2076c0278a070e4226646e942938e4e000c3958161147a013c51c829320f61e6c51889230b5d0a4e3958729145a1c9c0018a2f0b3a0b6c6df8161147a013c51c86b5204223e45e88c4b052628c43e4835114520f94311861d1b5627ac5198b8314550d46521872b0b5d0a4e39585af0e5628bc3948a2d02c228f402787270006167416d902111f22f446df8d91148628a20dfc32b052606fa16dc72b02c228f43938003009e28e416d878b20f61e6c1938a31112a035216dc72b02c228f4503804f14721ca45168dbf0e4e000c06a87231466135c3528a291462038440b425b8ef601720cac38312220b7c14486cf0a260652114c9df034e068c316853f00ba2d8404d417b8e521924336815d0956104c3be853880ef1cac03b84aa82c31cac7c840eb9ae23f8407540ef80062d1409c8f9101de21ea09cc71f13cd03be824862b036a1fbc5ce83e5164501ae3e9863d05ca01dc394872701de11e42e3806a81df178c09c82291ffa0172035c7d30c7a0b9403b874f009e11e42f880090dde096c300860301de16140358bf681df1c9c00188ed01a60ab439486af1dca08dc5ca80ef140628f456f83bb196903be156871f0e3a0b6a03bc51d008a1f4c394804f0e4e1abc03b867f02f60d94156874701de17c42f686ef02ba24f40ff8601128630bc338415d8aba194a0a8c71f155503be399851d008a0eac0bd80030b1216ac0b1816102ba03bc0ad8b45031a1ddc47c8c4f189639cc0a883cb06a2207a1e5d05d0c3a34321b2c17b0fa6147407a874f0dea05842f842b19dca38c20edca31144e1ecc3d58a39009e28f2084c179019603c203dc5ad0b6100ae31a8c1c805314443dc848f0ae23ab425e83651c4e0cc2012c96b128a009438c8976804b0094394895a804b00a4012872712fd00a64bb81db00f6186c4b3862712a618844b9802512fe1edc76440279b1a069c662402580f600944af8029004e00ac2ce84d3111e2cd45cf896f021225dc31086270c3625cc4a989670d16044e64780d4821300944af802700561674269888f166a0ac4217897280f700944af8029004e00ac03d8977021238ac26941098b3a1c9c001407b8e2e255c2df84eb12a6042426d81131d9d0096012897700f6258c27385bf004a25dc03d896309ce005c4bf802b004e164c268871512ce00a44478b35173e25bc3138953079603520edc71312f501ee012897700f625ec0ed83fb12a613ac2df43fb804a25dc38b89571bc204220edc6210c3625cc60b896680f700943898976804b005c4bf8029004a00ac03d81db0a1e3e8c2ae83bd085e25cc35a845d127e126c30988bd0fe209e44bd871b12ce362c4a984ed07f509e603d850f0f9209e224dc6190c46259c6c5895288bb044c014872b1a8225144a4894f055e18c2217c04f12f61c7c4a243c18fa601ec2ae8cad0a1e129470e849b026a3ffc70941db80f6005c4bf811312c6164c0ed888f17a22cd447c82b112e60f0449f84e9085e1cac4a4442f805200ac68789448783145c39589490fd22f644a742b1805200ac30a41db802e25fc4b18593004e00ac26941138226076c4a24113822625dc30b8029005618f432189730562258c439842e8563044c4bb864312a618f44b986450c2e00a4013802b0e4e0f0435a8613117a2014158895719fa257c2ce84d2885f254c2728d368563131c26f84ce83b71c8c4b341138e322512084c71512cd021634c8a148107185c3008afa80ff082c1018113021210ac02e40638f9e34d406a40618c9a3a5a025c18d009623e4627871f0ee5017e4c68aaa809710bc070876c8093162c2748d0e808f262c3ce82b1137201fc4c380d5008e) (ReplayFast.packedGroup 6 0x443eb850f02c2000c394872b09ae155c02283ab006e29f45518ab30b96276c05d84ed112216cc3ba8bd1031a1abc47c904f0dbd00de26b874f0c2e00440b0872700061ca40da804b00ee2a9c53a89d30d6a0af401b860f02c21c9c00188bf166a20ec42b88fb03aa075c03e876f033a09940c6833b0c0e0e941e78f1480ef16747818a77156e275466586b51925012e26b81cd02c21c9c00187290e56012c35a87a0809706d476f40218b6a143c00881610e4e000c394872b004227fc50189f3012a27d44fd84810e3613d44fc88f909ae2f4402289ef09fa0eac4e240218a1e1f5c3a785b50c8a2c9200fc6b51675004639380030e52194c008878b00961a5c00f850f004206b403b80951b320b7c044874e812b27fc3c78a02811300443c587290ca6012c34b8727003e00840d6815d1cea143c7d18cfd11061d1c2848dd908b61ab436e90990476393a03bc04b003e00843948653039a025403b8cfd0ca901de025801f004200443c587290ca61a5c3938531039a025481f815d035a02242878cad02c2000c395874f1bfa0ab45b9894d0b12155c3d080770f1e1ad45fa83bb0fdd0256394865300221e2c00f815d00961a5c46c8b248113143c7d18d41030a33f432a84030be5007e008878b0e52194c02586970e4e000c0ee839b032a0254044851705c20c647f08569008a0dec3478809003e002425e81791cde364c77c409594061e444fb40898e52194c0088727000602243c889d7012a29e426b83d4812b05843948a9f1e1e2b02044c72700221e2c394865300961a5c0b08adf15563eb44f181b501122a1431584fd111e2cd45da408980221e2c394865300961a5c143404b80221ca432981610e4e000c04a804b02ba07741cd80ad122206245558ac91f5a280c0f489e309d20224143c4d7193d022656f8a850c5602220f4c3190c7a327a0c4c09500221c9c394804b02ba07741cd80ad1222194c0b080030e561e4454f89f70fb607a445f885703121da414389d706323f8430b863d212a0d5a143c0bb057a0a8a0c4c1e9166a23ec394804b02ba004439380030f222b0c2948ac1012a07743298ef907360a1c2b2873f0f1605843bb85f7067606347488117064606220f4c0110e4e000c3c887290096057404a81dd073602b448889f71582194c395828d03d2187c53c84d7157d02b604a80110e4e1ca4025815d03ba194c77c839b050e15943c587450e92145c289906d16ce02b2023c04706cd09ae0238a90804b0094023826a861f00940238a4085ff009402386c684ef0094023827685f30094023834e8503011c012828085cf009418740d9808e036208ac02502290b6e012804707c50a4e01289148517009402384908183011c0604279804a011c48d4263808e098a13ac0470fcd096e012804708dd095602380251175094e02386fe8473011c012835a845f00940238b1e845300940238e6a8423011c19041ff804a011c41041db804a011c63041bf808e009470a418b808e26fa0bdc047004a0d520bbc02502ed056e0128d2482af011c0128d4e800300940004139804a1f82096c025008e2c3a08cc025008e202a086c047004a201a085c025008e1faa033c025008e019a077c04710050136023804c81d7011c3ff40cf808e1ff2064c0470fc5031602389ba815f00940238c008133011c59c4097808e2c4a025c04b04e9022656f8aab150a333c4f180bb10ed012e04a80110f161ca432987270e56135c02581dd073618f418c80890e92025c2618f59079e338c04c8bc316920174118906c813304c4088810b1a360eb4129837e812f02243a4809500221c9c02581dd0c7a1ca4329839b06321e2c25c86010a8a181434f8bc30fba1b6409a8b8f1c6e142c1d34089812a0044393804b03ba18f4394865307360c6461e404b812a004439486530e4e32b47d1850f19fa3d646fe8099025e2f0c0d640118e52194c393872b002205746568fa30a1e012c7ac8e53022e022415f823b047208bc180827519fa2dac6fe80971bee066a044c7290ca600447d1815d00963d642878cad1106022404cc12f16d626943be80968097012c044c01104f22c9203bc72902ba39d43298a89001208240108cad04f21c9c06488f31f8e121c17c866d085a056c3ee8483012d012e00880210e52057473a86530a1e3e8c65682790e4e000c39584d7015e33f41e7801d05ce01144a187dd0cda1b74243818d201e1c7c49d83ab0b0d008639486530a1e3e8c0ae8021015e33f45b583cf03fe00744a1817a80431ca4329850f004235c432583c11299008639486530a1e3e8c010856901d601dc6e840218e52194c7d1815d1cea387c287804110e22532008c0c50e52194c00885130132012c26b81610e4e000c39580cf0042013c077818d168a266443088f9189e0222010c7290041033e06287290ca6004428980990096135c39380030e56033c28c80ef168a21842c3818d0e5623e4627905d0e463432077c7290ca606fc12d40cf8e52194c00884d71279031639486530022043400940998aca2e6a025c729012a008632980110027135c59240118e521c9c0ed8021012a004c00886a11f421ca43938fc08023008404a81db0e521c9c0088e3b0c010046025801303b60b9c0d38045046e0694115823100b6008404a87290ca61c9c001872b11360f1c25a84bb0132)) (q (ReplayFast.packedGroup 6 0x1db447c88f71896230c3068469176d01c62108070815b191c01380cc814b095c0f2409595ca286c15a8a3680e301c4572408d8d7219ca044c0d50162360c3ab807d9e220f3c300405f81aa091c7c44049958e2aa4825858b002e2ae200fc2f505ee049c0bd401d955224cc4f08087061e05f2009cd2b1402381c51d401181aa007c0088adf003a2b2402f87270006012446e872b11422f540098a848023007480c8049212e017c393801f02c2000c5ec88f917a20354008871f143236440098a0c80230044188405f8e52007c78d40498e52012450880490e52007c0a8404f8d6a2eac6b140498e4e004400f8729003a0584027805f00fa2b7c56480890f7e278c04683bb0086217c02481af16e207744724089803a007c03e805f009e1c9c008872902c202245428a431649023600f872500262a62044cac915be0fdc6c8872317a22b5447c808d10be0b7c488808904b9023656482e10112337412e40898f16077431e874e80fb1c7c027405f809e004400f88da809f004450987270022007c394801d1a5205840018a21142a28647718551009e017c5068ec517aa222c5e88353104a23e40c6852f0a4223d46f5841714361abc1928cfe80bf1b842a883f71fc2271c05d883f09d2222c5e88775114e0fac41288a90d920d64085852f1202221424b404f803a1c9c00f8a21143228540018e0b143a347c50684d71da1007e06a872b009e017c39387290022007469480030736222447c8bd102c2022400f8349206205545318ec500f9007e02f80890e56013c39387290022007469480030736222447c8c4f02c2289400f8925158228545318881210a1c8c1a380bf037206ec55f818b09ae332453c401f80be0224395804f0e4e1ca4008801d1a52000c1cd888911f22f4400f8a6114ce282c6c8807d8e4601f200fc72b0e52004400e804f144a017c04487271a52000c1cd888911fe1fcc47e88ad11f6014447c8c4f02c2023400f892b156628644ed8723068e0abc28b8acd00d6135c53e84e51c960f846ad854b04b612fc168838901562034210401f8e4e000c0b0805f01121cac027872900220074694839b111223e4627808d144a2f447628095014a144c00f85871426271c50b82e3007e193c381906b2141007e289872b0e52004400e8a2502c21c9c00187230446007c84481af05c600fc3278f492141029653d8723188502563958729002200740278a250e4e000c35a8d2900be0e6c44488f917a202247628161189e023447f87f311fa23ec26b89cf14ee310c48b851704460d1c14f82af082206e40dd80bf00d627bc0c5864505c61d3c5ee83bd012a030408683b30832032412d8c70812b004453b87270e5200746948461091a11c4617841d14fe155c20340898e56013c39387290022007469480030736222447d805111ee208c47c8c4b189e058448f8a9f1546268452f8aa714221ad426b83490446104453a89f30c46332432285a1183a0f7c1298675031a180430183cf034e3c44662876080fb299426b8a5a80ef3b14506406b863a428a02fc05f0f96013c393872900220074694816100061cac06a8f2100a610843bb88f9189e312c512842101aa268403587231f3228642898d990c323532035cacd21122b3c49c851705c23a8c53d874f0c9e27e202fc7cb02c21c9c001833b06a6051c0c6405380a615e46628b6f0d521d72029cf4d0eb5007600e80d4804304e4064401f959a29944fc8411142d0076008872b0a1e007c3e9802109ae18f402f801d1ae22aec41886010c061df41e38231014e1c2403584be803b017c029801f004218f447882ad09ae1f4c027850f0022058439380030e521cac02182e5003a155c5e18573097e029409d81350be61bec24e86fd0b12171c0f38d15035e2d1414e8fe710aa1c7c402807680bf014c01084d7003e013c28781610e521cac3d4891100be217a03bca111426271c3fa8a0c80bf143c00f89110e561ea4029802109ae1ca44c04053803e013c49b4021927a007e00f80211649012e772803786fa0172010c01f0a1e37a43e485710eb61d7c49886aa803f143c00f8de90f9215c40b582510eb5007e26b801f00221c9c00187290e5606b40108645003a155c21085fb0f0d008600f872700061cac2c3871f00a5007e00881610e4e000c394872b0b6a007c16f82e10042135c01b853115be2a8c55989db00ee29f480380bb0d5e1084276818d114e1b7c19d8cda806f1ca439380030022135c01b8bf302c2012c42c403793e602544fa89fb13fe271447189ee804316d4592401f8b6a2c9400f84210a1e1f5c3a786170e4e00442da816100061ca439584d70c8a01141d58021006e01dc02f89ef13fe27cc4fa88e3138901de53e8aa31566276c05d84ed0ee9017e394872702c200442da850f0fae1d3c30b84d70c8a1cac001801f008a0eac010804b806e06d402580771e3100de00186950a6201f404a402180be39c200fc50f0fae1d3c30b85b50022058439380030e521cac01081cd003e1a5429881b5006e135c02283ab00fa2aac02f8781150a0eec4f184ed05b101f60da800320821e3c2ce88a315023e6c276887d0ece0b6201bc5b50e4e000c4e485b51295007e010850f0fae1d3c01b807d0e4e000c2da801f0b6a1ca43938161036a000c008857f0c2e3b7a03ec5b50da100de01081cd0e4e) (q (ReplayFast.packedGroup 6 0x266029878b0e3200ac0028f6f1422242c39a867516f61a4c34e811f1436287420e841b0c6a036c03b87bb141603dc5cb80990e79036e48587350b1a163c51187bb1416096c22380998e620f4a029c719005600147b78a1101aa2e0c50d841d0836014c33a8b7b0d3a15ec6e78a0d013202f62c680b38e5a288a04cc719143a18d43d680d50af6047c508890b0ebe04ec19784bf1416141c07b89c7172e3b9a03bca1d0f5a286c5118d8701b630d2029c75d0e3200ac7b78a1101aa014c1e78b6f14161ec43ad871901aa389c5048f6f079e2dbc1858b831436152c5f086170e621c64505890b000a281c580833d0e7a23845cb882302ae14b4179405381aa1d6c71f8cc4807b038c303402b9ede00142c5803d17a2132c1d88469099a2e5c6258719005605ec511879700ee287405e81490e32242c05980d514322c346c2873d0c1e0ab40d78099140e0aac3b0839300a5052638c8077143a3dbc002858b007a2f445cb802b02f6288c3cb890b082e035426583db1a7a0ec423484cd1896152c662821514322c3476284f5141a23dc47e83cd104a22b473c85330ba217340478149024210f4131407781aa2de438c8f6f000a162c01e8bd1172e00ac0bd8a230f2e105c06a84cb07b634f403b876114323b14506863f004e214c4f340778e32288c3cb80050b163dbc20b80d5032a06b41e7845f094201dc50c41ad86161c645058a23121600142938f11141241541a188f71046209417982f10a5607bc0578649143506561858a0b1446242c06a854b0af21d647888b831412415450d834311ee062e4118825031302bc178417b8e3203540ae80bd143a309c6128cc5046e28647628a0d02cf18fc6c6415d81aa1eec5ae875d028315e45b7410b8c6a283205ec71914161eb437084cb07b6035450c8b0d1d8a3ee477a8141141900ae7b780050b1600f45e884cb099a0ec42348c4f0e322dec35386930d3a047c50e87ad00560c2c5b7832b1416282408587191412282c50e8a1b121600145118d8720aa0d0c47b8823104a230c05e82f080571c647b7869d143a1eb43498a1b01aa2dec2bd811f0d521a9c33a890b000a162c01e8bd109960f6c1d88469099a2e5c62585c90e6a05745118d87121a23dc47d8823104a230c0288665005607bc50683cd017a282478683010fbe0c1c1ae86d9140e131405d8515138d02f620d8317015e14ac05e415d8e3203542bd84c70ebe1eec5058b0d03be3ee477a8141879a191c2ca89c68217242c50c82550e5e281a01ec0050b163dbc38c80d511f200f445c810b16f61a4c34e857b065e286c50e87ad186a3894511410b882e3dbc002858b11f2035401e88b91152216c38c810b06160c9c5b78a09079e15e422f8b5d0912288c3cb89290eda14ac35782f503de19843378a1a8217001447c803d11721c642118a1d0f5a286427a8e4d144500f601e80050282154c21f854b0f6223e42c58719082e042c0ae8c2514461db4357866b190505760a0854b087e00142a9803d0216162c7b78719082e035450e815d141a2c340b08c0d0e32035450c83cd0616152c3d883811152321c1ed8167019a191c6c6859501c6271c679817519ed059e3d8838111aa21a44f38d2d1d5105861e6886300590576002858b0e32049c2358135936e2862093c8a9001605b431a890b11aa105c07b82790d5e19743358a1a82171c6448580050b163dbc33a8b7b0d261a7409d8a1b143a10740aa80f7141900f600281410aa610fc2a587b11152162c7b7871901aa369c3b0867516f61a744858a1b143a107407b8a0d02aa02ac4e38175007a175207bc8d5115218d400580f7183500f66d387b111f221a442d858b0e3203545bd869d1216286c50e8495121a28345118155025e02ac4e382d3007a281c5d78a09026a049c1738805071a23a40854155819a03520a0c7b1115200142c58f6f0e32105c2e885cd02ea10f42318141138d05461e786a708bd05063d888a90b16173424485d102e6226429980f90816231438c890b028205440aa867516f61a4c34e832b143628240578c0d0cc9055606a8cc5070223e445481551446414c78883cf19e5055606a8cc50702309450e8e33141a0f3428a8cf3098a04ec19841518616242c10a823b065208b40678a09025a0cfc0ab86711435050638c88a90f6217440b3890b0b9a12240b9840b11f203540a082150d52033c096824d1446309c50e8e33141a0f3428a8e7914322c3435c8a49190e0f6c69e4141998a05045bd805d079e117a0a0c0ab0281045646f88e916c622b412681710229051e3d68c6709f22e9206dc8fb00a200aa01ec175057602ec41f87051126201424a880f10ae23a406d81bf05423bd43fb81d1007904d644c886902ea20a41c5838f0682096a093c90705a605d412d838d05ce0e3a085c6e304b61cf41a08103070e0bca07bc16d04b502f6064817b05ee07cc0fa810d017a04e2060c2f10a5602ba054c17505a6246462d40058e32105c2c8800501823dbc06a85670a8e03e42a0858910021d6c05483cf08be398463285d908ee36a428385c08153005c51180d50ace1d6c3c5824706163e1c7888a0b20a628241a18d6c800b164438c8a130e321c4c39a841701aa005c2b385410a8e3dbc5bd86a901521a747ab812f057e001426185df079a1cc47cc40c18e32284a05fc6b501ee) (ReplayFast.packedGroup 6 0x14820a0c1cd000a2bcc7c78f8900be2ae456e89330016105c06a8b6901b6009c3b08da70ebe19d45bd869d15ca3e347df87df023e2bac20d87ed19f623dc1c08243118609d410b8664804f191c2bd80268183191c6e788a5004f2dec01340b5892a08d2059c6b5108502660da809880bf3e240028f8f082e03542b385410b12151c002801715e602c40058f570f1602cc25f84c30bbe0f341e78ac71506017c33a86930d3a3efc038883315d5017e06a856700be04c417d40b38ace151c805812f01122dec123409396de3c445368a55068625646a1407d81aa1d740a0875a80ef1d548238b1880df1e6c666400b800a01dc0a3801100fa1a74575800b15ba0354311862515062cac500400b80ee01f40598757028e2dec06a857b000a004434986a900162954037820e80170014008807700fa051c34e8aeb0d262b942718005002202cc03b80b50f7629b47af80050022287c0598077016a1eec536830d028e01f43498ae50cea002c3328e8105e1002e0028011028e01dc03e869315ca02d400b8ab9083602cc3dd8a6d01aa2dec0498a1f126607c40fa800b045e3e0a05ac00500222bcc05a80050022051c03b807d0d3a2bac06a80b301821f7a05ac005028e01dc03e86930d3a01c406a80b30eae1e2c0088aeb15ca2dec2bd8675082e1f4456380db186a23e447b88fd118622b433281ef016a2954183806f81aa04bc75d806e816b0014008814700ee01f43498ae50cea199406a8b7b012602cc3c5869d15d615ec20b82eb062e002c21f841b087a2ae42e684db2131024e572857b075e107c41b8ab88017051c03b807d16f6047c0028011126603ac3498ae503ea07cc17580d50af61aa420b800b0002225c2618ab9013a02ac140822f012602d44f040b3828e01f403b80d5000a004434e8aeb01660f342b0414994da2bac572893315e6396c038874d185a23dc11788c3062d02ce0a3807701aa01f45bd857b016604ec3af40c196d21582059c14700fa01dc5bd80d50af6130a03ec011028e01dc30b800501aa01f40598bff0eb6390c2bc8cc5046e08cc6c6906c81672bac30b80d50eb61d7456e8cc50c4608dc6c68a8280fb035430b814700ee01f4662800500222efc3018a83034e02ca03ec14700ee185c06a80c100fa1d82060c14700ee185c20b80c11fea27f2060c0d500ee00140088ae50ec20c2c52a878b143e24cc0a38617177e180c3008a83079e0bec5b787dd026229b47ac8ab901822b1c78b89890f9a2bcc5548aeb00e20d0c2ce890d185a23dc295818a818300140088a6d00ee030457987b709922baa005c1f103ea002a060c005002229544998343111a163447b8823104a03047e74147800a049e0088f8e822b001455489e1017629b415c8ac7009215640438175107e1c144498463101e215c0df8f3a81ef15e435183c90609036e56385890b1a30cc55c407780ee02f60088f70816738245004099930a31445c84077800a014e0088af080572a1456484f90a4e169c7fc402181fe0a02005c3cf078e0174047811f004100162c8871901aa3dbc005800516d22852002c00b0e32035450a857100a61d8438c8f6f01aa002c50a857100a6369c50d8ead144601dc4e38a0d121600ac5bd869d023e28746c38635000a248c45c40058f2a0014169873d11ce237c0288b6318321af42ba828080a71c6403b89c700162854506802b1ede03540298b7b0d261a74197813b143a282c4c486350f5e0b4c39e88e7166a077a029c71901aa002c50a8f171446271c2b88f6f000a1cd420b89231c861d6c5058a1d1cb60b4c31a873d11c2237c4118b6301323c44504805320a5026606a83cf08be179406a805980b601644d240538a5a014a03bc7190016285406a85110ae23dbc19a84bd0bf21d8406a8719001628542b88f6f0a2212f419a85f9079e233c1608a23013202ac02e8735151600ac002841716de3c4411681ad0a5a19c403b40998f161e643b18b6f117101de82c871901aa0cd446782c11906288c2b88511097a0f3c2fc861714de23e447b8c4b172e208c39e80530ec61f44319819303bd014e1858b6f1a720bca015c00b1ede1c6406a84db0e6e1cec5068a1509d613fc2b88a11138e2dac25e84bf066a029c1e780ab058217e42fe805d14461d843988e43124608b4503887f1b0a3e9c0cd400b9ede1c6420b85c90016139c27c8a0d01aa136c38c83cd1b1613046628e791846284403b80a680173dbc0028719082e03540158a1100a6002c1e685031b9e13046628a191cf201dc04c8a1d0c7e3b3a04cc71901aa029c4e38cc5042a152c3c5890b0dc2188404c88b90f76288c2c681150e7a1cc408040998b921cd41c0872d0fbd01de1f78d3c80171c640158005142202f438c8417000a00ac506809900a61e2c508800b143619ac3578077143a1edc3e78633144628643b686271ced01de38c8a0d0f16242c38a8713003e1db4059401f892a18d447d88fd00a222b4372822118ce356c3438553009a2332005c719000a00ac506809900a61e2c508890b0b921cd432d841d0836036c51180f70f9e287403b8c350cfa197c47b88fd104622b4633800b0a9614ac7c0801f141103de38c8a23141a1e2c3198a190c4e39dc67640db8e3200140158a0d0132014c3c58a1102ba1edc5058a1d0c6618d420d841d0e7a051c5cb8553024d))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec53687b914aa287c7c7805f15722b7406a805701ee2b9405085330092023c6e78a8281ef00147c78f890d2603da047c00501f9015e0028a1f14aa00747c480b90f7629b418687b715d61ee456380931f1e017c55c8add1266002c20b80d50aa6015c3b08da70cea2dec57286b118d20f6c69e8129000a29b47c7800b01aa0f340aa8b6101560ce44f082cf05da280202bc00500be2ae400e8f890f722b1c2a9843f0f6e2bac3dd8a550126287c7c78add1266002c20b80d50eae03dc572841f0d6231a402b83db066234f410a82370192050454183cd1b1a39e4323808f1402376c09c4141800a2b7400e8f890f6e2bac3ab80f715ca03f64ca8ca881ef00740028f8f1f122b74005841701aa02d60b0866b15061abc5a68ca680af04ec0028a6d0016035420e86b118d2015c0aa8a8280af04ec02b8553087e24cc1f28aa91702136c28389e1016a0b1445588b100a21fcc6ba82788173001452a8093003a287c7c78f8900be2ae456e8933001603545c18ae501d229b418680a101ee02e4299854b0eb619d45bd869d023e04ec57586b101fa2b1c0aa8129950630744698823004a07d417a40fd800a03545c18ae51c622aa40668995150502e67c480051f1e007407480f7198203545c18ae515ba162405c8571091e3c5c160805d0d3a38c409b8aeb155217b44ca850d150502e600280b9003903de06a875d02521d7a074c0d5015f05745bd857b17d5028644e8813000a3d7c7f94093803a001450f8f8f1f12017c55c8add126603543c586d517062954572841f083a024c3ae815d0eb60c2c536854b198a085405788b7016603a4299889d10260bd417981f503e60d041c280470502028409540e981aa00747c480931e2e001405ccac700be3bc455c40b38836107c0058103045e03fc14086c1036d02be06a8f890f1600147c780930eb6331410a854b003a0574536875d06163c5c563805f15722e0c57286d514aa24cc4118021815e0bc417a8341067e0082057c8251de202ba049c00501aa3e3c7c4878b17062b9436a8a5500be2ae456e89330cea2dec34e811f0af62bac3af86b1061604ec1978a6d0ab238c455480cd1506265445b88c3004a07d433240258d62106c20f882311860c5c332822f03e60bcc1a08280803b00147c78f8901aa00743c5802516f61a9c34e857b1cb62dbc3af40258f1603543ad807d0ae233aa00ec00515e6287c7c78f8900be2ae456e800b082e035405c8a01003a2a0c012817b0d9a2aa405980e9166a23ec3b680db0ae2390c2808aeb097a0f3c04940e9800a280456e800b18b23c02059c0d5000a2b7400e8a8315e6002c02f8ab9082e02e4500802502f61b345548a1f1f121d743b0854b0ae22b1c0a28b7914da378c04c8f00804b001450f8f8f1f12017c55c8add001619d4349869d15ca2bac7c681470d9a2b1c554892314da1c04780401d800a02e45008af31f1e3e2402f8ab915ba24cc005841701aa0f340168ae5083e107420d86bf01d203dc3b08dcf0cea2dec34e8aa9023e2bac2ce84f5016600943f68a6d00ca06c4491801d0a2a27b207bc6bf0836107420f80051266002c20b80d50a9633142b882151cf22b1c2c685210fda23e447b81b118962094306853307b634f404780c5027203f406440e9800a3e3c7c480d5043a00147c48f8f143e2bcc56e8417017203541e6802d15ca1afc5008aeb012615e40a88499093e09b42048d8a817300145798a1f1f1e3e2402f8ab915ba24cc005841701aa05040bb817b01d20f3432380c1004e02b40b084bd16d2036c6c68aa915ca136c28a8ac70eda1f7420f841d083605f44f088f911f623f40a880f70172312c02888ad09122bac110826a82ef24cc33a8b7b0d261a7408f832b065e2b947c68aeb14aa29b420e841b185a040c12d852d19f503a60028a8302822bcc50f8f8f1f12017c55c8add1266002c20b80d502f61b3455480e91246390c4c4850114da2bac09d89a5042a0ca452a834306f230b4081810501fe332447c88fb08d20ec4625805104c6110421e86e481d3105c0028add1f1e2bcc0bd814106163e2402f8ab912660354563858d0eda23dc411882501d2152c2bc875916de3c445c18a6d14aa2b941a1818881d3105c0028add1f1e2bcc0bd800b00be2ae4563858d0eda23e4625860f11f601445418141039a3e24499875b01d2190457587df028a12540038381087e154c110824304e903a6005800515ba017c55c858d0eda23e4625860f035e03547c78f8902ee29b45b7839f07420f3c0f584bd098603a4021417b8d5e1afc3358ae482ef001402f8ab90b1a2a0c50f8f8f1f122b74005841701aa1b343b68aa911fa22b40bb817b079e054425e848909b6141c2ea817513c105ee06a8f1100ba295409d8a351702141c4f0417780b6015c17d41498af233143ac906e828300147c78f8900be2ae456e80d502822a0c0a4854b0af633142b88b7b034e1d740a2864116910516005800515e62b1c2c68bc715d61f7c35a8495009e0e043b68f2f11f223dc47d8c4b104a01443078533000e0514090824302ed0526002814115062bcc50f8f8f1f12017c55c8add001603543b08da70cea2dec34e8ae51f1a2bac20f841b0d9a2aa40a38ac71246262428080ab1b522dac4b4804316c217e40c7814914aa1cc4183820505d2066479b41479066) (ReplayFast.packedGroup 6 0x280435784531b3d03be7838f0481cf06ec1a2829c81cb03ac0c8882c81bf0da46d840cb800a198a05cc58b10dd019e0338844808318fc1e6850d094a02c420a81a7008102c62868ee51b15029616e8d1c81432d4c3e040338066026e46988c3000a2eda03bc3b70c01013e1a1802f800a315a00fc09b00ee34d43c58f21005e2a5c5bc87510cb6028402780a5143a1c5400f40a58cb62de47908d35152e00bc03b809b01421c64027c78b0ea224cc5638aeb1506287c56e89e11572163424a86b5009e1db42a9854f11f6014460e822101de232c391868681433c845bc80b1022a404a04dc5a91e42379a03bc5a91e422de48218de716f2002c54b8f2100ee287c50a8a0d1432284434c859e80ef2de400580771e421c8c04d80a10e322a0a050cd350f163c845bc871915522b4c6818ab50229026e790871915b901de54b8f2116f225840058b02803f1c644858a15141a284c6c284f90b1a007c3b6402f9e422de430b81150c5d002e69a85a90a0e01dc00580a1198a15e42b38759005e026c065402f840639146e3864908621d2a005cd350a0e01dc2d48a971e4202e47c08327198a15e42b380f70406002c053802f06020e741cb80f08017141c1df83ef014a38e4614800b03ee103205cc5070171032e79090130cb20452050cd3500ee3c843b084bd16de0f3c809409b85ba34d4790809b0ec212f425f83a116de0f0c1e7844d014e19c47fa81990ca2079204dc2dd023216a454b8d351e4215ec662857901ee1d64141809b0976029c05280a10012170c7e390251cbe3aac06f84d88143032c64b816301421362052c3f119c1026e14182dd1c72042408e809b078e0edc39886711fea1944052409b805e026a05cc119152e039416e803f01722c64073800d1c1a2dba073c57901ee30a40738e3901e60efc01740e7814e0fbc09e40e59e4216a469a8a972026373c3498161079a15ec66280f70eb2181c60384c11492028411889430862103477480e701ca1b747e383a2817302ac05c41198ace15a484c800d085a2dba08ac5a9152e3c8434989fd0c020f3c1e38b6f125e19246d3822b198900de2b8813b047600da07ec57b177103de2bc8cc50ace080450240e98f162ffc3d140b58e6a02d205cc2dd0bc102d638c895c8073125427283e50baa119c1fe816d00721fe408c40a187720282059cc4b192902861f8840680eb01e403a85c081033f540408f6c812f2dbc6d34093813a0a62047c825111502365b784dc80cb07cc0f8828080bf1f9462a405781de232c343402581aa1d74783875a80432094414401da0722a7a005ce410b8500160088005082e035456e805f15723e247c7801d00ae22f4402800b15ca1a4c0b08f1715062b1c6c88ca6801700147c48f8f003a00ec53680211bf22bac02b88b71186017c55c8add12660354358800b158e3ab43dc8f1706161b5433a8b7b14aa199408f81f50049002e0028add1f123e3c00e8057007629b402f8ab9117a201400580b3150500ee3dd80e88017001406a8f8900423e3c6e78aa915ba00746fc8aeb0d62017c55c841b083a015c62588d5117a20140498933001600ec33a8b7b0dce047c12d80cd1b1602ac26d890713c100ee00280d500423e3c6e78aa9079a015c45f8857003a287c02f8ab9007614ac2a98065068e3d52032c0211f121d84185800515ba3e3c00e8df915d61ac4049800b00ae312c46a8c1900be2ae420d841d116e208c49984170502096c04686eb0cbe122417a8cf314a900ee06a80211f121d84185800515ba3e3c00e8df915d61ac4049800b00ae312c46a8c190b92373c02483cd117a22b445b882500be2ae449984170a6600ec52a8cf309121bac2e9826902e605b4140403b820603fc04b81568043015c62588d5117e1fcc41d88bd100a22dc4128093003a001450f8f8f1f12017c55c8add1266002c06a854b0af633142b88b7b042a2b1c0ae8a6d011e2b940108aeb0d6202cc54180271402378c13786eb014200ec032858f0526052c29940b3800a364465440a18ae22b1c0b9831d000e0e3c54182c3004e280201dc6b1083610740028a6d01aa15c45638cc5042a24cc00580eb0516096c14087f91506009c5008de30366075c0e9803b052e355a010c00500be2ae40478ae51f1200747c780d50af62dec0ae8a6d0ae22b1c66282150a96015c45b882312661edc5ff86d50616008452a4097867e0a02047c0051f1200747c780d50af62dec0ae8a6d0ae22b1c2a58057117a22b402f8ab9082e2e0c0b087b715062bac7258ca680af00740028f8f1f12017c55c8add1266002c20b80d5011e295402b80970af633145bd82150166028204bc005011e295402f8ab900ae0414081852b0a5a024c00e8765143e3e3c7c48add1266002c07b8ae5083e107405981f1062a37e457585630d6219f418b809703b62324468881318321b9c17882430471023e00e80051f1e3e2402f8ab915ba002c06a86d50f721eec3db8aeb01ee2b942b1808f0e5a2aa44ca8a830e5e362c51d8515036a0452047cf8901aa00147c786d50eaa1d6456e801d0f6e2bac00580f715ca1ac43968aa9132a2a0c1e680270c0e28044a18c5906de28ea02bc01d000a287c7c4805f1572295405c87b90f7629b402b854b011d028605a8ae4811f001405085330e5a012202bc005003a3e2405c87b715d6)) (q (ReplayFast.packedGroup 6 0x282c50e87af0b92005c26d873d11d61fcc47488ad11be2f3c47388391432242c0c489e704de1cb450880851ab2008c5a783e904f614544e38175162e251c48389b102e202dc2ea844305ce03142a8821f042109ee7ba80de808b1cb40c4803901be09c45058a1d0f5e09e413d89e70b92284405a80851f72239c46f88e900a22f3c4568d5907b610342448c070dda26b42e68c6d0cea30340228161141d09ee2e4864708ea105422a8d8b01a909e606f83cd1ee9081650a80df09e613e41024271834600ec0f5426d93b2046c15b81b6840f1444103426b895e09c20a3c79b028d00de01b8f1684d3149c21b41198a8e0462131c541023109762a1811881a3034408c410f821e046212cc56d0231095e29d81188223044408c4117822e046212ac5670231094e214811884a315ac08c424f8b760462126c5a50231092e2198118848f16dc08c4243884a046211ec435023108e62168118842b188c33c87a701371ac424a809b0dc9051e3588146803b085400e4037806e3ab2079c7b701e5026615b809881531ec4054423581022742103c7cd040d08ce32089e88463243c187422f8f3e235a115c5150e1d085e2bc8e0c842b16f40d64213859a05f2107cc2301bd071e5c58106826b2cc404540c79fca000a01ccb0d01bd005e38c8d2d14160b4c4e38017041a283200bc2131422083c04280b514160b4c50a87b11a5a073406a8f6f03461ce40638a23002e04645bf81c719123b14125888b17a2209445480f70a9637e450e86b70071031e50582d3138e1ec469681f1055a04d45bf8d8518fa2f54320833b1b6a27f415583c7018d084e39881f0841f131c04280b5035e2dfc1078a0d0c4e071a107cd2d14160b4c4e3820d81aa3dbc0c6c1a30a2a0632104c5490231081650781fd991e28320fbcc8f079a14544b48bc28023004469d40e9802203a2077c01101dd0256008809483e300441e940138022004a0f5c01120250126008804881b7004406d40478022011a0f4c0111cb5020e008808283cf004427741e5802213da0eec0111b3d076e00885da83b3004467541d580223f3a040c0110101074e0088b0283a300447c041c38022070a0dfc0111b1d06ee0088960810f004404341b7802228020d6c011158d065e008893283070044536415d80221f7a0abc0110a4504e60088ae482530044174411b802228ea089c01115d5041e0088a8281eb004429240ed80222aa206fc011143d023e00889e080ff004432c407580222b72036c01115a501165108551142900ae25f84c30a06399a007c011001e3dac36587b70d1a309c015815d16dd00ae3db895502ae1b2c09f8331045a3ba2007c6cb002e1a2c0d6866b001e1f0c0228aaf005636c423e8c2f12a100ae365800f0f860114015868b0cd604e46ee8785054a4002022c00f0f861b2c345866b035a005c7a9849d185e01147d4800906e63772022c00f0f861b2c34581ad1ea612743358017094610dc3c481070bba07f40c180d4801f004400781571f1100ae0d686cb0d163adc335807f002e0d8c3e28aaf1b62046c550400f80221b2c345866b035a005c022863f00da065c3039001001e02bc7c4400f8d961a2c3358017035a01b40cb8607185e011431f8d5f0c82185c0078075011e1cb405a81191ea60dd43c5827b11be2f3c389802a80db1b2c345866b002e06b4022863f1abe003c3968641011e02d412c872f049e084c0948713102101163458044801f1b2c345866b035a005c007863f008b180c31c8db4801f1b2c345866b035a357c03686cb0d1619ac6af80750e5a06b43208045022636c43e2872f0426037c62f83950e1a065c10683990c0e003c07a9001097203b2089c0110d961a2c3358d5f035a3d4c3db8f8880eb1cb4365868b0cd606b400b847d00ea30bc6d0408f8e5a1b2c345866b002e023c22584731abe10dc31f8076811f1b2c345866b0376044c0088a83158e105c554804915ba3b1404781b6837706b434586cb0f6e018c7a941b78022005c08c804915e2349c29741ad8d162ac20d1c0111f11066600888b914d9031e0d180c6832b145476741938e323bac50541919166000a0c7cf2d0cc502ce35a80b2831b009c6c5418b845e14da0c4c0170231019633280650cc503f607e88f6830719ac57f842b12d20172050c0a100a9022678681830006163408c80110b1202243b08bf10a85060e0aa87b514d905f60c68a548007000c579414b829612fa0bdc285047905de2e684cb08ca0bfa0b9c5031b8505b631b81d882c71d8418082031989057659e866a82af1b2c3db868d184e3c441958b3d19fd04a636587b70f121c344138129094d02be3dd80ae82ab1eec7a741519d5a3c5c28680371bd1052e53480a68233046450941458dde1bc43ec86a317722dbc2bb8183075217bc1308163090a00220a0c7d91a26023209ec2890ff504e6252863f0e0d01fe104820300fe00242138c31106904a622b851a823b1f445b78921074a060c148405b86be0d82025c56f00b6012c3bf84bc8233004438c8ab8806319c4336897908fe00c2084c01114761c6450340fd904a03de002852e81e312fc25e80ab079e0bea074c78b0f46156467580d501d203bc6fc901281df03bc52a8cc101fa3314119823701e61cbc07840f3904e0dd2078ca6d2026059c56e8a3b20da129c30b86410e1a) (q (ReplayFast.packedGroup 6 0x44c358872d035a03b40248a44817b038c26140b981aa02e405b8069000601b405781a2817301a400180b700da03540d180b18f6e37e40778c8080d301a406a40778eca02c40ae8641197201dc2c4814319da09fc47b88c3017202f412c82510eb201740d381fb02f502f63b081191e22105c22586670e1607bc13083088173095c0688761078a3c4203bc641197202e408880d100ee1804119845904c502e6320825d04120964128807708722bf402e8473050a3c8a04fc1b70eca046c0ed81b5013d02c6786875d04a23c4204fc11b030603a41368b9c80d301a4048c0bd00a501ae1e3860080d301ac05b806d035a19d403483270daa1d843c587cf0a9609542c680fd1f7d01a603a8139012205f43a8806b016e01b40d681970cea01a4058809f009902c60d6813f0f161d845b783cf01b6357408380a381da01240bb4069827202440be875100d602dc03681ad032e19d404f804d0ec22dbc19783cf098612f46d48ec304ba01a443184d501e9013602688f70a41027e3c5875a809b163400286bf104a230c07b85371052199c224810303e6086c0fa82ef009a033c0ad818b0eee04b447e83e708e1024603581390eca3314196807501221e2c5ff8080812306b412a858d0a9603f4676406b816e04e410f809f00ea00440d6818301d2089447f87f311fa22b447b88c3104a208c47c8bd1189e023c029806d0eca19d4035829b037e02440be86d502ba323c08380a30ec23c441e78d5d02ee03b2051c10704aa364439880ec8123014c048854b01ee0952048c1830686014c074806d0eca06b40cb86750ec21d6c185815d05e60bc43708c8f03e6086c08380910e62074a048c091088a122c026812505fd02461bb828f08920132035c05301d2060c0368765035a065c33a811b03b6028c0be8cbb01be07c46168e7d053e01ac18680e71d5e35d404881b907120bc432f80b10eb605743708c8f009a09cc083844510820b6c086859708e102c62a582550b1a03da051c76503b6046c02980e9030601b40d681970cea1b5406f81f102ba01ac7578b2d0dc201340db843b1ae63c440f787610162331204fc0df013e060c0d6817501a6087c02980e9027202dc03681970cea0b140de80c502fa07fc6c081d710a20cec05c88f711fe00444618171009a028c09580f9000a20bc1844171887605c46b941d7843e014c062817d027202dc03681bd030606b40ba80e9032e075c0f241ff818a05f410f805301a619d44328b63017303a40d6813900ea148412a80b91e25031609c8183058a06b40ba80e9018906f60c182c5035a05d407487650dc2057436a817d018b0d0c18680c4813f087c02987650cea152c04f815d0eb5027e0c180b70272087c06f82c5089206b40ba805301d212c403681970cea1b840f28227009a086c6c081bd10ce219404f882511862d8c002822f0cce1b143618229113e156c2c6888d03fe1dc2113c18301be0b142a581ad02ea034c07481390eca047c09285530ec2089c78883cf098601d46d48ec310da097408c81db1d1611f439885c0844f037c0be89a90686219c41181d4844b2d446768349037d087e38f80de84230c2c18f876100a5079618d831d0099075e33a843b088a1124220868100a63c443b082550b1a174c40e852e837b08941138d8117460a620bbc1a116a63b120b8c1ef1e220c02064c67d0cf60322026c04d119a1a220b6c4db03ca362c0dd416b9b52130c25f8157879a053639880f482931f3c0de4143849e091c004413f8eba1d6c1288b6e81e7098c7de811881bb35bc651905f04b9036e28a8b9a8173095409c8075017233b2062c86d00e902e62c480db04ba11346ea40b78bea07aa022cb0b13fe18ec540403f8272044c33b806c804704e433c8112801f07ac50c8023007e011400740b1834e05ea020c04104562f0c6474041808202c43508166808b03540d1869d1e2d003e504800f143606241388a0b01be242c00b8a150f62035400281a30f6e1a746408df9040a33042a5813f198a32c411b80f302ce28340a484a70c4e1904386873d13ce1abc36988e111ce00244128b35028614d47ad860d1bb6041416d403f8046068c78480d48047068c0118a1501be09c45058a1d0f5e00e450c87b902d600fc50d80450cea2dec09d80d5131228440028bb7118a312c5cb81df1dea08ac4e340458b9e285201fc7b902d60c2c3428a0901be09c450587af0d261cbc5c182d5140e08dc6998a8d13cd00d630086070c8e250a011c1890046283450c803901be09c45058a1d0f5e172400b84f90e7a237c5e78d910e5a2842011c27101be172400b8a0b143a1ebc01c8a19121606240228035016e00fc4f3826f0e5a284405a80850e7a239c46f88e911d6014441c8bcf115a1fcc0eb816d1ab2008c0d9860b135a30dc11281770526154c0a6815a807f062413c827101be172400b8a0b007e191c4e3820f02ea1cf446f88e9179e22b439685c901be28440428d591fda175205bc045006a062401c80df04e2282c50e87af0b92005c26d80b70e7a00fc47489c7103622b40ba80dd013a1cb450881570172152c0664045831200e406f8271141628743d782790b92005c02284db0e7a02dc32380c50a063dd2062c8e9115a237c5e784db0b92037c50880851ab21c5c1ed8a0f081e14542448c05138d02de01c80df04e2) (ReplayFast.packedGroup 6 0x254011814704a9001e0528107092a01d435a86230ea2042406f8197002607340f8838106a6359403788f911ee23ec01188871896208c028865b003e33c4003822101c604d417b82f109e2048c14a80570aaa124c259405784ea072402b4001814a01d407280c70346041c084807303e2033c1858b6f064e05f400082490eb5038e66686eb0442008c120819f0cb620f40fc40018876044c35a8623032e06b404084951aca23e447b88fb1896208c0288cd50442000409f40cf80e61d740d140018c46040c07f8105019e03ac13b8cf100020f7c30640db8fa211b43b18283198502960f580a50026042415a800f1446036c3208d8481b7029408482b5001e288c6c280730026029435781f105121c2406cc7cf0345029606a81a303e22de405240b9816e0182052c109056a01cc03681f119d202e40058095001e288c3ca8005014a285450c80d90a9609542c6857d0a4103660f58d5d079e3e1a05cc0db038e042415a8ce900e607c450880a5142a02145228a18814b1f443c6407380e607aa048c28917721f3c052406d8212040403680de80e7042403982b5001e288c04880b90d16361205cc091021201cc15a800f190502460398101002603bc09a87110122071c0fb8026812303641fb810900e60ad40078711012a03bc09a8a23020202e433a81f119d21e5431a8091142a038c60e4091830a144477d86a90d4e12a404840ef8e2e01ce06c80730345039e35a807480e7042406f82b3011e02e400981f1055a2dec353832f01de039c3e8857708da09f4004807302be0dc425440e78d260394063809503e2042403881130702039a077c0e5018e1a4c04a81f1021201c4353811300260e04156811d01cf020407381ac811335a43b6808902f9039613881f0817307c413881090026039406f82b3011e02e408380d78c8e065406a40b981ca036408980b90b920204063867501ae38bc07785890b1a092c104813304c503be24a80750d6a188c63b40d78172036407281130212037c15980c703e20ab404a807101ae014c10a807481af044c24a808f0b92020433a8b7b02fe035c3b788fb00a23074311807481af2dec19786a70cea0e0419d835301ae0e9c0be82650eaa1ba404481e081cf19d406a8005034600bc33186a906a6231c662817d11f6022461a40e581b202e42e480810cea042415a8ce901b6071c31a849503461a4c04a8d870dca038e002818e81b704041068012817304240f880b9056a28544918efa817306b405c81f0814b0cbc05240d98d3a068a06bc33b06a60e8c78a817c819b369c131823916dd03164d280ab0561019e2cc85970ed61bac110824500ce09aa05fc7d916de0cbc1938bb90492128c37b894107ae050205bc3030c9a0a240e540918fa2330c2f9408782220462034c719004e065c09c802300ea044c04780ed036e000c35886250346248c0438081035a012405f81a10fda33ec47c81b10366073c40c8c4b20e608c406c4027879a191c034818d03462da40138087019a027443186050cea2dec3538da9033a1f7408f8091016e04e403a811301be023c07680490d6203140aa8081000601ec7df40c5835a065c0c180c50312036c0be8baf021230ec6ff80d681b70c340a7829900ca230442340c582ba1d7a05bc091034601a40c68b69010e1c640078039810200e2048c0690346009c431867516d202dc00b815501021c646418a191436288c5088091142902de034818d0346009c431867516d204e403a811301be023c07681ad0d620b140c181550102000c048c1a100f723dc46180ca807300e450c8a1b1446284450a8dd70e7901a606081a280831c6407b858d142900fe03d83f3095200240a984d8804719d40348041012200fc011805304ce022c2b88f170006248c3b081e9016e1cc403a8923030601c409c8571022603b45b481070c462d341f28b35185623ec1a18fbf1cb205f42c48f110656098c12e824304a6045c17e80d107fe002205bc67500d20104048803f0046014c133808b027215c43b0830b1e2e248c0f48183000601c439880ed022606dc13780750c4a19d478b8003032e2da4083807f169a0f9419a88bf166a30ac04787f311f60d2c1a680b7071e0c4c086816f019102de16480de812319d403480b7096e024205bc0d500d215c4048408384ce022c03480830ae2068a041c0690cea02dc133808b00d2037c04185710189020e06f808b010619d403480db011a031206dce43066d020e0348f150ade020a062c71f00a502e649181a2816f1f643b18090810719d40a481a28083010406a406d8566023a02cc24d01f20972020c67500d2010472181a2808307ac33a80410046014c034857102723c5c001811303b607a448988f91096046c0c18c4f00b212f41e788ff0fe623dc411867b0cfa17d406f81f1044637a404e876101be065c1858f1107160e240ea829904de048407240598a021444076808f160e037a020c1eb00d20104011892300a501060f58069008201640f5808300d101060f58041020e046c0348511011e140407687d900da01d4787813d036d020e12f81a280db097c0484041824e01a4020802316d2014a034c1390cea02dc0368069000601d405c80230226014c35880d5015e060c06281070e5e046c1e6811300ea218c3038083036e067415340c5817201a4001813900ea)))) (q (q (ReplayFast.packedGroup 6 0x12c3498da706523c4419583cf134a0024261404b809614f447c404b8e32012a03cc6d50ae203cc6d3876101ee01b60888b7a80131b5c2b885e70bca177c3b0832b1e2236a425c8e0306d633cc213800906da059202cca230ea62842025ca111446286c4868a1c802b0054396801502a200542b889270096046c014869303d500a60c18ead061615c40148189027203b40078107032e1ee40f3808f017607ac7868935182a0cf47e5814f109e21542cd8823100a0bcc17883dd020a07d417c404b802a006e38c800e802b15c400a85110036012c3e684a50be606045dc875a8097006c00a804b0306046c001811301be07ac0c68075082206da025c8b3003600540f5818d0e32161a00dc01b00331f342b88018805f168c4f38a19143603ec503401b802a15c4025818303b6000c06f802f00f205f400d80ed1b963574055800d16320cc4660822d018e0f6433683f50ce21abc13480591859006e02580df030600540ed8003023600bc03c817d0226041c0f585711b4e330434983d90bea0c342888001119e03c4036809d014e185c100866d0d5e25945ce88f911ee23fc4258c4b10461fcc14c82f11b7a2d3400d40798a2215c405b404b802a14442b880791b96357405580c5001a2c640258cc1066208b406383d90ce20fd413484a9049a17ac2af825c818f376433840c5916600542888571018e2d1403c8dcb000207ac1ec80c5014e069442688f911ee313c46180050e32066450d8d87140e2e4433381af03de066a063c571002a144405bc05703d501e64598571002a144403c81eb00ae15c46d38cc10d260f642888001119e01b405382010e3219b45068a110d5e13ac4b2808396ca03aa025c571001a3c44288814b0416012a03cc0150a2215c40f588b30002015c06880b711f22e5c07587191b59015e25e80f1079e17e47894055894a384c2f981370d75005600a802b96d207aa00ac571002a1f3400ccb5703d500562b8801503b6000c00c850101de12f40f58b6b079e00bc6d3869300aa01b200cc0df0236044c04781830ae2079c0768b070176213c62788a7104623e4489813903d6369c349830b01e605f41788ef70e9900562b88015005600644c48501097a07ac6d3869316d60f3c09d805d00ab08b4338803f87ea09a200cc02b002a15c40f58da711660c2c349800103ce03ac46f8b6311c2208c00c8b4512ca01543578f1f148d006600081e701d623a440d801911d61fcc46f8b6306163c4421d803f0f4a1674444403f81c6015406e8b930106297a015c0150ae207ac01589890a0212f41e7803f02763c445a282fb0c2e01e438c88df14462d8c426403f8ae200540f5802b131236a401f80570ec101e60008719141a316c4e34057968a19d402b884d1165015e47b88c300a7001438c8a1b1b0e198a01fc5710a0212f41e78b6b13860ccc457803e805700040f380eb11be2d8c05b8190802b00042b880ef03ce03ac46f8b63163a00540158da70d2603cc06d868312ca1624357825d0cda04c411683308057000407781e701d6237c58e8b630ae200ac07980db0d06162412e82631b52014a015c015000203bc0f380eb11be2c745b185710ebe003401580db0d06162412e805704c500ae04381111bb2176412e4015800203bc0f380eb11c2208c46f857103d6005418580f3168a01e45bd875b01ee03e4063802a81d71c6439e810b1439031e5a28b63163a036c063891301d501e609d8131017e130a00ac1eb008604a42b8875f0ec201cc35480f71b520afc26185df078e17e42ff8263087201e400a81ed0e320fb207bc25d017e1762079c5711e2201cc59e8e271baa0462077c571131209346d4825c81d7286c4ee8a3715d202ec8338a5081cb2bbc1a18a5281070e24041838a81c7274c02a89e4810705a404140dd95de015455340db94e2279406d8a3e81a3034425f40db94b2305455640d99cb21db42c68a9e817f04646b7825c816f02fc05b8a5e81af00840c840d181e6037425e40cf904a105c29740c78f8e294a05fc59d133902de5528a2d154e0d24489403d807a130a027c04f02f902966258ea300e900be09c802300e200ba04ac011005d020e0b7825a80e701cc6d4811904ba11342ec4073897e130c2ef844d04c501be38c802280db017466284bf02761d82032c623028d00ae1798a4680432bdc5bb8255004200ac5b787710ede162413182391f1900ae57b877116ee1624015405784aa00346d3812f00a73764261402b84aa1d8412e826315ee014c0068da7047a04bc015886080a72bdc426402184aa2bdc3b2815d178a1d6c3af823b04c6097459e8ebe802708e433840078222004c68080d0800307c413881f10002001c03181a2802708f43354007814a001c06f80570e3e0004052807300da004c0f880530042061406d80bf0a3d008600081f1014a014c3e7817d00260a24039806d055a00841d683a502f201ba010c0a5035a00040f880530f9e025403a80c70022020c084819700e60c2c09f858d0bee23dc41188c300423354081806480df1f3c1c886f706fe1d8c3de894080af029400081f100260a241568057125a014a02bc0a5043d001e00981f1000201cc03680b701b20182000c1eb002601b406b80e5018e068c052811303e200043c587d1035a001c0be832701aa029408380750c4601cc0f8801f0ec2) (ReplayFast.packedGroup 6 0x163400981eb0bea00440408751004e3e343b688f911ee23ec5cb88c300a200d401582130e32014c4858a1b009a2862015c01303d6009c00b8011000e23bc67183f90055004e0f580070d26013c0108943006e004c12a8096806f07ac349804f0042250c33686af000e045430b82cb00220204019858d0eda1c6447c820f19210086003801d9b460f3400f401795f2035400e8d2103d6004404080070042005c05a803901d62d9401b4039816a01a401c4037802e008400880b5003a348404080eb01ea237c5e7803704aa012c25f4037810203646be86b3132228dc41f8aa4802f008400e8d2103d600440408f8d007e09540b68dcf008a03ac47388df00a22cd45b1803d186a162401b8e930e32005a01fc021003a34840f58011010200a447c88f7172e209401a8dcf0a96010201ac1bb01d500a638c8008804300740f580110102001c34981150c2e008405a8fcd11be2d8c00f83cd006a19b4357897501b20954066402183d61a4c003801f1b9e0f340b9821702c209542bd80351d6600fa00ec0d500b2004401080b5000207340f58081000e0e0401380eb11ce237c0288b3516c641fc31a8f8d120a00f400e8029186901660f580d5009f1a4c0038863003d008601080d4806f001c193825d00da1d82010c0371f1a00cc00081cd03d600440408007070203040dd83f901d6239c46f805116c6008401e8c3500ce1254256403d943601bc48e403783d6035400380c1003d00ce00890348057001c1ae832701020b5c72f83a31f1a33141328d1103a1006e00d82550a0e0342014c49500cd003612a8007064e1d840068087049619a402d8e54803700440408bfb0036038480e83530041006e11a8a4a8033248c00340179ad2281a008c007001f248c0f54007800e0352004ca1b030e2852003c0070f1600245c181ea8013001c0048011001e005c0048011000e1e2c2b88ead091e143401b84c5079a2c244b68331094a04dc2f94011800e07a40ec8207005500260038009001e004400bc71901d10046004800f0e5a00440848719005100463978009800e07a400c81d8800f00240f580170306001c0588011079a006c3498b83006a1de4336401b80ea044c0118139004e00cc0db4011802e00240f58183000e02c400886930e5a01d40838113031206b406f80ed00923b1402f888b111e152c4248879042232341de8607033a1cbc00080930985004600380170272008c083800903d602c408981ad00ea188c04d400783d6002400380110d262e0c647815c8023005c0018183004604e4008804f03d6001c00486d5043a0572003c017000600240d680df030607ac00d869317060574003817d061a0d0c01e888d11ee208c17881ef0ce219b41fa86f300d618041e78268807b005c06f8183000e05f4186800903d6006c5c1815d0d26000c12a8da700ea330401e83c700b2017439881b700ea060c1a181dd013e213c35788231e3d01763498641046627f465c810f1fea09746af821902850166001817d0686041c0d68bd501d9001e00481eb00362e0c0ae8693002e000c0d6818300ea001c02c8731023602640db864113fa18040d383cf198a171202cc009002e06b4001801b000e16340f58b8302ba01d4349810701da074c1f28d9101422f4419d88f901b201548278d050d5e3c441958d0b0352190468b401b802e000c0c180230272006c0be83430129006e00b8003001207ac36a815d0022008c09c8075035a041c34e801b00f6148200dc00903d6005c03a8011003604e406f818300ee06dc31587010e62046a00dc139014606b200bc01b03321c640f580590d3a002400b8a23142a2864102805d141201cc44688f911ee2e5c412873d0082189c314854b141a279c0b389cb015901ce02e800903d6016434e820504aa1d841858073079a02f40b34073944628241a18a19142a005c50686270e7a02a446f89c716c641542c4808504ba098c2838dcb055205646d284d880bb00240f580590d3a081450a801700ba07f45118a190c4e1cf446f8b63179e26146c88a5680bb00240f580590d3a081450c8017000e320c0fe8a230c4e1cf447388df166a2d8c0e0876f14221cc443f4059801207ac0c8815d00b22e0c36a80270e32005c50e8a190b0e28241a189090e6202d202cc00903d606440ae86d520b20d0c38c8009002e283450a84f90106035a02ac7710676058a003c2550dae057434687611e2208e408c8007022e12aa025c0f51b5202fc25e4043822202fc26184bd015603d200acda9060d002600a872f00320022018c719143628345088a190b3a20aa015c7cd0ae2143402a4009802a1cc401580090006060c018817d01da044c083804311f202cc03a40438226039c1bc403181da044c00181070ae207ac03a804b03ce340c03c400983d600542b880090a220f6446780f1097a029c05585f90bfa070c4d2819b045a1d82004c00903ce00c446f8b630e320162004c1e70062237c5b18009116500c60c980ea801307ac04e857100122e0c0398da70d26010c0f388b50b12097409882fb00ba185c03f822d006219b40f186af055a1dbc0759009209a02dc52f8b4b14d502de3a680e51696291a04ec1e7001222cc04e88f918962e5c73181df058e03aa04ec1e71f1a2d040cc874d042500260f585710012012e2888056801300540f5857100f2)) (q (ReplayFast.packedGroup 5 0xc04080df03d6002c0db8113000e1a4c00080ed00920044009817d01aa001408a802100ea185c4a186b509ea19b41fa88f911ee1b746258825047e376c83984050a6e04140818046802700240f58693000e0c9c1ae8d050ec2331400d4011802e0352005c00703d6248c0088007001607ac34e86411d061f3c2eb8289003e2ef40098b6f19020052008c007001607ac320828905ae0042009c0070f9e024405c4011800e1f3c0088b6f0d4607143ad4011800e1f3c0d5400b800e00240f5800b0076000a005c0d503d6002c00480ed009e004c09c810700ea002408989951d9a00640d6400b800e002c3e782890e5a07ac34e86410bae3a0c008801f003a005200fc0070f9e1a74836845516ad004600387cf0c82175c34e8011155d007639880b8802b001c144864d0f9e2ef45b7806110ea1d8c33f82610b71004600382890f9e051443a8e8304c2128c5b786f90119002e008800704e21cc406a8009023607ac001800100e204e40118081035a044c00383810026041c03a862300ca307412a88d116c60222000c73101aa002408d800103d601640db8081000606b400b858d001605f41a9897d11f226cc03a400b8012000c0d681eb002e1634003800b011e1a4c0408113064e074402a854b198a23f410188ad002a358c0b9810680371c940454009800e09c40044013809e009a004c8b301aa004c0f5800904aa367400d87310022005c38c8f988037002412a81eb002e0044009801d01a2136c04080010106006a00ec25503a2015c5bd85070085005e12a8007009e369c5b783cf047200b2004c0d515f2004c06980110102001c00e829b002e40d42c680050e32242c50d8d87001223e447b8bd1104a230c020853700a6154c07c80c90e6223bc40a80b5142228243ba8d890206030a00bc1eb000e004c00e8017002202043498021128619b4357802911ee2094020854b1b3a007a00ec0170022020400e8719140e279c6c380090c6e23e46258c591431007600b801303d6004404080070d26002c08a80b50c2e3f3446f8b6301b21abc33689430039005e0f58017009e009c398803080531cc406c4017800207ac02780270022020401987190012283447c84f9172e03aa009caf901aa004c00b81eb00220204003802904aa00dc068802b05963e3401e85890eda23e45cb8035079a373401c403d84aa09746d48157098500ae00881eb002e00a4015803784aa001c0b588ee805700a4008801303d6009c00b8255029a0342014c01303d600440408007006600ac1658029079a00e46e684fb0a9623dc4128040805300ac1658013002202040dd80eb11be2d8c014402b8066) (q (ReplayFast.packedGroup 3 0x23e403a8c4b0f0500360f58005000603540d6800b036e000408d8007070204e40068113010201c40088c350112163412a4011814a23e2006cb79000d00260068007064e1d8402a854b198a23dc0678e44800b0004005800700121f3c0f5869d000a009406a80af0e3200bc5114001800207ac00387cf0d3a01f2002c0070f9e002c5ac89550b062dba000c1eb0012001c06f8001015e006a000c1eb001206b408980810006000403880230272001407680110b1a01ec61a40118012000c09c802300e2002c0db811301aa032c12a88c31b9e234c6b08106800b002400180010272008c03881ad022601ec36d40018012) (ReplayFast.packedGroup 1 0xd18007001e001c13880d5000a06b400581b70002046c003800303d600340318693022a005c08980810c2e1634004817d12fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h58 h90 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3670,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨Z592,Z3900,Z592,Z592⟩,(R (R Z1476 u89 89) u125 125),Z2250,Z2903⟩,⟨⟨Z778,Z3978,Z778,Z778⟩,Z1587,Z2378,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1073 6),(R Z4061 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1874 u5 5),Z2652⟩,⟨⟨Z427,Z3749,Z427,Z427⟩,⟨(R (R Z1346 u25 25) u59 59),Z4125,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2049,Z2792⟩,⟨⟨(R u6 Z635 6),Z3920,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1506,Z2271,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z872,Z3996,Z872,Z872⟩,Z1628,Z2398,Z3275⟩⟩,⟨⟨⟨Z188,Z3545,Z188,Z188⟩,⟨(R u7 Z1113 7),Z4077,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,⟨Z1385,(R Z4141 u115 115),Z1385,Z1385⟩,(R (R Z2167 u105 105) u122 122),Z2819⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,Z1537,(R (R Z2323 u105 105) u125 125),(R u123 Z3084 123)⟩,⟨⟨Z925,Z4013,Z925,Z925⟩,Z1722,Z2430,Z3297⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),Z4093,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1958,Z2716⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,⟨Z1420,(R Z4157 u115 115),Z1420,Z1420⟩,Z2226,Z2859⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1563,Z2358,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z994,Z4029,Z994,Z994⟩,Z1751,Z2469,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,(R Z4049 u90 90),Z1045,Z1045⟩,Z1842,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3716,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1207,Z4113,Z1207,Z1207⟩,Z2011,Z2779⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),Z2255,Z2907⟩,⟨⟨Z787,Z3982,Z787,Z787⟩,Z1609,Z2382,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1086 70),Z4065,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,Z2656⟩,⟨⟨Z454,Z3760,Z454,Z454⟩,⟨(R u123 Z1366 123),Z4129,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z2060,Z2797⟩,⟨⟨(R u6 Z648 6),Z3926,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,Z2278,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z892 u90 90),Z4000,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1637,Z2411,Z3279⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨Z504,Z3809,Z504,Z504⟩,⟨Z1389,Z4145,Z1389,Z1389⟩,Z2179,Z2824⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1541,(R (R Z2328 u105 105) u125 125),(R u123 Z3088 123)⟩,⟨⟨(R Z949 u115 115),Z4017,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1730,Z2435,Z3302⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1172,Z4097,Z1172,Z1172⟩,(R u7 Z1971 7),Z2736⟩,⟨⟨Z568,Z3863,Z568,Z568⟩,⟨(R Z1424 u90 90),Z4161,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2230,Z2883⟩,⟨⟨Z745,Z3966,Z745,Z745⟩,Z1570,Z2362,Z3221⟩,⟨⟨Z1001,Z4033,Z1001,Z1001⟩,Z1760,Z2482,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),(R Z4053 u90 90),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1849,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3722,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1214,(R Z4117 u115 115),Z1214,Z1214⟩,Z2023,Z2783⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1484,Z2262,Z2911⟩,⟨⟨(R u1 Z795 1),Z3986,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1616,Z2387,Z3267⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,Z2660⟩,⟨⟨(R Z472 u90 90),Z3764,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1377,Z4133,Z1377,Z1377⟩,Z2117,Z2807⟩,⟨⟨(R u70 Z667 70),Z3932,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1528 u90 90),(R Z2298 u41 41),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z902,(R Z4004 u115 115),Z902,Z902⟩,(R u1 Z1653 1),Z2415,Z3283⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1142 71),Z4085,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1941 70),(R Z2694 u115 115)⟩,⟨⟨Z526,Z3826,Z526,Z526⟩,⟨Z1393,Z4149,Z1393,Z1393⟩,(R Z2195 u59 59),Z2840⟩,⟨⟨(R u71 Z714 71),Z3954,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,Z2332,Z3158⟩,⟨⟨Z961,Z4021,Z961,Z961⟩,Z1741,Z2458,Z3306⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3627,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1184,Z4101,Z1184,Z1184⟩,Z1979,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,⟨(R (R Z1450 u25 25) u61 61),Z4165,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2234,Z2889⟩,⟨⟨Z752,Z3970,Z752,Z752⟩,Z1575,Z2367,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z1013,Z4037,Z1013,Z1013⟩,Z1783,Z2486,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1063 6),(R (R Z4057 u90 90) u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1857,Z2648⟩,⟨⟨(R u65 Z405 65),Z3737,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1290 u25 25),Z4121,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2038,Z2787⟩,⟨⟨Z625,Z3916,Z625,Z625⟩,Z1488,Z2266,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z830 65),Z3992,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1621,Z2392,Z3271⟩⟩,⟨⟨⟨Z162,Z3512,Z162,Z162⟩,⟨(R u70 Z1102 70),Z4073,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),Z2666⟩,⟨⟨Z481,Z3787,Z481,Z481⟩,⟨Z1381,Z4137,Z1381,Z1381⟩,Z2158,Z2813⟩,⟨⟨(R u70 Z674 70),Z3937,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1533 u90 90),Z2304,(R u58 Z3067 58)⟩,⟨⟨Z913,Z4009,Z913,Z913⟩,(R u65 Z1679 65),Z2420,Z3293⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),Z4089,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1949 70),(R Z2698 u115 115)⟩,⟨⟨Z551,Z3830,Z551,Z551⟩,⟨Z1408,(R Z4153 u115 115),Z1408,Z1408⟩,(R Z2218 u105 105),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3958,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1553,Z2342,Z3200⟩,⟨⟨Z977,Z4025,Z977,Z977⟩,Z1745,Z2464,Z3310⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1191,Z4105,Z1191,Z1191⟩,(R u71 Z1994 71),Z2755⟩,⟨⟨Z580,Z3883,Z580,Z580⟩,Z1456,Z2240,Z2896⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1583,Z2372,(R u123 Z3242 123)⟩,⟨⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1820,Z2579,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z4046,Z1039,Z1039⟩,Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3686,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1200,Z4110,Z1200,Z1200⟩,(R u71 Z2003 71),Z2764⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,(R (R Z1477 u89 89) u125 125),Z2251,Z2904⟩,⟨⟨Z781,Z3979,Z781,Z781⟩,Z1595,Z2379,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3458,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1074 6),(R Z4062 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),Z2653⟩,⟨⟨Z433,Z3756,Z433,Z433⟩,⟨(R Z1347 u59 59),(R Z4126 u115 115),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2051,Z2793⟩,⟨⟨(R u6 Z641 6),Z3922,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1509,Z2272,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,Z1634,Z2399,Z3276⟩⟩,⟨⟨⟨Z189,Z3546,Z189,Z189⟩,⟨(R u7 Z1116 7),Z4078,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),Z2687⟩,⟨⟨Z495,Z3803,Z495,Z495⟩,⟨Z1386,Z4142,Z1386,Z1386⟩,(R (R Z2168 u105 105) u122 122),Z2820⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1538,(R (R Z2325 u105 105) u125 125),(R u123 Z3085 123)⟩,⟨⟨Z926,Z4014,Z926,Z926⟩,Z1724,Z2432,Z3298⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1158,Z4094,Z1158,Z1158⟩,(R u7 Z1962 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,⟨Z1421,Z4158,Z1421,Z1421⟩,Z2227,Z2878⟩,⟨⟨(R u71 Z732 71),Z3963,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1564,Z2359,(R Z3210 u122 122)⟩,⟨⟨Z998,Z4030,Z998,Z998⟩,Z1752,Z2476,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R Z4050 u90 90),Z1048,Z1048⟩,Z1846,Z2613⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3718,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1210,Z4114,Z1210,Z1210⟩,Z2016,Z2780⟩,⟨⟨Z610,(R Z3907 u90 90),Z610,Z610⟩,Z1481,Z2257,Z2908⟩,⟨⟨Z789,(R Z3983 u90 90),Z789,Z789⟩,Z1610,Z2383,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1089 70),Z4066,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,Z2657⟩,⟨⟨Z460,Z3761,Z460,Z460⟩,⟨(R Z1369 u89 89),Z4130,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2061,Z2802⟩,⟨⟨Z656,(R Z3927 u115 115),Z656,Z656⟩,Z1517,Z2285,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z896 u90 90),Z4001,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1638,Z2412,Z3280⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4082,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,⟨Z1390,Z4146,Z1390,Z1390⟩,(R (R Z2191 u41 41) u59 59),Z2834⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1543,Z2329,Z3095⟩,⟨⟨(R Z950 u115 115),Z4018,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1731,Z2450,Z3303⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3617,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,(R u7 Z1974 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z570,Z3864,Z570,Z570⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,Z2231,Z2884⟩,⟨⟨Z746,(R Z3967 u115 115),Z746,Z746⟩,Z1571,Z2363,Z3231⟩,⟨⟨Z1002,Z4034,Z1002,Z1002⟩,Z1763,Z2483,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3405,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1056 u69 69),(R Z4054 u90 90),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1850,(R Z2619 u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3724,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1215,Z4118,Z1215,Z1215⟩,Z2025,Z2784⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1485,Z2263,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u1 Z804 1),Z3989,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1617,Z2388,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,Z2661⟩,⟨⟨Z474,Z3778,Z474,Z474⟩,⟨Z1378,(R Z4134 u115 115),Z1378,Z1378⟩,(R Z2139 u41 41),Z2808⟩,⟨⟨(R u70 Z668 70),Z3933,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1529 u90 90),(R (R Z2299 u41 41) u61 61),(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z905,Z4006,Z905,Z905⟩,(R (R Z1661 u41 41) u49 49),Z2416,Z3284⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1944 70),(R Z2695 u115 115)⟩,⟨⟨Z527,Z3827,Z527,Z527⟩,⟨Z1394,Z4150,Z1394,Z1394⟩,(R (R Z2196 u41 41) u59 59),Z2841⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,Z2333,(R u58 Z3175 58)⟩,⟨⟨Z973,Z4022,Z973,Z973⟩,Z1742,Z2459,Z3307⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1186,Z4102,Z1186,Z1186⟩,(R u71 Z1988 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,⟨(R (R Z1451 u25 25) u61 61),Z4166,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2235,Z2890⟩,⟨⟨Z755,Z3971,Z755,Z755⟩,Z1576,Z2368,(R Z3235 u61 61)⟩,⟨⟨Z1019,Z4038,Z1019,Z1019⟩,(R Z1795 u115 115),Z2487,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),(R Z4058 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1860,Z2649⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3739,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1322,Z4122,Z1322,Z1322⟩,Z2042,Z2788⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1492,Z2267,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3993,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1622,Z2393,Z3272⟩⟩,⟨⟨⟨Z163,Z3515,Z163,Z163⟩,⟨(R u70 Z1103 70),Z4074,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1905,Z2667⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,⟨Z1382,Z4138,Z1382,Z1382⟩,Z2161,Z2814⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2306,(R u58 Z3068 58)⟩,⟨⟨Z916,Z4010,Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),Z2421,Z3294⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z4090,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨Z552,Z3832,Z552,Z552⟩,⟨Z1411,(R Z4154 u115 115),Z1411,Z1411⟩,Z2223,(R Z2854 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1559,Z2354,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z981,(R Z4026 u115 115),Z981,Z981⟩,Z1746,Z2465,Z3311⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1193,Z4106,Z1193,Z1193⟩,(R u71 Z1997 71),Z2756⟩,⟨⟨Z583,Z3884,Z583,Z583⟩,Z1457,Z2241,Z2899⟩,⟨⟨Z772,Z3975,Z772,Z772⟩,Z1584,Z2374,(R u123 Z3243 123)⟩,⟨⟨Z1032,(R Z4042 u115 115),Z1032,Z1032⟩,Z1823,Z2580,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,Z1839,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1202,Z4111,Z1202,Z1202⟩,(R u71 Z2004 71),Z2765⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,(R Z1478 u125 125),Z2252,Z2905⟩,⟨⟨Z784,Z3980,Z784,Z784⟩,Z1597,Z2380,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1076 6),Z4063,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1880,Z2654⟩,⟨⟨Z437,Z3758,Z437,Z437⟩,⟨Z1353,Z4127,Z1353,Z1353⟩,Z2054,Z2794⟩,⟨⟨(R u6 Z642 6),Z3923,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1510,Z2274,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1635,Z2409,Z3277⟩⟩,⟨⟨⟨Z190,Z3550,Z190,Z190⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),Z2688⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,⟨Z1387,Z4143,Z1387,Z1387⟩,(R Z2169 u122 122),Z2821⟩,⟨⟨(R u7 Z688 7),(R Z3947 u90 90),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1539,(R Z2326 u125 125),(R u123 Z3086 123)⟩,⟨⟨Z935,Z4015,Z935,Z935⟩,Z1725,Z2433,Z3299⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,(R u7 Z1965 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,⟨(R Z1422 u90 90),Z4159,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2228,Z2880⟩,⟨⟨Z735,Z3964,Z735,Z735⟩,Z1565,Z2360,Z3211⟩,⟨⟨Z999,Z4031,Z999,Z999⟩,Z1754,Z2478,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1051 u69 69),(R Z4051 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1847,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3719,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1212,Z4115,Z1212,Z1212⟩,Z2019,Z2781⟩,⟨⟨Z612,(R Z3908 u90 90),Z612,Z612⟩,Z1482,Z2260,Z2909⟩,⟨⟨Z790,(R Z3984 u90 90),Z790,Z790⟩,Z1612,Z2385,Z3265⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1091 70),Z4067,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,Z2658⟩,⟨⟨(R Z468 u90 90),Z3762,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1375,Z4131,Z1375,Z1375⟩,Z2062,Z2805⟩,⟨⟨(R u70 Z661 70),(R Z3928 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2291,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z897 u90 90),Z4002,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1639,Z2413,Z3281⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨Z510,Z3817,Z510,Z510⟩,⟨Z1391,(R Z4147 u115 115),Z1391,Z1391⟩,(R (R Z2193 u41 41) u59 59),Z2835⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1544,Z2330,Z3098⟩,⟨⟨Z951,Z4019,Z951,Z951⟩,Z1733,Z2456,Z3304⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,(R u7 Z1976 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,⟨Z1430,Z4163,Z1430,Z1430⟩,Z2232,Z2885⟩,⟨⟨Z749,(R Z3968 u115 115),Z749,Z749⟩,Z1572,Z2365,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z1003,Z4035,Z1003,Z1003⟩,Z1773,Z2484,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3422,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,(R Z4055 u90 90),Z1057,Z1057⟩,Z1851,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3733,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1281,Z4119,Z1281,Z1281⟩,Z2028,Z2785⟩,⟨⟨Z619,Z3914,Z619,Z619⟩,Z1486,Z2264,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z821 65),Z3990,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1618,Z2389,Z3269⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨(R u70 Z1099 70),(R Z4071 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1895,Z2664⟩,⟨⟨Z475,Z3784,Z475,Z475⟩,⟨Z1379,Z4135,Z1379,Z1379⟩,Z2154,Z2811⟩,⟨⟨(R u70 Z670 70),Z3934,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1530 u90 90),(R (R Z2301 u41 41) u61 61),Z3052⟩,⟨⟨Z907,Z4007,Z907,Z907⟩,(R u65 Z1670 65),Z2418,Z3291⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3578,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1946 70),(R Z2696 u115 115)⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,⟨Z1395,Z4151,Z1395,Z1395⟩,(R u123 Z2202 123),Z2846⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,Z2340,Z3198⟩,⟨⟨Z975,Z4023,Z975,Z975⟩,Z1743,Z2460,Z3308⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1189,Z4103,Z1189,Z1189⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨Z578,Z3881,Z578,Z578⟩,⟨(R (R Z1453 u25 25) u61 61),Z4167,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2236,Z2891⟩,⟨⟨Z758,Z3972,Z758,Z758⟩,Z1581,Z2369,(R Z3236 u59 59)⟩,⟨⟨Z1022,Z4039,Z1022,Z1022⟩,(R Z1798 u115 115),Z2541,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1069 6),(R Z4059 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1866,Z2650⟩,⟨⟨Z421,Z3741,Z421,Z421⟩,⟨(R (R Z1344 u25 25) u59 59),Z4123,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2045,Z2790⟩,⟨⟨(R Z630 u69 69),Z3918,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1493,Z2268,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,Z1623,Z2394,Z3273⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨Z1105,Z4075,Z1105,Z1105⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨Z487,Z3791,Z487,Z487⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,(R (R Z2164 u105 105) u122 122),Z2815⟩,⟨⟨(R u70 Z677 70),Z3940,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1535,Z2311,(R Z3077 u59 59)⟩,⟨⟨Z919,Z4011,Z919,Z919⟩,Z1693,Z2422,Z3295⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3596,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),Z4091,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1951 70),Z2703⟩,⟨⟨Z553,Z3854,Z553,Z553⟩,⟨Z1418,(R Z4155 u115 115),Z1418,Z1418⟩,Z2224,(R Z2857 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1561,Z2356,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z984,Z4027,Z984,Z984⟩,Z1748,Z2466,Z3314⟩⟩,⟨⟨⟨Z315,Z3661,Z315,Z315⟩,⟨Z1194,(R Z4107 u115 115),Z1194,Z1194⟩,(R u71 Z1999 71),Z2757⟩,⟨⟨Z584,Z3885,Z584,Z584⟩,Z1462,Z2242,Z2901⟩,⟨⟨Z775,Z3976,Z775,Z775⟩,Z1585,Z2376,(R u123 Z3244 123)⟩,⟨⟨Z1034,Z4043,Z1034,Z1034⟩,Z1824,Z2583,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1043,(R Z4048 u90 90),Z1043,Z1043⟩,Z1841,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1204,Z4112,Z1204,Z1204⟩,Z2005,Z2778⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2253,Z2906⟩,⟨⟨Z786,Z3981,Z786,Z786⟩,Z1598,Z2381,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3470,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1077 6),Z4064,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1881,Z2655⟩,⟨⟨Z451,Z3759,Z451,Z451⟩,⟨Z1365,Z4128,Z1365,Z1365⟩,Z2059,Z2796⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1511,Z2276,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z884,Z3999,Z884,Z884⟩,Z1636,Z2410,Z3278⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨Z503,Z3806,Z503,Z503⟩,⟨Z1388,Z4144,Z1388,Z1388⟩,Z2170,Z2823⟩,⟨⟨(R u7 Z694 7),(R Z3948 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1540,(R (R Z2327 u105 105) u125 125),(R u123 Z3087 123)⟩,⟨⟨(R Z948 u115 115),(R Z4016 u90 90),(R Z948 u115 115),(R Z948 u115 115)⟩,Z1727,Z2434,Z3301⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1170,(R Z4096 u115 115),Z1170,Z1170⟩,(R u7 Z1967 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,⟨(R Z1423 u90 90),Z4160,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2229,Z2881⟩,⟨⟨Z739,Z3965,Z739,Z739⟩,Z1569,Z2361,Z3220⟩,⟨⟨Z1000,(R Z4032 u90 90),Z1000,Z1000⟩,Z1758,Z2480,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),(R Z4052 u90 90),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1848,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z368,Z3721,Z368,Z368⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,Z2022,Z2782⟩,⟨⟨Z613,Z3909,Z613,Z613⟩,Z1483,Z2261,Z2910⟩,⟨⟨Z792,Z3985,Z792,Z792⟩,Z1613,Z2386,Z3266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,Z2659⟩,⟨⟨(R Z471 u90 90),Z3763,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1376,Z4132,Z1376,Z1376⟩,Z2063,Z2806⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z898,(R Z4003 u115 115),Z898,Z898⟩,Z1640,Z2414,Z3282⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1139 71),(R Z4084 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1940 70),Z2693⟩,⟨⟨Z525,Z3823,Z525,Z525⟩,⟨Z1392,Z4148,Z1392,Z1392⟩,(R (R Z2194 u41 41) u59 59),Z2836⟩,⟨⟨Z709,Z3953,Z709,Z709⟩,Z1545,Z2331,(R Z3104 u122 122)⟩,⟨⟨Z957,Z4020,Z957,Z957⟩,Z1736,Z2457,Z3305⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1181,Z4100,Z1181,Z1181⟩,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨Z575,Z3868,Z575,Z575⟩,⟨Z1442,Z4164,Z1442,Z1442⟩,Z2233,Z2888⟩,⟨⟨Z751,Z3969,Z751,Z751⟩,Z1573,Z2366,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z1004,Z4036,Z1004,Z1004⟩,Z1774,Z2485,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1060 6),(R Z4056 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,Z2647⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u58 Z1287 58),Z4120,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z2034,Z2786⟩,⟨⟨Z622,Z3915,Z622,Z622⟩,Z1487,Z2265,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1620,Z2390,Z3270⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R u70 Z1100 70),Z4072,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,⟨Z1380,Z4136,Z1380,Z1380⟩,Z2156,Z2812⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1532 u90 90),(R (R Z2302 u41 41) u61 61),(R u58 Z3064 58)⟩,⟨⟨Z911,Z4008,Z911,Z911⟩,(R u65 Z1673 65),Z2419,Z3292⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1947 70),(R Z2697 u115 115)⟩,⟨⟨Z550,Z3829,Z550,Z550⟩,⟨Z1406,Z4152,Z1406,Z1406⟩,Z2203,Z2847⟩,⟨⟨(R u71 Z721 71),Z3957,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1550,Z2341,Z3199⟩,⟨⟨Z976,Z4024,Z976,Z976⟩,Z1744,Z2461,Z3309⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1190,Z4104,Z1190,Z1190⟩,(R u71 Z1993 71),Z2754⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,(R (R Z1454 u25 25) u61 61),Z2239,Z2892⟩,⟨⟨Z760,Z3973,Z760,Z760⟩,Z1582,Z2371,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z1025 u5 5),Z4040,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,(R Z2564 u49 49),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1071 6),(R Z4060 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1869,Z2651⟩,⟨⟨Z424,Z3742,Z424,Z424⟩,⟨(R (R Z1345 u25 25) u59 59),Z4124,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2048,Z2791⟩,⟨⟨Z633,Z3919,Z633,Z633⟩,Z1494,Z2269,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z868,Z3995,Z868,Z868⟩,Z1626,Z2395,Z3274⟩⟩,⟨⟨⟨Z187,Z3525,Z187,Z187⟩,⟨Z1110,Z4076,Z1110,Z1110⟩,(R u6 Z1914 6),Z2685⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,⟨Z1384,Z4140,Z1384,Z1384⟩,(R (R Z2166 u105 105) u122 122),Z2817⟩,⟨⟨(R u70 Z679 70),Z3943,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1536,Z2317,(R u123 Z3083 123)⟩,⟨⟨Z921,Z4012,Z921,Z921⟩,Z1721,Z2424,Z3296⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3602,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),Z4092,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1952,Z2710⟩,⟨⟨Z554,Z3858,Z554,Z554⟩,⟨Z1419,(R Z4156 u115 115),Z1419,Z1419⟩,Z2225,(R Z2858 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1562,Z2357,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z986,Z4028,Z986,Z986⟩,Z1749,Z2467,Z3315⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3668,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1196,Z4108,Z1196,Z1196⟩,(R u71 Z2000 71),Z2758⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,Z1468,Z2243,Z2902⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,Z1586,Z2377,Z3246⟩,⟨⟨Z1035,Z4044,Z1035,Z1035⟩,Z1828,Z2586,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
