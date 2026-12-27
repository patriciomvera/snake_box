import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192090831) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 3440993) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 136353804124246) (lf 69823216705583) (lf 69823216705583)) (lf 66526426767385)) (node (node (lf 1695879) (lf 8658034745) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 84628054252196339615170568) (lf 141304224686305) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497287824) (lf 15301640209) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 141302345490649)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594024) (lf 109963377180726) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750412361) (lf 132506789388489))) (node (node (node (lf 565253) (lf 8855513644349823500462) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866527) (lf 138553498501216) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930377)) (node (node (lf 1812111379) (lf 68726792364093) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 12885426183) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 9298167940976811278492)) (node (node (lf 7969714099905612644488) (lf 3260675) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 100065759117336) (lf 105015777091735) (lf 105015777091735)) (lf 129207314784459) (lf 59930430971973)) (node (node (lf 1318945) (lf 3277113) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 119859250413626) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 59930564976683))) (node (node (node (lf 79791760533807327459983364) (lf 141303419314353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 3473789) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228420168508112928) (lf 139653681234026) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 12765570287955624935450)) (node (node (lf 86321931657363) (lf 8523604031) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 15704342535) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 140202833862875)) (node (node (lf 102814874558611) (lf 3162383) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 7315497029) (lf 7449927719)) (node (node (lf 123708011454617) (lf 3424579) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 128655746220096) (lf 68723570810909) (lf 68723570810909)) (lf 14295802005) (lf 68726792478797))) (node (node (node (lf 1679493) (lf 1876149) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 12214902838) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 53332555816989)) (node (node (lf 100615582834835) (lf 70927023808577) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 12214255633) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147973) (lf 9371954918370892693662)) (node (node (lf 6241394717) (lf 3244315) (lf 6241394717) (lf 6241394717)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 57731273269289)) (node (node (lf 29140078338083) (lf 3473749) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100905971869) (lf 117661971955796) (lf 139100905971869) (lf 139100905971869)) (lf 66526426882133) (lf 132507057823917)))) (node (node (node (node (lf 1597573) (lf 132507192058031) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 3391845) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405487) (lf 125358956118106) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764505)) (node (node (lf 927837191354318982) (lf 17249018073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 84122774184073) (lf 141303956250817) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387141674337476644) (lf 15704342545) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 50032947060803) (lf 141302345474265)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 136905372803273))) (node (node (node (lf 1613957) (lf 141303419363565) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751548590) (lf 16107995236) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9150593986187843240136)) (node (node (lf 10403111059) (lf 14020102025498287898684) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 14227767303) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 53332690034775)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168982) (lf 116558433779736) (lf 104465954168982) (lf 104465954168982)) (lf 129207314768067) (lf 1603340847951945764)) (node (node (lf 53330676293661) (lf 3506491) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 128655343566906) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122756) (lf 1630363545428901930))) (node (node (node (lf 7379382255801213173892) (lf 8892402629997261095088) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691389105) (lf 138555109113976) (lf 106115691389105) (lf 106115691389105)) (lf 122610379350171)) (node (node (lf 117110136283283) (lf 141304358756543) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 16643981319) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 123710025162911)) (node (node (lf 120407194820755) (lf 3293455) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023605) (lf 116559507521576) (lf 66524816023605) (lf 66524816023605)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 8265006124671624741008) (lf 3408201) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472891) (lf 139650862661696) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881991) (lf 13429720636300764741676))) (node (node (node (lf 918828892453732484) (lf 991335) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747504683) (lf 14228168788) (lf 32438747504683) (lf 32438747504683)) (lf 5033730115) (lf 53332555767885)) (node (node (lf 118209782161559) (lf 70926889394241) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 12885426193) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 53332690018337)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 66527500509225)) (node (node (lf 55528357437477) (lf 3408215) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 126458065109076) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287348761) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3539301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372703) (lf 136354072559706) (lf 106115691372703) (lf 106115691372703)) (lf 136903762043081)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 11274616839) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 123709890928797)) (node (node (lf 119307280507017) (lf 9482770506747171569856) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608667668) (lf 16643981329) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979607107) (lf 141302345441441)) (node (node (lf 14966595743) (lf 3391797) (lf 14966595743) (lf 14966595743)) (node (lf 1414163272302936090) (lf 16107618358) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123709085556937) (lf 9150666052579048063176))) (node (node (node (lf 581639) (lf 132507192074417) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 3506553) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371806279240076607646) (lf 128658296356966) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9150593986187843141784)) (node (node (lf 46730922074131) (lf 16980484317) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 14630469639) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 125354526933016) (lf 1515577) (lf 1515577)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 87046201075363972919820304) (lf 3309887) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (lf 12544200349672429617172) (lf 130857723322538))) (node (node (node (lf 630801) (lf 2072825) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 1187845) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171361) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 140754602934462) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 17046683655) (lf 12819226795) (lf 12819226795)) (lf 57729259970569) (lf 140202699612375)) (node (node (lf 981871590655615122) (lf 3211543) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953443865) (lf 125355600674856) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 1306066984232058915) (lf 3162443) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 139100906021037) (lf 123158724870216) (lf 139100906021037) (lf 139100906021037)) (lf 122060287959238) (lf 132507057873101))) (node (node (node (lf 385055) (lf 1040471) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 15033475168) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 118209782210711) (lf 141304359002337) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 14227767313) (lf 132504104607919) (lf 132504104607919)) (lf 114912455598217) (lf 106390194929471084095537184)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 126455917625396) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 88255274378863047984037892) (lf 3391835) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 138552693194836) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769429) (lf 69826438324327)))) (node (node (node (node (lf 1089541) (lf 140203773452495) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3457387) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309487) (lf 126458870415456) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930389)) (node (node (lf 1450129) (lf 1153058409375531192) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 12214255623) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 139103053717661)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 12819095703) (lf 3522869) (lf 12819095703) (lf 12819095703)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (lf 8265082710607389065360) (lf 9150666052578913616040))) (node (node (node (lf 1630343) (lf 132507057856689) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3375485) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96716463925156082222497824) (lf 139653412798566) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 51133398212635)) (node (node (lf 46732801155093) (lf 8658083951) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 15301640199) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3244301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 136349643374616) (lf 66524279136309) (lf 66524279136309)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 123708011454623) (lf 3473729) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 14564368533) (lf 1941613))) (node (node (node (lf 1417361) (lf 2072805) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 106115288670369) (lf 122060489179290)) (node (node (lf 7822230220957885309060) (lf 70927023841401) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 11274616849) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877768) (lf 140202699579599)) (node (node (lf 4093878299) (lf 3424537) (lf 4093878299) (lf 4093878299)) (node (lf 94300641436780481776779288) (lf 136350717116456) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906611405) (lf 57731273498697)) (node (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472885) (lf 16107765832) (lf 139101174472885) (lf 139101174472885)) (lf 122060220711062) (lf 139104127639757))) (node (node (node (lf 1433745) (lf 712759) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 15436128358) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 105181121531399715726917660)) (node (node (lf 7896026205551422750854) (lf 141304358969537) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 14630469649) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 123710025212113)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 138550545711156) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 136904835915977)) (node (node (lf 125906229436579) (lf 3342685) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823350956087) (lf 125358687682646) (lf 69823350956087) (lf 69823350956087)) (lf 66526426865689) (lf 69826438324271))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192090799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 3490145) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 138552827412566) (lf 69823216705567) (lf 69823216705567)) (lf 123709622509781)) (node (node (lf 1433759) (lf 8120901689) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 16644087928) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 84628054252200188107210760) (lf 141304224686273) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 15302008932) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 141302345490641)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 116560447045686) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 53331750395977) (lf 132506789388457))) (node (node (node (lf 1122437) (lf 9372026984762365821102) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3482023) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833775) (lf 139653010145376) (lf 140200551833775) (lf 140200551833775)) (lf 123709622395033)) (node (node (lf 1812127763) (lf 1711438235534458972) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 12886007872) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 9298154428528259072156)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 102264782405656) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 57731139018789)) (node (node (lf 35736342749209) (lf 3359035) (lf 35736342749209) (lf 35736342749209)) (node (lf 103366643761306) (lf 123157785346106) (lf 103366643761306) (lf 103366643761306)) (lf 51133264076869) (lf 1630363545496281162))) (node (node (node (lf 79791760605864921497911300) (lf 132506789224625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 3506557) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691421873) (lf 16644964472) (lf 106115691421873) (lf 106115691421873)) (lf 1558296054712582170)) (node (node (lf 99516071190675) (lf 14093889002892771967038) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 15704580202) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3211535) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136281) (lf 102265856147496) (lf 66524279136281) (lf 66524279136281)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 7084274890716363292816) (lf 3457347) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187765) (lf 16107700288) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 1417373) (lf 1745077) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 12483338298) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 118207768879251) (lf 70927023611969) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 12215001142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 110514274869385) (lf 9371950412022486253726)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719529) (lf 105565196386356) (lf 106115288719529) (lf 106115288719529)) (lf 6376005711) (lf 66527500738633)) (node (node (lf 55528357404707) (lf 3490133) (lf 55528357404707) (lf 55528357404707)) (node (lf 7084401006900703232156) (lf 119860995244116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 48934106603545) (lf 139104396091597)))) (node (node (node (node (lf 1204359) (lf 140203907735759) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3424613) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405471) (lf 126458467762266) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509769)) (node (node (lf 1187857) (lf 17249018041) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 1187975) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 139103053766813)) (node (node (lf 119307280507029) (lf 141303956119745) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476628) (lf 15704662122) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 58829979623499) (lf 123709890896033)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399019) (lf 125356540198966) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573321) (lf 136905372803241))) (node (node (node (lf 73735) (lf 132507192107217) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 3424633) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9371810785588751548574) (lf 136354743648356) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8265118743802991411352)) (node (node (lf 84672462880915) (lf 1711436585126035516) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 14228185172) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 53332690034767)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 101167352037526) (lf 117657945423896) (lf 101167352037526) (lf 101167352037526)) (lf 981897982156300482) (lf 1603338648727093284)) (node (node (lf 53330676293657) (lf 3522875) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311931) (lf 16107651130) (lf 68723839311931) (lf 68723839311931)) (lf 1531274456747122708) (lf 131407546245323))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107209818288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 3408255) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 16644104312) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 140202833862863)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638497305) (lf 117659019165736) (lf 31339638497305) (lf 31339638497305)) (lf 14832738507) (lf 130857454854342)) (node (node (lf 1335331) (lf 3424585) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 116561655005256) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943) (lf 13429788191944442740780))) (node (node (node (lf 253969) (lf 991319) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 14362001413) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 68725987057749)) (node (node (lf 100615985488019) (lf 70926620958785) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 12886089792) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 53332555735073)) (node (node (lf 10537361557) (lf 3359011) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297257) (lf 119858847760436) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 3424599) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 128657088397396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426882121) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3359083) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117047) (lf 138553095848026) (lf 140200686117047) (lf 140200686117047)) (lf 119311441666201)) (node (node (lf 663569) (lf 141303956185305) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 11275395112) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 139103322218701)) (node (node (lf 119309428007063) (lf 9482770506746634698944) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447589) (lf 16644186232) (lf 103916265447589) (lf 103916265447589)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 10671579287) (lf 3424565) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814563866) (lf 136351656640566) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132505178579145) (lf 9150666052579048063144))) (node (node (node (lf 1122439) (lf 141303419363537) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 3539321) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 16108011622) (lf 1581121) (lf 1581121)) (lf 9150593986187708924056)) (node (node (lf 46732801122323) (lf 16980353213) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 14630838362) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3227913) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 126454038577176) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 15638241477)) (node (node (lf 123705863954589) (lf 3350935) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860077) (lf 109964048269376) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237829) (lf 1071986469458493610))) (node (node (node (lf 630813) (lf 2040037) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 1089553) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 122060556427418)) (node (node (lf 7822122132367603810436) (lf 1153061708313116862) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 17046757502) (lf 16040452267) (lf 16040452267)) (lf 57729796874249) (lf 122610245099679)) (node (node (lf 981886983952629915) (lf 3227927) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023593) (lf 126455112319016) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 11208532131) (lf 3490125) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 125357748158536) (lf 139100906021021) (lf 139100906021021)) (lf 122060287959190) (lf 132507057873069))) (node (node (node (lf 647199) (lf 1040439) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 15301640197) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 6715326495144419672198) (lf 141304359002305) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 14228267092) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 106390194929471084095471648)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 128654940913716) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 95119098552483) (lf 3440987) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356244527) (lf 139652204838996) (lf 35738356244527) (lf 35738356244527)) (lf 53332287332377) (lf 61030076833871)))) (node (node (node (node (lf 73733) (lf 140203773452463) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3309933) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911309471) (lf 128657893703776) (lf 105015911309471) (lf 105015911309471)) (lf 123709622493337)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 12214919222) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 9298167940976811344076)) (node (node (lf 119307817394313) (lf 3195139) (lf 119307817394313) (lf 119307817394313)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 3408183) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (lf 8855378520966094717072) (lf 1925227))) (node (node (node (lf 1122313) (lf 141303419347153) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3391869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788228421268288241712) (lf 16108044394) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 52232909840411)) (node (node (lf 46732801187861) (lf 8658083935) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 15301927012) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3260685) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953558569) (lf 138548666662936) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 1892455)) (node (node (lf 106113677893785) (lf 3506497) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311917) (lf 123158187999296) (lf 68723839311917) (lf 68723839311917)) (lf 14832804037) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 2072789) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 12080021509) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 1810525)) (node (node (lf 1237015) (lf 70927023841377) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 11275477032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485861384) (lf 140202699579551)) (node (node (lf 6241361947) (lf 3490073) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719541) (lf 138549740404776) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 136352864600136) (lf 139101174472877) (lf 139101174472877)) (lf 1777753) (lf 139104127639725))) (node (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 15704342533) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 123709890978005)) (node (node (lf 1253401) (lf 141304358904033) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 14630920282) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 141302345490653)) (node (node (lf 14832607389) (lf 3375401) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 139650057355316) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 136904835915945)) (node (node (lf 125905692598437) (lf 3318163) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956079) (lf 126458199326806) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769417) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 1204357) (lf 140203907735783) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 3514795) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96114251522628260181950494) (lf 139652339056726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 119311441764553)) (node (node (lf 1695903) (lf 13872528070709319761976) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 16912523388) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 84628054252200188107194376) (lf 141304224555201) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339638464533) (lf 15435874321) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3195179) (lf 2080595991) (lf 2080595991)) (node (lf 9150418326558640242840) (lf 117659958689846) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 12396576851988690042896) (lf 136904835899593))) (node (node (node (lf 1220741) (lf 9372026984762097385646) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833759) (lf 126459138850916) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930329)) (node (node (lf 10134659219) (lf 1711438235534458940) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 13422362631) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 9298167940976408625308)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 105563317338136) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 59930162274341)) (node (node (lf 53330676293663) (lf 3391803) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466155389082) (lf 125356808634426) (lf 104466155389082) (lf 104466155389082)) (lf 48933972254741) (lf 1630363545496281130))) (node (node (node (lf 110512261243017) (lf 9445818464107210014928) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 3539325) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 16913399932) (lf 106115691421857) (lf 106115691421857)) (lf 1558297154224209946)) (node (node (lf 117108257235091) (lf 141304358887647) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 1966087) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 123710025162959)) (node (node (lf 120409073885339) (lf 3244303) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953542185) (lf 105564391079976) (lf 35737953542185) (lf 35737953542185)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 8264866511433774596240) (lf 3490115) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187757) (lf 136352327729216) (lf 106115557187757) (lf 106115557187757)) (lf 1761367) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 1135043460841767092) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 12885991488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 68725718605909)) (node (node (lf 100615985504407) (lf 70926889590881) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 12482723857) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311039013063) (lf 1843297)) (node (node (lf 6241361941) (lf 3178785) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (lf 7449731147) (lf 66527500738601)) (node (node (lf 55528894275619) (lf 3539285) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 123159530176596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287348809) (lf 139104396091565)))) (node (node (node (node (lf 1335431) (lf 140203907735727) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3457381) (lf 56628003266595) (lf 56628003266595)) (node (lf 140200686117051) (lf 128657491050586) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930391)) (node (node (lf 139273) (lf 16712016089) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 10200743943) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112713432342723) (lf 123709890928845)) (node (node (lf 88520954929289) (lf 141303419248833) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387139475112755220) (lf 1966097) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 50033081278531) (lf 141302345474209)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371881812010) (lf 126456051843126) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178595529) (lf 132506789159081))) (node (node (node (lf 188423) (lf 141303419363561) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 3449251) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751483038) (lf 138553766936676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150593986187843240088)) (node (node (lf 1220629) (lf 14020102025498287898684) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 14362001415) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 69825498701915)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096552431766) (lf 119856968712216) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053955576194228418) (lf 1603340847750348836)) (node (node (lf 87045020344130017658339344) (lf 3244351) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064504365) (lf 136351925076026) (lf 33539064504365) (lf 33539064504365)) (lf 1531272257522401300) (lf 131407411765419))) (node (node (node (lf 237585) (lf 9445818464106941382832) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 1089543) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744801) (lf 139654889193596) (lf 141300197744801) (lf 141300197744801)) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 140754603065566) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 16912449543) (lf 16040468655) (lf 16040468655)) (lf 57730333745223) (lf 140202833862815)) (node (node (lf 120409073868947) (lf 3277077) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119913) (lf 119858042454056) (lf 66524279119913) (lf 66524279119913)) (lf 15906480331) (lf 130857454854310)) (node (node (lf 2617548835) (lf 3457353) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 117661166649416) (lf 103916399665309) (lf 103916399665309)) (lf 119311441649815) (lf 132507057873125))) (node (node (node (lf 385041) (lf 991287) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 14362386518) (lf 58827831894059) (lf 58827831894059)) (lf 1450199766641705027) (lf 53332555767837)) (node (node (lf 118208171532435) (lf 141304359002361) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 13422362641) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013061) (lf 70925010214945)) (node (node (lf 12684861595) (lf 3424547) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 3490135) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 16107864148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426882073) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597603) (lf 140203773485263) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3391851) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200686117039) (lf 139652607492186) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043033)) (node (node (lf 1187977) (lf 141303956185273) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 12080021511) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 139103322218653)) (node (node (lf 119307817394325) (lf 9482761497348356702400) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685090997) (lf 16912449553) (lf 12685090997) (lf 12685090997)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 12819095707) (lf 3473717) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353741) (lf 8855486620552901755048))) (node (node (node (lf 1237127) (lf 141303419363505) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 3187075) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862567457) (lf 136354877866086) (lf 70922862567457) (lf 70922862567457)) (lf 1794139)) (node (node (lf 29139004497941) (lf 1153060608667254972) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15033171975) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3178765) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 128653061865496) (lf 31339772813353) (lf 31339772813353)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 3408193) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 116561118134336) (lf 35738221977645) (lf 35738221977645)) (lf 14832836821) (lf 129758144315562))) (node (node (node (lf 9887797121271134814212) (lf 2040021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 1187973) (lf 128104447402121) (lf 128104447402121)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 7822230218758660702340) (lf 140203706269886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 10200743953) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877828) (lf 140202699612367)) (node (node (lf 1286173) (lf 3375385) (lf 1286173) (lf 1286173)) (node (lf 66524816023577) (lf 128654135607336) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 1908841)) (node (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138605) (lf 126457259802696) (lf 106115557138605) (lf 106115557138605)) (lf 118761685827734) (lf 130307900350669))) (node (node (node (lf 9961593105864873607174) (lf 843863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 15301910628) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 68725718556701)) (node (node (lf 7895918115861830975622) (lf 141304358969585) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 14362001425) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 106390194929471083827036192)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 16107601972) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 132506789404873)) (node (node (lf 99517145063587) (lf 3490139) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356244511) (lf 119861129461846) (lf 35738356244511) (lf 35738356244511)) (lf 66526426865737) (lf 61030076833839)))) (node (node (node (node (lf 172037) (lf 9372026984762366017742) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3342701) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 16107962464) (lf 140200551866551) (lf 140200551866551)) (lf 119311307448473)) (node (node (lf 1204243) (lf 70926889492573) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 12482723847) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 8265136760400524181660)) (node (node (lf 119309428072601) (lf 3219847) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437260579666835849238) (lf 92369177608216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 14966841503) (lf 3424567) (lf 14966841503) (lf 14966841503)) (node (lf 104466222637226) (lf 116560715481146) (lf 104466222637226) (lf 104466222637226)) (lf 8855446076609906966672) (lf 61030211084363))) (node (node (node (lf 40134926082057) (lf 132507057660081) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 3416479) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 96718788228421268288241696) (lf 136355146301546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1558297154291458122)) (node (node (lf 83418980732527781374738436) (lf 8523735135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 102815008792731) (lf 3293453) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 7449944167)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311901) (lf 125357211287616) (lf 68723839311901) (lf 68723839311901)) (lf 121510330671253) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 2072757) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 12080685108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 53332555817045)) (node (node (lf 47830433718291) (lf 70927023841345) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 12080021521) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 8265145767599913156766)) (node (node (lf 2214830101) (lf 3522841) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974313) (lf 139649252048936) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 66527500755017)) (node (node (lf 29139809902627) (lf 3391829) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472861) (lf 138551887888456) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348821) (lf 139104396091621))) (node (node (node (lf 1302663) (lf 8658034793) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 15704563818) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 141304358904001) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855234388183685070992) (lf 15033171985) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 123710025212065)) (node (node (lf 8117414157133615939732) (lf 3408169) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 102266795671606) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 6641602578041397330052) (lf 3375457) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956063) (lf 128657222615126) (lf 69823350956063) (lf 69823350956063)) (lf 53332287234073) (lf 132507192090855))))) (node (node (node (node (node (lf 1335429) (lf 132507192058063) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 3375461) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 123159932829786) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043093)) (node (node (lf 1695919) (lf 17249018089) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 88520954929301) (lf 141303956250849) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 15436226662) (lf 33538661720085) (lf 33538661720085)) (lf 50033081294923) (lf 123709890961617)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405299277976) (lf 119858981978166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396644407632502292496) (lf 128108474212521))) (node (node (node (lf 1351813) (lf 9372022478413690945710) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3375481) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7084410014100092207262) (lf 128658162139236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903761928345)) (node (node (lf 10403094675) (lf 1711438235534327868) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 13422878792) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168998) (lf 109961363914776) (lf 104465954168998) (lf 104465954168998)) (lf 129207314800843) (lf 1603340847951945796)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 1630362445917274154))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107210014896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 3359103) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744829) (lf 17047617662) (lf 141300197744829) (lf 141300197744829)) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 141304358887615) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 1966215) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 102815008776339) (lf 3260687) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 8265006124671624773776) (lf 3227973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (lf 12617996333166656798742) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 1040505) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 13422862408) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 51133398294557)) (node (node (lf 118208171548823) (lf 70926889590849) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 12483436602) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614601) (lf 53332690051105)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184567) (lf 116560312827956) (lf 136902151184567) (lf 136902151184567)) (lf 7449731143) (lf 57731139051561)) (node (node (lf 29140078370853) (lf 3359063) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 125358553464916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769431) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597575) (lf 140203773485287) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 3506533) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 106115691372719) (lf 16107913306) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509721)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 10201653272) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 139103322218709)) (node (node (lf 119307817394327) (lf 9482770506747171700960) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387141674136010772) (lf 1966225) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 58829979639883) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3375413) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881811994) (lf 128655075131446) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353743) (lf 136904835670185))) (node (node (node (lf 319495) (lf 132507192074449) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3473785) (lf 1384489) (lf 1384489)) (node (lf 9371810785588483047582) (lf 139653278580836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9150562459341049888920)) (node (node (lf 29138736029715) (lf 17249050813) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 14362402902) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 53332690034719)) (node (node (lf 32437539397651) (lf 3178761) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 123155503644696) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398221003) (lf 13134568226422339960868)) (node (node (lf 87046200935750735069642768) (lf 3277119) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545656852) (lf 130857723322570))) (node (node (node (lf 368657) (lf 9445818463007429755056) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 1106053) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 122060556427466)) (node (node (lf 117110136316053) (lf 140754603065534) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 16912539772) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3162391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119897) (lf 123156577386536) (lf 66524279119897) (lf 66524279119897)) (lf 14027432133) (lf 127558852591782)) (node (node (lf 2885984291) (lf 3490121) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 119860189937736) (lf 139100906021045) (lf 139100906021045)) (lf 122609976533143) (lf 139104396091627))) (node (node (node (lf 647185) (lf 1040487) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 14630821978) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 118209782145171) (lf 141304359002353) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 13422960712) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 106390194929471084095537232)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703129) (lf 125356405981236) (lf 106115288703129) (lf 106115288703129)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 88253503491431971867082756) (lf 3359067) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 53332287332425) (lf 1957999)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3441003) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117023) (lf 125359358771296) (lf 140200686117023) (lf 140200686117023)) (lf 123709622493385)) (node (node (lf 1319057) (lf 136904835801273) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 12080701492) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622757) (lf 16912621692) (lf 12416622757) (lf 12416622757)) (lf 113813212455107) (lf 9445746397716005191840)) (node (node (lf 14966579355) (lf 3506485) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 139650191573046) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353737) (lf 9150634525732254580904))) (node (node (node (lf 1368199) (lf 141303419347177) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 3219847) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862469153) (lf 138553901154406) (lf 70922862469153) (lf 70922862469153)) (lf 52233044189211)) (node (node (lf 46731190542357) (lf 2089087) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 15033491552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3195149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813337) (lf 16107372568) (lf 31339772813337) (lf 31339772813337)) (lf 5167996997) (lf 15906676933)) (node (node (lf 123705863954585) (lf 3440961) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977629) (lf 117660629778496) (lf 35738221977629) (lf 35738221977629)) (lf 14564368581) (lf 130857655943338))) (node (node (node (lf 1286289) (lf 2039989) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 10201636888) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728433) (lf 120960977551514)) (node (node (lf 7822230220957683957892) (lf 2105473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 10201735192) (lf 16040452263) (lf 16040452263)) (lf 99135754527523827993837576) (lf 140202699612319)) (node (node (lf 1946378261) (lf 3408153) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 16107503656) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138589) (lf 128656283091016) (lf 106115557138589) (lf 106115557138589)) (lf 999917878962077846) (lf 130307900350637))) (node (node (node (lf 1302673) (lf 843831) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 15435874309) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 7896026205551489900678) (lf 141304358969569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607917) (lf 14362484822) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013001) (lf 106390194929469984315408416)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 106115288604825) (lf 136351522422836) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 132506789404841)) (node (node (lf 125905424130211) (lf 3277149) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823350956091) (lf 123159664394326) (lf 69823350956091) (lf 69823350956091)) (lf 48933972287513) (lf 69826438324303)))) (node (node (node (node (lf 303109) (lf 9372026984762366017710) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3162479) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 136354475212896) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026649)) (node (node (lf 1543675923) (lf 70926889492541) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 12483354682) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 9298167940976811344028)) (node (node (lf 6789122479188201341064) (lf 3227907) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 98966247473176) (lf 105015777091751) (lf 105015777091751)) (lf 129206375243971) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3211577) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637210) (lf 117660227125306) (lf 104466222637210) (lf 104466222637210)) (lf 8855446076609906933904) (lf 61030211084331))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 3441021) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288176160) (lf 138554169589866) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1558297154291458074)) (node (node (lf 83418980840616371454885892) (lf 8523735103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3326221) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023607) (lf 98967321215016) (lf 66524816023607) (lf 66524816023607)) (lf 6241755205) (lf 7449927751)) (node (node (lf 123708011454621) (lf 3547567) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 126456722931776) (lf 68723570810925) (lf 68723570810925)) (lf 14832803989) (lf 59930565189677))) (node (node (node (lf 1417349) (lf 1876181) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 12214255621) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 68725987057755)) (node (node (lf 84023517546408279781031942) (lf 70927023808609) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416622125) (lf 12080783412) (lf 35737416622125) (lf 35737416622125)) (lf 119310502125765) (lf 9371954918371161129118)) (node (node (lf 4093911069) (lf 3162395) (lf 4093911069) (lf 4093911069)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 66527500754985)) (node (node (lf 55528088969251) (lf 3424597) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 139651399532616) (lf 139100905971885) (lf 139100905971885)) (lf 48934106603593) (lf 132507057823949))) (node (node (node (lf 1433735) (lf 8658034777) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 1966213) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 139103322218715)) (node (node (lf 84628054252200188107210772) (lf 141304358772929) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827497320592) (lf 15033573472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 123710025179345)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 7084382990303170461848) (lf 105565330604086) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1712209) (lf 136905372803301)) (node (node (lf 8412490009117514285188) (lf 3408225) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 16107880534) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769369) (lf 140203907735787))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x379651f892513260c2a6f1c6131b8d378647e8b0e98cf319c5154ddd95fe214c58988e510c22b7c2ed8099012e377451489231476229c6dd83a707622bac5878ae710ce2c6c47e8ddf881a11826eec86115be214c5898dd70eaa1da43ae8b0f15b62c1c6de8853162620146edc74d043a37664368ae29baf22141a48339069a219c4348aeb15c62b6c58d8b071bab104c6e2c21d1b29370604d809900b601643f58dc1162622344448dc49ba702e42d54dc1962e2c2c58187bb00b601643f58daf15fe19ac04d809911ca228c51d8a3f124624945148a0b1ba22bbc6e987550eae2c1c5878dc11091374e58185db01360254442872710d221ac23b8b0715ee12dc30984fd15ae1df41ab8ada9ba31d8c24387269b5f36bc4448dcf962637364338b1b1b9723ec5874db990d62c4a6d7c0991b722c4c44688531b5d37266748726922f246448b4db99b62026c04b871910d62bdc3638dbc9b632c5c02d80570cb616d457986a50e1236c45898db915de182c6e3c86b15ed36fe6df8ae29b87370c5184dc5909e2c3a6e1c9290b5536e604d80991b721d543ae8b0f160e21346e0c8051b7b219c58d4db99616176c6dc8db31606176c429886116262b7c6de8a3f124a277c43585ab15ee02e43078ad69b7f104c2314dbd8132025c6dd8aeb114622ac46c83a707622c6c230840d15cd36e604d80990f722c3c6dc884e9b770ee447388a69b73176c585888d162636cc581876b1b6f21a45834db581720c2a6d9c7bb1b5936c604c8851111a214c4448daf9b022c3a6d6c4870e4e36ae67385a89b5309ac137863f0c7a04c409a85110a1632026d3c1eb1b46369666d87289b4702e40f5834b0619368651a89d087cf11c42a484a487cb0f9c03183e49b3f0e9c2324d478b2a351a6cec3631b3708741314ced87ba33b26ccc8091b2f08843a64d9586c60c9a6acc4bf1ab1364e2ac80690d2a1faa6c8c555093d363e25e8d8f0e961764404880701e202226c7c015097a1d2c3a78809044d363660b860d17f1362e6c58bd10c1a2f326c5c6110c422fda6c4c5550949361e404884c9b0b025c04d8af715fe183438d4d83961e20145834d8180b2016c04d87eb109d35fe5ef8767185d35ee6bd8c289afb0d2c01e81049af72f643b38b569af335e45ea876716a535e63ac875b168d35de2e984e50bb132263458c889aeb15d42b4884c9ae7105440688d29ae3202c2c6884c9adf104c4684d6d8c461c6a6b5c4b50e9535a630485d49acf1b143894d658eea1d326b1c777109d358617c845c9abf213c16688449abb085419549cd944627326adc6c50966175a6acc8070e95355e25487529aab221466e8a28941b1ffc6534927941a249c4ca830c93d728b44f549e79492279a6a9c3b1071d35464ee8a3d13fd353e23784c29a9b05341d247df8fbe01a26a5ca33047e260e495898292ff28b44bf4d499a86229a6a3c7df109d348e3f18d229a8b104c6804d4398ca264a6a0cc6513bd34fe20383289a7b08743a64d3b883a0e7a69cc72b1a4a25f269bc6d91a6b20644664d33896e1d2a698c3b119ad33ae10e8cea9a5f0b540444d2d924a2802695c9b5132328f44c84d298d7a174a693c9c91a4b28f45044d238fca01a2690ca3112b728144ad4d1f896e175a68ec9251455257e51a895e9a370f241cf4d1988a60e7a68bc2f908c534562c7884a9a270d841944d118756229a687c995047e260649389809a1b1b3c29386589a170d8c1964d09900a233a683c4bd0bb134165148d03947a28ea680c35b065133fe1b18cfd88260cb267dc6030d8e174a67cc6d30bb133de30185d299eb14a432c4cf38cf6194a4ccc92b133133c61bc82f904c533be40288cc99db0f6c0344ceb86ba0caa494c92913c533a62d68ce7941a288c4f04ce5861a338e4f18ce1940a265a66fc9c919bb28f44ee4cdb991e2652523ca49148d336636885d899af197c4534cd58b1e1c624bbca2512ed268e49689a299a720143a84cd1803e00741864ccf896e331a666c49b0a05332e51884d7139f24a44e74cc9896e1d3a663c6050ba933163ba8cc3900a213264dcc9b132133061b0832a997f1dd43a84cbd896e1de43a74cbb87620c2265cc4870e5532a62bc8ca8996f206c2bc8088996b0a143db4cb3842e1dec3a74cb18ffa1eda657c7bb0f4532b651c8cab9492284a654c2d90111329e47a88cc994b0ee446e88a49947153432b4ca184ea0e8264fc80b193b23bc4664c9b947a28a264ccb2f01722db2636cc6d0005325e2108c958db62352649c14d0ca53246205839e991f249c5064c8d8bb617446284c8b924627742d54c7f800607b463f4c898d1201a2643c7b10f6e0ad42a68068990b23b44684943928624de02a891d923a24da48bc9170005320e29487b49903000c63fc055122e28d449a47db928228d44ea47d98fb61f640344c7d8a4e31ee36a864e98f30f0c1cf4c778772229263ac4b70ba131ce2438bd098e312b4637c52308e931b603a891b146e250a635c94300e931a609580ad0155319e4518c65924a28fa631c4710f5d318607485d498bf08743a74c5d86922dfa62dcc5b17ee17ec5e64c5b8bce17ac5e84c5998ae2dfc1a48b5e98af0ce419f8b6298ab310c629cc290eae30ca628cc5118a62f842f38be498a717c42f08bf698a32fbc60085dd183d313e0a7800500d1) (q (ReplayFast.packedGroup 6 0x1eec451469d8eba38ac02b805b0d3a214470a469d9b8e026c04b869d15de188473e469d8eba349c34e867f1c02171404d809900b22a2c03d805b099238cc6c24e139a8216a24efca2d13bd36163a584c10a521ebc42987ed120e2132693c75d1a4e1d746c28b0f11ea384a6f7cc650e5136166c28b0e941728b45054d858eba026c04c884d100a384a693c76d1bdd1d763ae8b1310a2361226ac4d51a4e1c9a4acca2d12b139b623986589c97109c46a4d858eba2c4c6e38e4b0dca39646c24e4b8eba2c4c02b805b1c2b21543524e0b8eb638924e5ca2d13951d7657b875d1b79378e3028c748ebb2c3c6e38e6f162e378c57f88e50eb9378e5878dc711f639b23aecb0f1c2a1d72666c013015226f23aecdc7161e2c5c57f805700b61a943ae8e4b145228f451d865b11aa233447e8aeb1a222b9c20e8dd88ebb2c3c04d80990eaa1d7458388051092378c3a587cd096e382c581475d8eae1d745818aef0c0a33326f1c85f1bc5392e436886915c62c1c40288d508262bac72588850bb617ec63a8aee9d1303a45714e85901e2332670c0a9073d1a766e3809b012e015c02d8ce11d0a1a743518e090e3533be4778cee9d0f36dc5894e8590b6371c04d8ce1012e015c02d86a10e36373e72c8dce9d07026c04c87b90f7621243fe8b0a9d03085c3a64e7f9a2234166828884999b1d543ae8ccc9cfb396438d4e7b8c022212666cccd15dd39de1dc88a69cb3241c5874ccd813602546664e2391e21c6a6c1c9010e3533866e38e590dca1c247118d85162639dc6c18dbc93c7278c670830a9cf311dc2d44e779626371c43388cd1635388e72c805b00ae21ac58986191c4539d61d4830a928b251403a4e73900a39c620988d29cb3015c02d869d0d42371c7388b130c0e2bdc709860715ee23b44668e59161d34b604d80990eaa34b2738cb0f10ce2c6c6e38e6f91de39b670a88cc945706ac47586f114562212735c8f31add280e5028a029cd3004c0a689bc9ccf23d45874e658ffe2352656ccad0f491eb63d6852c9cc721b45894e6191f2026404b84131cbf0d9c2314e5d874e229a72dc3b1114d39664028e2a9c8f2c2c3ff884a9b8f391c57b8db910aa371a72bc8a703d6395652289990611391e7238b1b1b8e219c42a8b129ca7260c1214e518772393e37888a71c9b340c4ff4e4b812e0254198833f06aa2b8c56b80e90c12049a724c0e91ad1391e02b805b0d8e1b44350885b1b8d391604c809710da23ac5718aeb08261182721c87715c538b60f587289b8f016c02b8dc71c5a1b1c368869c9c5b38b458d88671c4d39063b9884c9c7f1db44124e3d8136025425b87790c22140271dc5f31c7306ac3784e3781720c324ceca2d133938d60f5830919b632e2719c7fd161d38c60748365024d38be07481269c5b371c02d80570d4a1af43514113822e044c0554e2b90ea2c1a714c9ff0de134b6426884f100a1f745838757160528ae6968a2a9c4b07ac3954dc780b6015c71286a51b8e389e4288b129c4b2bdc6dc8af700b6015c4388b1b0d82388e42886a29c43026c04c87ff0f9e212a70fc4870b51387636087189c371a143274e1986d60caa70bcdc71625249649289df0b5538564028db69c2721c458d4e1184461d4a707c2230e9d38364388af69c171d8c5774e0992022c3a703c52d0c9d38164338b12937b14b432c492b925626f2701cd41115538063b98b0e9bff22ac632cc65141537f646b88cc846308c421d4dfb890a1c9a6fcc8e71be537de1af8dd89beb19b42d54df38f7622926f8c4870b5937be587887110ea2c6c58387731bc537b60d380b501fd37ae0018975123728dc48d4de98352250e4a180749bc7026c04c805b00b2201449187eb1091377614e8299088136fe04c809706920ce46df8aea9b8302d41854daf817216b2661c869162515961d4843c8a27176c28988511626159457588b11b6d28261a483a9061127464778b0e9163214458988b10eaa2c3c6de8923813602644778cc291632164581885b15e6217456f88511626026c04c886710d621b458d8af715c637044588a291246282439487b9161e2744477884e9163217456f885116260d2404d8097110a235c4758daf15fe22c436387189b83026404a81db03d62b6c10e825f1b631ddc5874daf8692026c04c888511c221a458d8b0f160e201442545658a2621445898565115e36bc6de4935926a01526d7cd831232233a6c1c8691b05284e4028b0e8acb159428949d18eaa1dd43bb8aef15b624b60f58cb88acb15944288b1310ce2c6c48cc4131bb1159604c809708c2240c58745139616294404c8095011601e402c8b171b5e2bfc6d88af310aa217c4318b1316062b7c47287bb1b82289c514892d1246284c5048a3b1146229432f866f0ce20e9c1df83b9076201545758ae7126a24644e88ddd073a099c14487a70f4a075c0ea85650a2611a439387550eca097c56d4ddd881a36f26e0c86315be217c58188551626176c6eb876315de18146e34db19b5e2bfc58b866b1b82214c4308b1315be23946ee8aef1bc62bac6d88dbc9bc70ee41a48de70172378c56b4db1962e36bc2d08aff0cd637046ee8aef10a62c4c472886115be36c403d807900ee016c02c80571bc62b5c316834f0172379c1d383b115ce10341ce839f0512004400a81510a5a1b443274de7914e) (ReplayFast.packedGroup 6 0x22200bcac7002d28f65578016946f2aac00b4a359546005a516ca9b002d2896567801694472adc00b4a219596005a502cad3002d27ee561801693eb2a9c00b49f1952e005a4f7ca8f002d27b655f801693a72aec00b49c59526005a4e1ca9f002d26ce559801680ff01fc00b407d80fa005a01cc039002d00de01b8016806700cc00b40818102005a01ac035002d01564d9805480eb27ec03a493b944224ea490ca211241000e5108002923f289448f496f944a25ba4a9ca2512a524ce5128932930b28dc4c2494b946e252a4b9ca3512e5253e51a894e929328b44a441d1945a07424e0ca3d13e1269651e89a4927f292449f49bf949227ba4d5c9bf135525764df895c8a8b28142a24947940a251a4b6ca0513e925ae50289ec88db288c236454593a61512236c9c308d925264e0846c928f271423641d192da074249fc96b03a101d64a480749277251c03a4055927e015249cc93900a9248649d805480072484001491f923e000a71ac7671c6936b63ac8dac9b1f003c6c74eb580723ad2722c8d71c8937b61a38dec9b0302646c04ee386fa3b8a34cc0390d313ab61b28eac9e471d6c7164d2d91de34b26b9c8fd1ae536fe1988dbe996f00e465b42e581220b92171c09105c506b604781ac8363023c0d841af811e06ba05ec01d017902fe00e80be83df007c0f741f1803e07c206fc02d01bd083e017820e842300bc108448b8042122a020c01b008100fe00d803e8b0f024c2c3458581261612021c01b00853b7e1528ede9e3f026478f4ea981363aa26a7c0391a9d38864778e209b2300a46c84d89805236222cfc09b0b3d131e01c84c6898300e426044c580721312261c0390985128e01484a2809700cc0254599813616622cec09b0b39166e04d859a81a3009406840d5804a0352069c02501a5035e01280d685fb026417e42fb81320bea180c0990601070e04b81c28393025c0e440478066011a024c0330091071604b81c4995300e465440f3806a03ca07ac03501e903de01a80f6845700dc1154227806e089a07cc03501f1127e014849e81b3009406c42ff81320bfa102c0270409071e04b81c6845b00dc1164229806e08a2252c0290949128601484a0894f00a42534203804e080a0ffc02703fd0806013820083fb009c0fe4ed1812e3b42770c0251dc13a2e2a48e8a87cf00a41f34f218c1a174278fc2a305fd3c760d5834708793c6e0bd86a51e33019c1f64f178a4e193a76dc5270f693a4674884071706103476d4f15897e1d4a789c7190e2607043174f118af615b44264f0f908e15bc4274f0d8a4e20443d74f0b8a4e15f250cca2314313c2625b860b09f13c1e02281289e0b07ec1324f038612264e5168992942b28f450a4f0182d2117a765c27505b528ee51d8a289d93065c1cf4e919d922e0c7488eca9dff165438c4efd8fa21f4c0344efb897e15f24a0c94100e93be615482889def1b2c4694ef58d8e2342779c6710782229a778c0b507820c2a49ec05513f624f2777c65f17c53a467648b831d223bb643c8be08e1f1c3c4274553908e154c4264ec38322118a4f4cd0313d13a461bc8e9115562bcc5348ec310a62fb43c582f911321174231860d0c2a215c1e28ed100920e9476f82649d233b245c18e9106f23b2a775c1bf08c1246e48d80029dd3196c327491d80aa24744c549c7944a271a773c28307393b96056830a9dc71e3c31388989dc3029c0b580d69dbf07541014edd808a047a76cc1d707393b3e32f88a2947728f451d88a49d233b245c188791d922e0c74888531d9721b45f74e9197c23a445f484b715e63b2c76c85d50bb2184c3058ecf08ba118c1e3819103893b665f08ecb15e62aac7488be91d9229a476784b70efa11742318ed907860f1c1e2818d01e60714008860b0406174412e86c504360222765cec917063b2c76dc87317e53b663be84b70c2601141318501043617542e880e70ada0222748cec91d213b5e3c7861111311f6e2c287db00e93b56142839c9da71b4446a4ed1831605a40e24ec99da60d8c69f8ec917de2bcc5558327042a29a47618ed110a62fb43c582f911321174087885702e60f140e282030c4201241324ed386c634fc0c68ed186c63b245f78ec308c63b3e17c8bec9d9b1e3c44c4ecb91fa2fb2764c363064e08744348be89d8f2434762c59710991fa61d2839d02da321a3efc7e10fbd1f9e3f380670fd13b0e4848bec9d8308741934ebf9d7e21cc43c8c049d7f2e144388b969d7b2df443c8b9e9d7721ac4368b849d7330e44388bfa8857088c19744298856020c2144eb7947e280433888a702be1bc275ac4c10ad615e44244699883632a234bc6990d2e01a2759c6930d2a01a2223c453088e0c9a1f1c06500ce0f8a758c19d08593abe2ee85a89d5b104407283289d572ea41d58bc09d53154c2cc4ea791d239da4eeca3d13ba16a266fc03d0b52337c26b4d2f806e34ba752c80d1d47107c4674ea185de20344264e9b83d617bc74d4e9f8bde387a74ec1eb1d37121c6734e99884a234274bc4250db62342746c1eb1d1a38b274acacb01113a4e0cc85d89d2321dc5c14941946a2502747c1eb0e4e3a3666d83089d1711c42964e7d90ea2fe2737c8d5119a103448a4a1f946a287a719c69d162621ac3ae4e158eea2c3a673c5a919ce1caa6c2c41d065d349e47688cc9517))) (q (q (ReplayFast.packedGroup 6 0x23fc77a5081832603ca83fc21d06d6098283ec0af06153c0e1dc83471e051e1e3c3907b808a13fa83cc00d001e00d283bc1c1025141d624f8738a0e71ff43a64d678b1e359a838c5950e3941be0e08365025141b6237849ea0d70bdc425506990aa214c5f34fbd83823ef24d5c9ab14893ef61b28fbc9b6b0d1c6da506789c211bc250506588e615c426050638d921b147e75061805600bc55c81eb047d1d7604b809b0eba1c627f3cfe703d62c0282fca0b0e51371e82f80970136371c38e4e318382183c718505f812e026c38d505d848608fc15e82e4a0b701544ec46638c8a18f409a81310cc63202802c3af200941661a683451789415e3058c749d6f280475b8fa91269393672688a2a0ab184c7d7505388e2152425050519c9a1bca827d0111cb524ce4998938a09b06a40b286f0a097350c72d5049869636d2823ce5b1c9a1bba822c3471fb9410e3bc8d32a083184463a49fd937e27f281fc5710a5940d681a864ea073198481c503d87ee40ee1d48f1ca07304c431f5037807a135a81ac1970cad14ee37a853b0de140ce1128752a0633ebc599502f8a0a1eba816c21f064d40ae0b580a701a140a64d289b4a04f1dbc6994dc1875e3702812c2670f61408e2ed85f118a23ebc59c43b38766229414b838ca0430fdc80c40c7818e05f280fc8450f5e40762a38598a03711e42d45019875606ac21e501795be002c007800d13e13bbe3358eee93ef1d6c39546778cee24844fb5015801a2712809c00d144140465218a030de13ea63378fa8a01f0bdc427500d81d20492805c99712b60402804c3091f42401e0ee8c80a00b02ec18750038c2a3eba800c0b30b553fee4a08ffb18d53ffe05b81049ffb1dd46994ffb926a11f448d40a38146037a375c99712b624a44ca89cd017217cc01e84871c3e35f437584da9ff325046358945123e24d47e3847c9fef075c1434ff586f6185444c8ead01d2174c2ea832906561b3c3a3840f001a08a2020c0bb016624d449c891712660824020823e9fbb0ea47ee4ff397920fc45cb4ff193c616aa7f7c0e91fd53fb67f482230bb21b3c7e74feb8c2612dc2ea4fe9844612fc7e74fe7811a02441214fe58256194a23ec47d0b513f8e243872e9fc3121c2d84fdf8c22140a7eec0b91e3a3f6e695830a9fb309ec3d84fd78752069421e4fd5875e3f4e05d830a9fa306442304fcf801e002c01b4fcd807a136a7e5c5731d153f263fe874a9f8f19b433489369f8b121c4ef85a89f8702e46728fba9f8319a47d44fbf8ece32e27dec0e902453eee2f98dd29f7302e458e4fb781d2333a7dacb05157a250a7d9c5771d5a1b7a7d8c6091f5f03a42e94e75815a39d27d6c57f10953eae0ed8a089f53160c3774fa7846a10ea7d2c3651f4703a41944fa1875a3e7e0f383089f3b269c4f98da907193e6e7cd8be50bbe2f427cdc5dd0bca2f2a7ccc65d0b553e5e2c089429f2b15e42604f9390f22e427c8c76d0e953e3e3b58c469f1b125c23a4f8b8ad616627c4c77318513e1e20184011285000e05e800312993e163c48c469f0704d46404afb95f6003c005800d13653e064028c449eff26fc6558da90f493df65f9887117c13dee617887117f125a60d6892112d13de63b98c0e9eef12242d44f7596d61aa45b44f7397ca2f8c3548be09ee3277c4f94f6f9ede0d4c1a48b3e9edf2d141a68b629edb0ea45514f6b9ed63db460386b917ed3db635686b117e93dae6118c050d5230527b4c2770f653d9e60f865f18213d9636c86db001d3d8e2b685770a013d8614287e889db13b427988489ebf28844368a2c971f2e3c3dd8b8a9ebb065c0a84f5b86ae00f41214f59985e1d945ae4f5785a60b5c0ec4f5584421d4a7a9c2851dfa1ec27a8cefd0f5d3d3e04385730f6e2a6c1434f4d8eea1d2a7a5c5770ae611d27a4c039006a175207bc19b01ed3d1e2b6859e9e8b06ac3794f438aee131a7a0c87310de2e3279fc3f707fe2dfa79ecc410f7630ba79dc87317213ce60cb814e9e6f1eec3934f3590e62df2799cc3b0f7630a2798cc391e5f21dc5cb4f2d81061b82795c08100fa1b82794c82d106e1eba793c19b01e93c967928f270bf618045974f2797a217fc5934f25983e2ce42fe8bda9e3f126427d4edf891e13ea55fcacb157d012e04a804a9d1b3a345a0833d16393a361a8833b16412b2e5658bf70bda2cba553cdc70d062a9a68dc0ef06512b4e17e82af159f0a8c3d84acb8bce17fc5954ac79446179c51e4ac39366197c5114abf983e30042f48b38957701940a74ab7807200dc3a94ab38f5e2a6c3f64a9383aa2a4a557cb1f06da2d7a555c1eb19752a9e3238687153601a2551c34503d60c2254fc52908e92a6e3d782a90f6d2a5e0d5835108812a4e15281fc950b07a43944a6f8eb63a3200bca7f002d28f65368a3c946f29a451b4a3594ca28d2516ca61145928965428a24944729c45114a2195062882502ca89140927ee53e89fa93eb299c4fa49f194ba27c24f7ca5713dd27b653c89ec93a729d44e949c594b227124e1ca63138526ce53789b2951f101c68d408994aa0222019c0230065293e0138ede94930b1c78f404b8046012a023c023008d0126011804880830234020403f811a00fa021c08d008501060158040807f00ac01f40438056010a044ca4f0111003e0078088801b0034044400b8016) (ReplayFast.packedGroup 6 0x3a469f51a181d2183c694519f8012001c002885314421dac435919d947a444464ac231100a1d341128d590112109464a519b91fa44328ccc423084a02228cbc08301e9465616a8228a32706ac05c80fea3230b5c114518f914a463668189b4a31708a4197514191fa44b620988ce94c3176c0048007000a29b456385ed2282295a118c009000e00145308231225946262b085868ac71bdc2b18584a303017403086a10c921b5c36a9179011108c6118885714b944163659104a2c3002400380050bf2178452b8a3d23021b1c8b051298cca229a85cc6650b5508c6530823121713e7e1da8f9ea1d70ed418490e1853210ea4cec8e90cd6396a118d0e114ae29840048007000a267411850c18ffe2452118c23121c2295c0738023004a048402e9129218243aa87cc05d004a008c30490ef824243ae85d85d28463298411890ee9caf1ddc3a64231a1c2295c89490c10462001400480070da226cc5388a6114ca0ccc8c48a690cba43e4541861510a2214c8758a2514ea0df447483b91cae27128c4c05d00520094030860910b61a842e1518785060e928c2c8eb22e321445414231846245c45304933926600fa8b8c86d10ee2a0c53c911b1a4d08c689490c100ba071c8708a5714c20c0c02f8009000e001451283ed22e208c44cec6152259254649b8950846344a486090e114ae298401280230012001c00290eb0242036c896912914ca0ee48608a7111d2438452b8a610012001c002885506fa29a44e2866b1d4e0ccc51f8a4513262674495830904620c728b0d0f5119943068b08a89000a002400390c1147a1b1c8708a57230229844368877150629e447b88cd2237206488d5171a2522994530805f0012001c00283ef07e2270c1ce917111a9460e363860f0ba546063078025004606dc0738120a2ff0b3c3d8517d85b210ba8bdd0f5002d45e6141841f074945de1dc88dd087545d614483a2a00f079c8034fd3876e3f4a8b9c8fb1199159619983f10ac945c61698089102a0a228b7ca7f13ea442e01480230f1a442a8b6c5030b2e005a8b5c029004a170a870ca610012001c00290e1225945a601480250c06170a8b3c26114b107360e68c80a1c329848948a6506660024003800521c229c44288a2522c6459642a8a36a2c70ee405c866b0be63fc28b0c87314c1457e3ff8016a1c3298487090b893c702e42f189e31ba5438607d8009000e0014306885514d2457c32d8851144a199487089b2a2bf44a45328005000e00244288a250772298419980b90616265c494915d10a629d28aec009000e00147f089f514fe456e3c4913e9fc317dc7f0512994c244a4877515983d6369418646eb81721baa864ca71219244fc00b51578ae217628aad14d002d44e63129138a2a724243c48898a2a307ac7df50f7a1ee005a8a7cde5114945363c590f6a297089c3a951498fee25028a3c5710ea545160508136a2870e741678288a2830ddc83b513f8052008c2cb860b0a0535864818d60a27b001400480072277216c51b513986f641da898c009000e001430686250c4229b44f78a67090e429a83bc025004641da895c62520ed44a653091312252105420b80890db242e2894c005000e0024894912b119d44de1418088a1cb23cc8725131a252001c002800922562332894ca610012001c0029129226244b289ac043020144ce0048007000a44aa898c41711f2234436d90b8a25f02e4844512d90da2882895c8fd002d44a68948009000a001c4068016a25302240038009000a202c00b51278012001c002865b0c9e2b0a892c2cd05f9448e1f786a711a93f5e1fa8fd6a24323c4466511f8c26174a88ec6c111a1446e40d8088a2330864207832ca22f149c044511585061ec2889c7fd1ff944464338a88a21f21a44f6510d8826342287bc023004e43da885c5970a0544263658c9ea20f233c468880d101644163668088a20721ac510510190d629b287fc867144143f68718a3ca1f7068408f50f990da298287bc2f904c943d6406880b011143ce3a682c905f543c63a5874f1012089a877c873151143b60048007000a005a875c05d004a008c094812501ce071a375c1eb0dd60c32874c05f0046009c130826505920bfa705c009000e00143b9878b13da382c4e250e78012001c00290dca1cb233c36d86d9082a0222871c02500464032870c6bd0ca6420469450df877238d2868c77321a1402e805830ca19b1dfc8668a74a1bb241c00b4dc9890e372286dc129024a06340e350d98356374c86bcd510de1431686289f4a1ab1034869c8f911a1434643a89eca19f1dcc00b50cd8012001c002878b0f12271471a8a66a19712242408c80a193002400380052189431e4388a6ca18b1e2400b50c38ae6195a0dac025004606d4072811ea18321e453050bf832a109a85ec11f217706440e350b990f229b285bc1ed0e5142d603280630fd542ce3c4850287c30f7c1f08068a16319747dd50af99ba16b2856c5e31b5d42ae0a28656a1531f3442250a78bc602e4852c9e30b59428e2cb8500a14311bc263509f8b2e1c7284ec5e31ba5426e1cf82a7074942660f5905ea12f0ef40d38440a12b06440e15093883a0e72848caff001a002c511508f8ca619640bd854b00d131fe0f28c7ea11b0efc3e388a4a1170d841935089876219947f850878db2421640c88d4a107)) (q (ReplayFast.packedGroup 6 0x299c3b182310012001c00287b9158629f43dd8a25120621a453c91b706520c9c103822504760b747878463031a0222561c0050012001c8cf8a7514ce121c51b8763221e299c11880090ffa3f243a68207047608fc16e803d1d6a295c255c60921c511f68cf8e2514e90c1e23d872a807f00240038005002e11f45318a65000e001400490cf13e20ea46dd8a21233e29d45618a69036a08c418389f5007e43ec8df8329064e28a44c88f6d0616296405c82190956295a87dc007000a00246dd8a21222243768cc8230a19f017c02e8025004e0c6442e83e8807f00fc0048007000a36ec51080290046163427e84b3220111f601f8029004a008c0048007000a009c23e831913e246a451e830713ea44fc53890dd219e163425984fca1bb002400380051b7628845618a6914ca06d411891bf065228c44ad9104a19f08c420d841901110c1e01f8009000e00146dd8a21158629a453281b5233e29d41188023004e1d8c2438885145228cc692892b21ba2964130821d04ca27b416e8cb9215e02e41838a5721f6433a8d4c009000e00146dd910288fb08c423e91a9151210744778329119e23440cd90f4a353001c00280091b7643fa8c9c58f108944161188009000e001406d80e9232627ba86dc1ab01fd11f60048007000a36ec510847d222124be3dd8a7c88fb00140038009144a36ec5108ac314d208c420e847d237e29c4514866b1a063972255c0e5011111f647d90da807f00240038005036a36ec5108755110a28a46818a65004e009401f8a5d06320e9c8cf8a7510ba28946fc89fb158629a40da8755110a28a46818a7f114e19ac53880418012001c002886910d6219c53c8a3d15121b1c47d8e84807f06d40048007000a36ec5108755110a28bc4e689811452264466e8d25233e29d45618a6914ca293400c8a7f008229643c6877714ce27b4243872719720a7c0f290af016602e405d84ab0a7a150c23e84db122e24bc01f44ab94a6293400c8937126a24c448b803f0956135a020c755233e29d40048007000a07ac86e89f50eea27b44fb84890902467c53a81eb14a6293400c830d1f3e02e402050dda33e24b453a4dbb8012001c00291691b7629c40038005001243740da8a65158629a46dd8a71000e0014004885713e20ee48cf8a752262001c002800910ae27c41dc8899219a29fa86dc231083a233c19388d105ae44126ddc007000a002442b89f10462467c53a8ac314d2009401186e51b762a248e28a5721a6436c31391a914da299c08f848701ca2144512866b1d5e277c51f8e5b14fe270c47a90f51929471600380050012215c4f88ac314d229940da9191a2c645a26ddc007000a00246dd916990a22892705ce0b002d436e02e80250046436a6ddc007000a002442b89f1158629a453281b510e228f4869916313dd2b0e42a8ac2992b10744674ac3800e0014004886313e229940da8a21158646448b4865b0d1e28946dd8a3f1a3a221443488670eaa29e45448c9514fd46460048005000e459e8808a20958700240028007144246444f78a6514e22b0c00380050012218c4f881b5233e29d4118832906560fbc42d8a2507723c744db8d1d110a21a43b28a79043a2962561ca7100120014003919113de218c4f88a65036a467c53a82310046009c56183ef064a216c51283b91e3a26dc68e88850eaa1d948b34ac384620014004800710c646444358a3d01e227bc8df8ac32383216c512512791de2342561ca291a06001c002800913e2299402f805d11360fb48938ac31b7546fe0da919f14ea08c444288690eca29e47608a58a24f0ee4538919f14ea00240038005145228cc681892b1be63c744fd91bf13860e7414180890a4e1b3c8938e76a37f0174002838907ee34440a78a890cb61b443295191a322182488051a98462017408781c7031e0ca28c8c23121c64402869d0d3046106d61988009000e00148df8a8310ae27c40da89ef06960d1c52c9155146906d60da8a89237e2a0c19882310012001c0028871147a434e30a90e2836b001c0028009066246fc541885713e206d45328345068e296452b91c113da433c118805d004a008c21290d3064a047c8e28124a1a7017c011802704b609843c591a8a19f08c419480e9238506d619891bf150608c40048007000a104c194832721a603a4536887514f2087486781b4a1a708c42098007000a002442b89f113de0d2c8698a58a237001c88d9190836b08c40da8413065223e402f8899021e233c23190f52249471e243866b0b51471631281c6a1a700240028007066208c476089ed21a6470e43a8a6ca1a708c4198832704320ca400380050012215c4f880e901e227bc04483470db2434c51a51c18462008c013907f8ef641fa8dfc3310462017c011802710d229e48df91c114b2087412d826105961ddc8de82fea38346fc1188009000e00141a991b5146946fe118886914f20cc40048007000a3b0419489c506ae295c43580e9147944de8d89136a37b08c4434886714f22a248ddc4131d8146e61d3866b114d43ee118802500460fbc19290fb087d46de11891b5882644428cfc009000e00148cf8016a367193c2bd87aea363205436a88d4a35f1d4c2e788d4a35b1d4c8d5c3250bb146a616582fea33f0024003800510a628848cf910ea34f235441688d0a34b02e485c51a386ca) (ReplayFast.packedGroup 6 0x121c52a50fb836a00240038005004e08c40218a5d06c228848cf8a7506ba27143b288851462280c1ad8a6500c229e43ba88490afe165c53881ab189e1bda857d19f14ea1d940048007000a3d6c11d89f5040e3592674c1b50012001c00280270462010c52e83611442467c53a835d138a1d944428a291a060d6c53283b5144a29363e383bb11490ed6021885d14b9010e0028009000e010c51b80fb149a0ed2672c19301e920ae4158718949b009c0308a79060610cc0048007000a29fc42a8a21070e21ac3bb919c93671ddc69e43b5800a0024003919f14ea08c401381b5146a0d9c1b18a21138a1d940f58885145226441848009000e00140218a370012001c0028a35238206d40048007000a009c11883671442467c53a8363138a1d944428a291382264469281eb00c229e455589c3080e1ca40028009000e467c53a8aab13860e9c3dc88a10f7629fc4fd839f073a1ff409582830f5e141432189b30296445a021d19f14ea009c0da82310012001c0028043146a0d9c1b18a21138a1d9406ec885145226446d140438172467c53a830301f6018453c8027036a00a40118009000e00142198043076a43ec4c889b5145203744e2838705c22a5c6698a7113ea18843bc916c808702e48cf8a75036a010c0f58ce5017229342d64cd3890e33a48a84a4d808610cc013830301f608bc1c38891233e29d40da804300c229e42198027060603ec117838700120014003848713ea1de401480230a0629fc2cb919114e124c63bc8029004612dc30884fe8087018453c81b514b203745148a3112b6010a06ec009000e0014118802706d628840308a79043a06d48cf8a75110a21ac3aa8763147a219c53f89f5096e334c544404394b202e48cf8a7514a600a40118009000e00640028991061a3f4c0f290af0912121c240893713ea0374498877d147a010c25b810509fe06ac3058a7081bb294c5268019126a24dc48b893101ba44d287dc3b503da0c42030c009000e0014118802700c20dac12850f78da6174a876c4c30bb1431e7818a3e80c301848e14dbb8b2e42ca627c009000e00143358a5590c628da030d0f71b7601841188009000e001439d841d0da238948bd88d480c336ec1188009000e00144e2802721da431c5328a6321f608c48cf8a750eb6009c0da8a5500be0174004800700c200147b68997132224a4514888515060db442a89ef14d202e471a89f50c2221bc2d58a890cb61b4432985d30326313a6ddc009000e001401381b5136636ec88250fb875243ec52e510594c608c40048007000a21a4541836106da21544f889ef14d243fe8979168a1f700240038005075621745124a6f875229ba6ddc2311b76107487bc86f151143b68768a5c9b77001402e873b1c4a054400480071366467c53a89c50eb6009c0da823121ee27c46dd8997132224a4514888515060db442a89ef14d202e485c9168a1ef00140048007004e08c4876c36104a136ee0048007000a271401381b5233e29d411881eb1b760db442a89ef14d202e418890cf874e0e7a863c02704620024003800506ce0942712c231000e020c078918a9b770024003800504a321a4510408981e20cba01fc3c1016a0c42013c03f04620944544841306520c9c01391330083233c468819b2235009e0048005000e00fc0138041011109460048007000a094400b4ac39c4a08a2128c027007e0024003800521fe454c30890c681130024003800521ed01063c68016804f00240038005158628848808a67011229a40da80410eaa00240038005158628844428a29007e08c46dd90e322220024002800713de08c402e841306520c9c07890cf14e207140138a2511e6233c23182512235009e6818cdd233e29d40128009000e0014013866b23723f8418c80b913e1433e11890838826420a6ddc0890012001c0028ac3144200fc1188dbb065203a4319886721062a22712c2d722fd36ee0048007000a28848db803e811306d402087550012001c0028ac3144222145148d03007e08c471291b5011200240028007144208c419485cb1b764442487c45f08b621044874dbb84620c9c8cf8dba8113001c002800910c627c4118916b0cb6216c5128e5b1386101c69f832701e20014003800910b628948b5865b233e29d402e88a711460e9c3dc87bb073e0e744fd81510c92192c16785d10f5e15e404444ab895608c2712c009000e001456191669c17186c83b4dbb91a2235447e87450f212b0e0208a67007e0024003800508fa4594538919f14ea001c002800910ae27c42438ac3141e24a42d4866b22d12b0e8cf8a75090e002400380051c1511f68cf8a75000e0014004885713e2299c89c89ef10aa29a424380b919d20024002800710ae27c442a8a69233e29d42438e0a8083299c01f919f14ea0024003800500822a0c42b89f114fa27143b3885514d2121c5618a71227227bc05c847d0b592b0e8cf8a75007e21545348487000a001c0048851144a215c4f88a7d138a07ac3b3866b19cd11f64f08c8f08f929f60048007000a4552020c03f0012001c002804121ee2962020c1b5233e29d45338763110a28a468180250012001c002802721da29f452e885d0632218c51283a714d246e46f98a71008227ea53eca6721da06d48cf8a750ec6221451789811452349401f81eb08fa1ca48cf8a7503d6)))) (q (q (ReplayFast.packedGroup 6 0x9400c919f14ea08c40208a8911b2236c5418a7f14e221541b38a7d227229a442b89c513de27c405c8cd313ea11f63109152808300240038005002e010453882310826006446b9106808308c42098005000e0024512801911ae23945418a7f06ce453419380410651009e00c88d7046200240038005147a009c5388a7f08fa289447288e911b62a0c51a8a8906ce104c25590f5119d11f60028009000e28f40138a71003211f48c28a6488fb00140048007147a29fc0138a71003208c44288a2111be2a2473586db21ea4392013c009000e001400b82310012001c0028027146a11f452c8363229a46f451044ab84621044078832888fb00240028007045e11f45109111000e00240028027146a006446b82310d8e104c2558e2521ea234a255c007001200140138a350032235c11886c71ce511f60048005000e08c40138a35004a006446b860d22b60d9c23e8898804f00648cf8a750012001c0028027144a239c54188550c1a456c534885714ce27c41dc81b5138a09461a28e34836b006446b823100c30dac02ec78b1131009e00c8027151223848b840278032235c77a910921b9009600c88d70462002400380050bb6009452b80271442017451e90e306ca299447388eb11c2289453f8a711512458489e405d8012001c0028027144200642f08a37227a2894473892f1469009e0128a570bb6006446b82310012001c002836d10aa22642558a68804b00240038005004a29a42f185f70bf217cc51e89f521922a0a012c05d000a001c004885b144a158400c82310bda239c46c8a3d146a420c54440198462002400380050032009c52e802506c20d7c51089ef0bf22952012c02714ba00642ed8231004a008c0048007000a215c4318a2114d217e42f08a57201a28f2013c0190bb600240038005004e0cc40308a8304a2295c42a8a69036a168c4fa8a7120ee29941a28a5922161e3c874425184a229b40308a830012001c00285e322c909460308a830662176c0048007000a21548698a6913de06d42d1834b068e27d45388a59146a242c76640618662176c118802500460024003800506920d341a78a3514b2295c8068a60804f00642ed8231005200940118009000e00140138061144217d42fc85f10bc227d452b8a71147a03a4090825114f212dc2eb870509f509460048007000a0944030c0270032176c1188009000e00142d18a7100c229641b581b522dd168e1188009000e00142f985dd14ae28f41b690d280c3009c00c85db0012001c002806121ce2264255d0c5036b176c1188009000e00142fb85df21fa295a030d19f14ea07ac013801904620024003800506da27bc2fb85e3017227d451e893113da249c4fb85a3061a265c494915c804f00240038005146e017400280070012006451b885b144a176c8b5865b233e29d401388a3147e282c0da8a5900c2005a0dac1eb0eca1ca2030c5610bb608c40048007000a442c0308a66804f00640028009000e28dc2b085db233e29d41188a7f004e07ac52c910b14ce215451080618bd6180451e8a5706d212aa013c005000e002400c8a3710b6289401389fb0bb645ac0da8061151124be2b082310012001c0028855144217b452b83651c1515861188009000e0014538885514422b1c2ff8a57095603a41b290f8836b196c44d8a7f036a298c1dad04b197506d63ff8231083a233c46a88fb23010186433805d90aa2a0a013d19f14ea002400380050f76470200cc2310012001c00280270032295c1b68a2100ba444202fc813222901760028009000e467c53a8231004e006452b835f13e20da44e281eb06ca29941b68a21036a1d944428a29132228244e18d0300c229e402f805d083a29fc4028d0911aa23bc51283ed0772424c69d8f5d032e0ed449788a4876b08c420e91368467203c4674019876a0062021c8ef119d00660048007000a009c118804314ba0d84510806114f2289411989f50032313c5388a7f0eea44fc88040198032010c52e8005000e00245128027046206d41b08a21233e29d41ae89c50eca319c44242338032010c52e886314d200140038009004e08c40da83611442467c53a835d138a1d944428a291a4a374200cc04314ba00644318a69000a001c0048a25004e08c40da83611442467c53a835d138a1d944428a2919ba1eec45089fb1c3e15844fa4019800a001c0048a2519d206d40138231008629741b08a21233e29d41ae89c50eca2214519892b145e27345148d0306b6299452980191bf227ec8578233212e2a5c45287c50e4a158449b8a6721f7275c879c03d1f9a462426b456180c229e41188027008629741ae835b00be1ee453f87fd0eea43cc87d42338012001c0028a25004e08c40218a5d06b629940da83611442467c53a835d138a1d944428a291a0637e44fd806114f20b7453f87fd114a1ee411990fb13e908ce0048007000a28940138231008629740da83611442467c53a835d138a1d9444290af046628bc4e687251f9a135c2b08a55233e29d43e28ce9036a00240038005004e08c40218a5d06c228841ae89c50eca22145148d0314a600644538c4f0cea416c2c350af80c229e40048007000a28940138231008629741ad8a65036a0d84510919f14ea0d744e28765110a28a46818df913f628bc4c08d25114a1ee453f87fd215e0b7439590fb14ce) (q (ReplayFast.packedGroup 6 0x2b9c1d5885d162d022e56d82071c0a2c6c0458aeb0313104c6ca408b80f601e403b8adb1b62405c7028b1b22723834577876306361a7457f85fd040e1cec0d588eb1cf628a45188a331a4a26444ad8a03125644f419780db01fe040c6f680b915e644fc162820f12e625dc4c489ad0116062420283a9141211046ee82e281171d8c34e8aff0116294437a853b099e24e40f6872aa27f1a7457f81ab087a0ee442d8b16a27b1a7457f83ef083a40ec5734db1840e026404a835d1b62098a89cc33106ae0d5456d91bb15d538367028b1b040e383271ece05163638366b28b0e9c1321e44368af71c7a2c4a6b2c8051ac938167028e610d3a2bfc4378b0710a22c5c46d8e090cd6228c51f89df22722bbc71e8e0ca2731a7474f8afea26f19ac45151358ee61d2a850d0b321421402883c5430a7a1bda7dbc69d15fe17c42ff85fb15e62b5c7db8aee9d07197470f4e6190aa2bca289c529097a144c2e84e598446390610281d89c570d1c8b14e1786da03d2704cb0f0ee63a0a6e6c47309851a7634e8dcc923b2474171469d9cb21a726e3c011029d1a7634e8af31b8e18643018e169b9f0ef46e5c675114d1d7633984830b511a763ae8b1b1c0a1a743128e591b8d1d766e5875c9b731ee43d7475d8eba1a746e386251b711a7634e8dcd962621ac6e6469d8d3a37346e791351635374e4ae81009b9f235c5878e2b125f026c04c88051c811a766e68ad71c122c5c04d809700f201dc03d8dcf226a2c6c435887916262b8c34e8e610e3224bc57586a7220e2bec6e989db13be26fc51f863f2252344409583a71a762b9a6e9c5e31ba6215c56f513590e23732899c1d70749439605c83109b9b2bdc6e68b131cb24392898cd41217137366e6875d1b7938861d588a487770eec21d4e099c123882713c5290c9d317e3b88c5e9c43389c6de8dc71c42144a14dc29b0875446e1978253065138867108b0ea22f05341d151158f761ca2888c48715dd443e08b80d8a0b7416c2c2510b93ae1612883c07900ee01ec335866515fe1b0457d51058cca228a881c7bb21e944068c6843ca1fb384c45150f9829a195a87ac66b0bde36b2723c09b01321ee43dd8e46a1d31ffc58550e7991e29044514ddf8132025c6ef50e58c1a371a3aecaf70d8e1d72721ce611c85438e231840d07d5437676c8226a1a7026404a821d06d2098a866c097012a01e403b807b024e04841b980ad202e0ee48a750c98252049c05280f89903079464050c58a02428428150c3880e430c0b58c78a1872184031840706b60c64193839d073e075c0b481ff048a116a857c2f9108d36963b381eb1b4a3db284bc86f1761423e1959195065141e600980d2a0ef0a143da506393be16b2806c3cb079a01a27f6c41f102e23527f4c6d31f9f05243294f618ab205ec0344f098b2e1dd457184b70c163c247e78fe91ec23fb425283e70aae40348258e0b0d921c540c685d6a097201c362857ca01b20243a882c910913fb66678de303361b1470588091ff93fa67e78ae30eea12dc30585971e123d842aa8d890d22333c6f1806903361bec3628e0b05d6361a7e7cae30eea12dc30585971ec214048138d590e9e202470586c90bae039c0768047042e00ca7b0c0150e9617443a7880915093d76505872a9ea709b43d44f518b2e185c3894f498eee3cae10d874c9bf71f146fd415f9f521bbc378858102be250a77ec6db1d67105c4684e7391e6389640d8e1d882a233a705cae3001a002c0078a2c9b77240c17c884e9b2735445e388e11899354646c88e7179134b62cb890d0e39348e010801f0e5d32263a68c890e9533b6258803899d31dd43fe8fc90e9a322625882230071321e02a8a1d0f9131fe861865298cf35442d54c4f95ae0034007800b13dd2b1e0bb80d0956f2344793832e954f21e443b8bfa951313cc6c84005800a423a1f0c00507c12a1600290629507001483c4a7f800a3fa253ec0051f9d29e60028fec94eb00147a94a71800a3d8203fc00500fd29b60028f2a94d300147a84a67800a2a9a03ec00500f900d60028034810300140404037800a00da532c0051e9100e6002803894c7001455b4697800a1a5a3efc0050fbd29860028eb28fd300143f44a5d800a3bf252cc0051b25295e0028d2294ab00146764a53800a3222034c00500d127de0028c868fb300143ec49319a5a2c3a497c09b012e3872493c17b02de0e822f5c5570941168e2a6852c8ac3187409044ab8a9214aa118c16d029d07a614782b683bf05d40e241b5877222b2020c489090231fa013c5970eea13f2011c729150a008a012c1e90047077c64040198f02005a004c363080e3b02003c1e5061900160138009000e00148818851003200240038005144a010453288e711d22a0c53880230c321884534802514cd008e003800500120064512804114ca239c541802314ce4594012c009000e00141188019144a010453288e7150606d41b589c506c227c41b689ef004a467c53a80298172334a011c019000a001c0048a25008229944748a7111ce2a0c53f8029004636ea0dac019000a001c0048a25008229944748a7111ce2a0c53f885713e212ac1a3834514ae296431281b48957001c0028009003228940208a6511ce2a0c42b89f111ae23a453883b910aa29a453f919f14ea43348988898808300140038009144a) (ReplayFast.packedGroup 6 0x2c0c02c885316250266199830880b32c3c02c80571606026c04c8dbd10d22c1c3b585e6915b06946f4469d807a0d4412145e7900a21222d8c41d064d01ee074835f0655016602b8b030f721f7402c4079807a343c71b405980b22c5a03bc013029d016602b8b030d3a2bfc03c807700f60164579866b10a62184589901711ca219c58d85b1147e0b8c72d88ad15d62b9c1d38de11bbd16c634e8aff00ae2c0c4298b130be2239403d807900ee218480b866b13be34746eb886b10da1d5457b886915c63eec5838ad721a63fbc56d876915dd144e46d88a287b30ec48a7437381720cdc18542e391d206d2162c3b91ca9083e1d888a4812f02b44ad810480b3015c42f8b0280af381458d80571cce381458d8057161e0b14583809707b21e245778b1700b21a7457f820f21ea2bca107c85500ad025e428805680b3015c02c82e3041d025619a8e8e80b3015c7028e671635015e7028b1b00ae274402c405b83aa07fa02cc0571626381458d8b0f11fa2bac02c833106a60cfc6c08ada80b32c4c2f3897300ae2c3c58b809511ae221451483731476015c46b8e05163623f457585130f762c2c04b805b15ae2c4c4b98095110a28a42d88d03105a20dc3d8871f00b2229c68883a715ce0a140ff8df7063116c666e805b15ae1a7457f80ad019e2bcc33585aa86e7340c66e8d2500b62b5c58985e712e6015c58b8b0f012e025446b878d06e62bbc51d88a7074e218c5798cb9090e076c2d880ad0631179e02b8b0f162e025c7028b1b11fa2bac589807900ee01ec80b83490772179c48c81eb15b61ddc6db4919812a2c4c02b88d7110a28a44c883088bcf015c5878b13105a1a7457f85e70bf62bdc5778ffd1b6d1bb614287b08a27025c7028b1b00ae23f4575809511ae2c4c436886910d62b8c5838af71f6e1ddc28940979c0a2c6c02b88fd15d6025446b8b1300b62b5c04b886d10d221ac5718b0715ee434c7db851395b60d4c528888519862b7a04bce051636026c04c87b90f7643a442440959626016c56b87550eae1d945838adb21a6376202bcb131c0a2c6c02b87551262025202bcb1300b62b5c7028b1b0132025c2898b1700ae1bb41b7891908c51bb64b9869d15fe23941718aeb0dda2b6c1a98cc3110925ce34e8aff0be225ca51dc69d14762bfa376c05b15ae0dcc376833f1b032b8c02d8ad710d221ac5838af71aaf0874662c0e906551bb602d8ad70dda1a7457f88e5198a2212376c69d15fe17ec3768aee998b1a7457f88e505c6330e5148d030d3a2bfc4518a3b8cd625ca02bc69d15fe2c5c47282e31c0a2c6c03c807700f6405c6df805715d60ee451d869d15fe23945288adb00b62b5c442886b0bb621b457b8e89219929461dc9099142728fc45240579c0a2c6c02d8ad700ae0d946ec40578132025c02c805721c61192289cb130a262c3a491c215064d22c600880d68ddb0dcc34e8aff012e176c2f88f07019e2bca289ce0516361a7457f8869160e248c3ba8aef0bf622c4575910d1bb102561ec8b0e80b702547028b1b0d3a2bfc02d8b070a262c5c4348b1311d2390c57540958dda144c58b82e30d3a2bfc02d8b07012a323c4348b131482228c3358e6085c7381458d8e47161d0afe21e8441057e0b8a4d6c43d088224dc15f898b05c525de3ff88fd0f5b10344674095812a016c583885519851bb6587805b160e381458d88f51985025604a851380b62c1c4288cc2812b2bcc5878e0516362c5c04a88f51c8e0f643aa878922221c9a1ecce0516361c7c04d8099109a1ffc6c0409580b63a1a045c78f0a05016e0458aef1c2a0f64289808b15de381458d80fb0e3e284c34e809b012a016c3a58d33096218b425285028a27022c5778e0516361a7457f809b013201e403b807b07b22c4c2ff85131c7a44e410e8adb0eca218c80b86ed191e28bc4428b0f11ae3312376c1eb1c0a2c6c04d80990e522c3c3dc88050eea2122289c08b15de382457143d99c0a144c58d408b961e381458d8805058a2c4c0458adb0eee376a045c6ed07b2235c7028b1b058a2c4c47e8aeb06aa39ec5178981145233744778b17011600f411f81eb15be1eb44b9c86315e524be490894d017d1eb634e8aff0bfa471a1ecce0516360b1458988050dda1a7457f85fd0116026c04c884d0eee2b6c1ab803d07b2026404d8e0516362014426877715b6212c3dc82c516261bb43948dd10f5a2bca1ecce0516361a7457f8a11191e260c517823f110a07ac47588e51c8a2b7c57583d9162d1eb60f5886315bd1bb67028b1b0ec62c4c289cb0f058b23d4497408b81162b8c10382c50e9a2c3c3b98e62858b38145098b1a841f214458b408b9c0a2c6c509808b1626081c700874c8117381458d820f15d6104c7068aef011600f489c87630d3a2bfc2fe8207065e036c1628957139228a408188850dda2c3c26c88051aad0b16045807b00f201dc1078aeb040e381458d8413064e0d6c80b822f22723834577876310f603ec4c882c515ce144c2298d09161d144e7028b1b08260cbc38f8e3300ee015c03d805b1bbe424c1cf8ce111fa054407a87990da2193c3a685130f590b1634e8aff15561bac58b885b15e5083e7068aef011600f41178e05163644e43b1887b0d3a2bfc2fe820701f610cc0d588eb1cf628c4519895b1256040c06d832f06560fbc20e8387087a))) (q (q (ReplayFast.packedGroup 6 0x21dc5c2842508462adc006800f001628f255bca7d15c62adc4058bfe956f29f4571885517c2215c5b48bfb10ee2e142098bb7083a2e7c55b8ca717fd2ade1dc8af5155a29ac1f786a70d961b54465857317ee2fd4335899d1472268c4df838d04ce36a43db8bfc94fb29f455b8b071bee15ec6d388ce9bef29f455b8b0711a2369e47a8bfe960f1b6446888d5111215e42e84ab794fa2154429885110ae2c1c43b8ab711ee23e447a888b1b4e23546fb8e01185a300c6108bf116f22e545e386d11bb23e8c6098219167619745ad835103d63f0a700c85710a62c1c53e8ab711ee23e447a888b1bee369c46a88d71c020ca40cd8ad7043e08647068b7517fe3e8c5e188551c1238145a44e0998ee28fc50588531e4638248344e0d8f722b0c7994e09877231dc51f8a0b13263c8c8248b309c0b2d3c7158b1c9c0321dc5c84df790ee37da6d3cab71112222c47a88f911ee21dc42a885110ae23146d38de91bef0c9c5c84de985ae2b5a6d3cda718062e546f0c0f10ba5369e6d385d301e2039c5af8b8917062dfc6efce2b1641369e5c28be116d22fdc5db832901ca38ac5954ab790ee2154429885110ae233c4688de117f22e145f08c0316d22adc16b8da715ae066c194836b06da2d2c6ef8b2a95af015c56b4da78f762ff43ff8bfe956f015c42b8de116d22144601885517c221dc5c2885317f223444678327065e0dac1b6819b16962adc595875b0016369c40b880d1e65378646888cf10ee21446ec880d188a233c16b880d102e21dc42a885310ae3ccc6148bed16ea2e44193836b06da2d5c59b8ddf8eb6369a6ecc0570db63d94006800b1c1600dc01a832e960f29f45fd8b071606234436d8aeb162720346194a7d90ea2c1c43c8875171a21545f4885716e22c4c53e8dd911a230cc4068aeb0d9a066c60c832906da0d9c6edcb331c562efa6ecc85517d2215c5b888f711f2222c60c8bbf064e0ca471582d71666039457546eb86961baa515c5a11bb1207e2ff8a2a903b1efc85b469f903a021c40f469b8d36019434f46eb8ece1baa012c01f0049010600f80409bb317cc8114dd791d240826e6c8e9203136fe53b8fb494570d545154a6f868a29ba6dec3451f3d36de471903c9b6317bc7e04d818af63d3a6b5c7691eb534be4048f489a1f237473b4ce5901e1d4a0c2c3632231028e0c280a299c30b3c7fb4cc38ae2373258dc0a921012c4e43a8aef10ea2b8c583c8cf160723d46194ae390ae21544298a7d10ea21e41f78ae3171a2fa46128b71084a104c211841d177e2e9c5758b031866329c47a86cb183219ac474899d208a28fc59989df13263abc7b6848716a63b8c5ea4b03884a108c5758aef901630ca575c057001a002c00789ec95c721e45718aeb100a2e42575c85710f22b8c5af88551706214c5c58a7d15d62bbc0ce8ca717212bbe57f8adb082a1d345bf877b0ef20ee45a0825117012bae43c8aef17212b8e42b8a7d084a104c2118b03160e2bac5718b6295d72bfc577885715d62dd2583c0570846109440c8b0700162b6c4478a8306552bae4298aff15de2c3c5758c28961f21545f64aef994e1dcc2bb874a95d72bac577874b0aee329c5ab4aef8ee62d5a575c3b9068a38d4575874b0ee61de45ec4aeb8aee12d46538bd895c7214c5de8b4503d628d440c8ae30e9615dc6538bc295c720644298bbd10aa2ed453e8755110e1de44668bb30d961b5424385df17763bbc6734a3580ae0034005800f146929f643a887910d62bbc5718aeb10a621544288857185a2fc461b8b7914fa104c5878bc694fb21441948327044a088c7c08057119e2354443819b0e9615dc53e4b0f884a108c20e8baf07522c0c5ad83451c6a2f743bc8b07161735ac57f4b0780ae206465b8adb0e9d2c0e02b821d0ef62c2a575c86b10f22bbc43a8c3515d62f6c5818b07161d2c2e69e8cb70e9d2c1e435842510ea30d456d8819096a3d346214b0390d62c2c6244af781523392575c05710d6312442e8b7710b62fbc42c8c2b10ea30d4571887915de2bdc0f58767197228444cc8da316722bac7568e73082623cc19388cf0446206453e4aeb90b230ac42e8b77178a3db45754af780ae21ac624885b17de2164615848710ba2ddc43a8c3515c621e45778b5915ce3b0419585b1084a104c2118bad178a0ea457b8b3901c22a0c40c8d3d0eee310a57bc347214d2b8e435887915de21d42e28af7186a312442c885b10ba30ac5f78b7716262f6c58183a7160e2d645738ae306c62f141d48bad162f10741cf832f0326338407a4b0790ba2ddc5838365178a0ea4575cbad083a2baa589c86b10ea30d4585831f161f35946214b0b90d621d461a8aeb95d6233c4028c42960f08bc42e838711e644346214b03866221ac2e284871c6a429c5718b3895ff015c005800f001a298a57bc05710d621e4577887510a62154428836111160dac448888f06da30b45f88c3716f22d6c59d80470bc6368c05c899719a624a45ee85ad08ee13fc57b8425063e32dc3a64af780ae23444678cb70e922bce0cd832e95df2e544288b9295d723bc6214ae796b2087461a4ae386da0da45a5886b16b12b7e06280aa95b7015c6974ad7801a29f251dc8711805274651f8e7692e725744f249318cd63f0a48cce790e71179e1ad8413064d026e3358eae80b319ac4ee405780ae) (ReplayFast.packedGroup 6 0x215c5ba80fd11ea44fc53e88050ee644e4467513f90ae2dd407e8a5b994e1fc64028a7c89ab184466140fd90ae2dec8aa80fd09aa184442b8b7b18ea453226ac85716f64534429885716de21545b38b65090e1fc407e8b7b16ea21445bc87bb0ee6296c5b68907227e23747368b6316d2356430690170ba6174444c81b901ce12a41bc871b163e2cfc2bf85f70ece135289fc85716f644fc8aac87116d144fe42b8b75120e1dcc4298b6f10aa2d9c24387f101fa21445bc8d590c1a405c2e9818d01ce1c5c58f865b0bee384c5454a5b90ae214c5b7885516ce2d942438b7b10a22de43dd866b0a2617bc70947f190ae2dec5ba915510ae2dd48b18b7a81fb215c5bd8b7522b6458c42b8a5b0fe22dc48ad8b750ee61d2c89e885116f2214c5b787bb10aa2d9c7628b6d11b6144c51f8a4313be280c07e8ffd1d3e2d9252dd15b10ae2dd44288b7922ca3b145b688db14b6405c4378577226a2dc2762c8571d8a44fc5b486c5202d45968ad885716ea458e42b886f10e62dc45af877322c308943a6515b90ae2dd44288b790fde15ec8b08b6d11b6296c8ad51618af6215c5ba913f22b7405c8aac809229b21bc5b8513d90ae21445bc885516ce19ac89e4a5b8d4e215c4288b7910a62dbc3dd8add14b621545b38a95033a065c89f8b6d0cd62a2c5208a3914321e94438826716d20e943698b611efe2daa89fc8571d8a1b245b450cd8c22433289ecb6d0cca3b145b586bd16d144e60ce874d0e9615dc56d50db85620e72762c8571d8a21c45bd88f722b5428611081d89d8b215c76291190af61b3440d90169d8b215c8aa4e6d8b8a215c4288b7910a62154736913916ca436c762857b202e44fc8508b7b101a2dd2850c0570c4223745b18b750f12165c8a9837b06f2011c85050db80ae18843668191227a2dec46e8b6316ea34b43c4859722a60dec86d4ec591ae215c4288b79229a2dec36588cf202e0b2c5ba87891d89453602b862111ba2d8c5ba878922a63b1c1bd837905e2011c7b19016a27339b446b885510ae2d9c4288b7910a62dbc89c914d22b545763b98b74a2b7215c4388b7b15c6233a8a6c4870bbe45348aac87516e145362bd913f202e1b0c5b5866516ea16a43fe89e116e6323c79b513f90122dd289ec8d70d9a06740c88b7b11ba2d8c89e8b74a27339b446b885710a22de44298b6f0ece1d6459f8b7116ea34bc89c857b100a405c5bd819d032223745b1913d86f2345a89cc85710a62dbc3ac8b710ece2cfc3aa8d3d10f22d7a736c8571cda44664388b7aa223149c886c529098143a66928cdd0e4e22742d450e380ae1e242cb862122a61c4c1bd837921b7011c859850108de3622869c5df1b5925ae3c4896a9cdb235c57188d092d7188427c40fd80ae215c4298b6f10aa2d9c4288b790cd62da44948eaf090e2d942ee85ab12d612a407e86a70d621aa45bd8b6b16ea23d465388d1100a202c65484c7032a39b207ec6f10b8e434c07e8627163d43662a5852ca1a702b437885c7034203f443c80db163e2abc09150cd98ea29f285bc5dd0d521bba840cba503d62d0a81ec199084d408e32c864f02de053a810c4f908e6131a80cc0630d493fde054814e9f83015c4688e0111993ede19e83f11b993ed602b800b1505376e5f48b711bb630627cfceef17ca19946034f8189c6139c2ad4f5b983a2fb487a8bd89e9f09fc1ce4f499e921964327816f0aa21a927a4c5690a8e1672783c3e70cb2193c0b785550d493a3e07385d29d1317cc86c4e8784320c9a73cc0b9068e436a733c1c7039205c402281249cc7015c14187e89cc305dc1f64e5586d60e940eb82289c8f066c6f44e45884638ca721c6d91c7b20544664e33902e233a704c2d91041381636c8ddf896617426c5c057001a003c0058a24960713fc280854f09492ade47b8e051de929f64288a7d07de2b8c55b8c03186e21dc5ca8413083a37dc5e38baf1606308447b8e0496071b6442b885116f221545f88b030ba23ebc2bc8b3b119a235c8224b038db2214444488cd1016311255bca7d15c621544298857156e377c36c8b0310ee382470288cd102a202c2bc85751e6617442ed86150c22362c5f68f330cd638cc6d68c289c672e045b28b27082638ac5d94d8b8bb621544298be5182e362c6d6865b0cca193c6034e098db22154429885711ee23e447a88c7111217442b884b31c2a30745f68e0921ea2dbc5de8b8b1c563ebc5984e158f721ebc7994e0997662e045b28e2b1f5e2c9a581cb031c122efc42a8be910ae2dc455b8ddf0db229f470288cd183215e471585d10c2a2cca704cab71bbe1b6447c8aef1199377e55b8a7d1bbe38245df8417082a2baa704ca7d156e377c5818e089c1b0b2c1314e0990ae29f455b8ddf16e237dc5c683330772214c6128b05157a21545f48e05183219ac4748e2b1cee2ccc51f89df132602641858fd303d602cc5a9804106fa3b5c2d485ef17a9381602b860d0d8e174c46685d11c0306646544ddf9bee215442b887716be2e0c7008e0b082a0b6420f8b7f16fa377c5c486c711ee23326efc85716be21545c18ddf10a62e2c715899d164228fc4c98f6d16820df470288f51721381644c878b1721380620b81990db62dfc2e98ddf8c1a18546ef8b889bef015c212842315b60034007800b14ca2a0c448832a956f015c53e8ae317f6)) (q (ReplayFast.packedGroup 6 0x101c10e80e901863fbc2ea85d90156012c307814121791cc61af841d0b620ca47d180e501c22fec1128ec104462b5c01a84bb1032489c467874b0daa1b2c2b9873107960f0c1e683cf02a224541d28f2905111cc61af90931a76054403180cb05120c643d7873103fd48a61988c0516ba3e8c1a984071791489e20e88d4a44b0b2417e51498ff24522911c3651a7d36ee3bb8dbaa443105c467521f9d4a233c4058fb4a43b087419543d587ae0f5403451d38ca6193c0a2852100d1425621d8d2b0611369e30385d09a6323c477a434390d221b45c6433f86862c9419f8b2086870d541a18b7e94931c7484a8712822323a4698410d99b62aaa084c33124360cac7da8753097628f407a874d0ad60c9c20985b1119a04240868da7180104365db887b06920d4c5b48b4b0eee217448a4109976e0cc447b88fb11e230041a4835316d22d2c0fa81d91492096c088810d02121c5418c82a723a5486e211918aa433340c68852179a06335a7cac74d1f2a1d3a90ac2810019484e40d88cea4232fec4378c04a41f20fc38b520d878e0f14034520b8ede2c2a1e9c3d307a201a2904c50b128532b66f987bb1959481e4028bfea40b23ec5ff5203880e0c9a900c87117f90a6e150829aa1c30a7487051ff84f20e728fec8cf11a20b4c2bd800aa3f70e6c8db475f8b2e182c2ea850101c6011a3abc75716a21d7c61247578eae1d945a94f61983e1974608405780ae3d82002c05700090f8602b83e0950b015c5424a8380ae2a0a7fac0571fe929fe02b8a7e94f3015c53c4a7580ae29d2538c05714e129a602b8a68801b015c006400b80ae002a007c057001d3d9602b8f648d2f015c34b47df80ae1f7a34cc0570d31298602b8a608fd3015c3f44a5d80ae29726c7c0571b1d296602b8a5894af015c52b4a5580ae2952529c05714a532de02b8cb6808f015c023404980ae0122654c057195101a602b806893ef015c4fb47d980ae1f628fcd1f7185a214461551f790b2214c62451f581fa2ddc4308c2aa3e7015c1ce839f04fa0514034416386120c3439581630a8224e28f8c775100e47be25a8750a3db015c56b800b001e003401c8750a3d720146b2874b096a2b6a717c3691c5d47a602b86870d0601a28f3c86910da0842096c939025a25128f2c2b10405478e02b825b199201228f0c3691f45477e1a3907ca3bb23ec77a501380ae003c8094e9580ae1b5436b8e94a3b3015c8ec86db0db2002a8edc7bb1b59476602b86db0db200347b28a20a3af233c6f4832ea3ab1c5c38d85510b35403602b900ca3a705ec1f4505b856a0acc18c504d8dde413482d51d18cd62a2a8e7c0570ef213f427c8627008d47362e885d90c2603ca415c829105544de46d9136a02b015c00790149c03015c195874f1c021d328e5c5752393196466c864f238f05bc7fb51c59886239460e51c391ce2f0a764c19d1d91470616b8226a37f015c346869100d146f63418656a3771ed43d782d3050d46e602b800d0016003c4e151b785a20a1a8dacd93189146be5cc88e1175901761bc890900b946a62b884730a55467e00a8525051146763bd874c99931df4664519981de0cba8cac1f71ead464604180870982004c07a518b903623528c4c0fd16ee407c436886b10ce2d7c5b48b7b043a0cbc84380f1202e206c8d74ff783263fda8c2c71710761c528c0c4bf2097163c825517f833a45ba8bdc76b0e9945c62da8652a2df0654329516d828a0e8a80fc0fd16ee407c4338b7aa2d703140718122a03f03f45bb913d203e1b644358b68a03f03f45bb901f084a108c80b513da27a2dd28a2c1c10e3544f607e8b77227a03f45bb9145084a407a8a2d16b228a405a8b5c0fd16ee108c80f514581fa2ddc436886910d62d7c5b88b690c8712fc8d641878c8618f40c39144a2c7202c466514d8f1a213a89ec80510d22dc280fc86d16bd39b637e8460955f015c423884505ee16545308a55116903f642b885116f203f45b98aaf16ea28345bd914d0ffa1dcc3a6901f11ae236c7368b6d16d218342e98899064644f288cc0ed00f943f60cc80aaa03f215c5ba914d0ee603f45b987fd22322da46ac8ffd22c61834444901f10ae21445bc8b7501fa2dcc8a687fd22322da48b591630c1a2db442a8b670cd6214c5b78ffd16ca121c3dc90fca2c7458c42b911916d22dd407e8b73155e28345bd85d301e244f28b1d14d10ae2dd43b9911916d2356407e8b730ffa2abc5068b7b22c6405a8b5c85716ea03f45b9914d0ffa3ff45b287731f9212f46ac874d155e21545b385db0bee174c58f80e301ce29941109016a233215c07e8b73155e2dd450691189cdb215c07e8b73155e2dd45068b7b10a22de473688db16d9453642b80fd16e62abc5ba8a0d229945a642291678ad240728b2c88d110e1c4a8aec149085601f28adc36722a92abe42b8aaf16e945560cd819d06512abe557885701fa2dcc3ff87fd229b45345bd513f85460bea89ec87316bd410e44784629d8b015c38281bf14ba212a66fc2191b292cfe3b9913893bb27744ff4aaf90ae44fc5578b7b119e23d45ba4aafa27e44f442b885516ce214c5b7886f10e221cc5b88b6916be410c5b2848716ea1dcc8b1874b1a7a3b1425485cf167e2db419487670bde337c557513f90ae45545bd886f227e2dc28aac85714fa44fe8ae913881fb) (ReplayFast.packedGroup 6 0x116c16782a3006a2a0c1448f65217948de60c88e5246b217461b5231a46230ca919c5170afa153c23a523191fa48ac469521ba45e48b4124810901de033c4349231177e0d6c193921b11fa48ac46986d91f6a0b2422e846307ae0712918c869049248bc0678b33245a306408480ef186606ac43485ff24563b4c6058ba711aa233c35388ef186e0eac808ccd70cbe4042917c869049248b460c80cf1666042407783ef083a108c2098ba715062efc36c835511d630cc64f8c370756373490b89b51816340c4d28fe59a220e3c32d8fe4a42f0eac6e69217136948b608480ef0d8e486c47d88cd245720344058a82a43721a41248c3285ff098c13082ab05fd42f640a88d48493042482d90bd0ea612fc2e78248a4333e7c45350bd821203bc1928225210e2a0a73fcd031d9d34861ab803d110a34840804e2392ba29126a5c357007a352c442410990d221ac5fd905b02121d5412a8bcd03771d341128b0a82130424435886917f6416c0dd8423064a3ed42bb87528377033c4358b2b03762edc084886917f6416c7118c031cfe2fdc90288ce9cff1a9c40f866b0215388e467873191de2ffa0ddc1090d4e033c07a80a510d621a45fd905b165621ec2098dc506b621745a5906318060d5c7da86cb0daa2afc5fb8bf51b86197c4428a291462340c50188a70de20e9c0d0831908b6466c15582fc821321ac4348bfb20b606ec0848bb7082642f20ddc255179a486c0dd84b51f6909563b1886117f1042606780f500260424398857104aa1302398c86b10d206ec5fd46298eee2ffa27dc77d0ea106ee82d8753064a2352084c86b10d22fec82d81bb179a042412a857d04910956435886917f612d4124d21b1f69042643581bb179a21a45fd905b1bfa033c5958355244e2e7c07a80a910f6486c7da858b157e042444241bb90d621a45fd905b1bfa033c5958355244e2e7c07a80a91cf604265148d03021104562b584c08213218c42e865917c2300c5fa86651a21041e17d8eb4819f21ac1af87310376092412a811501ca03a482d9063150618a404082230e9a0c9c3a98755082612d42b585770ae22edc5e68109019e21845fc8dfd020e042e4318be0820f17d44428a291a4a340c65c81db0632217481183a7180644a45fa40cf90d62e7c05680cb019e042c083814f17c217d427d871b1c461c5446b8c030cb639fa27dc86b17c22fdc27d88eb17ea221432a8a290cb6322a314c11501ca09241af81bb04aa418c54184bb0c5142f646988fd17fd418e1128423064d18a612a81bb022a039482d8753043a18a282dc81910363ed2314c1bb04aa045407280e90e961d4c192822504922a0c314886b23362ffa6e1c8d7119d18a63aa886b16962edc43188d510d62f841a9887b0d961b545fb8c5117ea23ac32e8885145233742d484771e95045612a824903761cc41af886b10f635141958329243a08941118425006e2b6c25d88190e961d541f48b9f176e2d2c1a9811510c62f8431486cb0daa2fdc6288bf511d619744428a2910ba48646014711922a2332314c87b24561c4446644fb90d62f8443d8bf718a223ac32e8dc31109045643580cf037609541af832b044a092411180370652109456d84bb07d22f840568d45176e1cc443d81150d961b547a58d8117ee31444308bf508ee2ff44758bf910ba19748318c03147e2a2a08ac86b019e06ec12a835f065608941248223006e0ca42128adb09760fa4065921d10321d2c27d8115245621ec314905b0ad2148c28b88610f32327c47d86a30e31416e435922c89f706ec12a835f243a0cac1128329084a0924111803715b612ec1f4886b1a8a033c82d80cb10321d2c43d8127038e13ec85e922d8afa163c5ff50bd8ad2148c28b90bd10c21e6285ecc9f11f61a8c38944fba416162c2be83e709f5416e4358819097648b21f4cf650bb10956434886b17f606ec1af8fa3084a108c57586d91f622fa42098bbf01d201ec12487311f5e17642ed86130c1e12e46618bd5183200dc475821503a62d4c02583530ed222145148cdd04aa02b406585ab029e196c32e86511815095618c811f02e6071a124c1bb0e620d7c434886b10f6004407080c31a8a0cac194842515b642f45fd908f0db202ac7d785d90c1e15ac2bc922904aa0924127831902da2174466891507d2416c42450bd83761cc443590bc8e23012c092811f0e2218a285ec35f01c20cac194842515b6206410e8d4501860044055922f245242f425a804aa45f109436a886102a6018c0b681ff063142f606180e1015635141af832b0652108c2128adb217a206410e9229245b012c915cf4d17fd48a6092811f02d2071c38888cca17b29fc36c85d883771cc41af886910ce21ac6028c3917623e8c03d80e9044a08741118d55006e030c7f780ab0096065408f8a79085a06ec0a94d5590ce21a461c821d16ba08944358c0501d22b4458c8467097a35a47f785d50bb22fcc5ef85db0c1e1a9c0ce876918462b6c53c857b1e9630543a584770cba16a44ed89e1137e323c31f9039026a311c3b58c2f094e1cac29980248e630d7c434886710d621ec3988c0518723e8c03d80e9044a0874111840708362b6c53c8a7f24522d745e48c151ad22fcc85e8a051fde17542ec8bdf0bb6183c7a58769184611dc475865d1aaa16a285ec07b06be3e8c20d822514fe))))) (q (q (q (ReplayFast.packedGroup 6 0xf44428a2f139a135c4318bf3090e218461741cd834e3ffa06fc03d01be10ec120869d053a073206fc2e1126a01544a789d901be01cc2c3524590ce04244358c050bb2219c43481091872491428b524981de1762923c777188d48fe433810910d630144348c390a2e217491f52458332332c623524388222b6c1ad840f24833ed4195523f9b2610442078c4721d212fc91ec00d246d43a666585d8a097088c5024ccb864a433c3a9451790ce21a40848c3910d630140678b3d02162d741ab8ccb0bb2036c07880ef10c217446178f5910c621742ed8bf3189a48bc1038323044a088c7da8a05247a235c6c988e51846311c305904b17be145c01e848707aa43a422f89570342040a91ec4670bb604244338c2f019e2cf41ab8ad1163221a461c886b180a22145148d03004a2f7c3058c2323a219ac62088a319d220442928e14804b0d5c4428a291a4a34846a58dfb016e02c4012522fa45e1d4a665c10b16ba0d5c25484b717be18043b4803d247a3404431886117e630bc42e8ccaa47b042c5ae84b717be00f43b48601097e12a41ab80f11f6a08944308327185e218c42e835b17e6332e6c98487199639ea91dc81310223ed2917cc47219f201c4048fb484ab213442282af05f508de4c089cd0482136416e857f109904264348109084a095407886db1a8a0cbc11b8bbf1bf2235211bc109084a0954078832f0db621a411b88d5186637e636d80f10e9217623abc8d711a108de08482550db610944349127046e235c47388d3100a30da11bc109084a095436d80f106520d744348237219e2d4a11bc109084a095407886db23ba08dc2ed85d2846f042421282550db621a43ab8237219e30623abc109084a095436d80f106520d741978083244e201411483151db108de084842504aa1b6c4348237219e2e9a11bc109084a095436d80cf10d208dc8678b32846f21a4084842504aa03c4194833106ba1b6c8938757046e48ba3abced3100a1ffc61b8c310756218461287571a0a37e2917c4250db6433c60542378212109412a86db224e03c4194833110d248bc434886d10d6433c11b522f986e433e40288d484ab0424212886910d62fec12a8c0317fe254e402804284ab0424212886b10d22fec12a8bb71a02066c5ff83cf900a23f4469425590d6042421280cf165621ec47383cf04aa1a9c0cb86cd0dae2afc5fb8bf50356197c37889ff1a06344445390cf173d0f3e4358869240e2fea12ac109084a2352085c35d1d810426067886910d604246a283cf07de10742118953245e2cac5358bfb15ea2ab45db8b9f240a0d542ae88190d9637f48908c030346042c25a8bcd04aa39ea085c81902161d543a5410b910a17e408541a3875628a45198d03134a24ac6888e2107660e3421d843d02c2150c15d81a3128548be4a983cf084610740848d45019e1b1c91792350bb248de25e84bf001600e291ac223001a206478a522f99f61b1c4348b33177e2e9c5758be906aa17e4774cee90bb144ee0b981c29dd30fbc654856b0ae23ba2842c8fb18653ba643486c7224230dc4738cfb17d21b1c43483ab1dd226d4514843b110a0b743aa8c3311f62132774c3ab1a0626946889129071e196c605812b0ca1254e1e78423083a0fbc0848d45019e21a4435895316662fec5df8c19174e2bac1aa88eb0db2421461b8dcd242e26d46058d0319b234442b88ee8a10b1b64512cc9f1865254e1e78423083a0fbc0848d45019e21ac43d922f12a62cac5db8abf17ee33ac5a58bff144a201446686a72276300c42d8be1240a1b545fa865d21094816007800b001a28f289dc355173e373490b89b717ea347436a88850eaa47b2512c35510d62e7c1f788c7119233bc60183ab1b9a485c4db89b517ea347468189a5110a34441c787550cb604ac63f91ec92a70f3c211810912a6231c4648aff097e17624a9c109079e108c4a992051199254e08483cf12a60cac198886b1a8a108c917841d07de033c35388cb0db21b447b291ed2122002c8dc8a35001a313c57d8755242e207c512865d227548be46b8731240a233436c8f65212248b64758a34a40b32a440c880507d23bde0058dc3801a005a4a9cadb0db2486a398cbb711d62fda1e7c1091a8a21a4435832f079e1cc491b822515ae20646e1473191ae1cc45fd8bbf1a62239c61b4731844a2b5c40c8ef6879f0424197886b079e1cc41128ad710321b2c469921b24091cc6434886b17f6477461943cf82120ca41ae8331065e3514067886910d6254c353873116662fec5df8b5318321b643688ad71bd2302c16781ab0bfe21a4436886b119e48b461b8237079e0e72916c8ef18651cc6353822515ae206436c86d516562d2c5fa88cf0e622fdc5db887b122a300c32f9085a17a207a4a9c109065e35144a98225210a2b5a90dc22514fe176285ec7550ed235645858bcc92a721a443d8249217908de32f85ff03562c1455e8ba70756485c66b83f507e628fc5218a4512b23474501892b110a1bc422086ab046e2514081810512a6027c06f50bd91a2235448a880b1bd109268938c328213033c434810901de0924599922d183217fc9179237243642f45df81ab246a489c91cd22b186548d635386d118160f3c1cf812b2472197c91a52398de227f431f43cf874e0f3c8088c36a17b03bc1ad8c7907860c9c768839d1db2) (q (ReplayFast.packedGroup 6 0xf415c81cb03d600a45f9900b015e054c4be89c9047e135c8f3847b1bd5054e69289910e520c24051c85b113e313204bc22f10ce21a461c886b180a009443d80970146054c5e4838711d60cac611822504462a146838a0482a7219c4348c3910d630140a9822308561044207800d097e07e42ec415390ce08bc04b80a3167a22040128b7b10d230e44358c05140a12f42ec85d502a60cbc1128a85184623946238c4d02b2333c3ba8bf31ab2003c3698c150cba3f0c0f580de82b3219c61188e5189a21ec42d8632819f11dc24b80ce82a721ac4338c0510d230e425e8b3d110221f40128b7b10f6104420782bd001e1d2c3a98f4b0d8a15cc103847709e618cc5ef8f8d007a033e61781eb1a7208fa051c86710d230e44358c051fde012c051922306ca2ec4194832b1aaa412a051c8d71792364c4758c471846183c2e985d502421b1436484bd037a1c145028a570856003405f809f8596212a04bc22f10ce21a461c886b180a004405580971fde012c04f8bc911d6308c30791a10ba617540908197246e06f411281530832466204fc36501460caa04bc011045e219c4348c3910d630140128097013e46640ca840f246e492415e8752813f219c012886b180a21a461c822f0022025c59e888110fe2dec051831f013e17642e9921b096e1d243a38147029204ec5ef8bb1182a033c67b8bf3017244bc6698109989a037e42c8c2e819f235c43d8c230c6623946238c4d14ae211c17b844f0d2e22d204fc2250022235c43d8197150a002c53f8c231da215b42bd85d511ca311c626809f14ae211442d87750c65027e0b7816d116a027c23040a3844a235c1948d3f032a2b6c53c921b14fe15ec0a98a8500c605bc0b68169184611944729225189a22d404fc8390e95025e43d8bc9070e23ac194832b184606541128a8524350096434886710d6033c0848b3d180a30e405186a702b2009425484bf0b92173c25e84b714ca33ac5ef8b5d0ed200f41ab809707de067492192371792106404f8c230d7a037c42e8d9281bf219c60a8bb106ae00f43b48601013a2b4458c8a8710da21ac73d8a29145e28c451989a5138226044e6895b1256135c26c869d0a72090405580ad019234840828bf3034e11e406f42418a7204ac0a983930c8a0554234855f126a368448b826f0a29027e30088eb0356207c73d865b145e28c44e6895b09ae041423b80ad0b4e170c5f940978b9e33ac5ae8357096e2f7c01e87690c0212f42e48a65065e34041128a85179229fc61188eb0356065c73d80ab012e28c2012c867021221ac602815901461a9c4348c39019e2cf4181835502162d740128a0501de46642ea8d01040e089454285db1792308c47581ab013e333c5f982410016065c36980ab182a02b432e90d70b55090635386cf0af63054813865d1eb2207a012c10910ce21a461c886b180a0d540858b5d01462b4458c80cf167a119c12080db0336161c5ef86010ed20c5c7da86c50af6308c3a9820710c230bc431885d17e631344728024862f0c5c61c45878146219c0848241033621a461c8299001e0c5e112922e8533219c4348c3910d630142bd8ffd188d09064338869021230e44358c0502b20d540858b5d01461a9c0678b3d06060cbc2ea8d01040e08942ed8bc9150a308c47581ab04821d2c2bd800f0da6305404f8ccf17e6197440f86f11eb227fc24889c108ea141431e409f967a308c0d588eb0bb60d5c5ef8769007a39ec6a58a311466256c49581050206377404f4241967a308c0d588eb0bb6081c1ab86a70eaa1d1440f8885145e28c44c0895b0b0e2f7c01e8d4b048204140818299013f027c18b4587999e13cc5f98f4b0cba2bfc3698c1486ab219c067810910d63014051819d06aa2b6c19288691872056415e85d50e96219c4358c050d8a21a461c887b188e1dd428bc8630c650d5643381090146056415e88690ea630e218bcbdf167a39ec5188a0312b6176c58c8a8710f6308c31981ab103e1684082853b02ca24ba15ec19d0af60b64121c00b001e28120acc0a310ce21a40848c3910d63014111815919d6042c2e781f9817e1d4a0acc86710d2042461c8223014621ac602887b02b207e425f85cf065e0cac0ce831683f3088c70787530af602fc215819b1f6a433c7ab81f90f310566433810910d630144348c39096e383c3ba8c46817f15ec0ce82d90019028e4338869021230e44358c05019e145c92284bf096e2f7c2c3894f16ba1da4084886710d230e44358c05248a12dc5ef80cf167a145c25f8587129e2d7401e82230396490c5e483550c0212a491f83ef16322a1c4368885145228bc51989a51302273449580bf09ae136434e80db0a720cac7ff817f08362ec412181d904ce0e4c1c680a302b22542121c601110a28bc4c0803d0396219c5688b1910d630140ed81f91a96090c61782bd23ce121c4bc8bf300ea33dc2c08c229fff219c4348c3910d6301425f8317801a0b4418b81d8929f088c1ae8ceb03ea06647da82cb23c502fe1aa8601110a28cc4958a3112b628bc4e6898115a22c645438303007a348426b84d9020614e40d3869d126a24844a680bf0162218c5f940bf922e11e405f469da1c20b84121458790ce033c0848b3d0a2e21ac60288691872491425f924317920d5425b8bdf0c0212f4254923f140a03bc6758b5d0ed2) (ReplayFast.packedGroup 6 0xaf20d8c21d1c1e1d4415e832e830700944338b7b02a62f241a480970ec622145148d2510d6301443d822f03d606c465c820717e635a41c3832a82b321ac4338c050bb21a9c2ed802516f6054c5e48349012e21a461c871f18be2d740ac8fef1ad2183c5ef8bf318461da44428a29144e28c466e8d03132227045018dbd1fa636c4623876b1ab23f243a58c410fde060c11bcde90e9d060e5438b19127a286c49a895f0d4e2b440bf86d3182a197473b90010c7e1f2c7bf813682b3219c4348c3910d630142ec802502a621ec623876b1ab21d3c3a5821d1bd20e1c8aa415382a6219c4348c39030608745ae8207012e161c0ac886b180a1d543ba876b17be30bc0d885db0c0217540748b3c836300944338b7b03d60d344358c05110a352c5148b3d1a4a03a46b48cb917e5054e012886716f621a461c8183043a2d741a68223044a081c04b858702b210cc4358c0510f635647e48ad71d5a03c42088b3d008e17542ec83290bb62a140cb86d3184630540d880ab140a08dc6178f5903d6054c6a58bf3199e2f7a11bc85f0c66124423a84fd0b2614ba0d8c5db16f616e48878bf302ee19741cf8fc3176207ac89781088307025c2c3815910ce21a461c886b180a058c0c181b1048620243a941b190ce21a461c8159100e1d4a0c1c753100e2024006416381e21044197415990ce2b4458c802516f621a461c8a8710d6301425f84bd096e2f7c0b38dc516ba0d343b48159086a0cbc8cc836501b603c45418a05167a433c17881cb1b32180473d82db0ed634845148281185e02bc6928991188207ac183881d0e52247c0b14167897e1044207923c82b3219c4348c3910d6301425b8bdf0ed200945bd834d097a12a45688b19150e081c112822314fe1d1c3a48a051d5a027459e86011cf600f46a58a29145e08dc0ee81e703d6340c4e68903121a30bc26b84d9189a308c29c8ef3126a217c48b847917e5054e012886716f60d3458c886918722a1c4358c05017217e44428a29146233744c8895b0b5616b48248da31c6e14fc0b3829d185e24e449b89c712ce054c5ef8d211afa060c0d8866b10b231320a9cc2f099212dc3b7848b1c1e119c50240d595a22c642d585ad061a0c2c335816700820422068c4bd0ea5025e4338c4701a2025c440887f11ae219c4348c3910d630140128159189a364c4728c2302a6035406b8fef06ca0704718817708ca0be402541539dc202b4008801301de054c06c806500c605dc0bc8355048212dc3ba875e86ab0d8c90e4241893e2f7c5f98b7b16ba07f46698c2f0ed6356439c87cd0a5a195c60a9089176207e6203839e82a703bc0a9415990ce03445f98097015a220443f802516f621a461c886b180a056432d81790b56035c06c89e501de26641868859185e07ac5ae83692439056643380d117e6025c056888110fa235c0128b7b10d230e44358c0502b22d7432288b5074e05dc18580d9132a3fbc6478bdf22a2037a0acc86701a2025c46b8869187221ac6028025043a1ddc0ac81f9140a169c8cc836906c603645e4817102ee23ac45a8c230e9a0af441540d186aa219c0688c2311ca0902322c7b90fba4564617443586560c9c078840f199612fc7da4317843a0d8c3bb843481a3219c4348c3910d6301406880e902a73fbc1b28e31243a012a068c86b10ce3014301809711ae21a461c8025062e054c10e83630c8a169c6e2832b0022066420780d1001a05c40bc86c50e2d191600984bd01a217443a7806502e205e436287770b361c722d3c32b01de28120a9c867167a00944358c0510d230e446b8097062e2f7c5ae803d0c0602b4440887f10fa2dec2c385a70ed630bc0f5830d2016054c4ca80db12fa272464785d51ad61ca4254874305ba1ee47d684d88b4f2d7430180ad16f635642d3874d10b61ff4626885f185e3cf48ac45a7844a088c56b8a851bc1161e4338c46886f295445a4317896e333c6f180f101de1b147da8ac701a208942078cc90e9e1d4c031817108c21dd4892409790ce21a461c886b180a025c5ae821d062e0d5442d8c4d11ca308c62386030eee0be46ce8fbd1992012221ace011b890d5642d8d92862f219c4348c39012e2d7410e886b180a05640fc8a0501de02ac8cc8195188e1ddc6978d59001507e64338bf310d230e44358c0503f230bc3b881f71c1e34f425f8f5710b200346c984111b8907e64338869187221ac602821d19922f7c440887f11ae00945bd848703f2036c0748b3d017216b44f2895d133203fc18581a1074e10d45e4836308ca0be462341f990ce21a461c888110fe00945bd921d08560da41b18b3d179202e42d68c4713ca1ddc4cc8e0f1a7a0c2c34c83a9176105664338869187208744358c05097a028e923874e812f220443f887d004a219c5bd8869187221ac602822f012e036c07480f101de2cf40238159040e0c94191822504462b5c53f8a05014630bc42f8bf3017207e423a85751f1e1d2a0fcc477092216b45ef89e5007a374a051c1eb03f234944c887291b460c240518bf28483216c62641f991ae255c4be823f047600f416e8bdf03f22fcc05c80ff034210dc2318bc883f3378c302856d1dbd0566433886b180a025c0748b3d01de21a461c80f101b6220443f887d15a200945bd8a87188e433c3a9874d1ffa12a425f84bd0ed62f7c7da8a05185e))) (q (q (ReplayFast.packedGroup 6 0x182c0fb85d108e600d201dc0b90d8e1b643688c1915d6302c10c865d0b563f0c4f281db12ba39e40808bbf00760d8c176825a81ff21a44358bfb01d22ccc05c85f901e2036c04b8e6b177e094c5d383a90616265c494895b0b5639e407f865b18320684698912111e2108c38c856f1f69094e43480971cd62efc2fc886b17f61074698912718321d5c73c895b1462221442c8c52830b21ac434815917f6025c24181850026122c08484c304a61b645128c368213492436d810884a721a40ac809710d62fec2418bd50bea06141298c190cd6239400985a110f6130c2ae86d90af2174c9138633174e47841d88e5b07de104c51f8a39148a2efc4ef8993134624ac3ae8fd521d60e347eb843b057636fa129c0130d8e49242e984c31986183c2bc8b332242489c61b8ba7225e302c327870911990616434815909062f542fa886b17f6168404b887b030a109436d85a713da176423785d3019e0ca48f0824706c6094c5998633177e02e46988c3711ce0ee48a7830b0f72264439c8a29184a1d8c44245a7842a033a0c2c86902b2120c5ea85f510d62fec04b81850d8e169c4f6821519fe0cbc5df841d08462e9c774800c8b9b07dc61245a790d621a40ac8bfb012e13642c3c42309af0864197418590d621a45fd85a1012e21ec60c84d713da13642118219030a0cb45df836911d62ccc31985d30d4e1b44744865d1815136600784b907d1135e10a8cff065e0cac5df83ef083a0da44758ba7208a2cca241c86b10d205645fd80970906135c4f6821519fe033c197832b177e10742118369174e003459983a90db212cc2fc80b90616175c66c89970c16302c4948f991831135e435886902b22fec04b848b09ae1b6c2e9860b18321094435886902b22fec04b86db23c2346c5998363177e38ac1248c3689af002c25981088917108c10c9198890721ac4348bfb012e12bc2ea85d907d23364309860b0d4e06146058b3318322efc32e88eb1d1110d640c91ee86ab087466442418b9e0cba0acc15904810af62bb88d48483087404b886b04810a76072832c8533201472b42938a521eba120d2070c521d320acc09702b2087406792350846206c3a9832f0b9e462a0d8c4bd007106be078905a82b3087404b80cf01be108c91b81090e9e1d4c3bb881902a7003c00b4109a4921b6400540df819e0cbc8cc905b01a200d206ac5f90bea2c9a067c4250111028e23c8662812f00944338b7b10d230e44358c0502a62f241a480a301aa03a407880ef167a025c1038225043a088c53f8ad716ba28142e8857b0d9e1b143a58f4b0d4e30546118755103e0a6432e8bdf17e600f4067409790ce21a461c886b180a025c5ef84b70211025e06a886710d230e44358c0501d22cf407880a3004a2dec0a98bc9012e21ec30080df021212fc7da8327070e34bc623410990ce21a461c886b180a0354078922e81bf03bc0788349064238043aa88851452264406f85d104821d4a06fc4bf097a042450240d5814600944338b7b02a62f241a4809715a221a461c8a8710d630142ea85d3097e12f425b8bdf01aa0cac19783ef033a090406f8995131e264464789a3136a28a40ac88851cf617d42fd8b3d17e6308c8d08c150362031450281cb001a1d3420c82d1176207641d481db071e10f46238131030204d43b581af185e259418389168363044c42d81a1189a060e1dc843c82b31d543a640df90d6219c60280a30ba621a461c85d5097a0354197819d07de0cac25b8bdf097e00945bd815317920d2404b887b021248dc50284190596037c5d889a7134a0ea45048d1d136a0c2c0ed843d015a06840898b3d00920e1c73d875504bd044e1b4804b02410426006841905a22ec47d581d881bf0fbc005841917620ea41858c69071d03564338869187221ac60280a30baa12dc5ef84bd0ba600945bd815317920d2404b887b044a08741118a7f150a2d74502819d032e308c3b4809d065202ac2fd8885070e02b451480c519ba264406a8bf2814700944338b7b02a62f241a4809710d230e44358c0510f6176c05184bd096e17345ef80df16ba1da44428a291a0626440ac8225044629fc502818306520e1c304860f02262fcc611814702122ec20c1c0dd032a2ec473a80aa82b3176c5bd8bc9069212dc5ef8b5d0ed2221451489911a06173443d832b065e0e1c06e86090c1e2ec45f98c2302133db44ce810881bf219c4348c3910d6301405184b717be12f42e685db004a2dec0a98bc90692025c58c8a87045e087490e832f06d20fbc59e80dd17620ea406f843b207610f461181a70c062fcc05c830b131e265c4d18929071a16b414982bb0906247206fc3a90692219c4db89b513262694504830b071e0e340ed80ad0256099c05581d91409037625f86990832106c57f40a3804a219c5bd81531792025c4348c3910d6301406e80db01d2172c59e80df16ba087405140df8bb60d244358867180a037c5ef8769007a22146908a310172256c5f981030c0606ac61140df8bb6219c4348c3910d630146f1860b17e6308c7158e79189a255c4c88da301bd03762ed802510ce2dec0a98bc90692025c4348c3910d630142ec8159185e060c5ef8613199e2cf45f981b116ba3d6406e4281993622120d8c77d0361060e4338159185e21ac60285d90bb621a461c818316ba491c0d84241817e) (ReplayFast.packedGroup 6 0x3fe4348c33046a30dc07f815910d62fec01d8097004a21ec12491dd11aa234460c880d101623f43358aeb17d203c47d8848b870e0ca2124c15901fe196c434809710d62fec11a8c371866135c6058653025600945b882491862122c450864f00762d4c1a683ef083a108c2098425174e2efc575838f0ae2269c4d285d1132634744da85db06123e9c44244d78cbe199460c8be911f6477467d88cd084a03bc915448b8c9e194c282812b0916235446887ef11fa1e8c5df8a1909a3290463b448b87de10745d382bb8762083c129c9ab071d092632d87ff11aa2334211842511f62bac60c865f18fa302a11ac15910d2025c619912708460aea07fc15910d221ac5fd809701fe306411a8253186e239c124423590d203fc60c815910d62fec04b8235186e094e698842309a109268418bbe846b21a407f8c1918660564012886916e200ec5a9886b17f6025c47d9083177e0ee473b8a3f13262a8c61281891666412442f8be8831303a430785d71dea23342128ca881ff21a404b8159049206245df80ff1add0626434809702b2122c4358bfb031200945b8803b16a60d341dc8e77147e29144c98d1d12560c244428235152e094c599424990d2025c0ac8c3709ae108c12444d790d2056404b8c3709a30aec619448b91ca23ac61b8e6b177d0d3e47e88d08577449c64f842515d5094e5a9876920aa2f520c4c5db0bfe40c20acc02510d22dc401d8b53069a21ac5fd80970d4e1b1c36d86d90da230645758c0b0572108c0c48c3711ca197c12989b513fe28a415d8b3301d23e945df83b91cee28fc51c8993137e36f418583090c7e18f4050815703ba04ac1a78ba702b20e921a7cb05157a29dc7eb834f0a1a141c804434f960a2af453b89451b7e142448f42bb8bfe1bc43778885035615fc3aa8bbf1866203447e82f11099094e68189c1114e396c31f83a7174e068e0958d3a8313025c434886b17f61b6436d8aeb0846010c619418586ca0cb20acc2cf065d010e40680428077025c012886910d608bc01d815916e22fec53b8b0517d2061435386c70db61b643688c1915d6302c211821923c206245998bbf09ae23ac1dc865f0916229a0c2c86b10d200ec0ac8be917f6025c0c281a317aa18141f485d301e22bac46a88691625068e129886b10d205645fd84c90346021407890ec834721a40ac803b17d2132412980970346130c57582190312216c0ac886910d62fec01d8be92492061404b887b09a1068e0c2886902b221ac5fd803b17d2025c0d186030ba215e484288d28347061404b875710d2056460c809703462e9c5779226834705644348097030a00945b8886b17f600ec5f48fb1166608bc619855d0c020d3c4348b0514ee21ac5fd880b193e3b4c4698c37181623f41d8865f19ae2efc1da8a3f1486291424581ab242e264c501892b0d5e0fcc6e086f71bba160c6df4185804a21a40ac8b7110d62fec01d8be91f622ccc1a7822f012e0fbc20e8423082610945d38aeb177e0ea41f48bd50c0206143018c1911d606ac81d89b7136a26ec4c98d1d1a06269450183091b8222141c681cf057506160ac886910d62fec01d8be91f622ccc04b842508462bac1f48bd50c0201242ae8413177e10745d383ef004a2dc41a78253160a2af453b822f0ba2174c65480db01de0c8419289ed039614ec60c8185186e239c0d188850eaa1d8c2e682608a7718041d4834f11d606ac81d89b7136a26ec4ac89931a3a340c4d28a031bda0c24442838d05770a5415d43e98c0a377a15dc8eb10d22c1453b8763186607c464f8971186e24f48838c7684a721a401d815917d221ac5fd802516e2025c15d825307de10742118413174e3d941f48bbf07523ec42e88321064a0d2459985db0c06181460c804911d640ec4db89931a3a0c2444281db0eaa098226bc85b186d094e4348159012e21ac5fd8253177e135c7b282190311135e434809702b221ac5fd82bb0026176446a80f12471094e12988690076056442d8be8891706ac47585ff069e28fc5218a451326280c495830b061214ec6ee80b51359094e219815910d2025c4358bfb00762fa41298b330576004c0128b7110f630dc24583b909a21a9c36386d11832302c2ff81ab202113462ec88d511a2174407886032456245215dc46710d200ec0ac8be9160a2af453b886b17f600945b88097097212bc5ea825b04a62ccc1a7885f10b6309461b8763091639ec2418a29174e349468189911bf64234778893509a2235426b8bbf077241f415d830889af0d8c6ca8d3f01e237a2268c4b904b6173c26b8f648917235c4728ef51831120e1d88763069e39ec5148d251a0626446fd908d1b8232ec83e8c808577079448b425b88461094007425381d23ec41b48f6503ef086419641858d96448201dc097004a00ec4348b71043a0a645ba403b812e21ac01d833106920d3c0c2821d03ee06245db41f7843a37546628b24830b00ec1a78349012e21a44358bfb177e2ccc20991e081ff23f4619403b812e21a4435815917f6061406d80e901e203bc59985f9007603fc61b81f7183238ac5df8413246107de434809702b221ac5fd818501d22ccc2fc80db01e200ec07f8c37017203bc8418bbf11ce0ee4185914f132e26443dc892912b628a42d585ad21720404442865b08ee1c84605875509a230943278bd50e72)) (q (ReplayFast.packedGroup 6 0x4464d8840481ff1dc43a640ed82623e0a02cc4b709f500ee436802510ce2e5c1a1803b16fe23f440288cd10da009475d8867172e0d0c402803b16fe23f436d86d91c3a382a01dc86710da00945cb8343100a3aec088803b01fe14242fa80590d8e1b6c36c86d102be2e2456d8b87059e010c5ca8ffd01da2e042418ece85030b54113405980b221b4012834310ce2e5c28488050502089c16a88d4890717ec682428190da009475d8867172e0d0c402828100b22d046778b950bea142407f803b1716044411081d7001a03b425f8a5116be120c51f88a3119a23ec2e68b888907009475d8d1d110a176c2e84281804a21b402c8b410686219c5cb8cef172a17d4284803b17163aec08888050106325c1138b7d03ae3ff45c080ed14a238845af8a3f1416374426b40ed8f721ec45c7405990da00941a18867172e33bc5ca85f50a1203fc01d8b8b1d7604444028a9915c2297c3bb82170c8a325c5be83ab0cc603b42ec85d3095212dc14085db17022d7c4428059145228c45908d030906229423d87b9171e40bc4a3466383621d2a322c509004a0d0c10d87771d76356456b45f5804a21b401d8b8b06863aec4338b97100a1d543b18d331701057e36d815e8b4f378c66786db0db23ed2284c86d004a169c5af80ff00762e2c1a18ebb10ce2e5c08888051ffa0a643a68b8116821d540f585f5171217ec4428a291a4a264465c830917060ee428445f59716044436388fb19de3a145ca8b8f14a1169e433886d004a2e5c1a188051d7617d42d386448beb00941a18ebb10ce21b45cb880501fe00ec08885f50c8b2e2436391728beb00941a18753004a21b45c58ebb068612dc5c087630bf622144318a291706337470f45a78b4e2e1c3688cef172a173633584d68b4f197432f8b830a13216c5ca4281804a3aec07f886d00762e2c1a18867172e044425b8b810ec60a0435386c70da2173c5c48b870bf6221451489c10a12207c31f8b210256030c05545098cba135e4318b8285030094436803b17161d8c07f83431d76219c5cb811119de2e5402c8b210c0239ec5148d2519ba218c5c184871ba216a45c78e850cd623ec5c440598ec6009475d886d01c6174c2ed86090c1e22145c18b891452121c02c40ff90ce21b40128b97068620141a98b410eee03fc3a6415f8db22b5a07fc02510da0d4c5a08343042e086c3bb834916be10cc19f888300762e2c75d8867172e04444028ffd0e962e0491b81b10db6325c07380c319de2df42e980ab172a0eac304860f02922e0c7cf9219090e384a01dc86d004a0d0c75d8867172e044401d834901fd044647388eb172a2e2404bc6c719dd00ee01283431d761dac6ac886710da2e5c402874d204e2e0454c8ae114be00ec04b86a70d8e1b6c3688b8915fe2b6c5c385fb0572010c4428b95145228c432f8d0314061bc445188a7034a0a840af4097804a0d0c75d876b1ab2219c4368b97100a1d3404b8adb11a9025e012886d012e03fe4308b5e812f009475d886710da2e5c1a18805204e325c5be8cef172a00ec42f8b81170617d444288cd145223ec681899d171100ee0128ebb0686219c4368b97100a1dac6ac902717021da45a08d2f1c161b6c4308b5f007645cc5c4403b90da00944338b970686201475d876b1ab234bc7058c9716fa1b6c6778b9507561d2c25e874d042e28b401d8993147e229c088865b1f9e2e1a01dc86d004a219c5cb8343100a3aec3b58d591a5e382c64b8b7d0db633bc5ca83ab0e9612f43a68217145a0c2c05688d501da0654055402590d6009404b803b01fe135c5b48a6b15ea2d2c1a685090b4e20142e686a722822edc14088cf11de23ec6018bf7077219145fc876b0e9a1d2c1128577240a1b5c5fa865f1cee28fc51c8a43132634744df8a031b7a0c2c31e8663110a1bbc3b485350abe4132331c87b10be3142322c86b004a135c5b480970b4e03fc4029141176e00ec5a585090b9a0a0446788ef18060ee447d834d10f61d940f58aa314a226544c889930f76323c5148a3f17fa1cac44288a708ee176c62d8acb18a2196c67480c50b850a06402834d083a108c2128b9f240a15dc36590bd0e963d343b58c5b05022fe2314c8fd119d173643584d7012e03fc2d3880511aa108c2129205119a23ec5fb88fd176e489c5cf8cef1806142401d8b4b004a2da41a690bd0b9a2fe40f58a510f760ed43dc8bfd0cbe3c345fa45cd90d600ec26b8b4b01fe025c2d3880511aa108c2129205217a00945b49227173e33bc60183b1119a23f45db83ef11f614241a6876b24161d2c62d84bb110a28a45198d03125631dc21d87b905ba3ad22d3c86b09ae2ffa2c1c0e1070d14ee21286cd11a914360cb83a51d920a9c1444509a40e235c46788cd0846104c21287310d96481226bc0ff012e21b426b45078cca39da26bc2350db2135c46488c51bb2037e112832f01be173c7aa44d7846a1b6436d84d701de002c21191d689af08d436c86db09ae233c2118afe85030a047b644d7846a1b6c40d88051eca48d400b42358a0e135c11a4507802249242838423084a48da283d24911aa1d248cc44d789ae23540d7842b0362176226bc423084a231c91a923715fe020426c8249864a1d4a11acd3711a2233412d8423084a201491a81598016005a07fc09710d2056411a8c3701fe235c4738d6f177d) (ReplayFast.packedGroup 6 0x382c7da8cd91e9721e49024c5d80ee0b6416a841f08323d2a62bcc5717260ccc5e24c5798ae31727c7c77913752aee35e8ebe80ef01dc1f38a971f1e3e646e98abb0c9e3eae3678edf1f4f1de44e34f9987ce195a7c7c3e718f63e3632b8abb801e002c55d84a49f071dcc4e34f5998323cc643a8bf69de700945104edf8d9e3ae267fc903109501de67f885107ce195c67f864f00ee0b5416c8ef29d7300947988c4a87c71dd469040778106105446488b510ba0f8c0b68077094933fe1f386570c9e3ae476f8f5919fd3d963bc8dd89eb3103c16a82d91e9702fc7a54c5b814e316a7a5c7531bb133fe1f386570c9e3b7c0418dd309e604ac16a82d9017e3bcc3bc8c4718a610a4041808707de1b846a588570baa03f40748deb10de33fa798c87118013bce05f8ee98ea6348276fc0831ba6108c368887d0ef2221275cc0831ba60b2c16c8d6d109623243ba87891a413ad66a586bd141139ee79988a49ceb395c72cc86f17d22d4c6128bd516e230643758b329caf30bc5f98bdf189a30e479e90f51845374e25184a700262aea6b6c4ef0a9e129a32ac54f109502fe270846f0945025604a917f001a19546b68d51017d35b639a8d6c817f02fc42a8dd29bb33d047984dd38caa02548bf800d083e348404a917f001a0b646ec8655012a02fc8bf800d083e216c745864f08320054250854f1ba636c46234dd39ba61af443e4655812a45fc00682d115b6195439a81d899ff2e9c67f90291aa537b65c8887917fd23666218c4511b2311a48ec5c9098119566a880bf10aa247432a8d209bd721bc61b491d85b224746ecc4e11ea9247604a8e8b002a24742504dd59e76311a6e9c2cb05b2212c488840f1ba32a1c6d8c0251b2721cc5c946559aa2025432a80bf1d16193c577c6d110aa21f205fc095002a2bbc05f87351a7235b4006814b033a19447458521050a127c3d8876f0f0220926b6c2d51aab09fc0ec4d39883e108400640bf95de025400a83e709461384327819d017e003420f8f551a723552513ca27188935ae7998c449aab0674006841f1a41352e5168c4495df2bbc6a587850f0220e26a8c2d905a21ec26a5c015094a0f9c48ec065123934e63c489ba98ff24344254c538d7a271a577c015093e01942a4891d923a2a5e0ce81950ca124760088a968cab1094211800c812b247432a809518a613cc270849b15de149c3d780bf0c9d2bbe04280870862004463f814f00c60a2c4318aef0efa3962577caef0ba2271a62dc16b029d314e3998c528bcb316c5ed8c010bca307a698c77f1a41326e5538c4b19363132690c025186a21bc6254c53810a247400a8011094201940a78c7e812b195448e84770daa31f432785190ae215d442d8c5309e6126c2e8886310aa44f467b87550eea1df47088c3b175630a46228b5717221eec1d8809498a7005439984a08cab005462986550a3215c42b98853093e13cc3c08d20889b1c4c22687149a4317446218d1d90d62ffa662ccc517d93416092812702e2035a67fcc19174e2efc5b8903b166533de0128c81180133165d58bc316ea30748228b368e23104c3884655923a314c042808718f610c432a8cc5137533a62798ccb89c21742662c735010e0054786876f0446127c0ec806705151956042891d18f6314c00a80110f021dac24f8065029e195264dc8e5184532060128c6990ea30d24a7c94f17cd314e48e808507ce004400a84a500ca2a5e0a786568cab2bbc32a491d8e66247400a8a970f121dcc250854918f62c4e3278aef8d9e271a565c86f18492b1e3958f3716e607ac5aa49c7938e484254bc91d1626314c3678a87152e1ddc5174a9795de314c48e8b130d9e1afc2b6857b158e216c0438015152e019c250877515952a9e6348aa7189131a646c88df1841314e48e8aef16260054327851909421dd400a84a107d22b2a5c6c4d723692c4e00a86d518f614642b884a109e61744582c41d10f92bbe48e801515de1e243bf84a295df1ccc00a891d07ce128c3ba864f0d9e1b54565ca2f150d2b1e2038ebe954f236c60f4a9785f624444254a87804a312a53bcc3710ee2e524b2c96517f1297e6238bff0d623072519cbff146321d46194a2f90de3ae2516cc4711b63072514cc2317e617746024a27988e289646e8bc2939327246024a09938e2ffa48ec73312392726611809b17e5271e43a8eb89377311c4aec86f1865247648e8c7f12ba15c432680150a32128427985d1126526c660086b1183d257648e895c935b38ac59849798cd630724b2c6b1182d257632789518d9e24ca4a7c66b182d24ce623887117fd24be1118ebe923b20e4429883910aa1b54450c3e70c9d227e44f88a1165217a45f248a18bba178c597489f97ee2f842f98b2a910b2a9c5c288751719220e5ca8879180522068e28c4490ff31dc4518bb50cd62eea43ec025172621b643c8c0090730094621481f8a9e127a3eec5590f5d1da6034852114d11d7e3d887d114ba40348b647578332064c1d2473185aa10ba34ec193015203e234cc06500ce0faa34bc1eb068a08fa331c90d2289090e00682428c8b243483845fb8a9e155438e45f5881e118a2e6cc7f1d16195a284c80110063ed227dc84b108a0b1c151878305f5135e6a88bc511ba312a241c5971ad90d0e40788d4807706a40d58932804b21b4012803b1721)))) (q (q (q (ReplayFast.packedGroup 6 0x493e20e888499971b4466544978e66125a926c01500ee36040ce800e951316cc544517f9ede45fa925cbad1cb62dda03bc0130a5201da665cd911512332a923c76d138d49165ae8b7b20922cf291fc68100d148f669092398da233da91acbf3246321bc5f4522f8eda26ea698c76b1a61489616c88cca433076403f45e18bf2178459552118ba233da8e1cc43238631128f7c57b001d3b6e13d8edb001946ee0cc8195015601f28dbc3b122ff396c4d5838ca2df300c4358c489edf0ec41d58b629d1b3dbc7468bc4a2bf2e946888bbc892f00642dd8496813f0b6404f5145a28a30844718bc6a28b237446d8bbaa17b174475c4fab988a35ac7d3d02711463e6651f8a0b0e4e30a27c6c0251d293ba6209887c889b35ac2264e3f8eea33da03bc0770cb12a5e04281951d161962433c2f719fd125e00c8555094e362405f83e7092e219c0ce8a971f56003a54bca970f123e3a54bc2d505b23ba2433c0190aaa0f9c05f8d89094e13cc24b85d11f4e174475c8497802601dc32c819d11961b4436a8adb04b61d4c442444d9a0602564518c4480ef05bc0ca814e80331ccc54b807722fe006424b8f8d23c6113404a8e3f09e6123c7cc886714793e668f18a649c7f414c32b839b0f692a5e8bf8019092e3e348f1844d012a107446586d10daa382c63188791479125e00c844d012a389c649864f006a00e482984f30bae28f424b886790e2281224bc095089a00646498e27007200d427985d7006e1074672888488631e243bc8824803310c400c8497012a45fc2268d5110ce36040058a97140a3f3c3b69144952f00648bf844d0862354404a849710ce360400588c911961b043d88f65050e0a8c425801690cf3544329864f1e2e053c2938063236e1ec454b8a0510ce28843bf8e3e952f3c5c8af4019889a10c46a880951f3206746c0800f0016006454b4f99889a10c46a880951c4e2a5c3c0916f002e3c5e78b800a952f44848f7849e88633e3404a844d152e45fc90888550b6e10c47cc8d81001510c621890bd1d713e667c68095089a2a5c8bf9211237613cc24790e101023e6450251bba0a6195c0a78063237548467c68095089a45fc63e8adb001e002c7da803919b23394903d20523cf21d45754f8d9aa2113254bc3e7152e479c7c68d810c9d3e361f38f8ca3df019c8dd51e785b21eba4fdcc9313f6193a8f1c00b0ae643e28dac6d110f946863b58d20a2fb21dc61951598bb2174430a8b1aa28b21bc575513d90462bfa874d0e917e542068408d20a2431524238849ea113174c84485d0a21f0094624444d8e661132883c38f175943a65ef85df1809435e1d4838ea1031dac41c504d82420c840944f4b90de2efa398c087084d113604a917f089a17340a689fb0c9e1cc42048407081a3afc3678cc7848621cc705473180ee113404a85cd029a27ec327885b22fe331c7a5842f22fa1cc404382cb00fe11bc2478ebf0d7a1d4c7b288551222212c3c84f4b8c9e107c63d86d11e96382a663c419083a331a7d6c2431f3321c49024cc790aa3ae43678fac93f73a2c2388080889b01dc42d8077012a27ec663904d089a3752504c77b14111136226917f1f3224ca82ad08116c13e6620790e921c111367cc844d09e64152226c64f1d1615a42264f99881e45fc7cc89c7217a13cc30387909f33352c7cc8eb90ef24156829864e9f33103c8bf83ef217a378c30390530ca204ac4318025175a31247cc8b76a09b27ec8bf90d720aa10c455d904ca1af331c4fd917f20aa10c404382d905963d9442589091ba1415666389fb00ee45fc04a840f20aa435c8748f831d7143a620786cf0c0e3f3a86bd0d7138e4386367800f0016299286bc7731d721b3c91b8fb50ba9415642a917f1d72103c82a8d20a17b174c2e88fb5211303bc842c4b90071415691b90e8998f27ec03b917f012a0fbc216842905b20b548269055198e1af442a8eb8a05f1d4c4e34fff89c2412a663c0870dc23ffc81784e1091e331c077807e9fff21542e6875309c23ffa841cbad07b22dda82ac07722fe27ec216904d05960b6404390550d7a3e0c03b917f13f610b416c82cb209a021c82a90718d7a3ae282acf65109621544884deb9bd63132826c0871d16193a825c46f098140c605480f49fff04ac3c887990ea611bc01c80a919d631146a58f33004a2eb415d8b7698bb1ddc69049fb80ee02541f784770eaa1734095819518ba1b5446588c90d823d947ff800f001646e46c589fb13a61eec3938a071346218c6a9901e9fff0fbc165884b1ffd40be42a8790a04f2f0c4748c1c9fff2154095888110c62dd45d58c451f333ccc15d4f6589de153c2cc4c5d80ee173404a864f1d1615242ba84710ad2021c2b884a101020a3c27984f50152050c2e8806910c621544668c5d10fa065462d84130e221c540e19229063e0da43a9879298bb21043c688fd04020f9415b4b139dbe003a4a8c201056d22865328a6c80ef317403b83e7152e02547cc8fff162622844a88f65001e1b3c75f500b8ef6452a7b2cf65094525467cc8fff11420f9c54b900b12a2003a808c5ef17ed402e1f384a30ef21e3c32b814d111e00d48474b1380ee31747ff8f9907ce2a5c3c4877309462c4c0074fff9f320f9c54b8ffea013003c0ac4fff91423b7c7e7c00b1f5b00948094f9987ce2a5c05f841d18f6) (ReplayFast.packedGroup 6 0x3cdc615527d8c9e194c2a4814500d1128653b89fb1f961282779cfcb04b343e400b40bf94ee006405f8f0d00be1ccc7798259050a003492fc14b07493bce3ba877724f9128687c8ef284b302fc3998a7700be096400b814d21f2478c1f3819b0b8202aa12ccc93002d02fe3998a77017e1dd49359053206a4b943bb90f904b23bcc2508067040a4bda12cc77520a643e463d88050da23ffc94f8f8c817f1ccc53b8019017e17340a5814d25ea005c92f877d24d6085c97c8d5504b23b046e852f98aee15ec3a9525f8b9a05140a58799093201a413c839d05624bcc110925f12654bd694386d10daa3ffc00b800d10364a8205fc73314ee4b9425284a307ce02fc033877d21f240d4327820525ea005c97bcedf1aab3554110800ca5eb1b5400b8d550e8a4a82979c27903b13d5e46888cf0daa3d5c410424b84960b6a929d25316b54bc603f808100fa44f2789c90d1e254bbe14283a4a5cb218c97252ed977a1eec5e052e5a5ca13cc39984a2a5cb215c97252eb9ad6404461492e98e4e323c5208e7b18894b9e3358beaa5cb1ccc25192e50eea20e2972d2e51a413cde79b8c651be5087e006821f1aa94b9639980bf1e1535566aa800ca5c71ffc3b452e18f5e4a5c41252b9a57203d2963c0e91bb13cb60438f2c94ef29dc42a92c6a5ab3afc96a92dd844a0c9a963ca7725ba128c3bc8789258e26ea96fd2110b9a3a2c0428c5aa5bb29dc963877f245d4b6e1d89048a5ab22541b68a48a58f4b5496352d98eda1de496bc85509454b564288a76a58f29dc42a92c6a5a707ac1da52d1984a2d4c5df8f6d16e14b3e6328726a59b21d45ff52c7803229dc88e84770eaa1ccc25284a3017e019403384f30f121e3c92a92c711f2215c46888cf0d321b5c892845d08c20dec0e252c7a23a4b1c965c8571d5f2fb460e90111d5e30b45ad8c0316f207ac9644eaf9ede28fc4ef8eaf17fd4b262ee8ce6a023409c6224f9b9f362f348088be0a5334a645f452c7a23a4b165f6897992f2311294cd299186d447647b911c9edf229c7b78ba316c23a9c5cc52ad9ede4ab45b052c381ca3ed2960cad71f6a0cb219cc33916e94afe05480349fe73fcc5d852bd975e2e8c3358b9ca5772e9c1fb8bbea573066c95c49b19362312a95cc1930ca146ce29391b2a56f0ba415b52b5a42a4862959c035006e342a90cc7b11bd248644124a778e6629da2f6c6530cae1b5474545e18bc230045f785e3167117862f08be10bda2ca2139c391071e0b0413952b18016050c957d29100d14ab61dc8b989e0305b478052ab843e0cba954c76b19ed362e4728d8aa54f2fa443a8be0a54b469c41c52a397ee19ac5f0529ba5362e0a950caff253f3d5453140a5814a00d294ec87917254a6e1f88bb4a53319ac60c52978f5e0b4c3da41f383e6076294ac561024a0ddc0e352939f4e1e42948c81704ef09dc3d85031829201f253cca7904320c9c197836920614a3e40d821b0ea54a362dd8d88a517206c944c4970ea54a1e46a92830c9d4a1635e85d0a50715d47455281844a374253bca7710710fe65cc83f916f92a260dc8d2c94ef2a2462e8a76a4ff48543d84a77951229dc1f1927ca4f704fc0a4927b00d1160e19783270b0600d2908c64f2422195a93ed0530f2e1ff43d7527b9fb201f2544c01914ee49ec7d3801914ee2a2493dc7750466414c794527986520c9c01a821f1f6948460cb8c5aa37b20241788c7e950708941974a7980162a0c56b832e94ef484453b801907c6414c25084a300ca46f47fb819718ba37443cb832f044a29e475c5277983e2ce42f98bee89df13cc2778712a4eb21cc5ca527390e62e2a938cbad185630f45ed8b5918922f145bb87bb1b4949be3018d28a4db2e941fb8bbca42349ac3ba84e109e64842935d05309421554327525d975e0fdc5e3525383d62de28f7c2f11095457e005814e999719ec6c44a77803229dc6658fa789e61384785d25519ed332e00c8a771513414c25085552472193a53bc775100a414c25084a3119e3b4c46a806500ce46f442086d70daa053c008800b051a0b6c24bc22510f90e5e8af88a715163aaa00cc733003216ec24b8a7723de2a5c2378471002a332c00c8555094e35b43c4878f0ef20e5c34f8a8900c621443528f0b08323762785c00f1db71afc2be4a8980d205140bd91751bb10e5e00a841f081a4994180865902de0e6c1cb8069056e215c1004a778e6629dc00c8555199649a424b9067094a12848f484ef0ef2494c20f84211e163b6a53bc7330032155466592691512125c32d84770eaa419c25284a10cf61a143bc8d6b24ba10742068fa714ed49766ec841924ba271a934c77f0f121282665c7331995499e16882cb056d45d620c9174a3df11c43da8d5118c60e6c32c819d23dd332e6658838a4cb107c36a800e999700642dd8ccaa4c709f43da4ccb803215542538775092e332c238846f1ada348420f8421001e1b54405857ca4c31e0c3c684a09db73b6c0ac525f9bc6333c3678fb4952f067454b525d88361744367925b801a438292cc6d124aa32a4466525791ce308462488eb178d332e00c85bb19953c2e36a88151e15239e4738bc511d2307a473c8e511ce2eea92ac6d10ba1332e00c8d891b221dbc6658d20a4a7354413e87b10f6a149c412525183323ed2665c0191b1236443b784971996)) (q (ReplayFast.packedGroup 6 0x123496e804b163604a4226c1a108993b7e5c4866b170538a69738c1a889b2f645f692c5183a17bc2268e2893f7003c2bd86cf1412005423b87551b260d9c1938733045235ac6228779094e019c144839d074e27ea6c9c46f002a402c4e34d6d817e11c432b8145206a12840868019223a1afc35e800f1b26289c39a88d710aa35b4009888d111e1c740e08f271a7e37b275ac3c306e228f26c9c0bf08e240d435f800f04b200640868657028a12846c9885508e240d435f800f223a1af432b8145248e35b444692d5138d364e39a8d6b121611dc3aa888f185228f41d392e8947b0e74163845c8cab1cd423b87550f2a3bcc24683a70ca91cd639a849513db483432ac65500d1243e1788460894302fc23884a1021a1e243bf801311c2129c46fc0651e72195a250c10d10a21282457d145189a308c4748bc8894304343bf878911c2129c03380bf08e240d446f8657028a00644578f830d9e003c443885709420fb41ce48af915e04343b987890efe02fc238825911c240d446f8d6d0032242448786cf001e0bc4447884b1bd227b2487ca2f1cad238642a810c91bf1b54817800e915f0064086911d1f4d1e4e5e98be70bee2cc2086c0bf08e20434327479185f20d8c22d42e7a41e1c52086c0bf08e2004c173810d0cae40d411888b510b61ccc81a86571ba620e447783e2821b20e408686d5017e11c481a800f0da211bc9548e3f101a1e443bb8cf68f234a243cb410d907211dc00c80bf05ce11c481a82590cae004c1188f3902d24204086806308de34843bb907112223ad404388091eca28f2086c791121e0cc43aa8d210eee2a1c0128bad189230f46158b591b261eec1ad8727021a2dda3c8c90d0d7e1184178800e8927124c6258bc511c6307a249c49311c2237c5dd4493984623ac5e442e7817e11c432b814509261ccc81a846f003222bc36a86d1001e4a2c02187910f26123403483d105ce22d4462824a915f22bc41c4b13851229de16782d30ea522be05f8a7700ce11c4249873310b635b412c903508de005400c8d211dbe2c4c4048753059222bc42550d196ce07ac5a44edf916a20b48a1875294ef02fc2388657028a124c81a801900d20f4453b839c91b32dcc5f58bc1183639e459a4493817e11c481a849311b241c464d48d991b21b54360800f24ae3d9497a4493892620e2268d28f0f31124e05f847109261b4481a86d5001e11bc406928919ed124e05f847104b2195c0a290350032124c690873309a23b7c246879910ca042c6e84edf8e663b7c007801900d209d4432900d0739134623b8733188a35ac00c8755091e1e640128dd118560024085872723122f1464784d09eaf0f1432ac275256d124e05f847104b240d432b86551a423d5c24983c321a1124e3b58493241a434683889109eaf34843bb87750ed62104416814508de005400c8f57073a4344033828923670b3c3a950d190c6129a7abc493002a080403482b714ef09d45894a0584320b6a125c27504960ada32ac0bf08e2096432b8145206a11bc00c8d210eee281432a900d07960f0c2a78a771d6b003c17d84ee8cab0e7432a84a1858e128232ac0150caa0a22502cd210eee02fc2388657206a46840a28019140a3b7c00788091d6a019c2a791ef07d93ad669080bf08e240d432b814523421ddc00c8a051dbe003c404839900d20ab494082da940b00541008a0500d2124e249886494ef202451ec84b05921d4a502c65505d6128415b4655801e13bc151839c89df15b42bd884a894309d4169865500d1096681a91b3252e003a05fc019017e128446b885104b2193c2a4926911a2352c277873320a5096653b80bf25ca006412c8fcb21f240d450286d50da228f4006827f205e3d5c1ce4a05817e128442892d91d6a281405f4fa78ee6314a250c0bf0942193c399923c93f73e6473d44a1817e214425049ed864e3762250ca7713f612847e59035017e4b9400c89ed1f4e1b54006902f1eaf1ccc96c88871eae215415884a30f1e0812817c8f51d493e9e05f89fb09420e9c96c84770eaa1ccc779cfa71bd621bc6188f37184927b67e590f913da1b4451e49ed9f9627b477949fb894202fc53b8019205e27ec8ff927ca05f3f2c87c9035205e1b543688a3d1e9e003251eca3d21a2005a817cfcb206a28147798ed9073a09fc00685770af61b3c8174a058efe1e2496b44a1817e29dc00c84a104b2324c327865323a6052c1588a05110e2342502c54924d2149c53b8a051aaa4ad2502c54924d2005a12cc01914ee4864502801914ee486412c8733017e48f642a83e6940b128405f8a770efe1e24829865707321ecc3ff8a04894329dc00c84a10c9e15248f944a1a47a006453b8ed50942096291ec01914ee3b5405f8a0511ea1ffc4674a05817e1dfc53b878920a627b687c877313da21bc50248d991b21b044405219a0ee193497744a18c9a0e7a05fc4a1017e48f27f6c65707321ed2732c6d7029a45e48f144a1894202fc53b80190c9e194c8e985490a4e09f47329261073a09f40a58c93056248640a58fed1b85399639984a1017e00643c98e651a414a4e0d482be9f4f30bc6208f371899128605f8d2109421ccc53b80190bda052c9498fa70f1a414c63d800d101a09fc10982ef05b53e9e39980bf1f4e1e5a97ac80d11fa47ba949c733017e4a4a94fcc3d1892) (ReplayFast.packedGroup 6 0x3c8484f6994ba200c7b45281a41a10242304d6187de0fdc1ff8bc51ac22e4a855c093011e1bda6b0ca5506c63582149ca71052628843e98a5d0a5247a48554c65a41a47ca40ec81d18ca4232337c66f0f8a228a93ec0810a5949a6451820f257949864f6800d100649fa92ac37703821192923c5291535490e5d38d11177d48fe2909076a1fb3ad487e800a93af051432c458593ae161291ec14b21363e9a149ca7105262882917c14d1d6a34341d286d30506002a90cc41b083238fa2c2cc6b0b0a0694379520fa3d2474a8ffc7d10a42164c24c86830ab5405600590149d8b200c17884091d8a11821ddca5323a50b8617083ba9b970f046e5405b854a016a8f7c4890f8a1c9a8c4c3c9116945160c581690385450e2cb860b0e253d4633d8f50a24b07ac88a460181de12bc01c40d581aa2ca43008bcaa1db490c19450bd8b2a01a2840c0e1006941c62ec84e90ba5419e0b78658a0870ec41c65019869a0d5c58f5013a41a07e27d5c32f064e0d9495c4fa7a3d2194a434c421083e002c4344f8f8a5a43e27aecf5d2472469a4f4c9e91d4d3e0e326847500fd3d965e5866b17a121a620f842115d621a48094f5d883a27ea79fc6d522c53ce640588d29e17106c20c800c904b41dc14281d90a4e1ec416b8824841705341058c929de7194c32781450a3a01a275ac14d1926426c1cf865923d2374c0bd854b0d49001684d80049d5f0f1476c92f2800b00141cf4c7198e2020271fc00b2025374e33e923e9b4f35446744d93a1b607f26b6ccc30bb133a64018e62990b003c7da90ec93db149c40087ae830b101c0c2490f8812243a499d09b23d108260ee8209127d1bf6291800e8943019c80c420b8cb2152c806839f07460b441444079866a082c03c42e98f86250a118c2b107d902fe32c814d04f209d401c84b909e5006605f8555046212843b682e90dfa19ec34287730cb6006423b875512660d0c46888f91f5524ce11884a1017e155437e876d05d2419c6d387731265128600c82e9254a1282279c00f02961962250c0bf0aaa1ccc83382e9094216cc85e44a18e6602fc2aa906705d2129c27990bc84630ba400c89ed04623214250423184621ccc05f8555094e13cc8338f0b1a4127b6118873305d200644f684a1223a3c1a250c2e9046202fc2aa87330942129a4f6c2310e6602fc2aa906705d2006478389ed1a41314e5e283b916ed29e679f8ff293f7009461a8877172527b667b8ef50e1249521f1c70b08c10f466208b731a1e2f02174c0bf0aaa0f8c62986fd05d21b441e846fd8eda1de425343d1817e0f8c2aa8c5313da28ca174c0bf0aaa0f8c62989ed07a2235c00c89fb0cfe1a0437e8a2700d21ccc252865505d2410a4fdc8511a9527b63bf8789094d0f461f180bf0c92191c2aa801908ee1d544f689fb0d7a1b4436786d318a633a427984e10f0a1de42ea8fb525c20f444288a7887a335b41e88a529adb1a940bd839e99d3314c4fd86d107c627b405f8555245e129a650cb57188a30a45d58b75166e07ac1a583b4941348341d049fb87c62144504801907c644744f680bf0c92155432d84770eaa314c352806302ea05ec4fd84a70f1e364c1cf92ca93f70f8c4f689fa98a721541f14a0993da24ca22dc461112a116a4f6c3e3017e15543bf878918a525e60f58f5c8f2b1b5436b9213001d17b66218c1d11d62f0a1e8c3d119410f8e41c80bf0aaa08c42f686d10f2a0f8c25347958bda1b448d045ed817e155411892a91c7e129a118c5bb017d043684c8a3e817f02fc238810d10a208c432744a199d2271a226c36d257109664f68b788463128405f847104b20434009801908ee1d542268795223a17b436b86d11e7208c40318169141235b4247878f0ef2364c42b8d6b18521c9c50889991d5e4af44bc92d116922d9c5378bb49b2723e42309125119d35b62f68f3900ca314e42a84a694131b444fdc76d14651e5622684a1017e11c412c810d08ee1d543ca885513f6352c9178a090ef229e66238ef310ae37ac4378ba707622dc24fdc8550f2a11c44fd8a090ef2314a504c0831ba6195a4fdc6bd248d1e5632a88e10eaa491c23b8c4510ae1e52470c6cf0da6003a3cacd6b1a963dec3938c8f1482311c4388b9f041e2da232ac6bf0d86003a226c4a1017e11c408680190cae40d40a28d6d089a235c6a59011119e1b543688de9001e3ad4909865506f216c4442444d9ada02fc2388657028a40d42508259021a006422688e10daa1b4400787950ef629e444247958e6611dc3aa8795091a01a49758275074e424c6f647958f2a221c90949ed97ba2fc45ad8c2d18421bac59d48e1889a35b405f84710cae051481a84a1021a006447088550e6627b43bd8dd906d63a1a4f6c0870dc242ec23780131f1e129c0258067111a223c42b85d501ae0fb4094839d01e60b3c19348e188e240d400786cf141211c481a800f0af61b3c32b814510aa42ec00a80131b262234447885706520c9c06b92b9045204a439ac7790095113605f8471206a12840868019089a1b5436888f9001e484c51946558e6a00541008795091a27b2226cd6d017e11c432b8145206a12843538259021a006423b875511c227ec04387350dc219543c7877b06f20bb477983a7089a116a32ac73508de0054009888d110e223c42b85d5147a035c100920d0caa))) (q (q (ReplayFast.packedGroup 6 0x308a069c0d310ae271c72c8c3717d22efc5b88e2b1c522cca72cc9c710ae034c6f58dd910de400c5f98bc920e22dea069c0d302d70d9c6ec40d39cb2271c0f7890911321844329864f2672330c2ec80f11fee01940318f01081e3ed429385750ad21fac42240a7814e05ac0694e598cb6396446b8909138e37ac6ec900310ae3dbc51f89df1bb621bc5f98c23167a3eec5bd53458eb6445272cc85701fa39644e38deb1bb2400c6ed886f17e62f2495dcc2320e338ac59e4e5981fa215c0f789c71bb2400c1b388992686184417c8e5917e6308c8388c2ea48722bc5d38c37187230645df92bb1666490c8c68dcca6874d049a186a4a68315649a0534382f605d423253418aa2213a99fcee1023d1dfe3b08b5083df07bc428877ea66f4cdc619532980264c3c32c532781de423a838cbdf16ba1bac59e4d6d977a2e945b78c2f17ce305c59883f720891e165bd8bdf1d3a2d723bfc77f0f0a30ca3c7c33506962c823c2c77f03de4ca43c787851ada4b323c7c1ef10aa1e3a714d0031bb11e3e993877f03de4ca47148d6d0f1e41c430885d11f8223dc47c8c45267e30a26b6cd6d03dd4cfe8088bab16ae4b145ba8bc303d60d141da533d8e4e4cee5f6848717b14ce6329864f1986456299bcbff17da30a48698bd89eb735ac6228f5b18514cd65d78bf1189a49766108b3b178e2de492e9044a66715643f6533197e630144f18b3ca65f01f4040807f13794cb698588849adb4a7c44988d1262e23346b68e4305b23212995c48717bd4ca63bf932190de311a973c00b25cd4c5647c8d6e9c534b343bfc1ef0f1238a45069321262a07bc3bf8e29141a30e43c58789264e271c985929f0c2a396298ace2903de28343c4931526434c844e3531583de38a45068789262a07bc3bf8e29141a21bc617878917be2fcc2438c4d17621e2c5ae8755184619ac9938b7b076207ac3758e3525922cf419a8c0520062e5a993c85703dd4c86303929ea637074c01b529fa53e174a714ce2910aa07ba714d31b1c5207bc3bf87890eaa4c846128c19187230c45f48bd5186e236c3dd9325890e4c8e96791d0a64307bc3bf931b1c521e244378e56a63f23745de4ac7890e2b1a98ec60d138d4c6e71481ef0f124c564e3930b8c1a34a494fc5d11986471a714c1ef11ea23344068f3f1c5223444428425240d23ae2428c43090a23ac5e1930b262a205c40a929ea6330aac158846091d723ac60e5317919a4c5c4685313993e38fa0f7c0252626235c69081ef18854c5e8e58e08a38f193c8e38658a62b23cc4685313804a008c621404181760102988c415082e38fa129c3ab1c420fc4129530f8aea14b2986cc1d17da2f0c5ba8e79166d1cc60428730a61723cc46653098af215d423a8080a60f02140418820a60b23fc75951cb8af2472a666c0a9199a19642a58652a56349fc958807ea607149c54d47118e222352980c5271565096e12d84251ded4b860c78199024d1f7629087dca5b3065446a529f882e43ae0078ef6812b28fc04a4f5d98b6170a244c5590c9d008e6908f5d1a4248e469084891a4207bc0128d2113f64b640128023106e27b461e855d253e348447e8bc518922eb45f788fb183e1e045ed85ef0f062d645888ac91502469c1f790eb10c22dda875c66b1a2229144958a39134628fc4c989df208640041a28fd31fae43ac136826f1ff54b6696c91a7084a38fa96cc423234d4a7e42f8022a41f108475a807c8317062c0b4915e9ccb152c32c40239a4248e401142939d2a203420f829312663992011c0231a424b844fd50678a4e04b48338c7c905b149c90740239a42008c244c8ef03dd121647782958ffe2332011cd21004623f40f7ce2919ed04b652e89ec8047348401188fb25b233da011c025175a31245e283ab185630d45888ac9150234843aa8c1f19ee27ec3688e29234e20dc41683ef084a108c71f812d17de4c043358a2b187a4b4494f87bb23b628fc51c848109122f6c50589df13461e342d5838f16b202840ab8022825b009469089fb19ee1b448d38425084638fc2ae83ef1c52307c5d68c49178a0eac6158b1115922a043aa83e91f621e5c5ed8b39045e4c0c61e929f1be6121451f8a39148a282c4d1892b222a0e3c1c6903b052a09b4137812d03dd4c0e21284231c7e20dc4f653018a4e1eba97fc42508463cfc71f412d92de04b297ec3ab1a062694710838d0f72409297dcf6d25ef218c5bb52eb882a010a90fc41d243e475a973c00d001e274a970c41d234d38a636892e725c124ce3248932987f38a461f52e99eda2d22973d2b720e23cfc8d3880d24a139f673e8c24a5cb0214043880b084e234a4ded15f001e26f2970c6d1256e3cfc8d3880d1ada321296cc6c11dea4adc6b692591e7e20343058c84a5af108c46752d5977a38845d24d6d8da206640ca8d6d0cb14b461cb92bd129e38a43dd8e21176a47445dd4d6da0e235b2965c1bf0e314ae620f8a7100fd4ade36888cca56b038c01a51fb919247ec32c4041816601022ffc3a7116917e62ff85f917c94aa613e9116a54b0534040528b977e0d245b8520f9536483a4fccd1b1246005a33cc05513f219e22c8c67d0b221c4a91fc7d1247d4a26163884a9fa306747e8516da2da05147f6c2d1073d10de3e789ed086e22d432b90351fda4a5c1ee915e886f1f3c2908436a123) (ReplayFast.packedGroup 6 0x275c8b689ec96e71eec5b9516d89aa376272bd16d1bbe174c9c68fb489ab18441b593c109aa3a1c6ef8d5d81e23ed24f6c857137621446ae8c4d18462fcc4298c2f18722f7c87a87b91cae275c8428da713da1b4c1214d5d9aba376261fc8a7114a30fc3dd894ea78b456432c510397762ecc5de9103178142168b693d0845b080c1164d5d93ae357442880fd10de2fa460c8bbf278a2cca26ad3c106d638642ec84d50652085432c841b15b6053484253c186d63a1c9e0925aa7a304b49c68c84a79f21bc5f48c19177e2ccc5b893c59c5630da9e0c36b1d0e4f02861cb27166a476c5984d5d86d6357486153b98ba2174c9dc84b327894f369e68bcb0be62c9a9e6c5ef0bfa2ca29e5c5d10ba6330c9db459d8a0213fc2a7859ca7932e8c5f28bbb165e2db41d48db4a78f2ed4594833d17054f1658d90d98cb2436432953c386d63b5a7adcf5b18654f0636786d30b962b5c70c525b8d9e1b4c92d4e8788323a1a9dfc1fb0e714ef60a6908f01de1064055839f02ee03629ddc36b1bb14ee62e885d308e64ede58d8658a76b106420d90eaa7670ac410253b1856608129d7c5d11986193a838d07117914eb615a83eca7570ad46514d5d81d23572861c61520063e8c20c90c2a11f400c074836d1f461b3c785908ea6ab4d5460e53a995b60caa9d2c035006e0caa999d3a524c548fe231845d02e607123afc28526661d7c400800d02960e8c91f900ca4eb49d4626533390060a0c3af4ca38fda4ccc65153a790ea30629d2c64b0741361656b8fb51b0a382a8fdd1fb0f6d4e8e84d8288a0e341c462653a18d3a04929cfc14507494e7636b939b884223429ccc421241d4ae695c814d22f1483e0a592ef241d275e4eb8a32a41f020c36b920f272f14a427952b9902e0a0c95c93958a521eda9c9c6d52362149c40a8c7b0cb21284999839b0f654e462509332a49f3b2484d8e61015539561948e55065d275e4eb89c694532fcc5148c230cd63fc458c8ad113be264c4e4920780820c224ebd383205e23d479f89d70dae481a4ebc8f5249e2342096c52713ae04b28b6cda70fa629748e98f1b22d94e3e0e3817322d94e36041814b0ca619642a58f1b09421a941d1817921fa4e2c296801505114e2e294828500f94e2631290c8a70f310c9b5c8fd270e3cfc74a931126d54e1e47e88d11e7e4c42116c26504c20b24116538588464db29c1c96f19ed07de1b481f69d9b0de476653818f164d2284fc621213d4dfe02390c48e1f0de4387805ca6fb2f246da8b3c9abf241c3c485971abd4dee5de8db516613b0e484837905f23c44370819d1d854de6426936f9d52211a4b7c96f26de271c36a86d715d62214211936d186538ce20a8e32a6ef0dec3139152a6eb427459e537390f22e5a9b8c41526d90266005800f01314dbe4b789c7110a21d436a86d7240a108c5ff936d91ea4dae40688cea6d3002c007800d13e902660068a3680070ccc04c830b03ca000a9b3c7cd1aa14d961d48db51eda2c729b1c2ad10954d8659788e916494d7e5da88e917c925be0698cf6927324d449c891712de02cc185830f068a07c297fd2ff11a14d761fa90d69beb02ec6fa5327817616aa90bc045242d45fe181917ea1c3004499350c38da6438200dc08f0035037e21180de8a1b06742864a4d91ba29321e6c3cd21854a5640792b7046634dc46686db25294d1e40788f7119a1b0436588cf033a4a5656d875315fe0b443db8d510a9a46a27cccd7b1f3148a662d92288e1f243438750fd829a43f290bc61d252928f647492168077102451e401b803600ea06fc81b01bd1436041850ca1c7242487150678daa419a96fc5bd25bd00a62fb80288227044c0914e798be639e285bc65d216d472636891c8955f243455751eb8eea47aa515c6e514553da60318f68886f240c21b52b9902e4ae2982c6cd2609219e3f28866a50b180c94251e3a3c6324a03bc0771c4d49960ce92649f7b183c7de41898d8e06228b5c60922d525ae2cb896a94ff089453f4a79871229e28cfc433268d332e35e8cca98af0c0c62b491d8aee2472517c087233d12ae45b8a2e88e311c42554057856a015a9adc08f01221102359c6b326b3069437853578f9a27b2139c0a104e513562e984d50bb1180630885d30c021742998d33116f54d566148b75166e2f643758b56a6a7213c787859881a721440694fdd97062d7c5c48fdd16414d465f288db17e54d3e47a8dd8a4bb4aec9a78baf24ba2fc29a7d34f25774aec5f9534f90de376a95dcbc916f64aec626534d9bd2098a9a5c62526930df444c5347a6720cf458f532d947e3dba990c73111a947960ba819e81a7214c0694ccb8c1a174c79088f71f81034e6658c3323ca034c6658ab726414c2e485862506f62262966c3b1066e429a8f2cccb18664b34665c0d3120e4d24665836721c64cb2665d34901a6241c0f791e50c1a174c985859719961c6c3898175031a070a8f2c885268e034a665c9070b2e120c3898119216614042378cca8e1f0be4131826503a64794101846505661c3a9a4c0d303de241c44c860d110a07bc48388990c1a4d1e4e38907223a28346538f3f08461094714533986660cdc5924e59948a24ac7db4ca186d632824d6c9ad16dd034e53e80d29c53002c0079023261e01942a5814f0ca5034e0698c332642034e0698c1910de)) (q (ReplayFast.packedGroup 6 0x370e04380850dfa193a26ac12909a934e6497821e99db02042268dec958f2fcc5ef8b7b16ba2cf40148c2e889b088c708842b064e15d422648a9992620447138a710101209642980bf10a2215c75a938d11521de441293911e3608dc1ce913d12de09fc6764825817e22a43bc8005028a214442b938d1d6a209489e896f20ee12c401c839d04624282454c85110ae4e340028145038e214c05f88a927223c6c563839d227a0b3c169919d1a721d32454c85110ae4e340028145038e3ad442980bf104a193c89e9077073a08c46aa92f108e625bc4548d39911a223c02592dd2192135211bceb51612017c007800d007208da563ceb5017e2c2402f89f9801e1a7a4b7c74f0e960b5c41148a98ef6086c3a748259d6a02fc5848e270d3e1de411b80390fb329c4409800c846f08dc950469f89824a844098dc28c03208c80545918e9a08840eb925f23d914263bc8c89044614222bcc7532542075c92f450988560c9c411836d232d13569aa8bec895b1a241e98a530d161f6413e933287a31d3c6f4874a83e71dec2608cb303e509462ba85710e95087e3a685790e9d07ce26080370e9d02fe53e80be81a7107c69c9008817f05ac05f896f0d7a034a05fc85310ae21440b589c70d7a183479085d304a207cc48580bf1bbe438c2c88fb5081212b205fc6bd0ba609449d78cc30cfa374c90680bf073a101c20493cb190a07042b5871a83e7271c0b5860d0d7a07cc6ef85d3043e3762128c14b0332001210fc85710a2180426a80f11e16087c5499243073907ce6ec816b138e1af47908cc30cb2052c30693af1ba602fc340865b0ba6214c42b80fd10a2400c0e181f3120e142438d858f190a386420c839d074e37ac1288bb517e64f4c51f8d0e84a30f445ef8bc9185e09445ae43d18efe0f4451f8a0b15962b1c4378bd483e705ac4e386bd1e42330c32c814b0c1a4ebc6e980bf0cb6174c4298851144e2fb434f93b519520c948448a9b03b207cc6b581db0efe311462388a31bde2b2a34fc851144e1af47908cc30cb2052c30693af1ba602fc32d885310ae03f41ce8825074e35ac6f588a9147e282c34f877f18522b1c84c8b468d3f0dac70c84b913f112b690680051d6a3a1c1ce814b028a1a7c3f384ac9d0f3b6c6324e199d0e3862931c5df19cd38667da8e18a4bb241c3c5934a9d0f0dac7434e758ae213e2412cedb000a3ad40a291f31cea4eb41188825002d3b6e033867d23a514262848a5d0f653abe48586211d9a4c2c9bf44ad949e01a47578f57002e12b4875458ba75a0e72256c58b095a1bf476d525b8d862c22921ca931af34e7c118477f9af21dfc5e9524190ea3092387c9070f161c3c9a580488eff1dfc612523f95ee0e921e8c3d11156229c3dd931ea41f2fc46168bdd16f22d6c0148b3aa207313c80a92e726d202640149016a1b70bec15182ad0739430e1598202a11f374c779508585524eb41d14da78f9a369a83bcc9304fe09d4779807ea05b0dec0e093889c330dac70c8adb06513d6e6e991d29ceb14a47138dd300ae498a6edc3331bcd2c264eb814b1d6a4bbc03e49d7810602149cb416b94fa05aa491c40d11a116760428c970842483c9834219810a4e320b5c9d709fe248c06986cf0da62c246ed816b21d637543088ce9081e0ca419385cf04320b24023859d110e48fa584c9d71246034c36986cf09fe2c246edcddb1bb1395e484837900ba0be43c5861526f201249a64ddb92120d9c67489f518832b5c9204b0990a621444eb892301a61b4c36784ff02d643ac7ad8dd5081e346c1939279059e0b5c9ca4ac193da306253dc3b106e5288e05c830e93eb0bc4207923e928729ec5608b09128527c65398ab91602250a491c9231bb127be01c80350bb127164508615146e27144fa89d3144627bc37589f095d721dc5754ac3866e38da4ddc0850106052c03e84f30512152c504492390ae13fc203885113ae0d9c69f80f11a360c9c7d1885312461b3c2e792c11bd249e416482cf1cc60e741d2920d0c9a3b4423a8463091a24247ad4923924613fc203885110a60d9c4eb8fa31a7e03c45618327137639d2561c6110c02377c816800c93773194033852123a6156483b8ac29247275c27f83671a7e03c42038d1b064e4f04743892315ae4acc29184b90cb2193c0a288510d4a15442aa85590afa2a7c34f890905f21e2c42744ff9bb2214442b89d709fe034c36986cf188233a495d886f137533a6074836d27523e8a620c851115e215c4eb84ff01a61b4c367836b1882086419580e924b9310621692c096070bbc10c826293db21dc5c449bb977e2d4c599929906a2490a27fcdd910a222bc429885701fa26ec6ed878913ae18444f6908f008e33a472b925b08324ef458184af09fe11dc9e78c3917922d746268c41185e0ee48424b03960629942e792aa9caf214c42b88510c2218046ef938d1e16087c52790db040933a6674925b1cad42163ad8f369fdb3fb41d14ddb9bb22144457885310ae27b44dd89d7211e09648428ddb176a440c5df4ddb90ae214c428825901fa0ee461f8a3f1416376c9e990c3169e306c60b87bb1e45430e9e690c2a7a7215c07e90691652434478150c38cd638ac861508590ae21444eb90850d9e1b4c674925b11c200340058891274933a620c8ce8a7a3213c42282cd05f545b64398b8093db) (ReplayFast.packedGroup 6 0x3c8475f4237961208dc1598d54885f02fc21787790eda08644288edb1eb6166c224869f19264aa4005805700bd1a7e225881302a5112e5318529156511267ad806310ae214404189d724b601f487e818f01b2221c312871a885f086442880bf1db63d6c42b80630892020c4eb925b00fa43f40cc840b01b210bc30a8d288893135475a8237006e1f5c294800f10262aca217c0bf0432214476d88571eb6018c75f842f09aa08dc9d691f2885f106c92d42fd829a1a7c6494219817e08643b982fd1376004400a8d990faa02144038d59043e2c2c3a582170446075c08a804b085e03e442b8909109a112c224844311320e8c99f862a93f3019478c49bb817e08643b987d5100e09443a5865909764a923eac21910a20bf405f87730fa905ee25086a5051205ec88b44958a4e27e210cc2fd14e2101c428849504323d24589888d137615c42e88ebe937702fc3bd885313761d1c3a2857c962702fc12886591d7e12fc8ac4a7190a2125410c8087010a0bf405f842f044622a410f877b0eda26ea4fcc811196926ee42b864f0cb212841cd8e40915315d42b88e10892b086404382fd017e26ec20384950aea09442bcc5712015125610c80bf10a222a43278659094205140a68069010215e424a84bb08e922a605f8853115126ee05f82fd0432214442b8087010a10bc42988a90af2053464984a11e3645d2454cf0d0a4e4e44327469f9cca39a210cc2fd04321a7c205840900191a7e42880bf11521db43bd82191376005405f88570d3e355410280670942381a4ddc0bf11521db43bd821910a202fc42b869f001a35549d8805e91530bf442880bf0fab1354205869f90ae4e3210cc2fd017e0864205840909aa1a7c89e4219817e086434f82fd089a1f540a5814d227a2b6c20c875303623afa3eac0bf10ae0bf410c869f089a214432c86530a96128478d852d22ea11cc21886008d3f02fc3bc876d10a20bf43ea814b029a0e6c34f8e272722320a3eac0bf0ef21db442882fd0cb2194c2a5852927221a946a8817921fa01f434fc9ef0d3d086642882fd017e135442b821889ab0f4456d8ca90e99113616c882288630b543a942fd817e0bf43b9844d1ab210c2226c2fd10a23ad405f8773089a201c10f874b097624bc040444d817e1dcc218c43109aa24244288eb5017e1dcc226803708b612844dd83d1001e12c4178880926f110c605f8773086213566cc800d095b052c002443190a23ad405f8773089a00dc22d843108e613cc32c8809028a1d3435282c90ab215444244037806e00e43a7445b8c9e194c0a583d108e600e2226ceb5046e1ff452e8a63028a33d2218c851094202fc3b9874f0e9620246f482890296215c78d83a085fb02fc26a88511d6a0bf42188085097e17442ec861501e60d9c1938853111a088c78393090e9510c605f84d510a20bf442b8d4b10a610c46b5844d000a052c89e8d5504fe08840ed839d074e0f141028e911b8a33246238c45187e28fc5058c290e5a121c8b6444d817e214417e8eb510a637bc218ceb5017e3a1c9c8864f1c4e1eac53889ee85fb02fc26a88511d6a10c4250844d010a021c42984ad0af222a410f877b0ef20bf43ea845b03be0dec493c88708b922a600a8d8910a23b6410b920d0aa21f5425a91ce8fab352c6ca4579817e4bc47838509897631ba226c0bf10a23ad46a5844d10a61f5400a85090ef61de42608d950af20e7416988228a13005405f896f0a1213023eac44d017e13544288eb5086212844298d6b0cb6352c97889bb001e215c3ea877b0ef231146148ced11451f566b58d4b12de12c46239201188a30a45458bd9147e282c10187d51af63e6488a848721a11f561bc821b05da0972226c431017e13544288eb5161211349c8823700be1de44fc444d90a21db411b87d518c910c626a80bf192610c44548dc325e2214c4938651028a2c4c25a844c962721443f38d4b09462c4c3bd8d951db20e7413c80690ab615bc2b587529b2b31146148d6b074e30fc676d33b1f312c4e10f8ed9241a156c2b7856b0e95249e043857504a214642b88e110ef6483486e87528a1314246f6443189aa324c05f864f0ca6052c218913d124e4bc429688571aaa08840338853040a36546f64927a0ee3bcc1e2839c8863194c0a584d5192602fc71391d3078a3b5401b803914c601fc3a784310d3d135605f885309aa33b44288eb527223c1c5898085097e3c342e885d9124e1854079888d1c1d2c4e05f84d510a23ad44298f0719da4e44743892710ae4e3478d8f4f2279249e25092f1036211d42a586a51626249a743ceb51612017c70cc00f001a27ba676cc930c9e194c67684bf1b8615d48ac8e1113dd33b6649865310ae21440a2814b19da44f483b839d046235546f7c1b10ba222344b74ced8ca605140a5864f1926389c29089ef23e620961188d5489ab2094043808510a602fc26a8779096a2c2c2b78ced10a23ad46f78015196636248e74def9e0e31c2676c825017e135425a8c931b8633b226ac825010e021442980bf10a2215c00281451dc2071c6f784ad09423c6c1ce828903ae087c3bd888d111e012c26a4def90ae21446f744ad9e1a12b49c84def90a602fc41288a90fce370c2518c93010237bc08a85710ab619440a2806904f20e74118892f25e537be05f844d889a3afa6efcfe317ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc0d886e0840302fc0f9877b0eda215c10087e70ef208dc10c86bd0d7e44f42048f57089a4bc42608a771a9911366e98237017e086435f913d03e61db43f3801900260adc3a38473046e02fc10c86bf227a102435e81f30eda1de43bd804b1f56275c07e42b7881229dc23a864d0a3a28220f9c0bf043209e426a913d08b6353416683d1046e215c15b80151aaa08841d2839d10a61924326920d0fce4ecc1bc82631f0207cc25186bd0b3e156a15bc0bf043209e426a913d08b635341e888a1036202fc22d8d4d043208dc9858f27150637b211bc219017e08dc3b98279056e366400686d3033a066c2158ebe856f02fc10c82370ee609e44288857056e1ff47e4842f0ed2051422686c314d9113626a87d723d90ade05f8219046e14343b9885704f2214426a82b7006e002c218c45b1a990ade3b9827909aa004c00788a11012116c166890710a6211c85a858a84f315dc2bd874a846f214411b8219017e215c13c8853056e223c21886d322aa3afa218c0bf043208dc42b827910a60adc3bd800d1aaa09fc9d9839d1e16375215bc2b70106052c0ce92ef1046164215bc4d5001a355413f8a711af20ada13cc0bf10ae08dc10c82790eda11342188a712012052c4dd807d0a5240d49c887af00321d0c54f4431889a02fc13c876d04321f9c00c850d017e1de43bd804b10ae08dc10c86e1227a10c42e481b10b9e0534055888f271e3fb40bb812701b110c621880be889b02fc13c876d046e0864226865514e3017c40982830f6e19349d58fec8cab1b0c32a8158889b086436186bd017e09e411b913d089a1d1c75f888f08320c9a226c279017e1db43f38019086308dc10c8a77086235347c183a48863113421848a18dc206c41e8427984f208dc10c80bf114229c437083d109aa48bc0d84a71914209e405f88570432052c536c19d137600dc29490351e360e7a4ddc19b033a493a4b7c6e1246e0f42450c279046e086405f896f1142020c796845b09aa35340d848a1817e08dc10c850d227922369d183a484f302fc11b82190d860f4426a857904f21f5e40982830f6e353429480388af31b0c32a800b006d09e605f823704321b0c26a86bd227a116c6a6827925ba385c54142cd859a0b243a6445b859e0b4c3a642799576086211bc851017e086436792f9125e02fc42b82190aee15ec7c8874b0ae61afc0438085111a08dc7868ab32722155c8f18509114108de36786bf010e02143f380190a1229b48f184a11e360a2488b4219843202fc11b82790ee6241c403858f04a2213442282af08b513ae9b98c04889326ec5ba4279846e08643eb84eb017e1f5c3bd87790096112410c82370d3e15e442980fd010a19f46e9920d04f20e7420389d7a05a26ee5f6882598522cdc5ab802917b1112611b82190fae1124275c64f0ad24592224c237017e1f5c3bd87790eaa0864428885301fa13ac22447d7817e086411b869f1a7215e234fc4bf1e4115e605f8219046e13ac04388510d3e1f5c3b687e700321424978814d1d6a196420385750af11f5e05f82510c9e196433e814d010212ec23a874b0ade1f5442984a68fab4c2c48586210a023b34023469f817e08dc10c84eb10a21a7c3b687e70032142497880bf0ef21db43bd875510a203f464984498cb630a45f68d6b144e31144518a3f14161c9c224848703d62d1a34fc21910a2289c05f823709d6087c128864f0cb2196c0a686010d3e03f44298c451ad6228c51f899317860ee462388711ef62a8c5a5469f843a3afa2cdcbf326ea3012275c52710224c0c22dcdd30c9d08de10c80bf046e1dcc275845b002a366400684f38296436222dc219017e08dc3b984eb05fa00dc847845b0d3e13cc239859a8d3f1dcc041827509aa0e722cdc45b017e08dc3b9821909d60bf430083d102961a7c1cf445b817e08dc3b9821909d60bf422d8037211e180448382ad00ae211c404800f02961a7c00244eb8ffa3d6c217c27d0fa61ec215bc1d303aa1d34226839c846f0adc00a821910a208dc05f885710a635ac86c814b001a35540ed842f0eaa1dec3bc8887111e081403382b10b3600ec8b28a270cb631144518a3f141611265f68c29222a377a217c01521b2052c006822104fe3554429885710a225bc26a8591059a0e7421782b112164c2c102837904c622642758048885f00544fc852d0c9e1964340814b10490ade10c8851046e02fc15b876d0fce1dec42b82fd04024bc4300842f211e019c7ab83c5227a052c80984488c0306c4790442f885e0ada224c2fd25e21dec3b68857040221443f386590ca611cc6e9860104ea499c1d0442f885e02fc42b87790ef6012c11b8219110e223444791d508921f5477093a122891f560028fed031e44f2224c4490faa0012217c0bf0ef20864428885713f2166c1d38a27046e1db46b5875522ca196c21747d5864e4b740a58ad68893113420c818f15fd0ade11b821910a202fc4b782fd036200e422d84730962196c6e984f30106135415b8ebf065e0c9c1b69190856f09d442b82c90436214c6b587e7040235ec15b8f57074e289c217cc45114e28fc505933d185108de05f8219085e08dc3bc885108923d6c443888d23aa063c0068d550566017a34fc41b1d7d112658487d8846f10bc142821910a202fc7ad8063046e135420d814b074627dc15881d90e92) (q (ReplayFast.packedGroup 6 0x13046728adb059e08cc41b87b089a312b479482d10465112e36a86d70b920a444078a67094e056442a84d10982216c009852911be112a268c4d107a10a4642f8290999323ec41c4841978a094c5c94291852220146ca429199921a1442a829102b223346ca88fd107e0a444208e0d02b237bc7034e0d810a328a6f7c8d51bde108c10e91ed0ae21d42703c29111aa21040ac8659032a34f46f7c55b084d332642a88410522285446a88051071285632782510ca6065426a4a0999de20e2420c8410ed636523ccc085032a109486c8659002a11cc8a546319036462c2a9c8cd082a2452284cd6b1a0628546228e7b1d5632bc96a439790aa206c8c588cd082a216c48a429190be365442d880510aa1b0436b86d50d4e056442091ed0ab6142432d91e905220e5c0128bdb18561d9c5ac45099b2a1b5c36a8805108247b449988550d82156c0ac8169098214220b4c04b0026154c3a5874d2422195c23782250b86053c34e8863070218c40b4811e872f179415c8799126600945408ac916222f6c6008c1f185631245e28397147e290c5058a031bf61bc437786b303523e5a499c8fd1c49210642a8d9510b61ddc0ac883f90c617ae01285ea8f33235c71292568bd74dac938455b90363caa284c4970ea105660ac880f2572129c416834308422bfa253c6d50dae2bfa0acc15910aa37ba176c509001d056642a86d50dae05641258e951b0a0c6c75d424b883e24ca0acc6d70daa17240ac885504963e3442d8ea500fe23f40a690f91fda14b443189f884970564664880524ca29dc6848841106e20fc125864d08e646cc1d2424b803211d432b855b0e8e0514765806882b3217c0ac8cc9049600648298e1b0fcd092e66488550f3205642bc824b0cf633cc3278c9302961bf400b85c9042e20648a3424b90aa056412584a70d0a39bc40c82fd21b2052c17644a790aa05643298c930296216c737881905db172400b424b82b215e428484a7001d056642f86d5199221543cc81591ffe00642f5928f14ed056636b86d50b92056466488550f321b5440d821b049613043a9424b90aa1b0420f9213141233243cc881b1e8e4a3c2398657028a216c3f389150ab64834176824b00d128268f486830d0a192413a8a091229332642a8cc91bdf21f46f2c5790636489c20e8819247a3612664c6d50dae1b046ca8805199247b447e88ef1192218c22d82cd074a0e740a293ad13f2377e2cc88489b8730f461587bb1891365642a88389af3009460f4d55a38e14b486c80651fed1e5636a86d70f2934e610d875099eb06a421e4ced94da2d92664cea323d9328e46a819521b21964239874a98df020c46a819521b2196400a84732015319640c9320962720146534a6d877229b2569c153002d2aee2118a8282b329dc0ac49518846484a147c28f12a12ace81186fd115249f254fc42311a929de36a86d7001d29c61dc8dda94db37940da49d78daa205441649c58016003c01949bb91ea37b24b7c731084e2b6c706492f8daa1b5c8754927983223a45df48a18daa34d244ad1e702a71dcc0a9488f91f21b5c759482384f2094432c47d990263caa3ebc81126011e5626083d08e8708741b586559c023b022a9c25108e60f42256c8130f6d034e0c280d30dae129e21084ac82f7052c210843081a7061405f80d30ee623d48178f3f02a720148f640d3830a02fc32a80d30aa60c6c20e84a702a6004c0a6817b1a9a0e7c36a91fd1b0a23b483192b906c208da253c41d0856088c82d85b10e9a22544674153830a154c20e831b017e129c0a986d51b0a418c44a9212894f154c18d8185017e129c36a8d851036458232ac185017e23e420690d524261e5436a8ef68b93005400684c110363d522cfc41f2425154e0c285530da237b22c8c81b00fe12c43a5455381a6061405f857902f6154c0a9800d110e34d20a9c0bf0eda034c0bd80bf030a15e40a98185017e206404085091a4e3c1a0bdc0bf030a15e4008814d1926002c32c88190a4e1464693817a8af3107c8c5455390a6215c253800d017e061440c874b097e03e410f8217161634d402588891116341422444a7830a02fc01b82b709aa462c00742b7903212ec3a540d3830a02fc47b86c1223a34d4069423793f23c6c7c7421994a63c6a0c2c237030a086436982b68863020c4464185817e08640c2877304f210c4251cd99001910c611b80bf030a1dcc484821904f20f4425186e110a612dc72b84bd09aa215c4b784311389128e13c84a3001a15e2251c80905e2361c2a9844d8e0a4a020c2c219030a1b4c11b82b7a2b63afa100c555094d07ce1518288830b08dc0f98851043202fc0c282010eda29c415b849500190ade05f8219046e07cc428818504021db4538900910a21db4538877b25f215cc2bd8f0d2606089c3db8ad31946101c1b38399124d080613c84d507a21b8425e85c9245e29944298a710019061605f885710a21af435f82010ef61db43bc8a7100962b5c7da9103030a40b2100c6bf09aa0f443ec86bf0fae15e20f9c851017e07cc3b6877b046e086442b8201110e223c15b92f90d9e24ba15bd13d1aaa4ecc01d4201817e07cc3b687e7003235ac3bc877b046e08641008d4b188a0adc978814d089a1b3c89e8fed074e30fc7cc933b185111366a586e11e5a365497c81f9044d0ade0098509001e) (ReplayFast.packedGroup 6 0x1dc6ca84f50c3a16ec116814b08420e0432c88d11b1620cc27c45bb85fa05341cb8658845b02946ca807710aa13d4079861d0b4647a441f86870cb6216c116438188422352116c61d038e16d42c68503008a08b41f48381015a03e4091422d804a08b22dac00f0f31168e32786531926052c37e8397001a14b401c89c50b263c7a1cbc58d1ce903ce42a8d9510b60294043880d1ae60e5c54f80f300264364095885f1081053e03b8605277103de0e3861d1bf903ce42f885500ee365427a880d01ee020c052839720461a1c0a78d8b0e962a7c6b9885b015213dc0798cd910f913de30e907a872f36540528794845b2ddc6248dc3178a315c53640f7814a36546b9880d0106021c42a807709ea216c327865310be23541658423083e47ac62d85c30c3a0e0c054822d12de053c27b80130b462122054c0251b8603da052c863014a16ec05442918436011412f40a99b2a1b5436b8397001620346f28d950daa1b5c1cb800b00ee02942e6814310b6385c054812b1f96484442a849b101a42ec2db82910916210227ac77500450a4624c806905d6126c2b08123242e13d427184f1070240cc42487b90497009407bcb77175a30ac5e28c3514de2d62052c8631b2a1b5436b839700160294009824b0c92196c42a885b0da21a9c03b85b50b7e02ac1488abf01ee13a40118f4309f215fc0128c1f16ee2eb48238c4889d308946b24291872e029432485bf0156215436880e110f902966ca86d50dae0e5c005880d1bca1b541cb86d70016385c03b82911b2a203400980110da22154577842309162bdc05286570b8614b427480670b26008c7a1828d09fa2814023448b8846122a70bc0131b2a216c03b814d21f2107c1cf852d0b26153497a89f8997f201465f4841804a2eb46248dc31081382621192aa9c0f048c2b0804507010e5e42a83971f1937f690b83810245379647e8e1c872f365403b8d97072d122e2c3848a845b0bbc03190b5109213dc116821304c5365e6b287750442164262ccadd1fce2b62502c2ef1409298e02290c48ecb1d945ab40198032116c3d844e18dae1b5440792a1094e298c2708d968b73021429390228aa7154c46a459d98ae31645bb44e98b7213a405580f7206608942ce44e9a542298c2748d969b1715c423990d898e331c4679806924fa04fc0074cf380ca147403e814e8a7f0b4c46745398a7e14e4377459d89d21d32148c0c50c3a170a0fbc77d04b901de0fb82911b2a1ffc2ce8dfd00ed16760fb8d950ffe0a448b9407790be215401281f7052236542428c490ffe33cc5d6807703de30ac2ce8085142a218c32d868723d21a0c5bb924b14ba166451f88451092264c47e82f5178a1a167b68b588b3b215401281f7052236542428c490ffe33cc5d6807703de167432d868723d21a0c52e86850a4e218c3d98b7704ce4dac8d883ef22fd1a163428e3e8b3b215401281f7052236542428c490ffe33cc5d6807703de31f43298e3f0256218c2ce88d516ee1ee41f782ba99e700940fb88552572275c42d8c85a73238fa50ace270c9e194c290813f14ba49ea434c86911a919ee3d982a31091167694b87b1203a0b1c42441f780ee2154148859d11ae216c0fb92b711a20b6433d8881142a495a33dc67b0c064eba2cec29100ee167433d864f19864a14148859d10aa00946008c4311f64bfc94e4a67a60e4b622cec855004a4e1c0fb8855004a216c6248c1f052201dc5e2859d253e2eb453383ab0b6a215403b929f0c122ce43278653198604ac2ec8193015248ac76983ef10c631965bb910720523c722cec1f710aa216c03b82910b3a31948f4883f13f5319603b864f0ca6324c9d78cc3029618242ec8b1b2456489a533c915262d285679f841719090bce1798f04907f107441f49239da620a4468459d90aa2454737859d11a210747048ca924b215d42ec8609276d237e0a682fd265219642b4884905460ab488b483f8636489c84d880d1016052c6c2482d91fa248a3ccc00d1ebd1e56406841f11a91a161758dde8b93203470e45799d2a112e6c59090872f215491c41f790aa07da148c8550da207de03b8cf682b3108c0fb407790be05641489295072e23f483388fb0da212141a1844b00ee235c40788550af2196c34391e90d0629742cc87b11fb2354415189ef15fe21244318425031e1ddc1c0916b1d1a00946158c4916b22eb49698b768af3419c1a18077101e193c3298a150a42065441b92b115fd0e5e42f829102b21b441a1844b00ee49ac1cb867b24de33cc30181991eb9112e40786d10af220b464b8afe8523217c0ac86d11b2a20147698291010638343bb8798852305641488d95100a112c34192b711fa1724318c6d1010e12fc6329249156517267698adb0da21d4c25e8d550b6a174a225cd9510b60a440ac88051da61b4442a8a150eee20fa148cd9502b2201436885791bca325c57f84bf0bb217443048b1b22e105a60a490d882b30a440ac867b0d8233cc63e8e27068606542608adb19c9056642f8291101e05640b48343119a01dc1cb9067098233943a58adb05aa1ddc41b8195084a1ec47d3827b044d0e5e1cb880f119a0d0c42a91e90d0a4c0c3188915082e2bfa1cbc343101e31f43298397032a2bfa0b4c291101e056442a86d50dae129c533844b126634bc26881690f29134640784d10a52))) (q (q (ReplayFast.packedGroup 6 0x4c0f4807710fa0894211858280ef366440682ef04360294109829104be07dc1c184e70846281403b884884272034527820305b60acc464884683d3004c00c841f029a010c11b8fec82fb0064054814f02fa46d421180430bd507260128c2a838f00945d6417d883e010c432414f8eee156a07bc02517dd02a63688019107202fc069885317fe03dc6148bab17fe2f0c5ba80a916ae21e47b68b911326254451f88ed25a2311207cc21b233903de7c9836120c502a63bd855a814b1df469c407785520a3200cc0771b2a006436088fb1ea100666ca80a50ffe006446b80f70152233207bc0a50032235c42d88551c66495a00ccd95014a1ffc03b885509ea071c34391e914ba006447e80f68033071c8f48d95014a1ffc3438a5d1fb2491c00c807723fe03e40be807d24f60324055819911a903e60e391e91b2a02943ff868714ba3f64923865b01f2006442a807709ea216c0a7817d00fa009446a83ef031e109481e84f90c3a0314703417d814a215403b8d9509ea006407c81c70ffe47a43438a5d03923f649238e3f001627bc0be41c98b1a149c33d414f9b2a1ffc42d885513ae4e640a741c7814a31f442a80f9003236543ff8a151c7e3c5c713800d1f6a00e466c817d90d648120a7d1ed10d103e605280191b2a1ffc54f885500ee13d44fd80c78106021c26a8342803321540528019018e3e3207bc2f7108d031e6ca88fd1c65006643180a51b2a031c00c91e90c8e3da2063c8551f1900666ca885b01ee0f9403b885509ea02948ff87ff003239140a780c7019a233c1f782d1203e1edc62b864d02fa06840128bad18922f1497e89b50305031e6ca80a50ffe01dc8ff885509ea00640a78e4510b603dc1f280f9091e126c36b81c90706031c270807f24c21ee41258ea105de084c2788262829f297403482eb108d00666ca885b01ee0f9403b80f9091e1b5c36a80a523fe1ffc2e0814f00320724063817d00fe193490a87b680333654052807701f216dc42d80f70936215436a86d109ea1ffc0128b77175a30ac6248bc5038e006467b41c78f7220ec7108a3f13263db45ac87d914c503e642a8d95014a03e48f486471ed23e320c5ce4510f903e642a8f8d1b2a01dc05291ff01f2053e52e92ae81f31b5c05280f90392365403b885b01ee0f943688855018e03d46cb848b13f5031e0a180c681f3365403b861d0b86033452e929125c503de42a8d95014a009414940a98dae1b5442d88550af1029642a8d9510b6029492b88d7015235bc07b880513f503de052885b10aa181492b40f388964daa054cd9510b6215405292570daa1b5c9b580a9101a112a054c6d70daa365442d885524ae235c9b588cf082a112a052c863014a215403b8d9509ea216c079849b093202a46b988fd01ee03e432786590d0e47a417b8d7122be2a5c46840f991fa4a0c745858d1ae2211417b87ea81ef20b46ca40a980ee03cc24c848f093602946ca885b10aa03e496f80f7100a4a0c406880b0c9e19648e3818b0d0e457c0548397152e4cbc0a784f7042a0cba0a7c0450ac103de07c885510b602940a7865b01ee16fc46a40f781e6053c2d9868701f24b7c03b8499091e126c05288551b2a13d442d88d5152e071c07b8423209a26f427184f1008a15f4054864b086a2acc1928ade81ef1cc46aa80f6829f03cc07c885b00ee2154052864f0ca63a2c09583e9029e4a1c1f7916f004a16d460f414f80ee0294079864f1d1636542c68087010a15c407c885b0936215427a861d0a02011458580a881f301dc079848f014a365442a80f925062034405864f0cb20bf48f4814b107e1e6207cc07701e6126442a8d95014a13d491381e90d0e47a42de838101f203dc0a740f9a44e365442d8077045a107c7da83e90d3a03e484288de845b489c75a8ed301f107a6052922700ee03cc42a8d9509ea193c745825113f503ce0528d9501e608b40f488fd0c0a202c1a786870d063acc4de434f9b2a202c329834f032a38a2302cd950b9b23f4466439782d226f20f4c39703d21a0c343822d01e602946ca807710aa13dc2e688d5100a202c4de8cf70c0a37822e6c22d03d2196c1cb885510b616fe1f7802509f3307c5bb8bad18922f1459c924b231a40ea27bc855014a053a1cbc85f00ee18740f486830d0e08b407980a510aa365427a885b072e3ec427b89bd084a235446888051066298c05444f78b1a140c27c8045096a02a21cbc0770c3a07a43418687045a03cc05288551b2a13d442d8397100a202c05489bd09ee0114281883311a23f040c785bf0ac10e5e03b822d01e6029442a8d9509ea216c7258e0d015213dc1cb81950b47362c32c4397814a23520f4c22d1b2a216c1f280f3014a215403b84f50c9e194c1cb902b0b86181457b85a30b9a202c7148149032a23441978329105220d41c38215048e07a463845cd814a194c03b8d9510aa13d4116864f072e04ac42d88d507de009460f8c490b6b2f146298c651671168e052865310aa08b442f812b10b621021cbc61d0b860e5c0668c5b1fee06542e988d111aa20cc4029020845b02946ca885f105a21546ca80a50b4647a441f822d029f053c43e45a381e6029442a885b0c9e194c649814b0dfa168c987857500ce27e400685b50512424a2d1c0771b2a215427a80a501e6168c30285bba44e21f2116c0a510aa) (ReplayFast.packedGroup 6 0x30f40bd802300322fbc60f8383015201dc71f84f51da61fbc0be8b93145603c466c85d3041630d40f7882126d6248c5e28219185614fc2508553095e137c86c8739029213da10cc01902f6009460f8bef189219ac0118bad1a22290c5018a4114320eac0bf8b1115920e0c03b91db195a32bc5ed826d0a0a156c32786591672128409f81ab00d21bdc299855f0fb505f61c180770152009471f84f51da6307c00c8bef02f631243358023175a086466c80e7167205f4410936b178a39646884219804a008c5d6838300ee02a471f84f51da6307c00c8bef02f63124335820b10424dac5e28d1107560fc451c89a3071e04ac2d1420b870601dc05480251c7e13d40bd817d875a122a0bdc02500ee1214012807702f6327c621417b804a01dc1c180a91c7e13d48938c428047009403b8023244e05ec4058c4282f701dc0548023004a0e5c24a817a819f37e40674023804a02a403b84f302fa008c2da8c84804705f438f8025183e00645f784f3189219ac1c180a900ee20e49b58bc502f6202c76983ef10c247d46298c571cee2914495843b05ba008c2d989fa804713a42b8856b0046196442481450fbd05f62798025070602a400c817d190a20542938d0d23624e4c65a8145029a0e6c10c8a2082fb00946158c1f00322fbc2798c490cd60e0c05480771b8620e49b5817b010a16ec2e885db02fa30d46d68bdb04964734008820a82fb01dc0548383004a00645f784f3185620e49b5817b0b76021478382ed041600448e68d590eaa05f22ddcc2b09d212cc61a8bdb0eb205f20bdc025015201dc0bd8e3e89e700940548077072d13a625f84bd09e638fa25cc07723963b4c20984e90b6e07bc04280a9003212cc2b884b90ad6408c3278659238e12846c881430fbe212439c82fb04ae091419545b7810a12fc3188519239116d640a93571cdd16ce3b5874a84332974641420b815201dc00c808119261284144820b0432445a2c8d1cb0e623b4a2c1c5f9165217c45974561842e0a622adc0e7223d154e00c8d4f098618cc4308739002a47840fe453f81e2336427a8fe9250e40d439c847309ef4c6c06744f5833206542d18cd8835f06bc6fc8cd9085646640d8444b801638620bdc14b02f6005486c438380ee00641c1844b004a4e0c40788cd09ea138462144f58706112c03b8019270602a424b887c890b121462144f199ba264490385a889d3149c40a85b90cb2050c53444e18a4e32c49818f2919c21d32268c8d52182234224dc1d7044d12665f28bb516ce40ec59444978686203c2128afe892b0c6c20e91b116123612225c38300ee02a467b8343101e10844668aff0a4e125498191fa870700949c38382875b0fac621433986722e421c8c917123e24d44b0826b075a04e41c843eb900a17321c1ccf700ee02a400c8c510706009460f8bc518922fbc335848b08960fac5d68d11147e277c2d4887d084a38fc40c871110c210948f58236889701dc1c1848b07de006462880251802307c5e28bef189219ac054844b13fe1acc61e8b1115922a045bb8e77147e28e44ef89a31bea40041f58bad10fa10948218e3f04da09bc135855d1ff1122e46a88d1100a24521f5c07707d620142dd444b989230f400c8bef0cd6340c73b91d123e910d646a84251bde31ea1f5c383122a01dc69a80a9273a43aa152c2a505110e5e62188ef273a4c4a1c1c38319ed03fe10e80fe870701dc5044381903243aa1b0c217043d0d3e621876518510a4e6218c290ec62f6211bcbdb090e30aa063cbe518e6305a054c077003208dc05f80d32316206c1688ca71a4e233414980a9018e35443db876d11264e442a687ed0ba6194c0318ff6815308dc03b8293003202fc041881b01a6462c16a80a9119a021c6aa88890ba50a4e00c8237017e01dc14942fd988a094c5c842a990f22eda146c28d17450a4e40d918b194e108c6f64237804a4e1c11b80770552108c0128bc5003208dc5f78c1f189219ac03b82a9083e2eb46888a3913460eac16c8553119a0fbc1c7812b05fa0a4c4fd42fd883e0b5416c8083010e436405489fa8553234446a880d1229092e009824a846f009403b823718850a4e06388371aa10a461d58fe4851b30845c48c1b1776305c3dd8252849712bc8e64237901a3272054c0130ea611cc811407780321b5436b807714ee002c00680a915a602fa116c76d07a1084e3ff90a881533e3403bc0770152084c00c80bf03d208cc40b8225110e1d32109c077015207a49b686d117fe01dc05481e926da3e4a0fbc77b0fb107a600c80bf102e1b5c36a86d105aa0b4426a8ce50f6e1de488640a98da233dc3688077102e1b5c36a883910fa13a411284d10e9901de00c8077015202fc47c8e2481531b440548cf683931174231920d07aa0ad40b983ea829f23cc20a83c90a7e0e72054c6d100ee24cc5ff8077126621ac6214077803202a44068077017e2cfc9b640778da201dc67b40f78cd63dba03bc6d10152203403b876b092e1d3203bc0190da202a4353807710ba03dc27a8d990b22053c6288025180231249688a3f10fa27ac1128abb197e036c25485c6829f203420f814d1a9a0e7c163900d0b26212402b854d21f103de054807710ba00640a781c901ee00945ed8b590ece05f660f8bdb1892370c2439323187901de05486d50da205f427a8d990b22)) (q (ReplayFast.packedGroup 6 0x136c00d86f684b707ac67342598ba6039c225424b83ea22641258907188d092e0fa80bf01fa06145d888510e862e5c4298c2f1132092c02e8c46849731341d88bf311ae308c3358e5b147e264c1b98b3d148a24ac5e489130666376c2b28d2f145202b40d08d590246039c12141f586fa0de41ba81f506d60de4125818517920dd45bd8b9717e60df459e8bb1075236d443c8c05132e24a405f80b90d7a415c5ef85f70b5a214c03b424b86ea2dec5f9836b172e0df459e80b906f22f241988c150496308c4288c4d077219946da93311bb6265c513892910a616bc6ec847700ee12dc4b5424b97e62dec5e48b3d1c56082e4288c4c83eb214495d41e9868e0ee433289e2821300646ea407797e64cac6174023846e2fba00cc01900461b0403b80bf11ee447458980a91142096c00c80230d8201dc05f8b13199637b203bc02500ee008c360810903ea23320d7c33d167105f63e98acf108d042603b8109004a3cfc6214109804a042401186c11c7e01dc0be84f51de905f601281091c7e01dc0be887c83172c8c1b98b60829f1074468414987523f5449c410980461b0403b80a919ee03ce9128ef48153206c46640779992008e00c802311ae02a403b80bf0466203c46681e9094d01de054802311ae01dc40b92b701e501de054802311ae01dc4408109052901de054802311d61b5436b8077125e1f3c21b87ff0c8e1eba079c02311ae062c054c02311ae006405486d1119a234416c84f50896472c79f80d3081a17b2054c02311ae006405480f3017e22840a4820b0dae223c58990108293235c71292131036404459f8ca681e702a401188d71102495c43e817d02f63cfc079410980461b5436b85788153008c46b8019029205f405480bf1142254410540a98046235c0a4817d035e39ac20986d501524bac7da91d68153008c0a481af1cd61b5446b8413119e02a4410814f021106be01188d702fa17b479f817b00ed05f636b8e9882f7203496b414990a221f2084c019270502a636b86d51ce629dc005800d002e201457f40779c7e48b484840238046214c0118077003202fc0a4880f119a23e41a18b130212034c054817b217e40f40d786530ba605f4449874c835f006401180a900ee02fc0a48109162605ec6f6417d89424e4467087b082f7125c2938f0d09121f5a0a4c02310a6006401180bf00ee05ec0a484f502fa06bc00c8023017e01dc0bd814902fa201408487ef172213d4468888f01a62eac5e1828f07e204ac2d1865919b2174428280db01ce224c284874f1336081c18e833d166d05260118019017e05ec03b814911a2109446688051bd9052612588c70292042401188f502f6006406980bf00ee3c1c7a48259010a0c046aa915d21b10c063bc84b10e86473a125c02311ea05ec03b88d5043310946f641498496231c01188f502f6223c04281090032034c05f80a900ee3c1c12c82190cb6194c81a814905db11cc26042198032042403b8f070fde3e6c011817b111e021406980bf01520bb40a490d90cb2194c282851d0a121a944ab8175033e036c0728857261905263f38193029204fc689842b07ca01f423a8cf300d2086417ec77b0e850bb6011817b0032042406980bf00ee1d242d1908b03260cb41b68ca0851f2f0c6b582fc84b326ec011424b804605ec03b817d91aa10940428019017e31bc651417b8032008c06980bf015205ec12588f9118e05f42db8afe8497008c00c80bf015201dc69a820b82a643aa0bec17b0046006405f80a9118e05f43bc8b0a82fb006401180bf0152042403b8f0705da23d47a480d302f623e421388c707de05f4708824b041615f404085190c961a940bc885701560384662420b80164364105902284971f9c00c80d30ca6193c10580810a32050c034824b10ae0f9410c424b8032034c05f877b08690866180828e8417002c679852c82fb006401180d3021223d45d580bf015201dc78382ed1ad605ec47c8427118e0fbc26085a30ae2471c42b817d02560424011801901a602fc03b921d009648a407e82bb04b105f61b6836b089105ee0118019017e02a403b88d111aa23d41c041098032008c05f807711da349c468880f02f613d400c8023017e01dc47688d1021205ee00c8023017e01dc4768d3519de02a48754109884a33bc6f64023870601dc0bd81090152009401182191c7e05f466c81990415086600c88150a4e343463e85b902861a9424487ae82fb00940be80a91c7e0e0c084842504173b4c0fac7ff188505f605480251c7e05f40848c1f00322fbc0bd8c490cd6008c5d6838300ee2e4c41c936b0ffe28545e284d1249a34442618a450ab624ac7db8b3883df02e46f3417d8212009460f801917de05ec624866b00462eb41c180770686203c94a84bf096e0fbc9888bdb178a24542f78d11075628fc51c89df13460e3413387b10f9a387c6154109804a307c00c8bef02f631243358023175a0e0c054807702fa472c76983ef041633648e48523043207bc621936b178a164468883ab021203a41908325148a288459c84f9125606ac6e6843f06a20b745ac81f504b908660be83830046082c8e4851900ee021401283ad0c61082e1c18077004605f48e58ed3004a30f460f801917de05ec624866b015212cc2b884bf18864a7c5ed8659186a4dac2ed91db217e12e4615417d804a) (ReplayFast.packedGroup 6 0x28d44674a859016489a2fac2f10be929de6b7930514ed29e665c8b9a8c6318c459445bd8b7a1d2a482c905116929de365800c94db390c7228a659d2e0032531cb691eea1ac400c8b7a949f06741904a3785560bea50ec2fb10911f2e50e87ca903f137440f4a2b8d9628aa51ac57b064128ae366800c935325b44d44a298aee28860cd800c900719541b58a868cab08743bb8654853b0da414e48019002200c0064a13831e0634197491b8cca303a23fc91b08fe24da504cc0711b630523dac7b10aea1ed2500c8111e2915363d887b70a9a14aa4f7c8cd119e3a940ce800c93d70ee487249e386c634fa4eec419230d10b604280870859275e2e2888493a72f6474f8c28938b34dc4de89c38842107c00649bd9a6e234490986db001926ee6d68d8c933742c45ba444b9dc2112a3b4d13122090eee9ab87cd1b4e10bc3d787b1001a1da49c58c93077605e487e496f921a4b2a409c417082a0032222c445227508860068221242a204c16d4939897a24ce2e886c5125f17542f585d08e2b063438a45838b0649da450c0d50bb622842f085d10baa066c41c877511d51dbe3b788ea92470acc0ff48eb84f20f4246fc871165522862f084b701ab035459c8bef0bee2f6a3d5c54d23521eaa44acc2f182e1ab46044893a1721994701488f88160032443c5d90ba612dc3194081833a3a4a03fc77705f2097203ec07d010201fc00647ab8f561d2a435c077139121a63fe80650fa221242a38a6890831f442ca8844907f48342058460907708743bb9072906707ac19a8e3719b64542416c37b1053185444c48218c2a03a42ea8fb30ba51fce2d0889b184617e41d889c913ca277c4cc8a3f1cb622ac46b8c9b1a96271c60283b10606045459e9245259a0bf45cb41158ee61ee49bb88531e7a1ff47e487af108a11cc08a47ed97de199460847eb9012201c00647e78e321c5c2cb862e8fb72a142ec47d9896a3d323ebcb2b16962f345f0802917f11e663bb82268f2b303c5ff8b75166e307462285e90d5206ac32f8e508ecb23fc71247638db21b6c25b80a500191cc61af8fa28e2320147fe46fd91f61b1c46946e1979200645dc46dd937e28e236bc0451f5e03a471781911ccd1b5607f8037043a317c654819906551b4636d86d900191b064388bb686ef0ddc68b46b3801a1b2c71e437186e21a7648588988d0f36d41b98b7e8cf717dc2438dae8c9b1094006464986060ea4184864926ca4342325cbb9169a3db46044649a6f62f9a323c731119e15ec4684631890e2c9a045c0450115187647c8e331c8614e677e800a81e71b1c07940398a7216a2019c407065d005e0d382be801f19747e1400d9f9e002e006800b001e005c0198e0b0072054c575422d8f1633c201cccc70067003c006800b00660d9c9d240338016003400780330072481444a800b001a003c0198fad0073181c5324033801a003c0058a370c8e31041b58fb515ae330480b8631189e02e401c80330c92481411680bf0c3a187c30886df0ba11876006800f001628dc80a8fb515ae330480b861d26d2334c42992e6845b405480b8c4f001a003c0058a370172187401c8ad7045a32f44e98cd326d11926006800f001628dc32388710485187e310861e8c8f3ed456b8cc1202e28d43188c4f068e1874007800d0016006447a921f15f643fc4e14631801e003400586308c3b3f3c42a861c8c630db49d2461d9f9e176c006800f001600e40198a370c3a48142ee85df21224da400b861f8f12428a30ec00f0bb6002c0068a648c0b182c68f45f997e619ac6264579a6f215e412a40e381ce038c25180348be3129c166880926dd17ae2e7819b07a1173630884b70ef2174413c83d1033617522e0c0b70b5516fe4378c0a8b7b47043a741c39fd63ff407390ce806f317c25e821d0ee2087c07f9199006e10ac8ca8d5c82eb1c4c38d8175038516ee28787f30f4516e648586211d9916de00c8b871772303c60687ff228116d657c80191631164635886a9172e00645c34589a0be284a2bcc59900ce0bea250c1ab094115967e28a008ab711bc8784553970e21e45fa453f90e62e1a299cbe5018e0e6c2d4452390e62e22274c4c1022a021c274451d8ece121c96743f99fe629e41fc4509973223745d744f9971e2e5227bcf3d189913d66048c130f763032279cbdd090e30b2274c80704a9136e5958bf71c722eda268cbc70cca2ed225ccc0311ba2eda253c2cd1b0d12864ee86f0845b16cc403822c892f1b2430685d2892b42e4245c973020912264388bf6890b21e45fb444ba13639841cf444987523f6c2b2443796422dfc6db8b7c84172a1c4ef8bf3099201dc2258437184616a4335820a886f311c2648077185e0c0c2248437179230e4387877326162b1a225cc4717e617dc59e85ef1846132403b8c2f089210dc5e48c390ee64c2a224c4490772082a224c4c917e630bc2198a0b089249745ae81eb1afe32e2224c99326f910de5f989df14161d6465c81eb16ba497459e80b90bee16b221acf6117dd0eb67cf8c13184219745f8439ba79a2f442fb8b2e872f3ebc19583290d921b1456d43838bb6189c30f8bd91d062fb21c0c2510a590d0e0cd8320867b34f462f841119510c8636e80190dc10c7625a858909f90c0618180fc852b21d461c428f85f60b1c165839c8037278466e89cd13fe)))) (q (q (ReplayFast.packedGroup 6 0x35ac5ba8c2912ba2f0c63b8a3f141637b41b682fd11322d5c3aa912492bb18941bd930b03821de43bd8e25260a012c53b90c887070af400c8c0f183a197c4ae8bc306f621544298bed18522714209823318762a2c51f89df070627444e9495d983a25744e24adf8c4e27463bc889892bb0064607865f10aa2fb44ae862710a6274c42b89df13a22dd24aec2bd10aa2fb41b68019181e197c42b885311322dd43bc8e771a82274a15ec019181e1db446b88f911da23dc5e18c45183a197c4ae89c506da16c420e82bd10a61d1410e83290eaa30a446a8b5710ae0d0c5ba85731cee385408649c58eda37b215ec5b1083a089419480e520b63ed415e874a92bb257400c8c0f11da311447c8bc311ee307432f88d71756271473b8a3f13261db47b68b5705fa37b24e2c85716e91db646c8b9111c200646078adf0eda1dec6148b5710a231144e288d711f223dc5e18c1d0676197c42b8b7515ff07ac16249c590a2311456f877b16ae1db4614875511c223645c88857252a2dd461d833503d644945088999197627145d54adf90a217344708bd90c2a311456f889910a64a5442a882d06fa30a46bd8c3b1ad62adc5f69027264a307256fc85716ea31142e688e10032303c46b88f911ee2f0c60e865f1cee28fc4ef885310aa274c5f6495d90a630a2497cd4906110b161628e7691c300946218829988e21bc438887318662ffc5c8882911b30db430a8faf18c223640d8cd1b0361236630a8c61097e3ebc0ce8ce8906b059c208874f11d60c9490d4829804a310c42b8829004a310c62380e116ea36545f68873172221bc61982fd104920a60128853188506c60d885cf085518060ce84d481c303843008c4681c3009462180e114f9208e32f870d87723a9c6a18aa281c303840128c430ef20bf40848dec81c3009462187790032303c5ab885110a6215407e8109188a30a45f68bff1bda199457180e1166e368c671909c81c31de41b6832901c2039482d8c888c030094621886f10e230cc2e68bfe84c3311c130895c8b47076c83f459190a2311221bc019188d0d863f587508407430c101806726a50a366518b2116be0d1c5bf428b971216445c2418590aa03e605f877b051a03e469e8019030a02fc3bd805906fa098c1b0800d086e0a2c00c8d591d7d10de3bd837d0c4a4d2c35f82511046193c8e38c5b0e1a048a1b0c019086e0162146c059017e006414687eb06c210de75f83f98c2a039c87b436186fa039490e428d817e0bf4131805906fa02fc3bd8019030a0a2c31280191d7e1af449c8d290d3e3552145c01910a2244c4148ebe84c7016405f877b0032344c30a824b00ba098617e8f3a82132b7c6994059817e1dec428801910ae042402c837912120be4697816904ae16e476193430ca6193c7688d7508c60654006425780ba1c3c3154169817e34bc17e82f912120de402e877b0c1a18446ac9343009200349bc822d0da61d248ac865280b3042405f8d13051a05a482080590da61faa0b4c0bf10ae344c17e81090ef6098c177816904c60124130825702120bbc00c818505ea0a2c14681d884c701241468857017e344c17e81090ef6098c1fc801506c2128c3698019030a22446aa85d287f302fc1fc860d0d7a34a4300869f19990fe61988019030a0fe44288aff25750a3605f88571a260bf4084877b042e086c0b44261817e215c68982fd02121dec177828d04c2085c0b4c0bf0032061442881691ab206c403e800d19f224bc3a588e101b6471c2ed860d0fde14144578d6d266a4b4451f8a4112b2286465788d8851b042417a8019030a02fc42b8d1305fa1dec4288203048a0d84659919d094620d4369889901fa18342d188af25764cd4968812b148a0a344958873086d042605f82fd021105a60088169001a48dc13c8d1682d31b4c0b44d1784a24f120b4c013010a05a2689c019017e343617e8ebe83bf119422e818f03bd31c64398c71171533fe25e874a8153234469a80a919e71084006422b85aa08aa678c6c71199339e7cf91311ced33665a78029182d332e5ce8b2317362d0c0148ba499931b7431f4cc7a79a3eec2d48631166133160c791d4991707343338c8b12ad330636c9162997b2ed45dd8fbb164932d609e83a480f32cb46058be3179e2dac5c38079169932a632e89d29947467c99c8b6299432e845ce8b2321622d8207bcbc7176a2eec45780f69927143c9044c858466203c742819d0642191c6c085771c2119ee33d8b1c98f73dc431e4bd5984a31ec5ea4c8386520c9c7938011045131f63498a5496cb16842438631179e42c45b2432d85e233fa087c10f06591b063608bc898f72dc45a98029166531ce43a8c0a98e32d7c5a08b83164200a45c04c5f98be2e1a637cb8718cb21dc6054c5f98122f3c5a68b6b165a20cc5f14c4f96ce2ed45f28b49173a2ca47b68d2b1b6d1f5e43887d716d131060f5800e95f7442457d817b0c9930861b68ebe971f2c945b1802917692d565dc83f7174102ae055807c95ff21cc5bf8b8916fa238c7ee4afb808628ac893418b96fa062c5ce4aef919e067446640eb964a2d140148bb2806b03ac01a4aeb85ae0b244234adf8c221de425b904115af15ec4974ad391f21eb2567c8d1082e003255dc1c1121a11924fac08313e92ace0bd8a7688af212422b8844953f2d543dd8b50952f) (q (ReplayFast.packedGroup 6 0x2cee207841100190d4e1a98b5b16762f1a1a9ca9f16e62ef41a9834523e92dce54f87bb17822cee1a98345173d0d5e59d8b3506ae2a7a5b7cb7316dd2cee5ad8b3b06af0d2c1ab8b9f81fa370a59acb350f762cc25cec90d07aa117c22e81bf05ee01a25cdca2b11a50fae47e8805108a15b41f54b998ee62df60128dc296c31dd42c688448f5b23f440287ac879b0f341ad84071a7e31e45a1cb43032600425a1d2bf03260542456c603097e174229ec6ef0de214f44564b239c020c9a0e3c18b038d2b5e47e87ff119e23343d7857310252a763fe8a71a0e605f4670469d8eee0be48578849121a459a2e2c1c1121a0dda2d1cd33096e2b5c63a45098b2e243425387eb16150cce05c8ce684370d9c34e418b80822eaa0afc573149d0106429804110ae2d82020c18b174e1dcc0af8b23043632245d28b9910a22ebc42a8b9d17422b9454e83b9066601cc73b8a71125e2d0c51f804124ba277c5d1809b19c604245cf421b974e2df446c8d1282bf062c5cc815f10a22ebc5d387731742346c42b890716c2226410d8b7d0b8a0dac5d89055218e343a10dc855173a062c5cc885716c202e44288baf17423224538418b82be2e9c3b98855173a2e8442b890900ba2d8444c8853168641541bd8367174a2c8c5be8ac31066265c5cd89290b9a42745cf415f82be18440c5415f82be18540c5cb9f10f214220afc851175e21545ce8ba1174e2c8c024815f10ae18345b08b9f213a27944cc885319961c3c5cc92ad13d6168c0c5415f80922c8c5cd8851175e2e9c42a8ba30c56346c5cc885716c22ea446d8bb102be214c665415f845a086c0af8b129753346c5cc8d29147e21545ce8ba70ee6215c5b080b912122e8c4288baf24d21ee468f89e1191e214c5d291d117521ff485791511685347e42a8b9d1742347a694c855173a215c5b080b91742277c68fcfe110a62e9268dcba310a22ebc42a8b9d10ae38ac5b04cb3833203d25d0cba11965345e0e981fc974316845d086e510a24af267cce53142125ce2d6897302012e865d38ba10ee62eaa5d0cba3174e33e45cf860d156e214449c8bb1175e19945d086bd1a521a7c79a8ba701de03c42518baa99f333e43328ba1003221c45d84d138a122e7a1c1c615070534163598816974f2e9c53e909699f321445d74ce3973600945d6871f19f2338c5d04cf9803206145d8883b1e69338e51f8025175a277c32f8e9f196721545ce4ca783820d942314ca18bbe36aa583c21d065d29e61b1845c8b8b2c1c5be817b145623442e288cc8a132c1c5be850911ee2eac9c28a2b11a2329c2e2c425101646e2284c50917562df442a8b9d10a22ebc3328ba1017e0bf432d8b07120e1dcc2e2836d0c4a22622e2c773120e03f442a8853008e332c30f86210b2e427c25a8713094e06448dc45099762171442a8b9d10a22ebc07e885310ae2c1c5be8509164642744ef8a3f1a1e2eac5cc836708fa095c665450990a22ebc5d88855173a214c5d280fd10ae2c1c5be836d0c4a32845cc85091cee28fc5058bab120e497444c90550eaa1e2453c4ca197564c2c3aa8ba526ee49745cd9055090e498a583cb7d196600945d6889b10aa4af45ce8853174a03f45d18ca1173e2c1c5d886df10de2c8c5d387fb05fa27945a189991b4532864298ba501fa21c443a8bb1174e006457182fd17422d0c4118b9911f24c541b388cf22b6416c1944b07803203f442a8857160e104c6fb8b990db23a9c51f89df20063282583cb0719c60ca4448888b0ba61b6c8eb4ce381e246e49c28baa8dbf21541b688d90c2a03a47d180bf0baa3ebc2bb819d0dbd33363b8833d1b8932ce5d78851038d28860bd914106c6104c6b7880b14420ca2651c48721591b5e1b486130dad0c36059830c991728ac4684c8986362e646448bb110a22ebc4748ba3156e3af2644c4330a1221448d7447f8e521c9c0f2847e9357083c4d5904298c3183c7d748ed91da233a245c48b0b551e168748784870723641c14c5b816e322a324c4330c9113863fe84e088930ccc224455b802a156a533c19714cd30ee4288d6093d70d1c4f5424b8032092a57fc80f161510c60a3843089ff006427f414d8032271a064c80f0f5d01f6064807c8283050403e413b827601f20a3c14700f903be077807c8183030403e40c5818a01f2061c0c300f9035e0a6807c813b027403e40138026035a0a8c01302a10046008815081eb004407a4a8b96522cb48948b3a89a313445dc45d78966184c2eb4a778cba4d6252fc0b90ed1274e1a383b493a30e5c59b439ba79a0e6c5f24795872e1e52005c6d12736002a40ac8f91c6623344688815082e002a3cad0110f2a2f0a359ce45084a1aca4e2c60d1109205e47b88d1119e205c515495d97e22f8c5ce8b29176a28f45f2491b92362fb22fcc5f918451fee3358fba8edb00643e688e08287050c03e45918c16356a119c5c50dca1aa41198a5e872f043453e88e0870703a41b6804b21c2215c682433b81d20dec1cb42bd81d20e5a119c019181d01ce19d8afe80e301c403987fa821b23842c8876d1bda0e0c00c8c0f11360af442a885317da19941198d6b021a104c1b68ead0652416c467410d86da214c6148bc3204e189444c80fd05fa1d541dc8b57021a22aa119c233268e104c808438391360af43b683830c4a4d1c42b88531876) (ReplayFast.packedGroup 6 0x2e6a0f4c8f703d22df45248c3283d32df45cc85db0c1a186431286210b3e062c00c8c0b03d2215c5b841e996662fa44288c37060644bc0f4834b177e2d4c4298256973323dc68441e9986e2fa40f48b3296fb21d42cf4b35859a1994869459f902e183430c862100321b945e68bf517c22a7c5fd8b350cca214c2cf4b6f91ee40bc6454b358c1a21446014a9f91ee29269098c8a93d302a40c5860d0c322f8400c8bf50c422f342ed86e50cca214c1668d8d090e16a44ef8a3f11560ec44ddc85716d1167e2ed82cd137502a647b80a90b3e28aa496c77b1a79225645b88e08fe3202c3bfccf311a10fa636283e88ea31b246f04747a202229a005c8f5205e330400546cd80ca16542aa8a48859b226c0128dc300820b3464445398b721c3a166c86f059913fe48682f909f3165c8a642cd80821fc202cd371198214e2020c89b00b213e47998041100a344a020c89b00b213e46898f33113600946e187730f7223d442282cd0efe010447a80a90ada27ba166cf33113600946e187730f7223d442382cd06a513de47d8ea506a728ac46642cb8d9a2f5a02cc89b00b20d4c165892c87d715dc2b8864e85973ccc3dc815309ed016627f80590ea203c4197821d0e8e0ca404184bf07d60b2c2648f3309ee0d9c24b888b0af11d4602c84ff1e66226c53f832f17322ea202cc05909fe059c44d84bf0ea20034212841b07d60b2c2648f33112a08744f4877f0af2010448849e981e231d244ac3eb0e991d461f582250e9a0166799889b1731010642b804100b22dba2fdc6c50d920032180ce1119fe03bc18044ff9e660fac44d8025226a370a273c777043a1d421f5c89b16fa3ccc3f583eb06a603c446c8857166a2dbc24b877f00b2062c20d8329065e0d9c3a492ed0baa38ac3038ba487d7226c1f58f3286031d4411287da85973ccc16588070fb22e7a165cb9f06020d4c799877511360b2c25884e685972e7c165889b1e6613fc5be890706da2b7a27fc4ff1e661dd43bf84f710ae0db45b7832900b2135420d818a89ef226c5be42cb973e226c59a82cb16fa0c041a9877f10ae2dbc42a805903163ccc44d8ba50cd61fec4ef8a3f10e23a9c27b87ad25d90b2e16580471e661ee444d8597112a00946e18d5f0c42241c42a800d216606442fd84a4912b3ccc165804711362df42cb8621120e21545d544ff8602226c1658f330eea1ee427f84a9096a12c444a92ed153e2cd40238af7004a370c42b8b6f13d2357c3108597120e21545148baba166362438949e981b60d4c44d877f068617a486c84f50d52197c4f485c6953f03942519080912b13fc25a830106a6226c79987750f722cec54f8c790336225254fc3531e66226c1a18895879e24b227fc30106a6226c799877509cf1d2c1f5c80512590c067998775096e383c18080f117810c0644d84b70baa18445be42cb91361ee479980a506d62df2052c21d23e21dd4760921d033200343f582cb16060294273884883bb1b4c367800c8293211c787882680b321545d28f3302921dcc3c48b9f113601641808a9f076238d4665414982924bb444d80590602077459a83eb003213d46958d1b173d0fae02c814925da077459a889b06020ec427b88db10aa2e9433581ee83bb3ccc484889b105a0d4c4968f33121220b41a987b91a520fac5d588052441052644d805906022a7c1d886e51e6623a427f84f50cbe335c4978a3f1472007c14f81eb03ba264c4df8c2715722c043e08ccb10aa2e940a485110c7a1a9c589889489ff226c00c84f710e221cc1a984f910aa13fa3f8cc250f7630c227fc4330dca2e9427f8e2b11b22cd202cc89b0fe213dc438835300b24bb4671818509e9016644d87f109ee21c41a988db1e661e2c3dc82f912120174416884f10aa176c2bf8ba500b219ac27a86ad208d1fc679988f50f161ee468f92ed0fe242ba68fc89b003213d4671835310f213e417e8a7c99c7338c68f83471669347e6968b9f19c62cd468dc5fd225e347a671cf331136185467193811a3613e2696cf330f16197c1d886111a564bb44748de710aa2e9405c8b351dc6338c2d1934e9a573ccc9bb8855166a2e942f9912e9a5349043dd88751861347e42a8ba482a71dcc47a8951100a2c4c6848845084a15b40a94d1b91ea344e43984f699c749749c088f50dbd332e612889b10de322653e84f698f324343f59193175531d644d849716f92f5e20b83ce97831fac67f80ee975f243436286c917571fac00682f1108d2ea625e84bf01e2128c0774ba786d2355a475c5d50ba2039c47545518aa21662071c4bd097e038a3bfc77f182d2dce3e187bb13e124b643884f68eff1eec60d430186022df21abc6231a590d4e5fe87bb17f10c061808b73153e0d4c1ab8d6b0f722dbc19a834d09f2370c484877f0ee63ab43f5884522c21d2c2b5800c8eff2dcc1ab83531ad62a7c5b7834d1b86242419a84f910aa2e949bb8b9f00962e843bf80bf09ea19945d38bf90bbe24b25d3c7bb03d6121c9318bfc974b2fac3dd8be6973f2f5c3dd8bd2925b2e7c4f08c8f125a39f25cfc5a9090e39f25b9c35306ae35ac6168b5b16e62de49298335069a13e46e193771212012c5ee88550ece2fc42798cb9141e24a45cf8ba19c623fd446c8a7d10412e7e5f883311806177c2d485ad015a44ac1d68871003231325b9c85716f9))) (q (q (ReplayFast.packedGroup 6 0x21bc5f48c0b177e44a461988db1832271c6ec860d06ce0cec02e847d17a91f265048e5a8c97269468188dd194a0fdc3dc904304ce22543e4871f059a192c4e288552461192e21989911a060ec42d0899d1b6a44a432589c5017d192e4c88d030762226c3258c0724ba2a2a3e4cd031a1e26941fb8d5302b632942a188dd076611244c88b5d19a224f450d87c90f36214c1664b5d912a41a421989911a060ec44ce8b5d1752214c9bd4ba9a4ba2e964298c1696bb0d144298b5088931124578802510aa2c423fdcb1901462bf239ac777215d112622485b5804a2c42224cd030e6a396c66e8303089216d457e87fb11d207a456a8ae926ee2bb474f8b9e8b6b01bc036806b00a2013402780a3163216d44378dbe8b6b340c39a80a316322c346878ae913220ec43b9930b15aa41245ae44499a061cd472d85a1132218d405f85b51a1e236c5748afd161a11243b980b926162b5239ac5a1132219ac3328afd15f2009458880bf089202b405c8ad50e6a2e7e4298b008e6b18944c8810d15b22aac7b68331066a2ba4570912b0e6a086a086d25d021911262d080bf00de01b40358051011e013402783b106160c3c5cf8ad510a627c40f58ad90ef60bf49a5930b15c2235c2248ae8973f168405f834b16bb29ec56c82fd15c11fce00c8ab0841309bc104443780ce018c35141ff863221840ff41698032311c00c8437172e096c5ae865b10a21e2c626885517e6215c069824b16f62ec40b486250c4e185443580770fe6277c457932c82d300645bd8851189a034c5d883b104b61e2c1258bf3167a02e419b8559266205a430688ae886f006412d843710062e6642a80be96fb0da457b4b5d8032214c5434b09a6ae369c006840b1d922c2253bc6af14ed25ae074832f044a25ac0064ac7a5ba4b0c194496b8c1e1d42498c7c521ce47ba1b8c62106e10b160f48c1c84b7214c12d42bd83d60d14162425b96ba30bc42b8b7b057a308c12d8bc910a2313442a85f90e19096e12d896b16ba30bc42b8b7b03d60af46118b3d0696214442a8c4d12622fca4b5d377188d20fe42888ae8f0b2f7c429820a84b7096c42a8bf284b7214c12d476190ae2dea12dcb5d1afe168415e88510bf201dc6178c2317be17bc42b825b16f515660c583b11bcd0af642a8b5d188e241c41f82bd01fa214c617877311320cc42ac885717e621446268bdf158e4c2c86f8bc8857b2fcc4288c4d0ab230e405f8c150cca215c15e876110a630ba3b0cbdf16ba1d843c28bf2857b215c41f855910a62b1c6ec836d057920fe2ac862510ae214c56346cd81ce125a30fc1b9107d15667c2861f187218842ac821b1e5d187e62385098ef2188408c859726ee214c3ea80470a1212c4281928d1511156e1ce841b083200322acc11901c1129631085030a0211bc5be41198f12241c2cb85590232019c2ab93d08233156442a86cd0c421e2448388990b2e156c84f8713023206dc0de8f630c3e00342378d5f0fbe12922adc5590c421e2448388990d9a0db40518853251a156c6ec455990aa1b343108789120e22642cb885112d642cc08c871d0e3615dc42985591732129c12a800d0ffa1b0c3518063216a4f425ccc789120e188444c86cd06da028c6ec455980ce15649e846cd8b2e241c3c48621008e187c281846f0d9a2df6429885509492dc631385a30dbe3762571c5f715c523b6693860111d92dbe47c8b53919e44e44664b3f8aee349a58fc74b097e174c46a819909a9025680889df01292b8e05c8dc8956f1a9c3794a9f91f244b2519c397104928c64df863e93d32cec96e800c929f18343038f9f10ae184430a8a3301a6062c7b28a3113d22f945978b4f16da214c1a583b11c6a253a518c89b146217e2519cf9f02d6226c2fc82fd146321cc76f41dd8ef607dc3fe8d5903ba285400649e98c1a181c7cf816b0c22185417e8857113617e47b288530cd62d245b3889b075a034c0c583b111b605ac4a78bed21a21d9c62787730b1224243dc8ba513af2a744e2c7fd0f61266e362800c8dc309cc8e146c18d521ac437042739136289c0519026800302f400082728b3f0c0c45b86c110e62dfc17e8b4511b2173442a859e92a3215406948f788b644fc424476f9fd6184c073876f0ba1205e0128b7685b328ac3bf41e9981e266c4e840e191c2028e07081e9014623dc53e88051036206454f8a2b001a08660428cc481c307a410c8a2b101a038210cc1e9102e0b6455b8a7d100a206410c800c902f23dc46846cb85b249420f4c1e914f918e692e8396883f233c466841f145518de46692d71455167e5c78bb283d307a447b88cf119a28ac89c89510ee62e420f4c8f703d221e455b88cd167e2ffa0f4c8f7119d028e05181e911ee167c2118425145634d4006459f83d21834428859f10f2028c9a3860d13d2300a2cfcae3170902a659088791655028e306888511ee176c306861903d20fbc054818b0b3e18845e6801917ea2f843128b2b08262edc6828bfd10ae2ab45358af516d202e41d48db5131e265c4d189bf1252435c1c685ab0b5a18dc31c826b04de028a2cfc1e9138a108c212800d145623dc8b18a30815307a4210841f001a23dc51588cd101602a43068a3283d3183431288f7102e167c0f480a9119e2dbc468930714561b2c16989d7247e475a1a0c78f163e0d045af4257a2c2) (ReplayFast.packedGroup 6 0x5a41d8899106120c3c0568001004a30ac44d8c9b09ae02f45ac834b167213967de8eb88247047c0918623009502960e080a5157502f60b4810d0762264418483530002226c64d84d711ae0cc4181838905f202f462e84d1010a163c42687eb1a41134617c8b3b08c607240dc84ff001a012458140bd821a05a400084d706a60be4117831b07622644184830f004a10cc44d8c9b11ae0cc44d28d2501f613440e08abb06b20fbc59d899f1aa602944a5815701421d543c680bd19722f6a052c58f1e1e21347888057105500060128169021a312c6d8810d076226441878001014a139459c80b9082b217c5f740a582d204346258ac90892340c1d888a7041e150c4c8830f003a000438f8165082a321c49a87b906a60c2419889a507ee0d148218d5310de2d6413780a1186a2b9c3c18917014a1b542338f9489cb05a408683b1132200041a9830906622f1475c8d210ed6356459d8fa2882b009420a44d185f22434653441593220ec44d28d0307660fbc184833102d2043462583ff1726105459c8fa31d7110561a98d03041e04343e18c3d134a0ecc0b48c4b07fe2e4c4c883b106120d2c1f5cb59107634821b9c0ef01550006681820f059a1e6c4c883b1061e229c0b2854306a600741848169021a11244d28d25004a3ae46e88d21185620ec889908d16b22f6c490893d06961d9c4a68987197200020b4c16906a7043441c41c988ba1a640e442e997ce1994604416982d204341748805101620340068cf713f610948ee434195922a0463642e982d223ec174427384e6233a174ccf10c6e043443e42cb859631e2139c41506a507a63ff87b082d304346bc8d030762043400c81e904e6197c45588e515022b2444d9257238a235c22489a502d230f43e083410aba0dcc1f790431aa609b4098813305d10dce405862886834c444688d09119e20348ec8cf682d3340c1d8810d003207a4139865f11561ee4472889b24ae471446b8168858b217c6154273982223946034243804a30420b4c7ff119e26943ff810d262233040b441e98032043468183b1114e00947b3416984e62332086c85501ef05a407b8d03076204340f4825b182a2fcc89488d7188e07d63c581f5113107a6086816910a626944c88d0319ba0ec444d830301460eb44558e5b0f720b3446b81e9058a1ffc46783ef204a410a0f4c0a317da4d7c5f387ff00ba45045a48b83066a2aaa086c16910a603dc6818cdd0762226c12180a3075a22ac72d87b9059a235c0868bed26be28343ff861d24420c842b987ae821b337407b885302d2090c68183b11136028c1d688ab059a396c46b8991021a187430a8a6d0d0e4d82086c3b1089203dc4298cdd02d2090c44d80a3075a340c72d88ab0f720b3408688d70bb6269418185a9018e07a450687ff04e7233c1f7819d20860c8413385730f65043646b80a30bb6337431385ab01724d8459b8a8d16621ffc3c484f1153e42bc08642438bb630545f982730cca308c7dd85a9167a189c03b416990a603dc4c883b10032096c5cc877b10aa092c5f98c470032096c0c281f70ef605a440187fd1f922e5c1f5837304862cf481a8a150c4e14a448e427984f21802139c6190c1a18945f986650b350436181834116820cdc58e40f790aa340c086853301ee2e94131c66b11b6396a07bc10d01ee22dc68182731212340c45b810d04c609ce44d92c51a96396a131c3b1132209cc05f85331a06134438f810d01ee226c32588db0e5e2d3c02e837904c60be43fe8fc92686211c42683eb09ca3aa2397c71f1322337469283b1155607ac8248331165e22649bb85db17a2031c70f8767113a1cba325c3b111360e241078c3f0f72275a299c10d01ee09cc05f88b71a060ec444d838926a2083c3dc90690e3e30fc5f687fd12121dcc53887b0821b0434834810d01ee09cc05f899106061c7c5f68773261614e419dcb2917820d2c5a4410d81ee242c13980bf13220ec4086833b09a24c2c44c860d11be2644086890b0762134444c86210bb6214c66e8303017229ec82485330e861c3c5c845339be22d1a268c7730ef627448248b56867703dc13980bf132204344298f891216214c1d8930b11322cc43108a7b144641240248b8b03b641fc5a8410d87620cc41bc837b06162f0405c8853166103de13980bf0c9622dc4c88d0319ba0ec444d8303071203dc5da833b17861dcc48384d111320cc41858aab01722d140868b2489a31884306862517662edc6518b248677214c5de42738c9622dc681889b06060e2419d853309a22ee407b8bb51cb61b941398a8b0c96167a299c33b0c9622dc6818cdd0762226c4ce83ad0f9222ac72d88db26a228b43b98a8b0e3e010443988711f922e245fb84b7104214ca4cec33b13220ec44ce8ba917620cc41bc8bc110a6286a5e0c3b1061632ec1818aab1f7243425d8c33b1752242c1818853112a11f43b9870f11322eae30687d694372f9c50d8c2897534c2c5aec773072d26764c8899d1ef24c2a4cecbe307622cb453d9049170e0bf45a647c991360eb43e4433b86762672545c3b110a6305c5de8a1b9a0644a446b899119ba0c0c50d8b8b06ce11f45e9870f16a2012c8248b310c4a2e848378bf9015a177c85c4a1b86e62cc41bd937724ba012c5a8912b066a3b924cec86f10a6309219dc64b116e340c1d883030e3e)) (q (ReplayFast.packedGroup 6 0x21542e68ad515e20e6c05c866b020a388c451424b95ea2b741058afd0122013c037805100da01340358943039e07c4574823d0495096e43c8ae08417013c037805100da013403580911286073c0ad81f115d208bc1058b0c82b707c4574823d066a0d2c5708ad511b22bd41258afd02b64c2a125c2050bba19ac72690aa847b08bc46b8b0d0ee608f41988335069622645708ad50c4a466c57e88db163108f6586877311ae082c57e88db163208b64028b5284171dcc046808f2616142442a8ad515da2bc405c85f7020a255c66e844921722b940698af883e30ee41a281f103eb23a446e87fa83e3463c9ad41cf80de01b40358051009a214c5b94169804a05a2048c5b510ae02420b4c8571621024658681f503e205a411787fd039e08b40488b010f9a1ce442f917b1f92116c3d78c6303ae152440f91a9109223dc58482f7050d024611681cf15ba1ff40f88b1502d208bc839845b040e075c113820b047a2ba41dc8090847b07c458a816920e6081c105897d08922b9420381f9004a2c444a88367121234fc11ccf01168502464c089b90122023c1a2935b0872235c46e83ef119e2c62116c1cf03ea2b740b4822f00de01b40358051009a013c11c822d13e108e63fe87cd0e72217c7e48c63103e115c47b422d854e0e9c0b48091011e41cc1038ce104160e544c089b9045a2c644bb8d0915d2235c1a28440845b05a40f88b15074e41cc103820b12fa340c3fe80251622254457c822d11ae236c46e8afd15d22104906422da252081642a8af0839f1ff456e81f1162a05a4037806d00d60144026804f040627c4102822d039e082a116c3a70122023c4be8981089226e457287e913ee0fbc1e38ae9068a10e2102c04f00a201ac036806f009a05a410189f10ffa2b740f88b15040a081c105897d08922b941d18cb10f6229740a287aa841707ac048808d047208f41a2834d06961d9c5748b1115aa4ddc576420582d241ca0fac22f1526082c10282b303e9082e1178a93161a080e3e689c483eb271458641f190a216d20e7c20720e507263fe87cf0f621ebc423884502fa0b1c2b4854705f6003452a8069116a05bc6488a9c82d30094588815b8ee62c3209cc7250b5904562b186f0822706e4385880118fd02961b78aba811709f41d1407780ee21540458621022501de429825b022a215403b8bf3011621446268c4724ba215c0528803167a2dec387860d172e0cdc5e48c050772429a08ac85501160a54602860d0227311c052c08b04b6241c0fa408b988e0294611825b10a2017442a8bf302261d8442a80a504b61e2c42885f900ba2f246268c231d4e28fc045885304162dc45ef408b9486280c51f89df014a096c3c58855049630545f9805d107e21446268c23180a272485b84770afe022c429886a814b21540524113a0e203f2052c0a50c22271c12d82fd09d5029642981130c2a301412d80a506f2311c428890905f231342fc886b10ea277c61c8a3f022a02f4455811b1b3d044e02480a510a6096c62380bd86f2242417c878b045a215c13281d3040502963b0883f17921e1451f8851189a17e473b4001821a05a45438025022604346218d0302d2029426b820f0002226c6e88d210fd602f460f826317de07245ac80ff1076370a05ec113021a310c0b48d210fd6374475c80bd060229fc3a641138002340c0868169014a135c10783b1114e150c4d28bc507ee0a7c224801f1aa6056c4908963132205fc0898b39068e41f46da813917de18d44388f671802180c3a88dd082270004681810d02d2044c60f826317de21cc0e48b9316b23ae45d38d2082270214086816902263ae46e8896b1a41044e68183b1021a05a405284d7114e26945e283f71aa6056c000820f036e020c82181cf1886226c1c48eb108520664089871f03d60fac6e141138002340c107829f0762229c2a18449003e24f44b88169021a26440f8834506163ae469080ad0c1e181408940a5821a009462180a5000205a416281eb18563ae46e88d210ed620d47d242c58002043462181db02d20b12052c16911c20094681810d014a00040ed8169183e098c5f781c9058b2d6403fcdd11a420d8c10e807e839307ac16240a5800204344c883b1004a2ce405281eb2092105461540a5821a00940e480a511360c0c1c48b59064a24341b184d0864b04346d840a5814a072601280bd821a00040b480bd18ba2d6205ec1eb234230aa052c0250b1e243400081db021a264468183b111360c0c1c48b39014a2fbc05c904914f60c2c5ac8b9306620be4132825d109e012410e87b9039222ac19287ed0b224e0a052c10d1672163c042890d0002076c0b48991014a2e4c19b8353017a30ac5558b5905f221343f589fa86a71b1443640a583b602945ac81eb185602f43628eb8817b163c48683771e1e1ce417b849d237e25bc03440a585f20d8c132825d009208741f48cf6800305a408689910762226c181838906120c3c19883530002235c26b8c9b004a02f40528b39066e02e41a58b9317de2d6417c878309a23c3c788858f06ef1f843ef91bf12dd02960b4810d07622644184830f015a0004012889b1936135c0528b59066a13945c940a5913605a408680011936135c0e080bd076226441848353004a312c46b833105f21e0c1bb80a5167636c205ec169021a00946258db1021a) (ReplayFast.packedGroup 6 0x3f442a8aa912f628e44ed806b155a07dc55e802f0056214c55c82fd10a22a4456686970cd6026c39082e2842f0464562411f90aa01ac556811f156a081605181fc823f2aa44298ab9090e01ac55685df005a00c44288acd0136276c4f381058b8e21c4082811e83fb21c4568411f8fe62b42035c85703fa2a840358a9103ee2af42e68aa510a62ae43b3802f00562a5408f869680d707f40358a8d03ee2af42e68aa510a62ae4015802d10ae0bf454a8855051a2aa42fb8487017225ca0fec1f7157a1734035804910a607f442b806f158907f654881f7157a1734552885315721d9c0358a8d10ae2a541a581fc823f25f4692885522a22aa2035c1f7157a01ac2e68aa510a62ae446c861510ae2a6454a811f15220cd43b381fda0c207ac4be88551a4a32e4554411f8ef64d22035c851023e2ad403586070c2a2a345668aa9158a242442b8aa11c562a52035cacd03ee2af456288f515a201ac54882fd10e62a62035c853157207dc55e877300d61d9c2d18aa480d723d456889091542214c55c8857152a047c017802b0d2e01ac4be41f78e7604f44378a7d15a107d646788cd1aa21b420eec36508263e8a0e4c6d91e7105c63628c60827b0094564411f920e2b12082c6b90d5201dc0518ab481cf1dd425340d994c62db2049c28504fa051c09e851f00d1024604989030f9e02443fe87af01b222d42a580e71e1a294c33f859920d5039e3e787fd0f5e240c06c88b50a962144048869d16b21ec45ed80a910ba2ddc42d8bef23521d4c01481d7059e2ce41138ead1c7e14942b4908120d6488c67040d981221ff43e787af0d3a012c4288b590f622f6c054890310ba2ddc42d8bef079229541ed83dd19c2147c28d854710961d4c178844f08aa00a42608287001a2ce445880e7023d02a644d91f88127214404940918ffa0242049cd210f9e2b5a048c9030eea1f3c85781c8811b21446084051809e0bf475f8051009e1dec046882d011f2424130408d809e214c42b80510ef60424024826100df1c3c05e4051809e1dec0288fc911c1014602782fd1d7e014425e84bf00de013c470406f83ee003417e885510a2013c3bd87fd20e6085c88c849700de034c36981dd206210a43ee91e50d4901be4289119092e22bc3fe810910ae0a3442a80fd00ee0eb493a806f0ba62224046813b14d229748b4408da6f20b7405580d900ca05c42cc819f108a0fbc3dc887f147e29144ef892b22ee32f2037c85510ae03f44289139032e02ac056844b0ab1014617e804f03ee1dec1be80510e9a085c4708ebf19fe48dc30a83f901ce174c0cb81910156049c060824f14d221a48d4406b90aa03f4681810d1a1e062c4a88f9e80a31ff4470404f8ef6203c028804f01f6274447a8b5280a31dec40788d716a5013e3bd880f00a207dc496804f11061dec407892d03ee013c00c806b0aa501b642b8b6a80d701ac051877b101e2dbc49681f7009e01b41458b7f17122e1432f81ab0bd21bc44ff8d03138218f42828ecf0f720322036c77b101e07dc5b7804f0552028c3bd81f7009e1214051877b101e2dbc0fb804f0cbe21e4036806f09b61a9c5898bfe80df197c43c89ff1a0639dc4dd406d90aa227a035c77b101e24b40fb804f015101463a58b3f11d9013e40786d1252a222458f404d8ce63dda00dc01b15ea01ac036804f00de013402882d910ea36fa00dc025162204140468ad9004a2c4400d837515ba0df456a833104b62ba40fa83b9012226dc4c98db50409006e0128b1110aa0c0457e825b15d20b640128b1115e202fc57c808f15da006c5cf408f95e2009458882d9017e2be41808afd0cba096c57481f5011e024c42880fd162a0ee475381fd14862c645018ab721990c0618080251622241c586430184b62ba40128b1100d601b4027806f009a014416c808d15b23b5c429885515da27c457880bf15f2006c57e860d11321e2c586401b890e01ac036804f00de013402882d91b7e1d640fa808d012619742f7801b1d3d096e0128b11011a2b6412d860d0601096e0468ad9004a2c44586878b00ba2424416861110a6012405e41f5804a2c4408288d7004a2c440468ad903ea2ba4586832515fa236c58c805915ea288412d4325804a2c440468ad903ea2ba4586805d05b2028c98e42d985b20094588808d15b20bf44398ae08603017458642d996320094588808d15b21dec58682c591ea08b2159c4b70edd0a9e9a09352853f163c00642958d1a1912132c8fb09ee3a9440582d882830504034424b864e2df4197423d843a0a62105c6d1146907f604780930d5a197c82888a683e3027c00641cf8f06351a046c5b5020a02345864169817217dc6be409187724d6a046c06b00da013c037804d00a202446df822f011a023c0b48ae910a603f442b885513e22bc405f81eb0eb62be433281cf15da4ddc56a834b01723164245897d0bb626448a98ac306ce2b820e7c06b00da013c037804d00a202446df875b03d608bc2648487005232e474e804b15aa283c2f7837b12522bf42d780ad225505a607e81f500d601b4027806f009a01440488dbf045e0c0c1a283b926b626dc4bf885313e21d6c62c415ba63207f2048c5b5012204164288b14812302440b48add009e01bc028806d009a01ac4a1808d011e073c0f88ae9047a056c1058afd04962c343b98909105a))))) (q (q (q (ReplayFast.packedGroup 6 0x30242fe8c0b081a14244ca8bcf191e45420dac85510ae21ec0468c1300ee23745dc8c0f011e301c29c860d0bfa302c3b9821b036901e60478c0700ee00b45a6885318121774609846510ae2dac1478079177214fc46e8c0f120e046c52887b90816106c20c8801001a163c9b1825a88171774609807700f22ee446e8465005a2d344298c09011e301c42b8b6b181e241c08d8a510f720a3c29f840b088717cc2df440b855a436c1f6828782da277203ccc0f051e48340478c071216215c5b5846500ee102c03c844f050e21043b985be850f00b423e804b179e2d344298c0910020a1c42a8b2d00522f8a03cc7d10b2a046c485802d169a214c6048b6b03d631fc2f9884f10021e240dc8e5f08c60dec44b829500f1102e90687d10816102422188010bf10a3e14785e28bf331fc2c785950c3e0032147c08f180e303c08d8907005a2d344298c0910ae2dac23285dd182601dc11c8bb911ba29443dc828f08361064400800d0b1e10bc12d428f920e3b541ce839f04fa0a0c14785f304520cbc0c988011a2a00322f9c7730ffa211a11cc3671a7e101c11c81f88bc714fc03b446580da177442984f5181a304c0478c0700ee00b45a68c09181e046c8928c8f148211946528bb888cb214c60485dd182600b45a6808f180e303c08d91251422266403b85bf081b00b45a68853181207ac42a877317c64c2c596834b1c6d046e0168b4d10a630243b3875b179e1424605408f8236023a1bec8db0cdd046e03b811b0a7d06d6484802d10a617343b9882d18bd046e2d086e5005a2d344298c090a72177460983ad0dbe2cb42f980fd0dd6181c5e783670c22454c607402d90f6023408d8c0b10aa00b41d680a300ee0bf429f411b90aa00b41d680a30bf900b6016808f90aa2f8a016c06d10a630240478b2d005a3b8c5e784870bc6301c2f785dd18260df418185f900ee06d45dc8c0f0f164e0405e82f9023616a4231846513be10341d38699147e22ac3dc9352836b023c596802d036a18549c08c0e836b177460985e3180e23a42fc807710a630240478b2d005a3b8c5e784870bde2fd42d489df147e06d427a804f18e517e60478b2d005a303c9c086150bf100b60478b2d181e23d430c8c0b0c4e2f3c0168d0c8c4f17746098c0f12122ee447a807710ae2dac6878a3f13be178c60388531d3e302230ccc0f11ea17f643780768bc7023c596925d181d14e65fa833790e201da047c06d011e17dc2f185f3179e2fd460380a300ee21cc5c385fd2785023e18180fb10a621446098607066e0e9c1d8818b011e28fc29c85b90e1e303a29cc3790a7223e4206845f1da20e7a29cc3791826214c50488a30a661ee4607878b05f22424857845d08162002047c8511826181c1bc80b910a630244ef909d1fc22fd45e7808f1dad0cde4288c130c0e02e418188531812186419b8b870a7228fc4ef909d1fc22fd45e793c3011f23e404745398866214c29c8c088c3302e47f84539914e22ac3dd8c0f0b6e14e4504460781722ee44928a3f1a1e01dc0518ea7180d18065498d928bfb241c60745f990e22fd22f5c18b205e1fc446645e9883a233c2bd9385243e066c0cb8e5482bf233c0af87ae8bbb21ec04645c7810e020c19045b594aa24122cdcffd1bc6333c3ba88070bd516462fa800c84d709b4135848a846708cc60e457d8aa6231c464857c8b0b021c4058a1c8abf289c05190108a6b20443db423384662ffa220c1ab1e8a1bc429a855f0bfa0c042204563864602aa2a9c4230c9915366ac87eb22c2003229ed00d1fd914ce16688a28a3f31246f98c2a82b303a40ac91d889e723f473844f18f861f0417144eb983e30044d886a9003230421dbc3b719e913961b882e289b721445ee434186a60b8a00dc01b0681134600d8c86893b006c4b4402b8056006c29e448b803600ac649447f803600ac23f4485803600ac80344578056006c8654391803600ac1c840038056000a224c01b0cf11106015801b0b0903b6015801b01d910e6015801b229110a6015801b1efd0fe600d8eb687d7006c7e343e9803600ac7c343dd803619da1edc02b00363fea1cac01b00563e721bbc02b123d0dc6015891686df00ac00d8c6a86af00ac00d894486a7006c0158940869b00ac00d893a80eb00ac00d8074866b006c4904325803624f202ac01b00a90c0600d893685c7006c49a42d98056006c6d442a997761b045db428da4ba4ddc08c4287836e241c3128127113220bc0cd871a850b445414240419a4a340c142804111450a166168bf109e61caa130c80d0df9096e425809f05f5085e5ac8c2b189230f46e18c351bfe4d12102c32b19660c9a0fec7ff1c8a1acc5cd41f790a22e520ddc85d24ad04f63db85730a99047e20483a080d723f4660806a820b07041ab409b9fa21c6a035cd73001900c6756802f8fd606ea015c02b027900b63be84b70c2623aa015c02d006201ac556802b13ce00bc55a885515521774082402f80d60814556402b83ee2af408f8aa50ef201ac556802b005a25540178aa1013616e41b8862110aa4c2c5488a9504362aa4546878f0172178c080409b805e2a844ed81f7157a047c5528ab50136006442b88f915622a5442a8aa921622a341bd8ade813701ac0fe8aac805f01ac556802f10f22a62017c43303ee2af408f8aa5005e0bf410b402f956a) (q (ReplayFast.packedGroup 6 0x34c01680fd1052023402e807711b619ac43780c7026e38ac8588bbf13be242451f8e5d0471031e03b887101fa214c414808d00ba19ac17e81090dbe3dec5a5870d0b3e242406381858ece3a6a084c08d05fa01dc43885a104c6062c069802d01fa214c02e81091ef62cac5a5834b1881042641487730b42098c0c580fd10a6023402e807711b619ac2a6810901e2106c663832913be222c1b38a3f030a1ff4299426381fa214c414808d00ba01dc33585a104c628fc4ef8fbb10e204dc3b982bd198e042459542bd811a017433580fd00ee098c51f89df1f761684414813705fa21c442986df1ef62d2c386859f12124ddc0638f9b1c3d04de03b886f09561b7c59940c780ee21c436f836d138e2b7c5e640bd8142055c09b408d90a6376402e8077018e02f4335808d057a28fc4ef887317023a7c5c542bd92121dcc46d85130a661ee402887fd20e621145759167044e075c3d940c780ba02f403b866b24e645b474f89df147e01dc335887310ae031a05ec0bd1bb1031e5af8ea716fd02f62e68ebe811b3cec03b405d983a017404686110f12168c60c89ed10ae017404685a10f1218442d180bf017a32645978f9f01fa031c46b890917760ee41a38de6818f017404680c70b421e2430885a3017e3e7c4298c1701fa226c9e18899169e0d9c5dd88af0579031e30888f51c0a4e1453240bd8f1218442d18c1910ee2e241b686df11ea2262046cbf7274e01743c48489058a308a02ec5a1018e02f460e890900ba01dc04680bf0ee620b4244408d80ba01dc06380bd011a2084291408d80ba122403b405d983a0174063861d0ffe02347ac405d90a6307402e8bf7066e305c02e8bf70b423e6c60d8bd1003200b47cf8b351b6630643aa82c480bb02f40638615183a242402e882d00962e843b98ac0817b03f40638c1d10a602f2086cad311f20d9c0a792031a7e15ec72340bd80922cbc5e880bd19b1031e2d0889b1776215c5b6810d165e0e6c64c8383115e11a406993c9132e24a442980c70b5911a62d08ce700590e0e1a383b90b4200647cf8ff0821b168460e8469070623d4798810d18310e0e47a816b0c2a4e041c18ac088d301dc24488730dbe2e22205c67b168d0a2e42881b4848720cc5ab41b5836a0a2c1218c4d0b9a28ea1c8c5b90a110aee0a3839e8487090c15d8b5b036a0bf46f542bb90a6215411781b50486313451d8deb11b2215c90742a988720b8a147c05513b10a2e0da8dea848706d493a4233859e126a0dacc4502d629f20c2cd590e9a17c49bc824d0af105ae47a810d8ee608b206cc23310aa043414781b5113605ac45b8f6b0c6a034c42b818b01b20ec44298c3f059a03e44b28a3f148228e41218871118222f47be81eb1416264c50c89a314d62fdc15d89ab0f464014396830f0d6e0284137853708d20e420b5c0770d4e296a086c8550d4e043440a8f6b00ee06d40b580d3031608cc48488570ee61ff47e4907301b205f467082031962259432585290a4e28fc260899326ee0144121833b10e2368c5954183930a0dba0a6c16d168504360a68f6b005a043447a828b17fd057605980bb09c9053600c8ebf0552006403b895103160fdc086889b122606d4353818304860574147814d0ee6215c27087fd01b245840068a1510e2196c5fb917f0e1a099c101896482bb060c42b815c8307215417e816a821b1a9c2058185051e28347b5810d12a2062a086c185051e102c3538a0d05523afc3538a0d00ee0fdc7b581b510ae036408689b508fa090c1a28871138e060c8bb8bf705ba1b9c38685f30eda259223ec83b1731057642a815c830b215442b818508161a9c23e815d84860aa40da801901a601dc0c592ad07ee21c47be8a6b17ee2da495182630d6e1ad408683450ab21d1c8bf8a3f136a0b840ae80b30dd209b413789df07b506163cd84f510a6061227ac6a7081611f652d8f6a88cb458c221c55311a1103644d879484872d3c1218b4a881730741218bfe851f306c5fe82438d621aa403b8019005906d635381b504860aa44748bf7051e21d4493428f913622bc58986e0848706d412188bb00ed090e46b86a704862ffc12ac8d1119a202c409424384861a9c12a83cf036a0064016828b8d52307212ac1b5003200b435493a68487104c43c828a836b0094275411b8f1a164c281408f896a163428040799ec60d0c1908191024d01b63ba880501ce095202cc243005b303c03c806d0146301c0168b4d10a630244288c1310ae2dac02c8bb911d2023c27a8a50811f00b45a6885716d601645dc885318122144609806d11ea028c60387ff141a233c047818b1d4a27bc20e856d170e09543b98c64811f0d1447481eb076a2154777405980da10cc02c8bf5011e21e42db408f90ae2dac0168b4d011e2cb41a58853181207ac4288c1300da23d403c91251422266465d818b0bd61eb42f48c6e80b301b447a8058811f01b447a805910a630249bb8bcf00da21545f18487014621441d6802d169a215c5b581eb00f2301c9648bf4811b1dcc5b7407990a600b4607806d169a302447a87550eb608b4605406d811e301c036811b181d01b603c818b011e301c03b802d169a214c604887b181e02344838c13036a01b45dc8b550756215c5b581eb14a20d1484a87b9059a0b74221406d80da21545f18c0f011e301c0168b4d10a6) (ReplayFast.packedGroup 6 0x28c03b80d910a6215c08487732616086c2d08c70802703f402780d910ae18340288853059a028c03b800711ae226c2d08013012a04243b9930b043631c204ac3790ef62262009c8570c1a235c00983790e1e22641cb8b3717b230a43aa8ae28027215c46b85a1014601dc0848013026d0146429885700a2013c0518077000e237446b80d911361684084809502f23d2c009c625017e012c1bd912b2616070409380f7033603ac009899a82f3013c051807701b201440848095026f21bc5ea410994662dd204ac09500a2001c46b80d9009e028c03b85a10ee622643128baa81c30944176409580a20364070837b06ce02545ba8b3717b230a41218b90812b03841b38051000e235c06c804f0b421ff43b9907310821d2c1198095235232c204ac7fd0ee60d9c83982330f6229740df87d301a6374c084889101290386028804f014601dc00388dd11ae03642d08a2517662ef45a280e106da2e3a070c7730ffa1d2c420907306fe18940be8069037a08cc3d88cb10f5611cc6e984e9012b1af48c2405180a2013c05193bb10ae013c0518077000e235c06c889b01c21c3c3c5889910e2183425c402d801a1b140ba400790ae013c05180070c4a0254483802d026e1dcc6108898826f013c01680a3138d04063d8913f109503de09482e70e3610dc0bc90bc81cb06dc072812681d7241c312930b03820dec09380eb01ee4b840cd84631086198a07bc37b0382241c2c8902c81d718940e0837b024e44ac48380850b1e40b4331871d0ae615dc100817908ea22c4840402d809e001c051802d258e03aa009c1c101d20bc455d8463276605dc11582d103b2004c95a40eb805a013c00386cd0c4a028c2e986c519d23762016c04f000e1b3404a890701b200b4025862501fa168444d87731ab21fac985889912661354006874d0662038c2538aeb0ba61c143dc8121015a112c1ec818a812b0e5c003403f8d8a1a7a016c04f0c72001e07e885301b2168402780a300ee001c09b802d007e2cc43c980b90ed20b340288aca807f16844298007026e00b406c803f012a03ac3b485f717b216844298137005a013c3b485f70cca03f406c870f17660d1c67640eb8b42214c09b802d0cca03f406c804f01d628fc4ef89931fc216bc5ec87250e1e27ac5d940eb90a60b3402885a1026e00b407e80d9009e141c051807711c21c3c7a54095807e16844298007026e00b433280fd01b2013c31885af13be28fc2838b250e1e2cda01fc00701fa013c0518077017221cc4378b2105fa2cca003c0fd10a603642d0804f014601dc07b8101005a19940038a3f104a241c0758c70800f282c4ef8993012a102c0f5823501720d2c2d7800706220c3401f83bf08ad08d60f58fbf164d040607b80fd01b208d451f8a0b02022c9c8a88b1c820308d40808a3e846b1684069818b017e03f4429804f014601dc10788950f720b34483877313ad040607e85a101a6062c1d880f701b2277c4c99049081503de07e885301b21684598879316a202e407b89df132642e401680d325b6062a07bc85316a203f4598834b01b22f4c01e85a10f26013c0518077147e040448580f718e104062d0804f014603f451f8dcb134e214c5398077177a141c6878ca5005a19cc16680d30f36062c93683b309a103de07e80b910a616841b3823505d202fc069818b01ee0f644ab87b9059a040478680db16760ca211ac0fd0b42396c453818b074e034c11c40eb805a199406c804f014601dc72d8d0f2252062c1d3823901d5046624387670e4d04263fe90731f9205f4670911119610366429804f0c42028c2d080e1120e1e2444c810902320dac06c8ebe826f02fc02880f881b3036407041098f12165c14685b921c604dc02386c50d9204247ef40e181c2013a09bc7890b2e0e4487187d50aee3aba084c4a5001a155c6af40d9809e17340518dd90c421e24483889927860d9c08c4095804200742d7408d91d23442027c04f026d01767528cc10da21dfa027c095009e036402e808c812b013c06c87731bd901761628dec809f0424046801900ba08d43bd804f10a60b342e6826316de05ac42b809484c7098c084808d046a1734024804f10a60b343bd801900ba201440d8cb70e920e0c17f837501290e0e47c84171379098e04682350b9a013c42982cd0212006402e8263100a206440d800d0102215c04a88f9137902562d093cd0cd6226c04a8bc30b522d944d64263846a1dec02e808d0b9a013c42982cd003200b444d866b16de05ac1314235811a04242e6816b10a6209407e4109821202341cb815391ea3422084c08d16ba09e4589839681b3023409b80d902a608d408488c916ba2d4a084c0d9011a0424046813701b223641b68336846b23641b688c511960cda0a9c13701b202340a98805072d054e09b808d02a6154c69a808d021203620a9c8d50119036609b808d01b2054c06fc0df0da1054e0468137046a0362067c0cf0019036642b805d0cd6023409b838301b20e6c0a980190819054e45187b902a50e6e1c1889b02d6157a06cc5a1011a0e0c02e866b147e277c06c88e9197a215c5b140d9811a0e0c02e866b01b2290c5018137011a05ac4e88e3b17850e0e209836711f20cde4689155152d0af66608a6484c70254654413794fa0232084c8f5072d031e47a85e9029d02362d082630316))) (q (q (ReplayFast.packedGroup 6 0x201482d891503263462063c00703361b445148a351c2233da051c39d061a0e92049c7b101261eba03bc00709ee25dc92b406f850610645024061800e443a01fc6fd039220340064017800e2a045d68c3d026a04c41cb400b800e307c5e28b3916ee31241a38a3c800f215c01f885500c2005c42889090ee606d4003800b045a01dc4168f7c8017214c42a8851036a001c00b80610ee64c2c59480a300de2d2401e8b670696002c0c5800112fa13245f390d106761d9c11f8995040e323c839828517d501be05184c9002e01843b9930b0092214c037407790aa21440da800700c2005c4848b6700ee031c4298be70ee622649a8800b03160ec405184c900922ca4037862b129e43445a4834b125d031e00b8367018d03ee1bd837880c30f8c42a92a7002e01840358bec80c30f8c03040a390aa028c5e5800709b5028e00b80fb014623e411981f706ce02fe209833711a202fc19382d70da108ce42a80fb0466173453e42338516001c77640fb90aa21440da80071efa01dc07d85cd1e8103ee308801706ce21448a983fc817f233496b86d080c3215491a4017802e00fe42881b5000e2c3a00bc03f0ee60b1400b883f00ee00fc42881b5000e215c005818b10e607dc42a8b67176a3df400083f711b226d424c403f90aa21440da800710ae005c005818b10f62d9c05f83ad26be2fa45da8d11147e264c437839b11ea08cc07d8b29068e00fc42980610c9100fe42881b5000e2ed401f801710ae2d9c9af80bf075a002c0c58d11147e264c43d8be910de0e6c1198b29035603ec47a92ad0bb6393c3538464846721440da800704661854953423391ea21440da80070016062c429938125d22f9a07dc1b501f6001c9e341d58f4a09ac3d140fb836a001c00b800b03164a6c4ae403f90a200fa069d295190900fe00b81b5000e21545f24017814601dc00b82fd018d005e05180770516001c42a801717da241c3b9803f1652189444c836d018d00fe145800710aa215c0518bed002e03ec7be8773120e183444c837f0ea21532005c03f01a6002c442418383aa0a920b5c18304e1002e069803f02d6002c6ec416b81a600fc8be81f681a72154069415383ca0e5a069c3e301a605ac5f6410d8506017c3d584ac81fb08cc14083a081a701dc01f80c790e607da01fc855007d02660eb814d1db1010676788a516da0ee45dd403f81a621440da8007018e2ed4086885301fa0dac5a4906910ae43440a983671a7e101c96e9203040e088c7be81b5000e016446c85cd01e203bc5948bcb01320d2c01e8767007e08fc1d68be526a225f468180411d9e48ec2928db8818f054c42b836b10a206d4003906921a2034c07e8bed018e1dcc03b88dd08122ca4205854d01e23c0c24b8a3f075a39da204c1b5000e23647be415390a21022063c41d02a6031a205c1b5000e3df21b5c85106d60ff432a8409836a001c1fe80c70bfa2fa217ec2fd002d0ff60da800717d90f8e003828a877f06941fe843c8767062c5d6439b80ee312a1cbc5110a16139208bc301221503760748faf0bb212f406e8fa3065e10ac08b8563028e29fa1c8d2b51ad10e0e398855301d21b642eb437b9ce61b421bcc8f31ce634d4567406b91fa01ac2e486d080d723f4759806a86eb27d43684361897e0d821a1c35b064d0c46849922705061b42186c16d0021080620988f319fa066c10041758b2e182c0ba42ff8b2e23ec036407d818a01f41c342ed908e1c0c42442e98ab605360a683a485a30d9456342bd921a3bfc2da41cf85f2073a15bc90d056e295434985950fc61c6422a884a856f24340a082b714ae20f477542b78b2a243455785b510860f8a0a0c90d00a222d44b78a5681270a0c13e8093001a146c517814085431024447428d8f8a0c02124ce1104921f6a139c8ff0eca4c1413988190019098e0a6839c848723ec0c44239a24e327c2a941bb883a202c51a8343032e06ea11ac01900b108ae3f5917a84371ff4424411183361c5203ac075022107de42a8b83000e07da050c63f0c7a0284288850b0909080654b8d6e83b305e498888d703b2330462141d99dd205e692b885b0087124c2f688d702f20174582804283771434899832e82f3124c2f6925711ae05e443e81bb0f9e1ffc0fa41bba4ae239c2f6849302f206ec43e8bc5175a2ddc1d4804313f630f45d68bc517260fc400c8c1117de10d460f8a8119de1a9c36d91f9072a47ac4ef8e9f17b5010e0bc84930bda495c5c9912700861b444364179892617b446b817b057a239c8fc849300322fbc21a85ed24ae235c60f8cf719de342409b855316b215b40368bdb030a21745bb413799de201468484e70aee154a093c4b7197d042645288ab09ae00643f640f9a0c60adc00640f79146229c6e782a10a821342075c60b096e1dd4707893901de175200bc0170515036627f85c50c5d02561ad85950b1e2cec5ce405190ce2982027c2f924a9005e42a80a300ee001c9184013877228fc4c991df068e282c7918a4512561d643938f031bf611ec0f681e506e2262400b82e2800f013c0518077000e23740098f4b0026013c0518077000e2374429885716c6167c5de401380a2214c166804f01b21684009809501f2215c387891b1bda0bf499b4095812a004c42b804f0c4a214c06c85a101461f5c03b40958026013c05189c7009e) (ReplayFast.packedGroup 6 0x1cc2f784148147001c60080a318d1031e03c87cd0ffe23bc04884fa818b001c00c805909d631247b3863c814716cc3b580e080e7001c3ff87cd183e01e400c807700d607d40bc88ef18923d9c03986d1059e45ec4fd40738ffe1f343d788d500e64d9c1d984210dda00342928571256a1762039c0070ffe23540358389193a31245e283ab17260fbc5ed88a7147e28e44ef89a3071a099c03c8c2b1d3e2fbc30488630ba62ddc81e887700e630d46978b5880f31f340f44077800e01ac5e281790ffe00645ed8c1f01d229b44778c491ece01dc46a92271f62154c5d68bef0756229c51f89df0b52008c3e691570f5d01de0038a6d11de312418d806b178a1ffc45b8a810d4e1b44464815905721cc45ac8b7718a6229c727834500ee28fc0d481a5136a27fc4c98fa90dde16041a9834d05c626bc7d0840505c101d600387ff22822f1404c8c1f0bb601d42f28bdb14da03a42f785d517de3ec436880df1192056461a8cc30e622d6494b8b770f721f345378c2a80eb176c3ff801900ea03a42ea84b3095e154c46a832f0da20b3c09e4075800e176c00c80590ffe45045e28099183e05e42758c5100ea327446a88cd1892154c7b383ab19ae163451c89bf0c7a14142be84b519ed01d6003809900ea217c1c487ff22822f1460f817900f2034c67b4079800e2d64615801900b223bc62483ab19ae28fc4c992fa80eb0da43c6804500f1002e0038b7711de235c3ff91411892314c00c80991ece229c51c89bf147e264c03b89ff136a2f1460f8a8100b22ce403a800b068e06ac6e086a707e624bc6ee84410c79026647d81fc80ef001c00c8d0300020ecc13280771ece229a03ac0072282006402c88d5244e23341f78bad11f6002a020c00719ed004e03a801311ae32540a7820b040d004e0038839000e01d4063801900b2099400983cd10c60eb4020880d244e1a9c2e380e9004a31246e18c1f178a2ce45f78e7f13fe38ea020c41d0032053404c85b106be0c5469d8b1703261b44542800c8027001c03a80a3018e219403080130082202c00680f119ed01060038075018e21940308013014606ea009c007059a028c132841d00320164043820b101a0ba447e922704ce09fc02085c7148203bc07485cf143200945408c3d185630d45bb8bc516721e9c009850517b6123c23a40a384ca107400c8805244e066c06f85c70642053404c92f880830b34020407580ea10741978225018a009405140c5800e107446b814f1a1228ac44040a3800e10741978075018e370c6248225085622340958c43000e006402c8265100a307c7b392271d9e1a9c6644075800e1074194832f018e006403a81d71db208541d280a3074e0c54533826500c200946158f6716b22ddc0f5821680eb031420e832f045201d40fb40c5800e031c20e8329065e00640438083041638242c382d7059e235c913839d074a114c18a816d070e27e44328151018a08cc2e382650df61c0462a85c308ee00940c542338032392430486c7098643bc35084e30b85082e0418087083a006464a91d705a60ba2103c19b1456082a0ddd2270da233da0c5c007189230f46158c531e6d0536446818b04c501d620e80c706520d744f1832f042a081c126911b04ca01d428686d1037605341904207a16a3be42c54075800e278c132841d06520da41ae832f043a0cc406383890636489c3f7880b001a05fc030802518a6001c92b801900b222dc6248c3d1856370c61a8bc5183e3d9c59c88a5195a06ac520874714320b042dd807483a71eb486d8848829b15b442440c7800e074c849841d018e0cbc16781831db23be469d812b0652018442f886103ee099411f821d22360da44f187390b06495c23b814d040e009462941d3883a031c19781d303ae0b3c1cc888c83a707dc20e83a502da0e9c063832f00c200643ef8233048e09c411f86d1002a10ac0e980a3234e1ce404285d90ba6137c2614271800e017446b806b00c2031c119816d0fbe099409583a7083a0ca41978019010e020c70482d7059208940a892270d4e09c4135878109861754140835f0a2d0a06003801900b20e1c7248f9f1992229a135c8490e72153c135859909ba1752138c3130c0109ae2a784ed0b31091e132841d065e091c11f82d70b8e489a123c00704ca10741d2812b065e006400a842b03a6028c0428197098e053c8d388d70e7211dc42f8c8d040d08fe11488050b661dac91385770a1a47b2119c00702da1f7c132812b074e1074194832f0b0e087488d836913c6091c39c925708ee053455f885f040f006402c8f9f114e28fc51c89df137e16a47b9863e829b1b442e992270bb2137c4058d4e818f107400c80c7029a0e72063c007018e107400c818b010e0b4c16782c7244e32542d88233073e111c10384f70b8e03bc43085cf01d227e41c3852f0f0611d424887371bbd081e0038019083a031c0c582d3192a0b3c119839f088e489c10389148467001c00c841d018e062c1699227058e021c95f8b4300ca14bc11985c70b9e11d424887370e66166442488388467031c00c841d03160b4c9138265040f1b1c68e81b48317223414480631685031e20e8019031609fc063418b8eae028a063c0c704ca07da063c0c7244e062c078800d101607de01281b5800e310a0c5c007083a006404c85b1018e489c0a78cf7000e)) (q (ReplayFast.packedGroup 6 0x7a6003888083c7001c57341d3800e2e320e3c00720b106ee0038f24835f001c55f41a3800e0e1a0c8c00716b105360038c1e827b001c540412d800e2f1208dc00718790436003838481ef001c5c940e1800e2442069c00710c903260038c48818f001c5ed40b7800e3002058c00718a1023600386328103001c5f74077800e2dda03ac007167101ce0038c3480df001c6154045800e315200cc0071a422a0c6e84005800e002c60f8bef003200142f78bdb22263482002c0070032307c6248bef001610cc4888c9b008a001c005839b0d5a0164353866b1a42374446087fd22262f6c03789db13be268c51f82911d4e228c1d98b770f7204b43af809324320012037c007001634843fe8e1f1856080c3b583bb153901160038bef0cd610cc0058d210ffa444c5ed8045114e28fc52189df1406387c3778c2b0afe1f3427d8202808b001c0058dd11a4220ec5ac911317b61ff4335843307720eac1d991f5090e1d9c70f89e119ba323c4ff87270dde1ee42bf805f020100660038eb90017001c0648cf7004a001c04080c9018e01cc07b843324ae011400c8059189230ac7b3808d02be29b40378bad016e002c058807500ed01be04087ff244e01bc36840b7800e023404080c9175a057c536800b02b23ec2046c007003201cc0638c491ece01146158c1f0102032407b805901a62eb40468a3f13be02dc5ed8e9f034502de0038c491ece10cc92b88630163001c2648c1f175a02345218a03147e277c51c8c35150210cc5f789fb0dae160c59c8a77009a16a485c81ab1c76120405b80b1022a1bdc35589d5022e0d4c1b8826903c6083449f40d3800e1ffc06986a7244e03244fd40d3800e1ffc069805d003201cc0638c491ece032407b843324ae038400c80590da205341419179074e1ecc09588a70a0a1b7432040818ffe02040868e63000e01cc6bc8007021a1ffc0228073018e03dc06488d50d4e057c08d813d0e62233c0128c49175a02345218a03035d04f60038817000e10cc92b80611ede28fc4c9802518561a145d6411b800e006402c8073018e071c32f910e821b02040698d50810303243ff86d111aa0204086855302bd043600380c901a603dc21980450ffe12cc2b8856b0f2e1ecc42482a30b09020600387ff0da2032404080e1a44e27ea040c7ff0da2235407b843301021ffc46a80c700e603dc00c80590bb20fbc0748025000e2d6459c83510315020604084268193034c3ff8019027a1bb402f80c9192e1b4491b810d244e1e6467240c9800e034c3ff813d0dda024c02f80c90a0a031c03980f70866495c00c811b01c241943bb8ce5044e34ec1d3802518923d9c06286dd114d046e00380d3027a017c3ff86ed019203dc21980c700e600643ec8d650eea3d3457f84b1138611c48d482bb11aa21a44fc854703a628a40c8824f049a218c08d862d01863b72070c0e10e9504f606980c90a0a1ffc3d880c700e603dc00c813d19c20b3c0eb806723523f243bb822703760094003843324ae00646248bad1ece031436e8d1083771b448d588d4827b001c063807301ee10cc92b80450032359414c8025183e31246158bad1ece2f6c5ac8d11147e277c4c98e9f1eda4bdc5f740d381ee10cc03980190fa604f40dd80d3106e1eac8398ce1196106ee0038cf7000e06ec0128c3513f6001c09e8bad008a30ac3e987d10f7203dc21980730ffe07a403a8b7700ee29bc36b8b5883eb12cc2a9832e83d303a453680190e6201ec4648ce10f6e46a42ec41bb800e031c8878007003201640228073018e03dc3dc813d038e06ec0af8a6d14ba05542199257029e197c51f8a43148a277c501892b004a2a046158bad186a2ce400583ab035610fc431858317de1bc437b90f514ee01343558115022e275416f8352838f001c6bc41bb827a071c00383ef018e1ee40af8a6d221e001c3ff88d50d4e031c03980f70866495c00c80590cbe39fc4ff8025035f001c063807301ee10cc92b8b39001638ec0d1c86317dd062e0038c1f18922eb451e8b3882bf001c4fd414f9c423b3c5d1413d804a04f2086c10d1ab2003209ec007018e312400c8059008a1ee403980f70866495c60f8ecf147226fc51f89931ece30ac3e8813d10fa33dc0a7883b074e40345ac8aa316ed04f60038a5d0ffe006464b805d027a20dc4fd8d59021a47b20a7c00700320164275887d034618fa0a6c6d111923b9a09ed22706220a1c36840f7800e1ffc0128bc5228201ac43e40c78f9e23bc03987ff193a07d40af4099807a4172039c00700e501e6003833f172606bc5e24045800e0114039c8fb0ffe33c404c887c808b009400387ff00e601ac0bc8bc5008a1f3403c81f481470ee43a391231c9d01e600388ef18922ce438f801900b2217c2c18bef066647d2039c007008a2ce460f87ff0f9a1ebc282871f0032217c21a8bef10b247d40628f711f7501160038a810ffe1f343d7850500f21c7c00c879b00e61e0442f843517de011462880a3018e084c62480c511ae23f44f9896d178a277c52180f70b51028e00387ff0f9a01e43d78073008a300442f8bef183e141400c80590afe21640628ad7138205e44ff90b6808b1e0400c806b0c2601142a38569235211c43c3873910c22a4a022c61310920b1c15182fb008a140428184b308e101ce0038c1f0ffe1f343d78bdb0146) (ReplayFast.packedGroup 6 0x1ad442e8077046607140978a0b13be264c1538246825f01dc08d813d134e285c097838d03be0ebc154412f80ee0e242d0814d023604f4136826f06de0fac180815501760ebc10a812b025e1104188801b0842119c034852d261e15a425f8867053208fc7f841c587fe071407b41df87261ea409585050621008608d871f050a06d409381a9092600840c2c85d00ed06060858ceb0eee087421680f10d96128c06880ee822f10741f1800c821319746338e3a8043091c1cd80210212089c3f787bf0f7a05343dc81df022e12bc481849b032207ac0c08a071f7e3ff4063418193460e346d183a700ea22d432d84aa822f1fe43fb87ef027a263c4cb89a314060e341c988b9074e0ea41d7812d0602240c24d836f116a06440c0865b0de6061408b41098042091c1cd87b9044e077c108839b0212196c11d8a0713b6263c153c4af054e01fc5d38fef03223efc06342a78e3e168403a828b017216b46d1823706aa064211dca471346230c1c688d70bfd042639d814d095601d47dd89db13ca291c65589a31332230c3d484af1b46235c282819103c60be40844211829a04f432e84ab00ea42c44ed89e513be291c4cc8395118612bc6d183a711ae064445a877706aa0be415341df8f7e053409e84010806071432e84ab00ea077c858848b18f5077e32e84a513e640e20e2c3f7025a0fbc2d0814d038a06447d280750dd6031c3ba854d083a03c415c415d86620d2c7d1807480430e6c01083f7025a0e2c1f7826f04da091c113807f1f4a0fdc096831b0e7616843df814d027a01d414580b9144626544cb84ad130224a41f585ad038a25d44c5872103220844172834b04750086137879f048e1efc3de814d0f72089c01083a7075204b4481807f116a196c25684ab00ea368c71b819106620be40ef4021844e0c6c1c4813d02ba04ac10a89a71416264c257843300fe40141848a23061e0cd403a80b313423fbc0108359018e1d9c395415d844e0e6c19684af00fe0c24511830f066201d4056815d01d2119c1958223015512be2d0814d008604b48228f6d00ea2e9c0c8432d829a263c52388c311ae05e4256865b0cba22d452a8059088215cc2a3841d0fd60cb400644ad932e24a47dd807509572e9c7f78191030a031a03fc1db03d601fc0c844a58176277c4c985af0e4a401224dc9030e6912661a58074838b0d8c17c890307de30ec231806523c20ca407881c482130d8c1c9838d02560e9c02c810903bd125e33685c08927049c119449190de01ca1a0c871016d06a638f81d9050906960d481a5068108fe03b823f038e26cc0c8448f87ee123c52588c30f3e1e741c689a90c79123e4d289c105b20e32103c87301ed049e38f8285024e076642d8080824f1c7c14281b511de05342d081d9016217bc0bd8cc1018e081c4678aef15b6049c0af420782f620140af41d98e3e0a140da81d9100a081c05b817b02bd076647781d90d4e23320ecc8ef029a1ee446788cd15de07642488041091e08e2248c2350cba23bc0bd8cc10da2057c56d809f024e15fc06385650ddd081e0da8805040d123e0a682350cba23bc6778953100a171c0ce800d06f215b4063884507761ddc0c8437583ba13cc1ad88fd06d60dd211cc48510ba08e206fc5531032037c321448991e22922067c0df210e23548c580ce8473121411c8861059a018211cc00b03ed05ee477823902f61b42242c02500ed120640584f284572b6c115447f8eea2c8a23ec22316450d863bb821d06c10b5603d82d50e6111c62fd8c6081271bb4049413791de04da234c6c51159119631a86e288af18d435140118c6a00420a8c63502a1114e31a869a889718d429844478c6a14aa02cc65700b1111632780588883194c02c443fa062016206bc0d700b1050e0a18058886f1a0c02c44358d16016209fc13f00b105160a280588297052c02c44218d12016220ec6d300b1105e3618058882b1afc02c440d8d7a0162205c68100b1102633f8058880b19f402c43fd8a4e01621f1c6cf00b10f3628c8058877f14a402c40a38a42016200ac015097a16f2050c8e90145007600e80a087771d9c74e43b99a4611fa1d6c4e909890e6604385f080631dd401843878f764c8a1c2c8e3077d095647e825482bb00740ae4219833a086200fc01f09090086010845686ff103c66f42d196760b42047c775011d0dee1ad90ec86f3201c5b0436d900e1f621b5c8fd15650d9e32e8e9e867b1dc419e434f81d63c221a6c80522f50d26012813c867f23bc57d433ba51601ca19bc46f103d0cce0c78444864300940c843158fd626ca189c65100b10c4632c8058861b2de40648349178d0bf62ec856b1aee130a084c0e906d20caa003c0070211076600381d88087001c0214179800e05e206cc00701b101f6003807c85d3001c2ce42df800e0d3a167c00709d50b16003851e82b3001c0ac407f800e01fa15cc007110d006e003801a854b001c3f34293800e0a4a14cc00719190a4600388a081ab001c06a428b800e160a143c0072105008e0038022846f001c11b4285800e370a140c007243109c6003931084d3001c6294263800e124a127c0071e2509360038db0848f001c6e8423f800e315a119c0071a41089e0038eb8842f001c64d4215800e441a109c0070bc10836003924a8417001c43e4207800e32020fec007154d)))) (q (q (q (ReplayFast.packedGroup 6 0x243413581510ed601cc0cb8083081e073c01f81de839f34c40a8419783ea17ec0ef415184d61ee40fa890d039e03240a88197001a0bc4423880d0465073e2c7857b1089065e03986c903bd054663c8279175e020c20b819703363404215807710be45540a8888d1d5a020419883350765054642f8ead0425052642f8080802307d4486826b0f72101c10882850022052410a81f9073a05140a8806905ee09d42fc800d0af615d42224151880e05241ce8215121a1654169800d082a0f3422241498422004c203890d241a16540a883a50296052457b840d0452111416b83cd001905262ca890d06520cbc227845105ae075c38c40f5921a073a008c7b9042209ac14281f500220844009890d01ea33343c182f906fe052207ad20d0b2a084443080770192243403a8191069603d411482d70bf61c6438981a10bb6182c30180c7010200f405c849485af0bc416b884a845348342ca8407121a480c19784510c8a172c38c40f5a41a165405b80f5237a21d403940f590c201dc03a8191069648342ca82110026243417e8719034206e42288455045203d469f42fda41a101c48681d7089e34fc641819b05131dac63c41d78b2a351c42584ef0ed6209a0a8d20d0b2a0f14203890d05a60a240a881d7040a0cbc22880f503361c62169c2f105a6212a0a8c3c5051217ec0eb871908a2480a008c1f504d61ee4108828510c2101c486807503f20e7400882f705e20a2476c803b065e11640c98af7001a17ec66a401180ee101c4868461037e06e40088407121a11741b1833108c206e40df81a104520c3c63f859500d209d41d082db02a20c8c38288470ed601cc43a82fd016d0c3e0438de905a60cbc1d08151257d08a60c882110192101c48685f9001a201c2b7857b1e1e01cc11487130f020cbc2ed80c701b621d401e80b70206180c4ab808119ba4692165c58f082a1c620a3c147033d0b263b5871f010216bc23b873923ea076c18742b38bb63a3c06a42a988e640fa153c24700d6082a135c1b503ea09ac142824711f6057c402876b16a509ae0fa815f048e025c10542558d760d4a122c76b059507d601081b483e705647d841a9829a04b40bc8e3a817b18ec7a980bc827318f44fe86f08043008409c839b0352046c11a806f029a1ee4430885f23f247d404087c10cbe09540f981db03ea04b40bc82691c5624bc03a804102be0cc40e380e906520cac0c88553084a108c12281591016136417e884884ab08d40a6865f0f061e040c880c7003e07d60358040803f05342f7812d02f209a40e38ea71fe224bc51f80bb0166277c80d801e83e708d442f8081029a197c39c847703e62034020806b0da204b47538e2b147e01d40af89df005616a20f9c85f03e623f412a8629108a15b413841f38e7211dc11a8081029a197c0968ea71c5628fc03a804102be277c07485a90bb617bc01585d5018e1b442bb81f5059209aa0d4c139073608d4010806f029a1ee4430885f23f247d404081a9036a197c3b58805045a235c47e812d04d208fc753892f147e076c4ef8918819f037c0674139804204e48fa41a98102053414585ef01620acc0634139836a008403788b702720ecc0f9876b05323564123854d050203c4041842b064d057618884410a960e02093c00d0946116c0934015802a363c20e854c8273008403788b7054e008403781a90102053408d813d067a0574335854302710576010806f03e60cb415481a902ba00840f9811b036a22dc113806f048e0cf40c88081029a04f42a681c501e210742e985d90572184c2548ead018e04b40e383f707523fc405d80b306b20154753892f236e290c00f87a108f2251a1acc7c123f10cf63e191f682bb07cc010806f02ba0cb63b581b482bb04f408d814d0d5a0cb409688b7055206a41238227032200840f9808123f220d40da8fa502ba071419ad12f00e90aa615481b4865b0ea424742a9804201bc0f988b705ca0aa2193c431111a12f40c981970bb10b963b88227048e0cf410e854d01e2342a154c1f3004206a445b82a900de218403b8081116e201c12382c182f204b445b814d05820ecc1408037044d0b061fb904510e201d45d380b6855326cc12342a790b2085a14cc8b7044d07ce45b823282d70b040b541df90ea02da0d8c247044e0d947248fb102ce06c20d4c02110be01ba09cc66d00a9049e06b83a480ab01543e540439462276a01dc407073a480c01d845d1db207ca015c5db1f5e02c2010c12704661c7c14280210352168408d8127029a04e4113802b051617bc0638fef048d00ae113814d0cba0e6c35683b30b421efc09e81df13b6337452389bf13fe18f431f82470f3a143c0958a8f008604b446183fb0055077e32e83670b56031c1238fef00ea02e40c24139824e089c38f828510ba1c7c0da81a9038a0a1401083b3024e1ee403b81df025a091c00c807501ba045c097895719ba264409c40dd9a5e106411281a3064d006612380dd01d2045c20c8018847712ac12341df80ee071448183c90422196c11d80c703be0eec0c8423b9ffa0de43f582a1042b052c1cf413981720d1c09c8e368423240c8c441df92060f2424d8dbb116a201c2a841c58b42053414585ef0386031a097c5a1029a01d415c80db1cf1008638f81a90236049c1cd81b5050a1efc3de814d00421a9c16786ad0d6e) (ReplayFast.packedGroup 6 0x1fbc40281d302aa1d240ad83b308360e7c0c9832e82b70e6c04083f70002292c46182270d4e03ac0788c61056611141958075066244ba0aac055100a0a143b5808304d607d43a78e0f044e03c43ed4111810609ac20d815a820f0154142876b00a200dc13581f50f72217c08388610e720f944fc801307360484041841b02aa0444707815b864e0d02088c46f066e1d2424f832f09be04420aac76b136616cc86d8337109104863b587eb0b664584585906c820f0154142826b0562041c3f5810f936645ec4308d16820f09ac01b8055050a043c05b82b10106060c083830304720476438839a820f0214083410f85621dac6ac81510106060c430810787ca0fb41408cb4817b1dac3f589b30b664584585904b0976041a04fc00d0fd640ca02ac1d900a21ee40fa8901116a0e9c135833f0e7600dc18d805505620f7c156885900ee01bc043819103c613e43bb825d04be0da40244087838e38d4063834f044d01563dc805103ea240401b88b5010e09ac19f839b074e226c096809f0b2e1654063806907a60f840aa816d02e605dc1d9807707ee02f402a8191038e047202ac07700aa3b0436589b280ab031c2d0813d0662015205ec077067e0e6c09683f70b2a01a40aa8597018e168444d813d017a043c1958331024201561b4807501aa02e46da8ff1131e265c2a189a312520e342d68297090e0152090c33100ee031c0c8811d9c6a47e2087c0770e76078c10e831f0246036642c8075005201ba05ec32f0652089410e81a3001a012c09086ff033d027e3dc805103ea2404135809f1096213c3f5874514261c640ce8af2813f1ee40fa80371202014445a808704d6027c177800d017a06740cd8b06817b1c640c6818f160d027e3dc81f5006e240402888b5010e09ac19f811b03224f4417d876b0eea20c4041809f044a01bc06387bd0f7e02f406c82412065036644d86e5027a02dc2ef846510ba01dc1dd8cd302ca112205ec7190e2644ec08e810e810f021c2c7880710962114156877705f5014601b826b03ea1ee4028858f017a065c480868f08122984349869501b2201c0ad8379109601bc06382f5055a0aac0c882270102021c2fd8efb097e112c06881710bb201d483c832300520c6403b419783ea01442c7803704d61ee414280d902b7021c04288070ed6482c2d980ff109212ec17d82ab0e72217c6c840d9846602f60fa80510b1e021c01b826b0f7208d447d833f10160a145cd88450f06096c42f806280a307d402886f90df61ee405e86c70bf61b2406c8a6105d6073c42540d984d6056c14240bd80a209ac0fa8041044e0cfc5158805050a08948bd405180a207d405e839b04d6154c06c88050081018e033806308ad02f61a0805180a209ac0fa87b9017a0a1419f823302d30204530890100de196c07580c7004631840b4807501aa00343f585a905d627844258847139a15fc3aa87771f9a06420b4c0f101d6031c040865b18c21d442ec82b300ea1c1c25485a913c227340a0819105ea358a0a0c767206d03d625e8474817b216413581f5017a00340a88141046502f60fa826b017a08cc47d8442817b09ac078817f010601440fa87b9006e03d40b180c90cb604b408d813d02d205540d9816f09e2067c4af83ef0502037c1d9839b03a60eac6888439147e290451c89df1326286452389a30592230c1c780bd04a905a63b580f502c6032438f865b025a115c2aa873910c247d40ed818304623184067855b00ea074c4e983b281eb019c031845702d203c43a885d90e121c1c30580f50ed612f44278d9105561ce20b4c23502b70544119405180a207d20a8c76b0a9905062a9826081b323ec46940518d1e217c1424037806e020442d8285029200de0a881f5121a09ac3dc85a1006e014445a80c901b21c6438b80950b2a163c2ed80771676118422f82f705e20cc41b28069001a01d400882a5076603c4897813f033d036601b87b903ea243402888b5050a054413581b9038200441d9828901b2104c11940d98e3e47d40e08075037e243445a80c90b4200044ab81410e26176c06c8191069644bc07ac2350465036607a80d88283070403a81bf034224342cb8595018e01a40b482f714f20642028c03702a207d4135815b067e01440dc870b039e0502028c1f502b6298417b826b067e00dc486846116760144119415b806e16840a881f5121a09ac3dc8285042a01443b5824518f22cec0dc879108be0d6c11381b90ed6243407580f11b1e10ac6c8815b0e71058e202840b00d100de2d081f504d6065c0eb8037042103d663083630f0613fc07a804905e601a201bc1f518fa0a140a8826b0f7203ac0288b3b006e1dac6c78d910e72153443082b11a2e058a0ebc26b032e16840a881f5121a1ee40eb81df042a03ac2a68411037203c401b87191a0210ac6c7859502b641d210ac1f504d608461b5823283bf075c38f8197074e05440fa890d04d61dac3c187810322012c0638e3100ea47d4824899712b605a40d08719105e13cc11941d784d605440fa87b9050a0cfc15e81b903820ccc15b81cf8fd608ca0cbc151032e09ac240822680a307d42c7890d0f72201c02888450ed60a120cbc26b1676054411383cf008105460fa826b0f720544142833f044e24342fd840f05e2065c73688b4832f0cfc52a8595237a08ca0a8c85903ea)) (q (ReplayFast.packedGroup 6 0x17600c802510ba121402e810f038e06cc190405d803208d40438025029a216c040865d02f201bc0da88ef0016254c4028cef15de1a9c04b89ff0dde15fc02e80cf026e02dc0c8806d02e5017600c802511de021c42d8cef010201bc096885d090a082c02e86d10766067407383a9032238d40634097846a053466e836723d6031a043c019004a021c19f81b4810f006401281df02be009401b885d0032216c040806f11e2121424480870c8e082c3638cf101e6025c36584270c0a031c149821915c6183c03a408791e207ec244405d91de0172033ccf90e51006642d808704c6006442e8025025a0204054807707360534356865d1d1201d4119823b044d006642c801903ee216c012812d010201bc123885d00ee03d403383b3075208cc06e82272226031a07ac1c7032220ec11940dd907638d40c840678f9e035c03384210329019e4ee83d3073e0e8c20d827d001a01a41fe843500cd006642c8018807319a401c4019810e00940a6885b0102006432e839b0d5a01bc09682630922089c42e80771d1208ec03a4021829a020432e812d035604240d484a1027202b44ff8477004614144e080f50eea12dc31f8e0f02560dca00cc23310b6009404081f7010e00640e280b08033009403781f7010e216c0108081073604b4126822710ba01dc0c28957136a03747f78ba70032031c0c88da50765037603b814d025a01d40978db7022e03741d9418580de02046928cdd1322049403a80b91b4616b40c88355004504960e18ba7018e04640c840898eaa34f416f408783ee00941cd808704662164096824507660fdc124408784660614012839b03ee046c092885b0102091c18d889b01120ecc0de80eb01aa21745d380770322021c8fc41bd8bb6020448080b70426177c06385970eea1c740db81bd0fd6295c4224089806e0204480889b10ba47e403b8089016e177c06385970eea0db42538231001906161198025043e0ecc0fb885b0102091c44d8185044e47e407580c7025a0ea418d8087090e06445d38228830b00940c24087825a0ea4043421f846600940fb885d00ee226c8fc803710b60204123822701131cec07580c702e201d40148ae30322078c3aa8089043e0a02125c667264d02263bb821d01121532124c06f10ba01dc3e7885b010204b448087fd048a1ec41d98267153a0ea41c687550eea1ddc4d3823712f20642122c7fd0f9e240402f842f14c222d41e98595108209063bb8100846324042ed8213036e360c38e88b31d9108b60a58417088108a603a80b9068e429210ac4190502204425f82491401084620b800c840b00940bc41fb9386206420f41f582f60102099c13326b9077e00581b483af369406341cf87720dba0d9c137036906764778cef100a06743bb8d370da21d8c0d2c2ef26f106764778d0919de191c5274169834a1bdc37a8661060205a20cbc4d3099e1c9a0cac0a300b2035e06b814b1001063610586030d8e06320c9c8a90a6906362e98fc10ba1060e0e0861b052905de111820482d31abc1b7415b9bc6169c40d8762824b1e6c01b865b0d1e0204437807302b60ecc126885900de05a43bb87750322012c063802302e6046405b8a0f125216bc2d480ad0bb6035471880e9025a04946d2835f00ed05a63cd8859049a056c1d9886f00e61024347808114c21f9432d8901006e04f40c186f90b2e163c0bb80c7004606440b482f5016e211c35c85df0fde10a44ed85a883072164126886f00e629843f2868f1202213c422880705320bac2fd816882ef29843f2868f0cb61be42cb858f02e605a405b415b90de22dc3cd824710ba01dc53087e51202216434983d300e61a3c32d8177030606440f182f50eee056c42782810df205a4125839e8307031c037808102e60eec05b80d502e305c4140896a82ef1dd42cb8379109e0a8c2ad4173806e031c03780810046328408c40d7828a05b453a80d682db0efc3d741218c1e04820b2c05f0dda1ebc1fe83bf01460a84006920d0575041e408810682b71ddc78741558f5e10bc0518068824317ec12c41119c2644da087c10f054e0ba2087c3390369041e1fe87ae817b0ff420a844480cf051402c4055874e24ba01bc0370369010e3338131008616a2028d2dd1aba0ca201bc26b03ea00dc03380bd00a223ec02a40bd8d8e08ca033c0370081015646886371016154a028c233006f00dc02a8285017a043c0fd81910ed6218403b81c70556019c3dc81f504d604440418183010a076c08380c900a20554154812110be156c2228081076619941da88d7045a074a090c0830ed603240968a2b02420bb20aac7b903ea09ac01b8055050a1dac05e81110b66201409680c9020e020c0c18120821f02f43dc81f504d600dc02a82850ed604440418183020e0324096810f100a04860e9880507361fbc042876b0e3e217c8fa855b01020ecc1fb80011496230c11386a701d603c463085d9056601d43a484bd068e44bc197819502b904463f589b322c200342c78a37109102f602a82850ed600dc13587b90e72217c08881510242019c05e411180aa0a143dc885f019200dc430826900ee1dac39c826b025a07d40aa853b22f616cc11f839b03a6088c19b811110920ecc16e83f7000226d421d41558f720154142876b0e720214745885f10c201dc08380c904d6014401b812d03ea) (ReplayFast.packedGroup 6 0x814064806f00d6010410587ad062e0ecc0c88aab19b638b2001c025029a032402a82350cbe01dc037813d012200243aa807f006e046c2998a3f148228e45218a45132628644d189bf12560224022812d04d2208c4978de7032207b40f287230136056c0638293100a158467f809d019e03dc001838900a6144400b87a305861e9a029c23501320ddc029850b12c2061a00bca030a22251c3d18567099a132c2a28168800702744c98037029a032409e85a107660fc47db8253076e062c00b8003072212a44a4409b823600dc11a80c900e6057c2dd873d002607cc3d28caf076601d413685110266477c00d40898236053406482350cbe04f4167820b018a18fc00983b3197604c409a81ed02a50116022806b05be056c149404580d6011203fc00b05be0a4c022815b101e02241054009804a05340648055046a197c03b806f0122002409682691d4e24bc51c81ed03ca26fc0ef807f059e082c062863f0026005a03fc0c9029a08d432f8ea7147e282c01b8727148a24ac49781e503da208c0c8813d00fe056c0638dfb08f606d404cc8050ac21ddc67f809d06e2262494982e280ff046c01b80c9029a08d432f8ea71482286451f89931416208c0c8807302be16ec0f9801300ea062c1d991df1de20fcc1fa81ce801300940a680c900aa08d432f807700de077c01b811b0a66207451f8a39141626fc71687290322079403f82cf0082082c062863f0012005a03fc06b0369015601281b500aa038401280c904d204b40de839b029a01dc037813d012201fc12382270466026401b811b18ee453c51f8a41148a282c4c98a1912562a8c184838503221c8c0f681e5174e01d46eb8f1d20fa02d41d9816b072e166c0be40998e761d54839811703c6081a03fc22700aa038401280c904d204b40de839b029a01dc037823300fe26d41238099045e20ec5d38037023601d463b914f103a06ac0578a3f016a0afc50583b913150266096806f019206440808a5080ff01bc0648d030002074c1d9811b025a0324889807f0f7229440c8883b040d01fe3fe805f0f5e064c8b3824080ab089c01281b5004a01bc048805500fe045c0c8407f804a05e40398317048d018e18b820680ab06f4012839b029a01dc03780c9027a02440bc807300aa00dc08d881d00c6091c03f91150b12284464783c1130629041be8325131a166c0638433004a0c5c8d18191013201d2031c1bd004a01dc03780c907660ec40c24055804a0244037817900e606f40a680770192026c0a280551d9e28fc505807f0e5101560a680c90cbe1ff4889806f0f72018c376805f012606440f5805501fb07e407e87531402034491b82a10575026e012806f02f201cc88981bd00ee03241d983b10136061603f8588813700940648077076600044be80c7012201bc0bc8073086606f40a687c700c606440f581b100ea065404d406385f21ddc0c2400f801e018a0f4c00f08a50766007830c800b003c002418b801e062a062c00f0189004e007801283a7003c16241c3801e0a12030c00f00c106f600782168367003c0fe41a9801e07a20d2c00f03a5067e00790b481c3003c07040c9801e03220bcc86f073505160bc80d705420f8c0a24195801e032403b83b3076204f40ca819d114a0a1c2c48a3f015e07b450583b8833b1f1c1464195876219c405a8de682f305e406b920d073d05e621b87d1032905161fe83108213180c52e8691037e0f1c0bc9184809f243402781832419026e01e8108811f185c3ba8597011e05148df82b5055e21343f581b90135064e42291670f5d05f63bb821d02fa1fac1b081a5001905f60a580f1083a106c509819e82031ee416687fd0f621ebc0be877522ce4a24080417d8f6205f442382c705f505ae657872d0f4e1fdc0f2816a830b1ee4166821b0ffa21a47c5874a82f724340e0890f024105e64868ec50bf505164868775011e165c80791be820b165c3ba88f6811f1dd430b81051512011c3f5808f1d8e0bc40064139887e067a09bc0190092087418a8411053904be6a188aa81f703ec03a412b84ca0eca07dc1890081039e339893081770f0433a80bb1bcd03660f8803e81af051452e80d681a723ec402800b0eea188c2cb80e7109a211451582af14b21c4a058c40d0ba5024600780d280db103482b4029921a0be41b180f30629006617c87771b39003e01281b510ba01b40148019004a003c0d8885901020244037406d80da08ca048c019054e003c1b2802501b2053403b8029044e12ac074865d1f4a3ab407d402980320a9c2098952801f226c012807523f200940ec802500ee02c40c881eb069603640a6801901220a9c0078029046a031c11980f5044d0366012807700320a9c0588191067e08cc113885b01d6020402580c71c620362089c11308c1045e3ad876700e6166c06341099316417207dc32b16760f8c90d40f586da1dd425b83d1002a383c20e843f02b902c600c80f50416089c0208273016103d60fb801905f20a9c07a82330eee0d5406e40f580d60062079c1b90822118a06ec363174e01246cd40b180320d8c73580fb043a0802054cb3b00a1016e02d809796762b1a02dc05b0f6a064c4914087877e0c4202ec549088d006642c801910b6021c0128081029a017414580b10bde031c0da817b0386057a02ec01903ee0174036c1f502bd))) (q (q (ReplayFast.packedGroup 6 0x1dc1a580750022002401b811b073606f40a6813d0192083c0168a390cbe1ab44df82d9236e22fc214400980061dac000810f062e1ff4101800920e61f345498ce110be1ce454d80312241004601280010006043c18b832100ee0d2c03a81b10121000e000810f0466121400188fb00220094096834701f50046001823300020dac08740038002043c119800b0026121411a8003004a076419d81c7025a09a4102813d029a046c01b83b303220d1c66b865f00ea28fc5208a3913be28644d185bb026600440638875016e05640f9802b01024004449824b0b520c140ea84790e821fd400d826f03a1004636b8040800708cc000810f066223f405f40018006004411a800b090a009408d803700021cec402876b069a16cc00a820b002603fc0f183b3003a23ec12b8413084a0c7c17f80f90759007606483b1029a0b3c32f88ab147e28e44c989bf06120c2c81c801c802b000c000876b0022201401282350e22356400f8045004a007c03a80030002004438888050ed603242428235029a06ec00a865f025a06ac050401f8006000400888050b661dac07191830002000c00888050b661dac07180250e22031c67f8d59001600dc0648485046a053432f8015025a09a41028ea7229e24bc51f80ad03b6277c01f80810bde16a43ae8477003e1ce40c887df0ac234bc055813b001900566ac871111fa0052000c025002212140058235000601040af80130002013c47d86c7002e01ac019404f804a000c0088485000201d4064800b02be004c1d983b1006e08d40a6865f115628fc4ef8fbb029100060af8041048600940af804103ba04b4064800b00260ecc00089b5076201cc01b811b027a08d4102814d029e453c32f8fd7147e290451c892f13be264c50c85bb10be02047e980b303aa1cfc3fa836f009e064436b8159018e00ac2d4875d08f20c040f0801a809f0d5c05982091b7a0ddc1ed848b0b4a11b2022c2650dfa011426a819919f500ce019805e8073165c0ba804f031e4772019c5db01aa1d440ba4015873209c436883ce8023000c0088025044e091c11980c900ee0e6c0a880f1007206940968269002a217c04080550cca07bc03a40158ed604f4064871f002a02c401983b30bb6180c03a800107ee020405c89b501760f6485280370a820a6c3cd84d08073004411382330006091c0a886c90ed603ac01282e50072217c02e81b90822363c029804480bf03241d9807700ea44bc040405d805224340e083650bea017404282d080bb1dac3f5800d0e9a16cc2c782230976211484087df0182048a022c077008a0eca02ac0830ed63564090405381e210ac0a3404f8d92182c38d40458102032403a80d5225d00563b5840d1ab2011400a804f029608b40ae840b0ffa1f340aa404f8ed608ac09340458ed6217c6ac840d00da34bc006814b045a0c44205816322421f7c9df40338c1e00ca01cc76b1ab210340148151167600540dc80f1085604e2019c93301c602c2008c003037a009411382470466032403b839b029a054404280330cbe1ab4008812d04d239dc6f3892f147226fc31f815710be020400282c1023600740c84011804a05341cd80330d5a091c1138233000605440bf8077019206f421982e5032200fc0f480810176071401c80092346004452f80748073032432f8077027a0ecc1068001076a44bc8278a3f13fe079c24e89df007100fe42f80028067091c1138233000605440788085004a05341cd8077019206f420e85d90ba612dc2ed80c7005a04b442f80810cd60b0473b8191147e007c4ef875c805b091c119822702a203c420e85d9096e174c756885f011900263b587fd04061f340b287af1526094439c8c6300b9000e0488003004a01dc0378009001609940e183b3002e09cc0968045002e23ec11e818c802f23ec020815f0c0606243a8803f0826108c00b4009804a01bc03b813d0192000c37280910b42089c123839b0466180c23480eb0ea2031c3f5800d044a0344004812d04d2069401683b300020fdc4da9177087a0b740d08033032207ac7b68da50ece0b844978995131e070c3e2865b02c2323c4d190730ea60b9c1ee872b060e435c2e7847701da0cac2e181cb00f900ce04886030ea21fac234800d044a03440758777174e3a0402480ef04be174c86182ec8013091c0018233044e03ac012839b00de0244486813700660022022c19105fe075a019c90d0322023c3b380c6805b180c23481710ea20a04028800d1a5e068a00bc29f00590026001802500ee01bc06480910c0611a402983b3054201140c8808f03d6031c0198009006e046c8928a1113320c241d3817b00ea043401e845d05ba019a004c60308d20a84084800900be17ec00b403385421d443f5800d05e240cc11282db097a00cc13f80ee808b024423482a10c060c5c0278045002e174c8df8b1b213501163bb82f90bf601146c340538122000c2348603004a01dc03780c900a606440f58aab132a323c88a811b040e1d4459d809f001a12f453f82f1065e08840774053804a018a022c5950899005e6b387170e2606fc0dc8595001a483403482750739002648691bf05ee0f140894003804a01dc03780c90122053402a82350cbe000c0d48205001600dc00480450082082c3d68317076606441d8812f15550026012807700aa000c0d4800b006e) (ReplayFast.packedGroup 6 0x260308025000604b400e80130386006c41d80050322014c0638023001a0024113400d804a01841a4806f0ece00740e180050dca1f1404080010cca004c03a829106a200f42d48c5b13c206744e690fa8013009402c808f042a012a001c025002600640018087002622dc004400380c20094001801d010200043328013114628fc00a80c7001a00668cd839a802b0094505800300de0074040801302320c5c0c8400d916e089c043801306da02a2001c025010e004c00d839b000600260d98063044d000e00d8227004a01841a4801d0026070c0178023018e20ec0c8801b07361ff403787c50f8e1eec3dc80870866020400086650e7602440548015029a15741d983670d5a17bc4ed89e119ba277c02183f9148e26fc4e689ff033a0fa46d08a1f118618f4378896700e214540d6846b0281000611a8227046a091c012806106920074006801300da008c063840d00120a4403a86e5046a00040d2812d073601bc0408003006e005c0c88351007a1d9c08c80e7141e323c4ad89cf148207348798a4d051d005e0128013011a022401a80f106c20a02001c02500c21b9411a839b002620ec001819107661d9c1d583f7011601841a4876706a2004c3fe806501460ff43dc87c50f62017c220865b114e01ec51f819d139643ea004c235044e0094006823507360024103400d80c2009411a8001034a04b4037801d0102004c0a680050cd600dc2998a3f1486282c4ac8a03044e00340e28075035638ec37b86a70572036c00b80c70232065c0c881030662195403c401780c200940a68013003a08d4000812d034a0014040866b0a66290c5018227038a003403a81ab0dee15fc71d86a70eea12dc00b80471b1e13f41f38d890889005e009804f048d00360308025000204b400e8005046a0694040814d0cd614cc51f8a0b006e01bc0098125048d000611a8247004a00740098087002e243401d801f00c6000403e80b7062e05dc0068191008e03cc014802702e6196c0284017804a018411a839b00de00740408013029a06f43358017018e008c2f7802b009200640c88767070e046c02a87b9022100ae0308025003a005c01180c7046a06f40a6808700de0204009831703221d9c1c3811b00ae297402d8083010a01fa00bc235044e004c022803e802701040198061004a00ac119801311f61b1c039800b006e08d40378017010219940af8189005a01a200bc233002e004a01cc025059e053403a81af1c71004e019815f004a0184119800b006e01cc037814d003a020487a80c700260ecc0268039008101360128061069208cc005803700e601bc0a6802b040a007404090f5046a046c32f88a3148228642dd8a43140628fc4ef812d00ea019c0d58497009a29dc08a81d513aa1fd41a9402b808208cc015815e80f701841de807a811701849678e2080f7069c3a34069804a020406380d51b5900ee0018069121a021c01d4003800601ec06b808b0005005603480930dda0052048c08700c5006e00d823880030254000408f8e620002046cceb000102260858000810f0d6c000408587ae0002041c0cb000101fe18c800080f70f2c00040698786000202cc35f0001000e0b180030001014e3dc80530599000e06b80590006028c29e406785160354018821280bb0db42a98ac6809700047d182d5085a3ac40748d0700b900d60c08000804f0004017804b010a10441bd8b9d006a1234258802680c700040548807097e1b14708806700c603bc9198b9c808b1ddc1aa82f901b900a64008a5d10950036000807d003e243417882f700f6058c03482a5008a115400683cd062600a405381fe80fb000404a890d038217d403d8719080a058c1ea82f7014901ee20a821080cb0c44222816f14d10146028806480ef201406f86fc80cf00041ad832b1a0217642088a7e80cb00041ad8095049e105c20a89e880a30004206890d06b6025438c81b90fd6018c0288b9d079a4602031c1672359017e0b6805f00d209dc13d843f0019017e0b6813f24fe050a02ec0010e6201ec1118adb018646ea02bc00106b60154083809680ab00041ad810716760dec1a192dd00a22bdc111800d006a066c04340538ffa04143d8404f800208741ae847e80971dd43f58c791d8e067c17882f700d200342ab831c808b24340dc8417054900be000877506b611f47e4836d005e12c401a837a807f444c07a403987060002019c861000100c636388fb007100b60ba860b0ea1003e47d86c725ca1b1c47d800b046a165c8a18483001e29640db80d88057000447e84130bce35141ba80f1039237a2014c085082a371c189401f800224341ad8065037e102c5ce82cb16750076431800080370c0c000c00103ed005607e8283023d004676788a30cca2f92004c40d18c1000e11680bd00190006000810f00060024008802500ee04b411f8347100a202403a8471044d004600480030002043c01483210022406424c8076802300040878003001200a4486833100ba070404885f5011e186c0c1804b0252039406687eb001a01a42c782f720d61c7402b8aba8013000c000810f00120094096823f00ee0d141a38805032201d45d38226801300040878003233600940008003021e0c5c1908077069601d419880110ed600241d982d1244611f44039081097616ca004c0250002000c08783170642)) (q (ReplayFast.packedGroup 3 0x74004812d000a00dc037800301ee21cc1cd8011018e1c4400940098006082c001806b048d000e0308025003a0204000866500de000c0968009001a031c0118011002a02dc2ef85a913be28fc00388a3075604ac0d2401580c2009400e806f0002000c004800d018e00440408665002601dc0d28017114614740c84011804a0184040814d040a00446a08366801b002400180010026013c0068015034a0bfc102401580c2009405b8013009e04b400e80810cca228c5218a03002a0bfc08e4015802600e4113805900b9003601280030026013c3ba8001003a3fbc07584b700ea0a441028e0f00421a9c15c8d8f01dd) (ReplayFast.packedGroup 2 0x1f700660184012801d010200043328003001204b40028011001a002c132803707660eac0038a3f13be16a41058237001e00c2008c025000a007404080130522003440288fb01a6031c2ef8cf1016d00360018246800b000c10580250002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h56 h58 h59 h122
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z3760,Z895,Z895⟩,⟨Z1549,Z4129,Z1549,Z1549⟩,Z2243⟩,⟨⟨(R u71 Z310 71),(R u59 Z3059 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,Z1701,Z2359⟩,⟨⟨Z551,Z3304,Z551,Z551⟩,⟨Z1214,Z4001,Z1214,Z1214⟩,Z1850,Z2467⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1423,Z4065,Z1423,Z1423⟩,Z2016,Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2855,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3823,Z937,Z937⟩,⟨Z1576,Z4145,Z1576,Z1576⟩,Z2266⟩,⟨⟨(R u1 Z373 1),Z3178,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3953,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,Z2379⟩,⟨⟨Z575,Z3323,Z575,Z575⟩,⟨Z1354,Z4017,Z1354,Z1354⟩,Z1886,Z2553⟩,⟨⟨Z739,Z3585,Z739,Z739⟩,⟨(R Z1478 u125 125),Z4081,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2117,Z2710⟩⟩,⟨⟨⟨Z163,Z2903,Z163,Z163⟩,⟨Z976,Z3877,Z976,Z976⟩,⟨Z1613,Z4161,Z1613,Z1613⟩,(R Z2300 u61 61)⟩,⟨⟨Z448,(R u59 Z3230 59),Z448,Z448⟩,⟨(R u7 Z1124 7),Z3969,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,Z2411⟩,⟨⟨Z612,Z3382,Z612,Z612⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u6 Z1924 6),(R u59 Z2612 59)⟩,⟨⟨Z784,Z3625,Z784,Z784⟩,⟨Z1500,Z4097,Z1500,Z1500⟩,(R u122 Z2163 122),Z2761⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3910,Z1001,Z1001⟩,Z1637,Z2333⟩,⟨⟨Z503,Z3271,Z503,Z503⟩,⟨Z1174,Z3985,Z1174,Z1174⟩,Z1828,Z2433⟩,⟨⟨(R u6 Z648 6),Z3445,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1405,Z4049,Z1405,Z1405⟩,(R u7 Z1965 7),Z2657⟩,⟨⟨Z850,Z3712,Z850,Z850⟩,⟨Z1526,Z4113,Z1526,Z1526⟩,Z2226,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3776,Z902,Z902⟩,⟨Z1562,Z4133,Z1562,Z1562⟩,Z2253⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3090 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2363⟩,⟨⟨Z555,Z3308,Z555,Z555⟩,⟨(R (R Z1291 u25 25) u58 58),Z4005,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1857,Z2473⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4069,Z1428,Z1428⟩,Z2038,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2887,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3859,Z947,Z947⟩,⟨Z1582,(R Z4149 u56 56),Z1582,Z1582⟩,Z2270⟩,⟨⟨(R u65 Z405 65),(R Z3182 u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3957,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2383⟩,⟨⟨Z579,Z3337,Z579,Z579⟩,⟨(R (R Z1371 u89 89) u123 123),Z4021,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1895,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z755,Z3595,Z755,Z755⟩,⟨Z1482,Z4085,Z1482,Z1482⟩,(R (R Z2138 u41 41) u58 58),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨Z189,Z2908,Z189,Z189⟩,⟨Z980,Z3881,Z980,Z980⟩,⟨Z1618,Z4165,Z1618,Z1618⟩,Z2306⟩,⟨⟨Z457,Z3247,Z457,Z457⟩,⟨(R u71 Z1142 71),Z3973,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2415⟩,⟨⟨Z619,Z3388,Z619,Z619⟩,⟨Z1388,Z4037,Z1388,Z1388⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨Z790,Z3653,Z790,Z790⟩,⟨Z1511,Z4101,Z1511,Z1511⟩,Z2201,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u59 (R u57 Z3001 57) 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1006,Z3918,Z1006,Z1006⟩,(R u1 Z1647 1),Z2340⟩,⟨⟨Z510,Z3280,Z510,Z510⟩,⟨Z1191,Z3989,Z1191,Z1191⟩,Z1833,Z2442⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1409,Z4053,Z1409,Z1409⟩,(R u71 Z1988 71),Z2667⟩,⟨⟨Z858,Z3718,Z858,Z858⟩,⟨Z1531,Z4117,Z1531,Z1531⟩,Z2230,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3783,Z924,Z924⟩,⟨Z1566,Z4137,Z1566,Z1566⟩,Z2257⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3094 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3945,Z1057,Z1057⟩,Z1722,Z2368⟩,⟨⟨Z562,Z3313,Z562,Z562⟩,⟨(R Z1295 u58 58),Z4009,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1869,Z2480⟩,⟨⟨(R u71 Z721 71),Z3564,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4073 u56 56),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2048,Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2892,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3863,Z952,Z952⟩,⟨Z1586,Z4153,Z1586,Z1586⟩,Z2274⟩,⟨⟨Z425,(R u122 Z3201 122),Z425,Z425⟩,⟨(R u70 Z1100 70),Z3961,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2388⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,⟨Z1375,Z4025,Z1375,Z1375⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨Z763,Z3611,Z763,Z763⟩,⟨Z1488,Z4089,Z1488,Z1488⟩,(R Z2143 u58 58),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z3900,Z984,Z984⟩,Z1625,(R Z2324 u105 105)⟩,⟨⟨Z468,(R (R Z3260 u123 123) u125 125),Z468,Z468⟩,⟨(R u71 Z1150 71),Z3977,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1815,Z2420⟩,⟨⟨(R Z628 u69 69),Z3424,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1392,Z4041,Z1392,Z1392⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3661,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1516,Z4105,Z1516,Z1516⟩,(R (R Z2217 u105 105) u123 123),Z2782⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u59 (R u57 Z3011 57) 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3924,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z519,Z3293,Z519,Z519⟩,⟨Z1198,Z3993,Z1198,Z1198⟩,Z1838,Z2458⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,Z4057,Z1414,Z1414⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z868,Z3735,Z868,Z868⟩,⟨Z1535,Z4121,Z1535,Z1535⟩,Z2235,Z2817⟩⟩⟩,⟨⟨⟨⟨Z35,Z2849,Z35,Z35⟩,⟨Z929,Z3806,Z929,Z929⟩,⟨Z1571,Z4141,Z1571,Z1571⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3949,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2374⟩,⟨⟨Z570,Z3318,Z570,Z570⟩,⟨(R Z1316 u89 89),Z4013,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1880,Z2485⟩,⟨⟨(R u71 Z729 71),Z3570,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1462,Z4077,Z1462,Z1462⟩,Z2059,Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3873,Z972,Z972⟩,⟨Z1608,Z4157,Z1608,Z1608⟩,Z2285⟩,⟨⟨Z437,(R u59 Z3216 59),Z437,Z437⟩,⟨Z1110,Z3965,Z1110,Z1110⟩,Z1783,Z2394⟩,⟨⟨(R Z602 u5 5),Z3375,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,Z4029,Z1379,Z1379⟩,(R u6 Z1918 6),(R Z2590 u113 113)⟩,⟨⟨Z775,Z3617,Z775,Z775⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,(R u122 Z2159 122),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3906,Z992,Z992⟩,Z1630,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z473,Z3265,Z473,Z473⟩,⟨(R u71 Z1156 71),Z3981,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1824,Z2425⟩,⟨⟨(R u6 Z641 6),Z3434,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1400,Z4045,Z1400,Z1400⟩,(R u70 Z1951 70),Z2650⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1520,(R Z4109 u56 56),Z1520,Z1520⟩,(R (R Z2222 u105 105) u123 123),Z2787⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3015 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3928,Z1035,Z1035⟩,Z1695,Z2353⟩,⟨⟨Z526,Z3297,Z526,Z526⟩,⟨Z1207,Z3997,Z1207,Z1207⟩,Z1846,Z2463⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,Z4061,Z1419,Z1419⟩,(R u71 Z2003 71),Z2681⟩,⟨⟨Z880,Z3749,Z880,Z880⟩,⟨Z1541,Z4125,Z1541,Z1541⟩,Z2239,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2836,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3762,Z896,Z896⟩,⟨Z1550,Z4130,Z1550,Z1550⟩,Z2250⟩,⟨⟨(R u71 Z311 71),(R u59 Z3062 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3934,Z1045,Z1045⟩,Z1704,Z2360⟩,⟨⟨Z552,Z3305,Z552,Z552⟩,⟨Z1269,Z4002,Z1269,Z1269⟩,Z1851,Z2469⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1424,Z4066,Z1424,Z1424⟩,Z2022,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2856,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3830,Z939,Z939⟩,⟨Z1578,Z4146,Z1578,Z1578⟩,Z2267⟩,⟨⟨(R u1 Z379 1),(R (R Z3179 u58 58) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3954,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2380⟩,⟨⟨Z576,Z3331,Z576,Z576⟩,⟨Z1356,Z4018,Z1356,Z1356⟩,Z1889,Z2557⟩,⟨⟨Z745,Z3589,Z745,Z745⟩,⟨(R (R Z1479 u89 89) u125 125),Z4082,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2128,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨Z164,Z2904,Z164,Z164⟩,⟨Z977,Z3878,Z977,Z977⟩,⟨Z1615,(R Z4162 u56 56),Z1615,Z1615⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z450,(R Z3235 u61 61),Z450,Z450⟩,⟨(R u7 Z1126 7),Z3970,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,Z2412⟩,⟨⟨Z613,Z3384,Z613,Z613⟩,⟨Z1385,Z4034,Z1385,Z1385⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨Z786,Z3627,Z786,Z786⟩,⟨Z1508,(R Z4098 u56 56),Z1508,Z1508⟩,(R Z2165 u105 105),Z2762⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2982 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3912,Z1002,Z1002⟩,Z1638,Z2334⟩,⟨⟨Z504,Z3274,Z504,Z504⟩,⟨(R Z1186 u56 56),Z3986,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1829,Z2434⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1406,Z4050,Z1406,Z1406⟩,(R u7 Z1967 7),Z2661⟩,⟨⟨Z852,Z3713,Z852,Z852⟩,⟨Z1528,Z4114,Z1528,Z1528⟩,Z2227,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3778,Z907,Z907⟩,⟨Z1563,Z4134,Z1563,Z1563⟩,Z2254⟩,⟨⟨Z315,(R u122 Z3091 122),Z315,Z315⟩,⟨(R Z1054 u69 69),Z3942,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,Z2365⟩,⟨⟨Z557,Z3309,Z557,Z557⟩,⟨(R (R Z1292 u25 25) u58 58),Z4006,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1860,Z2476⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1430,Z4070,Z1430,Z1430⟩,Z2042,Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2888,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3860,Z949,Z949⟩,⟨Z1583,Z4150,Z1583,Z1583⟩,Z2271⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3183 u58 58) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3958,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2384⟩,⟨⟨Z580,Z3339,Z580,Z580⟩,⟨(R (R Z1372 u89 89) u123 123),Z4022,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1900 u69 69),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z758,Z3596,Z758,Z758⟩,⟨Z1485,(R Z4086 u56 56),Z1485,Z1485⟩,(R (R Z2140 u41 41) u58 58),Z2729⟩⟩,⟨⟨⟨Z190,Z2909,Z190,Z190⟩,⟨Z981,Z3882,Z981,Z981⟩,⟨Z1621,Z4166,Z1621,Z1621⟩,Z2311⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R u71 Z1144 71),Z3974,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,Z2416⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,⟨Z1389,Z4038,Z1389,Z1389⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z792,Z3654,Z792,Z792⟩,⟨Z1512,Z4102,Z1512,Z1512⟩,Z2203,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u59 (R u57 Z3002 57) 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3919,Z1013,Z1013⟩,(R u1 Z1653 1),Z2341⟩,⟨⟨Z512,Z3283,Z512,Z512⟩,⟨Z1193,Z3990,Z1193,Z1193⟩,Z1834,Z2450⟩,⟨⟨(R u70 Z664 70),Z3477,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1410,Z4054,Z1410,Z1410⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨Z860,Z3719,Z860,Z860⟩,⟨Z1532,Z4118,Z1532,Z1532⟩,Z2231,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3801,Z925,Z925⟩,⟨Z1567,Z4138,Z1567,Z1567⟩,Z2258⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3095,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3946,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2369⟩,⟨⟨Z563,Z3314,Z563,Z563⟩,⟨Z1306,Z4010,Z1306,Z1306⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨(R u71 Z723 71),Z3566,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4074,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2049,Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2893,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z3864,Z963,Z963⟩,⟨Z1587,(R Z4154 u56 56),Z1587,Z1587⟩,Z2275⟩,⟨⟨Z431,(R u122 Z3203 122),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3962,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2389⟩,⟨⟨Z596,Z3353,Z596,Z596⟩,⟨Z1376,Z4026,Z1376,Z1376⟩,Z1905,(R u122 Z2581 122)⟩,⟨⟨Z769,Z3613,Z769,Z769⟩,⟨Z1490,Z4090,Z1490,Z1490⟩,Z2154,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3901,Z986,Z986⟩,Z1626,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z469,(R Z3262 u123 123),Z469,Z469⟩,⟨(R u71 Z1152 71),Z3978,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1818,Z2421⟩,⟨⟨(R Z630 u69 69),Z3425,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1393,Z4042,Z1393,Z1393⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3677,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1517,Z4106,Z1517,Z1517⟩,(R (R Z2219 u105 105) u123 123),Z2783⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u59 (R u57 Z3012 57) 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3925,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z521,Z3294,Z521,Z521⟩,⟨Z1200,Z3994,Z1200,Z1200⟩,Z1839,Z2459⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4058,Z1415,Z1415⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z872,Z3737,Z872,Z872⟩,⟨Z1536,Z4122,Z1536,Z1536⟩,Z2236,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2850,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3816,Z931,Z931⟩,⟨Z1572,Z4142,Z1572,Z1572⟩,Z2262⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z3950,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2376⟩,⟨⟨Z571,Z3319,Z571,Z571⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,Z1881,Z2486⟩,⟨⟨(R u71 Z730 71),Z3574,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1468,Z4078,Z1468,Z1468⟩,Z2060,Z2700⟩⟩,⟨⟨⟨Z141,Z2899,Z141,Z141⟩,⟨Z973,Z3874,Z973,Z973⟩,⟨Z1609,(R Z4158 u56 56),Z1609,Z1609⟩,Z2291⟩,⟨⟨Z440,(R u59 Z3217 59),Z440,Z440⟩,⟨(R u7 Z1113 7),Z3966,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,Z2396⟩,⟨⟨Z607,Z3376,Z607,Z607⟩,⟨Z1380,Z4030,Z1380,Z1380⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z777,Z3618,Z777,Z777⟩,⟨Z1496,Z4094,Z1496,Z1496⟩,(R u122 Z2160 122),Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3907,Z998,Z998⟩,Z1634,Z2329⟩,⟨⟨Z474,Z3267,Z474,Z474⟩,⟨Z1158,Z3982,Z1158,Z1158⟩,Z1825,Z2427⟩,⟨⟨(R u6 Z642 6),Z3437,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1402,Z4046,Z1402,Z1402⟩,Z1952,Z2651⟩,⟨⟨Z845,Z3707,Z845,Z845⟩,⟨Z1522,Z4110,Z1522,Z1522⟩,Z2223,Z2788⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3929,Z1037,Z1037⟩,Z1696,Z2356⟩,⟨⟨Z527,Z3298,Z527,Z527⟩,⟨Z1210,Z3998,Z1210,Z1210⟩,Z1847,Z2464⟩,⟨⟨(R u70 Z679 70),Z3508,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,Z4062,Z1420,Z1420⟩,(R u71 Z2004 71),Z2682⟩,⟨⟨Z884,Z3756,Z884,Z884⟩,⟨Z1543,Z4126,Z1543,Z1543⟩,Z2240,(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z3763,Z897,Z897⟩,⟨Z1560,Z4131,Z1560,Z1560⟩,Z2251⟩,⟨⟨(R u71 Z312 71),(R Z3078 u58 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3936,Z1048,Z1048⟩,Z1705,Z2361⟩,⟨⟨Z553,Z3306,Z553,Z553⟩,⟨Z1283,Z4003,Z1283,Z1283⟩,Z1852,Z2470⟩,⟨⟨(R u7 Z697 7),Z3519,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1425,Z4067,Z1425,Z1425⟩,(R Z2034 u56 56),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2857,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3854,Z942,Z942⟩,⟨Z1579,Z4147,Z1579,Z1579⟩,Z2268⟩,⟨⟨(R u65 Z396 65),(R (R Z3180 u58 58) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3955,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2381⟩,⟨⟨Z577,Z3333,Z577,Z577⟩,⟨Z1365,Z4019,Z1365,Z1365⟩,Z1890,Z2560⟩,⟨⟨Z749,Z3591,Z749,Z749⟩,⟨(R (R Z1480 u89 89) u125 125),Z4083,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2132,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨Z187,Z2906,Z187,Z187⟩,⟨Z978,Z3879,Z978,Z978⟩,⟨Z1616,(R Z4163 u56 56),Z1616,Z1616⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z451,Z3245,Z451,Z451⟩,⟨(R u7 Z1127 7),(R Z3971 u56 56),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2413⟩,⟨⟨Z616,Z3385,Z616,Z616⟩,⟨Z1386,Z4035,Z1386,Z1386⟩,Z1926,Z2627⟩,⟨⟨Z787,Z3629,Z787,Z787⟩,⟨Z1509,Z4099,Z1509,Z1509⟩,Z2170,Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z2998 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3914,Z1003,Z1003⟩,Z1639,Z2335⟩,⟨⟨Z506,Z3276,Z506,Z506⟩,⟨(R Z1187 u56 56),Z3987,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1830,Z2435⟩,⟨⟨(R u6 Z651 6),Z3469,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1407,Z4051,Z1407,Z1407⟩,(R u7 Z1974 7),Z2662⟩,⟨⟨Z854,Z3715,Z854,Z854⟩,⟨Z1529,Z4115,Z1529,Z1529⟩,Z2228,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3780,Z911,Z911⟩,⟨Z1564,Z4135,Z1564,Z1564⟩,Z2255⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3092 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z3943,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1720,Z2366⟩,⟨⟨Z558,Z3310,Z558,Z558⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4007 u56 56),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1863,Z2477⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4071,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2043,Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2890,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3861,Z950,Z950⟩,⟨Z1584,Z4151,Z1584,Z1584⟩,Z2272⟩,⟨⟨Z421,(R Z3184 u58 58),Z421,Z421⟩,⟨(R u70 Z1097 70),Z3959,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2385⟩,⟨⟨Z583,Z3341,Z583,Z583⟩,⟨(R Z1373 u123 123),Z4023,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1901 u69 69),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z760,Z3609,Z760,Z760⟩,⟨Z1486,Z4087,Z1486,Z1486⟩,(R (R Z2141 u41 41) u58 58),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2910,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3897,Z982,Z982⟩,⟨Z1623,Z4167,Z1623,Z1623⟩,Z2317⟩,⟨⟨Z460,(R (R Z3258 u123 123) u125 125),Z460,Z460⟩,⟨(R u71 Z1146 71),Z3975,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1807,Z2418⟩,⟨⟨Z625,Z3417,Z625,Z625⟩,⟨Z1390,Z4039,Z1390,Z1390⟩,(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3656,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1513,Z4103,Z1513,Z1513⟩,Z2205,Z2780⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u59 (R u57 Z3003 57) 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3920,Z1019,Z1019⟩,(R (R Z1661 u41 41) u49 49),Z2342⟩,⟨⟨Z513,Z3291,Z513,Z513⟩,⟨Z1194,Z3991,Z1194,Z1194⟩,Z1836,Z2455⟩,⟨⟨(R u70 Z667 70),Z3481,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1411,Z4055,Z1411,Z1411⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨Z863,Z3722,Z863,Z863⟩,⟨Z1533,(R Z4119 u56 56),Z1533,Z1533⟩,Z2233,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3803,Z926,Z926⟩,⟨Z1569,Z4139,Z1569,Z1569⟩,Z2259⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3096,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3947,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2371⟩,⟨⟨Z566,Z3316,Z566,Z566⟩,⟨(R u122 Z1308 122),Z4011,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨(R u71 Z726 71),Z3568,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,Z2051,Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2894,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3866,Z964,Z964⟩,⟨Z1603,Z4155,Z1603,Z1603⟩,Z2276⟩,⟨⟨Z433,(R Z3208 u125 125),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3963,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2390⟩,⟨⟨Z599,Z3372,Z599,Z599⟩,⟨Z1377,Z4027,Z1377,Z1377⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨Z771,Z3615,Z771,Z771⟩,⟨Z1492,Z4091,Z1492,Z1492⟩,(R u122 Z2155 122),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2975 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3902,Z987,Z987⟩,Z1627,(R Z2326 u125 125)⟩,⟨⟨Z471,(R (R Z3263 u123 123) u125 125),Z471,Z471⟩,⟨(R u71 Z1153 71),Z3979,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1820,Z2422⟩,⟨⟨Z633,Z3432,Z633,Z633⟩,⟨Z1394,Z4043,Z1394,Z1394⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1518,Z4107,Z1518,Z1518⟩,(R (R Z2220 u105 105) u123 123),Z2785⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 (R u57 Z3013 57) 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3926,Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2348⟩,⟨⟨Z522,Z3295,Z522,Z522⟩,⟨Z1202,Z3995,Z1202,Z1202⟩,Z1841,Z2460⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,(R Z4059 u56 56),Z1416,Z1416⟩,(R u71 Z2000 71),Z2679⟩,⟨⟨Z873,Z3739,Z873,Z873⟩,⟨Z1537,Z4123,Z1537,Z1537⟩,Z2237,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2853,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3817,Z933,Z933⟩,⟨Z1573,(R Z4143 u56 56),Z1573,Z1573⟩,Z2264⟩,⟨⟨Z368,Z3172,Z368,Z368⟩,⟨(R u6 Z1074 6),Z3951,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2377⟩,⟨⟨Z572,Z3320,Z572,Z572⟩,⟨(R Z1343 u25 25),Z4015,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1883,Z2487⟩,⟨⟨(R u71 Z732 71),Z3575,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4079,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2061,Z2703⟩⟩,⟨⟨⟨Z161,Z2901,Z161,Z161⟩,⟨Z974,Z3875,Z974,Z974⟩,⟨Z1610,Z4159,Z1610,Z1610⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z443,(R u59 Z3228 59),Z443,Z443⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2409⟩,⟨⟨Z609,Z3378,Z609,Z609⟩,⟨Z1381,Z4031,Z1381,Z1381⟩,(R u6 Z1921 6),(R u59 Z2599 59)⟩,⟨⟨Z778,Z3619,Z778,Z778⟩,⟨Z1497,Z4095,Z1497,Z1497⟩,Z2161,Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z3908,Z999,Z999⟩,Z1635,Z2330⟩,⟨⟨Z478,Z3268,Z478,Z478⟩,⟨Z1163,Z3983,Z1163,Z1163⟩,Z1826,Z2430⟩,⟨⟨(R u6 Z644 6),Z3439,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1403,Z4047,Z1403,Z1403⟩,Z1958,Z2655⟩,⟨⟨Z847,Z3708,Z847,Z847⟩,⟨Z1523,Z4111,Z1523,Z1523⟩,Z2224,Z2790⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u59 Z3057 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3930,Z1039,Z1039⟩,Z1698,Z2357⟩,⟨⟨Z528,Z3299,Z528,Z528⟩,⟨Z1212,Z3999,Z1212,Z1212⟩,Z1848,Z2465⟩,⟨⟨Z682,Z3509,Z682,Z682⟩,⟨Z1421,Z4063,Z1421,Z1421⟩,Z2005,Z2683⟩,⟨⟨Z892,Z3758,Z892,Z892⟩,⟨Z1544,Z4127,Z1544,Z1544⟩,Z2241,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2838,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3775,Z898,Z898⟩,⟨Z1561,Z4132,Z1561,Z1561⟩,Z2252⟩,⟨⟨(R u71 Z313 71),(R u122 Z3089 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2362⟩,⟨⟨Z554,Z3307,Z554,Z554⟩,⟨Z1286,Z4004,Z1286,Z1286⟩,Z1854,Z2472⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1427,Z4068,Z1427,Z1427⟩,(R Z2035 u56 56),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3858,Z945,Z945⟩,⟨Z1581,Z4148,Z1581,Z1581⟩,Z2269⟩,⟨⟨(R u65 Z399 65),(R (R Z3181 u58 58) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3956,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2382⟩,⟨⟨Z578,Z3335,Z578,Z578⟩,⟨(R (R Z1370 u89 89) u123 123),Z4020,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1892,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,⟨Z1481,Z4084,Z1481,Z1481⟩,Z2135,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨Z188,Z2907,Z188,Z188⟩,⟨Z979,Z3880,Z979,Z979⟩,⟨Z1617,(R Z4164 u56 56),Z1617,Z1617⟩,Z2304⟩,⟨⟨Z454,Z3246,Z454,Z454⟩,⟨(R u71 Z1139 71),(R Z3972 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,Z2414⟩,⟨⟨Z618,Z3386,Z618,Z618⟩,⟨Z1387,Z4036,Z1387,Z1387⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨Z789,Z3635,Z789,Z789⟩,⟨Z1510,Z4100,Z1510,Z1510⟩,(R Z2192 u41 41),Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u59 (R u57 Z3000 57) 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3916,Z1004,Z1004⟩,Z1640,Z2336⟩,⟨⟨Z507,Z3277,Z507,Z507⟩,⟨Z1190,Z3988,Z1190,Z1190⟩,Z1832,Z2439⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1408,Z4052,Z1408,Z1408⟩,(R u7 Z1977 7),Z2663⟩,⟨⟨Z856,Z3716,Z856,Z856⟩,⟨Z1530,Z4116,Z1530,Z1530⟩,Z2229,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,Z3782,Z923,Z923⟩,⟨Z1565,(R Z4136 u56 56),Z1565,Z1565⟩,Z2256⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3093 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3944,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,Z2367⟩,⟨⟨Z560,Z3311,Z560,Z560⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4008 u56 56),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1866,Z2479⟩,⟨⟨(R u71 Z720 71),Z3563,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4072,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2045,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2891,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3862,Z951,Z951⟩,⟨Z1585,Z4152,Z1585,Z1585⟩,Z2273⟩,⟨⟨Z424,(R u122 Z3197 122),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3960,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2386⟩,⟨⟨Z586,Z3351,Z586,Z586⟩,⟨(R (R Z1374 u89 89) u123 123),Z4024,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1902 u69 69),(R Z2567 u58 58)⟩,⟨⟨Z761,Z3610,Z761,Z761⟩,⟨Z1487,Z4088,Z1487,Z1487⟩,(R (R Z2142 u41 41) u58 58),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2911,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3898,Z983,Z983⟩,Z1624,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z463,(R (R Z3259 u123 123) u125 125),Z463,Z463⟩,⟨(R u71 Z1148 71),Z3976,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,Z2419⟩,⟨⟨(R Z627 u69 69),Z3422,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1391,Z4040,Z1391,Z1391⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3658,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1514,Z4104,Z1514,Z1514⟩,Z2214,Z2781⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u59 (R u57 Z3010 57) 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3922,Z1022,Z1022⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨Z516,Z3292,Z516,Z516⟩,⟨Z1196,Z3992,Z1196,Z1196⟩,Z1837,Z2456⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1413,Z4056,Z1413,Z1413⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨Z866,Z3733,Z866,Z866⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,Z2234,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2847,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3805,Z928,Z928⟩,⟨Z1570,Z4140,Z1570,Z1570⟩,Z2260⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3098,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3948,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2372⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨(R u122 Z1310 122),Z4012,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1879,Z2484⟩,⟨⟨(R u71 Z727 71),Z3569,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4076,Z1457,Z1457⟩,Z2054,Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z3868,Z970,Z970⟩,⟨Z1607,Z4156,Z1607,Z1607⟩,Z2280⟩,⟨⟨Z434,Z3211,Z434,Z434⟩,⟨Z1105,Z3964,Z1105,Z1105⟩,Z1780,Z2392⟩,⟨⟨(R Z601 u5 5),Z3373,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1378,(R Z4028 u56 56),Z1378,Z1378⟩,(R u6 Z1912 6),(R u122 Z2584 122)⟩,⟨⟨Z772,Z3616,Z772,Z772⟩,⟨Z1493,Z4092,Z1493,Z1493⟩,(R u122 Z2157 122),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3904,Z988,Z988⟩,Z1628,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z472,Z3264,Z472,Z472⟩,⟨(R u71 Z1155 71),Z3980,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1823,Z2424⟩,⟨⟨(R u6 Z638 6),Z3433,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,(R Z4044 u56 56),Z1395,Z1395⟩,(R u70 Z1950 70),Z2649⟩,⟨⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1519,Z4108,Z1519,Z1519⟩,(R Z2221 u123 123),Z2786⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3014 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3927,Z1034,Z1034⟩,Z1693,Z2351⟩,⟨⟨Z525,Z3296,Z525,Z525⟩,⟨Z1204,Z3996,Z1204,Z1204⟩,Z1843,Z2461⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1418,Z4060,Z1418,Z1418⟩,(R u71 Z2002 71),Z2680⟩,⟨⟨Z875,Z3746,Z875,Z875⟩,⟨Z1538,Z4124,Z1538,Z1538⟩,Z2238,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3818,Z935,Z935⟩,⟨Z1575,Z4144,Z1575,Z1575⟩,Z2265⟩,⟨⟨(R u1 Z370 1),Z3173,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3952,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,Z2378⟩,⟨⟨Z574,Z3321,Z574,Z574⟩,⟨Z1353,Z4016,Z1353,Z1353⟩,Z1884,Z2541⟩,⟨⟨Z735,Z3582,Z735,Z735⟩,⟨(R (R Z1477 u89 89) u125 125),Z4080,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2062,Z2704⟩⟩,⟨⟨⟨Z162,Z2902,Z162,Z162⟩,⟨Z975,Z3876,Z975,Z975⟩,⟨Z1611,Z4160,Z1611,Z1611⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z446,(R u59 Z3229 59),Z446,Z446⟩,⟨(R u7 Z1118 7),Z3968,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,Z2410⟩,⟨⟨Z610,Z3380,Z610,Z610⟩,⟨Z1382,Z4032,Z1382,Z1382⟩,(R u6 Z1923 6),(R u59 Z2611 59)⟩,⟨⟨Z781,Z3620,Z781,Z781⟩,⟨Z1499,Z4096,Z1499,Z1499⟩,(R u122 Z2162 122),Z2760⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z3909,Z1000,Z1000⟩,Z1636,Z2332⟩,⟨⟨Z500,Z3270,Z500,Z500⟩,⟨Z1165,Z3984,Z1165,Z1165⟩,Z1827,Z2432⟩,⟨⟨(R u6 Z647 6),Z3441,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1404,Z4048,Z1404,Z1404⟩,(R u7 Z1962 7),Z2656⟩,⟨⟨Z849,Z3710,Z849,Z849⟩,⟨Z1525,Z4112,Z1525,Z1525⟩,Z2225,Z2791⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 Z3058 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,(R Z3932 u56 56),Z1041,Z1041⟩,Z1699,Z2358⟩,⟨⟨Z550,Z3300,Z550,Z550⟩,⟨Z1213,Z4000,Z1213,Z1213⟩,Z1849,Z2466⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨Z1422,Z4064,Z1422,Z1422⟩,Z2011,Z2684⟩,⟨⟨Z894,Z3759,Z894,Z894⟩,⟨Z1547,(R Z4128 u56 56),Z1547,Z1547⟩,Z2242,Z2834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
