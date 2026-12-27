import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1217555 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3408169) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 6107619411) (lf 62129722662989)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 69823350956063) (lf 14564368537) (lf 132507192074449)) (node (node (lf 30239321546787) (lf 1785946) (lf 30239321546787) (lf 30239321546787)) (lf 125908377215173) (lf 105784551419033653416149022) (lf 14093889002893308969022))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 15906513101) (lf 130857454854342)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 121510599237829) (lf 132507057823917)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 35738356260897) (lf 53332555817045) (lf 974947)) (node (node (lf 127005875298467) (lf 131954281152576) (lf 127005875298467) (lf 127005875298467)) (lf 12027736546106405347394) (lf 9371954918371161194702) (lf 3162371))) (node (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (lf 864788446912544936) (lf 14966989007) (lf 132506789404901)) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526441) (lf 103367511405016791359471638) (lf 69826572574799)) (node (node (lf 1008894837821505688) (lf 139649252048936) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 869299194305118384) (lf 105181121531399715726917660) (lf 7986798679)) (node (node (lf 101716705222821) (lf 125358553464916) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453641) (lf 123710025179345) (lf 3227913))) (node (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (lf 93091568007182266614972436) (lf 12396644407632502292552) (lf 15638012073)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 48934106505241) (lf 131407411994831)) (node (node (lf 55528894308389) (lf 105565330604086) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715075) (lf 9298154428528259072156) (lf 139654890078426)) (node (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 7181492323) (lf 3326231)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 100615582834835) (lf 3391835) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168998) (lf 6107586579) (lf 68726792429645)) (node (node (lf 6375596055) (lf 100065759117336) (lf 6375596055) (lf 6375596055)) (lf 11732696719620923834398) (lf 14564270233) (lf 132507057856689)) (node (node (lf 56628540153895) (lf 1917034) (lf 56628540153895) (lf 56628540153895)) (lf 1026937276696404162) (lf 123710025195679) (lf 14093884494345342271550))) (node (node (node (lf 148439304618014) (lf 3244349) (lf 148439304618014) (lf 148439304618014)) (lf 62126769446959) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 84628054252200188107210772) (lf 3424613) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974313) (lf 120960776315076) (lf 139104127590573)) (node (node (lf 35736342732825) (lf 1376296) (lf 35736342732825) (lf 35736342732825)) (lf 96718788228421268288241696) (lf 51133398294605) (lf 811059)) (node (node (lf 1035927981128999074) (lf 117661166649416) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 127008023060679) (lf 1843297) (lf 3227907))) (node (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 16040714443) (lf 16175145191)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 119311441649815) (lf 69826438324303)) (node (node (lf 2617548835) (lf 109963242962996) (lf 2617548835) (lf 2617548835)) (lf 869298094524989600) (lf 121510733455565) (lf 1900760)) (node (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 123709890961569) (lf 3260685))) (node (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (lf 101716973625493) (lf 132506252353743) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 53332287234073) (lf 9372026984762366017742)) (node (node (lf 125905424130211) (lf 119858981978166) (lf 125905424130211) (lf 125905424130211)) (lf 46734412161093) (lf 69825498701915) (lf 14020102025498824900700)) (node (node (lf 7315267629) (lf 139652607492186) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 7181459491) (lf 3473689)))) (node (node (node (node (lf 145140367032329) (lf 3391797) (lf 145140367032329) (lf 145140367032329)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 108203214782563847118798918)) (node (node (lf 118208171532435) (lf 3342685) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 46734814781461) (lf 139104396091627)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 12765570287955625001034) (lf 8892402629997261095088)) (node (node (lf 10847144907794660253730) (lf 109964048269376) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 47833655337027) (lf 140202833862863) (lf 70927023841345))) (node (node (node (lf 13825851550) (lf 3244351) (lf 13825851550) (lf 13825851550)) (lf 62126769446953) (lf 7449747535) (lf 57731273498665)) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (lf 12953526455) (lf 1761367) (lf 9298226494919463764140)) (node (node (lf 10625612834976808796184) (lf 117659019165736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691421873) (lf 53332555767885) (lf 8389566549)) (node (node (lf 22542605918217) (lf 126457259802696) (lf 22542605918217) (lf 22542605918217)) (lf 127008023109831) (lf 53332555800657) (lf 3416479))) (node (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 8781650092566125297862) (lf 15638257833)) (node (node (lf 87421711769747) (lf 3506545) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 118761685827734) (lf 110621361574202983892762670)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 139103322218709) (lf 15571026104)) (node (node (lf 8560118009301034107016) (lf 125358687682646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 1013431976714764448) (lf 3211535))) (node (node (node (lf 954862087519248530) (lf 3391829) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366241058964) (lf 1080978823360118984) (lf 68727060930667)) (node (node (lf 12684894365) (lf 3473789) (lf 12684894365) (lf 12684894365)) (lf 1135012671898681500) (lf 119311441764505) (lf 1974385)) (node (node (lf 125906229469349) (lf 128655075131446) (lf 125906229469349) (lf 125906229469349)) (lf 11953868503918762827842) (lf 69825498701903) (lf 14020088509751603462204)) (node (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 58829979607107) (lf 107598678076773038304280644) (lf 3244315)))) (node (node (node (node (lf 13423149193) (lf 3522869) (lf 13423149193) (lf 13423149193)) (lf 16040452267) (lf 14832738507) (lf 108203214782563297027211302)) (node (node (lf 963857191877664914) (lf 3408225) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953558569) (lf 102762974726248130400632852) (lf 130307900350669)) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (lf 1144019871287591070) (lf 14967070923) (lf 974965)) (node (node (lf 127005338443943) (lf 123158187999296) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 140202699612367) (lf 70926889525345))) (node (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 7449731143) (lf 62129454227529)) (node (node (lf 101715631349909) (lf 3506535) (lf 101715631349909) (lf 101715631349909)) (lf 12953526453) (lf 52232641470535) (lf 62129856929839)) (node (node (lf 123705863938201) (lf 126455112319016) (lf 123705863938201) (lf 123705863938201)) (lf 106115557171377) (lf 68725987057693) (lf 7852433461)) (node (node (lf 89464347826477860678565896) (lf 139651399532616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1035945575865442498) (lf 106390194929471084095537184) (lf 3547567))) (node (node (node (lf 10182981059645553156114) (lf 3424585) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 33538661720085) (lf 53331750395977) (lf 15638241481)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 11658630518499183001628) (lf 48934106603593) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 131953475846196) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 139103053717709) (lf 2072795)) (node (node (lf 129204227498147) (lf 138552827412566) (lf 129204227498147) (lf 129204227498147)) (lf 119311039013061) (lf 6913040483) (lf 3424531))) (node (node (node (lf 30238650343447) (lf 3539285) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407855654) (lf 5839167571) (lf 59930565189677)) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (lf 35738356211759) (lf 14564384921) (lf 111225898279995991730552880)) (node (node (lf 1026919682362613922) (lf 1572928) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 117111747289283) (lf 69825364451407) (lf 139104060407996)) (node (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 107598678076771388835266596) (lf 3227941))))) (node (node (node (node (node (lf 141841429446674) (lf 3424553) (lf 141841429446674) (lf 141841429446674)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 129757943210180)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 5839151171) (lf 62129722662957)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 15101272265) (lf 132507192074417)) (node (node (lf 56627600613411) (lf 1835104) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 123710025195735) (lf 14093889002893308837950))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 14832738501) (lf 130857454854310)) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (lf 31339638497305) (lf 121510599237781) (lf 139104396091597)) (node (node (lf 35736342749209) (lf 139648178307096) (lf 35736342749209) (lf 35736342749209)) (lf 35738356162593) (lf 53332555817037) (lf 974931)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 12027736550504854511682) (lf 9371954918371161194654) (lf 3187075))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 16040730831) (lf 15638257893)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953526425) (lf 103367511432038939215052822) (lf 69826572574767)) (node (node (lf 1008911880453079196) (lf 100067638165556) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 869299194305118368) (lf 123709890978005) (lf 7986798647)) (node (node (lf 128104984289445) (lf 126458065109076) (lf 128104984289445) (lf 128104984289445)) (lf 48933703852101) (lf 123710025179297) (lf 3178765))) (node (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (lf 93091568025196665124454420) (lf 12396716465226540220488) (lf 8855486620552901755048)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 53332287332425) (lf 131407411994799)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128323) (lf 9298167940976408625308) (lf 2072701)) (node (node (lf 3288703019) (lf 128657491050586) (lf 3288703019) (lf 3288703019)) (lf 8560262138234951729288) (lf 6913024067) (lf 3375385)))) (node (node (node (node (lf 13020446866) (lf 3244331) (lf 13020446866) (lf 13020446866)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 1892455)) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 1744981) (lf 68726792429613)) (node (node (lf 6375858207) (lf 1245208) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 8265118743802991411352) (lf 132506789224625)) (node (node (lf 56628540137507) (lf 1966192) (lf 56628540137507) (lf 56628540137507)) (lf 1026937276964839618) (lf 123710025162959) (lf 140203706269886))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 5436465227) (lf 1908841)) (node (node (lf 84628054252196339615170568) (lf 3457381) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107974297) (lf 120960776315028) (lf 9298240007368016167116)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 96718788228421268019740704) (lf 68725718605909) (lf 679987)) (node (node (lf 1035927981531652258) (lf 119860189937736) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 118211393151171) (lf 53332690051153) (lf 3260675))) (node (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 14966972615) (lf 132506789404873)) (node (node (lf 50029859676187) (lf 3441009) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977645) (lf 122609976533143) (lf 69826438324271)) (node (node (lf 3422855203) (lf 116560312827956) (lf 3422855203) (lf 3422855203)) (lf 1597507) (lf 139103053766869) (lf 1900728)) (node (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527523827993837576) (lf 123709622460577) (lf 3293453))) (node (node (node (lf 117110136348821) (lf 3260753) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 132506252353741) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 123709622509781) (lf 9372026984762366017710)) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (lf 55530505183301) (lf 53332690001999) (lf 14020102025498824900668)) (node (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 50032947060803) (lf 1876069) (lf 3490073)))) (node (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 108203214782563847118798886)) (node (node (lf 118209782145171) (lf 3277151) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 51132995510293) (lf 132507057873101)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 864796144030826654) (lf 12765570287955625000986) (lf 1085498367919390896)) (node (node (lf 100616656707747) (lf 116561118134336) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 122610245099727) (lf 70927023743073))) (node (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (lf 11215908654132681343016) (lf 5302214727) (lf 62129454243913)) (node (node (lf 101715094462613) (lf 3408231) (lf 101715094462613) (lf 101715094462613)) (lf 12416639145) (lf 48934106587207) (lf 1957999)) (node (node (lf 10625756950164884652056) (lf 119858042454056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115691421857) (lf 68725987057749) (lf 8389566517)) (node (node (lf 89464347826477860678582308) (lf 128656283091016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 963883583378350274) (lf 53332555800609) (lf 3449251))) (node (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (lf 31339638579237) (lf 1712209) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311901) (lf 122060220711062) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 125356405981236) (lf 93469629776035) (lf 93469629776035)) (lf 97322144410151951708749891) (lf 123709890928797) (lf 15571026104)) (node (node (lf 58827026571307) (lf 126458199326806) (lf 58827026571307) (lf 58827026571307)) (lf 128106595147973) (lf 1013431976714698912) (lf 3244303))) (node (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 1080987069898670284) (lf 62129722712109)) (node (node (lf 14832378013) (lf 3506557) (lf 14832378013) (lf 14832378013)) (lf 1135012671898615964) (lf 123709622509769) (lf 70926084202545)) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (lf 11953940565911115702338) (lf 69825498701855) (lf 114852675792886373586534460)) (node (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 12175256455500821782594) (lf 107598678076773038304280612) (lf 3277083)))) (node (node (node (node (lf 630829) (lf 3359031) (lf 630829) (lf 630829)) (lf 12819226791) (lf 15906480331) (lf 131407277777063)) (node (node (lf 963870386017198226) (lf 3440993) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953558553) (lf 102762974708232082422267924) (lf 130307900350637)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 1144019320927797406) (lf 14967070875) (lf 958563)) (node (node (lf 127005875314855) (lf 125357211287616) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883331) (lf 140202699612319) (lf 70926889525313))) (node (node (node (lf 5570224147) (lf 3440961) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 7449862223) (lf 62129454227497)) (node (node (lf 119307817394325) (lf 3539303) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 47834326425623) (lf 69826572574823)) (node (node (lf 123708011454621) (lf 128654135607336) (lf 123708011454621) (lf 123708011454621)) (lf 106115557171361) (lf 68725718556749) (lf 8523800679)) (node (node (lf 97318121824421) (lf 117661971955796) (lf 97318121824421) (lf 97318121824421)) (lf 1646665) (lf 106390194929471084095471648) (lf 3383707))) (node (node (node (lf 10182981059645553180693) (lf 3457353) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 93089501971846011145191444) (lf 62127843418185) (lf 15638241449)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 11658900736126696652828) (lf 48934106603545) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 111063963566275) (lf 139103053717661) (lf 2089195)) (node (node (lf 128654538801323) (lf 139652339056726) (lf 128654538801323) (lf 128654538801323)) (lf 128107132035269) (lf 7181475939) (lf 3522835))) (node (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407855638) (lf 6107603027) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356211743) (lf 123709622493385) (lf 111225898279994892218925104)) (node (node (lf 1026919682631049378) (lf 1638472) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 125907840311491) (lf 69825364451359) (lf 2089087)) (node (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 107598678076773038304034852) (lf 3309861))))) (node (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 129757943210148)) (node (node (lf 10256632915856673923090) (lf 3539287) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 101717107859607) (lf 5839151123) (lf 68727060930637)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 123709622395033) (lf 132507191877809)) (node (node (lf 30239724216359) (lf 1867876) (lf 30239724216359) (lf 30239724216359)) (lf 954875284611965122) (lf 123710025195727) (lf 14093889002892771967038))) (node (node (node (lf 13691617436) (lf 3522871) (lf 13691617436) (lf 13691617436)) (lf 35737416622121) (lf 15906480325) (lf 127558852591782)) (node (node (lf 84626873552489231146975240) (lf 3375461) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953443865) (lf 119311307415701) (lf 139104396091565)) (node (node (lf 53328528793625) (lf 98967321215016) (lf 53328528793625) (lf 53328528793625)) (lf 70922862469153) (lf 68725987057755) (lf 974899)) (node (node (lf 819750800968704162) (lf 139650862661696) (lf 819750800968704162) (lf 819750800968704162)) (lf 127007083520195) (lf 9371954918370892693662) (lf 3195139))) (node (node (node (lf 10403111059) (lf 3391811) (lf 10403111059) (lf 10403111059)) (lf 1080969475564880044) (lf 13893198023) (lf 128108608659657)) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 122610110881991) (lf 69826438324327)) (node (node (lf 1008911880453079192) (lf 1474612) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 869299194305052832) (lf 123709890977997) (lf 7986667575)) (node (node (lf 128105521160357) (lf 128657088397396) (lf 128105521160357) (lf 128105521160357)) (lf 44535120437257) (lf 123710025113761) (lf 3195149))) (node (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025198314593222676) (lf 12396716473473078771788) (lf 1925227)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 53332287332377) (lf 140203773452495)) (node (node (lf 10773132750418941878306) (lf 116560447045686) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 55530505150531) (lf 1826911) (lf 70926889492573)) (node (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 6913024035) (lf 3408153)))) (node (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (lf 101167352037526) (lf 51133264076883) (lf 110016382146554406048989228)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 1794139) (lf 1085498367919587536)) (node (node (lf 56628540203047) (lf 2064508) (lf 56628540203047) (lf 56628540203047)) (lf 1026937276964864197) (lf 140202833862871) (lf 70927023841393))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 5436465223) (lf 62129454243941)) (node (node (lf 84628054252200188107210760) (lf 3506533) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639157) (lf 118761551593620) (lf 9298240007368016167084)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228420168508112928) (lf 51133398294557) (lf 13651122103079349665842)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 127007486173379) (lf 53332690051105) (lf 3326211))) (node (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 16040714439) (lf 132506789404841)) (node (node (lf 50029725442067) (lf 3457393) (lf 50029725442067) (lf 50029725442067)) (lf 35738221977629) (lf 122060287959238) (lf 69826438291535)) (node (node (lf 3422871587) (lf 117659824472116) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 121510733455517) (lf 1769656)) (node (node (lf 8560118005452542083208) (lf 119861129461846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485877768) (lf 1013431976714764496) (lf 3326221))) (node (node (node (lf 810733705035423890) (lf 3342673) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366442524820) (lf 132506252353737) (lf 1941613)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 864795044384964764) (lf 119311441764553) (lf 9372026984762365821102)) (node (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (lf 55531042054213) (lf 69825498701911) (lf 14020102025498824769596)) (node (node (lf 7315365933) (lf 126458870415456) (lf 7315365933) (lf 7315365933)) (lf 58829979623499) (lf 59930162520133) (lf 3522841)))) (node (node (node (node (lf 11275534473) (lf 3473717) (lf 11275534473) (lf 11275534473)) (lf 11745452199) (lf 14027432139) (lf 108203214755541699262988326)) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 102762974726248130400632900) (lf 132507057873069)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 1144019871287656622) (lf 12765561280206010400794) (lf 1085498367650955440)) (node (node (lf 127004935774371) (lf 117660629778496) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 140202699612375) (lf 70927023743041))) (node (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 6375989323) (lf 62129454243881)) (node (node (lf 119307280507029) (lf 3424615) (lf 119307280507029) (lf 119307280507029)) (lf 12416639129) (lf 52232775721031) (lf 62129856929895)) (node (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389105) (lf 53332555767837) (lf 7852564565)) (node (node (lf 89464347826474012186542088) (lf 131954818023496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1035941177416278210) (lf 53332555735073) (lf 3482023))) (node (node (node (lf 46732801155093) (lf 3375433) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 53331750412361) (lf 16175145189)) (node (node (lf 120407060603027) (lf 3359091) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 1777753) (lf 132507192090799)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 139103322218701) (lf 2089213)) (node (node (lf 1342097980676988962) (lf 128657222615126) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119311039013063) (lf 1013431976446263456) (lf 3260687))) (node (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 1080987069898670280) (lf 68726792478821)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 1135011022027194524) (lf 15101272279) (lf 111225898279995991999184976)) (node (node (lf 810742502202319010) (lf 138550679928886) (lf 810742502202319010) (lf 810742502202319010)) (lf 117111478853827) (lf 52232909938767) (lf 16980484285)) (node (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 107598382910851810972958756) (lf 3277089)))) (node (node (node (node (lf 147339658756124) (lf 3408183) (lf 147339658756124) (lf 147339658756124)) (lf 16040452263) (lf 14027432133) (lf 128108608413863)) (node (node (lf 963870386419851410) (lf 3473761) (lf 963870386419851410) (lf 963870386419851410)) (lf 31339772715033) (lf 102762974726246480931749908) (lf 139104396091621)) (node (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (lf 1581121) (lf 999920078253801626) (lf 958547)) (node (node (lf 100617059360931) (lf 126456722931776) (lf 100617059360931) (lf 100617059360931)) (lf 56630687948871) (lf 140202699579599) (lf 70926889394241))) (node (node (node (lf 3422773267) (lf 3473729) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 14027448523) (lf 57731139051561)) (node (node (lf 119309428007061) (lf 3359083) (lf 119309428007061) (lf 119309428007061)) (lf 12416622761) (lf 103367511432038939215151174) (lf 62129856897103)) (node (node (lf 123708011454617) (lf 131952670539816) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 68725718556701) (lf 8523800663)) (node (node (lf 101716168335525) (lf 119860995244116) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453701) (lf 106390194929471083827036192) (lf 3178761))) (node (node (node (lf 99516071190675) (lf 3490121) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593337380) (lf 62128917192781) (lf 16175145161)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 11658900734476825231388) (lf 53332287348809) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 139650057355316) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 8265136760400524181660) (lf 2089179)) (node (node (lf 128654404575394) (lf 123159932829786) (lf 128654404575394) (lf 128654404575394)) (lf 128107668906181) (lf 6778806339) (lf 3227925))) (node (node (node (lf 47832447000599) (lf 3408215) (lf 47832447000599) (lf 47832447000599)) (lf 93696104703966975552176150) (lf 5704933443) (lf 68726792478765)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 69823350956087) (lf 15101272277) (lf 132507192107241)) (node (node (lf 1026919682631073957) (lf 1736788) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125908377182403) (lf 69825364418639) (lf 69826438225983)) (node (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 130307766132933) (lf 3227943))))) (node (node (node (node (node (lf 1597587) (lf 3506473) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 127558718357668)) (node (node (lf 10256777044239291965458) (lf 3359067) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 105015642742935) (lf 6107586627) (lf 68727060930605)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 11732417495893667069982) (lf 15101272217) (lf 132507057856721)) (node (node (lf 56628003282983) (lf 1884262) (lf 56628003282983) (lf 56628003282983)) (lf 1026932878649893058) (lf 140202833862875) (lf 115457138711701987074490430))) (node (node (node (lf 647199) (lf 3178813) (lf 647199) (lf 647199)) (lf 62125695688745) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 84628054144109948558278664) (lf 3391845) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288719541) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 53330676293663) (lf 100066832859176) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228421268288241712) (lf 53332555816989) (lf 811091)) (node (node (lf 1035923583082487970) (lf 116561655005256) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 127007486189767) (lf 9371950412022486253726) (lf 3219847))) (node (node (node (lf 84672462880915) (lf 3178821) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 14966972619) (lf 128108608659625)) (node (node (lf 7969822190145161560200) (lf 3375473) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084382990303170461848) (lf 122610110881943) (lf 61030076833839)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (lf 869299194036617376) (lf 123709890977949) (lf 15638143161)) (node (node (lf 101716705222793) (lf 131955623329876) (lf 101716705222793) (lf 101716705222793)) (lf 48933166948361) (lf 123709890961617) (lf 3244301))) (node (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 132505178595533) (lf 61030211084363)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 139101174472861) (lf 48933972287513) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 117659958689846) (lf 99517145063587) (lf 99517145063587)) (lf 55531042021443) (lf 53332690034775) (lf 68726792364093)) (node (node (lf 4094042157) (lf 138553095848026) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 7181459523) (lf 3424537)))) (node (node (node (node (lf 145138219417609) (lf 3375413) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 118209782161559) (lf 3277149) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 48933972369429) (lf 132507057873125)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 52233044189211) (lf 1085498367919587504)) (node (node (lf 10846928735012546469922) (lf 2080894) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1630279) (lf 123710025162911) (lf 70927023841377))) (node (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 6376005711) (lf 57731273498697)) (node (node (lf 84628054252200188107194376) (lf 3539301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719529) (lf 120960574849172) (lf 9298240007368015970476)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421881) (lf 68725718605853) (lf 8389566565)) (node (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 70925010329633) (lf 3350935))) (node (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 16040845519) (lf 15638257865)) (node (node (lf 1270031589472165906) (lf 3482023) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 68723839311925) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 87650737709102135901454371) (lf 119858847760436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5033730115) (lf 123709890928845) (lf 15571026104)) (node (node (lf 8560118009301034123400) (lf 123159664394326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485861384) (lf 8302034753247350751392) (lf 3162383))) (node (node (node (lf 954848893111279762) (lf 3375445) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167217803412) (lf 1008921229322191048) (lf 62129722712165)) (node (node (lf 10805813397) (lf 3441021) (lf 10805813397) (lf 10805813397)) (lf 1135012671898681516) (lf 14564384981) (lf 9372022478413690945710)) (node (node (lf 99517413531813) (lf 126456051843126) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 53332690001951) (lf 14020102025498287898684)) (node (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 58829979639883) (lf 59930162274341) (lf 3162395)))) (node (node (node (node (lf 13423018121) (lf 3506485) (lf 13423018121) (lf 13423018121)) (lf 12819226795) (lf 13758980293) (lf 108203214782563847118569510)) (node (node (lf 819742003801809042) (lf 3375457) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772813337) (lf 102762089264516544363790356) (lf 139104127639781)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 1144019871287656606) (lf 14967087323) (lf 1085497268139327664)) (node (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 122610245099679) (lf 70927023611969))) (node (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 6375989319) (lf 57731273269289)) (node (node (lf 119307817394327) (lf 3457383) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 48934106488855) (lf 69826572574827)) (node (node (lf 106113677893785) (lf 125355600674856) (lf 106113677893785) (lf 106113677893785)) (lf 106115691389089) (lf 68725987057741) (lf 7852564533)) (node (node (lf 89464347826477860678582280) (lf 138551887888456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1035945575462789314) (lf 106390194929471084095537232) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 3408201) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 62128917192783) (lf 132506789388457)) (node (node (lf 86871888846994) (lf 3391859) (lf 86871888846994) (lf 86871888846994)) (lf 68723570810909) (lf 53332287348821) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 128654940913716) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 139103322218653) (lf 2072811)) (node (node (lf 96218878664867) (lf 131955757547606) (lf 96218878664867) (lf 96218878664867)) (lf 128106595147913) (lf 1013430876934635680) (lf 3326223))) (node (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 1080987069898653896) (lf 59930565189709)) (node (node (lf 14832345237) (lf 3359103) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 14564384969) (lf 111225898279995991999184944)) (node (node (lf 1026915284316102818) (lf 139650191573046) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 125907571876035) (lf 69825364451415) (lf 16980353213)) (node (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703115) (lf 107598678058756990325784612) (lf 3424547)))) (node (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 14832771277) (lf 131407143297191)) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 102762974726248130400518164) (lf 132507057823949)) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356260913) (lf 1810525) (lf 958515)) (node (node (lf 127005338427555) (lf 128655746220096) (lf 127005338427555) (lf 127005338427555)) (lf 12027664488512367419458) (lf 140202699579551) (lf 70926084087873))) (node (node (node (lf 82814444134824463330082835) (lf 3506497) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 14027448519) (lf 62129453998121)) (node (node (lf 101715631349897) (lf 3391851) (lf 101715631349897) (lf 101715631349897)) (lf 12416622745) (lf 103367511432038939215151126) (lf 62129856897071)) (node (node (lf 864779649745649816) (lf 138549740404776) (lf 864779649745649816) (lf 864779649745649816)) (lf 7121298999747529801888) (lf 105180088500219139439820828) (lf 8523800631)) (node (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (lf 40136939708425) (lf 106390194929469984315408416) (lf 3211529))) (node (node (node (lf 117108257235091) (lf 3539273) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593337364) (lf 62128917192777) (lf 16175145129)) (node (node (lf 4093911069) (lf 3539315) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 53332287348761) (lf 140203907735727)) (node (node (lf 55528357437477) (lf 1490998) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692867) (lf 9298167940976811278492) (lf 1925339)) (node (node (lf 128654538793122) (lf 125358956118106) (lf 128654538793122) (lf 128654538793122)) (lf 8560262142083443769540) (lf 6778806307) (lf 3277079))) (node (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407757334) (lf 5704933395) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 69823350956079) (lf 14564368585) (lf 132507192107217)) (node (node (lf 1368103) (lf 1753174) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 69825364418591) (lf 14093889002893308969054)) (node (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (lf 129207314784459) (lf 130307766132901) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p1217555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18445f3c8b711012e6e26e8b9a97cb2e543bf4be385ee0a225f0c6430c45233e16787330ed9233646788cc97bf117c1e44a8382e2191c303487790ee2a0c12f4bdd8cde2f525edc6bb07322f6657e877e97af01f414d887b05fa2e3413d4bd58bb617ca3e9c7d300512f4e359871297a32b242dc489f9142227a5e7c6710ed12f36097887b179716e45e4caf9112d2f1e35d877e978b29944744bc38eda05845e0c8f5103209725dfc6f511ef23dc5dec8f9118d2eee03480c697732c0c3b64bb796061dfa5dac2b501892ece35a8bb18bc218425d7c24704b92eb60248bac9633023c58c4bad86ba12b25d5c73702c229825d4c4f916152e9e0d786f6974b0ea432784f707c92e8e09785b8974301541304b9f8312184a5cec4e31737117c2db47b183121cb430987b111ad2e6613c8b9791fa207e471881e972b23f45c9c8e311692e4639a816104ba29ec5314b8f92021edc24a4b8d910622844114b8b90fa23b446b4b898e8211e41cc836d097a28dc24a4afb95f62de243dc74510f52e1e11881b6970b1ce45a7487b80fa12fa3ddc86f0e8a01f43dd887b097d2e0e11886f697030db424a4b7f88f212525bec6b70efd2c063cb8b0096f70af43a54b7988f212625bbc1a10c51210619487b98f7221025bac6c50c212dce2b6877e8f671ecc4544b71855a09aa5b7c45f0de92db63cf845f0df52dae1cc861496d31b143094b6786d617c25b2c36107220f2a5b1c4830f412d8633a876a96bf062430a4b5d88fa11fc5174b5b8bb619dc1b785f096b319243a5481b903623e43f147a591ce1e925abc12f065928ce519802896ab0e3c2604b53824e0bec1954aa780aa2a9a5a8c17f0c251f0e3e1801c969f11e45a6c05509312d2e1b685f08f472a242f847a18f461e825a4c39909792d1e1b68b458be22d0e455849487e30fc41f68a2e90c3239443042f186ae105c1c542ef85e2007c177426384c2098c14882c906912d060cd81ce951b0b9c5464b3f884210743014b3d8db6067c31142af855e0a2258ac3b116292cee069851c9673108c1c24b37812a00c259ac009075e2cce3108b318c4a1b6c0d24b2f93d613d44e84b2d88460e2a595c6db0e292ca64dc863d13fd2c9e151800d015d2c964ed84ef13952c8e123895e96432c7c4d8863d12712c7e31786311259141628285d4963b0b8c1364b1b8dae188258cc4f109a1192e3258622962f1c5c109870c90b7233c42d4b158db21882589c66d0c052c462b385b8961f07d40124b0d85fa1e02585c2bf0e992c2615f874a960f229435d87bb11ee1e22582c769160729e44744b018ada2bfe39f82fd0f052bf653784bc90ff238c43f4a4b949606d257dca3709792be647c887a95ef08c40dc4af594ca2292579c029060e20ce3ea88c310652bc61cc8610957f10bc55f47d784ee0caa3d7c0290f5e1f5a577cae30efd2bb655b83ce90e321c4476889895d70d541da4ae98e761b343bf4ae7855a1d3a572c69f004920263dc88089007238c4014ae394f22292570cad90ed92b7e5448a6295bb15c43c34adb8702180a55ac6a315692b663d9881295af1ecc4394ad58d76176430845fb8bb218522fac5f50e3617ea569c19b0c452b462b6873d0f052b3e4538800959b0ea43104acb8efe2b2653c8896958f086c0184ac58c921d22561c38f0c212b06156874c957f10c43bf4abd904e0b6a55dc2b90e99204647688109573160c2674ab790ae229e47688a6956b1a940124ab394561ffa3f5c8a10fd52ac632e87488c331b1430c4aaf903623e441b47ef91ca1fba556c66114f9127e3c1843b0f01125e24b871d093d2aae25e84390efd2aa61c18024954f11e424d4aa5855a0a2a402c815036a1ed63da880495471aa40124aa18ca22a7e160874a91d723b44754a9d89ea1d22524ca4911ed2a6e27b8748953328ac40747b18f6222ca54bc565099d2a562758a938b1a133a548c59709a52a3e3e886cf005120663dc8818951b0b940124a8b85520a323dbc7b710ed2a2624d88ab9156233c43a4a8784c22a1643b8a839142205a540c85714ff23b44384a7d857a1d3a53dca41102929e647c88f694ef14943b647fd91c21ff2132c2b10e95096e12d871f04c929d6158874c94e7190c3a4485d8f6e2172538c4ff0e9129be43f88e311f929b615c874a94d70ea4312485191c221422bac741090215d41ce84bc94d313b42684a67855a0a32532c8f91161298e39a836d0bed29862ec85f294bf141c3a64a5d85be009252dc47b0e5907fe27784ce83ab07fc0ea4a598c0e181421286a10049295e3038605084a0e12527c44d149d29562ed866f0cd5294e0ca86510c4929462ed86750cd122f647c88bc949f087c0184a4d8e660b3c3c8876a949722c4524c8f90ffd291e04180810319291641088b7919e22da0c6c18b031a287650e80029487012424c4a418f6a22aa51fc161126928f603e827a9477062413c4a37946e21ea51cc7b110e2126251bc7bb10dd28b60018163145928d620d802494671f443d3c01d0f4e1f12518c6b50c251e863d08002945f000c516c01d0f4223943e14a2b91f2206a514c02908c21f3c4728866944f19fc512c2cf0ed5288e1d484cc94430db44d64a1f8e821842200c40106b5287601487a511ce1f4250dc7d100511ece3d988ee9433023c2684a178336189250ac0690959) (ReplayFast.packedGroup 6 0x135c26e89a699bb29bc3bf4cdb87322fa266cc6550c09335e321865913611d4e161875299ab0a5451d4cd38bc21b1444388fb0efd334622683b2999f190c3104ccd8d3a180a665c2270df133262808cc7856a1d32662c073051532fe2808cbe9987193c3a44cc18a121d3265fc2c30e9932f615a874a9977221c47d40038006214a65cc53106de125265bc873111532d665a8cb713ba15dc4e74cb78ad215b44e64cb593ea276c2b389e89967110422583e49963117422b8a32995f01ac170826c995b01f42614cab92e219d44b64ca993ea14944f44ca782260502652c219043a054a651c19f0c5116ee09785ba96d3178439d8b68993f327c650ca0d0cea27fa64fca0d192e27fa64ecc0d193719d42f84c9992f22bfc4af4c978bb617c2605cc0b141219d44fd4c9588be00341e64b5f93fe250450389770bb21d0c5af45a3805616922d0c5a3005a1682649c11b013132465c6827c991f323c493829b1209323e15282991211302e338867f13f12fce48a807d12d12fae25680f709512e26049828a95ab001456a4b478042035a25dc4bb04f92b560328aaf84de09b40fa817694b713fc513c64f0e9d23e614f816104b923b627f88e58cb21d3a471c12f054a0cb2470caaf064d237e292898091bb057c53048db8f1a2fca46cc73514b5235e3188c0a91ab1cd45a348c38e622faa450c4d9171122363cd8a2691131e3c64748358c5a2b5230cc73b0c31007641a801c800720d400147e1906a1f82014c8c300511eb646187ac8f57230c3d5486b918621aa3d4c8e10f511fe647087f88fbb23843ee47c191c21f02417c8e5105d1f6647187d8829f238c0a7403f91c600fa443c8ed11ad0d4e4768352910723b444447d591f21f52421c8f9110d1f2642187c88fdb210c3f64845914222323fbc8a111051cb646f872c8fb7237439647d991b21cb23eac8d50e591f3646d872c86a721141a9414f8fee053a01fc7d9007d1f263ed803e80531f54014401d8f9a00723e3c7c700391eb63e4801c80071eb400147ab8f56000a3d4c7a9000522d63a188b497e718b45f94a5b8bb6296a419c6bb10652efe39e8bbe988f1d046234bd78e8a2f5a5c8c63d17212fd633f8bf498171cdc60548ab8e6a22aa602c5d918092d1e3178b46985f1c946174beb8c662faa5c4c7351711289e3978a26912b1ccc44a4c6f8e7e31ba61ac73f186931d63998c7498531e646144c318e8a30c2647c73d16e52b5639d8ad496c31cbc5b046198bc2186262ec2c518b9310e3168c42991b196c54f4c59858a31625d5c63117552d6e39a8b5a989f196462741d583c60752604c4171811322e611898096ab09fc13d817f0e562d543134c89825e0a841944c8791ee1e02642c13b0691320e22784410e29320638784430e2d31fe1de86f498fb1e3c4df4c7b86aa1892639c17f071e1892473ca7916f9204e4718812917f23b445f47d181d20d0a3e2c56d18c519ee63a86c900521f4447387c518e619f433d801c98f31a4c34a80248f9f1f3c0144bb187322ec263bc3cd079e0d341b94c758a720b5c3b64c738ed61da416b82d50a6e0072638c20b041209e2637c3050ae61e0a44ac05105ae097a3e5c01d112a1f2a636c7270be131ae338876a98d314944de45cb8b961c5a633c70f08421c525dfc78d08be2efc5b94c6582260d1a631c2470e8a01f414b827d171a130a630c8eb10f92b9657286f48f4b1e94001484b91c2212a62fc72b10f52126473884898bb1984284875098b723dc37b4c59802614240624c578a4a1da262ac07d1221062e3a1818b0bca184a419c6bd0d7e00a4419830898a719846274c518d8a1dfa627c4f70e9d31363f180ac989704340748140988f311c3084bbd8cb61d2a458cbbd1161312624089bc988f1c9c2604c458dee2b963b586ad91d623221bfc37f0c051a863508ae48d571aac01186ac86e317cc2fa85dd06e1310e2ec873b0d76184a620c19b051130fe31d8b82987b30f439f874513b530f64b3873d12ed30ee4af874512fd30e6503873d13a50c5e0d0828e862b0c5c0158314986f23bc44d85390eda037c2dc4c35860a30ce2bf8782986301f427084c0985f1ca4616cbef0f0122d630b855b916a238c47e87808aaf156c2ac80248aab15542ab802485db008401182ec9857047418c4c2988be1ad431986710de9309e26b8b7e984b09bc13580f500dd308e3ae898e984310842374c1f8f3a233a5a3c5d9168d307632f8b7a968b11ec2718b4491af235c3964c1b857a2512540c49515020f2a601c7430312300c3084c1986da25ea60bc59f0b3a00c260ac4e3170311ec5c04c1389ee2ac2608c7390e6e270252dc36d14b617c452088da981f1d24277897e981705846058baa981b17642ed8a00959f2b3c0da47cf91ca1f3a605ca7b04b930261ab8404980f13fc4d54c058c222bd42f84b8b8e5a2e2c25e47df89de12aa042c029010a1f5446187de9157125445585f697d31d045f44c03948a09e2600c24714792ffe33a876897fb08c437d4bfb8c5a17c25fcc7310cfe0db45fbc76915ae1252439c8e310e52fd639787990c721da43d985f29153238c45447e791c61f9a5f7cbef11fd2fce33f8ad5178a1da242cc8e310b113b62768a2297e323bc40f827a904b210c4124bef916e18425f6c007075e025c2694beb8bb219fc5a54be9897a)) (q (ReplayFast.packedGroup 6 0xbf41238bf1149936b631d85db0d6e17c45eecc3f10d3229c46444618e6e176c6d68bdc86e311841b888689bcf0b4c094832c98ff09ec6ef82fb0f9d2f8e45488130be62e9e394825c957f044c09f4a2d8d361a64135826f01ea009246dc5df04921f62433c15b145920363c0817f17c51fee39782d50d161daa1cfc5df0492221a119c78d0cfe1cbc2ec862d0e761aec11987810efe042c6f3839f0c22301446d88b31726103c45388eb119629843b586f501ce07ac3e18abf0f9d0e7e3c686bb0e7608cc3c08de70efe18b42ec867f0e5e0e7c46588c9115223ac53085f10ed21dac20780e703d637aa2d5c2ad05110e7e3c686bb0e7608cc3bf843718fe1e046f3810b0c5a176433f872f0dea1f3c3d7886710a60e7c2f88a4111e21da420585ab08c10e7e21b834d08120e7c2b6846084671aec31685d90f1a19fc39788fd11f623fc4548b9311d6233453085f118862e9c3b4876b0dee07ac0a4840f0402039c3d387cb101a1fec1198a4d02c931fe35d873b0c5a17643c6867f0e5e37a43bf88fd11fe22a44668c7f0be137a66f486bb0e7618b42ec878d0cfe1cbc46588c9118e22a44758a7914c217c43b4876b0f0207ac1b580e71bce37ae3d38de29bd31aec39d862d0bb21e3433f872f0dea1bdc22d83bd0be222945208a7911e21e043b4876b1bce378c07381e70f4d379e35d862d0f1a19fc1038203188622c437b4de5822a025a6f1c4371bc3042c50d4ddf84f6081c13e4ddd89060e442604ddb83360acc0e64dd98096092c12f4dd7859e0a8440988a90e5e096c12e805100961ca412485f30bee1a243458361145d32be6578a5c946317845184dd58bfe18042144dd38af22ba26e8c6d30c45373e2688dcd88962baa6e5c4fd14e937261ae84a89b8f098453d888e9b8b1c1c2eb4dc388f6144a6e0c23d0e252f66360839517b136fe0568dbd8fda22123edc7b70fb536ee1e98355070d36e62a184aa9a1b343468d4db78c762f726dac5d10bae11042384bdd82c22f72542ca85093536ce3bf8b7d0d7628026d8c5031a4d36be024849a9b5b29043e64dab82c206d2551c6c30f011a9e3538aa29b5315442554da78bc2221a449c01d10d9160633785f0805300a450d88930b0211ec3d383690a521252511c055093513ce2798a229b4b184439384bc9b0319243a74cff89d233fa425c45f09d2340c67785bd0a7236021b9c37310961f1a6d1c22d0df5368644d8c3719de1f0a6cfc6870ed5028643f88731a3a02845bc4ba7988619fc5d38a609adf21cc43f889f16f235bc68e4d9d854a04bc1954d9b8bca060c309484986ae105c1c3437190921e9c0af83708f831f043e34d999b1a0f226c8c3911b211fd609680e50b7104ce3fa81329b2f204c12f4d958a1223926c9c8eb10392fbe30286090cb20e1256ccad904bd0e5e366839717de2ba26c8c4830979363e11686870ded35fe0ff87df008235fa6c6caf910a9362e23c84bc9b13117c35d86f4874700341d14d878c9e2b32513c509144d2ed604784f917690e8e68d83cd06be0e8a6c2c4f71445360e42188969b0304945194d6589fe35926bfc4ef0fbe12a46bc806d06aa1474010875f088a10126bec68f0c0535ee00683ca826304c43fac0290fe906760ce82889af303ac021806c99ff00341e68cff079d35de3228acc9aeb104c3d34d73871e0f326b8c8b70c2d237634588dc9adf02842dc4c698a6631a26b6c107020202b2447c5d90c6217da29fc53f0f5a223a6b5c8f3113e16e2677c53719dd35a601a8485097d359e32a826488ab11542de4d65870212a201cc485007212fa6b1c37d0951358608085b89abf13e467b4d5d88fe013c24c4d5b916e1f326acc5d917212aae2be8aaa95fb15f457e8ae89a7315c469c4d578bb6255a6aac9590d7625526a9c9570d6e25626a8c053015d353e2ef85dd0f4935362b68d1c8b6b27b436289ee88fb205c3f587b7102a216c520805509ca00341b6847d164e16d41e74d4b999e0ebc52b43638f9e286c3e987a90f8614c41b14a97903a23ec13d878300e62a5a6a4c5931a8f0c2c0184d458a12349a6a1c47913b535063ea88a50be534fe27c8cc69a7b164c0184d3b876200c223ec36d0c7a12543938a628413081410481b286c711f41b184949a732afc2db4d37877a16f269ac36d0be934ce27b8cc29a631aec4ce4d2f933e1adc4d04d2d8bb62752695c2c305622422694c36d092d349e32c87489a4b0b0c6884d238a12330a690c4f707cd347e37b86f5044e32c268ec479097d346e00683ce9a331904302445d8d02117437a4d1782c217d268ac5e30bca2872689c6d30c41344627c874c8a6314d429887a68923098439384910bed343e0ab815d16b9343642d87e89a1729ec1304d0986da21cc24a4a8780aa2a1c5a64d07973a247a682c99b0c862672681c45f09d216da5a6c4e5169934062b2807303fd122624487a890a313a400687d3079a0f3c4288cff869a0e8a67ec45f0d6e1bd267dc4ef0e912eb645388110bee2eb41304cf989e233de04784ce99eb121c4434cf3830e060c50e4cf188a61c4a677c4590b6d33b6303860303ee05d259fcb3f08dd33ae047828a99d306245b44ce790c21f0a66bc6430caa335c22f8a0299cb21c424a4acb8d762b2c5ce4ce386ba05543034ce18012054452b4cdf99be26fc26c89ac99bf) (ReplayFast.packedGroup 6 0x1cbc33a85db16c217cc7a3c2c902aa09aa7a2c15102ed3d0e34187c29e831cfc17e85d90c6206242ad8612990f1adc6438c3e9e7f08943e74f3d8f2e14945828f3b8f2e15a457f4f3986b20ed279bc8fd16011efe29887be9e6b225c2de4f33890215dc5a44c478732311a798c73105a614f43b64f2f8e6214ec1b484949e5b0d7424e4f2b856a1d3a763c2291d8d3ca6321874a9c870a6c3988055059e091c7218a3c9e4f015412d4f2580f615fc25f4aab95f229e45554f238c7e2bde00682a515ed3c8639888fd11f621cc475849516271da41ae8b129e3f0b44193442f885e10ec37a4a3d85fa28f250bc647142d3c7631985e11dad3c6e53c87829e3309bc0208c249e2f04942dc4f1583d20c9a789c6750be5224e44984629e0719fc7814bf78ce21cc45fb4f11916e23fc4444cdb88f2336a787c12f17a13c3639a863916953c2e3988c290a6623244758bce9e13117c1b686f510d217c2783c5331e0b0db43978f038be2290447887689be31d0c6f84f01890232ec7464eff86061b0c3c34efd94f21b043bf4efb818e0314020809c9df31ea408387d29def01a42554ef58bee1ca41304ef387ca0ee41f34ef1847e1c3a777c65f1ddb0acc3a54eeb8cde19a225dc7450e5612ea774c95f131e33a44c44ee7851a3a041454ee58e761e02770c26f04d603d47704ee384de09ac302860701ea1094770c1f9004923163d788c49547080c5514e198ca229f26d2ca6515f2369425e84c30d9a1c9c24184851c3136965328af91b493b7e15e82bf00292e1626d8b84908b21144804edd843e0c6c01686ec9db71cbc76cc79b18893b5e2708cda969719bc5a5448989de12a2243c487091103a628e810d01d2035a27dc46d09f6173276ac1990c452d9e397868916cd237639788dc905f08f41a04307860e20bc3e14e878f02127c743820514353b4e73c824d0f5121c626b873900ae3b3c4388b789c8f091c3a287371c8d3b46123829304f13b3e09685350b713b3608c80989d9703d40364ba78e362e9a764c3dd16713b1e1178a329be30a546f84ec58aee1dfa761c0ed01ad3b0633f8a609d7f03bc1a24ebd81e605026f0c42f1bc13aee1368271057a05da75cc56d0b6d219e1678772886f0dbc1b388668413130421b84be8207061c1048612815301ec25f810301513ade0af8159145d3ad60ad824904c13ace03e80a89d6319747534eaf8a06330a544c05515113ab62818e509d57197c3a84ea98aee2df2544c7370c7a0db45448a849d4f140c3a442cb8596058c12d4ea58b2e133a751c22b02be06ca74bc00d1d2d3a8616b805104b52ba62be8ae89d3f083c1a34e9b89023a6a542c161150a1ca4531436186c217742fb4e9d82fe073274dc577097d3a6609780a89d2f0e4c1e54e958a66395c3958b4c9d2701cc17b828a9d2313f43a64e8f860228ca746c5770f053a2e2408567097d3a262998b7e9a9b1cf46a64ddb8ca2376a743c10102061e0a742c13f0ba93a0e27a850701313a0610d81a69cff1ccc11882cf188939f6156826e840f23ac41c4201840e080273dc14d02920972100c201064d39e6127847f110d39de01a8a2e9ceb0d7c5174b558e8a207c43f8b549ce7136c43d4e718e6214ac3b64e6f88f614ac24c4e6d846239ae22f86f882bb0b2c0ae825c9cd30b2c12e81e5064d1f2602787c88f831f040074e67907223ac46741918ffa0642732c2cf05fa091c14988fd1206204c40f87b904ba09e4731c1af1cc30b3c3c883269cbf1adc3c04e5d821e027272dc6510e9d39661b387a89caf0b3c39980550a66097c40988ef183d15ae2b58454969f197c163487780aa136c43b8b4e9cab1d343a4865b058d394e3cd867f0ee534a62738d288f7711ec39c84db169e15dc3dd447d80aa1ce423e481b8156206c13e4c638732318a728c65d0ea12a160b0863d1509393e3998ad90ed539360d286289c971b243e743058e7e0c1413d81090f05392601b80ce9b3f0b546cf482b8e7e0c1403c827a8f5b1eb44154e478bb22e2a722c53b0ed1390e54c825e9c8309bc19782709c7f0d3c1f94c9182fe324271ec82504f938ee1618a5e9ac315bc6b042d98f5a20ac16c44618c7611823d8c6b50bc21ec256ec6c115b938e6360857d0f0d2e6e2b38b9a81bf0cac06f832697b315f45ec4e3785fa09e271ac4f5157538ce27a874c9c6317742ef87a088fb058423e8260950b0db439c8a6304c21c9c5424e2f89f238b6162874c9c571aec6224e298bba177c5174dbd9b7a02aa50fc3990bc2287a713c4db17ad38962bb8bd69c471d1451e4e2188f22d245e48b9c9c3f135c0978b4f1c3b21c42dc4e1b86da05844554e198c2a385e03d8cf29c2b19843a74e1386de0d9c5174e118faa23a2707c4d708f221ec51b8b4c9c1b17845f44b498e822d2250fc6b5143d382e34582d10ee5382627584aa97ab058c5ea4e078d361a640124e05857e380e034826c9c03008400f86b0944b1ccc5124dff8e8213046fecbe70c2937ee0c4807d0e820e6431b800d1862220444287b50fda20940db80ad064609fa6fcc65d07cd28761cd839d143937de17482eb004937d6412872c944711e426d8a2287730d541dc4df380fa248a6f8c2470c5a17645d588d7031222941678a651456184c13e8def84f2041c4194ded82e218126f4c72f059e0a7c0b08be297e3))) (q (q (ReplayFast.packedGroup 6 0x104a070c2cf0f2220ec47788fd1cc20ca452688cf03d23a1c0708d749feb0ad415980149f2b13bc2664e7b8cc213fc73bc2b30e9d2afe2eb8abf0b9939a627f8ab099cb14841b68ce51f29104e16787330526091c3c088fd11f6240c409881f11d61ee413c827b119e2894734825f1cf603942098e769fe71e7c7f94be58d8a2f945b44ff3846236727f8c16704d533463118cd10c493fbe2978a329fdb0e642bb89aa9e2b07b478a4feb853209340c08e369fd31cbc399895285b307b416c454d8a9a15240124fe78902159c5a444f189e212b27f2c0f11c053f8e3aa875913d13c4e2ed8f129fc307d40bd48f98e4a1c6447c4dd9854237627efc7330096097a782c44b089e2dda0aec7a50f4e09240ae4ded8cea3c12212c1711bda181c2128ee09fbb284417e89a09fb71d0c5328a2b1f8a1ca413e4fd992d606244f64c2d8e361c6435d86331859107e2e885d5083e11c2449c1f903ee09ca3fac5b70fea224a7ebc53317fd0f7e32783e107be142400a4f518e621e3c7a84f69851a18947b48622959f1ab437a4abd8082025a0d9cacf111d040e14a81890e8618c42ec873702c217dc45288af14ca28ac40488191e96185413c827d020606cc12e82610872041c0f3831f01c61f3c55e4fd5843a06926cccd9909812a4e27a8a928a9f153c2a980249fa7001453382ad00822aba7e8c4dd16913f3e39d8787172a3d2a7e6c79505fa1e1a7e5c79f12f13f2615f890a96e722dc47f86bb0e7a1e4c5b94fc78ada2f6a7e2c1890c6e1852755c2c11d553f0e1cc84e10e82287c5f384c29f8319443114a6b8ca629aa7dfc093051d3ef60b48ca49f77001c04c4fb981de04fa7dbc57314353ed629587689f671b144ab4fb1823a3e7a769c2d1045e0c9a724ced3110d041628a8511020a39227d7c23d06913d3e387870d047a11ac2aa8a8d0ef12de6299856d1142135c23c873b11fa23ec480887310fe23ac44f8b7f16f212f43b4876d1d720dbc071839d0d16224a0e3cf4f038e00527d6c4710b992ede3b4873f176d3eae3b48b0315fd31e62e2813b18f21c4a157c197055d028605085b89f53049c6584fa789ea13327d2c1a30c453e8e5db8bfe9f430e643628c049f3f16140184f9d8d8a3d027cdc1a305620a22373c6e700611d961b684d908f217645a4876510f9326e2ed8c9a8ecb229c53f85f10eca12527ccc65d08da140c72885cd05860b0400a8df907ca0d545964f978cba140c1ef4f9589ae159c2db4f939c221da26f8c98b130a24a44c38df112bd3e464c2816112513e3e149829f124d3e364c5867f13092f7e31c836d09c62f7a7c5c62f0c5a26d27c4c97d1f0f01544854f859f0a270a5fdc5d917f53e164aa89ed133a352c48d4c6998d226fc29589dc9f07045402280d69f03356c5d94e1d89ca04bc70e8b4c9eff065c1444e9980aa0a8474c4f7d89ae11e4316839906da117c6cc8b489ed304645274f59843a00c2769c7251da537c633f8df09e0b18bc7824f098e6a3c223d8c6350f611eb631787ac9d2b1e647ac447d854611f26fdc4e11bf536b63378dac99a71cec6694a3d853628f2732c73f1cc9352e39c8e9497e31cfc5f84c9d8c86352a332c66519393b063c98f6898030a5c6004db78c5a3b025eac67917a92dd639b8db68dd71cec5ba46e98dd200bc3754bad8e6e2eb2769c7291da50e8e27383a29e0b17647824f098c723c223d8c7430f613b6e33f8eda9deb1cdc77a4f038e5e3c0a78dc7451e353d6631c8f58950b18f4542447d8c7a11f273fc79b1cfd37ee14c8dfa9c3f1ce470f4e2b8f1a38aa6d6c7951b59028626d80a0950f1ce45434f1d8d6a3c72636c73518d92aae39e8aaa947b1cf451e48778e7221da5f1c73717c52fc61498bf09c1f1ce47074d4b9aee352a64ec72f19393da639e8f689dff1cfc77f4eeb8bb63baa792c73d1e492e8639c8ba09c6f1cfc71b4c018e8a300272bc2a11cad15ae26e856a95bb1e4c56e4e398e7a38e26cfc7331b3d219e39988669ca71cbc7294ec18e5e3b020aec29f02b9236e39b88da9c171cbc7054bd58e6e2f521cfc737073d2d3639c8b4c995b1d146564b758bc22dd246ec63111b92ffe3978bfe943f18cc50f4f0d8bb63c32772c6c51dc93a3639e8e8c9cdf1cc47374e9b8e7a3a6a75ac7371d693dee3c888ce9abb1ce46ae4f7989d636a279cc4451e7137960228de49eef017c0234f758fda21e27b9c2b51b293dc6002816d18492ebe1498bae8caf195c6f64e658e6639927b7c5690a4a16da7b6c00d054a06e27b5c1510c493da62b68b7c9ecf023c155828c900b1ce4006880517413c666128f19000a3b9a6b7c8ef1ade23ca7b2c65514d933f631f8cfc9ec71e3c3b44f6180aa0a5c12f42bb857609ba25dc4bb10f53d7e1238e3d9c7a22ea783c6430e9d1eb62ec8f0685bb1eb416e4c6d94fe229c63684949ebb091c13e4f5b848e23bc40f827c9eb31cbc1b685331e053d5e168876a918b177c0a485f28da32314368464b8dae192a559c27d156606d27aaccbf157601b27a9ca751a4a025a5dccbb90f013d4629987688bdf18f400682a5025e08c422f85bd113622744018859119a06e468d85ef16d936062808d8098c31cf42b684790a6612f463087689e9f37e41dc83e49e9b07a40f6832c88ab15c422a4f4b8bb2184a74ac2a11d29353626b8d4c9e93) (ReplayFast.packedGroup 6 0x24dc4fb89f912da3b945ca8ce8a113280c5008dad133941f64a08a13140e28345088977193e06244528a65146141ee0b3907b0cb241f2843c7830f02414435d9052a0fb059c83d83dd00120e2c17883fb00461d7483e508595820c5283ed07d062a198455d817ca1034204841c73b0e7e25ba840c7250e4625045038a0d0f6225da83ecac120f941fe4528a790f06308a83ec66102f940be81789fd0e6a272283dc00907120e14300841707f70fec51fc11d022e14721fdc031158e085c0a9416787f61d740b383dd07a60e04016802f063600b400284ab032628fc3ac865d20e72634782c98f130a261c5bbc233131528fe5bb8f05089214720c9c0eb01ad059e016802f0eba0c6c18c83fb02ce18041c1907b032628fc2c9858520df1d7c6bfc62b0caa35fa51fc75f005a00bc18d8193063218ac51f86551b9635fe4bd898f12fe261c4c4898313160e645b986ea947f00b4017831b19f2076e6bf8f94832700bc01680050ebe06840a98f0503b6007c06b851d088a11245bb4167805a00bc3ae831b06320fec004800506ba18ac1c380210046105c20e80d70a3a1d7c3ac85650b2616142278f0503b628fc8278663207a064c0b38152947f0bdc1ae862b066a197c3898cbf0e9a0cc404c84a5051a09b40bf906f147e26dc4fe893f12b6281449081610e6e0a8c5b5c00d036528fe606903920e641dc4528a6516d61e3c2da8a3f20c52dae81c89db140e2dac4dc50779fd2327c832878f13d541ce4a8878f12b941be81c86e71426282c5f28a048dcf40e44a2898f1f2216d21fdc00920de180437383fb17dd41c606180c501de01c2825c5e10c2541264e3847913ad3f664e285e11385335e7ec89348dcf41bc300802f005a00241ae875d06360c64839865517de0ac401190770aca164c2c2875f03b6054c0bf82870eb240e401086590cb6006432a800505ee18ac827903f20921b9c135807120e2030c06084d50242412c3c18901113e335c4bd897f20f22f6a838c97b12fe261c4c490791e3a242a373d04f207e0bdc164901f20e21b9c26a804920724124825878311fa23ec43988eb20fa1cc424d8c6b08f2275283ec9c517ca270a825d04b13b541ee17082a704d541e64bf847912f941de0168009000a1d7c28e86e901ae00841c283d307b6114283ac3dd07a61332839c601005e00243af864503420e140a9802303b541c680f8333018a3dc2837c02f005a00241c483dd0eba0c6c53a8318a0db17c43b49033a06627022dac5b520d730344548b9320c61cbc2fb5069937225045068a1313fe276c503897712460e64332818900fa0a747ed88a48b6b23f43c187890f1e16d2833c8a91726418c832cc0d1fd24182831c9f913a227dc4d783990dd541862fb866512ae058449d5039a07230e44ed4335866a1c4a82fc9f90d8a27da7f8c2bd1fe1413e4db904f141d40f66068c0b20b640f44348c391b6623f44548b931fd217c44fc89d113ee287c4d7505d857a09aa434c9ff0e5e27d44dc8a0d140e327c4348c28a0b7302c5088a03141227ec4eb904518721b1482cc72f1809040e12381029f9f28445018a09141e24f44fd89f112e61b140c4878f1f9d415e50989d90ada27ca82ad053046640d681a89d0a0a727b42b689d2a0a328444eb856d13e1413e50989d9141627cc5028b73143d413670689d699af190c4f68cd70b7938365088a03141241143628e0ca09727d44dc89cb140e14cc71050499422280c5f28a08a08f26dc50789d91416281478e8920a08b280c1cc89b4a08726e45088a0d140e3c744914c398e7630e2820ca0f1426276450589fd139227cc33787350be22b8c7604c0d981a27e42f089f6a07f40f4508878f13e140f63c6879913e940ee5088791134140e63a08c38a06f1adc5df50358ada27aa819c53313d540c63cd8799133140be3978731138140b6816902f1222137c4df502f89ae136c48b502d939e26ec2728912a05740ac3a2874313a540ae4b3874112dd40a61238278a04f258c4b9897112de30a44b5502587b210741c2502383ce14fa810ca050a56278258dc6491635407e010802305e940760b0829f0369042609285b9021202b2363c1870d8e184a80dc41d0846175a7c0c5e11f01406618583468f471cd43d144bb90fa207425d501796fe125423d89cc8a0b11b428250158092031a809c09109a505a60b48a568f8304b409787c089e301a42784fa99f520caa808c6470c45189e1d4862697bb1c8438c81610be51ef63388e7e8dcb2dd43378bdc8b3f1e2c372828f0b3e1ef2807c7c30fde033a806c5211699402e2568beb00d940261d7800a8dcb02543725007859e0ca2802c5d70b1611c2801c4710bad400604984ce9aa308443894129825235426a3c30d1a8d3ffe0268eb69ffb1b6436d803083e71c5438681f304813fee3da885b036e0f3411184530e291fe63fc87c68b3f167c04a861f09a51c4635087108f7b068c69d84d280231ef40084ff7839e07340f782448a9f3fdc07b854f00dd3fde7fb806f004a0e0c2544ff7804203bc7fb4ff985e6008407880f91fef11c42e74ee1984a01bc00f81769d0f07bc12146278ca6189a725c43f07651b9e0b6826e8dcb1b943734d7582e63b843044b8b88f21cf45c54a5d841e090a306c6cb1c951456295851485c30b8452e44138f220bf439f860d0bc6)) (q (ReplayFast.packedGroup 6 0x3ece7d989549f4319d47d050e5941625d44ad89d9140a24843628c01172e1e2286ad0ed0c5142960c984aa94d30cd483f8dcb07f50cd63ae81c5066a0c6c017821f042243521e9c3d306ea29a4373c04100150cd683f875d07f607140b382f706ba18ac852856514ea0f7425284ef0b4a113c22083350cbe1924389833104da1b9a855c9fd0e6e256a852c1c50cba197c32488491d0229d428e84a521b9428e26784cd00620eae04983ab001541fe3ae83fb038a059c17b835d0c560c6418a802f043e086c86c856521ca428c2c190ed09fa18a4606903921e642ac85289fd12b61cdc83f8580a1e712ac5338ef700ca0262878c065001543b61e990dea14700bc2d290a321da198c27790ef85661d32876c3d306ea29a4874c0930015428e846856506ba18ac2778ac10ca2428c4fe8a0b1346284c4ad893f141e1cdc6d650a3a14643a44c290a521d7176c4c450e99fd2302c390898b21d217c44c250e9914a29e43c290e78d6e2622872c1c50eba0c6486c85650422087c017831505ee0d7431590d50b06438c32e865f0c9240e456090e5131a439c4cd879113fd439e83288a514f2308c3c88789133e1b144ce50e5a0722634611878320ce23f2871c5c10e2543863328988a13b427461141c5805a071286cc75d07f60bdc017802b043e086c1088c090a3a064c25590d921c20c2c27e8c090a3a064c25583dd06ba18ac84687df0a021d1c61e8c4b069203b406b8007070e0ecc80f862904de413c0aa905b10d2421c83588fca1c3064c86e8314a1bf0d541d950dd8fbe14043a390db851a011404c50d987f600ac0c984ab0422087c01784fd21a9435e50586c5140943568698712a06340c44c550d387b61074237417982f207ea868c47917d139363288e4ca19f138c4e750c38f1e430c4df4a31831228c2863ca0d142242d44ed8a07137222945328a1e87f71d641fd90b3215a0bc43ae90c7022e146c5a3803108a2197432786e8a18f1d741fd82f10a3a047418d8319218e0f7453a50c787f61d74178851d023a0c6418d81670aca42cc1ae838d0062008c2c98585089e431c315875d0a3a164c2c290c9a19a43244be50cd93fa282c2ed9040a19326244c2897b130643244c550cb93fe272c50689b9142628444fa90c98bb63a52863c2b105ee18ac32f86490e2605dc198826b0dcd31f68638c7d1391431e861898ca18b0e645c550c38f1e26b44f689eb0eca273a373c6e7131942fe836898ca17711e4230506d8f1a262a0c9c04303253a0e327907287f7084410d821f005642cc85682f706ba1d743ac8629181a42ec1fd830b1d0641b42b2908d0b0642441ee90bd8e9a429e19b85d6a1234234817862b0cc60b043a6850720f6416c3c689ff139626e4503876513b5423681f8a13141e1e4c4f9506da16642b4178835d0c5614745a383dd099a4232741c17d205e0d743158e830aca424433082c120da160c3a685c30a0e0d2400b907b05920724860815511de22a483590b4a0db303481790b70f0623f447d88a911d61604605906c9d0705f481790b3215a0bc41ae862b0a3a2d1c1ee8661099a424483e908b0b9a2d2e606904120a208cc82943fba15a086c10f8629181a1d643ae802b06ba18ac18a83fb16963a0c1ee8ac121553a0e10d802b0712198c00382b3051a1d3474190bc969742cc85682f106ba18ac28e8b4707ba2b0426685cd214e41021fdc75d062a42b410d821f0c5230343ac902f21660bdc1ae862b18462d2c1ee90bf0aca0fec2c18c3920fe160456090a48b0327f45058581141d4306605876a87f700ac01783fb09a2169285fc62b099a17346068f0520812d2e315835d0eb240bc611875d062a42b410d821f0c52303401582f105ee198c5a382b30a3a0a342b290bd0b0630e483f878311fa2e4c83185f11816282c4e48a0f169626da85ec02b005e0fec26385a4a177087c10890b30e2542e6392873b138624e44fb89b112aa27b423e891aa16f27fc4e589b91426281c65087ad13e942d664f8a12968f0e241c68007168d42ce1ed841d071942c607485cea15f008401182f2a15b0f4c1aa8388a157429c854ca13141e1e544d150a7a102428a852cc0b1fd2428c3c188fd11f622a447585f10ed6266c1678952a1473fa44ff895d1422269464f87b3111905f684189770e86281a0b3c167038a00c410b8ac702fa18040a9507b936e282c50289d9141e24844ba8fc380fa3f0a0e2c11d022e14743af8c0882fb1d7c3ae8217043641ec00281c507ba054c33084ab0e9a09a40be801f1eaa01b415a8314a11f08c44cd44c58bee17d4397908e87f70a0c3a641c5898a059c604875d0422087c015907b001200141c38021083a035c28e83fb0e26198c0e2874d09de428627e85a4a13f1cdc2fb509d8e76261a262c21f098a0f4c65144c582ce302410f802b20f6002400283870042008c1fd80d70a3a328c1d984c5095619440be82690e99426e605908f13f9425e84b90998bea261284bc8a5114e29e446487830e7e258c4b8896b12e633f4493509593fe28344dc8a1313ea25044918a111e26117c0068aed89d22bb2789c72f1e25424e2b2902f1f9e41f4848908113fa282c49f8a0f1b5a268a840c78d20753f3e2b28c3d2102160c7e75091981a41f4845878311fa22a42f88c0b211f282c3378a0ea11b173481f9040a117) (q (ReplayFast.packedGroup 6 0x86c10890d3042e0dd431490390b02370484d908d0cc6413c23b8fe902de39022c0c3150e2613168778662842f01141788543084636ec250875d099a15342a582f706ba18ac1c3865d0c9e085c18a8cbf157640e478289f313b2284c2b690e4842f40e4606908d0422085c17b830b131e2b0484382ef1e0a23f40fd89fd11520554262431b805e0c6a131d09b04c50bc63ac804508460e3428f82f706ba18ac817875d05e204742c080310b0a164c32e864f211a40e4866909b08ed16062b2902f0a3e0bdc315865d0cc2193c4c78c0d172a3f3c5078581160e28127e7d09b205e0bdc8368476972b0bdc7e7873b06160cde49c908913ed0bc61ae804508460bc485690b3071a0f743ae902f0a3e18ac2668b950cba193c60690390dd20cdc2289041006204442ea4b95808a108c1c683dd215a13341ae90b30eba40bc28f862b043e086c3148c0d20721974330833713fa282c5098a0f0b0224fc4528dad14ca268c18590fe866f426c17b8477207640fc2ea83370e9911de606876911de23a44548a79216a17c482f878084c7229c47587690b01059e3e786850f8501163af804481632e5477240458eb2011413180b102ce1d7423b837d07020e0c32a8643204e0c6c017800b181211c41da90a721fa169427e90bca1fb1f7c277804109a1429e32185c51f2a428e27e8d7ea04f190c1858dcb1afe13bc69e90a29bcb0e645d94caf854e32bc1354d7b936624ec50089d51af6247228dcee5130d11de3ae8045016218040b3862b08ee1954321865b0cb2379428d90db038a160c7d8451b8aca05f417b835d057209ac16482e106f62aec00584d51c82012402e851b0b060f4c83d9099204e1e34824904ca04f1cc43c188fd11f621cc475849b0ed6412423c90a68a3705f484690fb0f0623f447d88ff172623ac466851b21fe409c87e8731138a270c674892ea1ff282c4ba8a0519d224fa87ec76d0a66271463589c6a1f742345068a13139626e45088a071e1627d26f2c263063600bc5758c090a3a064c7208de521ed43e685f898ea1ef3ec486dd0db13921ce44ad50db8e661cc44a54fb1928a2c8c4c4907912be261c49487b11315379626984cd09f237926a4c9871dd224a223bc04506161d7413180b102ce190c32c841708ee35247d88d7e88ef190c32d81a70caa1ba415886590a3a11dc6bf8a750a0e436a23bc51d00620eac27a8ee71f061324010847708a1436686c89ca9aa7354c4ae4417882e0d5c1c243ab899e0eac26650f5930e438e35d898aa1433e0c28e508185c20ae4139451b93e227b44f7896b146224d2022c759008a098c3ae8319005e059c108821701621804840837d0706002c87184ab0a36011c26390a0a1c7019403182ef03f60092840c0450aca1d7405882f70c5619543218659212e2634871903ba07642043cd89a4a1c740e44be90e321ea43643c1897f11fa136425b8b9313621bac4d950f5a07242643c1897f11fa11e443f84bd130e0e644bd50e3a1c643ce4bf84d912f5438e81c90990f06437647e887f1a3a25fa86cc9b909b2276a853c67113a9426650689b91422276c503839908f2178435a8be8a12f160c0e2509580c2011a6bdc3991af50116131875d063200bc604821b062a14743ac8193008a4374255507f972a1baa7bbc9890ce2262a51fca0d0ce228421fdd07912f225fc4af897b130e24a46fd890a87a727144dd8965134e270c4888fc3138d098e0168c09147d01163ae8315016218040b38319005e087c10d8c090a3a098c0038045051a0f4c87686290cb22fbc6bf8747083a17321e9c747099d098e18c802f1812086c10f800b01d20d541bb837b0c52098c32a8d7f08e2174a131c629099a19540e4c4f5038b42344c6897d131225ec4c3898b1e16260a0dfc02f062502c63ac83fb038a059c3ae907f04c606fc18d8edd005e086c86c80b10b0643b427e86290e9a0b0485383db0cc502c60e281bf063600bc2d287df07a60c6c01785a509de1f7c84685650422086c76e909b05ee0d743158f7702fa198c57582c109a22af405881c902aa21a43c188fd11524262434ca1310d228427bbc7df032613bc8468565213618ac32886290b6a132c8048f77212a429484b50d58e321c8439f85f112d942564ff8941212a05844ae45b59dee12ac55e8065201213420dfcdcb037e15940e282f706ba18ac6a48a7507ba1294158850121aa194481c904f207a416c137886902aa16d286ad08d21362adc30e878311fa23fc45488cd1816055413790a4a1573fa485550a59f222512605c5f515db26bc4fc893713d633f44fd461d93fe284c397861c956f1c6430e873d1352274449889d913ae27544e78913001a302c64b845f15d918764ed89f51372248c5088941216a117c26e8335956e346a0dfcdcb0616071417b835d0c56423430e8c0d066a40e415890a507ba1294331904f1092302c82d851d10d2421c86e88fd037e22a45c9826f20c63fa42f850a58b8a12ac1ab884900161984534c0411dcd187618581c50c9e212428e85c503264374018861d0c36114420e84768b8b429428e433589de428a131d07f0eba0fec0e282f706ba18ac19a8a69063600bc10f821b0422436438990e30aca160c1ed85c5187a435432f84ab009232fc55d906921ca419c7f488fd0f12417c83288af10323ecc5918f9104c5) (ReplayFast.packedGroup 6 0x173421e8c08833b19643218dcb056235fc1458b8919d6146404a8d790a3a164c0ce5135931a42a40be898f0efe23f44098929128a257c399829504bd44ce4928b9f1285428e32c864309de428a84bc75d0caa190c32d844720871d7c315898d1e7324a44c3898f131625144bc89890d761ef228ccf390a323e52223c05d070618042238bef85720b84135444780ba18043ae8bef088e1d7c84b86590c8612ac77b806b20864284897c5970b262af41da84d0a087195432c83832162190c32d862b20863dda858c471005a11042e250438956019477b86430caa196489890b0888f1d7430086550c86196402e8bef0cb618ac79c875f181200b4223843d1f2a410c84bc4a50e8e09ba821c4ab1dee01ac09f85cf1eef263c7e7912b17292fbe156826f082f1294560405d8cb2190c32a86010eba01145f78b39082e0084011841d0ebe017480f8f77212e071482191278c86196c32a90f687a71d342e682c30aca0f4a84bc65b0caa0ac41448a5d06813dde86d86590cb6190c32a8f771f620714821c4f50b0642827bbc6551c821964321862b1eee1d1c144828b02fe3e0c28e8565098e35fc28390429eef195432c86431eee425c8504f778caa390432186e90cb218ac6bf83b71eee0834144828b02fe04547c1819d0a3a02242b29043a07225f44bf8479208626245f28986841b0ad455f405d883a008c0108659082e2ce432d86430caa1804315912f057209bc893817d1576017403780430a3a15941068e35211a44d487d420da266142a02ec05d01760d1c121820d041e054c0055133a25204340c99132a26b44ac88150a1a142133a899c51d226315947e151278572449c78c512f804218ac72090af224209c4135805d00860ab43a38abf0a3a43ec2b2912d993244ae47e9047972635221e9d07b07a61e3482443d3a08e0f4c3c689b513ae136482651298a0e2aea893c2b904de2a9405a8abaa24b1ecc2f84fc392f6261c7e1898aa19f26cc518892c9f8725fc485895f1f86262266fccdf1352433c4dd50efa1de270a891ca0f0a6627c2877d0ef14094486138826b057e01ba88fc98f128a3dec4bc511d9306251460f8978a2371f444a2511993121b144c3511788960ed288ac6710ded440e8818988a227012413851119f721742887c98916d2261a811c67118d62f3c35b86f70dea039c2059022a14f26244c18987214e25fa886c98d1306442e299897c822b046c08a510985fa25e2883c8891305045608a851c9a87350c4e5410d8b12043428e5105a1ea1dfa881cb7d13152e564c68b951305043608685d2a20315b44bf4d319a622682879c9d310f6246a0f4c6f903d21bd23e8c2cf12f105760ae8a1a81db03b43e84ebf92c62d244b747f981ea3afa0b2c7f902c9423e2fa86f7211e24da877c53313d91dce7c68772a1cb160c26650d3933a26144d18233134142f6571905e9947002c65190b11f3f16247cf50b592f20bf44af406380c6002a856c19304e142a65918944a14f15b45f250898b26165c5c4819d806206740054e5d818e2b5472e80c2a10b27fc5068a13216a1ecc5ff505f930a326c4c45041930a262485285db0bed40fe28e85cf021a171281dc16112b52cb62a18b2ca04f00140bb4fe9930a2ffc4c44fcf9f9e1aec35b8a009f9f280c3628a089eef16142284d3d9a7a3e5276ec6550cba0e1a764c5f11482229c47888c90dee283c5ff8a089a5b34b44e84e8193b2256c4ba8c01124101163af804498c7260c4af8929131e25144bd898712fe242c0c4856d09ba318a616c4a11d912e56444897e86370c6c28d89f10f2a266228dc7930f2e268218dc9f514221e7c4d2421795922e720e4c5470049011610b804482d73ddc3b4404582d6180402284230a3e0bdc1ae831b000e0d541bb837d0eba1d645ca86430cb630b40e490f90a35390681d90a88a37436c4c6897d21e639044bf8b7f10de29e428d89889c8328344ed8a1108f22fda0e4c1c9099930b65838563185a0c541568f191be3141c6634c2d9c820b8403782b704d52c1e07b80f904e10c6e0b580450846147c5838543070212842a5875d172a190c616831b076a13346bf4c2d8c8642341c0860105ee37c46bf84cd071e1ab474089b7140a283c6168a129d03263c399895912aa30b44a446ad8c8642344c4898d1306261c4c5897b0d5a2f3a6f8ccaf21090c6e016831a85530aa413746ad8d5a30a26e0c27b1aa325fc03e890a943f282c4db89d9140a287c5074b958caa05aa583c16b0c0201142118bee82d71d7c0b544778cba3a0a197c98d05e337c44a24281808e002a0b5c16b042f145c0224179843e35420b5c75d008a0bc42a6854b0942129c2a184231b76147c17b835d0c5613340bc83750cba1984327908d2072077c84282b905c22b54139816b0015077e855847682f3085c02284231b760bc4250875d099a152c2a685430a3e0bdc1ae862b070e00240bc908d03be0a04606903910d2413c843905b1e0623f45c99062850329d476e8e4c83bf0c6418a802d0e9a1bb414082b30c52198a0bcc1df0c56197c3248e8120722c1c11e874d15760cbc0bc4b0785ee0c6418a811914ce308c85584770b0316044f98797134516063c8878f133111de4c48985131a19d423b4217808a108c6dd82f109421d74266854b0a9a129c2a1851f05ee0d74315802f043e))))) (q (q (q (ReplayFast.packedGroup 6 0x16141a282390061434688c877ea18f0e6426c90d0a14f19bc851c5db0d6e3c225c8c2cf17214266453866483f7083c0fd50818f0642045be8fdca12f266c57f896c9f4327244dd89a71f42270a847c4791691422e33a87aca11311042278712a103267c57f897080cf43640335077a0d62bd483b506b8f1e27bc66b8b6913d92dce4e889fb13fe418c5b989eaa0d3280450689b313aa27bc5048fcf16e62bc282dc2410e2541567e7877ea0a728ac7ae504792e20bf44cf4c5b96fa1adc62d504194061e345034fc7936628247e389eea07740ec49f4fdd9fba25ca7cec99d05fa25ba7a3d123138d36e61678c6a981725b44cd82fd211528fe3a38507184902f613880bd04d51b9e29989c488ef19943d98b60867f274c498899513aa3e744b341d7938624bc4c989c51f3a25920cfce411426281c5088941134a283451f86b504623112036c75900d9040e4c28929130e040c4af406d80ba1d74022835d0c5611dc0eb806d0c9e19243288849070e00840118423033e407c19f85010e8e2adc1a08343048600ac0a0433fa1564234255875f156e1b9c4c78f470586017c19f8c0b21410cfe4c7909b2156423461e8db9067e26327a3d0ab1af21474605c56515ab2dac6dc46e785620a2c14481a10dcd2ade3af908d184618764c4898b130a24a44a289790d6e1b920cfc64f10920e1c010842300461924846865106ba18ac0cf84a50a0213bc3a3826f15aa411c7a285ab0ebe30f484d8c4b0c3a15948818aed1319187628e80e901ae0d1c0158242833f12ac032861d2142165c2c9800b0aca00c40cf85ab156d2bb647e88fb11fe22a447588cd1816055413582c90ed61cbc5764c4ba13627fc5098a11128227d44dc8923141a1cbc22f84e9066a325a55bc75f18462dac55b898c96d71cfc4af4ab7930a1cbc625461d89561d7c84d80651dee423455b861d16d60ae44c68f470e5e27ac4fd89af13a240dc4fc4f47867e440c47e88fb11fe22a447588cd21823d1c605433f8aca1714074802b04860cfc164876b11de22a482f503f822a02625b5c98d207e312c8288b6b13d624d44cc8dad13dd312e84d908d2206261447e88a9192e26225b5d0510ada274449889951b5a2752036c1d708ee01743ae804506ba18ac820865d0cbe3b74424802108462dac80f806d0a0213bc3a38e0518960d0a702c75f2072308c2c0903d20a60a22036c4ab00da29d465f912f18c501b6255875f1846160470290a10b2615941da84d121fa01b4047912c9c0b1d7c6118e051e6f2634833898312f2257c79b897e9c0b3324702505382fe429a702c06d1af20014020851d051e069c2d1c02f0b452dae32e8edd0046197c1ae862b1c0a0ae43a684d5094a1404277826d04de0b240aa8f450b561d7c834898d20a61e3c4f589ad13da24d448b896b19ae1cbc14e8b6aa0a741ac4778c0d130a1cbc2fb8b61115a21746bd4e0588460084424835d215e3814252874704d9381670284ab00ca414c85085970b260ed42688097055a4222829c75f1c0a18ac5609069207b16048958b9513123264362905290d321a4827905b20aa40f2625cca718961472823d0af04da410e252874ca0831d7402e9072a07f1cbc4c24ff1940a27f4507893f134625d46f5c6bb1e810cbe119898483af11dc02e875d008a0d743158b2d09fa0cbc32786490ca221241c38021083a1d7c81f91310aca16142c490ed0062075c8558ca31b9630f44c790bf1b7332948814ca3a15619243af86510c5639046118ca31932329647e88a92081328e10688b583460a220ebc4fd1b721d7c81f85850b1200c42b2909b03ae019455d8ca3001639043598ca502aa308c64c88fd11fe22a446685f5211e27ea197c47709fa36e402e8b2d0eba0d74315832f0cbe3b74010841d0bae1d7c3a680b9157e0ae46e590ab131a417c45286ad94ca3522197c47709fa36e402e8b2d0eba0d74315832f10920e1c331841d22621ab43af90ab218e26144c689870466416a356c4fd00ca2aec00590af1fe10cbe23b805d0cc21ab445a8dcb065d30b65d688fa916b1d7433090430d5b11dc27e8abb08ee13f46dc806b00ba2cb477b83db157d11de02e875d08ee0e2228cd10d0ed1111e82388ee846f0f7455d41d780460ab42d58abb1e8a42bc135405d8eb20172033d0991395017632c865b0c861954300875d06ba18ac02e838300ce147c61684a70a9a150c0f0908d03ae08dc223817d131e14644c68d2512f624a44c18987131625144af890b08be062435d873309d2346c42b885511d629e45328c750ed21dfc3c086170d0a0c0c6f54519931e05f44bf897b1252260c4c3898b12be0e645b981890d76185a223c6550a86147c32c865b0c8618ac3af85171afe357c7ca838f0d5a1c6438d898f1f9e10f44f98a05136e283c49f89210c22117c27488b910ba346a21ec71b0e321ccc4a4895912aa25444ab8c291162184211bc6550cb6190c82141d78c5642042a1908d15821d7c7bb85171f2a0e3c4c78fcf1252261c4bc895f0312067617e88b480cf01741c186590cb6190c32a86010eba011422390970ebe428c2558049033a10f428c90b122624234897806700be0094850800b0aca164c2cb8031046e075c0fd82c9131e3f3c89a512f9af244bc28e51318b0640fa21ed0a30956196432186551afe32fc6bc91310a3a) (ReplayFast.packedGroup 6 0x147400380e906aa0d74315837d06ea3e541bc85b501da194443482bd0326034c012816f208609ba0c9c0d703263b0c00f8eba81db198c076802d005604543768e4d05162a941588ab681db147431580d703263b0c2e285010e8e03b47a945b589fa42c42e7437b86ae1d74004851d000e03a41aa835d0c56195432e865f0c920dec5a3838d216600ac06981150046069c5488177051e263c08685b5215e448479b45b58c56195432e865f0c9240bc4c7898d0c5216d489082c90c3918a6861906b0f1e40d4459909913dd187680d898c8b6b18ac80f90a906860b0c6bd9077091b36e44ad437b8c92197c1ab875d0012147400380e906aa18ac7ca837906f6123461185b5005604540d3828f207916d6324865f0eba18ac2e287471c09123632f8655197e20bc6bc84ab0e8e03b41a1834703e200921bdc4fd0ba102e63ae80b8846f0afc7e140b9891a1594036875f0012001c0228d3d017208dc19b8e8306ba18ac1c6837b0ca2329c84690cb07a640bc0be90bd20a90dee84690cb00460084315866302ee0dec85791210c390dee84690cb07a640bc84d8f9b15aa448415c82c906f50f4e84d8c9f141d0dee57690c1220623bc45490d4866f0ddc157c643038908de05c8d3d0aca0d5c004800706ba160c1bd82af07ba198432783371c8208dc53a88b4866f160c81c8c0d205e159431583d318462b8c19b8fcf181623f43b28b9316a216aa1e9c62915762b52157d02f2166426c1ae862b071a0f4c32880670b6a23f46058e41055e42422dacc0d18490f4e011866302ee16d47208f9b07a622d661e898f131642a463e45b5804218ac2da90af2242328c56a8747116916d63158f9b15aa0f4e51f8aba86f7160c05c8d3d005e15941ab8009000e18ac30083770c86196c1bd806708e216d47208629224e28fc1e94629856229d47738507207d16d632d85830aca18ac3218067181623f45c985b5143e2fbc31485aa97df18ac6a44a1f9e72287a314c17f221d16d62c1856517de190c31580672072449c4bf898b12fa29d423c84d512f62f6c4c340b99a7a00ac017856506aa0024003835d0a1a0df41ba80b90b4a13bc26885b50e9a38b415980968b6b13bc268908d2136122c015862b0cc616d404781a3189618a42d586b3215626344c4897b1316326c52088a711e2232437a845f204516d62da8ad5a1562b544c740b99a7a00bc1ba837908e200ac27e80b90bad34f67cf8d3d207618ac1ae8d7f219a41643278f04a0b30d74864503b8b26165c0184d7f8c860ddc6bf4d3d9f3e0d541be83751a7a18ac81bc98d1fbb426c4c7897f1312262c4bd903713053e8639e897e9eff113c3764f53a11a312c136861c9b7326dc4e4893f13fa27cc23e8920994f0acc7bf4c9f941626dc4e489fd214627ca373c6e713dd31f63c68a0b139224fc4ec89fd2176256a612c8a9172617c48314c0ba07241523b2d09b11fa23ec45488eb0eca27f460589fa8ecb1d9464b8956981727e44a98db913352b8e817907d066e424c6058ff104663f723b2cc971a2e24ea246c759091a192432f865d0caa1594036875f06aa0024003804506ba18ac571875d0b023e84817838d004230944e58a0d142626e44fa89ff140e327c33a85330eca29044ed88f10b26165c6928771006205041648239068930960118177205e16042b2862b194e0ae46128c7d1575329e0108581203e329c53a8f52994f40bc2b2862b0e8e0d0c6538c7d89f231f27a9c5810e9a0b0c63185971ea613427d0c75d0b020d54004800706f2197c32a882f0eba3e8453a82b1199213bc649828a905f0b8415c882f02ee09aa7d0c6490cbe19747d0850109de318a7d0c6490cbe1974255874d05863e8411c8c631a7b165c69e4ca5994a4342571c75f0c9219542b2835d0c561d744c2898d0e5e263c84e90d113122b8c64d501b931211dc4c24d7b931a26244bd898713062614845897c8b03160450989f50f3a2692246c75900da16243af80450eba19242c1865f0cba19542b28009000e18ac81d9059071a008c0bb848d0e8e141c2e18c25203e263c8768d7a891b0e341ae901b091a35ec611448da072123282cc75d0c92195481c865d000e0d7431584fd095602e42eb870b1f42308c4c687911336267c4ca899d132219d4362839920b141863c88978a0771d7432485832072162432e86550aca0024003835d0c5640ec2e180b9205e43f4452905f1319123609e8abb14ea123205cc00709561d340778f55017204fa81dc75d0c92160c81c865f0cba19542b2835d0c5640ec859838d0bae008c3a3850702ee324c612828b091b263c4c690a9091940ee3ae864920720d7427e8c230c92197432a862b21a223f45c9906320761cbc4c6503b8c56197432486551726418c4548c0d0cbe17dc81d8ac121c243fa81dcb9320c6419c81d4fa18ff23d526bdd02f181a35ec50589b71392281489189d89af71e444cd8993132a26743b28990891f136426d890e891b40bc6068d7b218a418445288ad0faa1edc7d08479091a123c4d48d2912253e867d089c4a18b26bc4e084e7123135ee8178c0d218a418445288ad14ca1f5442e8d7b1f4211e449889d319d2259a862c9af1382274486289f6a15b3b0c85651258bb644945b04c9b930a326c4c651238d8a431a87eca7915f243444dc89db140e350c86c8b48a1db)) (q (ReplayFast.packedGroup 6 0x9c26f4c98d0a8237963ae8d7e9b73140c5604daf954a01cc64f4acf959e1da26bfc32f131d35ee14c82310f3220ec46588ef16a630fc5fe8e531c161afc1698cb0865f0cbc4c54b69855a08cc5b48a088a831d7c2a04d7980d20afc2808e5c9aeb2e5c13f4d3d975a22ca436cc3100fa0a744368884995f29fc6d74ca789b213844884adf86da09b4135804902aa2b7a5cac151001519e63c789828c2325fc4be897b13064434308466593121b145ca4541930e26343ae8541131d13ee57884fb116515064c4850d0c5619742a086550cca26146068679194a1b1464d4ca58e7626b4417878f03d515266648caf0a92147481f80d7022e2a9264dc73b12fe2bc445b88ff220d2da627d88b311f62da4772817f05ee16aa33cc1ff1f2a0e3c4c484ef0e761cbc33a86c50dd63014459835d11d612245f584ad0a3e01047b187691eaa1e444cc46779abe3c62332c98d0caa261432e897b0c5615044be8c2313120db433a8665148223c47a889828c2315b445045418a82150c27e85cd09521c1c02e4541930e19543ae865f0cba18ac2868c9b0a8213d47d38ac1071e308c4be898d181a18444c28ca712f5184639d88a514ca44643084541a05e16a4606903912fa32944ec8a13141626dc4fe847909b20e6486b836d180a184433b8679116629fc2a08b7e994b25ec4c2897d194a2622673c8ef0ed532964bf836d0cca229453283990dd6263a64dc655205e1d7432f865d0c56326c7d3838f12fa26344bd898513120db40be86750cca301445286c514ca2d7a64dcc9b1949329e1b69064994b05f44d489d913aa26ec4e88c7d06da064c57a8664994713d44bf4c9f9bfe05fc1444c9ba05e40e4606898f223225ec4c68af11166229c82f897d06da26122a0c541093531f64ed86c513a931e64d986c513711506072854098c7291c2fd4c4b9726185a612c2290d7e3b6a605c9871316262435a8bef931624a45c1897897ab264c4a38ba112192f164ea8e2312392ebe4c3898b12f626246f2897e855305c41544b5d92fa41e424c41bf805a06fa041c08314392d463738a0a968f2d1c4ea46dd930e25fc4bd907916910c4e016802f0dba0c4c3c54b4ba21a3fa25a3c99f13de24744b8812f1d652bb64fe8a631391072600f81c895c716e44c14ad58bb2298421b85f0956f44044c14a9199ee3d9c67585930b2e2b1a449c8930a99224611989f08a830074448854094a303bc078826c947f271c11989c8945b275c11989d8943f17dc53d8bae8923091c2ec8161052a33a424888b2916b08e436a8c7890db209413f48698d4a0b943bc4491914e20442488886905f26a42b689ac83d726cc362877f03d641fa1ffc46b07fd1fee5ea87b30ff5015e24b849500ae2d72406c29503123d7a3b2c8ef01c21b3617f854a8d271b341ce86108d1723743d98628885b10b430843ff8d2601741ff46298d163d5a2e2c5710ae6286c3d3853905a61db22a2c1870d9e3d2a1ffc69307fe1514214456384563c7a2a5cf311d1d145e298812d0b7d07ae3bf88fb117e23ac47e88a91f463c4c3328b6114a2103c0f580e70866339c71f44fb914e23ac7a444a78a8613ea23bc1611e25119603980ac87bb1b1447788e9172629e4406904a871b008c6ba406580ca12ba1c5c5ff14590dee2f18610839301ac0e443578f5e21b41e583cd08121192022c5fd00890c7e4668c28855f269c29989ac84c706246748247148a38da0efcb050f0107262a684ae833f15140e441158d8a2fa205cc93513de33a44b5406d81c2282a02ec62b0172108c1ab80450c86193c32485171b76152c2a18f950eba1d7c81b40458eb21d741ab806d0172108c02e838d071641d4330837b205e00241ee851f008a0d7431590390ebe04540cf8a75157622d20cfc51f205e40e408a8c0d210a098c47d90550b8a0abc55d8fb0822b426c606898f1c823f3c13188fb0f0226344c290d313123b2418f847680bb1d643ae865b0172108c036837b00ba0ddc1aa8009000e18041ab804503be1d7c0cf8563022a0abc25382e12241129e32d90f6855f0ac453a82890b923a7c0d3419f8a8e0aba08ac62b0a3e129c81c80250ac6045489082c90b5605fc0cf85cf86ea26320cfce41033e3f3c4c68987131205ac5e2904a894f3904253411585de436c7d88115051e0a243a382b5013200b4087841e822b04540d344a7931a111c0b583758e6225f20efcfa70ebe0aba0c9c93113a627544b38189209505be497818912c901b63ae80b90a86152c2a684a706ae108c1ae862b03be064c6dd8f950ebe01b41ba866310d20af40b7826e83bf02e42a1854b094e12841ab84230a3e0d7431586550cba197c76e8dbb00123e543af86291846077c55782ad2079077e2c090392156173c652877d03bd18a653a8cbf1576318a30ec5d915e1173e4c6898f223a2c0c5ca45b58cea266a28bc6430c9e0e321bdc6550cba0e321abc51701710cde4bd898312fa38844c341fb9f1a1da20c9c37d00d9045610a81fa81db37a447740b9808a01b4003800906ae0d543af8759017214743ae837b01da064c19b8e830eba42345a390cb022a0f4c54885b48b8b2d2c81a45b58c563f721edc9831e1625f20c9c51d01d2174c7d383db083a11c4859802d005e1804321865b215a069c86d8fb1051e0a2415a903e81db0dec1ab875d0012) (ReplayFast.packedGroup 6 0x17542e680f3033e04fc016802b038e1c5c38a86950ddd2ec61518a888b9708fc0e781d102a23f840bd834903ee172a349c5d9103a208440f8887116e23f424184850d2617ec61a818c96e72e4c6eb85fb02aa3a7251fc293052e2432075c75d01d522466a5890a8f5b27cc4f589ed112227d2075c0eb20e5123651f89c081d7261c4c1898d0f5a12340758581176225f42998b7297630ab415e898f130a25e44af89291e821d7c88c47ad891a03ac3789039130e1eb44c148e18fb203823d6c98d0b021eb42c082ad11c112362468982974f0a8402a880d9b2e03823d6c97d0a66236c4a2448d930e03ac022848d0e9e13dc3af898d0b0226144be853312f61d966f68988891b263488680eb0b021d7c7f488e914f219944c740eb808a1d94417829105820ac41618987130642a4075874912fa135427b848d0a662032075c97d131a14cc3d64043808603ac0374b77858a1d3a5b9cb731289290e3958a4304d9236e817897d12fe263c4c69079130a25e426b856d16f244743bf8ad111de1b3c180887310fe236c6ae8a1d09792dce148902f12fa26344bc911d059e23bc43988131a96242c6af82c521523e4412e4b69a23a2c7e56b8d4a945b264448680551a5128263af898891c340bc4bf897d131e26344c2895f12f22de458046118c222612417c0450e9520364c2841b963e106a3d6d0a912fa41e44a290a5150e242a3b2c04514d91a1e31b89368a9f251c3cf895089f72614494894512f21b944c440458eb2011223ac0931dcd111e6f5898a887b1f6c24a441b8bb225144be892912f642944c1890b06da11f439588aa87b7260c3cb8978871b25744dc89411a86386a1bac9cb137e1e5c4c942af930a24a44af8deb12f10116022898684670a541518908833b238476840658e8225fa022c75d1bd2196c32c804500ca1504315819d04660f7427781ff1f2a122484684ad071e147c3af80412016357c4c6898f1f9e10f4223816a84672634032819d1bd2196c2a0862b04660abc7d384f50ebe0e3c267807302fa262c4a28989176624a4406895e855f37a432c8541038908ce032819d1bd2196c32c85410c56071427a875f14ea3ce20e2c75f038906766f48659008a06741ee906e833b26346f4865b0cb200642a0862b04660abc1c683751c82263c4c5897f0d7624a44af897b12f206241cc819c871b40e4315898b131e25ec35d882e86eb141c09e82c3083e00b477d42af8a8201946f4865921b640e4022838d14ea0ac426a875f131615241ba898b0c5625f44bf8479055e25ec4c485e1063d0e3632c865b21b640e43158e4112fa262c4bf8479128a0e344c7892912f625e435d84d917b20a7c167831f1cfe19b434386850c121d940aa8813174d0e3623c8729131e24a44bd89790d7613645ec829f1cfe2bc4343868517261d921bac78d131d0abe4c7897b0d760e64157431f9ab62bc2157c729185e0bdc6628c9e8467337c846898f131625fc4c1910d0ada0cda08bd08d022e43ec7a383d3046640ca08bd08d213643ec1e987690f5a23c44fd89af13d60c7c4fc40e9941e1aec50940d79afe2632032c75d055e13ec02283dd0392196c32c854106ea01942548747071a009408b851d01d2035c179802d04d611d46ea4117883618240b683fd001503a6074851d01ae00ac08b8243068d0dd6315837509f6196c2a082af008a0f74846875f02fa15340b9838d0c120ae43368f771f2a262c1c783db131113ee3ae854f057a19841ba82af0a8218ac0be875f0d5601741ee84fb0cef13bc3a644fba11a30342868b7320d2413c33b8fcf194a13ec5164677942226e44ed854909f5153e3ae82af0a820dd43af86ab00ba0f7484686770572153a33bc98f130a2ddc7f8454f855e150433184ff0e9915267e786b514190dd615782ad06ea011432d81c9071a1534012848900ca12a4280854905e609ac0b68ee700160ff481f4549855a0e342a684a90a02019424481c9004a153c0b68609083615222a7c2ad1dce0eac04c4375855e15043ae837509fe2b021d5c02b061a069c2d543758ebe1aac02e83dd0c560dd41d5904e87bb150c27e84a886eb42341ba83ab89de2b021bacc0d055a40e45b9906916d228444dc89db0d6a13ea157c75d131a0abc3af8de90cb619642a0862b06ea05f41d58e351f4e39041c7898b131219c41edcbb31726232c60543aba11a25ec4c583db13110dd6157875f1bd2196c32c8541055a357c33b8f7102e63b9c04983ab06ea43ea1d5cd5f055a38d427a83ab1ff2153c136437586ea18ac2a0875f055a262c846873b131219c41ee8518855f26343af8de90cb619642a0862b14120abc4c7897b20723f3c4c5878d131224a4774882f0ce22e4c89488cb17dd0abe87d908d19be2f9c7e783751c1a17843388c9b055d28264c7897b207238fc5048fcf06ea25fc3c682ad073226244be90790bc213647c08daf05ee30ba504cfcf055a275c50489c7209226d482284d9176222e43fb84c100e637c4726cf711dcd38fe87d908d19be3f3c5f38e0d0ce238fc4d689a7135222245818f509c7f17847e78c9a9c1b40e483489d50e4e3f1a5f3ccdf13ae41248288e0c905f25fc83c892912be242c1cc818918622f9c30b42af905e0abc5db89628cef0ab433b47ada1f642341198a3f136a1eb44f84e0586da26e20f8c1ef03e2))) (q (q (ReplayFast.packedGroup 6 0x263c3c9890b0eb2260c23c910d19e1343e687875d2071343e128875921b615944bf898d20f225f44c1910d09ae1d744c7878f19e2242c62c86dd0c2221f46b38b23110d33c626b8b4d1c1e21bc4af8a7915f20ac45688e931a39316616181c78a123942032c065038d044e28480130cc232cc2d2811b0226316256ac2a11211236e1628bbc838f00440e388718eb22632417c82f13b51dce1118cf08ccb197c33247538cba343a0e3c1c712fe40c44be8763221a260c26b856512f221c4167875313160cdc70f8d4512151d4e4c587331f1a26143b9862d11de22a44398d5d15a910862108472838f1d8c12886f1130625e4886879d0eba1d4c0e388da9dcb1ce47b04ee38d06058c5304ba7859e2e9a6bdc67f1af51b363c886cc8cf71b2c33d4b798e5e2de2248c73909213b6e3bd8eda99cb135c6724c878cde321a106c74704193b4e39e8ed298c31cc463045ef89d217ba57ec74115f911d600284748d171cbc34546298f2218a230ec62f0c39151639d8544946318d45184e8989ae3a22511c7391445145623d85148f93092c3e445498de215225d3c731174d35ee31d8d7a8b8b1e5c2e24da58e823692425c799109519ee3c7867a80af1ce402b4b798f1e2de254bc73f152d2a9e39c8aa695ab1cdc56a44918e86124276ec77b21013b6e81c908699cb11e46724bdb8e7a2f6a521c71f14850676149819c943f1cdc50f486d8e8a21b20c9d02b03250836158820c900b0a8c40241b38c6206ca769c57d1df931863c78c609d931cf478045ef8f3e17ba5ecc73d17b138862718e2095fb0e7457e43978e760e5a612c62d1849098e14f82628d171e443454e2788f2389a5f2c73b17c933f63c98cfc9d8706247ed4e9d8f223eaa438c53510e1390e3a28e429d2f18dc74b46298e5e18a230ec7410c392e7e3a18b9e8a8b18c42a24cb98e6a32e2518c74314613a263988e889763139c5d846c78bc21b1a578c74115e13a663cd8ed29d1f1d0c7e24e8389ca3a6272ec7311f69394e3c78f6e9c7f092c7ef4e1b8e7e3f32548c7991e151f2623f87c885570aac5484c518e763142708c4d9211d1526305854889d713ac8724e0d88f640326fcc4dd1fcd2f9e2368f96963b0c745f342a7854e2c7261cc77b187115be2b786bf824e16e2100c6bf0402184a6f6ce11223914c62988fb69bd327b45018a011ab626c26f2d0f312dd375605a8ee69b5f26644cf8d5b1321365e4be87391289357e27c874e9ab719bc7844d0f8a121d2262ac717190211ba417c9950f2e273a2a7c951128e1e5c4ae40118eb2004205fc54f12b1011662a89ba802301140088a9d008a1d2441780bf056200443ae82c305820ae414884f718eb1d7c4c684d518ea334e4c1878f131d31d686d817d130e42a44a2898f12fa260c886890b131225ec88c895f125201542f081890c6e20145cf88b314fe23ac6d3849718ea0da46874c9b82fa25e44c7898912be24a417e81891aea3b9205fc045017e326c41782ad00221d2427b875f0eba33162c08ca592f22ddc4bd4c9b808a00443a484f90eba30be4c68891912225f2605c98317d313944854b91972218dc319893c972326d431a892c96ef26244c789870a96257c49482fd0c6e44ac7724891930614cc88f88ef10e62514448897896c7365419b4505890a2d8a18fc16d1dc502862b680a08023011418f8a6d063e011413290db063e14143af897f008a40ac3ae813f2152263c4c3897d20f225144af89891216369c26d8055052e01f43f2881d10fa02ac4158ddf1eba130410487cf03120e640084505931a1d7c4c390a90eba436c4c1897f20f2263c4c4878f0ada334a18fc31f13190fee2838b76863f02fc282831f008a3a9c075841307f6152e0b882bd1dc5104e28382bf0ea10c7e28280bf008a436c18f875d20723904209857f12fe242c4c3897d12f2263c4a2898b05420b3c55388ef11fa03847bd8d9f15d20bfc29d854a954f015426d887310262a9c671825a8aff141c79544138eba40e486d90a9130e41e44bc898f128a257c17e829301c2207c3ec84131da10c7e28285a9008a1bc43ae8ea7172232f4777874909aa1d7c4bf898712f240e486d9079131e25ec4c4890b12521e4488c83990c6e00342f08afd0dd62fa418f88b90afe30bc42e82ff06ad2e46022875d20722e444bf4be7947e0a6c4834b918e92141c4bc897d131e25144af8e43121514164c68505130d2cb653786dc8ea7337c4c1910d12fe263c88f856d11de21fc36e469582da295a332c2c50e95141605f80450eba16044be8983221a25fc83c898f09ae1d7c28245d592fe15b426b90791e423262282cf210cc9071e2c0897d130644344bf8979131e251488f856d11d2387c53c890b1ee632620cfc2bf1b2902fe05f898c827f141c3a940bf817e37944c340eb855a1d2a05fc0eb008a20bc4be80bf1f320ae416082c3153a26144bf9079128a24a4485897b091e2ec205fc0eb008a2a74075882f12fa011405f82ad05660ad44c2897f20f22514494890b09b62ec4753897a817f40bc075882f12fa0a440228987130a41e44bc895f0bb204fc28382bf058a02fc4a290a912522e444bd413f92f225fc4c380451216067c4bd85030eba04fa0cfc4db06da0e646fd8c31125221f415e8a7f154e251205fc46d0a0a173405f8df907ca0d54596413f88da) (ReplayFast.packedGroup 6 0x3c344f741178d7625ec4c2895f09c60db422f85d91c360c8c784890110b21a04341889f022e0f3a007c97912fa261c007898a822f1f042de400f8d7625ec4a289850bb2003a06bc0830eb2045c27b89871a4e035a08bc4d30eb200442b2831b0106357427c84c70ebe045c67882ad1c9935762698019002215940418ac1192a1d7c67844d38eb2020c18d86eb09a61d7c08b4d439252242c31a823117063fcc09784e50a6a1be47a68d0f860232c21ebc4f7011e0ad46af8c9507ae1342641cc8314cd33c64fd831b19e2281c4e589a513ea28444a08923137225742a4800d025e139402a8e6d11a61fb414f80ae99e325e44c1898b1f9e27ec18d89870e76415447f88cd193f25ec7368928992b0aac04782b508ea41c2545ca8b19072b1c5524b91856638524fdcb91140624e431f89b0822f40bc08b46eb85662ef2269c2b318a5045e2468c0d219627ec08b8fcf1bd1119623284d2816302c43754c6585260a644924c2b934236bc4cd47bf928625844b58e831211145e10981ce80af2b1c146400f86da138c22f8f090d021a0c28b88a910e6216453183cf02b6003c3df805697330d1c1a080f102812e2e5cc878096f32b643b64b778fb62d325b1c16f17c92d76161850a962f0b0c6ca4b1382e24172420c2fd18de2bfc50d85c50f4e23d409682d310812bf643987d9092a093c1268e5893f727ec4fb89eb13fa26bc54889f895f716043bf4aa788f22bea246c48d1385291e010801f0d5d290e23c85331799287600f817314b1238632d854a916b18cc73548b199be3dcc816456f8ada14cc26b8f7b1c3e23bc47488f310e621fc53c889f1aba353457f856f010908a617c822906550e6e22f8ec70df10dee3a0839b06f51b561cc8c948c2319546be407f80fe1ea229ac5350bab04ac2dc45179136232c37c8229064615cc2b88a1b0a2e3b1a191c8fd1196226c19185bc8b87049c2de45a58d0632c2191c78706461be22d1c24705fa0a4c470459b939627d46a18a1312ee328429982471f25123624689ca8b330ae453a8d470512170c74f803087ff08e436a88b506920b841ff8c6687ef00442c390390aca25fc4c3894520f225f44bc898f07ee1d644c687910b32262c35d877f11fa21fc708897b0b360ab41a9459b8aca25fc4bc879113161aec3bf88fd10fe38444bd865912be39cc209890a8b3300442c3898f07ee1d644c687910b0a19541ce80eb12f61d7c5bb43f78022161c4be85850aca1d644c389850bb2263c4bf9039131a1e446bf839d12f63844450862f10fa21fc29d839711d623f431486cd0f050e7632e850308da1d4476f8ef286a7140c47243378a6629fc4758b131d11065e0b8831f02b307440e6820f0355020e4c38065010605644a2875d0bb21d64008856506a642344be897f1306262c886898509ae065c19b435380ca020c0ac89450bb23d944c24159930e00442b289450eb21d740ac908d12fe25f44c1898b131a443426b83371afe065e32c8a6c82b31d7481c87590022263c7b2861102b21974132895e82b3263c4bf897d1306135c4c690790f1e2bf439886f10aca26143088b790cba31644448c350b4a242c36787d3125201f443d81890c6237fc43e839b1c91044e4598e8e8107261c5b18987002201944bf89450e82020c156897f12fa260c26b897920f21d644c6910d0e621e743ae85a3131e30ac55280731a9a21f453f88eb110e1db41648a42810725fc4be898309ae1d044bc9079002215944af835313161e7c041898f0d760bf43c388fd10fe2e4c6a6887b0dba12f4485839d0736044c52389290c6a184a041c3531316257c4bc907912fe00442b285990b3600c40fe81971252020c4c281590eb244320acc9830f3e25f426b83f681071d644be873512fe260c26b874120f226348868d7b115221cc43f8db716ba347425e8159006a020a0cbc983057a2ef40cb43f7866e2f340cf890a832f262c4bf897d130a3df40cb897a86a725fc4be898312f200442b286f10eb22634886879d0eba263c64c8b79130a19542ea432f925628c44b04197857a19843a540898c5a30fc4588b9e80cb3194032407185823852032c987002201942c390390b0a16242b2897f20f2263c01880890eb225f439c803120f225fc128807112f60e6426c8b8b21520ac4185828b051201cc0cb8c9f0c6e24a2038c98d12fa1ce483c82510a0601c44c5878d0d761dfc53a88fd16461f62044c98f12fa14343ac897903fa1ce44c68791011225ec1cc84d91c222e2c57e887d10fe09241258a7f11fa3cbc3c18c5106021ebc50d88650f4a0fdc1af8352811325e44c68791059e1ce412885030112262c19786bb0cb21dfc47e87d9215215fc472890b05222a9a044c50312f226343c881fd0e72094458b865d0cda1d4452688ef11d21f6453c82492152092c3c190d1056a0acc180868f121624a450e898509b618c46d2407180e2197404447f993b61e344eb40898a0611b475580151de501c609f813d0586141c62c865f00323bec06380c5011200c4038823906161fe22e5c2c10b963aaa58bc65d08da2c5a032c06518cb2d8c4c34c2185861d2a2d2c2c1047e320c2d2811d18c92d8e2f08a088e2b1c54610870e80cb261c008806512fe1d7481c8d0f0aca25f467882c30eb2262c4c1898f0f26135c4c6910d16c635fa678c98b1306)) (q (ReplayFast.packedGroup 6 0xf9609f850307ca01c400a4c0b891e2dfa5f4c8a90bf2095c3ec459b987a436c4ae8a0d13fe176c2cd4b998586289a563c587158e293c3114b63843e1bb2200c3ad08012d4658e89d69643272c4dc895d1282248c5d889fe963f1c9c7814aed8c4a188410e86ec95ab19440cc862493e31adc4e2438d8bb60e324ebc2fd17151fe64cd899f0bb630aa2c3c6251eb21882224c3b314a6002a222c449088a1882008c623089a1892007c065001e161c0084585963a2b521fdc2bf14bd0fde1cc8e46873b31e44d840678cbe0fea032c00f00ca160c0084065801e019c032801107ee25142c282b90eb20e741a990728dd318d45c143fd87fa10a20ceca07142226944bb895d12820b3c118818903391a1e7208a051426268c4ba895b127e03a463282470b9706245c545b58c6a39fa1ffc2471975019e007806700ca00441fb89450aca16142c482b91eca25fc4c3897d131e25ec018898509b218bc2ec83ff2232336a16fcb2105be26ba2ccc65f0b960fec00b42df8d0e27da0f5c78316061daa0eeccab208e0bf42da41a983ee05ea09ec00919d9019e007806500220fdc2c28589128a16640f5800f00ca0fdc4a282b9002216242b290390eb204f400b8f71079e27ec4be875f00ce3f3c7cf907b03520774111834105ee1e2447e887f1726064c23c848f13e23afc7398de519d224120eec067207207744eb89d50ff219c462d41dd80ce3f3c81c8479091e41343c68db311fa23fc43f88cd222a27c20d4c97d0e62019c7e786e913f606a481c82c905be0774576822304420bdc3c488fd11f621fc5c988eb032611e424789f1209a1e346354aed8e62019c57689d313ae27543388e2a95db1cc40338fcf207211e4247904d0f1a36cc62288fd0ce221fc4f8413d827e0b0c09e85071df6196c00c4a8b84da009451ac0ef069128062838e2d0cc61d224f8c9c5140238444d94067940e26e4508863300cd1d9671686628b2b071451a86028b271e340ef4427848e3b9220dcfcf0f01071630381f70c05020e123829316f1003e041800f0b2a0042007c083038a304c00781eb8eb241ca007c00f0106071460980110b2615943ac8a8a838b1d7c04180110aca003c28681c50eb2035c6928aed13e2106c536862b131a334c4c6817d216e109c0f590ef16a214cc66b8be483d7261c4c2876503d527c600781c50106349400885970b260ac44f84aed8106003c0e28d2501ae1d646b386551eca1d2c3a4829118e907163ac81c49517423427b8c4f162e196415882c102fa262c4c3898f002a1aec882892912be350c47e81890c6a0e3c625441b930e260c886898503fa106a4f8c0310d5f08e41858b988c332e4c5cf44918c621242213c9c316c62712155c4270d5d065e14b8ba081af0b0432f874a80af023c15a805719d5003e0088565001e020c06b87590556065c54586550ebe1efc4c3858115da0a444be8b1f09ee326c03984d1071e263c64c88fd12022e4c44f898313122fa430c89f112c206244954b1f8caa3312576c6550b02313c6524a8b8b022a2c32e8019131e25ec4c18b1f03fa2bb258fc4f9057e3264480889f11fa21cc4c6898312fa14cc271898515c60db40909015092d2a2e3df898f12fa16046058a8a95db25f4545cc991202227c4bc89f1931a260c448c533121604bc57141978556003c06b87590b02020c00885650cbe29f43e082bd09ee005c0cb898f19321d7c263c8fb07af23ac5a5898c8557003c06b87590b02020c00885970b26159415683d70ebe224460682ab1e32055464184c70e9e18ac32e89f1130e42dc39d90d093e323f447d88a911d62d2c576897a855713e41554891855a195418f874f098e3b9a1ebc65f14fa131c54540d7810600442b2800f07ae1d642c080d70f8226344c7894512f224a44af8e6519311f0632f811681af16040be898f131a035c64c88fb11d6442c88f43d780221594007808311221d7c3ac858113e2263458f8b4b07ae263c3e0894493e3197c4f848918106003c32a875913e2263458f8f7311212c7e4c6808300322c7c4484c2f83fa260a58fc4f9192927c608b8c2e8f8323bc474887314f23e1462889c513de24746a5899e83af075c4e047b38e2e1c3410982408f5b14cc58f8f7a89a71ecc2fc41fd83fa269c272890e83fb138c274891081af26fc4cc89f312d6245c4a882fd048e2e9a007c98f001e035c4f8898f001e1f0406b817d010600442cb85930aca0c6c26988ff1202240c466889f0f72262c4c387ad189e0a440fe4d4387ca0f8c20e847283fb1aec4be8031130625e40fe8d428f83263c00780d70f8227c2678c979125226147a0895e93e30c6c4bc8985130e24a4223895e8f8335143d6898e8f7f0afc6af47ad81ae05f418d80110aca134c4bd8901113e262c4c1897d173a1d64299898c801f035c0be80110aca0c6c041800f09ee1984556848d1316263c26988fd0fce207c5c987bf130a1eb4148874e8f7f035c041800f09ee2ab42468e548f5b42a44be8987106a0e3c26880730f7e1e1e884827a89a743d485a8786891b198408bc2c51abd003e4c78759010600442b280d7001e005c269848d0f5a06b408b44d3879e30ba007c1ad02fa0c6c04f84f9058a236c58587510f5a18ac007898e879f196c15e8196822f0c6c4c2898b02fa261c7c5811712f10c8e4f589f1135a) (q (ReplayFast.packedGroup 6 0xe941d686070c0609a434e86a1021a13f425781c9167e147c58181f30d661b5c2c08c3d131e32d43bf88fd120221fc44f8547097a130c2408bf28a8f244c4e78ba313290436068864916f603ac53e83550c061a8434e8611075a0d641d28749166a2c24285861f0c461b5c36d86ff00621d842a3810c8c3f03443248b7b01d629f41d28b090e922cd428583550c061a741c78a6d02fe069430f821b160608643c5864a9663268c29589928c97263c58a864a965727643c88994962b41844c6464b92be30f432588fd1ece32643be886d921625ec4bf892920f221b2325c87f121625ec4bf90791861034632488e101a203ac3a48a7d162a13fc28183d1199a192a58ace4b07662c0c0d280108c97192447080eb14fa0e3c3a484d51612034428583d107aa1844301866d160606943258761184621344c14b03841e2caa53ecb310c8121364bf897d18c22632371c6410db21b8a068c64900162c5453e80d10b0e00c47ac83a9041e2a7438a47119ea22632068c649162a238450e8a6d00560244120884d160603446bb8b3f0e2129f6324800b0c46189436d8d3b01222c0c06886a114f9034606890949607163c27a84ce94fb19241d48b1511c228745368b3f0f652136048861f034a404c08e8aa4908f197c53e44398b1a17320f4c847109a1f3c00e843903d11f463e88e4e880f1da43b6840701ba0b6212fcb030aca07fc0398d01223e147c3ef804904bd2a664b5856912d1097e5b58a9904bd34067b088ee960713bc68080490956147c5814d01993223f4409898d04bf42a44a287d104bd1e1e41b8a791076207c39f8c991a021e1a7b0c81f16d72dac7b04f5389a2133408d8f529ed3262c4c28835130d3d868548f609ecf42d43c04f618f0e257a7aac4ef1ea93d7e4c1897b1a06262a6e7c4ef1b9d3d5e2778d9519f61d346db865b0ca20af41598f5580823d546e7cdcf03fd3d562778f53005a046c5758f949ea72af404b84ab000e15641c34041895a402c020800703fe445c2684f4b80fa1d1426f8e8a80bf140402f4f438d023d0a0c6c743172621fc40f84e1031937be50386350e6625dc0c4817d052a091c3b48acf11de207c6f78977140e05f40c48f5c828b043c0a24f4990aa2be46fc4f4789fa1d226f9cf0b18aa1de43a581ef03820ce41204b2582aa096a530c1610c7619fc5f1422b964e08ac02887a6918b122c2808df31649175612388a5115e28ac40488191eba06d4051826083cb149c2ea41af94c21bdc46281e5035e05927a0c9c113be14844f54f3998d2279c4f98521139120360fe89ad09ce245a3e2c95313be27ac23d85211c390e7e4088887073e096c12587a1059a1f0a353c2cf1019111639a8ade87c3263c4bf895f130625143e2890a8743111420240858f5e214c23c8d1d097a021400083a086ef0e941bb83e086ff0094353837e9e6f11ec23c89cc9e5706ec3124c419882066c7b446458c8a180a78fc06b057e14047f280c69e173c4c301802f04263c2c3864f138c06320438b8f0b87b22cfa784c47b13d10636319818c886f10dc24d4f0592ba27c4491881f10763222581cc991606447a733c2cf04621e6c73383269cc70b3c39982fd1ef6038447a8813103e1ee412e8e631c6d3c063ae898090ef0a84167852b10ed3bf639e82a105fa28f477dc81f01c13bce4c0856913050dce30e83729c0b272c70289fe9dd326344c5879b12f109e651f82789dcb22a47864e4582e61812213c90b084e2512342c6851c8904ce118818502660caa770c5db13353b563288b7a9beb26544cf87451c46176c6fa46418c82188275fc99d136239b449c4bdf97be262a0d5c15103553a7e4db8c6b13f9332e06f8fa88d731ae46654e9383364042741c673045a1bda735ce4d131139660ca8010944326fc51089ea97bf25f44c1898517be25ea726c97b1e1a2612724ca4514611b8e32185868683194437142f586820d1c17081f901e20bd226bc98309ae25fa623c9ed137e26b470889ce86470c8c4df4b579306242c5ab89788c3b103c20485b68c2b25ec4c2861d12fd11961cc897e831b0e6403e8c311bba311c393872b090a1af430a8e2305f606321e0c38f07821192604c4451812180c52385949c8f17f402e4e3d9fd22632200c4010061385632887489bff19443a54867848e0b3c4334de983363fda1dcc3b91a852b6614f890481070b3c041486795b2219a0a3c147145d34f62ec82471d1e058469e4de58bb236ca50ac63b1e05145e0188f590a2d017e02f84ac9127140477b8069057e224c28082bf142a01743a744bb91de23ac43f84bb195936be85488ef102636bc4a24db78a0238b26d9cd5b0e5637ea6d7c2cf04b9365627f8d7d8cc21d226bdc65914e12de63998b789abb356c1cc872718611b5626f86350da9356e1cc874103120a7403e8e3d1d1d1b8e3718ed499af295c676817500460e12669c4f5200133160cd82b31ed2310265dc94512fa25e44af8e4312151ef64bc898b125226244c687bd128932964bd898b0c7e24a264dc6511dd932567708aae98f325fc4be907912be39cc4854c75857e289a0a1ca51028531ae2ed8d5a96bb2d743a54c458cda34622e0c9a305fa25d2225c44b089e1882107c213041e188a10cc5c10e91085610a82190c4527c64ed895d12ee300449149c793e2271a615c3b11f4d) (ReplayFast.packedGroup 6 0x244448c8915121e3cec39a847b03a5086e09782d306ea25944e5821b13790b4e1388797131d09c64c0812f04e21cd44b6821b13fd09c623d812f131e15a42dc889b112e21cc53c84951e76425c1b689628433192408f87bf008629b42c081f104323ce4138898f00863ce4068902f0c921efc53682d3121a266c4b0892b1326265c39f84e50ad211ec1798d13133e176c7eb8fa30d9623bc47486c915fa29e463787d285e70e3c1d48991001a18f41b68a8085a719243df890b0c921efc64780431e720344817895f025e005432482d3138226f42b48f3b1e7a240433a889f138a16e468983a903f90b4e17e873f025e13941698f3b15fe127c3c089df12660bcc2df8899114623ac3dc87691c160cac344820510810bce2b284e5025e114c5d289ab001a18f41b6845905e623cc41f8e0b0b8a089419542f38fd621741e083ca85a723ec480890311d6227c3dc8f310ed216e42df832b081a3d342b485710ae61f0c79f893284e324844d189751392284c4f3812f09ca086e2b48bd11e7508660f8864914da010c2c080d1023e1efc10c875f043623bc71e421b931a207c4398b3d0b0240bc4be8b4b130a257c4c789791252242c6478feb025e139439f88e911ea29e43dc8c6f093e36741948563044a0b4c420836308fe32e210cc043221907e64df8a21101a12520e9cd0911f9047e021864914da41e40e98c75023e1d644c1890b196a40b40fbc97f12fa257c4c7897913021e5c2908bcc823f1924536804303a631d408f81f18086260a08fc581167a25fc08f898e83a7192458480430c92142c3a4411f8ada2b44022c8fd10fe31e2021c0d10c9229b42098a9d16f61d243a584d50a0613f40218007001207c402287590eae04341a8897d0cda1a943ba8ebb00920bca069c5db0fb5026e2bb8d8a808b192454e80eb16f6010c004809b16660e3c3a484fd0a06104c53680450da6188c0bf895f167a21b2022c64901d62dec0218009013601144c7409b8c921b5c31181a504362c0c10c878a808b1924075895f0c921d2427e8a6d01d62dec0218009166601142098a9d01a2140c3bd831503e20eb41ac80070136074c35986db0062047c0698271059244820e9c77b167a2ccc1c7862302fe21b2022c649153a03ac3bd8c3d01a21d2427e902f16f6010c0048b33071e1d2c148850309aa104c536810d03ee011434f86b30c460694581845307650116068864908262a740758b7b0e92135428184fd00860024599838f021a1dec0f8834b000e16a453681d3008a1acc31181a5041e319c38786b11c0207e489041d392ca25b449389630dfe074c31e836d0f460b24889404589aa04340fb877b187a40bc0228669165e266c4d789df0db20bf42c446698cd226444d589b305fa1e44295867503bd19a6334887d11f61b644ca8b2b16191b666188d8b0aee2452334c36d114e29fc73c8f2f202e14f429589330c963adc2fc41f7936e248449f8975139227644fe83f3001a30c431e8d8d079507c6021864901d62dec0048b33071e104c54e874b0e9213f428184d501a209a40bb81f103ee1c3c38b86d708a619a2022c99305fa011234fc69f12da176c4b8469f9a5a1ca436c869f0f221e0447e881f178a28f42ed89188db3411c17e8ee08d3f24346fa899a8cd330f41d9c97d12be26144bd897f125241e46a8863d06da3662021c6490e92140c5bd8a9d14da0ecc0218f6b0c9203ac5bd8a6d153a1d2428183b31665187e295898087670ecc725802f0c3d011661e89651376272c02289bd1d3616265378668808719240758b7b00862cca086c10d1e6e26ea138cc3d14fa23ec38841d3a05e25944b0896d12ee25c4493896312ea1bfc31e836d0f224492021c6491a261d2c148874909fa2dec0758a9d0826034453680050136188431286d70db23d640bf81d306a21a7c2c48315008609c41648b07167b42d44c74b07987a257c371881d14fb23ac4f1c985131e26344c48b1516c11c4658a8f66823f162428e85c9023d1bfe65589748dc7354413f4043808601bc077811e8d3f19243a484fd14da104c5bd874b000a0d443b0466b9942284a334c7810f1215dc595464b93be279c33a89e287e726dc1b689fc874314ac0ef435186a209c41748df708d61eca1a8c26700de03dc3bc41d38c921d2427e850309aa2dec54e80d114da19b40e987590d4637dc138804912fa3cdc179c98512f624a44c485db06da18f43d141d3800a380489081f905e507264b482fd132d034632480d1001205b43a481c90a0613f452b41c98c96190436b864901a20c7c156800902da34641d08c3d0e921a7434786e301fa1acc52c80d90cda181c53685811306072434f84a5131e09c43b082c91ece143447d88eb117e26244c6876f0ed614dc38d86690cd60d4421983f310ca00740e987ae8d3f160461e898f12fa3d9c47d88eb0e210e8667d8c1314ad07263248a6d0c96190436b80d102da346434e85810e921a3c35986e30d3e00241d0866d0c0e0c7c15f82ad14b2260c37f81c9131d1bfe61e84d502da2c1c252898f04e23d9c3b082c911fa23ec59d887f11d615944c6876b0e3a12f44bf464b8c9203440b6860711c22cf40048a6d0e920f4452b8cfb1c960ecc30fc6d903e50726816884c821b3cdc62440d181a2192453680eb16f61d243a58b09166a29f426a838f06aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc3e38e130ffa17dc0b28255031d06be3168ee30d0606ba0c7c14d02ca091c1298201031d052e0d685d90e6a11ec3ec88a90c5a2e4c439836d14c617c4341868102960aec12b8c1512a1052e0a585210a5a27d40b287c7106a092c1c987a885771cd445488730bee12740aa804905752cbe629801684af1ce445488730fb2298c12b849c96571aec76247c592321f144cd4b2392a2273c48b8b85146e39ca58fc5e1048e2dda545c79f08be1b6252ec6611535065e12381968ec3136c6de8d1c87f339741d5cad71cdd0c2e27c874709de3dc4321800f08ea3c641d58ee7001605cc30084c906b60fe43b0830f06151d862d58a5d068d0fe652881408617351c185840307f23a1c3b08df715152c6e398847b09ce39bc24a8f2f00a6013473a4b0d8bc633d228bcff70056145a066c4d1019a1332554c6050c0605cc5544b0780d6154c2554b0392461adc48e4af193fe27ac2b489de8387070c7954ac78c460044376464d833619346e84a7b80aa139c0b08295048e2e8453d8a848357197c2808eef002e06ac0e74a818a0e2b12527c95f18222c8c5408a4f12152a060868b2314fb221c43e8c78949f389c3ab8d2c891f1cf425e8ca7091e269a21cc439152a16342a980951d0928f61da8aeb000e402a510c995090237d232bc69d0cad06960a881a493cf01cc54a49c58eba265a45ace930a2a066c50b8a4f02320a32449c77f04161e0a15bc2b705c60d0a445c1610e6e15446d484a900920d746e3426784ce0b4a08ac5770229214e31f87b510b62e1c63983ca909f0ae43a847018e02171c3a4484186da243a41fc73508be33923f0cc39178e274a3edc4ef0752193c27687919966350a3a2c2b912f11c463cc872f0cfe315a36cc12f09d216fa33ec67d05aa1daa36ac6850f4d1ac60c490288d4b1ca4124824b0f5233cc3e986cf0c25191e32386248d3f148423d8a868c3306243c08b8b11fa1ca430c46698fd61fdc05684bf0242159420f464b8e7a3a6c2bb8cdc8b0f12042bb8bda8ac305845d645319b661c9c6fd4423848e3bf201fc56d007d0fbe23d8b8f1e750fb60c48295048e01f46ae8b8d1eb90e8e240846084530af45ac41e788aa0bf4194832b03ce08a422f85bd0a6216fa0e8c4230fbd06ae0d581d0810316a44ec892109be1604040412b81f21582066c4cb0236161a043c00d08be148423d8d030a22370c44d889d07da0fbc3f38859119a0e8c42788530fc2192c3d3812b019a014c06580af014e0a74043464b8ce6368a08fcb5900b60ab408f414386da18f4272845f066a3c32088c2bf176a33ac08881428c1f2c7c5fc45c5999e16267ea86248abf00541f34515942e0ebc0cd864700223a4c7df800b062e3ef459b447f8f8631fc17c8247049a09fc0c2816488df15447bc8ecb0ef110d628180708003000401b85151b8610d41fa44138ada159c4bb875d12d110367a486d4880f08c4319845f001a04bc2df889b113a200c42c88cd170e0f3430788b487ab1aec3cc863309ba0ecc2b6872717b50f0672383dc87673c4457842198a023c7c44984f11dee108c2af42058e662f8c67341f3999e0ebc6bb8643193a05440de8cd6837f010c4c182190aca08145ac82bd055a010c3248a6d0e921b5c3c58b1b037e2b1c01581f307aa1c54237802304810816102898e843308144c7864914da0344021805b16b20afc10c83b307821d6c7f443c18e9213543ae88ef11e621cc44f85b90a8e04bc6098cfb1336265c4c88b811325086610c83b39f922d6210cc20516b20ab402d80d10c9229b426f83b3134a25843ae86d70e8a01f410c89971d1616dc43e845311d61c343368c568767137c1028b59055a016c0688649025e16e44af8219913223ac44d887f09be1d8c6568f4b071e1da4689866b0eba192a01fc4df007d08165ac82bd055a1d8c3bd8219040a13fc562420596b20af4156877b057e0a4402d80430c9229b459e83b313060f0447488f311ea29e444f87b9121625ec4bc895f125213a4097873f1b3a158c2df84550f02081422c88408783016c068875f1fd10ece5ac82ad0c9229b415f805b0086260c485897b09d20d8c64c8901113e16e4097897886c715a44c04351911623bc179c511080e144a040c90b134602044ba405b8c9203ac02d41d39952284a01fc03f160102065099057007e2bfa02dcc1d0073147c021864914da074c17980390eba2d643a48e6905220afc67d84d500b6260c3bd85251915016e490893f13e6268c4ba89e7136e27640978f4b001a01f46df403f91fa207c43f834a80732b143248a6d0086147c0e982f30b0226344c184ef187a263c4bc8501191e257c29b853909fe13bc28084d50916094401c897e8007003409787e7103e21640568feb079a346c67f8075069a000a01cc2fd160215b447e8903103e21fc3dc834b120a243c7f585631b221f1c3e187dd0f52141402d824f010200e401f434b98be28f20f8c9e912d224544cb81c9053607c2179c0d10c9229b45ac8ac509fe0b4c17482670eea37dc3d9841d095d0b4e3bc86a5156a1a8c03584af1d7600241c341f189aa301c4f48969139a24544cb893317e600343cb8f1b025e31320e9c04303e2074c10c875912fa086e290898083a71d743aa8f38823f047c10c8ac509ee135406887590c921efc0218a6d12f2260c10d89091246) (ReplayFast.packedGroup 6 0x1d5c38b870f058e00ac36d86df043e08743ac86030c0a0d740aa86570e961d2414884d51e262a7427e85070b8e40e4023810d204a1de400382c901320a3c854894504ba203c40b87d50f6e3f647c3849a858f1a7432a8c810e1e1c5c3ab86030eaa195c3a486ef07b23c4c27e85c7058d090678982410c090d8e4a889470a9e2e8a197c4f70c9e0ea46c2844f01990c2e337863b0f2a2e0c4638a790f0a15a43ca8c870e7e1cf4185897f12be260c27a8ac086171b944a240f3883e00840798fac85cb00ac35742cd8aaa0ade1728fae84f71de41989088847308e480c42699082244210dc5ab1d9a299a0d2c5890c4105b62b38640808f0e144be8739008e251205ec5671c41011e2e780bd008e2ea40b6404781d602f453687bf008e1d2a0b9c7910999032627b8659174a0ea46bb84431a85011e05e816d0e9213dc0c987570eb20af454e82cd0de205cc1348755063606942e284c92012011c0648983059a1bc44be871d0e322604290898f0ad23b744228512834b0b34378897d13f6260c4c7821b034905ce05e816d0e9213dc0c984d50eb20af454e82cd14ae181c1aa85c513063f2c166897d02e6261a0c9c0090d2905b605e82cd0de21c7c38c86430cb2196c0b680091ee20a4415c82ad0e8e1d5c3aa8193167a263c4af82b70f2a106c47e881f04f601cc26784d10b160ed20b9c9831302148410b416d8c86196c0b682ad0eae0ae4148862b059a1bc438c875512be2cf44c782b70f2a05ca15bc2cd12fa1cd438f8719133e34144958701065d05b605e8e3302d9085e4c18979121624a44bd8c8f080d069616686f10ef60c6c59e81a482db05b410b41a5859a1bc44be871b0e323f3c20d88fd11fe24045c988cd113e260c4bd8ebf173a06945cf8a98842f196c32c86430c560b3438d87550eae064c171826b02aa17fc3bc851f042e248c50389b9128225dc006829d0a922e7c0c48a4a842f0b3410b87931305085e4c1800f059a1bc44be871912be0d8c881821711fa26c45c990ce842f1bc410b9102834b0b344be8719127224cc496819f8ad22b2a0c9c7570eaa190c32d862b059a1bc438c831b167a263c0b9d12b083505b605e8643001e196c16686f108ea3b9c78c800b0c021d543ab8ac10616132418d835b07d2263c4c1897d13021c7438c85210ad243444228510817b069405e816d02e619642858ac082e703ac05e416d817a03ac0d28237017a22c40b68f730c86003c3bd8cb5059a1bc418d87190eae2cb4868416d855a0b8c13282a714ea323413586430cb205b46ea850a817b0b343788645057e064c1718a6d0cb61d3413680bd017605cc30d82b6832708dc3bd8b3d034a0b34378831b0c8e003c76d8cb511fa21fc0c9865919be1b720c9c1a5046e1dec16686f106362cf476d88ff119a23f45c9887f001e32d4322870d033e1d5c6238fcf11b60b34378897d0e3627ec4bd8ebf19b6064a386c2bf09aa1d3a323c6450c862c22322c1a5046e1d643ab89830ef632d416686f10e321e4c022c045220519063cf8bcc846f1d544c741a58eaa263c4bf87570e3a1c6c0d2862b0c8619642ce82370e9a13544c3897b13120e6408a4237834a16742bb86590c861d5c16686f1055a08da2cec759130106963aa875901d61d24536874b0a062cf426a81a50aee26020d2c8e1059a1c643a2879512f61e0c47e887f059a1c7438c8bdb130e12f41c78ccf0c4a171410e81a50012295a166c98b059a0e121e8c2e3156a1c2451a826c870b25f439a8984859b0b342e742ed83121ed445b81b7173e088c35987150b3a0c4a166c6571b2d070e32a8d190c8a2b1475783d907a23c4c3868625038607bc1668174858f190432a874b0e921a7430186050ef20bb46f98385058e0d540de86468c8319543a587490d3a180c1328641153e10b47898b3506722ce43bc42419e1607bc1204701948a28ea32bc6570d3a3d9432a8749143a1c047898f0b04811c062aa87b30ef211ac6fb406180c2002a354c6a91c891906324869d0c0a099453680d71e9e2a7475786db034a04f2163c6490d3a18143018a811d5e2a740218b59058e04f40d08cd702ea0d540fa81ef0c821de43808716906b33b43a582c71a46171466b83ad21bd20360bf813c901718fc73647fd857e141c78346d59d8223dc67e447391ce225a1d2c70906910dde1bb83a508e6110c66746858d1e3362329c3430c370d2410882428bf3194408b437f8cb20dfa2cac6430b2911fe1628d808897002466844338c5e2dca103c20706590e7e22f8dee827b00443128cd121be04f2166c009000a2e5430d860480cb122c455806513d214846f889f485971cd416582611d6a096c12582cd1c250d9e14f81610c62176439a88a710222eac84f82cb04c210441b3872b0e4a0e7a216c64316ba29ca1ffc6531dd90e4e31686bd085a1bd21b2c83b11de3a6479886d4849f0a6c33f84db11fa23ec454881f10fe23ac71182091e4a3cc434286290e52093412787a71c26286c23f85f885771e941b287a684a723bc474881f14f21e244f8420187fe2bfa0eac80d182640b20c7c2cf1e4d030e28082bf00d2030a0a6c3b108963e5201ec5d906ce0dbc5c9847b0e76310c35d88350fb21dfc0a688fb110622fc6e18511007a10cc3d4880b10c60fd43378c5b03aa29520b2c14d0c5a176439a85290a5a)) (q (ReplayFast.packedGroup 6 0x12b42ac8dba816300e432e8649043e18ac32f83850eb20fbc4bf8f550eae1d5459e84ef0e9a0a4408d838f04ce02e44b5896112de25dc05889708173261c59e872b0e4e02e4496839d1805099e01c865d043e15441338f7881732cf439587230e4e02e44c78a3b1306106e495893b01631e5c05840b99042207c45b88fd1d1e2d7c05c89331e7624aa08dc4cd09a23d4c08d8abd09590e163ac80390cba192432f821f197e0e141f783f7129a0ae455d82e304da0b4e25182d287ef32fc01c865d0c92087c2778abb1ea90fbe3958727090226ac499891512d2356c4f04385997e1d543ab875900721974324821f04a23d541ba838512ce12044b443858eb200e432e86490cbe18ac11e8385135224c44e989d51226058414a800d0312292c67443858e4612044d58933122a0fb44f0437593b612044f44363807219243aa817d048e08f439b865f0c56087c3ab833f84c622cc6a44263981a221a11ec21f1309075e01c86490cbe18ac10f875503ae254c49b896d133627dc4ff82630eae27e20ebc0390c92075c4c341f189c60d8a0ebc97903ae25144af80390cbe3e3c324875502fa263c12382fd147600e432f892883af176401c86490eaa05f432f862b104222dc0eb895d22661d5c7d941d7807218ac32f86490cba1d540eb823d0e6e208445b87b5103a229c2ec892b12c206247478161052a07c40da423d807218ac32f86490cba1d540eb817d12be207c47e87550072197c315823d12820bf43c486c50eae24ea11ec737104222dc3da881d114e17640c48e8f02c240740f8c3bf111d075e4a4892d1322258c4d889b904c61d5c4d940d392fe12041fb4039843e1d543ac87570e961d2414880d309de13f42808039153e3bbc60e898521522cf411b897f03ae25844a1896b12e225a439b87970bb63b220ebcb3d215226140eb890d128e265c39b8a2083af25fc0eb8b011305075e47e881f1aa22daa01cc7590eaa1d2406984ef09fa32d428084d50e961d5c10f81d7055a0ae44c281f1047a276c417899512ce0cfc57f80391202227c1c2423d9306263c4af897912163cec5378f4a83e332d40f889dc83af087c4a289850eae43ac39b821f0e92034c27785010eb213f43a581d7056213fc148895f21523e444bf89831302242c264823d10fa3d2a11ec8a7102217dc2f9826106ba19b402484af0aae156411e8c5483af1d24069850109fa13fc27784d50e960a4410f837503ae261439b894486eb3e8411b41d78eae1d643aa898f196a0ce40eb8984867325fc0fbc4811301075e875894512f23e444bf89291306242c4bd84c9025e1e5c00681d721a21dfc359854883af23f448088a910fe227c2fb8d370979034e3a484d50e961d5c3ac821f008e034c28382bf058613e428482b50cca2614086897d023e25144af854f12f1047e3ab87551fc627d4290833881a71d2426a874b0eae1d643aa821f03ee110c27a80d3055a307415c811f04e2075c4e54271930a26044c7837504e224221bacc1906e909c64b0896b0f2e14841384375808e25e44c183638a420fba069c749088613d40fb84d50e961d5c3ac8755043e034c11b83630e5615541ba89df13ba26ac499891508fa26f21bac47b12f90d8e1488363056242a41ba897d0836151c4838919120a247448b890f04d205842ed85210c7a22aa20dc9df135624cc4a7891514f626f21b1c41b21d625f41b189ab12660ed61da894e86c70d8c49a89ad122e2ec44a84363808e24a44bd85690a4218f41b68495115629fc0b0889906c6241a069c0470e92135454f8eef2152263c20d895f0e7e034c4888915123a245c134847b0bb6148421e40d392be034c4be858988f626022aac94f08f6252a069c41b128a1cfc85480470aaa26644cf8993132e034c7064555808e153e39f8983130226243cb85690bb60802221c755131e110c3ac874909aa087c2a78a9f1dde42a44a289790aaa25fc08689810aee2f5c4af45558eaa30f43ac8911122624542bb8a4e8a9f110c3ac810d03ee087c2a78907123224141da890e8a9f087c0fb8759021a110c3a582910e9213542a345498c4618840bf838f097a3fec4404547928a25f44c28929151225ea221c1f70e92142c3a5821f055a010c60e895f057225e4485897f130a24a44bd8de5130d07de3a484d50e961d643aa84f71d6232d422182ad0572260c485810d03ed110e758874909ee1d2c3ab87590eaa087c4c78cb5021a011c2a382b1215230f453e8d2d088626242ed89eb138225b448c8f411c1d151e4bc877b196a25144be897f1306260448587970a42387a264c9290c7a25ea1fbc94512fe26144c38983130225ec2b383f6889f257c213897c8887355c4a9441b93d62bc44e0899b0f2e1f121ecc98712f623544be43b592fa0e365d8890a870b20bc2a34375928625b4493896b1a56258c23e8964867325044ff89cb141a2ca41c641d786ea075a163cf0913950a3e4e9857713c1087e32a8749051e135410f86550d3a18140f781550c060d743ac87570eaa195c3a58291038205d4120800905620b0c19c90a90ef2147c2508047167213dc0e18cb5187a0434163897d087a0e144ab85e112a90e165438b2312d50b1e0238911123a246c2f0843c851f087c32a869d0c0a07bc30184fd0aaa1de432b874b03820ce40ba87b30012409210fc69d0caa) (ReplayFast.packedGroup 6 0xe4324806f12aa0d8c4b7408b8eaa281a037c02912fa257c01c865f125200e432e897b0072192432e821f1eaa01bc2ec90a91216356c4bf406f805200e432e86490cbe087c4a98937135e27dc4e0896d12323d543a183ed13a100a6014875500721924037817d0916011c058865f0c56087c3ab90a9067d00a63aa80390c9201bc014848b008e02c432f862b05721d5c17183d10ef209b428f8abb0092135424c86ad10dd01be014848b0eb200e432f821f14ea0ac410e80b9011602d417182a704d6294405d902700dd02d610e8757005229d426a848b00721974324865f043e02dc08f9119016902de10e80390c92087c3ab802914ea13541588755091602c43ac865d0cbe18ac69f80c0816b022c10e80390c92087c3ab8c0d005229d426a82b10eaa122c02380b10eb2197432f862b207232d4285811f130604dc05b8ab505160bdc19987890ef225ec4bf88fd0a3e0adc66d8873182a27da045c21d0072192410f802914ea13541588755091602c43ac865d0cbe08e413880b5151a0b8c3bb80f71a4a022c81c8cb5023e119c0bc81a700120e2421483e9130625ec4c2848b008e0adc2908c15196e14420bcc289051a0cc45e981f681ef1d642458029043a00e432f821f016a0b8c3ab82b10c9229d426a87550162197431580c1818205fc14482f702f208f2060c0c109162c8485c80f702f33d0424589291306148413440f7981a122c02391190c2622cc53f821b03f103064fb82e5136102d601c8029056209c411c821d14ea122c3ac865d0c92197c3bc834306920c3438587030062030407b855d083202d4285847500dd02d610e8029056229d43aa875900721974324865f1a4a02d42d08ee708a200241db40c180520ac41a182f7007209c43bc851f043a1d5c53a84d50eaa122c05887590cba197c00c8649043e0a9c11e8d25018240e465a811f00e644640bc423d89162c8485c9119047909c63ba83a4843b00a41588039043a2ad43ba8709190908760148a75056209c427a8df10eaa1d6401c86490cbe1de4546846b043a08e42e982cd061a09ec2d342cd85160a241668c92843b0cf419981350e260a2c1448099043a0b3600281a684e31724166423d847a2bc449489830ad209a61da89aa847b122c0238789130623f4439821b892a2614245836d04d226ac706894883ef135403980b7068e0bdc0bcd0dd0f11022e018808b061a0a2a014c7550051040e01c80658cba25ea014c0390cba25ec2ce848b00ca08f41b68047016200e4324865f0c56087c081821b00520ab45608f1908ea135427a8155192a054453385ab012a0c643ab8c0d15be22ac2fb87750a4222b40bc8917126a21742298d1a8053086c2588103047a02c401c86490cbe18ac13885a909ea257c3ab874d0522263c485898712522cf41b6848b008e062400681b312f244644c48d4902be00a45ad81f7117109c63ac848b0206075401c865d043e09c210dc10300ca08f410d89790072197c32480b112be242c49489871bf625fa10dc48b008e02c401c86490cbe18ac10f82ad15823c6426a8757181a2b7c1748f451fa6086a081c065047a02c43ac80390cba19243158ba907f632d44c7848b19be040c4f689cf0bb20e6408a875713dd040e24580470a4230544378af90db9019624580b10072197432f821f0206019469f82d312a624dc4cd90c512320a7c2a342e592aa24e45d8891a85a700e432f89290162040c0328d3f071a25120fbc2a509ce00341b6848b008e1edc3f5885d093604a474b8ffe80530a94273800d0e76122c02388a5115a29e453287b70fd61e242a281290af215ec01440658206122c058875900721974324865f0c56087c15b81f712ba27fc4a08a0721b22c8470281610bb2019215bc48b008e277c4e6893313c2253c1b68bb102c224544478df1114a277465a8af91fa107de01c8649207202c432f862b043e25fc2bb8985130e13645a48881116e216c43e88a707320db42ec85fb0796298c0d889288207087c4c289450072197c1b68649043e1d8c08140b1816211ec2ce40b1816225f20a0c9e108f6270a05cc023003e157443440b18072197410f80b1017229d40a082a705c60b4a0a0c75901721d540588a7509de1d5c1588cc90e4600e432e86490cbe18ac10f81f713a226a449889d3122627544a6800d18fa0a8c0b08141061a0a240bf8a4b2095050605c80b10562372c66480390c92197c0a082e5151a0adc43484af0ef200943848a34856f155c75e82b685cb1a8c2ac8779095e3b2c0028a68828302c405c8dcb19920ac417280310eb21d5453a84ef0b4232d41ba87570e461c9c38e80390cba192432f862b043e0d742508849070a1de41738a8d02820de420e83b708a21acc381834705ee1e2447e88a91726418c85285f6870b1c1c35186fd1b76114205cc0b1199200e432e8649017213bc56080411b9e024c04a8385073b15447bc846f1f7237121c2c0b1017213bc10f80390cbe192432e8cc9158201043a68339099a15943ab82910c5608dc1ed872b0e461c9c8688945130a3e446164339947a36ec017844d087e008c351905a81731d6419c40b18eb200e432e865f00321924315821f070a02c428080b312fe35e424081d713be26ac499894f12d2278425c82951a7902ce2808039043e2ea43a681d70aca07fc26680b30956))) (q (q (ReplayFast.packedGroup 6 0x1a9c2ed867506da11e45f4402b9c8625fa00fc75918462c543ac8271000e003c00f85031589007e4c68b4b11de242c4be887312f2260c6a58944800f09c4007875d0eb202ec003801f07fe263c13d898c803f001c3ac909b04e225144c2897d1216262c4bd836d09ce18e44bf805508f243ac3d140078176024c0158007000a1d6484d8271001e19443ae821309ea160c2798ab9131e30ac6698017012242a459e83150062066410a820f0442396c0e586b3052205ec011801f080a428428f823d13fa27244908a0f12ea26dc1f98a970c72139c636423d967a011c0ef911f12fa1cfc477897312e225b4772896284271d6484d800f0eba262c4c78985131a34cc5a588ef11e222a4466832312f6117c31c86f5138e354c58187ad1a5d02ee550800e8127003c3ae875915423902015c759131a1d74015800f012602ec328898f04e22a7c13d4195944a0b3c2c28bc08177326c007409380121944804823d15aa18940cd8092808b011c4858983128a443483c8b768057003c3ac82710ca21d740058e59032a294c31186ed04262d8c015828d211a02ec1d48099062e011205dc7590eba423400786511cb2065431186ed04261acc13890cb002e0f4c0e781cb198a0a44160815512fa02ec4c5898504d21b9a146c00f00160654328828d09ea29ac55c8017012e0acc0e7428d801e194400581950c461acc72c875d0892026421a83171c82263c59e8c3d0f0223f440f8e8104f732ec4bf42719daa003a022c98f187a2adc022426b8c861aa2134c6b712f631ac4c14267931225f44c1898b130a429c4bd42639312260c4c58979125225ec35b8e5f11ee202a12ac2b31cb5050e4c4897d1216260c4c589851252050c4bd423d875e188206ac0d5001508e62de8bc910f5067e4c7898b12fa25ec0cf8980843f19543a4421d8f2a08740c48928843b1d0c35d89d684371d0c3058947124a25746aa82fd0c3105be123874304ea182c0238f8f05fa1a1c5c582cf02de06245dc852b126507f687384fa83f30a7c44682cf14c223ba0b4c65b02d107de63483ab119d079e4398e6e83af25f4485897b12522ec44c241bda152251433c8f8916f104d601681350b1e107a0d3d041140905e680f833b0256400a094c52b1ccd047e094852d14721f9208dc0550932139c4bd4117822e243456c8906822f045c15182a11255045e4a382a51249045630f897c82071d245a7874c81ef0b4458d40bb808e25f43fc80bb141e282c74f89f2817736bc0b540b5a00a1742059c4990f6e201a058c23105421e0447e890310061f643dc8af704aa0c9a037cf57005201bc0078c8d0cb6045c54e80bb0dd602cc3ab80b5133a246c4f08a0313860504058852114fe226452e8a8b136102d607b80bb191a196c08b806f0dd602cc7ab80b481ef01bc37580b301763d5c007865b022e1d54023817d12ee272c4f48923058e28344ae8521163d02fe02482a88177196c54e8982816f2c7451f8946816b00a4007851b21063f3c7b388fd10e60252059c65b022e0f3c15e8b2e8163246c4f089ed201a2552049c0930dda00b45f6406f991a196c08b8f57005201bc3128ccf15aa285c1978757012602c45f6802d0eaa2bb2037c65b153a260c0148f570cb6045c1d483af14ae05540b880b307622f8400b851705220acc4be90a9016a01bc4858ba1128902d60148f570cb62a7408b83a9075e295c0aa817101660ec45f080170a2e0a44159897d21520c6c05f875d12f21e7c4f2869f123d01be4078a7912fa42a435980b5121a251c34f89c500dd02d61d481fd102e204441c889f0f6e00a44be898b12f6257c4858095025e1d740f3898e81670ea47ab865b075e02c652b81bd1bfd02564c0897d121638344a24093982e3dfa037c9a512c21cfc7b340398c7e23ec42b845f15ba2142014c0390c92261c3ac806f005229d405a84ef09fa1d5465a80390eae087c65f80b10cba25ec3248c0d0c5625fc4c780b3121500a60378029016e024c56084ef12f9024e01c8649130e01bc05b8d3f0eaa00a401c865d0c92197c315821f12fa13bc020835d1b9e024c04a875706723e541ce89850aca303405d40c1921613a44c140bba14a263c39d894522320f6c577909e81731f9c05640b780de00a405887590072192432f862b043e040c4bc8985125226044c3897d12fe1764664890b016e429411b800d09c20e642bb81151dae36944c486b30ffe21543488f6d0ee60f3205bc06f005225f4664890b007219244c3821f130a17644bf80b10eb218ac56084fd0eaa1d5c65a898f0167446476b408b873237f45a4406f811602d4059897f0eb2260404580b50072197c10f865d003201bc0598d7903ae15dc11b408b811601bc01480b10eb200e432e86490cbe087c692902b197e011c4e089a7137a24bc4b289bb0bb20e6474788b311721fdc6fc89bf0eae0fec8548262811701bc01480390c92270c65f8029007219244e180b3016e022a059c0b300dd02de01480390c92270c03787590cba197c00c821f1af20a3c0eb406f807219244c3895f007219744bd80390c92087c3ab80b10cbe01bc494890b08ca303474788b90fee30c44bf406f8072192410f806f016a1d5c60687550eb2197432f862b09de0fdc3a6811b167a099c1c7898f1306106c74788b712f2260447f8f3a816b00a44be406f8162) (ReplayFast.packedGroup 6 0x319402381df038205bc10d404f808e34c44cb8b3103bd00d6023817d037600d40f7804f1f3a072435d8083132624ac4b08991166239740c48acf11de0ef46254035806a07be2e08a12806b06ec0be804f006a3e720ddc1ef128500d635d81c9008e020c4c9892b12c2081c5988e5d0c6a0c0c1238189052a2edc7c98acf11de17942f18de110e6207c3d2849d006a3d72041c6bb05fa16d4493404f808e05f4503895d13d225044bb89a5058e272c2958635048e020c17d8e7f05f23e4c02786bd1a2902ee336868f0d2e1d7c08a875b1af6262c720898f131a446c59e817d008e25f43b581bb204223a435d80ba840f265c23d899282db137c0b641158eb604520f1cc8f121a24ac14e896083bb3ce4023887311de1da44c641cb927e24bc72e8932822b381c34c811500d6072c15c82e104e617fc53641cb822a381c34b868f03ba0ab40e541dd9c82263c3368b3d03ba23846bd89fb130e078c76d898b11fe1aec4668bee83c713bc67d85fd17d5077627e8b06839f24d42b48932839b245c2b489148147207c401829d036a028c13e41158d2e1d7c347866d022a072e1c5874a822b011c15c82ad1c822cf44c7817d131a04540dd41c1a042270a0ddd0f503bd06ae35d828e821b3ce465a810d220a3c844be409d869202741a14113931a263c4af897d121644344a28f5109ca015447788731026125c671819682231b846a140118022145a087c0c112f5030e4c7897b13060f544bf406180c209b204ec2111d0d023e04782b5003211d4088907080d30e6424087430bc2369c089405f80d20afc00c8f1f00be2ea46bc83831c062c3c137405f81860afc2808bbb021e017c278809c8353091c2ec82950c6215820ccc189052a18c46d540938532024a0cacefb1da1058612381611a8105ee3218cbd029f29cc46d86431a8a1404584883519c204f208ec5010e99024e167824717850236570825c810300241d785c480af0ad427c8cf71432015c5c4808080af13e450c83b119ee047402b4081a012132c18b406d8a420db431e8b44806305546ed402b8cbe0b04755823f09fe06ac017871480470e544254007800e007c70a84ff002e13f427786510eb21d742c0806d089600ac05b80811bfe023401181cb044600c44d2892312ba27d404982cf025e081a018c08d002e072c11d854d0eba02042c084d502f619b40a781dd0a9a02dc3ae8c3d004a188c66886250d663ff41ac83550f022cec25788fd11f6159402487e711d600c44c28b470ece2d820bdc95f1aa225145f88978829f188c668870506f20ff2011c1c1035205ec0118c54811b1d7404085812156005c84d808d0396055459e90a9131625144c281bb032a26444cc89951a5e18e45df408d811a083c122408d8eba08d4563402b8ca20acc015406d9c2a001c00f817f033613f427f84ef09aa1d643ae80b7011a053c0368947039a2572036c75d0eb213bc27e808109aa13fc05b808d029e30f42c090ab00da26944cf890d133226542b6807d09763d7433d881f11fa30d2036c4fd09de1d643ae8199103a207c475806c810302044f9406d91fa160485582cf01261dac57f82fd00da19d481a4199848e3d7471b88c4829f02dc61e8581215625d44bb86ff12e224244b5894312da258c4b389610332176c36586c9025e289416788ef11e623d40f5881310fe227c3dc83011bb2364467785b9065a18343e985390f861ea40b181e30492053a05bc0b71212250c1508960811b1d643ae84fd0b0213bc0e789750dfe250c4b08199011a28920e7c4ef0eba30f43ac84fd0b02073c0f782131426024c4628f5a8427091c5a889a3121a26644ca807d11122e5c7ae41ef928e0bf44ae41cf987a16040dd8b8b048e251c0e6c907129a00fc4a841bb8b0226944ae8a1313ea0b3c782419992d6104c4b34093934a25743358a24811b30f44748a7915f6248c4ed897713ea137c25d4031987a2cf4129911e803f14041628e5a800f003c00382c5144e003c328808d15a61d740078007003e024c01882290eb217e40cc4093858a024a0ccc5810b362cf44c183d711f62b444bf408d803e001c007875d0eb21acc0cc806704523ff40dd81cd09f2023475241cd8b0230f42cd84c71ecd06ee16286511881066600382c5001e00c4049c5071cb502461978acc803f003c0038b990eb2001c06b800f0ca204fc3ae801e80631d743ac801fa11a099c8654007800e035c003800f003e02440188d850c4e165c7fe40318eba003c138801f19362cf43288759002e024c111803105222a742c0898f130a26345a588ef11ea21cc3dc8983128a39844c98533145902ee53c8f668127005c048875d04e2003c00f8c9b215219440238759039e072c1488155153a16044c68b4b11de36bc4098bd481231d740078271003e326c59e90a90ca21d6404840318eba003c138801f19362cf485486510eb200c40e6809182fe2a742c0898f131a2d2c477881f12be251439f827880631d74007801f19362cf4328875903763f04359875109ea16044c7898d169623a453c895f0e7e1e02015cddb00622d0200fc271001e19443ae8759003e005c01582b30336376c5a0844b006307bc0bd402b928a2cf461e898f2152011c4c68b150056264c4dd89111dfa2592015d0a912f216140188055005632ac3e84031923a243c48c891301c2)) (q (ReplayFast.packedGroup 6 0x4ce14c813283d71cec34941af8f3e0e6a00dc01b035d077e39286a483ab1cd457e41d3821e085a0e7c2750f0d073639a843683971e7c665408f80ae023a0cac2930329046e399811a839302dc6d741c18e620cda0dec7330b45058639b8160823f014c08f41bb8e7e08020d5c7931595069e14e85d4831b0a6c0c6419d8e722dda0c7c79f193d024e39b8092811b1ccc046417d89be08e2045c741011505e62ec839281b31e7c06c416fa10644120b4c73f171502262ec808882831e74521406d8e6a01b209dc6b7061504e624581d4826f1cd467241318f2a321a095c73b165504a60048168822b0a840c741138e8628ea086c73d1d51042e399867c81371cf404d40f18e6a3052077c74307d903a62728534812f1e7c40540338c5a3b8a005c0330015001600280968133001404c40d9854a101a05dc29b00aa219a05ac5210d7d027e2a98e0901de02d2041c4e10b0d00d602786970d1e42fc34b898d008e013c01a86970ebe045434c868f0cda020c4ac894f12aa3554492894b0a56397439d81df0c6a23c417b88cd0dd21bdc4a3822305620bd2041c047009e00d43ad875f0d2e1a3c33680831ee619644be80d9013e24f448f89e50b120154151852b1cba0fe447784d510e6204c472849d05620d744d080bb0c0d0366023814113c224e40e0891b1cba015415188ef07f221cc40984d5093a0d7453a8607133a02ee0aa818e813f19647b980470ebe381c06c86970cda1cec35d8589013e0a4415880bb0c6a24cc0e58905125614ac4778055059e21cc409825b19c6127205dc6bb0e763dcc00a8047017629341678e7f11de23a476c8ae5126624144398a790a56015424e8dd30f0210241808ec681771aec39d86591ee6011c04f82b1121a265c02a852b1cba0fe456788ef09b6114c43989951e5a348204fc659189e0d4c4588cb51e723c843bf408392fa1a3c4fd8019008e013c01a86970ebe1d6c703866d0106027c05d852b1cba23bc47888e910fe233453c80f1131624a435d80e881e326c448d82b50a0e04e45da80c513a601cc26c8e9a81d309d473f86f7044e03a44ce891b0a0e29d2074c73b1ba6077c3bf810b15e502ee4f2893313c2245435d85071cfe29d44cb409f8cda1a3c3af8035009e015404f83f91301027e4fd84d509ce29d44da89b1125a04a44c84083808e3ce43b488ef11e221cc4668083013e01546178e6f01d22792041c0471e721da4479889f010602ea074c9e10256277205dc90f122e073468340839e720364663898b11e6227c4748a7911de21fc26a84f920723b6c65a8c470efe082c3f081371a7215bc6b08130809f1d6c4c74035809e35ec33681150d2e1d6c01a804f1b62196458b8112809f03c401a875b02fa1a5c3af81150d36381c34c868f0cda27ec027813b0176020c0d3810d1426256c4ba893f01d2091c14a81891476208440f88b711fa185c3c4838f1fda15947d389d8821b41b4023895d13d225044bb82c7139626e42958247052a28ec40e8a7f11d6221c3b885e505920b543298b1b0586248a041c0bb008e05f40868083140e25744f4894112ee272c2958247052a1da46c98a3a8107043405d817d02de020c4c3416f808e253c6aa83a11295020e08690e30176011c0be878103be23f447d851f103e23ac04181cb0a0e08cc358895e821b05f4086404f81e21d6c0be8697022a1a3c846804f021b284c4ad8a0512ea24fc074816e809f1d6c34b868f211a27ec078817d022a013c38d873312ba25546aa855b2265013e3ad86970d1e42344fd80f1006a0c740be875f022a19b4027810d0f0623f447d88ff103e23ac466817912a227b44b58935048e33520bccc5713ca2784095cd89135504363af8ef281e31d6c0be86970ebe1a3c0ce810d01e204aa09bc8f3113e2b8a027c04f142503c634b875f022a1d6c0ce813701e22a744be898d0356263a078c137021a067401a875b022a1d7c34d8e070d321a5c347866d05ee05f4078812b0276194c1a28747048600bc23880f30bae159428f90f9008e05f44c6898f160a4412095d08d037503c6164812b01e207241a382910e8e05e479c898f037a26320bcc1790bae11042e841c993f6088c023898f130e07244c541378d1e04344fd819d008e0bdc01a875b1c0e1a6434b866d131604dc16182f50686088c164898f130e0726715898c83773ce44c3819f1305043601a8b170cb206743ad875f0d2e1a3c693850309ee04320d5c90b12fe25144af89810a561eea086d02d021a263a089c11313050436846817d021a26320cecd7b006a1d6c0be86970ebe045470380d90d321a3c33689fb017642344c7898d033a23c447488cd14f24414085877d039e262c6c78d1f130506764c1898118ae1ccc4a240bb8aa613f4041c13b1b69013e8468a1112ba25044dc81d3073e27d201ac6970ebe1d6c08a868f0cda02ec4fd8035167a39040be8687009e020c698899d128e24ac4b0816f848e0a542e540839316013c0be80831286249c4b781298d7639fa041cc650106086c4aa40838e6629345f882cf11d201cc0f58a790aca1e040ff81aa809f05f40ce403593f639040be898b006a1a1c027895d13d225044bb89a513960a54094404f82fa1a1c720804f010625a44a1892712ca3e3c09440839c82013c63280831aaa1aec12389390382398a041ce41009e) (q (ReplayFast.packedGroup 6 0x91e281874c82731d5410689870272260c28187491d6219844c58ee9048b1d6c04441398eaa0834007898112fa011c4c2898702720af41228928827325e44c6879d0b52003c4c0897d0a56261c4a2911d00661d4c09c80da848b26143188979131a1e742d4852b08f6176415f82ad1216257c27287430312091444d88ef112208d40fd408992f2262435a89850cde24a427d8089055a257a122c4e5054a21cc40181d51972126475180530f8d0836007898112fa0834122824704931d544c6424792fa11ec4c28f8d0a560f62122c97b09aa138c26c84e7130625fc4858765153908364bd897d130a261c106824509aa139c4858029131a1d243a6865f05220afc15a8929128a446c8548d58848b003c4c0897d00522634295897b08f609144c3420d801e26044be8029131a14ac4c2897b08f6261c106890b09ce091646a82438cea08fa106c029131a14ac1618a5f1a4a260c4bf85671141082e4c089850586263c105897b03be34444bf420b858633020efc5770bb218bc45090c70a561aec0cfc20b13190576161815d0caa1d2a0aec2c3130e262c65f897d001e2604290874b1a4a2c5c315897f12f61d042b38e111c4222043cc88b7131a1d5c5d7414b931e1e4c4bd85a912fe030c26e898d0b0e167208fc665023b08bc4c1897901ea2604162898b0f3e3174717811d177a25ec4bf897d107e2612017d11d0ed207ec0b8866d0cb61812009c979131e083c117898301ea26044c3802902b623f443f801300de25fc6fc8c5d12f5004e4c38979131e083c07a8981045e260c014815b11fa2e4c4c586bb0e7626147b48c43071e05fc009848d1eae25ec0a5897c802708bc16289870c2a004c284866107c60ee40178ff681eb0b1408e800e8163003c4c387550dd6263c39d820f128a25f44c0847b005202c44c185210ad238740cf8f73121502c6494820f128a25f40238029131637c43ab890b131202c46d8897a8163178414f863504621aec39d847b09ce0034058811f05fe0c0407a836906be077c40a88ff0f9a374c125815c83bf233445b86f9077a2eca07ac4e700aa1cec23d849b10de21d453c8a650faa216c6e98e9703bd00b618e8759031a260c2a88df109fa1d343a48d7b095236a42fe83830ef203d41068471005a1104888418d9302261c4c589290c6a08c435d820f02b623fc46686f9031e114c32c8f7309fe0e042af4179853e091c17e818902d1056e2b4873b220900ce128898713160c742f5898d1dd23e34167888d03f2309447788f111ea24a4454887310262e4c46687b9031a090c4c18c5d0e6e00cc16782510c5a242c04a82a1191238fc73d895f21521d0c17d889502f2056c50d42438cc2140c3a88c5d1b2a0acc227418d930e17ac4c68f8d0e6e262c44688ef11522fec1ae88f1119a35fc128897b118625f4121898309fa3a4450082b3121601044af818d12fd090e4c68c29047f1d6c4c4423d92f625144c68a2511de23cc44f8859103e0b3c2d4872f0bd61944003898b08be18e457286b31f821884569817f071e257c8548bdf052638dc00f898f12161d7446f86d8800f25ec477881f10e616a42f580071302149411e80f1021e11fc4be40078ca20c744a2875d000e263c3268dd112be42a40bf82931c6d08f6477865111e6227c439852501e225f400f890b025e16e42b38c0e81db03b4512423b8bd625ec726836d09b222b43db8b7e845f141c71641ed89c618e41b68683045e31b44648b6c83cb21c44c0415f8eae39aa07fc6390d06057c69a40e393161aec39d820f125218ec118831d0efe23f447f890112062e4c466889f0f7215145f786f903ca3fcc3418d0e804f122c0238029131a06fc0078981004e28dc01b400188f6122c023852109321db407184950ed210440f687c310c21fbc288834f000219d45e789851316122c2868655006e446c6108094806f122c023847b0a4212541ae8499005226340df8987047625ec1b68f2f130a195430889890bc200dc36e87bf14da242c4bc812f0b72226c44c8b9311d6220c3b485110cce3074075892912be18dc5cf40378a42122c023847b10fa21fc4758883113630dc3b687690a2616e40f6803701fe403a11dc029131a1bc4128848b008e11ec290849509320eec013887d10fe23ac441889b186e1db43b485110b6e18740f682d908561fd2013c48b0cba304c075875318f1000623d85130a220004067802707e9036e4be852b08f61bc402388ef11d223cc439887f1086227c737849506ba0db41b7897b046a144c288803701b608ec4c180b50b6e033c215846310d61fca11dcc1317ce25fc1c78741097908d632e823504733a9c4c142358ace304c4bf42338cba1d2a06ec31d0a5611ec128876d0ed22ffc344898905b2038c06e849910de210c6e1875b131e15dc2b4897f1c6a260a114c9810aca129a113c3011865088e36182ff0f0108864c7898b1f1a1e343b4421b8aca15b467c897e842f15cc78b421592f2083c4c78029131a1e744c18213953a25fc014898d04ea1d744c087491d6213f4283897b12fa242c1088c1d008624a42988986842325148548876841f0c7458a8795041700a44c5415b8e6e353c2f985f102b60aea0e5c63b04622d4c06f81cb0f9e3d0c5fe42079c0e2aa2100c471087e162c266408b8bb2022a0f7cf23151624d2058c63f0161) (ReplayFast.packedGroup 6 0x39da00ec01b09de26140098029131a1cbc4c3898f0e76176449486310ebe262488c8675003a12241ae85f1180a229453c838f09d613344c185650f1e314200ec6750e5e1cec2ec851f0a86260c3c78f631f4623bc2b28b9315863e52009c9871afe26342ce89871afe26344c7898b0d762614316873b007a135402289830ad2004c3c9877f14ea1d5c47e88ff13122e4c466866f1a922dbc038897a8027263c4c38d7f131a00f402289830ad2262c35d89850c5a006c4bc820f02b623f447d88ff1726220c4668f6908ba0e3c03a8013125233c45f782310a8a2c64341866f0df225fc22b85b109020dec288851307ea219400e80cb0f5d01d64c78979041e260c6bf898d13161aec4c2862d1216137c4bf8f5717de19bc032c757131100f64c789871afe263401e8983008b261c00d804509fa1d243a6875712f2083c4c5801b130e02241628f570cc20acc4bf85771f85011627e898514ea2aec4a290a90e9a0a44160888b125100f64c789871afe26344c586bb130a18b439d801b0ad21e4c3bf88fd11fe2e4c466803d0eae26243378b6f12f613fc53a80711a9100f64c78569130e1cec4c586bb0f261dfc47e8b9310fe207c6bf898d003626144bc803d1216038c7ab897f0c2a0d2c73d895e807b26144c589871afe26344c785690e761aec3c9877f11fa2e4c47f88cd1202227c01e852712f23da41c7862d08ba21fc00d8013125233c45f782310a8a366c58c86830df225fc65887c71d160dec03f403d92f2261c4c786bb0c5a1e4c22e85b90b6e04bc096812708ae242c76380130dee24a434185451961006e4c3897d001e260423d8045131e1cec032890b00ea02d44c185210ad2006c4bc83db025e38742dc89451136225c4398a79006e441200dc00f130201144c780b5130615a44be8521003601d44af8065130e1cec23d8047130a1764158803d12f618bc1b681ab1156262c0aa8eef1e32429201ec98f130a1d3427b897f007a08cc4c5403d8ad2148423d862d0f2604ac47e8873007a125205ac01b12be01140078981130e02d415880db0a0629d206dc98f12fa26144bd81df1c6625fa05ac0750036257c032800f008a263c4c3873b130225f44c285d9016a25ec31781df12fe13d406d84c50e91036e1b6847b00522634560852b223e251412b88ee816b242c28180b500522634560852b223e2514477805503cd02d6281898f12f2083c4c58d7f0d7626345c88db90eae13ea03ac01b12be01944858045131e25f426a84e709ca25ec4c18a7512f2083c6dc8065121625f44a2805509ca139c4bd84d50036257c0078045131e261c39d8981130a25e45c889290c620d9c45988c911f615146e980751316441435d8231187e15ec37c8681145101d64be84db12fe139c609897a80370194485800f008a263c4c3873b12fa260423d8047130a176413a80b5023e006c26a84e709b625ec4bf8075128a42a43ea880f032e35f4852407595762ab46098979088e24a200dc987001e2604022898f00ca2614023897d121602d408f82750e7611ec2ec8075003600a4074898d12f214ac06d87691e6218a434487c70f4e075447e8dd319323d9c2bd8a8e8037047c13a890b131e1cec4be847b008e26142ec898b1afe18b435d898d033a25e47b38deb11fa23ec47f8903115221cc5c987d91cf223343dc8c430316059424c849500a6006c709407584ea261c39d847b0bb2251485480dd00aa1f643ea872d0a5614b447e886f101e26340cb8029039a05bc03a850f0f91047e13a890b131e1cec4be8047130a083c4bc811f131635fc316898d0eae26243378139033a2514854849111b224a421a897a833b26144c5862d12fa11ec2ec82b905c6111455d850312f504e627384db12f625fc21a8e35125212444a2411f84ea1cec23d89850bb200a44c6852b01d2251485480dd0faa13544078eab01e342940cb40e99c6a0ae44bf8ead03be25ea06ec945215201543ea886f093102d64c180b50f261e3c0cf40b584ea260c290856909ca02d418e89870e7611ec2ec80e918de374c449816f0fa600a40ea898d11de03741a890a9033903a627285690a4211ec47e88fb120207544418e79113e1fc46e180e9042e033a05ac98312f20f6c7878c9880cb003c022898f12fa260423d8047130e26142ec820b12f2083c05a84f9027206f44c185210ad23cec08f81bb11fa24a44a288731bd61efc0788065131506f64bc820f130e1cec2ec822f125237ac4c58029131a2c2c0de8944827302d427c8cc712bd02d6022898f130e003c4be820b12f2083c39d8981130a25fc2bb81df12f6142409c895f056a2e443a781c7125218ac4c591050d7608c447e88ff120237c45c988cd113e260c26b854517de1be405a8ecf0b4904e64c3898512fa003c4c08045131e077c4bd85090aee011c1058979041e11ec2ec82750376251415f8139131a00a400982af131504e67288d7e808b08340078981130e26142ec8755131a04e412384d50a1213dc4bf8741008a140c4c1404592fe242c4c6897d008e16a4125898b0cba099453690a90089092e2b3852b0f3235bc3884247957629d40388ab105e104e6007898112fa1d544c6852b041a011c09c82470496260a128c4d50a1213dc485897f025e2c42125c9790f3a1d343a584d50a1213dc32e890b12fe07ec09785671ad5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c42b285b911361f9c05680af00e601246e784ac80e31d6c0ff8fe900e602e447740598ace2f2c6fc403d9252004c3ae89810036261c4c5803d12f6198c3a48cfb0a0225fc206890a807b00ac00d84ff131600744c38013048a1d32015c01d130e261449486310026006c65f890b0056262c01e897b09fe091c55d898d128a42943ab8737131229d45ba895f0e8606240d3403d930e006c009801d0056262c65f890b12521d744c083bb081a198c607402b997e242c4c289290c6200a4734898d12f61cbc015897f09de1d6c53a8abb1312257c4a290a50cea1d0c0c481a7175500ae3ae89810a4a37e443e88eb17fe08fa00ec987130a24a431880130eba260400d801d09aa13f427784ff130625fc4bd803b0902159c4bc808b02fe06244af82b1061e0a2200ec929002600744af8a75158225e4852803b0056260c560894500363324485801314ea25e43a68291130e2614318875d13021bc40148e69131a25ec88d800d007a061c0c1805900ce25fc2c68041087213342348aea80b31cdc31885d9114e2d9c1b0805880cf13841cc84810e82215c43e84c10aea01ec1ab4059914e204446e8ea11c7e28ba01ec90b12f600344c289450e6e261c318801b203a06cc40087ff06ba2044532804111f211942fd403b8f3a1e7c0cf401d80361d341488929130a261c0c4801d130600ec0148e69131a25ec397879d12f232fc55d890b128a429400680ef036625fc1ae80408077004c4c58799049100760098749003a198c3aa898d048e3ba2015c7551dd1007613a801300361d341488929130a261c0148e69131a007465f805f128a42a488d824311ad0076009801b1cd225ec4c3892903121d0c13a874d05222614318890b001a007455d89452152429401e89e7156500764bd800d130e062413a89790a6225fc2c68a95099a0c4c039838f15d63b0c25687ff0fc601240db83250149004e00d8987131e004c014898d003a25fc01d895f00561e3c58a898309fa3aac4948cbf121600f44a2884f0cba25ec2708074807b25fc48580ef1d6225ea015c03b12be00744bf8013005226344c7801b0056260c27e803d0cbe3aac033875112f2242c15e8423128900f6009802b1306006c27e803b12be0074014898d130e263c39d89851252062401e80750cba0164038875112f22cf447e8e650522207c4a282bf0dc501d64c389850c62006c01d895f003a25fc0098029131a263c2ec897b07323a3c45988b9114e1fdc799898107ba0d743af90e0807b261c4c289290c62006c015898309fa00ec4af801d12fe004c2ec803d11fa01c44bd839909c23a3c48588b31176017c4538809128a42940cc83c7213d01c6009802b1306006c27e803b003a25fc4c78985130e016459e8c991d1a08a202cc65d0ea20a44236895f031218c44bf8029131a1cbc39d8c5907ca213c6a8838f128a42a40f58f5c807b261c4af81890c6200a44c6872f131e1cec2ec8b930bf612d425b8399096600f44bd87d91ca20ae4854402b8036004c0158e6912f500ae00e897f131e15b401d895f130e1cec4c285d90c5e0e6426e8397005621fc5c984c31b22318a015c98f130e004c014898d130a18bc00e897f0bb20ecc36786b30ada0e5c26e83990b5200ec4af872f0036226c47e8c3719de3264637802b143624a43d38e8f15ea237201dc01d12fe26140098029131a1cbc4c3898f0e76006c24585d900e2372c06b8cbf1cd20ac44c1892905be242c087897b0f1e15b4006839907660e5c6d286cf114a1f8c42a8b6711ba2d9401d88fd186e368456887c70f9e0bdc08087dd01fa01ec6b6828b014e0a8c7dd80990016016201dc87f172612f426185fb0076385a038c01d12fe004c014898d130e263c39d801b130a17644bc8b1500e2135427e850109fe260c485897b002e15b4317839907660e5c367807510fe2e4c25e84c31b2217ec01d807300f605fc6798a671252251432f82b3086501d639788ef0c5215b447e8da1044e1f3a038c01d12fe004c4c7801b130e00a458a8979131a1cec4c28ac119923bbc3a48945214a242c08b89290c561974076868b12f61a2433a8dd7131223bc47e80e1119e2ba411382ff14361e9c29780458ebe260200ec013005226344c3898f0e76006c4c284ef003a2604022807114ea25e46098ac119923bbc4bd82df128a429448581171252375c076868b11de23f40708689119e374c18082ff1fdd01c653a8b14808b006c2778985002600a44c6872f130e263c39d85d912be011458a8c1301ae349455d82df008224a44858945214a0d740c481a7213d01164c2801300522634397898f0036261c03889290c620112038c4ef00521f0442380d7016e097a022c95f003613bc4c3898f0e7626140c480450aca3e540ff838f00e617ec3a688b311760a440d48825128a09fc55d8b3c808b261c4af8189003613bc4c7873b130a011403984d1071e17ec45988b7035223fc4a28abb1931011600989870036263c4af818919f619744bd81ad09de1cec01e8d2515761d3448590a9214a0a440068ab2807b261c4af8189131e1cec4bc8b3d19320a646ba401d803626140098029131a1cbc4c78987003a257c01e89290c62062467d85410aca160c4c1878f17ca282201ec95f09de00a44c6898f01ea211c06b865f016e085412f401d803613bc009801d0cbe) (ReplayFast.packedGroup 6 0x260c271815d12163d943a5894521520374148869f004b17840aa8685131100760028013003a00b44c1815d0a1629d4012402d805a38ec012c95f130e25ec00e897f07320c74002897d001e260423d80131216005c618802510fa196c09482c1079e20440ac8945006705540cb402d930e25ec00e897f073200144be84d90e82003c4c0847b056200b404d84c1131e01cc187828a805b261c00e897f0e8225ec31986f1000a003c4c0888110fe22dc47e8baf0eae1d6c4c6898f0f1a04aa012c97b121624a4006897f073225f426c87410c66062414e8d511d8630c443687e3110235b44198d70803b261c4bd8633000a25f4007898108f6011c009801d130638d427a8c8d1a4a251453a892912160a8c02a895f2152003427387430312201440d87b102aa01cc4c484d1099e00d46e68608803b261c002897d001e260400d898f0eb626244c3800512fa2a444c6800f130208dc00dc5210e7615a40d540058026261c0198929000a006c6e582b11ace260c476898b02ba242c00e84ef14e90076044897a8037261c01989290026001400d84fd043e262c31a8ac1003a022c4c7401d8036004c00284fd0e920f044c08d7b12f63324485874d1582261c0198929043e262c31a89790d761e5401687bd010625fc020838306fa18046e7809f004a029c14281d902a5006e4bc80050026006c00e865501d500764c18075016a263400282ad130e262c00e875d0cee030a00ec98b130601d405a898d006600644bd80051252004c4c38981031a14944c7801d12fe0864485810f01b102d60028033002600a43ac818d046d006e019897900ea00640028929128a0a7c00d898b046202d405b875d130209244a28979130600ec399911b14ee23d43dc8b57065a04845da40b792f200cc494801b131608c44a2829f130e01d44bd8637130600ec0028013131e1aec016818f131a234c88d8cc90f722d5a05ac98b00ea25ec4c18005006624a4009898712fe00744c780c3005a263200ec75d13021034664890a803725144bc807512f6260c01d80331252261c014898d223602d426a850109de242c4bf812f0036007464540b5843e004a00ec979025e261c39d829f0c6e0e6400d856d1302369400e88e9112e20dc29c85370ad60ca4180802a814f43a46e740759af6004a005c42115b5001603a898b006624a4005897912be0a6400289870c6a06243a180131af625ec02f890b001a2e1c3ff8a7914ca28c44c487571dd21d6c4c786bb1ecd002e00282b91d22004c00282b911da25ec65f890b00ea262c0198929130e260c00584ef011325fc0a5840d1e01002e55d8005802635ec0028983130e00cc494895f00ea262c4a28089131e029c4bc8cbf12160a5431a81890e8625ec0a5810f08be13bc020835d1b9e346c039905310a900164c380331252257c03a898b128a02244c780a712f232fc48586bb052a42a431a81890e86004c27e8d7b12f603bc006897f19f6010409a83c106fa373c55e8005130201cc7bc800b1eba2acc4c6881d1042207c0ab87330f1a2c343da88b711fa1e940b481b70c2e05bc5518de2814f1aec3ca817881171d6c0454089811232fc03a8033014b1d6c4c38929131618d4045c9890d6a1d543de4089802635ec4bd80331252257c4a2829500ea262c4c381890e86242c077897f09de01046e7875b00e626247248f5c80eb257c01989290026261c32a8e690e9233ec03a897b0a0225fc4a280ef121501d60098655130e00cc494895f19f635ec4bf897b00be242c298805994da25e201ec98f12be25e459e81948067004c32d8c0f006600f415e8945058a242c1608979130e257c009865b00b2262c03a807f9e8e260a03ac03b007e04bc4c7875d130212042b3817d08be35ec4bd4059921625e40148215131a108c4c78f470eba39a44c1810f130225ec097801a807b2ef400940338dd6004a015c2a1149a401c7a682ff146500762dc889714f21d7c868401b8a4a0162009c9870036004c00e802b1dde262c73d897b05663a444c1875d130236dc3a6890b09de25fc24085671e3a08fa015c01d00261d744c0801b12be00ac4bc8033183a39a432f8db70206084c67d84d501a500ce0158979003a004c3ae801b130a00f47ab84ef0066306c3a6403d8036004c00e8d9512f600ac4af811d1216261c4c2898b0c5a1d0c3ae898112fe3544240839909c2130444088b70eb62eba015c95f003a004c3ae89810036261465f80d705823654485898b0e9a3a44277898312fe159c7a58fc310fa1d5c475871113190076009801b130a261c49486310056260c27e803d12161d544c6872f003a25e46e58abb12be251485287430312069c3ad8477131100764c2801b002600ac4c1803d0eaa26344858e91052200744c389290c620c743ad8989011219d44c580ed1cd225144bd82ad12be14c44bf858d152a3e541898073071e2bac761848911d2147c7f4407192fe1d040c48d5104f900f600d802b13063a4414884fd003a261c4c289290c62176465f83fb199225e44a290a9214a257c01e888b131900f688d8093143e147c6e4402b803a24a4009875d1302006c4c2802b12f200f4014898d0a4a01c42808cc91616257c049894480e3004c3ae8981007a00a44c68525003639a44bd802b12f216a400e8929130e242c08782a5025e003402c897f09de)) (q (ReplayFast.packedGroup 6 0x190c4c2836d0c92262c32889451306122c023851f09ea009401a898d0a5626042c18c2b0b9a03cc2388415214100d624587591a4a260423d81d6804b24a44a2897903f2263400dc755131e36b403240139306009c009897b128a1d24283890b00aa006c4bc8025131a14ac4c0875d131e1cf4016c265128a242c02a897b09b211e4258848b12be42a403e8945052e25ec0028aa11252151c006880d1035009625880050eb21d2c550826513020a443aa892912be30ec4c7800d00fa15dc3b0401b8e92141c485801312f6136423c848b003626343a5801d0566257c85487590eaa2604712898e803b00a44c58945054212c44bd80051252151c6528757001a08c43ac89890eaa04f44c0898f02fe083c0868a49036d006e485894505420c7400b897b09b211e4245852b0a7a14ec4c0875d131e1cf41078cbb003623bc47e80e1149a089c00e86cd0f961f0c2be8aab17b223043bf886f0c1a288c1b6868c803b1d744c7820f0216282200dc945000a204c00780310229004e7578004801f25144398813144604541ae81550c0e4292002c013000a25f400789810036196400e852104710076009801b0cb200140078981004a00b44c1801d113621cc43f8095006a13dc4bf856701d631e201ac0131a4e006a00ec005001e260400e802d130625e401d8013003619641288748805b004c6d8801a804f2a744bf401d8026006c6d8831d004a242c00e86f10026006c32c8005001e261c4c1802705220ac415c82c112be42a404a8929002a1d0c437863503122994515827d00e2044c03c84f702e620cc1c78616804f004c00d86590e95009600d8d450025007600d898b0ea60014007898112fa00a44c6852b0026006c11a847b121600744c184e5004a359c4bc803b1c3a009c4a240258026006c32c8a9b12be00144be890b003a260c272800f130200a44c6852b0026006c11a865912fe383c0a0805912890076758801b800a003c4c0897d0026261c4bd801d12f2006c012820f00761bac4c7898312521d6c6f8863713121d54485898d1dd20034295879b0caa2a74075897f128a1d045c2886f14fe29943638066804b006c00e897912f60014007898112fa004c4c38025131600b42958521131a260c6f880b112160ab43aa874d09ce263c27a858712fd00b6012898b003600744bc897b000a003c4c0897d0026261c0168983007a25fc01a811d09f2023a01ac97d09c6260423d804712162a2c06c889b125221cc04a80bf093100b6012898b003625ec002800f130225f44c3802d055a00d401b82c91ce226343aa8df1131e242c3a68083194500de00d802d055a00944c5801d12f225ec002897d001e260423d804700262dc41368b1302aa0124494803707f6242a01bc4e701663c8a01ac01b055a00944c5801d12f225ec002801311de200c1fd88e112163c6449481551e4500b600d801d12f200144be800f130211ec00989450162263446788ef10e6046c6f8890a804b006c00e8979000a003c4c0897d002600a432a898d0a5600944c18a9d0afe03ac4bf890b128a2e1456b88ce804b004c32a801b01d625ec002897d09c616a400789810052263429580130caa006c00e8979130e251488e81f711de015443f890b1bf20ad46af897e803700744bc800512fa003c4c0847b008e004c4c3895f0e8600d44c18521007600b44a290a90526006c4c58029131a446c6f680250119006e00e802d006a260c4bd800512fa003c4c089870de2006c4c78037012a04740524037930e00144be800f130225ec01a89830036263c0168945003a25e4290887311de307c124402d803a25e401a8983007625ec002897d001e26044c3802d131600dc01e8ba912fd00062718521173a226c44c887311d6220c000403d8a4202f201bc02d131600744bc8035130600ec002897d001e26042908013130e005c1e781d2805b00dc4c7801d12f200d44c1803b12f600144be800f130214844c3895f0e8611ec02380130052195460e898d161224a40f1890b005a18dc006803d0eb626242f082ed11e21f34738824d01ed00f632a87490052003c0ee866d048100de00e8979006a260c01d897b000a25f4271895f001e26044c3856900363cec4c588fd10e600da01ac03507f601044bf898712be007401a822f125206243a1897912f600140078981008e004c4a290a900d22624027898b00521954109803d1319013e00e897912520a644c3821d009d01064af801d12f200d411789290532141c002897d001e260423d80470026261c10f898b008242a410e87b1047e263a020cba9006b261c4af8743003a25e44bd800512fa003c4c0847b008e004c4858017053600b427a821f131618cc01a83cf125200340c48b8710021ffc53f88eb14ca28c44c48757131a3ba42958e7105a22c6c2f2824d110d00d672a8012805b00744bc895f12160a6c4bd800512fa139c00b89870e86003c4c0847b002625fc6a883990a621304494887d110a0f3c40887ed104a25142138c0100aa0c84759401d92f600144be800f130211ec0238013130e00744c580290caa359c4c6895f0a561d0c0168a9d027e25fc6a8890b002e13641cc84c110fa220453f88b718162e141ae89450c220f3c4c489290bc23a3a016c987002600744c58d6712be1d0c002800f130225f4014898d0a5619544bd847b008e) (q (ReplayFast.packedGroup 6 0x12bc254804909aa140427f890b12f604bc59387e50fc61f9c4758a791076226c113845500550176002801913161924009897d04ca147c02d89830052263429289810eba33143af82ef06ba01746b2813d0342018c1be8501094a019c06a80fb028a0a02033c649198a0994350824080c70014009897d0032262c324826512f225fc28f8983005226346b2805b198a04f40d0897b128a24a414f911b09561d3c02482b51216137c0978d63164e018c3f28a5910222c9202ec989131a446c4a28733130a43ac4f190a50cea134a00cc98300ba263c03380190a46260429b887080cf14e429381e480bb260c3ae89810a4a092200cc01312fa0014012801912f2004c4be805d131a32fc48589830eb226042b4851f0eae262403389290f261bc44bd8ca5021e117c00680691a360f341ae834d091225fc36a8ec10cde19cc480889f06e501a635b89810ad21e4c42a885b10b229e444e88cb0efe1e142de8e830d721cfc092830680bb019c00c89790de2260c009897d0a3e00143b18525130201c403485010586017425440718ec624a4378801312fa147c00284ff14b6359425584a905220ac415c89851f1a01241ae894521524294855863b1a16345a034c90b002625f44c185251302019c494801912f21bc44bd8ca5021e01c44af8069053a1cfc006845f0f26147c3ef848900920d7468d885510be216c53c87ed1012227405780ab0b5a3bfc3bf87830d8209dc425822d036d01c64bd801312fa260c29289810ec61bc428f8005056201c4277848900bb3c1c3a7805d0ebe1aaa038c9830a4a2604034c97f141219c436a4067803225e455080048047257c6a8897f0e7a260c2b6890b0f262514854829700ce222447e88fb1202207c43f88eb113e377c2618d9f0045019e3bd80050d661884311804f871e05fc1f04019802625f40028019008325ec012c64f14e1006618e89830f26004c4be800508be013400c8069003e1404033802500821374027897f00ae2ea44af90a918ca073a012c00507761bc4652818f0f26117c4948bfd0cda1b0c3598025143626143d386431e0e2f8430281e1057e05440ba40678776260c3788005002625f4034801f0f2624a411888a30f72332403340698032004c4be804d1306117c1dd831d0f261bc4002890b002e043c09780690ca233ec4bf856d007e16f44af8897056629e46f48ec106822622034c45f07761e4c3788929194a063c5fe800d0d8601a4451885f00820f3401281e918ed01a6152800d046204bc3f688090f7202bc79188e31e9a09643b382dc8033004c4be804d1306117c1dd87930de2147c00288cb11a2234c45488031026216443f889f0f72013c0208ec70032242c09785bd0aca15a42b6898112fe13bc24481db1f2a0d7470c838f194a0f2200cc3bb1306004c4be8005003e14044948019194a019c15a805704363c1c4bf85bd130a1cf40908bbb018e03144a290a5009201cc14f81b91dea0efc2614067800a004c4be801f12520c743bd895f167a017c39f8299128a098c73080598eae2632027c3bb063a260c3c9877b002625f4002810f0b66137400f897f1252015c5d4823112be2cf4632832a809b0eec3788983000a15c4360804d009e32940c78985118e234453c889f1c36257c02c84d5021e0ad478340598d8215c453c8e1b12be1e4c0028ed308aa25fc09780571215013e49486c10ae20eec3c980050c72063c2f788c7121629e470d895f00ae3b4c4bf404d930615c422f83bb0f260014328801f19f6242c087897f025e3b4c79a40138916004c2d485210b3a4432020c5730b85009631c845f1d8e06bc37d86c30f9e3d0a009c00513063abc009401b92be1cfc4bc848b008e001411382231ece38e450d86b316aa0d92009c013000a260c021848b12f6006c55d8e350572135476a90791e5232944c28025131a1d5c17189890bb61112012c9830036001400982b91e523b540218ca5091638d483c8abb09aa262c2958f8d13021d744c7875f0f1a26144bd848b008e262473585db1482111447882c90ed5006e0028983004a13d400d803d94e6261200dc0050026260c01284f51c3224a44bc897b0086262c245804706da006c4c6852b007a260200dc00509ea386449489790086006c4c5403d8eba1d7c4c78dad1311009600280131daa25ec4bf84d9091625e400289830026010c4c58929194a08c401286430ffa064c485800d054a00f40208f23036e05540bf8a5718f6181a020c0051252190c3fe890b001a201c42e83cb071e03ac2e2403d800a004c4c18043131625e426c89290c861ff448580370fd20a940068493015601f4075895e806f0a9400687b510a6338c791402592f226141b680051306004c021898b125208c44bf84d9091641e402383fb12160034152802500e601f44af82ad14ce05fc0d081b7155e32bc4004025802601044bf848b20f213641b6800513060fec485800d054a00dc021898b008e009402480e5007a22040268f231002229c07f8e290bed01364bf81551d6e377473e8c3a808314ec29481e4807b00343da885b1e462d9468d845b1d6d00962458047004900de245804700ee0134012c49b1eea02aa009c983091600144a280130c92190c328864f13162614494802520f2075c71d897903f226346f890a9187600d62308064804b0014009864f12f6) (ReplayFast.packedGroup 6 0xb5c454881317ba17d42f982610096028c718817f0f8610241b58acf12f61acc3278622803300244858003128a24a415190a50de226144c68013000a0ac46e58a5b1306043c4bd879917ea1c842ed823f003100266648008807307e44c64009800a0094280800500122b1465f8979003f3ba41078236801332fc002801f1252000c4a2895f0a02004c4bc80390012263201cc237005200e44bc895f000a007c39f82fd0eae098a01cc97912be001400f89290a02000c4a28a81131600e44c68a73130a1d544c78b3d0e7e04c4032403980260014004c0930079000e00280090006007c63a805e8007001400182b90072010c02d8ee9007d016e00280390086262c27e8003057225e415e892900121d543ac8757131e2cf45398981131204ec4c2403f8012000c1488edf057a0ae401c80050086263401f804d8c863d1a024c231009220043ff87b511d629e441e87690446127c78a8de702cd012600686431e462e1c0aa817f0c0a2f8433686b30b2500fe4948979131608c427e85a91216257c2458013130a3e3431d872f03f623bc47888f311ea22a4401881f119a1ee45f78bfd1bce10c401f80490ac601341b887a7001a286c0c28b86809b114c009800508b610244bd8a15174a1c843948dc0809310c435989791216257c002860b05ee2cf417e82f90eba1e2c36889811d5e16342c88c9712f625fc61d8d5107860f142408668807f0bec091832a8073000c15c8979057a3b7c148800912be00144c1803b0072262c01480d1131a261439781be8073242c4c1812f007624a400980050de208c401a897f0fb625ec652810f001a2a2c44d88a30fce200c3dc80ad0fae2e1a01ac03f0056322a001c90b0012257c009800516b2296c4c5897b1d22260c087874d1bfe13bc494897f1aa200d44bc800300563c0201ac00514b625ec6ff8929001a00244af829d0e9a13bc61d897f1e5226144c18b59131600d43ae89811e9621f444288eb0fda1c4405680ab131a048402482e3013a09ca01ac95f053a25ec4c5898308be004c4c787931d7215b400c88970eae29e4881402b890205b2001c98f12be0a7431f898308be00143058979167a00fc7f9804d000620ea00cc985131e25ec006898b0c7e260c22f8013000a182c4c68f8d0e5e088456788ef11e623ac36187e7113e04247af8eb90efa00e2004c02b082e00141568a5b1992242c0158b59002609b4137800909aa13f427780191daa25ec4c5898308be05540fa835d125232940bb8d1b0706217c42d82e1101222740f7897880130ab4137826d03ea296c70c8f0702ee002400c81d1070d00ae6648005055a296c4bd8b59131609d4009890b1582135427e84ef130625fc0158019095e012403590f1006a066c494805b154a01cc7dd80fd00c6263c645875b0eaa159c2408989131a1e643388d031136226443f88eb097e1c643b44063801a1e4c2b6873d1a06226c44b87e714f23b4c0558ad111260a94579405b800a066c49481a3055a2d644c5801305ee0a1c02d8311061a263c4bc851b15a22b24545405b800a0ab45ac898b190610041d6898106b6159c2ca8403130a26242f7866f12f21b54187898e806b0ab41448a6702323eea00cc2ad03420062015c005055a296c4bd8b59131613f44c1845f09de25fc26a8013094609b413782c901f207d42a68557130226342b387990b6e2264475876f0ce23e344c48643040d00661448a6702320262009c019002625f427e802b15820014009897d003213f40158255125200d4002801312fa006427e802b04aa372c4bc8ac513161d544c78a730eae083c0fe4035802625f400c802b1b96263400284fd158a25144bc898b03f200f2015c95f000a004c4be801909fa2b1428f8eaf0e921d344bd862b0ca20a44494802b00be2aec485803512fe354427084a906ba003458384ab157e01242298d0d015500d627e8abb09122c1c55f841d040100ae002801312fa006427e87490ca224a43a6829114e626143158ac51316147c4a290a9214a1cdc0158e09091201241ae8261102a29045ba8d17131219fc02c402ba1522514002801312fa006427e87490ca224a45398985158a262c4bf8c3b0056263c3ae875b13020e8c4c4402b987625fc009897d003213f40028a73130a25143a48651214a42a4494895f158a262c015898d0eb226042408034805725fc002801312fa006427e87490ca224a43a6829114e626143158eaf12f62b144c585a91f1a07e43c6820512f20b540738cbf12163544270800d156606040c2802b081e102c19a8d16805713843d387c30a7e141474d8bd9110a286c412882a8033004c4be8005130600644c5802900b6263429285390a6e26043ae802b00c613bc02740638032262c02ecac50009013e4bf895f131e2514014898d000a192426a850109fe242c211897901ae01744c48d13009e374202ec90b12f624a4006894512be0a5c6a8898f130625fc2b6873f21521e3c002805d027a05fc1f084bb10360e3c1c8810b0096051c0d2405d925225144c290a50cea176c26487fb02c22acc3e181810a0900ae4c18019131600a44c685251302001402d8649002625f428f802b00ae076c2cb903b1ffa3e92015c01312fa00644c580050c9209944bc89830052263429289810eba263c3c785370a72016c4a2851f12fe1cf4662892900ba)))) (q (q (ReplayFast.packedGroup 6 0x25fc01a84db1306005c3ae875b130205ac10888ef11e23b544548eaf125239ac01b897a802f000c4be800b121625fc26d8d5104ea30ec83c800700223ba44c689790536262c0238013131e2cf400d824f1e422612008c9790016242c001897d002225fc6a884db0eaa263c1078757000e262c4c487590d6e192c4c04011800a34cc001897d0016242c0028a9d130613944bc80071316004c4bd8a8b1136227443980110eba025476a875b125200dc0a1401192f2001c4c5890b002625ec545889714f200ec13a898f167a1cfc72f80648017308400b898312f2004401d800a802313e43a4400b802e260c003898b000625f4023801312fe135c3a4850912f6004422f8985026e0db44c08b7f0eba29fc005898e802f141c3a4401184ea053c002400b91323ae2004cd3312f5001e02e800b0006002427b9079002614244858503130625f40028649000e25e45368945169a21e440c826501ae03c44af400b8006002427b9079002614244858503130625f40028649000e25e45368945169a21cc47788790fda21bc57c805512fe1354014898d008e070c6b38f290cda257c63c82910a3216bc7594009800a000c4bd80090a0e13e44bf800b130a10b40bd400b930600a44c680050c92000c4be836d1d1221cc4778c21130600a44c68003008e004c0028979007606fc88e400980522634001897d0026001448580170012010c27a894512fe41e45c288791032002c0eb859912f2446c08a8031089d002e002800900862514009890b000625f427a897f170a21cc4778879103200a44c68047001625e488d81150ee20554622400b801213d44bf800500861924001897d005a359c61d4009921625ec26a8029131a0014324800312fa260c285800712f229b44a280090f1e263c3ae86d7130211ec00581d71e5207cc5f0400b8c922a7a004c00712f2002c477800312fa00143248a6d128a01544c18029131a011c28c866d002221d443c8a41103200244c28fd713121b4c778892905462a12004c0050c9229b44a2800312fa359c00486048023000c4be8013092e34a41ae86031309002e001897d000a1924536894500aa004c4398813092e34a41ae89851ace181c004c03312bd001e4c18029131a000c4be80470026001418e803b037e2da44a240038026001400189450012242c00c89790542004449480070052263488d803d130600ec0978c1f11de23cc47a87e7113e1ee45ab8c89044a002c26a84ff0b7e16e44bd845904563782005c005158a001e00280070c8601fc4c58009002200544948005000e190c00c89791216004c2d4800b12f6043c54580371139004600280070c8600644bc80091216004c011802900de3d1c4c5897f130600d44af8e7b03363a4c15980170021008e00280070c8600644bc80091216000c4a28013131a008c4c1803b025e307c479889f0e92135427785b912fe15b42b38c8a804700140268007800a008c3288f470032000c012898d2236008c4a289850e6e002448589790542004c00289830076307c47788f311ea204c44f87b916ae322410180071cf6257c85481c9167a0bec44a81630eba39a44c0898b005632c44bf85bb0aca13b2003c98d130a08f40038f8c804b00140118651003225e4004890b002600a47ab898b12fe3d1c4c1803512be0acc0118dff0009008e00190a5001224a44a28985121600644bc8005007e008c4c6803911de00944bd84c91bad00fe0018929128a261445788f5007200a44c58b7500c900e600c8979000625140098005131a00e460f898b130600f63248f4680472024004890b003225e4002802913163c8c02040198012242c00189450026001418e80190ec600a43ac8757131600945508981131225ec6528929001a0a8c0118985214a1cdc3378b75114a22bc45388431012206446481b5037208b401e8dcb130633f411b403d928a0a8c4af90a903020974130805100960b6c413882d10521fbc3d087cb090e0fac08240238012242c0018945000a0064550892905461d644c080250c863d1c1328cfb1306257c8548c3b12fe04f46a88c911e9500660028aa1007a001400c86431e8e002400a800b04ca008a005c64309fe0e041f183e7074e002a011c97b12be00f44c580050032190c4c680091216004c4c187990046263c3ae898119f625fc5cd8bc91e95008e4bd898b1306117c3cc8009021e242c494800d194a00143218003128a1ccc009802309de0534066838f079a215c42d88eb113a05ac7298044807b001400c8643131a00244858003128a359c73480d7158a2d6467d895f215230ec4bd813d1252135427e829112fe3544006817f1306206c7ae805110461fdc44f8f4b13021d744c7804f0f1e15b46774019800625144c68733063a00244858013000a261400c898b0c9239a406b874b04ca1d2467d897b099224a4852829112be42a461d84d509fa25fc0068d5113062acc0bf8181030a37444c485db0cea11dc0b088a5115a2904241848514561fac47887a91c463d8c4188d6d061100660028aa1130a000c4a2898d0e660024485800512524294151863b0032257c854803d0f1a00944c7897b0eba1d6c006898113122dd445288af117a202440c81b9036a2254130822d0de6060402583f11dd500f631d80091216000c4a282a3131a19fc3998013000a1da404688ef05aa) (ReplayFast.packedGroup 6 0x1400689850c8600544c180191302004401340198ebe0062008c005001a2614321801f002225ec001897d0012257c00a89830afe242c27387270e42001c4c580470026006c2bb89890eae2634790877f0d66333c569838f1252123c553887d110201544758883006e0bca00fc00912be083c1328978803715dc2f385e90d6e1c9c086864b11fa23ec03d807710e6220c3d584990a261fcc02980ce80332624008897b000625f400689850012257c0028643002a260c2bf890b09ce1c9c39080071316011c0098759131a30243c68f2117ee2f3c5be8e5f06ba23bc2b282f70c06071443982ab148e126428e80551f062a944a24015802225ec0068985000a190c39387210012257c003898b000625f402380130f26117c2718015131a3c8400c85690ada26044bf875f131219c435b8e5f159e0bdc28a8ca48033001c4c58793001a2614393801112f6000c4be84e3002600143218721002a26347908b7d000201144c44015800e262c3c9897b000625f4009875713121d644c0856908e62e72008c005001a261432187270012257c003898b000625f4009860b07763dcc485801b13061e4c2728011002a25145a6801912fe032427b8ff50e9d00567b9864304d60ab4212837f063e005401082eb06ee0182008c00d130a00244af80050c86263400880eb12890046001897d001a2614004895f1ee6242c00d898309ca001c4c5879307761ca43938013000a182c5a68e57003225e4008897e803700346d88984801b001400689831d5e00344c1877b000625f44bd836d0bd6176c4c48727000e011c009801b1216139c24a887311de088402c401b801237c44af400d8012257c002800d193624a2006c00713161e4c2d485db131217742ef87270e4200244af800312fa011c00980050c1606b4005897b001a25fc2b684d70032126400d889b112e21fc53c8aab1a9a35a456888931df1006e001897d00261c9c2d48005000e00244af85db131206b4005897b001a135c023860b13161e4c4bf801b0bda0d7475c845307be0e3c3ab884c803315b4393872110de29fc53c8af91556226400c401b8ada1c9c390849510de29fc53c8af9113234e400ccd4d15a2041c44985b9010a005e0978af2801b193c02b84f70752361c00a81108017001c4c5863b0f2600244af800312fa011c009800506da117c271849510ea29fc42d88991a363ae4485805712fd0026003898b000625f40238013000a182c00486430ca2193c4c2892912f60db40058979053208c400680171306138c0f680190e421c9c39485db092a21bc43a887914fe21cc51588cd0f72226404b8b53173a10ec638801b0da1006600280090c9e25ec003898b002e260c32889290c862614001897d0032263c3ae898100da19bc11f401b85fa0a6441d88cb012e1b0c0e54019801625e417e873f000e003400280090ca2005c32782630006011c4be897b0c8626141b6898303e2011200bc0071316001400486511252002c4bc800312fa193c4bd8643130a0db40238017131e36b44c48059001609d400b8b3d131e16a40068007131600140048651125225e41188299000625f4327897b0c8626141b6862b008e004c0fd8f031f1a23bc47888e911ea1c9c3948e9d103e233453c87b917f20c142178e3701be139c0994017801a000c4be80050012193c4bd8643130a0db431580071316004c3ad89890eaa176c781898c801b002c4bc8007003d002e001897d000a0024327897b0c8626141b680071316011c009800d0016005c4c68759130211ec24a88751482057a00bc00312fa0014327897b0c8626141b680071316011c009878d131e1d743ad89811cd611ec5a1400b80120014327897b0006002c4be400d80120014327897b000625f400b800d0017139c26c800b1215005e001897d000a193c4bd8643130a0db431580071316004c393847b1e060792006c00312fa0014004864f12f6190c4c2836d000e262c0238013092a21d45208e6b17f20162005cd2512fd00260048a6d000625f4005890b001a25fc26d8d5104ea30ec83c8013000a182c4a290a900aa0a5c5c2886f10f228ac57c87ed10323d746ef8209015602a40cb81490fa606c40c8400d800a34cc00689850012002c485800312fa25ec536894514f62a7c494400d8012002c4858275000e262c001897d000a2a744c184e5002225ec22f8a6d191a0204002800314ae0554005890b12f624a40068007194a25f44a28cd7032e054440a862510b635ca008cc4f01920b0400a4009800a005c0488011001625e44c680071dd2005c00c80090e9600144c7873f04ea2cf4485829b1316000c4be8047002625ec273801b1e42397c57f8f6713121acc5f08c9d03e605c43af8929194a26042bd80488037000c4be84e712f2001c4c5804700260014395847b174e26044a282bd125200dc3af88f102d5006648580071316000c4be8013000a2614699897b09ce0db431c860e8013005c00380111dd22634005890b1316000c4be8013000a1d7454e8981130611ec2728019130a2fe40044019800625f43ae898108f6005c54e800700223ba44c6800b0eb6000c4be890b130613944bc80071316011c0098005131205ac3388bf711e602ec1ae889f128a2a0c5458015019225ea00bc00700223ba44c689790016242c13a898b000625f40238013000a)) (q (ReplayFast.packedGroup 5 0x14000864f0012257c003800b04ca3ba2005c001000a3abc00280010c9e00244af800b131e09944bc875d130226347b9890b000625f44c184e5001e2b9c4a2805503ed003e00280010c9e00244af800b131e09944bc875d13022634001897d002613dc128897f03822262005c98d000200244af8f7312160014327800312fa004c3bd800b1306139466184f712fe41e439e81c10ada3c8443e88990b722b444498f251a72005a005c98d000200244af8f7312160014327800312fa011c009850306a62b9c53a8291128a446c88f897900aa23bc5bc887310261cac24e8ce302290006002800f0002002c3218a9c801725ec003898b130a18e4001897d06da0014004895f001e000427a8255125200444c7800d008e004c53a8979041e36b4781805913110006002800912be326c001897d12f600044c28007131600444c78983001a24a400585891d2a21c2000c007131600444c789830f2625ec001897d000a00244af800f00ae242c27384b10026182c00c8929194a00044c6875713121d644c08569010e360c5ce4001800e0014004895f001e0064652897b1316260c22f8011131e1e4c0018047002600044c0875f13121adc3388ace80330acc45a4001800e262c008898f0f2625ec001897d0ad20002007c011131e25ec003898b000625f40238013000a25fc39e84d9001e260c3c9856d173a226c44b887310fe29e46138d8b1d820db41c78989130a333c3ab86b311122632007c00312fa25ec4bf84d9001241e44af80071316011c00980051be2242c007898d0eae262411d89850c861bac13280eb003a25e2007c00312fa25ec4bf84d9001241e4008898f12be001c4c58013000a1e345fc89850c861bac13280eb12f2003c477911e802325ec004895f000e262c001897d008e004c00280110eb626243aa898d1be2242c273801912fe08ec4c286430dd6099449489791dd205ac01b88f080331634719859f05062a4a008c75d130225ec006800912be001c4c5800312fa011c00980051306138c3aa898d0f32000474a8567130a25fc321805704ca242c4bc8a8b113222744758037005e24a2006c00d131e00444c285db047d00460028011003234cc4bf40198012257c0088f73121600344c780050c8609944bc875d002b2604004895f000625f4009800501d63abc4a289830076159c70f40118012257c002864304ca25ec008817b0012257c0028643001a263c132897b002225fc075894512f21d744c08729000625f4485887704910046006898f0012257c002864304ca25e43ae80071316000c0098057153a242c06089831516226c44e8873006e02542a58928801b) (q (ReplayFast.packedGroup 3 0x4c007800b002a26347c6876911e6227c0088981002e260c00682650e9e09444bc4017800a3abc0004011800a00043ae8eaf131e000c023800f002a2634009800b000e3e343b488f3113e23bc002800912be0004008890b12fa260c66184e509ee25fc39e80a0802b00140008eaf0b3a0014000864f13061d2c006c00312fa0014004895f0002004448584e508f614340058985001a001c4c5801305220ab415882b3128a429404a89791252015443c863b10320b2c4554011856a289a005c00b000200244af8f73121600143278d3304ca25fc4bc87590029003e00280010c9e00244af8eaf04ca260c01d89788017) (ReplayFast.packedGroup 0 0x14000864f0012257c0038003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1217555 : (runProg 6 (evenMask 217) (s1217555,get4 s1217555 0) p1217555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h29 h60 h93 h122 h123 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u124 := (R (R (R Z4087 u29 29) u60 60) u93 93)
  have good : Claims4 f s1217555 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3509,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,Z2583⟩,⟨⟨Z490,Z3721,Z490,Z490⟩,Z1353,(R u57 Z2076 57),Z2765⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1544,(R u124 Z2265 124),Z2891⟩,⟨⟨Z900,(R (R Z4081 u29 29) u93 93),Z900,Z900⟩,Z1733,Z2404,(R Z3233 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u70 Z1947 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z528,Z3763,Z528,Z528⟩,Z1387,Z2154,Z2792⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,Z1590,Z2330,(R u57 Z2920 57)⟩,⟨⟨Z939,Z4098,Z939,Z939⟩,(R Z1769 u3 3),Z2429,Z3317⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3619,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u72 72),(R u71 Z1993 71),Z2674⟩,⟨⟨Z574,Z3816,Z574,Z574⟩,(R u124 Z1419 124),Z2194,Z2814⟩,⟨⟨(R Z787 u72 72),Z4047,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1635 u128 128),Z2353,(R u57 Z3013 57)⟩,⟨⟨Z988,Z4116,Z988,Z988⟩,Z1806,Z2466,Z3353⟩⟩,⟨⟨⟨Z453,Z3661,Z453,Z453⟩,Z1293,(R Z2033 u8 8),(R u124 Z2693 124)⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2232,Z2844⟩,⟨⟨Z860,Z4064,Z860,Z860⟩,Z1696,Z2380,(R u125 (R Z3155 u93 93) 125)⟩,⟨⟨Z1057,Z4134,Z1057,Z1057⟩,Z1848,(R u57 Z2499 57),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1129 7),Z4158,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2083 57),Z2770⟩,⟨⟨(R u7 Z704 7),Z4017,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1558 u29 29),(R u124 Z2269 124),Z2898⟩,⟨⟨Z907,(R (R Z4085 u29 29) u93 93),Z907,Z907⟩,(R Z1743 u66 66),Z2412,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3601,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1172,Z1952,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z550,Z3778,Z550,Z550⟩,Z1403,(R (R Z2164 u105 105) u122 122),Z2797⟩,⟨⟨Z751,(R (R Z4034 u29 29) u93 93),Z751,Z751⟩,Z1610,Z2334,(R u57 Z2927 57)⟩,⟨⟨(R Z948 u67 67),Z4103,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1780,Z2435,Z3321⟩⟩,⟨⟨⟨Z421,Z3633,Z421,Z421⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R u124 Z2678 124)⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,Z1481,Z2205,Z2820⟩,⟨⟨(R u1 Z795 1),Z4051,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1639 u128 128),Z2360,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z998,Z4121,Z998,Z998⟩,Z1820,Z2474,Z3376⟩⟩,⟨⟨⟨Z463,Z3690,Z463,Z463⟩,Z1309,Z2045,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,Z2241,Z2853⟩,⟨⟨Z875,Z4068,Z875,Z875⟩,Z1704,Z2385,(R Z3179 u61 61)⟩,⟨⟨(R u6 Z1073 6),Z4139,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R u57 Z2506 57),Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3564,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1144 71),Z4164,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2615⟩,⟨⟨Z513,Z3749,Z513,Z513⟩,Z1375,Z2126,Z2781⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1579,(R Z2297 u61 61),Z2908⟩,⟨⟨(R Z921 u3 3),Z4090,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1748,Z2416,Z3268⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3609,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1181,(R u7 Z1968 7),Z2651⟩,⟨⟨Z555,Z3784,Z555,Z555⟩,(R u124 Z1408 124),Z2170,Z2804⟩,⟨⟨(R Z760 u8 8),Z4038,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1615,Z2340,(R u57 Z2952 57)⟩,⟨⟨Z954,Z4107,Z954,Z954⟩,Z1789,Z2446,Z3331⟩⟩,⟨⟨⟨Z433,Z3645,Z433,Z433⟩,Z1269,Z2005,(R u124 Z2682 124)⟩,⟨⟨Z607,Z3831,Z607,Z607⟩,Z1496,(R (R Z2220 u105 105) u123 123),Z2832⟩,⟨⟨(R u65 Z821 65),Z4055,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),Z2367,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z1003,Z4125,Z1003,Z1003⟩,Z1827,(R Z2484 u128 128),Z3384⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3708,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R Z2060 u72 72),Z2755⟩,⟨⟨(R u70 Z673 70),Z3877,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1530 u93 93),Z2253,Z2859⟩,⟨⟨Z886,Z4072,Z886,Z886⟩,(R Z1715 u2 2),Z2390,(R Z3183 u61 61)⟩,⟨⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1869,Z2562,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3570,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u70 Z1940 70),Z2620⟩,⟨⟨(R Z522 u67 67),Z3759,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1380,Z2140,Z2785⟩,⟨⟨(R u71 Z729 71),Z4025,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u93 93),(R u125 Z2316 125),(R u57 Z2914 57)⟩,⟨⟨Z931,Z4094,Z931,Z931⟩,Z1754,Z2422,Z3278⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3615,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u7 Z1977 7),Z2659⟩,⟨⟨Z565,Z3791,Z565,Z565⟩,(R u124 Z1414 124),Z2181,Z2810⟩,⟨⟨Z778,Z4042,Z778,Z778⟩,Z1624,Z2345,(R u57 Z2956 57)⟩,⟨⟨Z977,Z4112,Z977,Z977⟩,(R Z1798 u67 67),Z2458,Z3339⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3654,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1286,Z2022,(R u124 Z2687 124)⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R Z1502 u29 29),Z2225,Z2838⟩,⟨⟨Z849,Z4059,Z849,Z849⟩,(R u65 Z1679 65),Z2372,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z1037,Z4130,Z1037,Z1037⟩,Z1836,(R u57 Z2490 57),Z3405⟩⟩,⟨⟨⟨Z480,Z3715,Z480,Z480⟩,Z1344,(R u57 Z2067 57),Z2760⟩,⟨⟨(R u70 Z679 70),Z3881,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1539,(R u124 Z2259 124),Z2884⟩,⟨⟨(R Z895 u66 66),(R (R Z4077 u29 29) u93 93),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1724,Z2396,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,Z2566,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3510,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u7 Z1118 7),Z4154,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,Z1354,(R u57 Z2078 57),Z2766⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1552,(R u124 Z2266 124),Z2892⟩,⟨⟨Z902,(R (R Z4082 u29 29) u93 93),Z902,Z902⟩,Z1736,Z2409,(R Z3234 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u70 Z1949 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z529,Z3764,Z529,Z529⟩,Z1389,Z2156,Z2793⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,Z1595,Z2331,(R u57 Z2921 57)⟩,⟨⟨Z942,Z4100,Z942,Z942⟩,(R Z1772 u3 3),Z2431,Z3318⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1212 u72 72),(R u71 Z1994 71),(R u124 Z2675 124)⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R u124 Z1420 124),Z2195,Z2815⟩,⟨⟨(R Z789 u72 72),Z4048,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1636 u128 128),Z2356,(R u57 Z3014 57)⟩,⟨⟨Z990,Z4117,Z990,Z990⟩,Z1810,Z2468,Z3372⟩⟩,⟨⟨⟨Z454,Z3665,Z454,Z454⟩,Z1294,(R Z2034 u8 8),Z2696⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2234,Z2845⟩,⟨⟨Z863,Z4065,Z863,Z863⟩,Z1698,Z2381,Z3158⟩,⟨⟨(R u6 Z1060 6),Z4135,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1849,(R u57 Z2502 57),Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3521,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z506,Z3737,Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z2771⟩,⟨⟨(R u7 Z706 7),(R (R Z4018 u29 29) u93 93),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1565,Z2271,Z2904⟩,⟨⟨Z913,(R (R Z4086 u29 29) u93 93),Z913,Z913⟩,(R Z1744 u66 66),Z2413,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u7 Z1962 7),Z2647⟩,⟨⟨Z551,Z3780,Z551,Z551⟩,Z1404,(R (R Z2166 u105 105) u122 122),Z2800⟩,⟨⟨Z752,Z4035,Z752,Z752⟩,Z1612,Z2335,(R u57 Z2928 57)⟩,⟨⟨(R Z950 u67 67),Z4104,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1783,Z2437,Z3323⟩⟩,⟨⟨⟨Z424,Z3635,Z424,Z424⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2679⟩,⟨⟨Z584,Z3828,Z584,Z584⟩,Z1492,Z2214,Z2821⟩,⟨⟨(R u1 Z800 1),Z4052,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1640,Z2361,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z1000,Z4122,Z1000,Z1000⟩,Z1823,Z2479,Z3378⟩⟩,⟨⟨⟨Z466,Z3692,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),Z2051,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,Z2250,Z2854⟩,⟨⟨Z876,Z4069,Z876,Z876⟩,Z1705,Z2387,(R Z3180 u61 61)⟩,⟨⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1857,Z2541,Z3437⟩⟩⟩,⟨⟨⟨⟨Z187,Z3566,Z187,Z187⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),Z2616⟩,⟨⟨Z516,Z3754,Z516,Z516⟩,Z1376,Z2135,Z2782⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1581 u93 93),(R Z2299 u61 61),(R Z2909 u128 128)⟩,⟨⟨Z926,Z4091,Z926,Z926⟩,Z1749,Z2419,Z3272⟩⟩,⟨⟨⟨Z368,Z3610,Z368,Z368⟩,(R Z1184 u8 8),(R u7 Z1971 7),Z2653⟩,⟨⟨Z556,Z3786,Z556,Z556⟩,(R u124 Z1410 124),Z2172,Z2806⟩,⟨⟨(R Z761 u8 8),Z4039,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1616,Z2341,(R u57 Z2953 57)⟩,⟨⟨Z973,Z4108,Z973,Z973⟩,(R Z1794 u67 67),Z2448,Z3333⟩⟩,⟨⟨⟨Z434,Z3651,Z434,Z434⟩,Z1271,Z2011,Z2683⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,Z1497,(R (R Z2222 u105 105) u123 123),Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4056,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1661,Z2368,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z1008,Z4126,Z1008,Z1008⟩,Z1828,(R Z2485 u128 128),Z3385⟩⟩,⟨⟨⟨Z474,Z3710,Z474,Z474⟩,(R Z1321 u122 122),(R Z2061 u72 72),Z2757⟩,⟨⟨(R u70 Z674 70),Z3878,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u93 93),Z2254,Z2868⟩,⟨⟨Z889,Z4073,Z889,Z889⟩,(R Z1718 u2 2),Z2392,Z3184⟩,⟨⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1874 u5 5),Z2563,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3572,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1153 71),(R u70 Z1941 70),Z2627⟩,⟨⟨(R Z524 u67 67),Z3760,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1381,Z2141,Z2786⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1586 u93 93),(R u125 Z2318 125),(R u57 Z2916 57)⟩,⟨⟨Z933,Z4095,Z933,Z933⟩,Z1760,Z2424,Z3279⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3616,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R u7 Z1978 7),Z2660⟩,⟨⟨Z566,Z3792,Z566,Z566⟩,Z1415,Z2185,Z2811⟩,⟨⟨Z781,Z4043,Z781,Z781⟩,Z1625,Z2346,(R u57 Z3010 57)⟩,⟨⟨Z978,Z4113,Z978,Z978⟩,Z1799,Z2459,Z3341⟩⟩,⟨⟨⟨(R Z447 u2 2),Z3656,(R Z447 u2 2),(R Z447 u2 2)⟩,Z1290,Z2023,(R u124 Z2688 124)⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1505 u29 29),Z2227,Z2839⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,(R (R Z1687 u105 105) u113 113),Z2374,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R (R Z1054 u69 69) u93 93),Z4131,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1837,(R u57 Z2493 57),Z3410⟩⟩,⟨⟨⟨Z481,Z3716,Z481,Z481⟩,Z1345,(R u57 Z2070 57),Z2761⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,Z1540,Z2260,Z2885⟩,⟨⟨(R Z896 u66 66),(R (R Z4078 u29 29) u93 93),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1725,Z2398,Z3211⟩,⟨⟨Z1105,Z4149,Z1105,Z1105⟩,Z1880,Z2567,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z495 u3 3),Z3724,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1356,(R u57 Z2080 57),Z2767⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1553,Z2267,Z2895⟩,⟨⟨Z903,(R (R Z4083 u29 29) u93 93),Z903,Z903⟩,(R Z1741 u66 66),Z2410,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3579,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1168,(R u70 Z1950 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z548,Z3775,Z548,Z548⟩,Z1392,Z2158,Z2794⟩,⟨⟨Z746,Z4032,Z746,Z746⟩,Z1607,Z2332,(R u57 Z2922 57)⟩,⟨⟨(R Z945 u67 67),Z4101,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1775,Z2433,Z3319⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3623,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1213 u72 72),(R u71 Z1997 71),Z2676⟩,⟨⟨Z578,Z3825,Z578,Z578⟩,(R u124 Z1421 124),Z2201,Z2817⟩,⟨⟨(R Z790 u72 72),(R (R Z4049 u29 29) u93 93),(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1637 u128 128),Z2357,(R u57 Z3015 57)⟩,⟨⟨Z992,Z4118,Z992,Z992⟩,Z1812,Z2470,Z3373⟩⟩,⟨⟨⟨Z457,Z3670,Z457,Z457⟩,Z1295,(R Z2035 u8 8),Z2700⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,Z2236,Z2849⟩,⟨⟨(R Z866 u2 2),Z4066,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1699,Z2382,Z3172⟩,⟨⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,(R u57 Z2503 57),Z3433⟩⟩⟩,⟨⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2607⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,(R (R Z1372 u89 89) u123 123),Z2118,Z2776⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,Z2276,(R Z2906 u128 128)⟩,⟨⟨Z916,(R (R Z4088 u29 29) u93 93),Z916,Z916⟩,(R Z1745 u66 66),Z2414,Z3266⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u7 Z1965 7),Z2648⟩,⟨⟨Z552,Z3782,Z552,Z552⟩,(R u124 Z1405 124),(R (R Z2167 u105 105) u122 122),Z2801⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,Z1613,Z2336,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,Z1784,Z2439,Z3327⟩⟩,⟨⟨⟨Z425,Z3641,Z425,Z425⟩,(R u57 Z1231 57),(R u71 Z2003 71),Z2680⟩,⟨⟨Z587,Z3829,Z587,Z587⟩,Z1493,(R (R Z2217 u105 105) u123 123),Z2823⟩,⟨⟨(R u1 Z806 1),Z4053,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),Z2362,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z1001,Z4123,Z1001,Z1001⟩,Z1824,(R Z2482 u128 128),Z3380⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3696,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1318 u89 89) u122 122),Z2054,Z2753⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1528 u93 93),Z2251,Z2856⟩,⟨⟨Z880,Z4070,Z880,Z880⟩,Z1707,Z2388,(R Z3181 u61 61)⟩,⟨⟨(R u6 Z1077 6),Z4141,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1860,Z2547,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3568,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2618⟩,⟨⟨Z519,Z3756,Z519,Z519⟩,Z1377,Z2138,Z2783⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1582 u93 93),(R Z2301 u61 61),(R Z2910 u128 128)⟩,⟨⟨Z928,Z4092,Z928,Z928⟩,Z1751,Z2420,Z3273⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1190,(R u7 Z1973 7),Z2654⟩,⟨⟨Z557,Z3787,Z557,Z557⟩,(R u124 Z1411 124),Z2175,Z2807⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1618,Z2342,(R u57 Z2954 57)⟩,⟨⟨Z975,Z4109,Z975,Z975⟩,(R Z1795 u67 67),Z2450,Z3335⟩⟩,⟨⟨⟨Z437,Z3652,Z437,Z437⟩,Z1274,Z2016,(R u124 Z2684 124)⟩,⟨⟨Z613,Z3833,Z613,Z613⟩,Z1499,Z2223,Z2836⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,(R u65 Z1670 65),Z2369,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z4127,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1830,(R Z2486 u128 128),Z3386⟩⟩,⟨⟨⟨Z477,Z3712,Z477,Z477⟩,Z1322,(R Z2062 u72 72),Z2758⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1532 u93 93),(R u124 Z2255 124),Z2880⟩,⟨⟨(R Z892 u66 66),Z4075,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1721,Z2393,(R u125 Z3193 125)⟩,⟨⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),Z2564,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3574,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1155 71),(R u70 Z1944 70),Z2630⟩,⟨⟨(R Z526 u67 67),Z3761,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1383,Z2142,Z2790⟩,⟨⟨(R u71 Z732 71),Z4027,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1587,(R Z2324 u105 105),(R u57 Z2917 57)⟩,⟨⟨Z935,Z4096,Z935,Z935⟩,Z1763,Z2425,Z3280⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3617,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1204,(R u71 Z1988 71),Z2663⟩,⟨⟨Z569,Z3801,Z569,Z569⟩,(R u124 Z1416 124),Z2191,Z2812⟩,⟨⟨Z784,Z4044,Z784,Z784⟩,Z1627,Z2348,(R u57 Z3011 57)⟩,⟨⟨Z979,Z4114,Z979,Z979⟩,Z1800,Z2460,Z3351⟩⟩,⟨⟨⟨Z450,Z3658,Z450,Z450⟩,Z1291,Z2025,(R u124 Z2690 124)⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1506 u29 29),Z2228,Z2840⟩,⟨⟨Z856,Z4062,Z856,Z856⟩,Z1693,Z2377,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R (R Z1055 u69 69) u93 93),Z4132,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1839,(R u57 Z2496 57),Z3415⟩⟩,⟨⟨⟨Z484,Z3718,Z484,Z484⟩,Z1346,(R u57 Z2072 57),Z2762⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,Z1541,(R u124 Z2261 124),Z2886⟩,⟨⟨(R Z897 u66 66),(R (R Z4079 u29 29) u93 93),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1727,Z2399,Z3231⟩,⟨⟨Z1110,Z4151,Z1110,Z1110⟩,Z1883,Z2579,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1127 7),Z4157,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z500 u3 3),Z3733,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1365,(R u57 Z2081 57),Z2768⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1555 u29 29),(R u124 Z2268 124),Z2897⟩,⟨⟨Z905,(R (R Z4084 u29 29) u93 93),Z905,Z905⟩,(R Z1742 u66 66),Z2411,Z3236⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3598,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1170,(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨Z549,Z3776,Z549,Z549⟩,Z1402,Z2161,Z2796⟩,⟨⟨Z749,Z4033,Z749,Z749⟩,Z1609,Z2333,(R u57 Z2926 57)⟩,⟨⟨(R Z947 u67 67),Z4102,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1778,Z2434,Z3320⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3632,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),(R u71 Z1999 71),Z2677⟩,⟨⟨Z579,Z3826,Z579,Z579⟩,Z1422,Z2203,Z2819⟩,⟨⟨Z792,Z4050,Z792,Z792⟩,(R Z1638 u128 128),Z2359,(R u124 Z3098 124)⟩,⟨⟨Z994,Z4119,Z994,Z994⟩,Z1814,Z2472,Z3375⟩⟩,⟨⟨⟨Z460,Z3689,Z460,Z460⟩,Z1307,Z2040,Z2703⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1523,Z2238,Z2850⟩,⟨⟨Z873,Z4067,Z873,Z873⟩,Z1701,Z2383,Z3178⟩,⟨⟨(R u6 Z1071 6),Z4138,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,(R u57 Z2505 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3563,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,(R (R Z1374 u89 89) u123 123),Z2121,Z2780⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1567,Z2280,(R Z2907 u128 128)⟩,⟨⟨(R Z919 u3 3),(R (R Z4089 u29 29) u93 93),(R Z919 u3 3),(R Z919 u3 3)⟩,Z1746,Z2415,Z3267⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u7 Z1967 7),Z2650⟩,⟨⟨Z553,Z3783,Z553,Z553⟩,Z1406,(R (R Z2168 u105 105) u122 122),Z2803⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1614,Z2339,(R u57 Z2951 57)⟩,⟨⟨Z952,Z4106,Z952,Z952⟩,Z1786,Z2445,Z3328⟩⟩,⟨⟨⟨Z431,Z3644,Z431,Z431⟩,(R u57 Z1232 57),(R u71 Z2004 71),(R u124 Z2681 124)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3830,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1494,(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨Z814,Z4054,Z814,Z814⟩,(R u1 Z1647 1),Z2366,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z1002,Z4124,Z1002,Z1002⟩,Z1825,Z2483,Z3382⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3707,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R Z2059 u72 72),Z2754⟩,⟨⟨(R u70 Z670 70),Z3876,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1529 u93 93),(R u124 Z2252 124),Z2858⟩,⟨⟨Z882,Z4071,Z882,Z882⟩,Z1710,Z2389,(R Z3182 u61 61)⟩,⟨⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1866,Z2560,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3569,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2619⟩,⟨⟨(R Z521 u67 67),Z3758,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1378,Z2139,Z2784⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1583 u93 93),(R u125 Z2305 125),(R Z2911 u128 128)⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,Z1752,Z2421,Z3274⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1191,(R u7 Z1976 7),Z2657⟩,⟨⟨Z560,Z3789,Z560,Z560⟩,Z1413,Z2179,Z2808⟩,⟨⟨Z777,Z4041,Z777,Z777⟩,Z1619,Z2343,(R u57 Z2955 57)⟩,⟨⟨Z976,Z4111,Z976,Z976⟩,(R Z1796 u67 67),Z2456,Z3337⟩⟩,⟨⟨⟨Z440,Z3653,Z440,Z440⟩,Z1277,Z2019,Z2686⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3835,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1500,Z2224,Z2837⟩,⟨⟨Z847,Z4058,Z847,Z847⟩,(R u65 Z1673 65),Z2371,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z1031,Z4128,Z1031,Z1031⟩,Z1835,(R Z2487 u128 128),Z3390⟩⟩,⟨⟨⟨Z478,Z3713,Z478,Z478⟩,Z1339,(R Z2063 u72 72),Z2759⟩,⟨⟨(R u70 Z677 70),Z3880,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R u124 Z2257 124),Z2881⟩,⟨⟨(R Z894 u66 66),Z4076,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1722,Z2394,(R u125 Z3194 125)⟩,⟨⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1876 u5 5),Z2565,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u70 Z1946 70),Z2639⟩,⟨⟨Z527,Z3762,Z527,Z527⟩,Z1386,Z2143,Z2791⟩,⟨⟨Z735,Z4028,Z735,Z735⟩,Z1589,Z2329,(R u57 Z2918 57)⟩,⟨⟨Z937,Z4097,Z937,Z937⟩,(R Z1768 u3 3),Z2427,Z3284⟩⟩,⟨⟨⟨Z391,Z3618,Z391,Z391⟩,Z1207,(R u71 Z1991 71),Z2666⟩,⟨⟨Z570,Z3803,Z570,Z570⟩,(R u124 Z1417 124),Z2193,Z2813⟩,⟨⟨(R Z786 u72 72),Z4046,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1634,Z2351,(R u57 Z3012 57)⟩,⟨⟨Z981,Z4115,Z981,Z981⟩,Z1803,Z2461,Z3352⟩⟩,⟨⟨⟨Z451,Z3660,Z451,Z451⟩,Z1292,Z2028,(R u124 Z2691 124)⟩,⟨⟨(R u6 Z647 6),Z3841,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2230,Z2841⟩,⟨⟨Z858,(R (R Z4063 u29 29) u93 93),Z858,Z858⟩,Z1695,Z2379,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z1056 u69 69) u93 93),Z4133,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1846,(R u57 Z2497 57),Z3427⟩⟩,⟨⟨⟨Z487,Z3719,Z487,Z487⟩,Z1347,(R u57 Z2074 57),Z2764⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1543,(R u124 Z2263 124),Z2888⟩,⟨⟨Z898,(R (R Z4080 u29 29) u93 93),Z898,Z898⟩,Z1731,Z2401,(R Z3232 u61 61)⟩,⟨⟨(R u7 Z1113 7),Z4152,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1886,Z2580,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1217555 ok1217555)
