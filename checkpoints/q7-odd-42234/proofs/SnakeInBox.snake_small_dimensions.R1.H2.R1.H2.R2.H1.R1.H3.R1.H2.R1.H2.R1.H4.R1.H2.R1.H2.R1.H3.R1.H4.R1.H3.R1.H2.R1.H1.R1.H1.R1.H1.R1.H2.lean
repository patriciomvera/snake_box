import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 974951) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 688133) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 121510733373595)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 13422362641) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 31338296188949) (lf 3522869) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579221) (lf 109963377180726) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 7047274537)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (node (lf 103916399583387) (lf 15033401440) (lf 103916399583387) (lf 103916399583387)) (lf 5839151171) (lf 69826438291503))) (node (node (node (lf 172037) (lf 8389615723) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 17046683653) (lf 57727649128487) (lf 57727649128487)) (lf 11806208975238511067168) (lf 53332555767885)) (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 1015825) (lf 7449485359) (lf 7449485359)) (lf 8486466157489772093574) (lf 123709890961569)) (node (node (lf 50031738724379) (lf 3375425) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104703966975552176150) (lf 126456320278586) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906611405) (lf 132506789159081)) (node (node (lf 53330676293663) (lf 3441009) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 52232641470535) (lf 140203773452495))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 13422362631) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 1941737)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772715033) (lf 117661166649416) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 3441021) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244511) (lf 53332287348821) (lf 13577312605488510795824))) (node (node (node (lf 1679493) (lf 140203706269886) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 1015815) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 118208171548823) (lf 3424553) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 139649252048936) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 108203214782563847118798918)) (node (node (lf 10805813397) (lf 3277145) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 119861129461846) (lf 101717107875993) (lf 101717107875993)) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 123709622509721) (lf 8892402629997261095088)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523800663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 14362001425) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 53332555800657)) (node (node (lf 101715631349911) (lf 3473719) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782372) (lf 123157516910646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 10805829783) (lf 3228009) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844155546) (lf 15436054630) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995624981) (lf 132507192090831))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 10200743943) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389089) (lf 68725987057693)) (node (node (lf 82814444134824463330082835) (lf 3195157) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 57729259987013) (lf 141302345441441)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091735) (lf 139650460008506) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 59930565173323)) (node (node (lf 87045020344130017658339344) (lf 3391859) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 103367511432038939215052822) (lf 8855513644349823500462))) (node (node (node (lf 237585) (lf 14093884496544365527102) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 14362001415) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 69825498701855)) (node (node (lf 85771907383428) (lf 3178785) (lf 85771907383428) (lf 85771907383428)) (node (lf 62126769446953) (lf 100066832859176) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 1941669)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 128656283091016) (lf 35737953542169) (lf 35737953542169)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 6510288983) (lf 132507192107217))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 10200743953) (lf 129205167055019) (lf 129205167055019)) (lf 46734412128323) (lf 140202833862815)) (node (node (lf 118209782145171) (lf 3244331) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497320592) (lf 13422362676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 108203214782563297027211302)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (node (lf 101717040758936) (lf 131955757547606) (lf 101717040758936) (lf 101717040758936)) (lf 123709085556937) (lf 16175177901)) (node (node (lf 11342749859) (lf 11274616837) (lf 11342749859) (lf 11342749859)) (lf 106115691372703) (lf 123159866687640) (lf 1007735)))) (node (node (node (node (lf 1204359) (lf 7986667575) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 15435874309) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356228129) (lf 53332555817045)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 12986944728738600452128)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 12214829110) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 15638257865)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026805) (lf 139653681234026) (lf 35738222026805) (lf 35738222026805)) (lf 12544182333624451366932) (lf 132507192058031))) (node (node (node (lf 188423) (lf 8255135803) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 425991) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 105181121531399715726917660)) (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702695) (lf 105563317338136) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167352037526) (lf 119859653066816) (lf 101167352037526) (lf 101167352037526)) (lf 6375989323) (lf 58830516477995)) (node (node (lf 106113677910169) (lf 3539315) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 119311441649815) (lf 1974385))) (node (node (node (lf 630813) (lf 141304358887615) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 47832446984211) (lf 3178789) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645356941328) (lf 11274977320) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 50033081294923) (lf 1892455)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 3825639449) (lf 14362001492) (lf 3825639449) (lf 3825639449)) (lf 1712209) (lf 68727060930667)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 69823216705591) (lf 53332287332377) (lf 141303419363505))) (node (node (node (lf 253959) (lf 141303352131776) (lf 253959) (lf 253959)) (node (lf 1053944579064430763) (lf 426001) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13490495683) (lf 140202699612367)) (node (node (lf 7896026205551489900678) (lf 3211569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187603) (lf 15033172020) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 126458467762266) (lf 32439015923739) (lf 32439015923739)) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 52233044189259) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 7919566904) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 16107044869) (lf 1384489) (lf 1384489)) (lf 35737953509409) (lf 68725718605909)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3162431) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930791) (lf 12482936890) (lf 34638441930791) (lf 34638441930791)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 48934106587207) (lf 131407411994831))) (node (node (node (lf 1237127) (lf 1711436586065559612) (lf 1237127) (lf 1237127)) (node (lf 101716168335497) (lf 12482723847) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728433) (lf 123160135041180)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 131954281152576) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 109412288176133265261412394)) (node (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 105565801250972) (lf 118761685827734) (lf 62129722695761))) (node (node (node (lf 1417361) (lf 140754603065534) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 15704342535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3162407) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 126455112319016) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 61029942616135)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 15704342612) (lf 3825541145) (lf 3825541145)) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 6510288921) (lf 132507057660081))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 31337759301653) (lf 3375413) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840803) (lf 1015860) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 7584161895)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107603027) (lf 69826438324327)) (node (node (lf 88858040197222780681601030) (lf 12885426181) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 104576584825608357357961242) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 974935) (lf 286727) (lf 286727)) (node (lf 100617059377319) (lf 1089620) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 122610245001371)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 13422960712) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 1843297)) (node (node (lf 48930482233365) (lf 3359031) (lf 48930482233365) (lf 48930482233365)) (node (lf 33538661834773) (lf 12214501430) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 139653010145376) (lf 105015911211163) (lf 105015911211163)) (lf 6107586627) (lf 110620845065368920025317422))) (node (node (node (lf 303109) (lf 8389615707) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 17046741118) (lf 57727649128485) (lf 57727649128485)) (lf 11806208974138999439392) (lf 68725987057749)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 1187964) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 141302345474257)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407757334) (lf 128655343566906) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8707854109071898132676) (lf 1080992019110232232)) (node (node (lf 35736342732825) (lf 3457393) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 103367511432038939215151174) (lf 140203773452463))) (node (node (node (lf 6198790635083801870468) (lf 14093884496544902529118) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 13422878792) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 69825498701911)) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 10201563160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 1908933)) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825655849) (lf 119860189937736) (lf 3825655849) (lf 3825655849)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 8265006124671624773776) (lf 3473789) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 48934106603593) (lf 13577312605488242360368))) (node (node (node (lf 1417373) (lf 141304358904033) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 1106044) (lf 129205167038635) (lf 129205167038635)) (lf 111063963566275) (lf 140202833862871)) (node (node (lf 118209782161559) (lf 3522857) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 12214255668) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 108203214782563847118798886)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 123159664394326) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573321) (lf 15906726093)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 119311441666201) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204357) (lf 8523800631) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 120960977551514)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 14362484822) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 53332555800609)) (node (node (lf 101715094462601) (lf 3522871) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464596172608782356) (lf 126456051843126) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 7047028777)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (node (lf 103366643761306) (lf 139653412798566) (lf 103366643761306) (lf 103366643761306)) (lf 51133264076821) (lf 132507192090799))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 10201653272) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 10200973336) (lf 7449468967) (lf 7449468967)) (lf 48933703852103) (lf 9445746397716005191888)) (node (node (lf 87421711769747) (lf 3424579) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 87046200935750735069642768) (lf 3424627) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 103367511432038389123694614) (lf 9372026984762365821102))) (node (node (node (lf 368657) (lf 14093884494345342271550) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 14362402902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 69825364451415)) (node (node (lf 85772108734596) (lf 3211553) (lf 85772108734596) (lf 85772108734596)) (node (lf 91880723694654925561987088) (lf 102265856147496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 15906414757)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 131954818023496) (lf 4362543157) (lf 4362543157)) (lf 16040714439) (lf 129758144315562)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 5973401673) (lf 132507192107185))) (node (node (node (lf 253969) (lf 141304291786976) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 10201735192) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3260715) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 688180) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 105565532782744) (lf 14362312790) (lf 105565532782744) (lf 105565532782744)) (lf 132505178579145) (lf 1080994218401956012)) (node (node (lf 11611185315) (lf 11275378728) (lf 11611185315) (lf 11611185315)) (lf 140200686117047) (lf 119311374549144) (lf 974947)))) (node (node (node (node (lf 1335431) (lf 7047159865) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 15436128358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738222010417) (lf 68725987057755)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 12986944728738332016672)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 15638257833)) (node (node (lf 14966579355) (lf 3309933) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311931) (lf 16107143280) (lf 68723839311931) (lf 68723839311931)) (lf 12544200348022960848916) (lf 140203907735759))) (node (node (node (lf 319495) (lf 68726792364093) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 1105972) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 123709890977997)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 109961363914776) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 123158187999296) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 109412288176133265261609034)) (node (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (lf 105565801365676) (lf 122609976533143) (lf 62129856946281))) (node (node (node (lf 630829) (lf 141304358756543) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 15033491552) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3195173) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 117659019165736) (lf 106114751783085) (lf 106114751783085)) (lf 50032947060803) (lf 61029942616163)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 14630469716) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 6644097059) (lf 3506559) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 5973385289) (lf 132507191877809))) (node (node (node (lf 385031) (lf 3162371) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 1187892) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 140202699612319)) (node (node (lf 7896026205551422750854) (lf 3309873) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 15435874356) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 127558852591782)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665770) (lf 128657491050586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 52233044189211) (lf 1007699)))) (node (node (node (node (lf 1597603) (lf 64878166081592) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 16107217008) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568176) (lf 51133398294557)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (lf 15906513101) (lf 16175145161)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 52232775721031) (lf 131407411994799))) (node (node (node (lf 1368199) (lf 14020088513050138345532) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 12483354682) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 1826911)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 12885917760) (lf 31339772813337) (lf 31339772813337)) (lf 14027448523) (lf 109412288176132714901618730)) (node (node (lf 123708011454621) (lf 3375485) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 999917878962077846) (lf 62129722695729))) (node (node (node (lf 1679505) (lf 140754602934462) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 15704580202) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3211559) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 128654135607336) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 61029942616103)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 94298575369917379513745432) (lf 16107044948) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 101553310987325458780586000) (lf 13429734148749316948012)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 96111964126363120197550110) (lf 5973286937) (lf 141303419117745))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 48929945346069) (lf 3391797) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840787) (lf 17046683700) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 62129454243913)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124557991190806554) (lf 126458870415456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933443) (lf 69826438324303)) (node (node (lf 88859811084653856798556166) (lf 12885991488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 104576584816600607743361050) (lf 679987))))) (node (node (node (node (node (lf 286739) (lf 974903) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 14362001413) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 122060556427466)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 688145) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 53332690051161)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 7584161865)) (node (node (lf 86441664369572614550798358) (lf 3539303) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104466222637226) (lf 128658296356966) (lf 104466222637226) (lf 104466222637226)) (lf 6107586579) (lf 132507192090855))) (node (node (node (lf 565253) (lf 8389615675) (lf 565253) (lf 565253)) (node (lf 57727112224777) (lf 139271) (lf 57727112224777) (lf 57727112224777)) (lf 106115691421873) (lf 53332555767837)) (node (node (lf 5570224147) (lf 3490067) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 17046683665) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 123709890896033)) (node (node (lf 50031738707987) (lf 3440961) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 131953878499386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1695823) (lf 1925227)) (node (node (lf 53330676293661) (lf 3482023) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 103367511432038939215151126) (lf 9372026984762366017742))) (node (node (node (lf 7379382255801213173892) (lf 14093884496544902529086) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 688135) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 53332690001951)) (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 139648178307096) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 1908901)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 3825655833) (lf 123158724870216) (lf 3825655833) (lf 3825655833)) (lf 14966972619) (lf 130857723322570)) (node (node (lf 8265006124671624741008) (lf 3506557) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 5973401685) (lf 13577312604388730732592))) (node (node (node (lf 1679517) (lf 141304358904001) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 123710025162911)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 12482723892) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 108203214755541699262988326)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (node (lf 105565532897448) (lf 126458199326806) (lf 105565532897448) (lf 105565532897448)) (lf 132505178595529) (lf 15906726061)) (node (node (lf 29140078370853) (lf 10200743941) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 123709622395033) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335429) (lf 7986798679) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 15033171973) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260921) (lf 122060489179290)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 14630469649) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 12986944728738600517712)) (node (node (lf 119309428007063) (lf 3178809) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363446580124630417428) (lf 128655075131446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 13282160193960348811304)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (node (lf 104466155389082) (lf 131957099724906) (lf 104466155389082) (lf 104466155389082)) (lf 12544200349672429731908) (lf 140203907735783))) (node (node (node (lf 1613957) (lf 8255266907) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 11274616839) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 100065759117336) (lf 7449600047) (lf 7449600047)) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168998) (lf 12885590080) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 88521357631641) (lf 3473779) (lf 88521357631641) (lf 88521357631641)) (lf 95507501207548606221221916) (lf 122610110881991) (lf 9372026984762097385646))) (node (node (node (lf 630801) (lf 115457101795695841518534718) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 14630469639) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 52232909938719)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 105564391079976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 1613989)) (node (node (lf 2214830101) (lf 3424597) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 13422788680) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 130857655943338)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 5973401625) (lf 141303419363561))) (node (node (node (lf 385041) (lf 141304291786944) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953832472922519257092) (lf 140202699612375)) (node (node (lf 6715326495144419672198) (lf 3309867) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 14362001460) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 130857454854342)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 1957999)) (node (node (lf 11611218085) (lf 425989) (lf 11611218085) (lf 11611218085)) (lf 140200686117039) (lf 123159866572952) (lf 974931)))) (node (node (node (node (lf 1597575) (lf 7919698008) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 15704342533) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738222010401) (lf 53332555816989)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 12986944727638820388896)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772796967) (lf 105565599039546) (lf 31339772796967) (lf 31339772796967)) (lf 15906480331) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3342701) (lf 12819095703) (lf 12819095703)) (node (lf 33539064504365) (lf 139654083887216) (lf 33539064504365) (lf 33539064504365)) (lf 12544200349672429617172) (lf 140203907735727))) (node (node (node (lf 581639) (lf 1711436586065690716) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 12214255623) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728441) (lf 123709890977949)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 10201235480) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 126456722931776) (lf 104465886920854) (lf 104465886920854)) (lf 6375989319) (lf 109412288176133265261609002)) (node (node (lf 123708011454623) (lf 3449251) (lf 123708011454623) (lf 123708011454623)) (lf 105565801365660) (lf 122060287959238) (lf 62129856913489))) (node (node (node (lf 9887797121271134814212) (lf 140203773386943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 15435874311) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3227941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 119858042454056) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 57731273482311)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 15033172052) (lf 4362543145) (lf 4362543145)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 3422904355) (lf 3539327) (lf 3422904355) (lf 3422904355)) (lf 69823216705567) (lf 5973385241) (lf 141303419347153))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 12214255633) (lf 3288703019) (lf 3288703019)) (lf 13758963909) (lf 140202699579599)) (node (node (lf 1253401) (lf 3326257) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 15704342580) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550665754) (lf 131956025983066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8855446076609906966672) (lf 69826572574799)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 51133398278171) (lf 1007667)))) (node (node (node (node (lf 873787397950718084) (lf 6980042808) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 1015813) (lf 57727112241189) (lf 57727112241189)) (lf 11806208975238779568160) (lf 68725718605901)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 141302345490593)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832738501) (lf 16175145129)) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 52232775720983) (lf 140203773485263))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 101716705222821) (lf 12885426183) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695649) (lf 53332690034775)) (node (node (lf 46732801155093) (lf 3522841) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 126454038577176) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825655861) (lf 139650862661696) (lf 3825655861) (lf 3825655861)) (lf 14027448519) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 3391869) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244535) (lf 122060220711062) (lf 13577312605488510992464))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 16107044871) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 131952670539816) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 57731273252903)) (node (node (lf 12684861595) (lf 3178841) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 1015892) (lf 106115288719529) (lf 106115288719529)) (lf 101553901283135817486237712) (lf 16175177963)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 96114251527134608856825886) (lf 103971162662587912732344344) (lf 9445818464107210014928))) (node (node (node (lf 1695889) (lf 3293443) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 9371954918371161194654)) (node (node (lf 31338296188951) (lf 3424565) (lf 31338296188951) (lf 31338296188951)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 5704933395) (lf 69826438324271)) (node (node (lf 96218610196643) (lf 13422362629) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 104576584825607806998102042) (lf 13651140118577370775602))))) (node (node (node (node (node (lf 548883) (lf 8523800679) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 14362386518) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 1187924) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 53332690018385)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 119858981978166) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 7584161833)) (node (node (lf 10805829787) (lf 3178857) (lf 10805829787) (lf 10805829787)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (lf 48933972369429) (lf 140203907735787))) (node (node (node (lf 1122437) (lf 8523833451) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 1187847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744829) (lf 68725987057741)) (node (node (lf 5570256915) (lf 3178773) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 17046839422) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 141302345474209)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 12483264570) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 53330676293657) (lf 3359091) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 103367511405016791359471638) (lf 9372026984762366017710))) (node (node (node (lf 7379454313395251101828) (lf 14093884496544902398014) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 1106004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 69825498701903)) (node (node (lf 83572884127876) (lf 3522847) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737416622121) (lf 11274715176) (lf 35737416622121) (lf 35737416622121)) (lf 8560226109437932765320) (lf 1941701)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 126457259802696) (lf 35737953542185) (lf 35737953542185)) (lf 16040714443) (lf 130857723322538)) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 48934106603545) (lf 141303419363565))) (node (node (node (lf 1679533) (lf 141304358772929) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 140202833862863)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 12885426228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 108203214782563847118569510)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (node (lf 105565532897432) (lf 128657222615126) (lf 105565532897432) (lf 105565532897432)) (lf 132506252353743) (lf 16175177933)) (node (node (lf 10773096719422698307588) (lf 10201636888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691372719) (lf 123159866687688) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597573) (lf 7986798647) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 15033475168) (lf 127005875364007) (lf 127005875364007)) (lf 35738356228145) (lf 1810525)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 14630920282) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 12986944728738600517664)) (node (node (lf 119307280490633) (lf 3359035) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 131953610063926) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 16175145191)) (node (node (lf 10671579287) (lf 3441003) (lf 10671579287) (lf 10671579287)) (node (lf 1548349) (lf 15704490090) (lf 1548349) (lf 1548349)) (lf 12544200349672429731860) (lf 132507192058063))) (node (node (node (lf 73735) (lf 8255266875) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 11275395112) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 102264782405656) (lf 11879702699) (lf 11879702699)) (lf 57729259970569) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168982) (lf 117660629778496) (lf 104465954168982) (lf 104465954168982)) (lf 5302214727) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 3506547) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187757) (lf 122610110881943) (lf 9372022478413690945710))) (node (node (node (lf 368669) (lf 141304358887647) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 14630838362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 47832447000599) (lf 3326241) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494649641645491191824) (lf 109962437656616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1663051) (lf 129757942939812)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 3825639465) (lf 139651399532616) (lf 3825639465) (lf 3825639465)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 34638576148511) (lf 6510288981) (lf 141303419363537))) (node (node (node (lf 647185) (lf 141304291655872) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 14630469684) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 130857454854310)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 33539064487979) (lf 123159932829786) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 774711505958748292) (lf 1089588) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117023) (lf 1794139) (lf 974899)))) (node (node (node (node (lf 1335443) (lf 7919697976) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 15704563818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738221944865) (lf 51133398294605)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772796951) (lf 109963645616186) (lf 31339772796951) (lf 31339772796951)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3162479) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504349) (lf 17046683772) (lf 33539064504349) (lf 33539064504349)) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 1122439) (lf 1711436586065690684) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 12214919222) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 121510666272924)) (node (node (lf 46730922074131) (lf 3293463) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 128655746220096) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 109411845445267746617638954)) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 103916332482716) (lf 122060287959190) (lf 62129856913457))) (node (node (node (lf 1286289) (lf 140754603065566) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 15436144742) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 105784551419033653416149022)) (node (node (lf 84023517438318590189256710) (lf 3309861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 123156577386536) (lf 106114751783081) (lf 106114751783081)) (lf 50033081278531) (lf 57731273482279)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 4362543129) (lf 15435874388) (lf 4362543129) (lf 4362543129)) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 6644129827) (lf 57349) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 6510288969) (lf 141303419347121))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 12215001142) (lf 3020251173) (lf 3020251173)) (lf 918844288368394372) (lf 140202699579551)) (node (node (lf 18143619768341) (lf 3309875) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 16107044916) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550600218) (lf 14630748250) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5839167571) (lf 69826572574767)) (node (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 104576584825608357357961290) (lf 811091)))) (node (node (node (node (lf 1089541) (lf 8523849851) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 1089660) (lf 31339370061863) (lf 31339370061863)) (lf 11806208975238779502624) (lf 68725718605853)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 8486430125394151096454) (lf 141302345474265)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906480325) (lf 15638012073)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 48934106488855) (lf 140203773485231))) (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 12886007872) (lf 101716168319113) (lf 101716168319113)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 128653061865496) (lf 16040452263) (lf 16040452263)) (lf 114912455598217) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543159) (lf 13422461000) (lf 4362543159) (lf 4362543159)) (lf 14966989007) (lf 131407546245291)) (node (node (lf 7084274890716363292816) (lf 3416479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244527) (lf 1777753) (lf 13577312605488510992432))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 11275305000) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 61029808365607)) (node (node (lf 14832345243) (lf 3227993) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 17046683732) (lf 106115288719513) (lf 106115288719513)) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 93469629776035) (lf 1187845) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405495) (lf 123709622509769) (lf 9445818464107210014896))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 12886089792) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 48930482233367) (lf 3506485) (lf 48930482233367) (lf 48930482233367)) (node (lf 33538930286643) (lf 105565330604086) (lf 33538930286643) (lf 33538930286643)) (lf 6241755211) (lf 7047274569)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (lf 6107619411) (lf 69826438291535)) (node (node (lf 100616656707747) (lf 13422862408) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 122610379350219) (lf 1040503))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f862bb880317c134362658a829a171db43f04d098aee1632683c771108534162bb858e99bf025c0498337068a337a681c20d0de9340610686f299ff13d43064cfd93aa249e20e88899112249a67dc7790dc133e6321884299ef1de43714cf5877a0c7a481c903139622e243bc9b910ed33ce24984c697b32f6403b4cf185d60c7a677c73b0e6a140426e4ced904e1de41e38bfa99d7025c04a834b067a333453f4c3d817a30f2674c3910839339e400881a99cb0d2c176839106112236446805499c7025c04a8337067a11041ef8a7699c31c3c54b4cdf849a081c53b4cdd903a205466dc34b067a0d3c3ff880114fe29dc5378aa7152e33661f58cd7840e32ea66ac57719a702f42c74cd186a2206243ac465098d21ce43a8872999f11fc2d14ccd999629da663c337071e112c53f48858b7e026404b8093110a1bdc382870b0dfe2a7c5378a970fce1f943c686c9154e093c19b8c66910b2a6c4108cc70b7e29cc41a89c1110a253440a87ed1006163c54580bd0bc229aa665c3eb0891331e54d8099012e1d3c3a88a9f198e1f9a664c3a31071331e2df870f0e3a2a5c5398a6f10020d3c40d4cc5817a0c2a4cdc0770f0622844b7899a927b094c12b85f90bee048409284db09aa2f421dac9b712790ece1da80630765330e40f88391376222c4e48bc698f315b463c4cc186ba32fe103824c997b1e4410586ee99770d741964c998936326265cc51d08ed32de24c8cb50dda16f43c8878f01d6022a65ac01b09321bb43798791042132ce3c887e4996306240ca8446995f1254231485f87da1e5442f4cad8f2615943f24cab86c606f408d4ca98bca1aca653c4910dd932963ff884297ff1e445ff4ca386963102650c5c5187d327e24785b8993b07fc1984c9b840e0cc264cc78f0dd9325e24985b8992b0f446374c9383e21bba648c835191f304c4dd4c8d90160f1c4234c8b981a168a4abc9b512ad2f7e5ef85a29913272c4a9491b80ee0f6c44f8999123522be45789b71191316e2958c5a9907124c2654971804a008464148a392e2220603b88811145321e1cc83749297252c4df8974990b117424f4c838c461652640c8070efe210a63fc13d071931f63b3806891c7222447148e1936a238263dcbb7107131e63b387e6976f2edc47e4c77976e253263ac3df065d31ce10386ee98e30fd41c34c6f8c8620244234c6d8cea31ae3d0885698d3124c3764c678ffe2062632c84318c7304c4b94c61857a022a443c94f1072221c4e24c5f8c9e1dec4264c5d91f6248a62dc52d108523ee4df88fa98b3177c2db4c578cb216da45dc97b11753156331885a98a7124c2dd4c518ef21ba2627cbfb0db6205a626c8ef117f26dc45f4c4b900a2062624c8470a722112460c9b91181311e1978435070d14de2d18537108531163ba884298870b8c2244c419006206261fc025004230f62bb859098770e4c41c4c398cd613bc3064c3786ba0cca61ac78d10b130ce4df89bc9863220c4de8838985f2f3c47c4c2d8c82211a615c63b0b6d30a62b786b2984f19bc2de4c2587220dca611c4f10c1930864448900983f0b8c1264c1d910e253a60dc30d1833253c60bc97b11fd30564df894a9827272c4e44c118cda16f2607c613107123764d988dc921f222c4874c0d92ae26d44e74c0b89261bca49cc9b31271302638886f291d726644754c0785da0e641844c0585d627244e7888b110a23e449089070616107407b831e97ef152c5fb4c038f46152c0454c0184d61d325ffc78f01152ff63c2874c97f71ffc4224bf99376262e4e5898a97ef0b040454bdb97b62df44108b8097eb0fe41fb808a930326944c04bbb977600225edcbdb17012fce096838697cb0fe45eec67710c12f6e5ed8bdd04d209ac1318a9314a6283c40f882317062dbc27884ef09d20074045806917ca04f41fc816b070d2fc61c381990c112f965ed8bdd04d209ac5498a53141e207c4118b8316de13c45f2801d17db04f43044be3819e0c7a5f0c5a50b1e2f7e5ef895297b72f8c5f08bdd04d2098c5498a53141e2e044118b6f027604d45f28bdb00d21814290874497c32fb43068be097df16fc2da8b9897db2f741348be11526294c5f18be58ce619c40454bdf911625225eeca5315262f7c5c18be517b61d345ee8b8110462dbc277808b17d70fdc1c64be597be2e0c5ee83f907192f765498a53141e2f940ae8be102762f745f3c7470e9a0a5428a806897cb2a4c5298be102760e145f2874d09de2e04045881f17cd2f765c0881f17b92fa615e81de97cf0fdc5c14be583222a4c52982c101161e745f1cbdf17052f865b7882317012f7e40f8b8097bb2e0c5edc79f0f3a022a5ecc89b17af015443cc879111d2f563b786e290e721cc0044bd389e21d2a5e8c00900aa21cc4db888c979f272c4814bcd89de2f2e338860497931be440a4bc790160f444224bc5874620da5e1c4930b692f0640686e0977f12245dec4eb08c52eee03b88771372226a5dcc89b00ed2ede44289c0976b117c3a24bb3900a205440c86f9067e2ce25d8c36102352ebe07185b8975b1be440088169757081c3794ba9973220625d3caf30df22bda5d2c34b15fd2e8e5ab86f916b52e865d08b630bae2d025d0c5c90b962d125cfcb9b15fe2e761a58ae297370cf419f8ae697332e645a885c916a92e662e785c516c5) (q (ReplayFast.packedGroup 6 0x20d2704c2eb049e09340f081f1061230bc1904e07808213326ebc0ab1bad35be2208d6f031203ca702c79710c1380e6b68b0315d6380619e8dff900a205a6fec44308920ec40c681c09bf71db43764df98e32124c2f18041049a132c10285b90b6a038429f808a9bb71c7c2f18041036e376c2664df788ea1b3a6fac74f0d9d37ce2f180410232046c059843f061a07841274df19bba0e1a6f7c779108537b613583849bd70e1c6ee84409bd307841844de7867a205a6f1c38f0872378a6f2c2c503e209326f1c30903c2091a6b8c189087635c26f0c66d10c1377e2b781bb1b8d37760c381590381376e23a80689bb301040de85e5023537565a885bf1732173455a8041195535b61ae832d03fe080c63a8a47150e280c6b685bf1baa2d445cc85cb0b9a2cfc55a80db008236640de801d023a022c2448563099608dc2208dd7876203226eac5bf148e2a1c50180e301d603a455a808b003a176424a8b550cc216d26e9c85910b615340cb808a9ba315fc5a94dcf99a22ad26e6c8690ade1f926e5c471098d35b61ae832d040e2d5c40081ff040631d45238a87140635b437b8ba30dfe2cfc5758cd1156a036c0208d99003a022c2448dc988e215942634dc798fa1f9a6e2c48908e213226e1c7bf1b8320dc6dfcc33133d36f61c6838502ba2f9a6ddc33d15d531f63b48c7c9b730d2c19e8b2d07be2c0a49ac9b7126936de103832c9b6b0bcc1e883749b67200c4028b049b632e2c4048b649b5f083419a440389221bca200c403010a10026d6c6ff1029053e4e089770c5220e40a7868e9b570f646d4c655108d369e2a587e09b4b0fcc5fb4da3857609ba6d0c7e91031367e21a8427065936762ac876f0df61d443de4d9b8b8234226ccc3e91b2f037c1974d9596460e4c59b4d938a3615c26c8c2f31b1f0ef418e49a993521ff2630c03b18c136363ca83f710b1362e16c87950fc936261fe885a9b0f0bb41758afc97eb022c5fa867710b522664db88989b0b117c27a4d178ffa345c2d14d8390c2215c1f28870932f26dc4cb4d7f88f235fa45ac07701aa227c4cc88b49b030bb41844d7f819a169a6b5c3f5066934664068d6a99f30bac5f14ccd903e33e2627c81f10691f1616487c4929b26d44a64be1999a2742442c2eb19920ce46bf405b9516015c02d8885154e1ffc6278d19102a18e437b8885154e1ffc34b8099012e02540498a8717c21acc2ef85e1150629ac37f870b11162a5c5378cc114fd2f865438885154e1ffc5f08a9f0d2e1a7c43485b714fe038c4458a6a9a331a5c2df85b701c629ac2ea8a86989f221455387ff0d2e026404a805700b6313c68c88190b7e1acc31c4d19989e29dc34b8099012a015c02d83450c7229ac2f086b2989f29dc34b805700b636046278a870c721a7c2da84931506174c6254c4f94ee22145538be1153e015c02d8c4f078e34626c0cbe1153e015c02d833f1a3318e44348a7e989f313c066869700ae016c2db869f0c71313e54b8a77110a2a9c551881f0ffe183c6c08a7f067e313c40f8d189b032f8454f805700b621a431c4c4f938226ec4da89cb120e272462783229aff270468f831e921724a44854ccd93021b82442caa3199a2f8454f8697013202543078863150e1acc42b85df0f0e22145414cff803202bc67f4d7d94d6038c53b4d7b904e21126bcc35d08952f865f085bf00ae016c31c85df0bc22a0c5358a730e0a0d4440e4d778032126407685bc9ae71e5c42b4d6d900220525f0cd731ada2a5c5398be1175935b66b986970b6e038c53585b51ada124c54185db103a2f845394d739ada35cc53b4d7586c611026b9c805102e0cf45394d7181da35be05783869adb1c146948a829ad7168c370898112b135a668e88429acf176c40e4d2b87760f0c6954d298132024c37b86f91a52132a4d1c9a51345359608e8a6a9ac71c1460bc5d31029253e4a78c17061535861e188449abf1c6c3f3489d913a01da4a9c95314fd357602b805b0c6d356e385881c9ab30eec2204d5798c61a3a66fc35919be29ba6aac6ff152d25e64bd89789aa720843a888349aa3006409e8cfe97f32fe439a4d4f904a0e6441c4c3b904a30ea6a6c3f510b1352e3c68787152e1adc54d4d4998420c226a3c7bd133b27244e5899c9a8b323c41c4d43991e210a6a0c68f107234fe61989749a7b1dbc69dc6b70dc134e62eb8d378e0a205269ac5590bae1a32699c2eb061134c62ec8d109a5f11942624d2d8b9e2052695c38714f5341e4138d069a53124c54b4d278b9e2f22692c0bd0619348e18e8d21939e347e4da89069a3b273c4bfc9b512fd346e071835f023534562ea881a97c30254049833706a229ac4dec0e30235222e2ea8d108d2f1a5c02d80570c72196431b4697950e01f403c8a8b1a2a19fc34b8be1111629fc2e28d131881220e44189bd1a3333245394d1580b6015c68a86389a2f25544df89a89a270254049833706ae046c535488b950e2a2c5f0863b0c1e222c6898a6a9a2b197431b4d139516171440188191a1b0d445394ccd80b6015c31c4953812e025419b83451999222e2e288030aee026404a8093023604541b18337016629bc68289491116254c2d1881b08f21bdc3858d0c9a230d5c40c4bdf97be34125f0c0cd150e2a2c31d860f012a024c53988030b8a2f8405980bd14d60474687c3371031) (ReplayFast.packedGroup 6 0x203c21c88f11c061bdc5438a031746219443487c716be2d745aa8dbb103e373c1c783b1075e2bac03482eb08ea1b3c0f08309120224a44e389d51072312c34288429b9f380c5d188691ada2c0c5ab880f1b762ea421c87cf05c635b45818dbb16aa380c37b8a87140639842208deb0082376c25fc1ed049d10e670186f71ada2c0c5438a03087212fc59f89c916ae21645af880b0e0a2d6c17187df1b761f9463e83b1088e06ec5d48c991b25272637f8e02897f10e470186f71ada2c0c50184bf15d6373c1718433139221645af880b067a31a45a88ba91bae2ad46f4c5cd1031373e25f8aeb1ada2c0c1d78a8714060ec403484391c061bdc5238e21139221645af880b067a31a45d484750dde1bb4102820109221234045801d036a04dc224838d045a09bc3b186ce897f380c37b8a47150e280c25f82e31c76272225fc4391c061bdc6b68b03148e2a1c50188051c76110c19b84470dee2e8c6e687df1bd22d5221cce03097e0b8c5ad8e55097e380c6e78a03148e1bdc21c8e589b9f12fc17189c99746380a1dac3b509b912fe7018d6d1606201425f8b3f11371c145ad886916aa175c73244bf9ada2c0c40288f11c061bdc5438a031b9e12fc1d8843508760ebc5758dbb00d2397444d89c897cf26d447e489b90d215ac3f0851f103216fc44d8b98939339745af8b5d103e0bac1c788050dee291c5438a0316b621ac2b4847517ce2d643a88837138226ec4da89cb11fa27241848819108607842df863b0d9e14843564be788ea15a41c78be704d21d8c1c087450d9e1bbc3768543045e022c70484cd019a1a640cd4e5d8dee2a1c5018ba30ad631f43f044bf897e380c5018a470dee39665438e3b8dde081472c44bf9ada2c0c4028e03174621a45aa8e631ada2c0c7018aeb067a11045aa8ba3100a1bdc5438a031bd21f842b584be9bd32a1c5018c7d036e397a4c6c9bf131912fe22087e1097e07b472e8068897f093c25f86ce9b9f21946e78b5a91e3380c37b8a47150e280c3b688f11bd20b8c16e8b5b17461c1442c8b3f16be1dc45ac8e3b076201a423a87630d9e08ac3774e3b85ae38ea71cc159088937a6478876d1c061bdc5438a031c720ec41d780691c422d6c6f48e558e0a2cfa6f4ce0311e21db437b8e3907622a1c50183af00d238845ad87b315d62d746b68b0305d60e3c19e847510b22d7c40f8771106e2d644e08763136a1b3c47e8de89c7323c43b68e030dee2a1c50184471c722cfc37f870516ae2d6c71087df0fca31f40dd85711c8714f43764e399c061bdc3b688f108860d8c5438e391be237345ad4e399c0623c4221876d06c621645af8ab5066e1bdc5438df11c722d446b7c5cd188123c670186f71ada2c0c5438a031ade2d6c171886510d22d7c5aa880b11e20ec41d78dbb00d2390c59f85d71031390e3b68a87140615ac3f08e4f0a3e2d6440c87790b7e2e645ab889b8926130a447c81f1c8e1dec03b889b1372223c72a8e4291e335bc5ad88f110d22d542eb886516be35b4581880b1ccb2bac19e88189cab1d543a9805491e32cfc6b78b5b10d22d544328b5f05c61db470186f71ada2c0c5238a87140623c45ac877916ae399472a87e11cce38341028e4b0709399e12680411bd539561718e549ccb202c731c3371cc30d8c72fcab50bb2206272ace59040a1bc425b824c91e31db470186f7148e2a1c50188f11caa2d5a72ec1b71bd539561c282691cb123c66b78b5b10ca2d7c1718e030dee23c26b7c76d1c061bdc5238a87140635bc16b84391caa2d7c3b9877116ae2d643828e3b167d396e23884629cb31bbc3768e0d1c6d38ee1c2826b0dda38de248848d1c6d35be70187b30eda1bdc6b68b03150e280c6b7838f07620ebc5758b5d00d20bac6e78b5f0ee2207c5ac8837138226d447e87051b760c2459f81e10ec637da6e7c7b11c061bdc6b68b0310ce2e8c3828dbb167e1bb42498b51173231026b7c76d1c061bdc6b68b031caa2d7c4058e3b1c722d446b78363156a2bac2e68cd09adf380c3b68e5516be38ec3828b3f0dee38e46b68b031016291c2208d6f037a2bac6ea8dce9c77395471d4e578116061c1c34e558f62380c37b8a47150e2e8c3828b3f10c21bbc37682050922022c729c193070d39462bf8b509c9f1d7c3b080689133226403b4e4d89c61d12725c28b04dd34ee23f8d3a9c931e1c42c4e478c5239161d588389c8720dc41a83ab0752189c02a42ab855a0aac18e4e4187b238fe3248846817702ec1d5830a9c7b05541854e3b8f6221aa71bce37011538e65238a8714061db43b98b570dda1bbc24d8499040a0804045801d0cca06d409b80e7033538de7168386912b01544b788949c6b172c40a4e338c9638c62bf85a29c5f05a43564e2d826e0072715c4410d3a1aa40de8d710b6d38a64108e278ea220da712c5ed0b6d388e3098b529c431f7c28d87e49c3f30cc4aa4dc19b821ef270ecd07191e354a70dc1bb088d386640f88369c2f1d743ef487790ee00226f8cdf1088d23c63b68a47150e280c3bc8b590eba1d1c13187e104d215ac2b2806917e6022a43cc05510f223c2498c9b3126138566348b569bb309a41c24945871e0e12497c945137224ba6ebc0411bb217940de811d1bae1112709c0ad02b60322708c0410225383e0ce84409c1b07741c2499d933a1efa705c8230c26))) (q (ReplayFast.packedGroup 6 0x2f1a165c08f0595079e01181e681ab00c406a41fb806607ea0fcc03303f1121601a8484890f00d4243446d804a11b22adc0910ab51576048855c818300840604d93903e2f126c2c81f17f5264604b89909ae302646c94c85807a321265cc02d1971128e01e84a2893b00f424e44a1807a128224fc03d093d011e01b80468ae302642b84575813215d22b9c0990ae5031e01480c6819300a406442e7812e0b9a172c09705c906fe04a81be838b02540e24043806e010a022c03700892fde01e8bf681db00e407640ef807203ba10ac03b0429084601d821081e700e40794477805a11da065c02901950ba604b82e8838702540e142178076085a109c03b042507be01581ee9adb02546ee4cb18052384a5ffc5111b09264614282e8920f069c1a4841c8e7f05ac31c842980ce0ee2201c041023503c60788a47150e0f841f1808b080610a439f82e317fe1c5c72187e48e7f1cfc5ad48fd89361bd239fc42901e20f7c58183e516be202c5238a8707c20f8c04583bb11fa1c4c6dd8aeb102e0bac382873f09222cfa47ec8fd01e1240635886ab037a17aa47ec42907be2c0c5238a8707c20f8c04587131b7623f2214c991080603c41ef8b0307ca2d7c4058a47150e0f841f1808b077632c45aa85671ae235b41b18429156a2bac1758db91202241c18f8819019e16fc5a886610d6536e6171876d0e3a1f926b6cd71148e2a1c07883e107c6022c17183df16060f945af880b1ada36e440b4901936a273c48088449b732a1c50186f718fa26926b8c0f11b722baa6b6c3b10376112a658c0f107be2c0c1f28b5f1016398c6584d4989de1d12658c99105c6100c07883df16060f945af880b148e2a1c1f083e30116280c6dd871d103226942ec8c7d156a0ec45fac1b7089527262a6853f0fc926963ef85410fcd26465ab8b5b01e20f7c478cb031b762eb2201c0f108060f945af8a47150e0f841f1808b07be2c0c1dd87131b762bac17588fd11e21cfa47ecdfb11e3124424d8b3f16a2226e2e58c408e7f202c37686f30f3207c45ac831d1a4235ea215c4ef0f321d12201c0f108560f7c58183e516be202c5238a8707c20f8c04583bb16ae36ec575873f0e3a100c59f86ff102d100e5ae881f10d22d54175880b0aca100c4e789b511fa241c18f8819019a2e642ec8df315691cfe4058ba3102d10e602084ca88072fec63788470eda1de45a8863b0c822d642478b5309de153a078ce0301e22cfc20182e30e0a2d6a201c0f1167e35b458188051b76100c1b18ab5086f176c40c4403887203c459f89c916ae380c3828b5b1ada2c0c6dd8a87148e2ffc4028403089206d40c68189036238945d4440381e22cfc7018d6d1606201444d41c198c61a4a078c40301e210dc16b82e315d62d746b68b0305d60ebc5438a03076201a41c78dc7087223c470186f708ea1cfc402833d16be07042a584930f562ea43b185690d9e35c40f08d48838311d437982350456070221fc9a5132103c66e38403075e2a1c50183b100d22bac70186f71ada11d40788363156a2c0c19e8805087e124c6f48b50887f11d4379822d04720706367851b098d03c621f84490382100c5758d6d16060cf41d78a8714060ec4034843f1b8e380c37b8dd7036a15a407884930bbe130a0e0c43f0892371c2018aeb1ada2c0c19e88050762291c5438ba9092637e40e08dfd031216f239fcaeb1ada2c0c19e8805087e371c21c8a47150e1e843d18dd317ea3752201ca87148e380c37b84391b8e10fc39f8cb105c60b7416b840299630b5c3d0808b1ca6216a480c81f16b91cfe5438a470872371c21f84470e7e35b45818901066e32c47158dda8e7f1e8c39f4cb1948e2a1c5ff8cb1031a377c6f1c4930b79376e21f8a871bb524065438a470872371c21f844508860b5c39f8e030dee0b8c16e8403948e2a1c50184028e7f1e84045818d10b510fe6e384391c061bdc6b68b03150e280c21f83b1075e2bac03488051b7611d4480873f0f9e1f1c3678ba909261bcc11784c6920310fc1d88a8714060ebc0348e0311e210e46e3838f086a2d746b68b03100a10ec6dd847515d60bac37b88670ad22d7c6b889291202378c37584c31bd716fc40c4d71903e20144e389d51072312c421860f0b7e18ec356473f96b60bac5ae8435071e21ac3cb884f16b220843a88837138226d447e8de318961bac5f7443f9ada2c0c402843f10d22d547318a87148e371c21c8bff05c611040d88dea81e32c0c52380f0887f371c70184390dee291c5438a03087e219c7158d7105ae0b74201ce09070e0e1439f87ab04de0804201473f8e7e1e6413586cf011611c47164e2b86c635b45818e031b76371c21c86f7148e37c41c383851c561eac04385630922100c11c84cb0bbe03c60788dde9c57371c21c8d6d1606291c5438a030f3209ac0458e370326063c2de8dde9be30aec1c24d719ada2c0c6dd8a47088206f46b88e2b1bbf20146eacdd5103110fe4358a03150e291c21c8dc71be2377c21f82d716aa35b45818dbb100a1e8404583871c26063c7088e5e9c1307a41158e370de537c65aa8d6d160636ec4028e609bbf110443587a10f46395a6e7c0410239371e70186f7150e280c6e78ddf07620ebc0348ba305c615ac6e34ddf9b9e380c37b8a8714062e8c17184471bbe376e22183631be1373e6b68b0316ae) (q (ReplayFast.packedGroup 6 0x3202779c3c307a60f441ea83bb06da3bcc56b8a6d145a2b2456686230b9e353c4dd89c5182625e440c8cd1066e2aa477686431deb3a3c5694ef387a23bbc584834f1032371c5d485d51de3174c3808abb168a3b4c5bd4eef869e3aaa776c68f10861a340ce852d088a112444c828f11920edc0a281a89d97191c7654eeb95ee1dcc5794ee995ea1dc457b4ee78e2a31a2772c35f065e03340718aed1dc7190c7614ee18ef22df276fc71b0fbd3b760ee826c9ccb0f547324edb920a273418f8847019a30aa62ec39118b93b662bb8b6c9daf2cf41de8b129dab253c6824ed381c6325a768cecf041a16f43358eb8992f178c64b4ecf841a126c75c4ecd823e1822234c57b08d21632731c31f0556398c06b4ecb98b61a32764c77316693b1e2bd86bd1141317605e890718ba0c2a762c2610e8d3b0e2bb85a483430e440d0841c9d830bb41cb8ebf817e0c2a75ec82b172d3aee0c684469d730054008803a9d6f2be4756cead17013ad63c286ec9d6711942c84eb188ba16f2757c34f1d1b0bb47464ead95be0d3c5ae8eab8b9e206260dc0bd1836334a754c57b0afa21ca753c0e3022d334e2e88cd29d4b161443d4ea386aa205a750ca9514aa2f6274fc0e30b6d3a7635e858312b53a6e0d486948aab15543464e9999ca3a5e111841a9d2b0d3c40c4e938592106a748c35f1d1f038c1974e8d872a3a2e0f283089d130084011830c9cdb17042bb89cf13a625344ab8e6d11413a1e60688429d0b18442c74e8391122752740c47f1a3139fe1648347083539f61e8831e9cf71adc3bc895b1cf327344214e778eda1f7273ac3d507a62f62739c0cd065d39c60928bd09cdf02440468692951f2a3c00a80110026247a736c9790b46129c3464e6788da002449944a788b214a42c7858d0172129c2818e669cd70bb44ad493d9252262c49e87349cd320ac4188b789ccf11b4496893510e61aec2434e6587a622d2731c8b3113922be0b98121024a06a445780d49cc306a472fc87f1199397601a852f090e002449d4e5995de18f45764e5796aa2d4c31e8b509cab2d9c3cb8b649c8323240d44e3b8afe169271bce3706aa0d2c5634e37959a0d3c5734e2d9c5a0d0c1a78ae29c5b2b1c19e8ac89c5720ac4148b1c9c4b38947158b6f0c962d8a715c6410c862d82712cb8316da18f45bc4e1385e60c72704c6750cee0052701c53f0a92132a6fec3bd0726106a260c26b1b7912f625e84c10fc137ee6fd8ac906b22ab26fdc34506862aa26fccad70bae2b3a6f9c2bb057e077a6f4c20b0de9377e1358e4f0e8d377672787449bb71c543764dd7904a20845914dad8a9215142314d27807a00e42dc4cf78a92128a628c82310422dca533c6b7100e33da531c3c307a22bfa52fc67d161e341c5864a5b97222e545c58a578ede1cca33ec80b07a2211a33cc67d010e19e2529c825103e2ca2527ca4f0bae176c55d4a4f968a17645594a4b8126011a51dca3b16c6173455d4a4781d20cba521c823104a2c7251fc2850e8d28ee2e485d9156d28de4d585c9136928ce48f8613135528be57885c915d928ae01e803b0de9276e0ed89da943f13c42314a0b8e8a0a2c3a64353834e0d4c21149db850e07ba4e5c8011b5926fe37c881c9373200469349b7900e314200eca1b003926d650389b49367280c4d949b193f626c24d7c9f3135d26b650f89ac9357283c4d549a9944626a24d3ca17134d26664ff8998931327bc4c4497b93ce25ea4b7ca1312dd25a64f5896892cb27dc4b2491f9416247a045c9e3011500de013803693230abc4c84047804e011a021c0270085011601380448117276c0454015802a022a009c01301150046008808a803b297c00e49b5949600724d9ca47003926c651f801c935f28dc00e49ad94c600724d5ca53003926a6533801c934f296c00e4999948600724c4ca33003925ee515801c92df295c00e4969945e00724b2ca3b0039247e527801c8103020400e407f80fe007201ec03d003900ee01d801c806f00dc00e40838106007201cc0390039015648f80548013247c00448f5923e23d2467c91f119d01de4b7807690fb25bc43e493f92de24fa45bc96f116d224e4cc889290ff266443f487b936621ea4b1c9b31311257e4d9895e91ab26cc46a48b3936622ca455c9b31155239e4dc88e691a726e446948a9937222a248cc9b7123123964db88e491b326dc46c48a1936a228222dc9b508b5256e4df89a8925726fc4b24911937e244244fc9cb113d24a64e58962830b24a40c249159252245245ec929117902a64bd80a891ef25ec4b448c792f6256a3fec9b10ff922964d787fc914326ac3fe489f934e1ff244bc9ad0ff9116e495845a85fb23dc17e4185918e0612054c8a5015101de45080769127227c03b4055912e0152448c89100a921fe4498054801321fc004487d90fa002243dc87b001124f6417893c980b0cec6024dad8b9636b265bc015196d32d600a8cb49bab1ffc40a4d1586a234526bbc0151aed374e4058e409b57202c6d54ccd9012333264ac82b1929311e1fa8c4698a31adc6284dc78ffe205a6d2c03d1b4936661af8d9890bf219442f4ceb866e33aa6ddc33d1895328e2e48ca29b730cfc6254c03807a300a06bc03101ad0b3e04782ce859b023c16642d1811e0b420d4c08d035106ae04681aa818700840614bc79056) (ReplayFast.packedGroup 6 0x18b43158e749ebb26ec49485f69eb724544e34ea786be3a9a7accc1d1149228e2bb8ad08caf228c32b4f5788c2150c24e4f379e6e2b7a7aac6650cc23ae27a9c0950132016c3584f5190560f4c7a7c77710893d3655a8f4b837a0d7c22246979e96025404c86970d693a8e0de85e11a353a661a7882b16720f0c7518847139e27545f38e98815315e417680b9024a02a27a5c09501321aca7a4c0350062169a7a3c6b712b53d1602a89469e8717f42fb81250242185c5e84efb85da0e5c77d4f418b96029279fce83108d3cf62e28b5a9d33222474c4f3b817a164279cc5df17853a6674c8b389e6f2e4c798c34f1ddf1c1c40b4e158c520e7441c439b873629ce3ac88368fa33cc47778afb15e23854437886b0fa218ec3218aed15e23cd45398e2d1cbf3aac57547d18fa220ac5638847139a274c61989791e6a1c2c574840b14e227b45788ac70e022bcc79b87910f1e3c64575816f0c46173c7558839106a0d641cd839d1cbd3cde563870115e61bdc6348a2f103238b41ac8aab0dde376c10784911b323c623e8caf107a22b8c3e8863b0c862bb45398f349a030a0441b4a7394e62b1c37b870b0e022ba45798493196e34042de80e913111f465788ac70fa2175c38588148fa32ba43e88f35902a383e5788d0f8b9e2baa3e8c3bb10562bc4687876d0fa2210c4e689d315d630cc4bc86230b9e3aac41c868f066e0e3c7074d0f87a22b8c563870115e61bdc1dd89ef18d21bbc6ed8a2f041a083c246849114563c640728d0f065d3cce3118aea9e633bbc57c40d581aa1692776c3e91dd93c1e2f18e9e9ddf19247774d3f9a7e1a425ddcf071a9d0efe1df83c117753cbe35e887a9e5b06940aa868e9e07026c06b48cd919a06aa0ebc1d71e053cae5f3830a998b0e6441588f91842304c4e388431a9e20dc3ba862b0c5a1d6473a4bb7976e353a5f0c34d19891dfe5db830a88fb1dfc23e8be119013bfe2c085a29df3353c69f868c98bb0d2462e4ef18232046c0b081c29d6f15dc2d1445988b2121a73fc3911cfd3ab61e188469c83150c27a4cb59e561812324c64915ae0d3c77f8b548c933854756886f08160e6441582ed196a0d3c1a88a6d145a2aa456886230b9e353c4e089bb138a2f9c4878c1312f239043208ad51d6e21141ba864906e53906415884707a60f541768ecb0d1e390478b8899061e234c46481a9009e051c77c8378996b3bc47558cb48c2b18547964e9987223a62796c1210bf13cae0c9860a9e5306a4466c89311993c9e74f8abc9e4b08241964e3d85da38f2791c71118d138f61cb8e3c9d6f0f4475b8ac89e4314345eb4f1f87a22c4262ec2ed18b93ade3218ad307760f0c7488acc9cc309443a34e1586da3adc5298e1515f639845754f1d873620dc13d83729e2f0f541e98bb89cbf1a3c34681a90a0e397a73ec2f31cf93bb61f38f189d37211c1e983d5107220d43468ecb0736141c5ec437786e60ddc17d81289cc33a6c19b8af10c4629c44f68ac71c6e38b41aa85cf06b22aac7308eed139e27344e9894d12ae30cc4bc8815107220d4380870b07360e745798ae91da62bb432185771e2d3bb65558af118de211c576863b01c616dc2f18ae90e1634b2772c50f0ae1398655585cf0c4629c4518836d07760f541e98e61137627146098979102a3bb4380870b0c862bcc5748ed315d939861e983d507762aac2e7862314e228c44f68839106a0e6c1ce8ee512ee273c7304ee58b9e255c7724f1b8726069c20e4f1994e6004400a801313113c5e6cd85a50d1e142c43f88cd02e606a274dceab15e1398676588991cc223242838e9a9c2b3854777cae11dde2d7a779c5c916d93bbe7778b829c2b3bcc1b68eb714a6385478b8ad714da28b456a86131e1e353c1dd83d507a60f0c4e089bb138a2b344a68c1312f22b4432083370af2334c2e78eec9e2f0d3c70a4e238c46388a70ace1515ae3bc67558ad09c2b3bcc75b8e151de22dbc1b68a5316aa18646a789bb18262ea440c8dc7108a174c37b87010eda2d146348b7a9de32dbc1e88b0905da0e645aa86191a9e27045f3830b175220646e380bd1de13856779836d1d6e294c70a4e419cde3b2c3478899029a3902787c6130c82353c64788469c2b3aac5a986130c82353c4dd8c131032371c42185d717321bdc380876d1c2a2cfa779cef31e1e2d7a051c179014604a2787cef31e1e2d5278ac8c102513c4e5f389129e2318bc43f896a9e1f3bcc65a8ad09e1b004c4b44f0b800a02740f3830e9e1317646684cb594062a1c1a788191b8e17642eb8b990dee1c043838ab5167e2d5c65a8b5a9e0f27144bc868e8aab189c2aa40a58b52168c05280d49cc32f5c7308bb89e0b0b843f34e618c8e3b2c62d86271cc21a4a781c72b04b53a366c08e8d1e03078c5e84ef39de62e0c7778ae09dfb05d43474ef39d6e0db45298ef31dfa2b5c1a78eff95ae2a4c5078dc710322ea437b87010e161c1c2ea8b7b168a2dfc55d8cb5992e32647698c6901c2037465a8791002600e277ec2ed0732188c6a789bb121e304c1ba8373108a211c324c2a70c913bee05f830e8c93191c32486231a9e27045f3894d0bde0bb41cc8eef14da28b444c8bb90b9e2344460857d0252013c05f830f1df3072c0f34ef7817204a22bec57d0172163a779c36d1d6e294c77945378ca614da645c6531916)))) (q (q (ReplayFast.packedGroup 6 0x3c006800b003a017c016806100561be47d18867141e26b43b58a330d9e354c4e089c312fe268c3718d9d1ef626627d1c05d00163e8c09f8fa787ca216a7d2c2eb13dd28ce007800d0016183c3028a329f47003c006800b0c1a247c2bc89b283430f040d04e3f90560f5471f4fa18a0614146844f9f9f3e10740a8814d1a093e7e0ab81531a093e762f185b69f370b5c1614f998f46022a7cbced313313e5610183e706653dee007800d00161c4438f8f7b12dd3e4e1eb82ab17f53e4613487469f1f0f1c18e4d61905635827c6c5d313fd3e2e40f8cc8986b0fac61a4f85804e00ac7c24f89936a13242498a129f0f06640c983889f0b0b8c1274f8380be009c015824b049e0ac41744f81903e1dcc6e14bc188fe1adc5e04be390222f8a7bfc11d023206240e14f7d92961a3a7bdc1f512d13de62a3860c9eef227c4dd4f75831e18227b9c18d0385333e4068cce97831dbc5e04f718eca1d8c0344f3b8aee171c79d4f6f826a182a7b5c75d0fb93d9e22e84a29ec70e1c144838c84b30a8c0e782589ec31fe41844f5f87ea0e124d5ca93002600444d54f4d8c1218340b5851300d13cde1cc86191e170c2c60c858e9df719d43d088609cef219c62a4d43831e03b2662c31f05520c8205ac0b505e20c2a5eac71f008213221a6c6b717a9011e7b380468217004c00a8038808f0d3405187d106da011c08583b310d20f441dd8d431cee292c6628b011df62aca73bc34f01461f441b683b310d21a5c415856f0e363cdc4dd8c131b8e206438085c51e1606f435a86b302d618ec1db88430ed239da785c043157a320c55b4d43869a028c3e8836d02160ecc43483d10776350c5258f0a9e9706f408e4f0b87662c0c55a8efb86be06f4224811d051e059c1db4d4381461f441b683b310d215bc5818ab506be06f422486b5051e05ac1db434d9eda0d3221bc64f19010d361b6804702160ecc21b834c8be7176c59f443781461f44434869701ea010c50180a31a861f42085cf67086e3bec1e183d10776028c3e8810b198a2cac43485f2998b0d3c662410b8786042c5318ab1069e371c40c87010b8a2cd47698b2e82170d3c02383d10776028c3e888691b8e206438085c51e1606f47a5844513e62c2c5828d430216325a785c8690d2e3c2a79bc7d1014621a434b856f1a9e183c35a81bd1e17279c0218d429df73db421bcf67086d39963c286ee886f0f0c596804701461f44434869707a20eec5018b03086e3d2c021834d1a8721a434b882b0ade1c6c26686c708ea1f743f3876d05c201a40dd86b50d66183c31d8d431a9d33163858dc68be72c047a58ab2886f3d34581434d869a10dc59f40479ece028c3e88b5d07860f441dd836d0be63db45518b1116762b0c43481bd06be112414783b702d6059c35a811d0ade011a2f9c3c307a20eec7b685f291cf0b8422348d38af217e22f9cb1116762b0c4348f4a88a70b843f140d5837a1112051c7d11e6e245456e80d5014616fc6688819155238dc6628e2c81472b445168a6d073220ac17680a30be627044dd8be7121e304c1b983751ea22114624817d0ee22ee446088d311ce114c3e08e371c5a0d441878efb155202cc05c81bd1d4e04a43258ad28be718ec51689e914da0e6441582ed1a9e0e6c2f9862b0c5a21fc44a8bd7118a235c7328be71dee38b41a88aa91d3e2b4c32a865317723d444e6891106ea3c2c0944ef78616162c40c4e659056244c4e783751ea231240be8bb881472b444f48a6d073220ac1768847139e27345f38957186624446a7839b06e60dd430c862b0c5a2b5443f8895118a235c05184531c5a0d445548f6b1c6b171476147c1839609dc12d44538612072c13b81e681ab0f0c56683d115922b7406a8f63108218ec1e18acd07a22b241e983d515ba28b44f48a6d10560bb43418f6f06a22aa474f8ad30ca6192c440893b15a217142bb8f61138225344ab88a11c6a205425286f90f8215f46848e6508a6121c2d347c19ec226ec48789c3134627045f383d307aa22044a38f1711820e6441582ed0c5618b47af855b0eb21f0413e8275061e3bdc1bc4f6f8c760f44564839905da2b447b789c117ce0c2c40c80bd0b8a2aa474f8ad29edf18ec1e88ac9145a27a45368f610ca62b4c74f8aa91edb175466840d587862b341e88ac915ba03547b1c5bf10320d445548cc58bca38d206ac3c3159a0f445648add10563d8c1a88aa915a203544e089bb12ae304c71a88430eda1dcc56c87111e461bb456984790b8a3ada06aca2d14da27a46628aa907a22b241ea839910560bb46a7839b1ec21864315862d0eea2b545eb8895108622c446b89cf01aa3dae56986591d3d03564ab857701aa22841878f69839a079a71aca4b159e3a8c3828e3515a53d8e1e18acd07a22b2451689e914da0e641768ad1198a0c2c05980bd155206f47538ad31e63171440c4e998d72228248ace991e623d8a2f9c6510c9e0e6441582ed1a9e0e6c2f9861d0c3e0dd45eb8915177227547a84f639ece0d3c31d8e951b8e1c2c3808b4b170e3cf45e18b689d333d8c74c4f678b7e3a5274cc34f1dde3a627b1cf371e623d8a7b2c1bd1d4d3d8e1cc882b05da0d3c5ad8f63108e273c4e68be718660c2c74a858b1a9d3d8e1dd83d1161e3a542e285d516d23a4456040d58aee02e42c580d49ec320ac6a7839b1ebf) (q (ReplayFast.packedGroup 6 0x3e3440a4bdd8dee003c006800b13120d2c40b49ff9406003c006800b17ba25bc4008f8513fe3cc450347cd90c21f3442d49ff93fe3e16007800d001626241a5834f13623e144f549ff93fe003c006800b17ba25bc40088189f930d7c7e3c0e318e93e5e07185e118ad30d61fa886093ff280c007800d001627fa5eeca03001e00340058989003e1c3c61a89fb06963ee44da8bdd14461ffc4458faf1f2e279a5eec01f0f1a1bbc1078c9901160ff45ee4c35803e3f1c3ff8a2310ca30d27e3c00d0016003c4c48f8512d20d3c501801f1f8e1e443c7808b1b3225ee4bd88189f8f002c006800f140620642e985c513323c8c4da4fc5866a0d7c0774fc3857a084a7e0c2c90746370a7dbcc3312453ece1af81bd0881283e412883693ff174c2e78999141e1c6c4ff4fad904220e251bc865146d3e1600f835d0e3a3e1251bc3eb10b1245e2df800f001a002c5038a370b9a245c4f349ef855227ba0e8c1d103920c224f7c29d0835007e00f89ee97a3026c5e84fa990423d1a7d2c619104620e2745c5790c32163a1cfc39f1d153e661fb83849ee70e7c184827d08353bde1c783869bd7188c6a749f3900a3eb24f1c78710e1276608a8f730b6d1eee38b86ee80c309a41c6405d912200a646a81e6803f01844fd801f141e27cc19c800f001a002c4028fa4803f017c02e80610772007c511800b001e00347d989b50cc637ac4f3802913b227cc40287ba93c31e847cc49d980c227ec4f9805f001e003400583bb077a25941c28fb710c1247e2f085b68053178401480270366038408a47bb8016003c0068fb3136a007c511866300c227ec4d683a31bd6279c2f089f305d60ce44f189d91046247c62b85b5019a038418f89051a3e30cc47d89250616106c4f0883d0f76215c5fb8c548f77003c006800b10c600743dd881693c301844fd89f31f5236e24ecc9f305d601844fd83390016003400789ad074637ac4f38fb3136a2764066831f110a241447d8ef7140527661d185e10052009c007800d0016045462b819d1406247c20e8619124630cc664401f80c227ec005800d001e26b41d18deb13ce3ecc4da85e113e60bac19c89e113b200a4013880b078e207c00f831f019a04540ce841d124a24845f38c130616211462483d90136398a00fc81f074627844ec801f120a347c61988fb124a273c6c98f8b06123c0420e8847108a3124140850d02a20a840bb8bd89f7f0adc3a34beb84d22faa7dec21b1e030e8c20d41e583ca3c0275fc3a11d7d3eee431885688f7194c23d85a29f7317146204ce986720ef46744fb78576022c3ce826e9f6b1dc46bd4fb3940617144f980611b7227ea7d8c8471892195a6f5c9f3100a3db45014a1b874602f431185d1061623fc5f38c1d1382163c3f98cc8929f0aec1c64903833a1aba262c0bd0b8e253c66a4179820e240c19040fb8efe20da030c9ef13e61314511880b005a009c007800d001600ac19e817912d23ec437b87070e161c043678a1b1332284c03087c91bd61332030c02b005a1b3c3ae80fb098a0174007800d00c2002c37686ef1e46124410882b109ea02141f082b71b9a19fc1c686390c0a05027d8c9f3098a288c19e8dc69f471dec44c43d990160f6418f8181108d3e2604e812694e70ea4539491786c6245a4ffc02d004e15bc2ef84cc82f3131451189f3005a009c007800d001600ac4ff82e302f2283c7d889990e4215bc1248dcd098e0afc375821682f327fc007800d00163e242eb85d91332279c39081789f130cf47d149ff867a202c007800d001600747c489ff0e0a371a7c4c00f001a002c00e802d004e1c7c40c8bad140616fc2e28f889f630cf4405800f001a002c4d98faf8ba62062155c491098d03ee007800d001603ec4d6417986c63e1207dc9f7098a27cc4f78a2310560f44179880b13c2276400f8399067a3e8c07d830b11f22f9c6098bcf121e27046c2867d18920c7c15583751e3a353c41b8181113214340a5888c81f70e6441583d105e6202c4f089d91f52353c66189c11376347c609890f063e19f46248375013603ec0bc859d1cc53ea6007800d0016162c4d94fa3901620627a5c31f185f30bc18549178052009c7a544c593e6245c26283ed07de022c33a8667140e20447d144c5898a27cc42c88671f513eb619e8eaa9f5320147d1ca0f001e00340058989067a3aac5014917898a245c4f94efd8af23e8a679c6451df9245e006800b001e262442b8867141e201419e8fa4898b13144f743ad90fe245c1d644c593e6003c006800b098a20141f7808700c20cf47d489b51cee19dc42d8865003a15d467988169f5704ec7d5860c99e700b4013800f001a002c37b86f90e0a284c67989989f5327cc7d484c49f571d0c1c64fa98b2e003c006800b067a20141f78fab10b619a47d44fab8b2e0cf4402800f001a002c4338fa9946e20627d2ceab13653e8e05e8f36898b27cc26287950f46003c005800d12de00744c48a33867a2eb24bdc5d512f5285e40783431ddd13163b689f3001e0034005808b0f2615342a585470a821e843ce896f1466003c006800b003a25bc50b876d00be01847d2876b005a003c006800b00561b3c4d686b70ea2208437b880f098a27fc450895b134225f47bdc7bd102a12ac37044c58dee203c0168027098a36762df8814946727cc4078a170d6e) (ReplayFast.packedGroup 6 0x171c0ea8a8b0bc20bf20eac53103aa219c53f8863153e171c40188150dee1be43838a9714de36e48038a768a6316fc2e282fd81320254545805b0cc61ab20eac5c70d2e3d4c2f28a83100607546b18a9e83ab075467081d505fa025c04c86c10fc50bf62e386970bca2a0c7a9847f03aa1bdc40185770b7e026404a80930eda352c68c86e10c7625f44c186b1182a231c30785a719ce163c06683370166044a0eacf530b8e1a5c40185e5150615dc2df8aa30132025c04a87e70fca1d3c3b6878d0f0e352c54b8a9b08fe1bfc4108d190dc218ec4be89830d623054619898d1f52231c3078d5d0b1a1cd439985a719ce163c41d85ef08d6119c0ea836f0a62137404d8ceb062e24fc17e45eb87d6216a2e3cc67100617ac5538d1114d6319c2e3888b12a631022f5cd110d2e319c2cb8aa30132025c04a8809103e337c54f8cc70d6218ec43a88430eda1f9438d85ea90eb319c04c80951a22331c358863b10121a5c2bb8a6b0b8e273c4a689570b4a168c23c857714d6171c2cb8099012617ac620881501f21bdc43a8590998f2a8c40f8c671012344453585c7012e02543079025139a30cc4458c41198e20e2812cd110d2e319c2cb85eb19be2a7c551881f101229ac2e38097012a222c620881514fe0cdc37b84491b9a0eec3b68bfa99bf29ac63385c71012205437b8cde87af1ddc1eb8d848a6f322460985369a23319c4018a6b0b8e409454f88691a2229fa812cc67100629ac2e39025204f1bdc40a502598ce29ac2e38cdf9882205466f86f9152d343663b8e8a98cf29ac2ea8d0d204a3d4c63350259a1a29ac2ea9025153e218c633cc67154d40966868a6b0baa2a2c8128a830bbe34a440e502594d634342ea90238e0a2072810c825072620da686cd0d14d514ae29585390f79407e2788604a03b1ffc69b4bab8e262eaa6bec099012a1ab432c8d651515344e19f8d1306ae35f280dc33504760cba80cc13d07154026804805a8223044406550179e8a157280ac1010d1d3a062e58e80a0273edc20e50118c46354a806c13d0c153d4e54586631ea535968048d64a00f025c049820706c20932801c3a301f535966b28a8320062a5c4018597012e02540498079200e2a1c40a8fb90e160cdc66f8a6f14d6093408e811b040e4032807c11d0236403605580f2a0171d3c3f050078dee401a6b2d003152e200c04c809501261c4426584cd150e11e423285772016255460a8591103202cc19b8cdf1ac9402e2bb9003152e200c04a80930b4e033440c83370236337c53550098b8a2a1a803c8031029400e2cb900310062a1c802c5c51029400e3688099012601f437b86ff15063d9e2658f67099940063b184730e8a152c2314fff85c61f7a7e1c3311f860cba7fec8071af53fee135874a97d31cf41498be91b793d3e14f8f4e873b20d441c8757073a223266ac5c719a93fe633781390c113fde290816b00d13a962c18ea49feb1c5c7f9c2050ddd3fc61cc83a907b624644464fef87de216a7f6c3ed10b124f6416893c9fd729dc0098011002a26ba7f4c845189205dc1508bb89b1f2cec5938d8f16213f9e2b788690d693f961a58da119913f8e2858fe180aa26543ad4fdf85d60ce418e4fdd8aae18847e74fdb834a18943474f4d8ede2bd277fc44f1dfd002e0058f4c9eab002c7aa410b8016042a7b8c00b1ee13b3e0058ece9d73002c75c4ed180163b426efc00b1bbd130600584c08103002c0404ddd8016377203fc00b00fd00e600580388107002c041403b801600ea693c00b1a4d00f6005803c9457002c5154c7d801631f26dec00b1b79393e0058e4e80d3002c0344fd99052192c4214fd78e321bca7eac51109e53f4e143826c9fa305842234fcf8c861a327e6c35d07be36da7e5c3eb186d3efe2e289b29f230fac73b4bb7976e301a7c6c79b1f213e163cb88589f07063c0774f318f921ac2771c71718e52f7624f85bc940703ac19a49fb93f6084a4ffc1b5089127ee15f8fbe93cf15fc4f349eb858a1f824f3c64b0b4925ee2b387dc820b069c0824917833a3842045c8290c96211a013c57f0c7a169200fc6231a11003e4048ee2801b15dc2d3400b803e003c006800b131227fc00e8027011625ec4fd833706960d3c1a8832f136227ac4f380e3040e245c5e4896e93f7003c006800b13fe0074501801f17ba174c2ea85c51332279c4da8ed313f52f76045881894471ae435d887a94271814503c54d0e8927863ce867110c125ee0138a03003e0cb419b89e1001600340078027003e0cb419b83350116280c071897a82ef05d40bb884693f72eb44b749e19f72281a045c027001e0034005801f1002200c3ff8a13136a288c045833501d62784193c6f50b662182045c00b001e003440189b51002284c01387ff14463bec00f820f011619dc075886100bf1bac2de4027801e0034005801f004e200440187ff142626d451183fb07fa022c4f0802d893619d4015c6f5065616f2013c00f001a002c4ff801d13122f7401689fb0696009c7778968804f017c4fb801f004e00ac7c18327049127de15982e8805b00ac0168bdd0d9e1d3c1dd800f001a002c4d689ff003a262400f802707d60f7c51189f714a60e64051883706ba26ec1258c13040e2fec3b9896e97bb003c006800b13fe280c4c4801f0dee2f744d883eb07be288c4fb80a30e3e))) (q (ReplayFast.packedGroup 6 0x40ee0cc86ef0dda40e62a4807aa06f31cc571503585220e125f4c05709e213a409a813d00d22fa404050338cb63c62818cc8f19f514ce6098929108e210c2fb82ad0a66266a817cae505e62b8a816c51309e940ae2e0863d0d1940a67bb8834a04b1834302815f027d40260318638a00f02bc09f500180ae216c79488569ffb015c008810a9e9b2bdc7a68af29c47388c5aa861916dd3fd67f8860d0c0a057c28c86389fe314ec28785749efb03842db45d18ba2069c7be8cd29fcb080c1964105817a0d2408241c5838607140b0804102313f4e02b82691b793ebe0b383b89f2b0fec7a14f8f87de0fe459d8391164d3e0e33a8f538f3a215a7a1c79f10b13d0616087a8985f123c2da4be3985e2f8a79bc0570026005400889ac9e5306545fb4f1d8082093a787c04104993bf615f80789dbb03ac2db407980ae01e275cc0570cee382400980111fd600ec01c83349d4320c475044a78fee129a74ec3a31d39245610c89149cf715e473d40a3907e028a70ac8071c293ab63ff8fae99d717646974bc1867633aa3d3c80717811e963d280890f4d3a862bc8f429d3b0eac7f840478432011a740c8031e8139ee1768f369cbb209478e4e35904a3c3a324c83f0c9138564138e7a94bf20ac52f4db58dfe3a0226fc4df200114de40485369aff0bb477e4d7d811a3ca26a1ca111d4134be1ab881c9a2720246974cfb90563ab267cc80b1f1d33ae4088cf894370d2450d447b901211ea1cfc347073d33764128e14873720941cd461590621852653c4551cb931864168e9c97831adc67d4aa7904a33aa551c6fb17812a7e3bc8ffc952f1e447fa4a938b8a3412045c8090115279e40489e6886f20a421b4a8b900638d233ec82b0cf92a1e4158db495071e5c37a4a7f86ba3e520ebc27b03ad29ee15b8edc8b8f150c2e34a7783b63f4a537c0af1a8529ae23284c29457132429e84cc944f015c0098011002a25ba4efc0570026004400a89b09307329c049487580ae1e84601807b0de502660578f828127015c0088015002628aa03ec197066901ee02b8c6080f3004c75c405780fa01e403d805715263c640498aa3150e188c1a585cf14f627047f24093950e33745378a7f01262a8a04bc7f1108502560f084650d9d024e04a874f00ae2a4c31185cf13062a0c38f807d00f601e478c8a270132025c04989df1a260cdc19e8351049a29dc535820710ea2a5c2f1880113722a2c54f85770fce1f84432876d154e333440f8643139e39b44a683010b1d344e40c8c4b100229dc6898a9699bb01f403d80791e3229fc02b8a930132025c6be8aa3012a1d3c54385cf19ba3a5438387ff153e2a9c43287e69afb01f403d80791e320d3c4c18a830e361c4454f8a9710023bba6b2c3d11c2535763118d9a9aab07c47094d4b874634ce19c8d329a531904309868c99c7117c23b498380ae2a4c04c80971a522a8c04a85d70e9e338c38286ff153e2a5c3f387e10f1a2a9c4c1886e99c7015c54985d719c534be3218d069a570fd41964d2980ae2a4c2eb86f719c701ec03c807d19ba3c62622c7ff0c8e311266dc5e30999025602b8a93150e188c04a8a7b138220d43f48eaa94f7015c54985cf00fa01ec03c8f190c46253466e8c411032312c37b8a8b0fda200453b8cd3152e29ac8038ed314de1c2c54149538ffe3aaa04accdb066e01f403d80791e322a1c02b8a930c46026404a80930b9e0d441a58a6b14fe21d46948a7b138225344ab89531506178c54585771a0a366c0598465022635fc2634a7b869629fc02b8a93150e188c6a7883d14f60e3c6714d29950e015c54985cf204d344e04b80931a25336e03e807b00f2336c78c4d138e263302688c0bd06760c2a640c647190133ae1cc883699cf17240134ce184d61d1a66fc1ff0659331e00b80c8853f1074211829f0599320e3c3886507ca2162633c2eb06412a6e1f58cba951f351442248798c46313a34bc8090c8615dc31185a31c3e313a007c5c1001d171e230849e80af015c543459390f20b320eac3a305d60c2a02dc017027d015e02b85c70132025403d807900fa15dc2bc8a8b00b62a3c2f086590d59015e2c9805714fe075455385c70d2e179454189838ffe254e04b809300f601e403e881510321bdc37f870b152e29bc6608a7711070cf478c46978b26015c53f81d5154e171c5518099012a024c03d807900fa1a5c4348a9f1aca016c3568d7d0c762a3c30c893f0b1e02cc08e836311061c1c537493f8ffe207c4a4894d1826270442188150f66313a2c9c05714fe2a8c0ea8aa7103e171c04c809500f601e403e85bf0d2e21a454f87ff1aca40242e98a8b0d5a35f4541863b151e34a430c85791106164c4a48c1310861db43b98f23152d220e19b8dc68b27026404a8093023a046c05985b31a5e164a298c62d1071015e2e380570bca2a0c2df81d5154e1ffc2988d5510290166315846b0b19015e0ea8aa70ffe2a8c205881f0b8e026404a809300b2015c6b28a8b00b61ab431d8883191a211c53b80e3022a0ee46588d2a91072a8c0ea8aa7103e359402d807900f601f46be8a8f0c32220c4e64875812a024c02b811d023602ac064453183aa2a9c3ff85c70a622a2c2e28c41102a36e41aa86f714ee401c537453183aa2a9c3ff85c70132024c2f08d131f5e205c54186f719050bf638986f283ab) (q (ReplayFast.packedGroup 6 0x178455548d980562bec3ff8815103203e457687b9089a2bdc37b86ff0e022ba4563856f0bbe410c36384cd00822aac1ab8ae705c637323dcc057089a2bdc16090590f722bcc37f8ae90bbe16d479485b68f730b0482c83370f1e3c640ca85b70b7a17843758aab06621d661a28ae2889b1bdc3d88705174e2ba463485df058241645e140f980562bec3ff88150dee20641dd8a7113da23643b682c11ede2bcc3dc8af115f2207c6c289cf139a253461980f90e0e1c145638c6315d620d46828d091072354c3a787570eb202cc232815315ea22443678799126207a478c846d032a064422689638162262207cc02b15f60eec3b68af30f722bc457c8d85139a30cc4e78957129a207c3ff8a7113da2bdc3c28af518c62bac41a8d051a1220e42bb87550ea6054c44888ab1262258c7a284a90b4e026c07c80c09e8b11b4386800706b203023dccaf900562bec3ff83bb0eda190c42589d312f2273461989cf12ae253453889ed103e2bac2bb86230b4620d42c7858d0d1a20e428584a90f7214a42ae828302a63d127b7c8d90eda00ac57d87ff102a0eec53889ed0df21bfc5758af90aee207c6c289cf139a30cc4c6844f0c46318c578444f92fe253441a858f0b1a20e4285828302a62234448805511ca24c44ca846d0eb61af4763844f08a21cec374836f04b1318e57c8aeb0582183c30c8aef18c640f43024c63833240ca46cc05700562bec3ff8819102a0eec46c8c630e9e41ac578906d15e61d7463e8aeb15f22bd42bb881f153e1de435b89cf139a2284619898d189e20dc39987350c1e1864267836f15de3dbc572506d8b2e0cdc37b802b15f60eec81d86ef0dda40dc4348af9103e41845718e2d068a0b8c55587e51b9a06f429e849d089601ec230838f0322183441b8aef1376304c04550618dee1bbc1f4906100f540de5cd90371c6d41ae631874f00562bec3ff88151032236437b905115e61bb457c847900562bec34b8aeaa0a31d3c0158afb07761d745758af915ea188c40f8c91153d318e0158afb0ffe205440c88d90776410c2a8905115e2190c5758af90c46207c3468c6318dd414637b856f15d21bfc3858af3158e31cc5718b9b10d23ffa821c05700562bec3ff8819066e205437b87dd0fc210bc5738b9b1c6e0d5c57182df155631cc57986ff15d2010443785e5099a11d43668069049606e4195811a91b30cdc37b802b15f62bdc5d387070e0a1bbc376906b158e2ba4100807b18e612344c481950322062c5758af915c602c42bb834501662aac020811b0bca2bc43218623127e163a015c02b10aa214c46c86670cea14fc5768a2f1006410c40a86f720761f745d35043a0862b8c1f58ae70056236433a8aed1006199c517853f0a92215440a88190dee418471b835715e62aac36386ff15d2010426350438056236433a8aed1006199c517885310aa0c4c821881510321bdc716903b174e0b8c4e450438056236433a8aed0cce28bc5cd8c4091b300ac42a81991cbe416c78c8ae317360ae440288d915ea1d1c40b86f720761d745d348d995f2397c571880520b62e6c40b88d915ee00ac0cc8f1907ee2b944178e5f15c60bcc40282b320b62b9c42988550dee40ec3ef8af30e9e1adc8108aeb1382410c45048d98056397c571880520b62e6c42a8bad102e2bcc37b903a91a323644684e5f87fa0fec78c402ba0a20ff41f583fb1e32397c3d0906100562b9c40a88170b7e38dc1ab8c7315561c6474f906995d2172c5764e5fa0a20fac5738e5f15ee2bcc5d38801175a20541ab85bf15563a7c832caed0b8a2baa828d05115c5418e38986eca0a3419442b88051cbe2bdc8348af320a22b9c5cd8db920c6205a828c85710ce0fbc1f68f1920a22054835c6f70e0a1bb42488ae8a0d3201437c8bad102a2e6c43383ed20a141964028e5f15ee0b04428906507de3c642a087a115e62e9c40a9051100a2eb440a83450b7e2aac833c1bd0d6541964028e5f15ee2b9c5cd8bad1b72205c57990638b7e1c145748aeb17863cd67dc8aec9cbf397c160878d0f2621445798f1907de062c1fe8ae715c62e6c79a8af1100236e440b85bf0dfe1acc2b78ae89e6b1a0c8288c4a9cbf2be442b886310ca3cd48288e5f07fa2b8c5cd8c4a9cbf2be442b886310ca3cd472f8f18a0a32bc42df85d9145e175c2db8aab0b6a2ba4070848f1e313cd65738af107760fec1fb8ae315ca20145cd82f31e6a241418f8819019a16fc2db8a2e9e6b0e4c4128c33122230ec1ba860f0c26047c8284e5f95f200ac79a906310ae21945718b9b10c6397c57850638dee00ac42b886515ce218c57883f515ca418457986ff0e022ba4563856515d6173c3118c3b138225344ab881911160cdc555804120c6132c26385e308ca3424576506395e2173c23c848f0a862bb42bb8a930b46169c059863d019a384457781c302ca1812830c6f70dda31cc2488ac70e162ba2015c8051002200c5718af315da126c0154f3590ae218c79a4f898bf617dc0be8f88a0bf1e4c42b505d8e421f9a82dc3ef07da3c6282cc6610cca3c6282bc94d1a1141560ca80b0a0a706cc35950518c122bba827cfb718753b9629d8ee4a09b27345e3504b81b201fa824c19703320cba823c28505c941161018cbaa08715dc2bc8aed0cda2bba820c201049540fe10786eea07b151c30481911e31) (ReplayFast.packedGroup 6 0x345a84dc2b105cd3e8e385881a9aaf1df47d14bd186be31d2208c7790d6e36d2206c5c9103e188c20888391f72190c20684151aae31ba208c623103e190c4dd89c5182625e47dc8c6f08221a3a2fdc6190bf527be3048605026a13a4034421b874627bc20d83091ee6086c468c1fb11a2079a36fc81f078e202c36f86b917a13c861d1881f124a27044e78f01083a364c664827f1fd205447905099900220145855097a12e2ac419f8aaca12f0d5c1a28afea12b2afc1ab8b3697a30e8c19c82eb108a273c4e689d517ce347c6198889063a0c7c6648bc51ee60c2c0e881550a1a2f426b4c7791ad2299a849c2670025424637a86ef211f1c4424e508d8f462162845c20d03fe1c8a844c3b1075e01a2843c71113052f6626a8bd8a10b0f7c196499b8ffe2fec624899a9fef0e0c81e4c0f8bde290c607405780ae3fda005c05700153d5602b8f548217015c0854f7180ae3dc2767c0571d9d3b4602b8ed09bbf015c6ef44c180ae13026eec0571bb9004e02b80128023015c008401580ae0052704c0571c1131f602b8c7c9b4b015c6d24dbd80ae36f2727c0571c9d32de02b8cb69807015c601404380ae010a022c05700892fde02b8bf680d3015c03443ad85060eb2841c8010e02205a840c057070a0e1c131813500d141fe38a878f20fb1244378507b80ae01e40088015002600f437849bd86c226f283cc34b17590d261b08e8e816b0d2405a507790c631526ffc33f1bfd15ce35786b30a3215ca80bc8031a593cb63468f2d202d41d62da85bd0bc603b2798c7c71e613c3602b80151e193ca602b83310de63ca43774c4b8b7e2f243d88b3518962d94839cc4110060d2c5d38814989716fc5e48b350f6241d45c58d2f20e621c46254d2f8b7e177c2f08b47157a1c1469750758b7e2f243ff901d10322d1c1ab85e31579312e2df8bc9166a36e45858c4b10b60ff41fd8a26a0e7312c2df8bc9166a36e458587b10cee198c2d78a2710e20fec838c8591dfa0cd2625c6750b7e2f243d88c4b0bc2178c5ab8b7b10e22d1c311855910ae3e0c382876d170a36fe3a88d531b7e1ef2625c6750b7e2f2459a8db916161ec455e8357103a1c145a385df091e21c442d885707ea312c837c54720db18346088605209f057c64f4bc990022f22625c3bb0b7e312c40e8bad0e0a2af45858b35168e0fd42ef8b211c462dec8278f1aa0d72c2c58489b9161d394e0cc8e52a0cb0afc1085061a0b22e5c4118b78a0b3207c4148b76a0a32e4c40f8b94a0871d2c3a282bb04d9259602b8013002200544b248a9915222c281ec2b904d940de2a1846109e540ce00d84ed04dd401e02b84e900d218d4097860898171c646054f6f81d20cd27a2c1e91be53c3e3d18860864f03e440288030ffe2b8c5768afb040e0cd477d80eb1e321e8c1934eed8d5e1ac42ef8572993f063c803494b8d5e1f5435649318ea22bd246cc70f0ddd1ee630c8c4e889b1c4437740f981f21134227c931155511360158afb0ffe03e422688170b7e113c3dc8ae90bae1c1437f870b0b962bc457b8af3158e2bb454b894a8f73113c0158afb0ffe03e422688170dee16fc3dc88d915e62e9c3808ac700822bac2e78af10ade1334363894b05820acc3f0494b9e3241640ca85b691b3015c6348bc3192e0b040cc88d88f73419407c444f80562bec3ff80f9089a205c2df844f15d21ee461790648f7303e40158afb0ffe113440b844f15d21bdc2df854d1c0640ec0208af30e022b1a227c6f70e0a1bfc2e58af715e63264576444d889e1ee404380890056113464f8406889b1ee44988aab010e0cdc2df8eed1c5a252c2268ae90082123c2da871f1c053bb622787b9193f24c455585bf20ca038c64f49318baa2baa3dcc931066e16fc3dc8199032a062c2db811b15da172c57480411c6e366471647b9866e3c6403d87b90662038c83247b985661ee47164c638ef22bd24b1c7211e1d252e2df8aed145e172c0de8ae90082403a3dcc3370f721c7c22747b9849a0104227cae9089b174c57540f980ae00ac57d87ff0776205440c86f701f22bb42268af10f721db4160844f15ee2e9c3838705158e2ba42498aeb15f21bcc6c28623040e27345718c33068a354c5558af5192e1e640ca88d981ba042a227c0570f720b043b6844d15e203e4576802b15f61ffc40a86f710320eec53889ed0f6223645fb8f190a9a32643c485470b7a16d45798af50dfe209c54f8ae9139e27342f18c33131a2bac57c8aab0c460d5c1a2844f15ce2b8c2bc83df01d2409457748d9866e1bdc0cc8195032216dc2de88d91556178c57486ff0e162bcc56384990dd60cc45718b9b05c60934123810f03d2258a46cc357068a2b9c1f48ae28f73113457880f915da00ac57d87ff102a1bdc40c87b915e62e9c37f870120a22ba456390430aca2364498caab06ae0d145738eed15c5236619b85e3008223645cd8ae31d3e038c0cc81c5023523667ff82e30862093408d819500f51ee602b844d15e203e4576802b15f61ffc40a86f7103231a481b903b0dde1bb45749061057a126c24c901d15c638b478c8af7068a08040ca8191155626245758af9016202cc0628c7d208615442b885190c122bbc694894b1d15113607c8aed00562bec3ff88150dee20642268af70f7223645799037193240ec377906100f62b8c0ca83450b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc2db85df16f60ff440188010f762d943f78349148e2af41ae8b3514362e2286dc011091e33aa83ec3fb04063dba801c80310022d9406387ed091616e42de8e091822178c2ef863b14fe2dc455e8b7b166a18442e847bb818e200c10387bb0e32356c811907d0f4626d41fe8335018e200c3dd8d5b040e1c64811907d0f4626d41fe878d16d2200472a80df156e02f465d8b2f16d61fbc3f49002a0fb081c3dd87190ddd400e3a89002a0471e8483e4d5b840e302a3ddcd5b10062d042e98207018e1eec8118b68a1b31c4c37750d587fa433e06f83328f771e343dd4d5b818e356c103811111fa0fec3d186f5066a16cc78750cd893200f2767c0eb2141356e10380c70222280c1fd90b5175533ae86386750021280e08883351ede428486f80388b2717542e98ab282230ff450140c78ffe20045c5880316da031c59e81110b26038c0758ac51ab6083c76780790b6a153433086ed17061bdc6754d5b8b261ffc4008b8b10062db40718111018e356c5a78493181616d437a836b18ca0cb26adc5930ffe20045c5880316da03a40718ac501d62bec0638b3d0bb6356c866849b09323ff44d4832d06d61c4c7a286eea19b1ffc4008b8b15f6031c59e85931ab61ffc4008b8b10062db42c980e3018e0cb45d5836a9ab70d2c1948f290dee20722c9c1110ffe2bec0638b3d069620045c5880316da16e42db8493169e164c19a8c651ab620742e98b5e9da30e8c20e4d5b8dee1bba2c9c7ff10022e2c4018b6d022216e42498b4f0b6e2bec0638b3d0696083c103820d1eaa2b845c1870b0347175c40e41118ffe2bec0638b3d069620045c5880316da16fc0888493169e068c6ad8ae083471ffc4008b8b10062db40888493169e12642d885bf15f6031c59e834b154a28843f787ed0fd208641038c9b066a0d841dd8ac51da22ca41c890cd083610740d18b5f017a0c2c47c88ff121e30741b98591103a09d414d846b0e0a164a866c39106961ffc3f787e9124a248c5f3891119ca0c2c1ba837303c202cc08f82510162077c4d44ed1893636941f883f3012504463ff8afb018e2cf44008b8b10062db408880e3158a3b445d58ae09da316fc3ff8ed1169e1c2c85250c5817a2d7a768c7ff10062db43f785df16be2e0c50d8b9698cb4324866411190061ffc5b685bf15f6031c59e834b10022e2c5d58ae102223b4c6ad8b4e82873bf437941118ffe20045c58bab15c2200c5b685bd0b7e2bec0638b3d0696044486e8b9482231c3c64c86f30dda081c77e836b2091031e08887ff10022e2c38780c682231ffc57d8801171631941038ae1069e083410780c70286200c5b68c991d6a01e46cc80eb07d22b1402185b90b7a0cbc7aa81930cde2de408880b1135217b42388463098e15ac27b41118b7e2bec0888b5f02ce0e1c8678b2898cb031c0a187ff10022e2c4018b6d18ca3b4486290cb0f221bd2862c7ff10022e2c0a1878f0de93b4637a878f0f22004a632c0eb07d20cd20a1c7ff10022e2c4018b6d093612646328cd715c2050c19a8f6f01d6042c4d4870f1979319624d83e907ce43120a1c7ff10022e2c4018b6d09262d3c3858afb069e083c7678d991ace2b12063c7ff172a2d7c06381430ffe20045c5880316da31940718ac51da22b84861c20706ba335c3898f289da31c1c7684c658ffe20045c5880316da436457087071da22b141af833118ca3a3a768c7ff15f60d3c76841438ffe2bec4008b8b10062db407490d915c20d3c3838143158a3b462ea881c828703a486c90db0162006400b8ed306be2f446cc8a4b2186044c7688142818f1ffc5af8b9515f620045c5880316da43545c185cf018e03a486c8ae1069e4372871c623172d031e3ff8b5f10022e2c4018b6d018e3b4c5a787050ffe200c5b685cf15f620045c590e315c20d3c40e50e386be43860718c9aa1bf126437a50d58ffe2e544008b8b10062db486a80c721a7038c86950d596be2bec07490d521b22b1457083510baa4376383881ca1b7083c1f38f6ea1b30d7464d50d787be0e1a86ac0e921a73b4c1af8ea31936292a861c33101d226a2632cc652185434615987e2a19f35fc5cb50cd8332153416090cb802200544d450c98a9a06641608012a18f03a42de50c5802642d2861c20d135143063cd87991ff942fe3c787911ff942f646a889080bf19dc075805ea17731f43f050b98f1a219442e50b789e2410a85ac499093642ce008803c91fb083400987a111f934be1dd8bf70a7a150c400866317122d5c2db866310020e4c85989230836207469782c50dee2e1c43187e4a1670e4c3f787e91866244461d8fa506ea183c5b8811f0c0d26d600a8011002626d2858c6f70e1632644c18b40a1572194855885ca15f1c1c56c50ad90e2216a766cc3b06ea183c7664f1b87263c6c4918c33181d42ae3ca879302150ba6126824b051a0ba2854c79d10c1429e6198e0aa14b0d6440e50a38dde083c4c150a18f421e8c7fe509f90e2215a84eca4b0235382670485bca00f123c2dd4d358232044c0ac81c30d52215a0a1c1b7028531963ff88011716083c4018b6d01c61fb424c8ed30b7216f45af8b4f0b7e178431d8199170601ec768854d1b5a2de437684650c22163460a89751a6a1c3c5ca48d18cbe401a151c78b05b21f820e4c1c9054609dc468469198ca1a4268bc5771012) (q (ReplayFast.packedGroup 6 0x219c5b58b2f0ea23f02465c35310062da40838ad30e0e2bb41a78b99103920ce063880306a600fc3d187a1136a0ff44008e550eda18ec339866903262d845b1883316d50a260c9838d1ca60a24137483394922a2450287ed0fd61fa43a886131c16270c4dd843f127a1cd458d825107190d4e01f8107018e2014193c3270cea0d4c429884f1d72135e1078335140616cc6f44353864e19d433b835310b20fec0494353864e19d43d188551d710c9e26b835310ae1e3419344d7802e431c26b83fb07fa42d226bd0c710c21bac7b7435386a621847678daf219a16f21a9c3fb07fa214447e90b50126020c801832b0de90c9e63685eb10b6215c45e8e3707f60ff47678bf711fa00442dd8969003a16fc86e403f90020d4c5c38b89007e200c5b280c7064e41dc26b4327864e00fc3078801018e200c5b28b8906a62e1c7428b710c12047c57988cb170a37d44198605020e2b641a787ef0fd20eec1fa83fb07d60ff45908b35144e0dd42a18913122216d45f389230b7e0c2474b881c9d0b18645ab4df58fd61fa43028609099e047c6fa886110b61db44328733166a10fc4e18bc49beb1fbc3f483bb07ea2c84697c399154e23867ad83749197183c3c3886110ae0fec1fe8863144e2dec3098bcd16e10d4e4008b89007e200c5b280c706a62cd47c884d796f6188c5ab43539002031c579810715b20d3c5c483530f6200fc1938a951422200c5b287e908160e8c16484d7124a270420d84231c4e2f14539817502a22e1428690a917ae218442d88cb0f3e21c4513868301d606ac19780f506d5135e4008af317120e8c0838ad90e0e00fc1a787ef17ce0c2c40e858b16ad0d4e3f787e907760fd41fd83eb07fa2c8459a8a27073239fc4918c331222389c5e28373170a1d3c128879d0e8d00fe4008b8910020d4c5bd832715e6041c56c834f10062d9406387ef0fd2135c5c38707103a16fc6978abd01c6134c4338b350746332416489c1138e23845f388890616106c21180b30776067419a811503e200fc1144d2f95e62b641a7881d0baa2d5a26bc32710022bcc0838ad910062d9406387ef0fd2218c7c88b35074633244e08be709a62af45f08b5689a7038c2f085bb18aa215c1fe8bf686a70c9c4008af3020e2b641a7880316ca031c2698d2f06a62cd41f5881d0e0e286c5c3435390020c9c4018b6509a62bcc0838ad9069e1fbc3f483a3199227044e38be711120c2440e822306a6135c55e4d2f90022e2260dc3eb1437219442d44d795b21c2c7838b4689a716fc2ec8f2689a31e54430432790022bcc0838ad9069e200c5b280c70fde1fb43f4863b0cc619dc33a866d16f6289c5b8829907f62e243098a1b124625d460d8abd01c63a4459a83a3199227044dd8be712520e7c18583090bf217dc04e814903c6047c2688b21064e0e32268ca9514aa28440d084d309ae134474644d3952a2954508889d1a86134c43d4c1b8bb21a3c346881d034e154437b8707166a2e1c3ca886505b61f9250dc7ed0fd230cc49588391a9e17e41c78b21023e31c247fc0e306be0cca193c2b70669041e4008107064e2d5a45ec3fb07fa005245dc20306650c9e08380c710060c9c5a847bb86c243522e8c71920450c9e1038111064e23f43d190d8864f081c0888a0307f642d437a83fb216a3b3c42a85bc820f041c400832715e5041e0638803020e0cdc1a583510ba2081c3dd8a9b165d1eee1038cd91562038c19845d1820e0d441a580c71002200c5b28b35157a12be1f58348820f031c40088030fde1eec5b285d1019a038c07580e9157a17546978b89020e2dec50d8b3507d60d7485588bd170d041e40080c70f76200c5b285d101c62af42ea80cd01d634bc5c480bd01d21fbc3f687e91f222cd41d1830b01f623fc3a78c1d1176163c2c88e8b020e2074307846516e21bdc2578605168e1b3c2ef81e90b6a118401c48bd817a175440087ef0fda188c2c78c1b12a225340f088bd1382041c40e8d53007e1bdc5c28861049642a477e4d2f817a1fbc3f686630cea19b45bd8a2716e2080c308858f183625440f088bd020a041c59a803f06ba0b5c12245d1900620043dd8b65018e174483e8ceb1a5e2e22675d0c70cee33aa697c8010f76031c4018b651d0a2d1c2e985d11a5e2dec31180190fde1fb43f4849f0a4a19d42a585b7186a17b459083490732353c1dd83eb138226ec4e38b35129a2f9c487888900b23b047b983730342106c14d8d429a5f006433190c70b6e127c2e385e10a962af461a8b89164235fc5b886050d3e215a2e8c8010f76200c5b280c70fde1fa42e883fd0cee34bc4b785bd08ba04441978349045a0d7411d8abd166a02f45c483a31bea03ea697c1ff0221174640087bb1d0a2d1c2e9880316ca031c2e8866321be25bc0ff8fcb066a2cd41fa83fb1642004c69785bca1bf200c40087bb16ca031c80190db87f6317610183348ba3200c4008b65018e1fb45bd8c5d12de400c1fd820314fe0ccc59a8361157a17b42db863b0cda17443088b70a007005424a8e0898bb07fc7e5833506622cd41dd83f506c22c8462e8abc9d0b200c40087bb16ca031c3f787ed2006436c4b781ff1f96044419a8331166a0fd41fd83611642004c55e83910cea123c2ea80bd061616ec60888ff0bbe2dc460e8e8516f5436e40188010f762d94063907d21b6) (ReplayFast.packedGroup 6 0x2b6056815aa1db375c593882f171d43ae0578a6f02b60472874c03f16ba34b45c050e796ba40145b550e59692174c5ac50df969a2e244e58b6aa1bb09940ef50cb87ee0fe400950999bf6426285aca5310562c9a858c847108a39c43b98e7ea1570b0415c8746a15338b440b509f95c22bec1a78ae121062e2a84cce93172d423e43487e2a0fb0f3c5af500387fa0fec009415b82b604fa7f6c2ed190d3f065798aed15ea2a8c57441618232046c0b080c89f771adc3714f2d8aee3c9e5b18b0513e62bb2779cb5b0aee2da2755cb590d6e2d5a74bc3eb213d37a658d8577163136c66f48db116d93a4e40f8827171d3a165cb8b6b0c862e0273fcb7b0c862d92738cb9516d2190c5bf4e55972a2e1c6b48b8c9b63201c6d84df59bea2db26fdc81f10422e426facb831aba2d7a6f4c80d1b6136fe7fd87a50a9d36ce7798b829acf359c408880f16c9359e582880d161532a65798aed18db272c5744b9d95e22bdc69c8ae89407145c23b498b866e0cf41988fea922701a42748ddc91fb06540c7838c81e7063c05780f29197019403383b6917321a48334805807e3aaa1e7c5cf0b8a2e0c32c8b6c879b0f341e78bb8900700fc1a886ff10351ffe00990ca8fdf0b5c3f6c3e70891031e1718717049900fe01f8805018d16c63f187dd055e0a1438e82e48ab315bc65443538afe18f42e485a2820b0bec44f40c786a61ffc6d98b13020a031c58141058cea19dc7f540c786a636cc84c880309363fac3ff8b130ab20fbc0828b09018e2c3c2d884931602174c38285b70bc21fba2acd0991b66200c2498b01018e2c3c38287ff16262c443f688611cee1db43cb8b09161a188c2ac8dbe8fdb16c46d981051612247c0638b0f213236cc40184931602174c38287ee8b632c441a98db32132200c24d8feb01c22ab407384990b62349c0c784931602174c0638b0f0e0a1ffc58987ed0fd61fa445c88cb214a163c5648949129a08044c589c1173a4362465caad017a2b8a401cdb3100616d245cc60f0c32182458348038b7e031c5878db30ffe2c4c84c880306a622e446588fd1226280c5418ac91bf643725cec76d0f2e2c343a88d530e66183c30c84cf0c0e2c1a541c20105f9280e1a990990ffe2c4c6d98b11119623f41f780c7161e1fac3f480390a5a1db43cb8b0d0ea239dc58485ed0c4611c46a984631386133c21f873291fb03b485080170a59232e84c85bf018e2c3c3ff8b131b6603842f190a116021bb4382871309f522e62de8db29007200c0638b0f020a2c246d985df16021c142f090971ace2ab2401c5b51b6514b637a86ed0e260842082c805007e36cc84c880316023c8c01f8db3213220144018b0109260d4c3ff8b130f423fac33b89130eda232c57f8c0b040226bc70480e1155a1ffc402803f16260d4c84c8db30926382406680c7161e14b438c88fd161a2c0c2e787eb0fd211c42318ae3099e0414399898b117114b638c88fd0a59244e07385bc91fb1e5c63448cb900a00fc58185cf018e2c3c57f8ac90e0e0d5440e452d8a5a2c32401c03f100a175c0638b0f0e0a2bfc5ce881c8fdf425c40e452d8ea22c42293c0e11ff90d4e402803f0ffe2c4c84c87a306a60e7e10290d886a70d4c3ff8805007e2c4c84c87a31b660e7c57f85270cc6219c42e4527900a00fc0638b0f1b661ffc589909915921c1c3d18b091e462c042eb84fb9c5a20721cfc39f100a00fc1a987ff1626423484c439f900a00fc063840b06a61ffc58990990f4636cc438866310c10d4e3ff8805007e2c4c84c87a307760fb41fb82b915fe2bf41a98ac91622201401f80c7161e1fa41c982c9124630cc8108e270e9e1d1c5864353807e20143ff8b1321321e8c15e90d88243048473842c986aa3a4a063c805007e1ffc5899099018e2bfc432878d10ae201401f8db30ffe2c4c84c878d018e2bfc43286770cea3fb47f540c7900a00fc5ce803f1b661ffc4028b1321321e3479180c716022c0c083c5d31039031e01f8db321321ffc4028b130f1a1c3c64c8f2316021c2c5648a971fd619dc57180c71f762c22063c805007e1ffc58990990f1a36cc3878c99152e3fac5f28afd1622031c5f389c11bd62c0a063c805007e1ffc58990990f1a36cc3878c99152e3fac5f28afd0cee2c441c986ed09321bbc10089af0fde0c2c059886101ce0644058403f90061fbc3f687e9018e041c01f835315da28145448ad3069e0b243d8878d0a5a18ec51b8b2f119621644318b6b16c60e8c38786ef0dda083c2a489b50ce62d843098cc9138226ec4e28be7125225e41cf830b0bee2e6440e868d0e1613ec2938f2c91971e341fd83fd136a1524400c70f0dd91f1643288588a5b200c083835315a600fc06382c90f1a21841fd83fd136a42c4576885710c60d3c40e908717410b2646588011006041c1a98ad316d21c1c063803f15da0d3c5248a890fde1fa4341883311fa199c4da8299041e0fec42c886716d62cbc1d182c912262f147e080fb1386271c4d18889103a1f1420d84230a5a053408181751199244e3a7875116ce2a0c3a286ef08c2423a47ec7ef0fd2215c4308c3510ce0eec58d8b6b165e39fc1cc8923186624445e28e2706e61d3c7308b6690670ff433488609003200c083835315a62da43838aed007e031c40087e90eda1e843d18e55136a0ff4419885b1196))) (q (ReplayFast.packedGroup 6 0x1a8489bc03f226e486e1ef90a8a26f0b8443490892442111c7d981b51ec60e14879825f050e480c19a46a18c6618d4034871b0e3a1a842da85c724561b1490d46a18c6618d403482e110d2422491186a10bc20f7c89b522d8dee1c74914522b8c1a04f412f825d007a12549135229807e47b2913c015027618326bbc5b50bc235da901d2030425298e5318ed6a44718d4350869f11ce01a28a1cc550d3e44f2352c6a5088d26fe5ae8b93169a2e245cf85d3137d44ae41c88352256488c1d19142a44b2b440fa8b02a4472e4457a8f8b166d488643482e12112111c22181bd06d1487e00e8d371331487635b86e4a4370b848448296a43342241c45217982e205490485cf1ac62d1260bcb4b182e2d6a901c2b7240548565a385d316ad484e2a687aaa423196c32f8014a1fb43f459b520f9612188c58151d5a3aa2df28cad089232a01a2906c2db088d482e171835d0881482659f85d716a9469e8d38842a40f03345455205819e319a901c2b1052d45ee435917aa32b09748ca520184060b0a8ffc5d3168947f65ac900516cd333e2bb8ccea3f7172c59751f5996a284c8b98014a3e72bec5798d6915e9180e8fa860323b20e34131826900d2059c8fc91f3222947e601f898923d6205a8fbd1c70c060e1a8fac60b07021d2a8f9c197016145568548817066e45528f8d147108545263ca88652291422e37b825f23d20e1484583af23df2e7c40b51ed9c6e205a8f5c03900760cdc19e8333135d26761a788168ee3341c3b8899ca3d3097c0ef4bf990421d445fc8e26a3cf21a448051e5966a0f1c58551e3968e2cac6768b00a3c346ec5ad51df931a1cd28eec821166a2e1c8edc3a31c4d4766135838ca3af004c86ec1fd21b947563118b58a3a7004c10490dca3a32d5c2e28b64a39f27044bf834ca1bb437400951cd968e172c5b251cb8f0e244a8e4cffb0106471e3a291730f5947160078b64a387083c19651c18ee61b9a8dfcb35077a2c2a8ded17516ad46ee5c9862316fd45d68ba8b88a06340c461d51b99876323c6b051b794a620e48918b2915ca3e2c58a51b5902e0d548d651b39072448c5728cc916294616891918515c946c606f8ffca35f20e441a8d950ea22c9461d8b38a35b2b4c8028ad0a35719643025151a2a2176c2e68b40a34f211c8d3914aa35301e47fe8332a34f1de48cc51978ea21efa52fca5f232e2c8a8d2c8170696468e59790051659468659280a315ed467e0578038926324c457b5103807e44bc80291029daf3b5c594519d807e20528cdcb27163e188c58c519996420f0c59a4ed99db22d7a8cbcd071649445e88b89988b6316c43a34a1389de284a8cac2d3052d30de01c803b186d281e2778a06a3272c7c3218b1aa3232bec1a58b3c9d933b2459c518f851e0eda8c6c4ef0cb6181200fcb2d16762ccc00f8b2ea3170dcc8c4c17b0251461e5bd8b7f166641e4578427f8f8609fc3de5127a24e2d442e68ab484b70de41ba82a504b5455e4129156a30b0e8c58a518396022c2c4e58b04a3031e1c42e4e3982ba38e240cc03f10313f460b38fd0a2ff39bc548517d96c6188c5a8517b8886111c1b18d6ca2f32ce41de8b0ea2ef45dc58140ab815600e28bbc3bd165945d63118b7aa2e71d1415d874aa2e30cf41a88aaca2df2c8433e8b0aa2db07f40ef516b961e2bdc19e830a987b2dac5ae8af9187a2b0a8b4cb251a9e2bda8b3c13900fd453e8a7916584060cb419a836121e5458e430915f0c0945865538af0a2bf151c5ff515d807e205a8adcb15078e2bf28acc1b51fcd455e1cc8378a127424c3a3426184c21d2a762c12f027201a4762807ea05f361c8175155865e0cb401c82091ff9454e1e88b02a2a32adc2e58ab2a29f0044085807906693c7e78f8b26a29b2c9c1e18b3aa2972c8c1e18b36a2930b6c3f15147a28e1dcc3b88b84a28f2e1c3bc8b8ca28b0ae41598296a2871d4459c514184c61d2a88ec199223944fe336913d17ee215a89ec66d0b6944ee85582630e8e1d2c27787aca27306547fe513786d2112a881d10316d944964129123224a353a89ac3432105446e00c84f122352f865708afb17c22b12899c63500d144068969101106944c65ae857716d544be58c8b5f01462baa896cd4f22572bdc6a98af4a243021c89051299aa62c8a551cb8f169a2dac5c48aa31725449e2ea85c5156d419e4339066a24b3d6c1b9512387320e4c57350d185824342890c0890811447e5c085c916d5446e88d860ca23b021c0c88bff0c19446e0af8191027d446619f8816a22f004401f8083102a172c2eb89b50cb226aa68ecd1d153d445600885452019444e0e8821aa22300fc87b8816a21f2d3c5c589cb16d934be1768d2ea21b2ca45cb8afb21fe2a9a208cb8f16ba2dac5c48b4d0aee1042885d0ef167e172c5a851098b96171459f5107964e2e5c0518af89dd33ba457d4ce38a22338a882cb27172e2b7c57c803f1229440e58d80a315d944065918751164943fe5c88751172943f65978b2b166a2a8c59c50fb85da0e441ba50f986963ee2690cb5f15f63db45624c6381120ffa5e0cc6315e521365c78b1115f22dac5c48ac30ef22f04690884ca1ef2c4c19e8afa990f0bb44878c86a1eb3ff40748495007943ce05780eea1e32e3c3bc8b88974b004400e4b9b97362e92877d0050ba62d020adc953163d) (q (ReplayFast.packedGroup 6 0x47de2bb8b02935700544d54defa1120f842234c37904e37ba523c35d19be291c61b51f387220d2c20d51f18122023434a51c995ca33ec57351c787be4206844908083a307440fc51a5810613d28cac835154e466a8bfd23722fe004a85bc01b216d45fe3c59092a2f718ac7f05147867a2bc289dc363037a112a895c4f1141544662748ffaa22f13a488ac16900d1415663f90550021442e3b68d84a2073fec6f690ff89d24222161c4f1058543f67e48ae4a1e702340478420a117250c2ae46a7a2fe2a142e78a908b431a9c57f4535806a00cc3724531875614c222bc5350b42115c2424fc190d23ece0de85589cab061c0ac81be9c4f15bc2ef86aa995f1dbc4e089c312fe268c6578d3c8be7164c2f98ab49c3f2c5c2e98b18995f32bc40a4df9868a2aaa4dfc43f13a126762e58bc8821700fc4df810b133a1c7c5a78b951ac62d7a4cec10b007e1bdc4ce4caf89561ef260bc62d0c5622325e5c60d02be3dc252dc0db0071268635c86e08a5714ac29a89a112fe1e9a25cc5bd097216da527c15f0c19042e08589bf007e1bdc52d871f1796293c8858814949f1bdc40a8a4f0cb2479a527c5bf0b6a3a7c2db85c7149e18143068635193d2f2e40a88171742174c5514ba195d20cf45804aa395d60cf45814a5b807e1bdc8d089ad14b6028c3e88af3158e440c7cb83591759296e8d08b2115962b941a78bac940f0e64176837286b30d3c1ac8aaa937f1bdc085871d0e3600fc4ce803f135a26fc5728ae9158e1f446e3881506b2172c5558f9715d926fe4d6803f1b8e20541a78351159e37e455485cb1f2e2b4a4d6c03f21512676570899d15f5042e360810a9313422486b496f875e0a2c1c247ad9c3e3322350d11913bd180e9168bca8bff19c482f4523969a11fc5b543838f261f8a12cc3f307e2004a085c10b0d4200fc37b8259140e471c2ff84f1070642ac0cc91150026490438f91168707281c8e384f10bfe13a430191f684b31a8401f86f7102e042c36183830a461b148e484ef04b2262403f8081007200ec4c54523827a31fc5f6860d227642ac27484ef00d248fc008438389e2118c3a2854b238d09667fd826b03be13bc3a382bf0f59042e350803f06da42640858b9715f62e445c58b950ede1adc87f8a21154a1bdc1c18c33131a354c71391db14e6296c39a815709fe225447688f304b20d344bf89a1102e1efc1a7829b05950e0e37b897d133e1b843de8817102a12ac1a78b4f0e3e2b821bfcc9110890b0e24584628217148c38f86a1228e426401f86f70586042c1dd8845139e27344bf8c33007e205c40a837f0b7e03e48f3834b2266182430281350b8e01a42da850f224e43f40de86ac86ff20542df881703da03e487291e706960d441bf86090c1a183c2e385b5154643bc6a98b5a86ff04ec1bf8383228a0a5c16e840721fa1a9e7cb8ab0858700fc84c863b23e2273c40a897f23fe305c32c8fc1234a43bc078423b8c12181409a84e500d1042e362810b0a461c7c350803f0d861bdc6df8135027601a416186a703be07f400984e104751a9e09a8069027600fc37b8265002613843029133242d0b0e09a8069027631fc01f82c30d4e2664041896f17ba272c4da46a789ca00543028463226612545d042c38102139411dc605226647fa085c5230e3e1a8401f86c30dee07b48458f63027a04ec353838f07020ebc147810b047600ec16189bf040626b2161c1f1213200fc72a8203235213ac30284630c1e12548bd883882171e9437b82c31caa406c196810b00720d842758caf01dd1a9e7b1813b027a426401f86f7070a097414289ad0d4e406c8ca810b007207c4275860508c6183c804922b21e63ecc895917b938225fc8fe91cd10291a9e09d813d007e39548bd91f9102e005419b84eb0882110c3538604935b2e245a68f37135a272c2758caf16d5465612e8f63027604f480d832d021600e41b084eb01de48ac2314e55973e371a63fc13d17da3d8c1c3860d226605ac28986388a471bdc35085230c7600fc84c8c7f23e2273c4bf881721520cdc19681f11caa47cc1a78ad9069a2b6a291c6f718fe148c8aac13b1b7f3d8c9224c7f807e486a291c6c50d421c8c01f86c30dee486c8ca9245027a04d40348c7f0036455401f855f09c2148c6df9133091e3c3263fd21b248a490c63f524580160e1a921c13d026a020403484e50c0a118c899848b1e1b2e6440a4c7f9e1a09bc63f51958dee00fc39186c300ce018c921919523d9490e01f921b1ec604f4786825f070a0ebc8f64f0d84262efc51380151ffa3c3400e8335142e3faa5dfcbbf0105486e90d91ec97432e8440a52418026004478c899d12d148fe0ca8169016127be89989ee9bb342ac6ec51338c6644ca91ec5e1117148e68559238a06b40d40f7523b8b8e16f291cc78b1fa52f7600a8ffd17b948de27787890e8948d61f0920c8d431a848d6c71b0e3a00fc37b8815235a205c877834f15d51a86350871b007e1bdc32c91fe8d431bdc01f86a10e3647fa916c4eb010548262758014a3ff479c40a500980ce40228f3d2090b9e47fa89bcb9923391a86350871b0e3a1bdc916923523ce15b43048135226e01a291ac6a10e361bdc8d585c7246716d4918c5bf233947f653391fca45f2e2456f8b3b24470d54841522185220ee2350c6330c6a01a438e86f7245a) (ReplayFast.packedGroup 6 0x293a91fc3e9197534ee4068d3a9f47174c7d148038bb6200a616c829185917ee41185fa9ac700fc6b1502b8c2240aa836c66d20d93bbe01f8eee9a7300fc69c4d37807e34da68ac03f1a2934c601f8d30a2af00fc91f4c37900e30da667c5c3199d446e3cf92569a9319a46a450b585da455a819d11b203d3fb64128fec86a700fc1a94f6d807e3db23f7c35d0fdd3d962f08f6489a7198c2695005807e401273ec80b1cf93c2601f8f089d2b00fc74a4d2d807e34b2445c03f1115334601f8cd0903700fc40d4a6386da298a7eac0892065319641f90b490ab2154632445f88be3f5202bc29500ad3c761768623104a3ddc6a74cd386c63c72322c57719a61a3434a864503514a0e05f862515254a0659a927f97922ce293ecaf324f72f2457b52798c8630da91bc75d246d49de04e825a9a6b3ddc8d941c3898e11e42a185a7019a044c69a81c302ca181a93ac861065e1e543c991b0a4e73ee45b5527196aa2d44937cb2d19462baa37ec30b23fa23e237dc6fd0e061bec56e46fd96961bf45674a6b88f229aa63bcd4f18ee33525f1c0bd06762f8a936c7791f5227346bd526ba2e629dc3a5526984862182933c4790aa2130a1d9c011002a40941d980650a2604fc304525d91423c82795cf2b1e4147fe3b68ccca3df2b8473e8ac8a3db460c8f68638a30714848c151ed82d6059422551838a321f9a8a9c7d11641453e00c83b30c193d667ac858ca20346845ca50a9857a085a837cb930ee62e5a813d0271585413e0098ba4918f231c4524f7583b200ea451c8a315a53c3678685b69e97454c58c4f0d8b6a171c4704de796da1de45b34d9d97822bea657cb590ef22d7a654c5c51035321e42b885b19fe3d02631d1ab23fe2386302904f0c190d0606783410641205e06880b91e951b161798825072640841de88e08767151c27a4297966e0cfc5864243810e318a10ac3571555039e0ae8068815f2c245818ae319a62ab2015c215005600fc08586f723da1bdc01f84b9215100ae01f8bcd0e3e090c36286c10e3e039c10a803f179a042c37b88171b3a02bc43384b910b6460c6f3802a815f1bdc0858bcd042a039c38f86c10d8a43b440b8d9d195e00fc1d98ca923de20cc05785471e821ea48a782bb056a182414b9132815f4094302860d015e183c08f901b22020eec64389ba9b3b00fc67f8f410f5239dc15d82b507660a5c89986050b8e3672657cae5046e32bc67f8f411ced205e01f885710c2219c0158815102e16fc2f98b9f06963a7c8d14caf807e2c845928b1716462c543a88caf23b520ce04380850f5112e643385ea84c31784076423796422c5c4e58b1a81cf08543618bcd02161bdc11b872304c21b14419879f01ce1e7c01f84b923da35264338fee897300fc00a8011002626d480289b289433dc439e8635097109863ce84ef141644cc302424397262d346b18b5c846f20cc08586c10dee085438f8d490f3e41bc78686c31eea128450f82610e861b1401f925d10b6219c1d98297048608dc19691ee84c318341309166a4bb00fc1f783fd23dd3dd692e8c551eea171c3068605031e47fe34f8c569eeb16f48a18f74a0df00fc77e8ffd1e32262c40b483382161b046a4821510c21d14855802b09e2042c42b8867007e2f3437b906f106647ba837ca272126277c0089079003935263ce8d489e1b44cc4688604897304bc30342c383721ab210ac03f179a042c37b9267042a1b14837872323fe1ea46f98f0d007e1bdc25c82c30072122c6cecd9d227947fe67f9136a0df00fc37b871f23fd33fe2a5906e858702bc67f860d0a26182210ad2670d8600fc08586f70f3a1e7c896871f0d8a3c34073c2c309723ff40c780e701d600e430682150e86077a5e5d009179542de58589f315e52f2e278901f179642da933c10b179a3a5c37b912d0e3e26b28b4c48f227944b601f86f723fd295e35b8a56a25344b48949168941713bc5054e979d2e218292fc85b0582497a8d1c03f23451a8601f86a11fd549560c581950235472e1f683ef1e6d46b616e84409b2b30cc4c688371b2a1ccc3b78b2520422ce2697c8251a5d409e5ae8b6b19aa2be25eec3f918fe01fa2d8c03f204d09b63c3875d239649543a390930b62114c8a4826c979b042c5e68bdd23594996289860c979b00fc38d810b0dee218c8ff4a07904a281a527c4ef24ca293c5e652659c9e48da730c393104a30cc488902106e61d3c73051fd905e47f2928cb5d0b8a2daa5eec66d17ba494425c85ff0f9a1e5489c5263810e02243c983ff10b92f7633692510bfe1f343ca925d17b949861fd8858a4bf0ff479b525d8cda06540c8860d097248ea92dc1bb0d6149661b18448a4af0fdc2608080941f448c5074c4d825231341665255a4a619c42b851cb80ca019c8e552538f0e215a8fac4f123e949463368856a493037401c4ff790a63fdc306416180820d8c2f1816097a7098c9248bd3135133f667e8a9ea49f17642ea8b54a49b2bc42ec8aaaa4972b941a88aaea493098c80c5247905639ac73c5245827a020a735c82b1cd5490e92190792345490e575900515d9490659a834b15e525b65c085d9158518c602a896d0c6148fe19e8cf0a45b09ac0ef522b86962aaa90dc6330ad21aaa90bc0a101850416754810510e53aee0cc8eba85730ae41c351fd85da227a8fcc25d0709)))) (q (q (ReplayFast.packedGroup 6 0x408e1039022a58f4b1c306535184de3d7a9a7c04104914d361fd820906694d2e1b080412565480616c9200a69301047b3520596d62b0c57c8b1106a248129a3c08709de409298dd31b10c10d9e1b382468eb345c43ac8aaa842308bc108534583da091a963c54308c240b2272c83303222182201c363080504fe03284e500fe04fa7ccd2c71f314c8e9918b208e730cf458547378e6e1ce29a1c5090a061a329a0c48d08c54cfe02184c6a67b2bd457b8e2915f14cee1f6879f10b93b1680f86050c1213a40978e4f1d894ce66f0885707de21c299bd01f0c12127c0c78c10a64f4c9c5855189a3120de299acb3517122c843628b0aa6671be437f8b4aa6632cd455e83571031321e4388c86897f0b7425f4d0b8aa2342a997d19d1032490437f8b2b06962ba2904c6f924114cb66cf8f5ea6572e045b58af92653328c59d429385be093c14987e0a64f36e459a53259b762bca991caf307322e22904c705168d431e3368089093649a486392088e6f1fc439b532187de024a84bd09710314c7e71b8818a61f021c987531d8f463c3c98dc85707da21c298cc86526113fce3d18ff2a2c3458458f53178ce219cc04952e3a5c600526bac1b11ae94c562b887e0a6271234261531191c213d48168065193d06960d2841ca61f21840c8902d0c1a118437652698f4249a2932c3fb21194826812920924ca469204cc09906694c361fd88609fcb19c433988531fca46a295fc6710ce60052950c3a3257d1c263848efd25414c2e3388c6aa6130fb484653078f363fca982c79b0e994c0e09d930187f24bf297fc3f71e1d4bf60429292997b32f40094d45903e351442152fb96760f1c58852f9960a47dc2d152f78a9215343765293a5260e3297ac2b505621bba979c2b705761bba943cb5f250e2db2978c2630ec21d1a6a8c13d1aa22fb2977c6eb0fc110a60328428a5db13bc3cc8c00a4cb151c2a18d029aa349946a852eba5be01ec5fb86eea5d30ae482a52e785821eaa4dfc8270e6626fc6bd52e5807600f437952e3892e2ef295bc01500264ada970c089010e482430252df8de63bf437652dd8a8e150c37652db8dde152c37952d98a7a1aca96bc6b70e69477657991dd17094b565df847101054b4e2b3865b0fca0b8421691330d614b4670d8c7ca59f207c4238c8f1c312a3e40f8a8ea59b0b94142828f070908ee899823aa597021404482bb1dfa0e341c28249026a4882964c75d24714b1e5f6826504ba08ec04042d385a637ba962c2631ee21d2a8fbd1f716094b0e40f837e9a230bac68852c182ee107295fc2eb06721dfa913d227027631fc8ec807ea44f02140439226a57b334c56252bb817a0c3a657ccaf16ad4ae6290876aa56f00f401c85bca56b0cec69252b385b2080c12642b985720e2a958c0eb1ff949e617583a3078e0ce440b8c3311f6256c93c8838a55f132c26485170ae94ab62c3830aa5572cb46788aea8e1301e417446fb8df62e1c56c8709168d40b6306902d0c114aa61f88fe49a3b34743d34cf1867233c2953c1ed0d9d4a96537860ca54716d42e38604a5430ad4126529f852a0ee264ec0e3193937661488dd89a47348c422477f8efe20e294ec4ef0c154a6e3b68ffea1970fd466f4bdf8aee2f7a5eecbeb0026432c5ee500d80ca018c3b549a9a01a26a294ccbeb13c22f74513529785de399a94ac5ff1e6d35ae03c8ffd1ad63faa7fbcff70e994a4e7b1826e9343203424089a0a5130bac19c92891f414a46339928f87f2216a88dc3f917b92fae88d813d17d52f7609d91d9010a19cc9138bdca51b0fdc1fc89dea44f13c4913511b8f3e09a488d84f10e9949761fb879f1fa53e8640f82eb078e0ce492e4ebd89e209ac03f4ccf904a3af23f5c5c10d761ae43fb87eb0fe20e4c3118839138227144a6895712f2357461f8d05199e3d24761868d01363e847334fdb939e255c00741a78b82188c2bb8825187627044e2894d12ae22844bc8c3f1aba34147a48eff05f60be47ed868f10e6069c45380c09dbf21a416d875d0f161f7a136c79f10ca0b6c3ae8edf04d94a2e1b088baa5131b7c67c4d718fca35c43ef4f4387da3d0a943ccd5158926ce008801513654a163ca8858a4f3162418549998022005400989989367004c4d9526d8eba42aa28dc51b0ae93cee16e81ed19a5025605e8f3b012a0c3a90fc5e503661aba8edc47500d143be2f2856f08714296446889110e6235405c830b061e0d1c0f34e93817e163a447c77d111d2136749884c873b0e6c1ce4db1907e36c278dc36d1e35262e7fe898a991720346454be385d62f8a7d1c03f21dd135e1fd84d69db71c2c8524e9b8d0649e2144c199051135a64138d689cdf00fc7d14c2d807e30b22fdc5790bf5359e7378e9a8a6720a4299484d9ace213240bc80b1db50e76412839c9023204440b426da46e09b2858c03f243d415609e90549b6336c485846df80661b7a7f4c08f1fd1129e01a84a6a36b201c936512585da44928d7c03f2369375e6eb91ae931701e44c54047907e011a645c483191511f6403847c995300fc65450e7807e439a6bbc4991aed208641091daa1d7063c8755165810a4592877d0ef2339135e3d184d6a14b176c8525279807e1922144c085051135a64038d6897d31d045f44eb98cea3ae27eec5c11fb9495e40492788943197c2504a4f8ce2) (q (ReplayFast.packedGroup 6 0x31ae5518818974b1e34432885686df218442d878d10e1070e5cc93632656455407b8ba524e20efc5cc84d10aee0dbc8ce88190aee03dc015803f24822f2437f81c316662cdc58a8ae70d6e3c720e1d31f010e206419b8577007e03dc445834b15562bdc5728af515e22ba402087932246188c2b28fad138225344ab8a931a1202cc23281c286df2e64876881924822f241b78c6b0c462ccc1a58af098d700fc8d989bb26ce0d2c72f8c6aa6cf2cdc35b936698d70cdc445834b24ea2aaa5d2c3bf1732134407b8ba50f1a4c6498f4ba590e231ac42d88bd07fa09b45d2532f86962be2996c34b15d50bee63582fb10b545561df831309a203dc61a83f510b621c43c991551ad533be6dc8ceea63b34c45ae531b82760fe41c34cefa6b62b8a46dc13b07f236fa1dfcb9924c90dbe5d287a910c10bee1fe89b2859320bc44f82fb05f20efc41782fb05f221dc00488db128233bc12a836f059207e2143c28704dd300e5cf8fb8974b0ff480188bd17491eee5d5820726321eec6015319840e436298bc33710c21e848d48e371556081c3dd400d806a00c40068a488ba3081c2e8530fa00a29227a0c719261d321e3828707159d19b600c931889a319b407b84d10f3e4c34643885f1e8249b46f04ecd85e63b32937cb190b9e2c7a858cc3312223b327a0cb9924dd321e07b90b109a31344336808901ee4cb450b9317190d3b361c98ecc990f03dc04484d10cda4cb4042931d263600ac6438f411dfa4cbc47f8f6f204a2ffc9b4937181124c449a68080a6d33fd40d385b50bda131c54d8042a65f4cbc5ad937316fd4cbe26880f7263a19b49968089142e2f249928b0aa65b2e64996879510be4c34937532da63a4dc45b24a178b7e479c89e85b709164c42268c0f707ee134499783f70cda021404480f726e2378442d8efd057621c49969369142e2d6c9b9cb0f13e62bda50bd36901ee0fdc997885b10e226e458180f1142e2b429b8cb9926df2f245b45369a65e2dfc5848a3315e14cbe1fb80f725fe00fc336808501122d5c5b28b7b1bc2173c42d87951dfa0aec438932d161620549b48818a633122c83a466d8b2e2e6407b866d262f1e5442f930d24c934c65888b3b0fd70cfc7dc466d81ee42c43364671867a2be2336c0f70cda19c40158597173200fc3f58d310aee44dc98b8b7f164a2e3435b8f1d15ed4c5e2cb92bf97322f2289bcbc9172534c62cb8d30a1631e7c98d4d31970e00fc5cc808501123f9440a88190e0e0cdc56c931b1dfa0ad4126804118132bcc7b68abc8fd734dc3ca885f261a4042338c0f707ee13442cb866d173219c43f586f90e022b7457b8819067a0cdc9548b0e91074d6c57b47eb970e1c1c56c8819066e2bcc19e92a916151bd65bd86f916fd19c62cb91368cdb165c042808901ee113678792ff0f460af484880190dea069e230902481ef19cc33880f700264afc00889ab0cda26d44d9863b089a289c79b88831fd635ac4b281a713be0fac78c91eb1009069e01f87eb1946069a441c9b30b82220c40c444d81ee19c433989b30cda26d44d585c100264afc008826d003a1e3498b426d8022004c01e80790f6230248584163806222d207bc0f70f3e19b4698844d263209b451b932f16ca058c5b1532f9a6203dc3cf826d146e4c645f5866d089a00fc5cc863b0aee4dbc9978623233a2e9c9b08d4f1e3a3be44e0894d12ae30fc2538eb6a65f03dc3368b991a62113498c826d26de1e7c51b932ea6df1e7c51b936d96f62f245bf426da63203dc5f5866d089a34c45cc867304da4dae8ce881920d64da619e8ba6a6c32c944dc8b20a65f2e4c4dc8b88a63319b42268b9916ae4c645e48b5aa63303dc5f58d310ce609b2937cb2f1b722c12932cb9f103140465968db9160522ee19b88bb1c6d3fce0b988b481ef11343368b991a620fb407b879510ca0b6c5e68e210fbe03f4241c337103103de33680f716a22d8c2268b6502c726e45b440f79a620fb407b87950f8903f6221844921120a540b183b681ef19b4226803f173234c420582990c763fcc2528d3701ee2a7452e8b7f171a47845c98b87200a40444aa897515163adc347868d1f72120c0b980fd110235f44a380510ab940462bb8c1518663ea46828fad06062e9a07bc0f716fa26e45c240f7a00a1be43838b7b171245d456c9011138227144a6895712f234145458fb90d1e02cc07b80cd066e06747088abc9fe711343368b991a6e3f945a58b870dfe40127f2cbc91ac62d1a69bcb5b17922d5a226c66d173234c498c87a31a6e2d8c5b48d3916824674383844d040a2b4a69bcfe51a621e8c98c866d17322d6c69b88191546083c2264d379a6e2cfa7f2cfb9200a1bdc3d18ff30dde083c7164d31a4ca19b45cc9361179a4cbc7f28b63165e34c455b88191b720d54582934b15a53f96336926517321e54937931f1f720cdc5cf8fe524c14d9e58a91fd15cd49be9378b54a6cb2dec37f8b44a65f19b49b08b99265d4d8e576935b165d4d863369265152e2e6498f535f8e263fca932c66d24ca2dfc5b48b3919462bda932c66d24ca4d7c5d386f916ca2dec6518b34a6bf19b489b535da6b24672932c66d0f462e64438885924ca0af486c86ef09f71bdc27d535b869620629acd333168e1c145c3535796aa2a2c5b1535593be3c644d58ca313694d4e3eb82af0e8d) (ReplayFast.packedGroup 6 0x1f825cec6cd03d24cfa11ec0f719fe37841f5826d13c600ac04384d1091e150c24a853d204a181430688e1201232e40998c7d0fc21b3c172823d04560cc24f1c0870936431c270906c89f703dc05782110aae33fc42b843d10ca278c2da85bf18d602bc07b89e30b6a16fc2ab821119fe134429686ed150613ea4f1c55701ee02bc1088cff10ae10f4432848f0936479c5ce4557842202bc07b855707ea30d463f8efb0f26151c2a586050c1a30442da813501c616fc31c85ed0a3a2efc69b89e3149f2b047b68af693c70fd440c8bc9066e0d6466f8ad88aaf084407b85570422021c05780f713c616d42df8a4f07ca378463f8efb0f2641d45ced36b16aa2d6c69c8b3e949f02bc07b89e30b6a16fc93249e3842202bc26880f7091e152c2a1849b092a14f46f08d830c0a18341f28bcd201232e409a89e318fa1b3c3f081e905c9278e26880f701062fb4804826f0e7e406221eccff048637821b7d2ab1605084605784d101ee305c108911b06de00ac52783fd01d6216c4f18c110b6e2f2c50584b3065e0cd41ae843d0426066c0ec812f1ee21b3a527c36f042203dc26880af182e2f2c50b80af01ee134460b821106de2e741f78a4f18d74dac69b4c279cbe2e225e5d11b01c20c9c60893371796127a5cec21106de03dc26880af182e446c4f19033032a30442db849f0b7e0c9c84b4a17a49e2ad42e78aba941717b4786436f842203dc26880af182e38143cb809307de4ce477391e724c90c9e0708f9c842303dc26880af182e282c63b8de110b6084401587a90f8e0c9c0758c110b6e0dbc8048a17091612cc81686cf02723dd419a4a17990a127c2f686cf00360d240f7436f81d6304463b8ff922c632d436784611eea0442193c0f7015e134460b8c7710b6378410887a910ca282c50b9264842303dc05784d1182e31dc6f0836f04220c4c767805f1f960c9a108c0af01ee134460b8c7706de42e47fa8de114162e748368c270b6a457c070818f262217b4304801b0e22402495c86f3098e08443674b9d941603dc0578a1709a2305c63b836f18d642e401f8493173a4da46ee89f3161d37764f98d39160135466b18b4c98ef06540c892c71821305e00892b6941702bc26880f71aa24adc09d9303003640b21dfd241103109b6277879d268e18340998ddc815f03dc057826d077e1e744f084ef14161d3481e8017268d0efe13680af1732134407b83bf0126305c1f58a4f18ee365e9b78b6498ef2e6469b8ec7226e4db49b08f270c462e648ce8bc9174e31dc6cb8ac09e4f46a419b88049b2f0d7c6cb4ec78aee2e248de8b21144e2e1c4128819233a358c19b8707168e2b649918af3107231dc4e08abd129a037c0d8858f0166384272fcd4f15e536fe09481cb06f1305e07b84d1015e0efc4f183fd26a90efe07b84d1173202bc1df8dbf1cbe305c1f789ab1fd627cc82d4c17973202bc1df80f709a236fc72f8a4f26da41ac52789f324f90e761cd8c170739397e4d983ef149e34da6dfce050f2e4c824f1c86113c6216a527c8652301286e702879720664242049ce050f2e0ff4049426d815e134407b826d06260fd44f092271ad509b605780f704da155e3ce8a4f1b0509b613683f907ca13445cc8feb1b724a32136c0f718fe02bc91384d103864a644f088611366005400989ab0f0e26e400e41c39c0a1e5c1fc8857012613bc9768a0b1fed02be0e18b9909a203dc057826d07d617ac43088650f52151c2ab8819066e23841974557838609b405780f70bd621941f58861106631fc2ab84d10f522e6469b8a1b233a2f24999870125aa07fc56e4a1b970e3f9496a919d03fe42ba2abc3eb1f8a34aa136c26d1e4e2d42136c0af01ee09b401581c3173213442ab8c6b0c8a286c5be8b0d13e62bd250dc577007e20648ce8a1b0d6e1bfc6df8b0915fa3c745714dbf868a0cf419b8e2d17422aac1718963174b334c0ec8216943742dc5bd4645962219c47dc4557973234dc3228b990aad25c689b8b8884db03dc5cc81c307ca09b450d8645961e36ec57b426d9732070c057826d0aaf1ec49b54343875220f2136cb0301e22b441a18818815f070c26880f7174a397c93880af0bd63a5c3d08dbf04da2da48dd8b7f164a2bdc4028c77069e2b043dd8adc84db13440e180af01ee17ac5d28e970f4236fc87692711cbe2e6498d826d0aae2bb474a8cd915a5155e2bb816f0c462e9401f840b0bde44a44e089bb138a25344ab890f12f225c4549800d103246743838cd915962b1c1808f1d25062b6c4a6857d23e23b1c35f912310e6155c4648644a6372bc440c8f6d069e2aec3dd8ad69b7f0c4c98d8d6a815f49c472f81c3173236fc07b8ba526d2188c89489c1129a255c40c919d0dee37e49b38e2d09a203dc6b18ba1015e4dcc3d0826c9bf32c1419e8aec815f38b419b8623007e15dc6ae8a9308ca02cc9ba80af22e237e29bacba50362010470880cd0b4e11e47fa84c6a6e73d044c15369961236ec5784dbf81ee070c5d28b991b061e8407b83e5174a134440c8dbf26cf2c3c9b1c33d15ed36fe6df813b04db0054136532b867a3ee2938cb9924e22be440c8351069e2b0c3dd8adea6370fac09d931b252608346cf527197322c448aacdbb15f1448e439887b111a230c12983951f5b04a41bc4e5f973231ac575881906a20d3c55a87bb15a1))) (q (q (ReplayFast.packedGroup 6 0x2bc32e8f988d8b00fc057826108f2150c24791ab0c1e354c4e0897f09f6358c5a386f91a79174624d8efb07ea09822ccc0af10c616645ac8b8d16ce17142e88bc91709180e00a80110026269a2e8c0af16b2219c59b85c51b722c342e8909506aa1eec56d45d19f722d622ccc603015e219c4318b9d007e069c2cc8b1b165e2da41c987511c52270468f8d83015e219c59785d106962bb22e8c0af10c62da45a88d631682219c597888b156e2c6c01f865d1dde457456986f70f764dcc9348b0510a226d417986c5036634c22ccc0af10ce218c2cc8b39165a17147f581a70b3217440578867165a218c59c876f1342277c3d090050dee1c1c6398acc93430cdc5738e3706a2081c86a8ab08edf02bc4338b9e8ba302bc4338fb91659166605788630b323f9405788631f722d6a2ccc603015e219c5ce803f034e365c7a0833f06aa16646c18d97010e02bc433865d0f4249a48028d630dee31cc8438ace8b3314943a880af10c600fc2f78a01150a291458c8b0315a240844e089c31376271c4bf843f1112174469b8eab16ae2e8c3b782c9869a34f44d08599059117463d08c730ba21bdc59f8fc58b9646727a0c1a7173a180c6cb8fb910322eb47e28b569b2f02bc32e8d9706963fd47a08aea9feb219c01f8d829e830d5c1a58867200a1bdc5cf931710a20ff483d4d978ea202bc01f865d1032449c2e285cb163226cc59f90210366270468f8bad1dde2d5c5688f410f76214458182f30d8a34c667a811f019a066a301cd310c062e145ac8b670b8a02bc4318c7f97922e3246dc5c51791180e69888db015e219c4318b9d007e31fc6cb8b65165e2da437c915d066e0cfc58283f50c05365e057886710c600fc2e28b5716b62e8c2ab83f522ba0cdc301cd2b03e2473c3014c7f9a6202bc4318d971a6202bc433886318fe4a027f5cbc916693f961a58af698ff02bc4318d3120e5180e057865d18fe354c714860f071e38343014fcb97922c2a698c8db034e34c47e2c7a1010e3f145a885d3210e2d027e2c7a1010e17142e59087167d3e766dc8b369a6302bc32e88db0f4230d4433926491b702bc0d3865d11b634c2699cb590b8a2d9a698c0af10ce26cc4da8d6b0fd6277a5cec1a7015e19745ce8d3118aa215c63b8c1717ee151c89f8cff182218342f083f514dd34c60d38b9d1a62191413892951cbd19165b5864516b934c65b58b5d015e1974985885710b6497c8e58d30973b069c057865d10c6219c5ae8b931a662e2437c8e5f089a139479b8b9d087a3e5c56185d523392e76057865d173a3e661fa8c350a8e152c8a191aa9cbf2e4c5c486f921cd34ce057886317262d7432e8d33015e2d744338b3b16d634c45ae8b6b1cbe2b7c1aa8fb916b9397e3dd8ac31eda2be20d3c0af0cba069c7cc8ecd1cbd3e661fd885a9d9b315416088569cbf02bc32e81a71cbe3b340158f9d1f8a3e64505879510ba0acc3f2856f24ca174c2e28b409f8b2d445ad879510be217480882b30b961f942b78b3e9f3b069c057865d1d9a1ec45058f9987da216a793c6f911e22eb48028df89d9f4c745b54ecd8f46215a72fc1a7015e19741fb885a9b2b156c16588f5128d19ce37b86ce889b02bc32e8609258e1a7c2da41a7889a02bc4338863010a19743398f9707f64c3478782bf1ede36549b881a71cbe293e5278b5a9cbf397c057865d189616d272fc0af1f2e2cec56183571aed3656339844d015e3e5c43388631b2a2d6c59c888b15813656057844d0ce619741fd8f0f261a0afc69583371ede3e5c40c85bf0be644f42458bad1dde00f47a28ad89aef37745c94673889a02bc43388630ce643b472f8d771d2e365414b4e97807e02bc5928b39161e0bcc19f8e97120a33d46dc80cd1d8f16fc62b4e97964a45e461989111d2d3656876803f0ea23b1c35b86f91b2a25f469e8c4b08f244f26cac0af186636546eb84cf0c1e46aa763c0af0cba4c9c99a85bf023e4b1c89e44fb89f62c0a6bbc085011202bc32e8d772622315c2df85e1212d3a5e057865d164a2ce47668b0e9cbf2c4459d8b93067e35446eecbad171135465ae80af0cba34ce79c8d508ce702bc43388630cba4bfc3398b8d052f0a5c5d68b848ce702bc43188670cba4bfc226867316722e1c5878dff0dee1c049998add16b60fdc6f082b515ee3db45608041259519ce057886310ce197497f8085089a0fdc63f826108f22e7401f8d330df234f4339897c9a6702bc43188670cba4bfc22683f7173a378415f82b516ae2c2c59a833f15e647741d18f6d1382206455e8be70ba634cc6ff8eef168e078437b934f15b12e765888b8916762e745c94261815e197460882610b691136057886710c6113401f8d831b132d6c5b48b3921f22bda6c1cceb0df2490a675cb5716ca31ae2e283be979749cc5ae4a0b94162f2a5e6cbc9161d2ece2e28bb297972da45978b0516ca2e7637c8dfe8ce730cc3394a0b9806155a339c0af0cba354c714860f071e3e622abcb03165a13ee5d18dfe889b02bc04280890cba1132270c1b124b113461f6928484e319cc6c4426d8f2a498211ec461093904fe008902d204a004409f84f484231d743a340f780be0442057c0af09a203dc108855719fe378427d8e9707d609b44f1802b047a30448368ceb01c60cac270853b09d646945058b9d03be09c41428bbf8ed2) (ReplayFast.packedGroup 6 0xecc2e28bc9144d16667ca8598834f02bc32e8c551d9a305c0ca8191034d171e20580af0cba35cc3d8843d1f2a09c434f8a2687ff0cdc5d641a798ae304430685df0b8d024e09c80af10c6219c04984ef034e1dbc6c48139012613bc0d380af0ede219c2ff8b2f165a17147f58089034e021c3ce89e107fe4c648438c871f451dbe057865d18c517fe05788670bfe1be401f92428dbb158c70346039632401458d45ff8272024c05788670bfe2d945ab80af10ce31aa2ffc089034e021c3ce89e107fe4c648438c87235d069e277879d015e197460089ef0c1a44ac9224093815e219c4318139034e17fc0498d8889f7005482740938272069c2ff80af0cba024c433860309f517fe057865d0386024c2ff80eb182d180e0578139034e219c34f86028d8b449c5e4469f8d3e2eb41a588db15d91a7e9968bac8c0702bc32e809319d50bee1a58ae483871e7c98640939c0a0fec04941a7815e219c4318139034e070c17d80af10ce180c34f8b0a8c0702bc43386030d432cd434fcb9f1759180e057886310ce10f42ff80cd007e0cfc301869f104a0bcc1de8cf50d8a241234fc0af10c6219c0d3833f175a2c82301c33f1bb917fe057865d18ae30442ef869f203e127a21ec43d0ba32c1458588db160510f621e84fb965e1744596443d89f60cfc19441c3827202bc4318867034e070c17dcb2517262d6c5878b39104a0cfc74b82619f722da20e1c139015e19740e18f3904c22c0c6b18b0084c302bc4318867034e197479c8261087a2cb2130d02f067e3544057865d1c0a0eec3cb803f04c202bc32e8f391c3e36e20e1c0af03862c1458188671805070e057813910ce218c0d38ecf03862cb45cf82979f722cba0e1d02f067e02bc32e8e0507761e5c01f81c30fd62c6c130ce611bfe241437b8c931c25070e19f80af0cba38141dd8797007e2c647308a1b120a35520d3c0af0cba2fac0e18bdd223600540088a27003a1be4350413f82e2051c4664139815e197409c8261027e069c67f8856834f069c5b38b590b8a04e409f930b170a17fc63f41a784c202bc32e8139027e4c2c015829705f6069c057865d052e12e409c813f26162d947938b68852f04e409f930b034e00fc2ff8d8316d1069e13080af0cba04e409f930b0056069c14b82fb8f264b4c42e42c9819e0c8436e85a6852f02bc32e81a7097204e409f930b052e0b242e28bcd027204fc0d3930b052e0b24057865d09723ee419e8f2715ed0b26057865d097223c45ad4297815e197425c8b571616171499241a784c202bc32e8139027e4c2c0158525173a43b401f85ef034e0c4c42b85ff0eda15042a582fb0d6e0a5c3078dd71382270c4dd89c7129a25fc21f88890c060b242bb85c50b1e22845e4830115ed0b2635b803f14022a145228b19165a2d6c5d182c91a6d180e7dc84399746457217dcb57166a2e1c2e2933110320d5456c8d63189610e45a341a7a4c6282a09fc139034e02bc32e813f18aa31dc60b413f8272069c057813f16ce180c1388d49161a2d642e28f9c827f069c09c82fb0b3202bc09f85568b3302bc32e84b904e2277a2abc9b51a922cba09fc0af034e0ecc32e82611806352409f43b39366352459642fb973a098409c81a7015e197417d855704e20ecc42b4557815e19742ab90ed0b322d4458d8b0507260bcc1de86c5067e248c20e888b1b72067455b85d30ab22d02362c0af0cba42c22ccc0af0cba102c2ab8c030b3104fe00a8013027d16664d99011224e172c0d98559167d155e3d4885685f72e741308139007e069c057865d10ae216c3c683bb05f626d458d8b6904e2062c1c98b051c520cfc6dc8dff1382271c2df91270dee1c1c68f88890ae61abc5698e131bfa44cc0f882c503da4d3a17dc1a70272098417d80af0cba216c2ab8271117a400c09f45578b8a33ba17dc0af0cba215c3c6885b081626cc17d8b5b160640440c88195031637fc2df91270e0e15cc90d86af15a201048a7863501920452130c139034e02bc32e92910b32098462a8857182e2fdc89f85471822178495242618aae069c09c8261015e197436285ff1f4e2ce2362c139015e19742ab81a725223e9c4ef4557834e04e413080af0cba166494885570bfe2d6c5b487eb161d155e4da89b30fd635aa226c7530eaa2242130c261015e19742cc844d1f4e1ec42ab8b2f0ba3236c59a444d815e1974130844d0b330fd442d444d88161ec42ab8329067e2c142e28fca86533ee45d68b64852f02bc32e85470c09098694880af0cba4c2c42d89b5136635ac00a801100260f942e28db9136104e65ce81a7015e197443188670b3211341308b8d052e1b1459b80af0cba3ce44f190e5182e36e463b818f02722c346088daf21990a5e0578863171a1134433865d027a04ec60b85d10ede0a5a130c599034e098419446c589ca305c6258882887b358c5954329889a02bc43388630cba1b1401584e5182e33fc21e8de11f2e220c2df85df0d3e01148d5854318220ca419582e90df71bec8ce4883815e19748b48f0c8d8b113405788670cba278c60b8c77031e04e462b8c110b7e17848668daf212d09862cc844d015e219c43181a70cba04f409d8c170ede098424786c516562ce46b18b2c8d8b1664057865d034e113409d8c17027a1dbc130848f0ba22e7443186c516b62d2c2e988828edf)) (q (ReplayFast.packedGroup 6 0x1f663c287170fb21bba795c75f0ada1f723eccf0d1c2e0b8c16c82df0e2e0804119823516262cf46dc87850fb21d143ee850f1e533ca475a47d98b7e393c3ec81af0d661ad47aa819702d2044c8934e178e2e1e1470b4bfda1120f8c2234bf39e522ff453d908907c62fca794c8d1206d3c9e0de85e508053c3610387171cc937d65c18d371bea25344e08d4e9db31e443c7803c9daf3d542de4ecd8112021c3cc90869bb712446ed4e39888a112471c918e9d57219c9844367a69e0d9a74bc78d1dcd3a1e431866310b939862f280410039384e2bc90289c0f022c60689e69bc306cc3564ddd967a024c5984dd787f60ff4811803c937b2ac41a88ae6838b010474f80e3137a06340e24dd183320c9a5fbd319146e081c5d58bf7032a0cc26e6c5d72339365e0498d970e8e1d1481e8067206d365e04987630eca40dc81e874c9b1f00c40198c6714690ab642182ad108d362630c83bb02f611142fc838f11ee27147d24c4386c6310a6c1c5c90d1d35ee01e86671ea5212e1fe803c9093212c3f488489ae7190467d4d6b8eaa0ea470c4d558ea6313a6a8d3430b19289e4168f4693331bfc40e4969807e0d2c79044fb8eda35ea01ec96909f500de6be868e803b15bc39084ca802325a400a8013002200dc03c8d51133200f4513801d0dfe0b8c6aa824d066e206a6aac03d0e3a007201ec013002a004401e807905f935460098015002200f401b80791aa23f5c00e4d5185c615bc39082490d9a131a00eca27002a004c008801d12d22f22693c2e30e42373260fc8451d063c024dac80913ce192c74349af878e0ce417589aa92d3004c00880150b7e349c0098011002a3efc4da44fb903213ec6a889de89f7467437b8337002a004c008803700f226bc5138bc90e0213ec60f8968935f0cdc00a801300223ff46aa89691e320cf464d89ae9aab3a5478c4d5186963c6269ec7110de116062c086bd12b5314e2ef8c529a6f438c5af4d319b1e2c9c1798b1081bb038406e8cbd007133fe2d9819725bd33e697b92df032e16e267ad0650de533be02087c90f9613343658cd299d7325c77380e1217d32ce3fd8351061528de5d58499040e1c4c96d93191ede4b946d78f45256126a62ec85790c22206480a858e837f1aac3598165037d1d6e2a584ca8bf714fc9704467a3ea26a2181c093160e2cc45ba8b730f0e28da0a9ca8d01262a92003cc33182a208c2bc8fa5106a163414181530a16223443f8055115a24cc4ca8467000e03041818cb313c2256a003c00708d9119e60a85790b1a142c411892b08ce1d6c65980c1013e02744ad87290bf532ce60a858d0a1615f44d988729927190c31e8b1301262c1a63fc25506e531de75a8785206e1d12635d07f1ff9318e2a289a09897483c5884c1796c615dc5aa4c118c8631bc6068eb69807192c75b4beb9db2024c45e4bcd87760e1453148bd979a22f45a84a639dae298c8ad4bdd960e0f1c5984bcd917a37425d9cb3b0c322cb25d2ca631c252e7697a8cb2971b41845cb906f10852a6e1018a9a94bf3d8c7d78386947f2cf457d8b1303aa2e5a50dce2316ee2e043088b5c94173a7c198832f0cca198403d49e38cc2401a4f0c6bd0eb526ce177875b13631afc4ad49ab87463caa4d3d2dd09e926860cb867a91e3220449d85771d86168c45a8007090d102679d91da807701041b18883081216fc2f185e5007510262659255091a42ca01dc03b07de4baa01dcf3b0f9e01043b083bb018e0d8c441803f007641ec0d8819507c606640c8807f022640bc20480d90166092c03481f108ea1b3c2638f7108f240b471288f1120a25544e692f914be43dc18e403b9e761f3c0208761018e0d8c44189a1098e119423a80690076092c20483e301e23cdc4d589b509f61ffc3118d5d0c8624fa01dc07901b200ea4d0c7cf06c601043758bf7049a092c1f182dd08111f3e6398bab07d22fda204c1e10f9e00fc02087610776031c1b18883205e10240d88195022602cc03f80c500d20edc225822b0d9203e486c876d25ce410c2748e251342305447d830d067a2a8c34f8b089343273442590f7103123c6712803f182a30cc886936914be1a7c4e78b5116a6255c1a947cf818e01041b18883085e093403c925507de17944354761891a372a063c04106c6220c17180c719a601e40f6804105c60d8c0638cd304021d840d88cc1110601a406c8f75091a11c426387cf09c2112c0ca816702251f3e3e7852c81b30d8c06280d88ec301942b5847518fa4bbc263446f88de005424487608cff0d8c0208ba5049919ee33d80930cfd233633a85b48217024c085469f917a1a7c2c748bd8af215dc5b04883840a0b5c126476f89221d862af84c68d3f388c3088b768cbb022404282d7049a01ec22040d981b206c470845ff9b6e081c79445c78a82153435945998af22de221ec5b701c2305a1d9c3a3078e3e2c79089c717ce347c44483091f7a33e2138cd1f1e41069e57e8aa715c505d60ba8173063d04e61a28818815f2cbc2e28b2c812704e4057865d01263d4c09c8093076602bc32e81a724a602bc32e933b1a9213ea0d3c13901260ecc0d380af0cba3e5413888570f0e13ea0d3c0af0cba35cc0d392530879155e3b08a3f0fbd10f65ad8b69170e2ecc58743b38272024c057865d0f6235cc0d385c70b3210f47a185571a92) (ReplayFast.packedGroup 6 0xe3c08f838881b708ec56b8e2d1c6e0f7c19b8ac706a22aa47478ad30b92147c06d854f23863664196803d1db208348f584970b621bb22a7c3371c5a2b1c1a88aa91c6e0f7c06d823b15ae3a3c56985c90bf62b5456c86790a9e09ac0ee86728a9f38dc71683df0bf6147c11d8ac706a22aa419b854f23d519e615b82690ce70ccc6958adb019a2b8441687791369153e56c8ad715aa3a3c56985c904260ccc69580cd01be2b8433c89cb007a20a45678565091226d43b687790a9e13b456d45fb84762b1c1a88aa91c6e38b419b803f01261f4456583df0bf6036e06d832e8bf708ec56b80931c5a38dc01f8ac70fa22b2c1ef833706a22aa47478ad30b92147c33988a321ae0e1409a813b13b631f46018e07238636b4170825f007a3b648f592e30d8617ec3f04e07a33a042c56c86ff0d9e2b3c238832d1c1a01fa6d6d1c3065a083413748a384762b5c0498ae11c5a38dc01f8ac70fa22b2c1ef833706a22aa47478ad30b920cf41c78adf103e2b4c3218a6d145a2b444518623107227044dd8dad138919ce11d8ad701262b847168e37007e2b1c3e88acb07be0cdc1a88aa91d1e2b4c32185c9067a29b4516860f15be207c339838f107227044dd89c515a2228c6d6c94d12ae304c29b89790afa3b0c1568ff30d1d19ce71b823b007e2b1c04987d1159638b41ef896f066e0d445548e8f15a62b5c1c289db1b5a14745688673202d36b671b8e2d047600fc04987d11596435c09a863892df148402b896e980737b48fa91ea8a3f08ec56b83371c5a38dc56383511552147c049803f1c0e1f445658e8f15a6172456e8bc915b2470c6cc8bd1065a00f406d820d1a724b54567451f807e2b1c7038e8f15ae2b54569863d0b9200fc5638e070a3e300c56f4c779f7e2162601c9c112ee184c411868f1072353c0ce838f1fea2b2a28fc5c9007e255c1a6ce73004d08ee01f8ac71c6e0cdc7168351067a300c56f886915ba219c57080a31596381c55481bd1fea0e3c1d79089076236645e8832d01b607c428f814118ee2b6c71489c1137625fc6098d070c7608ec03f820d15b21be41a64c77a2664634196803d1dfa3f4a28fc38d03ba0adc109929323d600f4860849709c6158463b854f0a3e36b27fac4411fd60a141c24feba1360cb2601caa9037a2b1c01f8c031c0e1124222828f213600fc1968e0787d60f7c5708c6581462b2a601caa9037a300c56f860f0fda00fc5688ff5007a159c63280cd01c62b4c703806700c60b8431b844b0892024c1c7805707762b847fb84529c0f171456f913315aa381c222838f02d63e941db89c112ae279c5458ae10c761e4c61a4e0787760fac7038ae098cb2aa40de87ed1fea00f42b38c030c1e2b1c01f8adf1fd6111422583bb07d60f7c1708ae1159631948998d4f15aa26ec609808b108e2b4c31d923c9fd72b7c55481bd0fda3fd401e85671806183c01f838f00ae3fac1dd83eb084a2b848478ff78eda2a3a7f5c16b155206f47f584489feb2aa460181bd07d2037c222844902d63fae1478ff4980706f43f68ac7180600f41f480df088a11241478feb0bca292c08981671feb2f441db4feb837a3f9c84e4c0395be06f44f48a6d007e159c7f286b50d622b3c2df85e10c76196c3338ad311462b4456a8ae120c2186460189671382273c2fc85f71072313c04582ad0a0205ec74e4c03807e25344ab858d180612a48ce47ed85b61fb27edc5eb1a923f6a7f2c1bd0bca1ad267accf50dd93f6e333803c9cb32bb472c864301262bea689cfdb1a253f5e5998b831ac22c7a501c4b1140519a633386689f7f153433d46698cd200f27dec5491f5f065c01e4fa786c2433a3c4c7890f1600f27d1c8d119693d767ae883486cf1c841b345158e8e1d3428a84f29f3b0d7463a406187e201827ccc38b070a06442034f758ee63f627b7c3f907ee00f233bc677007925be1c3896f02be01a27b5c2eb25692fb680f8bed00fd2e365c68b889ea732c452f4d0d9a1a1ee275ec26b0715244e91b875d25924bc43a28747007a244c75e8bed02d241527a3c78107a62fea7a0c6131eba382a79bc86924b53ca61f783ed00791c2617480850e113b1624c8e4d8b6a198467fc5b919fe16d20c4c1890d59385e56085d516b531de86087451f1a138c01e47db8e221f6697b92de8d3b145481b869c8ebf2d143208b4e8d530f8c1c2408387c600f2040c71705c6091a03fc07f0106020401e469d8e7a1bb20d7c75d0f0a1c5c34e8f0d16263ffc59e87dd035e1d147728ee71b6636e234ec1af10de1d7438b82e3046a06bc7868b130f0a1f84376853d0ae2031c7738ac516da0d146b742358f0a1d7c3f0850f0e8906be38b87850fb206bc11a875f0ada1f8211ac7d9035e1c5c54b875d046910ae097860a846b1e143f086a30d36159c01e8ec518ed06be7868b1310d22cf419f87170fb61f5c16f82d908561a74354823500d206bc0dc803d158a32646b78b6c846b0b6438b87851cca1bb411a87450a22139c96e84cd007a12740c485b688570b6416f8785085601a470b8e4d0079385e3c287170dde021c16f8785085601a416c8f0d16262cf419f8717040208d43a285130a22139c37688190b7e1ab42668f55093910ae16f87170f0a01942158f290e8910ae16c803d0856019438b8c768fb31c5c3c28e1705b21f6401e85671ed5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c845ab8b8916ca15dc2e288151ac61c1c5a38ad9174e0efc55383510376270455e894d12ae17942018dcf019a02cc2d3859108f211945ea42c3812644cc05185ef0df20b0c30146c1a61e2912301c09307372d7c8028b6c85871be4341874f05860e6c87342c38ee61be44e189bb1346304c5e487bd108616fc89385510c760b0a1cdc6f90c061d3c41a839b154e1b043158aea8d831be40a28aed0e821b048028a848e83401450046c1a00a3c4233ec01304161d74322c1df04c30ca45d68b5683bf09845ad40138eca44cc7b891ab0cb2004c30484f1026704cc03f40a3999e294c593401384161d9489986a701263dc43b1875d235619648c688d10e82182400981591dda21b40ef80a2894307a48b640a38cb2182400d8093007e099c53785e1254616d435684b721d60cdc1b1910101462eb45c540a381463bbc56540a381462b8c563913515e5099e2db85bd0bbe127a0efc2090d92077a105c64504ce13bc39e84a10026082c36086ee8943099c3b288d084cf191400b876522661a9c8d5826709421d3453d867d010e196c812467d80364242250c6450f321284009426784ce4c12322c7652266191403f901f242213c498286c125e51916049876522661a9c7b8874f003204cc304918d0c1618ec32c865f0e7a00f436092df207e11e424e8645007e26b441e85c51f723adc19b90f7173e38b44aa8957110630cc4e78041034e19f4925483d96322bac5af8dad107926b65768b6d160a2c6c1e8883d87324b3a353cdab1ee204d404986a70cb2197c32d803d00c220f45b690f711e33ee45af483d9b561a9c32f865b1ee204d43b29133007a182c3b182b92112018432c803f0c76402476746a79d3a024c3ae886b1b5618ec3b28f710ec61d3c01f89ad0d4e20f49678b9520fa2e0c69686f90e0e20645c58ae121ee3f348c8483d807e024c31d874f107a23c487b881f108e27346198c4f10f2451c62548f1807e18ec09a80930e9e26247389191253a207c423860f192120f609a8ef703320e3c15c803d18721bd2353cf71026a0eec77b86a68deb2e6440c46a78eba1d8c7b887651b5618ec049886b1d3a26b401f874f0dea26ec4e28c1312f21a9c57b8afb15e2207c31185cf1a5a2d1442146f5906e386441e8d3717b51a9e3ae87631ee21d946d5863b012621ac74e89ad028a1d3c35386f5172a2e0c4dc8b8a8deb00fc40f8e191376304c42188f11b8e254c37a48f186960cf476491c720d51a9e1dd803f0c7623c440f8e19138226ec4e28957182625e4421876d0d4d23c6049907d10323a5419b90f71b6e2b82353cf6d007e207c42182ad0d4e29745bf91e10b9e4d6c3478ecb02ee35f2353c6a71ac61dd447886230b9e34b45a2c7b50d1923c63688f6d007e29445a28f2317322ea45b19357067a05fc47849ad807e04d4049874f16b62bac5af881f201226b41dd90151c3226ec6098ca50eda1dcc3a68b5704d22d541dd809316be3c2455a9019165a0d2c1e38ca310322c0c5a88ed323cd406684480f1036e0b9c2235015826a3bda4d6c09316be2bac01f92cf07462cb48e380f1135a1c1c5685011a3b2432460050098e9e1d041c6838b07760e3c9674e9d9b563dc43b18b8116ba3a7457c4dbb9b762c4274ec13513e62c444c48e71167630e41a592729ce304d4030803d1ca60fcc0b5838d0e8210aa6d5cf71026a1d946d5800b1d7936ae7b8813518461d945f68dab00fe015c0b492e89b572fb4277860d02be04f403484df00fd14de2bb85c50a6d0d362f285e316fe0d345b44d8388e24c4a63dc1bd0bca1ab263ac03d0f32260a4f1c5df13c52a0e3fd85cf0b1d1a7e2cb86830c7a31ec738452d950614b2243c5c9007e3adc6cd8d830d1a3bfc0d48529119224d4243434d96b617243418597081600fc07a8b931b56024c5ba869f0c7a25547618819019a0cdc9b18b0f18ea0d3457b4dab8d0636ac8f08cf31726165c7798b5b094a172401f80f5153a29745ca8e711a5a20649b18e9d129226ec2c78839060a2bda74ecc13191214dc6668847055a3adc007817f0db223c26d5c6830b2e179a505c0e3141533ce5c9882320a231ee0498b74869b0d34592427184e23f7a2e1c9cd108d15562e186430c4635744a48c15129a304c4ba89c1108e0ab42aa883919e63a7201bc643129230544a68c130a6e25d40a78dab055a00da34fcb5b16ea2e4c5bf8613153a297450c8c15000e1a7a184cc7b0611401e0cc92eaa007306466a4ee196f63b845c14ff995ce0f1c57d4c939612324c5824ff589321bb27f9cb37104e2cf277acaf5104e2bea628cc511dea2e3a1d9c2eb068e202c1d94fbf96be2d5c403912e9e9719d482f4ef5905a2dda739c79d0f3e00f2703c641186d2f6626c8bd89b5b3d2c5af4c03810e02143d748af96620f0c58e40b1816201fa451c3ef088d19e60af838681cb2ca41768afa8073039401c45998b322d7a339c2bf05621f7a2fdc54d19fd153e0de88690895147e1368fda8477015c22540db84762b1c1a88aa9067a0d2c71b8e2d066e00fc2fd8ad501b62b2c3e883eb1dea2b5c01f85c915be0d362bf863d1062184c5dd8d4f138226ec4ab8929004e22bc2fc40db8bf62b5411d8ad7158e0d445548e371c5a0cdc01f83df1d1e2b4c2e4863d0afe036c56f86130a3e25541a6451f904630cc49588390bf2) (q (ReplayFast.packedGroup 6 0x2c6c2e28e5f05f72c5417d88189cbf2bf458d85c51b5a2b2c74a8ae49c732ca457e89f514f228e458a8a6304e136ee57e8a0b0d9136ae0de835f089136a63908d8a92cb2c9c0518093148514e629c82a1113124be40c8bad12ca2c822aec46d125e15726c4c3eb17e70d742214965a4de3ce493784931632175455787db002319940708c52801720fc05185c50aee36a401f86c915fa0eec00585250ca6322c4218b210eda1dd43bd8819233a2c9459183370dee155c75a8f2b065a470c0348bf312c9002e0058da9081629e451c8dab1235002e41f80a30aee36a432a8fb9066e05bc1dd8b270d922bf4572924b069e06f45658d89088a112471c87ef00222c74147865b001536ae1dd883f014636a401f86c9055a18ec3258b1d1f720cdc92581bd088a112471c828f001536a658a82fb1315369e1e58da893173ee458c426d8d922bf4136866910b6215c1fe879312c91b2658c8b1f15fa36ac36485cf19a22b92364cae5155e173c40c919d06961bdc58a8d991b5a2c849b086ff05c62c5c669934b00821b24366898b0aca369c2634dad8f9e335a6d5cacb1b560d3c5724007982a001c7454dab900a2c7a6bdc3610bc607126b3c66910b5351e5538c7f9eb6281a1e6c2f310f621dc44e83cd18fd04ae2ef8e4c807300e409580b09a6f178474f4d23903e359a407c80f251109c619c82709823170460849af901626ba233c09308cd333e01f92049923202c6914bd381262f4a4ccc5cb13312e961898ba489cb064c272481185d6204263ac5d323392ec64038f74975320ac7a348bb91762e7a5c6c2b526a52d1609b92fc8d2f170434b43cf90123f6209ec09320f904c604983ce80ff04c403f412b825601fa09bc13700fd03a6074807e818b031403f40c9827a01fa00cc0190191050600c8140802f005c0a040ed802e03b2077c01701dd294e55a8ab91f4a2b0a4decbb3166126b60f48245048e1c7c0224953833a1ab2499cbad22ba1c0456e423b8eba2e4c5c486f90476243659d932f22b90b9e331887084771d745c98b890df243a45ae875d121a2e4c5c486f9007e03643b28f710ec606ec11d8867172e44dc2ea85d315862d341738dc70ce22c42173c5e11a36038c5e88041220d08ee0dd8b5d17262e2437c803f1266418411d8bc90baa2b0c5c4893320de2e5c0dd8b930e9e178417386af0d6a18ec2a88d4717190b9e1dd805702be05a422384451d4e0d8c78f82e704d2486211dd06f172e2d745c986f90e9e44dc5fd85d50ba627445618b4d1346371c3de87bf066e1544162823b1fc924ce73b8f832395070e04480850cf6070a486c75d1cbd23464338f951fb5233e0208bb0916b19340698a8a907b2d744118b52902b2ddc5c0863d16d51ed60d488cf12651d0697d8b968e133fe4571467d8036128a301cf9507fa35ea1adc0b317bd0ba669b8b8282c31c4c3e78a3682b74c1c63a40d982b6024c3ae80130d4e028c7b881450e9e00fc06c8af715f62be45788ae514622bac53887d110f2188c2e789530e2626ec4e28c1312f234b46b18f511c7e31145748899121a0584555804105d22b8c6dc8bc71afa1ed434a42e9866e0864189820706b64c1c20582e882c3222c1a28ae715c63b341039307247e3c6206cc09300261d7401f815b0d4e028c06c8b9717022d7488285cf0e2636ec5d58c73260e152c01e816106ff3db45614161975611e4103836117ee2dac60883bb1f4d0366049801302b61a9c06c8b2916322c7c937935b12a634b474a8b15066e0cf437b8acb0c062bf206cc093002600fc0ad87d10e260dfc06c8a1710324674668917106961c1410389bd15664c1c91f8c7481b3056c01f809300261f44389875d01b216fc8f38b9900823c8c2498799255d03660ad803f0126004c3e8837f0e261d3c35380a30eba46544e289791376304c7b88819233a0cdc19e834b0e0a05843018b13067a0cdc3018b09241e00fc7a88ecb01b1058657f8b2b18e6081c02092db0e11036601f8e3f06960cf419b80f5028a180c5d08a351d9a01046be8883177600f464980d901c20582301c7cf1b6d0dfe38980130eba2dfc5ad8f0913e6173c9ad8ac1161e2ce43e7820725b64c1c7d3803c82b7024c3ae80130d4e028c7b887630e9e00fc0ad8a5d153a2e4c5ca8b7f170e2c9457b8b5b23c2440455389f30b9e4d6c69689c1137627147b68b0f16724ccc4a68957182625e456081b7069a01042be8f471c7e3b2c68d88b5001e2da20adc15b142e2f241bf43bf942e2f221bfcabd19a22bca0adc03f01461d3c07a815b16422d5c5c48b8b14aa2a548ba8b7b15e6454c43c85cf13e634b44e089bb077e2c2c382894d12ae304c0db8b470afa3d446228e3f008222d40078b650bc6346a0adc6f902b62e0c6968b5e82b7180c37c886b007e028c3a7874106fe0eec33e833706c61f440ad8fbe86ff1dcc01f884506fe27348cd8c3317922a9c68791608e831dcc37c803f230a20dc6e089bb18262f2442186871fad19f63a781b701fa1114162838f1f01180e37c90e885872dec7848abc841744cc7d140138026024c105803f0eba1a9c0518f710e9e19f41618b9316b62e1c5928b691de617148808af7154e0d2c1a882ed13822ce45608957114206ec8ce86d52666169c2f280cd08050b0e33e83370026082c01f875d0d4e3dc43b2874f0586) (ReplayFast.packedGroup 6 0x8bc056802a845f032c00c8a5b065d02b60498afb20aa042c11581690cb614fc0568c7d1cc902b6049903a805708ac04383df015a024c57d9055263205a419b860d0056144c2a1806905ba07b49a2832b0b7a0d4495e910e8457024c57d9055066e24bc8c890f706a22b146cc822f08620b8c290822b0fc2146431c816b02ca057c2208dbb0a7614fc306422b8126464457d905508620b8c19b892f21ee0d445628d99045e14848f68b830f1208ac6cf8cbb0662410c6dd88550a8e2382115c09315f64154497822f066e0d44562919121ee366421885211d621b3c0f48efd0a9a151c2a5860d177a04cc8cf822b065d1486171913310d24d147ff89a51df910c6117809315f60d4456290f7232241544978b5f066e40ec8999051254d08be0498afb06a22b148c8905521ee24bc6d6833701b2015c2908b91045e44cc7b28f3b221d08be5af8b97007e2e0c81d86390b9e0b8c0b2844107be1f3c8ce8b2917161bfc35b8b4f1e3a346c5f5422b81262bec82a833703da08ac117913300d2044c81d8431230541561a78ae0a0a31b0c0498eb122663e5c0f68f3b05ba2db41238b4f200a081c37f8b8a9d6314742328093172e40ec31c82e302d605942208dbb07be2ca46fa80e31a3619ac7588cb8a09f1c3c085504381262d7c2e7935b167a173c69688051d2a3c2437b90f715c22b141ef8fcd05c60e145c586ff169e4d2c6698f3b03d209ba31fc7170215154e2a9863f0d1940f61f0917309d2420281dd033172a2e0c5af8d2d100a26e437b870717162b846d690f6a0672e0c81985cf16bd40ce59e935b15f540b617c889ea04b235c0f3502390fe2244462887b08a23e22215c16b02ce10ac27880b0a043470c8d8832ea033178476e4e3380364062647c35d14fe0cbc7958dbb1c6616f23dccc8f0f71407e5b9861916b115a62b484750999366e6cd85c108ca1a349338eb69fbb274c4bc89cf12ae25346cd85c1187e3f7477f857d252e39b280cc7470e96151c2795015870a0fcc1f8803ca027022404286809fd73adc4aa8c151a113d8642c8c89a076215a4f3c9491912279a6eecb310c262cea5f8cbf105721824305854500792fc609d8bf09a03022486e43a9875234047b04cff8b964ccc8ce4cbf8e3232fa60fc70110350d1e1f5835f037a36ac222828f1fd50b1e1a382c707921df460f4c978c7a190c6ee4a6f8186001493b447f88fe2caa0a1d2f3208e1f82076c4930e221bcc67a81dd0286325c79c85bd14de03b40ca8cff1d2e42b267fc03f0fa20e340054c9782861c4497b8cff0b7e425a0a1cc970bc6050a804cc970bc6124c0a1cf230e2203842da854d02853fe67d28aea9fb719a4947803c9fb32aac573888b15d53f5e30f88908ae7198c2da92d90ae53efe16091389aff2d5c6bf8abc9f4740fc5e14f93807e468263fcc7f1a9d001e30c80069dbb199476e4f8187964b027bad0131071346e2f180412696346c0d88e9f1c0600f233bc6750ced3d6e43482e31ea315bc82e4e458c3e39127a3c56707053b5e4318d8d124f19a442b43a7874e00fc6c28a8f13aa054449347d3836a21a43e9856d17f938ce2a485430c09340e4048e328de3340c7fa80e90de2083c76b47ad8afe184c3d685a29bab175c6ea438390ca0e0a795c66f0cd600f2753c7df134a1eba4bdc8691db225ec7534ef790d219843328ea79db200f416d87de93630bd44d84e7786c243823ecc5b90b6a03843ec40dd8932126c06e4e719db21f82732c2e30fc138e62f28fe69b770f9c1f4803c99970b840344bc38cd22172592cb25031e005a592d19f031e05024c5c8671995228e0da88a292d322e48a48668925f1c4c085400b95ca002c58b892f0dee1bfc3858b211596002c58b8b190ba620649ad833d162a36b457e492f9632002c63a8b1691b717845d743d9867a0bac1ec481790ca1e1c42c88570e8a151479445578f0a39942ab8a7a8dbf00fc7c945fb878e25a2005cae5001617ec38f8aca8d9319441e588468bf7002c37b826d869e4572005cae5164e17ec59086df12ca1b24136881716522c6c58c88db162a21a449789bb00163ee431d8fb3249524be2fd8b210dbe2c6c364826d11b62c5458c85c516523ee48ce924b0bca24ba005cc13007e211c995800a91b70d2c4c54817902e2c6a136c6c90dbe2c6c2fd8b211ce209b440bcb1911b62c92136c86304d91b2636f8b1b1ce21b2236fcea70bf62c845e189650bbe36ec40b8b29162a0c4c01f89f514f22c645728b271c721b7c93c48179b7639dc18985df0bf62c845e18b2915ca40bc59388171866371c497c6f90e022c9456588690ade0b8c3f3874f18fa313c0dd860f1fcd205e58c8e770bbe25945e18b29102e45747b6892f07761c045578b2515963bb60de8869188536ee2ef8eed066e36ec9254eed95fa177c2fd8b2116323bb45724a0b86be282a776d15d1eda1c045578acb1d9f0d845054ec987463e925e1cbc31d4e198c2da85b72002219c4318b15164a1be47648afd1d3e2abc766c35717593b264338dff16293a9e3648e771cbf49bc40c4bc38b7e177c2f186c902722aba2fdce5f02561b247538b251d9231a424985fb17853b262f18aaf068a24ba753ce5f02561b2458f8ceb155e176409c412b892604aa72fce5f1cee3a764c58b1a9cef0cf45724e7196324cac5724e5f9632))) (q (ReplayFast.packedGroup 6 0x209402a883906da00fc88080b3066e47846fd81bd1eca24bc5b4834d169636b467f8b86869b0d346e741d78d063c42014c3c1186601543d8882514e60e647148839122200fc0eb839d16be245431c814b216a34440e5802911d118e60118c33154e20941cc88390a1a29cc71484bf12220bb443f889510aa231446b88ed12b6079c68880a70f390e760eb8023007e30cc5538825073220e42868a731c5212fc48888fb05da14c41ce8895117e239446b8d110c720c2c1a781e7000a1e760e5918a8c7330cc4128531073220e4553891105da162405c895b025205ec31c41d7807e30cc412839900aa20e4553850d14e638a425f891111f60bb46c0830f066e0d3c1a8802102aa036c43f88951122231445688ed14de162405c895b0c720eec0eb8a6521ee36dc5118b8a83af0f4c1ea81d71f5918e65038fed0c72075a1e0cc33104a0e6402a87b110722a9c2868a731c5212fc48888fb05da3e9430f8b5f1402291443f8895112200fc45688ed122a01d46c0830f06a229ba03acc33104a0e6441c861f154e143425f891105da23ac4ca4055897e244447d8c33104a0e64176809300aa1e7455388390a1a00fc65d8e89180e0c2c71e828110fe225446288d711da26f46fd8e291a22027403a81290bea256c7778f6880eb01d41e087c1140d37ee5ba8fa516b53446412839905da0dd485a82a50f8132ee412839910720d2c4de499590aa256a3cec9dd197626544338c571a921e7401e49958732209461989950126344265dc399104a30cc4ca80931976344680f8838997727744338f42936705ac2a086b0932b0e646198e29104a26544d9883a93ff0e7c5e149b380aa024c5ba861916b5265601f8055073230cc7148a1914ba024c5ba82ed097e20943a988e112b615e45ad450b897e30cc4128399154e20e430f8d11089901564ee8093097e23ec619882507320bb43d88aa710721d3c2868cbb0a161d5401f89ff1d12301c1858e3d089a01544ca89b31bf629347d28a449bf720941768d1116a6162405c8dd19e5e256a4d9c7550a1a209400189b31a2216245a949ff90c60cdc1a780db05c61c747a387df0f2a00f41f789fe9a23143425f8911104a0e6417688e111d6256a65dcd11197630cc412839910722a9c28689dd10c61ec425f891111f60bb401f834b19ca256c744830b1c7a0ea40e688911fc23ea435e872b06e60de41dd83bd013a21ec52a8a350f1a1c3c7d14d11873220946198839012626f2470c8250d7e1d544704cbb986620941cc8839012626f46198825073220e4553850d13ba1a0c25f891111f60bb41a58ce51d120c2c71e82810b123c444488a4511d5318622188cb01f9315e42c885707da19a25e6c7870e8d142e4ee88630f62024c25f892b11f630cc60a88250732142c28f901f16e628545868b5910760cf42bc8ec11a22301c55f8281037a3f8409585010b1a17dc872863b0ab12ef638e8ffe8f8b1e4c3e24a258e3a0b8c1ae824e93bb024c61988250732286c41c48e19222318439588e091d717d475281cb21692386090837890ab0a0485e8f688ed34bdc803463980ea04a225fc4bf150907060e08ccc8a1735243c48f43124d12fe6198d4f0c322a343118a9111f60e641768f6d14d212fc2bb858915120c2c7cb833d14e912fe25f8a6d05da0e6430c8f6d14d230cc553874f151a188c54888fb182a142c05c830b061e0cf40f08a751f2e24bc54486cf0b8a3aca285c03f104a0bb44ad8c33154e01b403580491222142c46188e90252075c85a450b807e2094176895b14da28944ee804b11f60e6446a8f691b02339419e8a7d14ea142c43d86bb0a11142e35c8509a1862a5225fcc330c32054c553803f00da01ac024891111f620941cc82ed069e011c1858a071fda02e42c4812912b6231447581d68257142c284883a81db0b6c43481bd0a9e112402b90d0805704ac0498b5f01da00ac7dc8b6d1f2e2b14098c5d5103104ae0498b83005604aa076c09301da042c5cb809301da2e2c0158131175a2e52098c09315f6024c5af8093026212fc5c1802b100912fe0158093226621a4170876916be1f9c2b78b4f035f174c40c413181262c4c0768b8b0056183c59e83a316be3db44028ac5170644cc3b4813103c21b3c7dc8b6d0cb217842da8c5708ba49240708cb922fe30bc01e931122ba34043808ae082631da41758093176e0c247008b291bf6368437f9239246e4bc409885c5169e00f47d58dd116d903b604981af01da40ca095c80516bd03b604981af00562d7c0958ae11cde2d3c076828b9f722db2095c09316be2bec7b68ac50c6644cc015871303da0a2c3678fb916da04ac2f08ec508ed0a2e0498afb16be06bc5898b97226600fc59e860f01b2015c1459099179a4d6c44285d3026217140668b4f18a62db2218c045097d06be04981af158a2bec115cf6d16bd06be049802b035e2b845af8431209e08ac049802b226621a417087690fce15bc290ce6f169d10c6049802b1dde2e520d7c71301262d7c0d78b95207644cc79d8d63169d06be38983630056024c0d782e3045644cc43481bd03da1da422486cf223a1482115c093015b2d7c4028b828057024c87b802b045605a419b8093198e32c4117885523223de46dd402b845605a40498337198e08bc8c88dbb01262bec82a931923220cdc1158169198e) (q (ReplayFast.packedGroup 6 0x3fec233402996da172c4978b5f233a20646688d630dfe464487b8ac5172a2e2c3e78638800b23ec02a8075000a41540148ec116bd00a602c88fb07320bb402a8075000a2b8405081e31d5e00fc3e88029172a299401184bf125630cc60a882500b601744488ea512b602ec41d861916bd02ee4708fe080bb17bc434812b0c3a20ec2808b5f0b322f842fb858d0c76174c7d98b4e80b7016447d839905da015403a8005007e1f440148b9501420784619882516f2413c02d805d107618ac5af405d89f200ac434874f0ea61b3c5c88edf246e47d401e8b5f08ee197c7d98be080b7015403a88fb000a2b84014839905da415418580a11d5e00fc53284bf1866209402d883b16be008c44a8993111a078c75480b912b627840f2405b8142008c47d805500ea00145708eaf097e21fc462889511da22340148b9516f2413c02c803f0fa21a0c1cc82ed20aa0c2c0f18a65122220947888ea90172256c0f2879d0d722e4412d8b8b01b204a40b7897a80b3015403a803f000a1f4434188fb07320bb482a830b01422b840f18eaf14ca008c01484bf1866209459e8aa7107214340aa887f1fc225ac285805b0c5e1af4852400580aa01d410c814b000a01648c88588800b052c10c805500ea028401184bf122230cc412839905da0db45c18c0f154e20e4140850d10fe231405d805d000a072c8c4405980aa00a403a8b9505c621a402c833706a243dc1a68ac480b3015403a88fb07320bb418581d700aa00a403a8b950e3a0e6405081e111f60bb4185827b169e02cc43482e30296086401184bf122230540de83631dda09cc12383bb00f6281c0ca81cb04ee045c0f385bf0bc2235c5af8beb00b2225213dc2e30e42334c0ebd0c51589052e02a802900ea2e5448888fb186620941cc82ed107233740a58e3d17060dd41a8919121ee0eec31c8ac480eb30cc412827b0432075c298807484f700fc61988250732000c41c88fb1d3638dc324827b0b41075e61988250732000c41c88fb043201d471e834b165901d601f8c3300062a9c4128399107214340508281004612fc48882ed10fe231405d83d5078628f403a805d000a36fa05dc0a11222281c0e5805c80b702840118c33154e20941cc88390a1a0a0425f888d00aa0bb4285895b0fa23aa40eb400380b6102c48888fb186620941cc82ed107202ec00186290a62052c71e827b06ea036c1dd82e30f820f045aa400398662a9c4128399107214340508281007e008c25f891105da21fc44888c511aa0c1c3248219000601d402e800503960dcc1bc83d5025101760508c33154e0a0441283991072143425f802300b9000e00181e6860f02840118c33154e20941cc88390a1a0a0425f887f118a223405d803f00b62444176868310d206f413d88550b12256c06d8c430776281c7f681cb014e17d4788812900e23aa205dcc33154e20941cc88390a1a00fc02d80a1004600a425f88fb05da297448a807516ea02ec5bf839d0a62162442a830712b645ac7cb8ef2873b00a45ad40bb805230cc412839910721a0c8f0405b8142008c01484bf11f630cc412839905da016c01f8a5d15822454553883900ea0d447b680bb050214347848f1080b7016c6198825073220e41ce8b551e122ad21cec6231eda2aea02dc54700b61a0c47d8c33104a0e641b6883904f60e742d0ce3d0b110e76434833722e20e7406d4589807e209417684bf0142008c619839910722a9c286885512b60a0434188fb061616247888a4500e909ee0508c33154e0a0441283991072143401f8023005212fc48888fb05da011c1a78fed061638f47f0827b0b12168203ac0a118662a9c1408825073220e42868023097e01d47eb405b80b6151e37b904f18660e6452983511b8d016e2b3808710d202840f08c33104a0e641b68aa710721d3c30789a50fba0b842a685470a963cdc35586cf00d216fc2398475120222ac303805b233e16f2455cc3307323344529479d804218ac2c48dd1112108463c282108e57044c08b85e5149509ce0de82730a9d16862fa8f10873b0b8c6dd844918c206d47ad803d008a4aca1a6c639037a153c187cdbb0e3a09ce2b389a50fca272402b8f30814323ec1768399061e00846c08029097e24446198825154e20e42868155014209cc43f8fe1118a22b401f835112b61cac1b9837902f602741ce812884f730cc5538911104a0bb44ad80470e56281a139c8fb05da0e641878c33104a20e40aa8911154e09ec1bc809d1cba05ec3ce8619025223042c592bb0c460eec3aa827301420d346c08055097e0d3c672833d01b61c743e085a115762afc5298ab1246e3b7c105803c8b430eec412836d115618e459e89bd229628f42d08f0d1e2e2cbc64591989157188c1dd882517062df45288f0d1e2e45d41a48c8b22f91f061a780db067a1f023cec8fb05da0e641878825122230cc553827b06f2027472e817b077620e40aa834d1b020db41a78ce5067a0d4406d80c3114e22fc09485ef181e1e743e0cb0915fe3bb48b8479d956a2cb450d863985c60f064348daa814323ec1768399061e30cc412883902aa2a9c6c084bf12221624050863904f639741bc817b0bea04a446188ab078118e6050858902aa1434010887f115a0f061a880c2873b3e94061434d80520e6447d8d8106a22b0419e8b0f19ca2ce4176830f1866) (ReplayFast.packedGroup 6 0xe74532857f101a00cc01a895512b2256c002898105d628e43748a350eda3532006c8230b2e1714006861912aa30546198a31199233540028a3d145228e47ff82e307ca054c3c984e11df90e760098a4d0afe203401880350c9616ac4aa8c15186628c45228a610b8a20a430c8c411d16025e18288388027004c52885c9233a004c52885c90126299401a880d0062190c2d4803312b226044db8a5912ae273c04b8a5d246e0c1c37f8701148228b451888191e12328c19b833d145228f451a804105c6054c6dd8a252696076401e81b101be35d47088167045d0d362cb86c08027024c532880d0b2e00cc01a834d14ba272c5208a450b8a40140068c410e0225645168981136e29640098f5b06f328f41bac34b14610d362cb86f90d81025e01980350ee6025c37443078b620a062e28a4484f71c545ce425b96061714582422b8b7e30a42f941cb8ef2347422a89be825b2594521883116ed04ae8848b410ba62d4205dce5915e102361358263026e04b4273806880eb021404390151f3101be19a832f06c227ea036c7211ffd01ae2be80d113cd016e0d8904b080501666b8853d0fc9013664992f880971c148ae400380b220640018a9d009a1c14540804b152a016c534900900e9013602c915c8097072c001c0031509012635a80118b7e2062001c12b002229b438e80bb00060164037806d00d60134024804b1f72206454485d30baa2a0453490ef0926350c046820b85c6349c15f867e817702ec5408059035e2a120f3c5db103107964338572817702ec54a801114da302c54480591f722a120f1c0cd18a5075e390856f1b1619a46938f5b05c61e4c01e81b51146015c35840bb817604ac046c01114da072c3908a7d0ade2a8402c801114da023449289231242347c6198c13103245742df81d7154a218c6c5808f0cd229e4355860f1875075e0018a75007e0f1c6c286db1fbe29c2047c8631dae36343c98fda811b000c53a8059011e02342108dfd07760f1c53c8aa510c636346b341cb80b22eb454e415385c6054a05dc01114da075c54e872100b220642df81cb1522349c7ad8cef0175075e02c8bac8397004453682e30bae17645408a6902a70d8c4b1407f80fe01a206ac36301a9000e02c881900ea02ec095800314fa016401f801114da038c7cb8a8d203234dc31d86630cc22a9401e882925160eec79f90f28007000c0a94155837a0d742f2871f1e4e01046e78f3b01be15a4034816702d2197401e85631c0631ea001c00300eb01d45444003800604ae548812b02a7016440c400380d601b4025806f009201340088a6d06ba2fdc6a18aa1000600445368cdf14e20cbc196834901d203ac1018f5514d200f424a85b50bbe200c540400394e201640088a6d07760f7c1f58dbb14f22a940018bad139a2a7454f871d05c621a44d2875d153102ee02d8a68814315246dd405980b20282048c827108d01660488a9d00b22a44538833d14ea0554095919c81232a84538833d14ea0d44534805915220cdc05d8aa5103e02443218a89150a3f1c3118a790732054a048c059152229c41a88a69067a29d405d8aa50396023404881d70d25072e0088a6d0bae072c3908a8083af207c02c8a91067a29d41a88a6908160cdc01f801114da01bc036806b009a0124025897712ea25cc4ab8003182629e442388431f9a3f1c1ed8d43151224742e488b7233a1b6405241cb802229b42e485d71512346c5404153811a024441c89c512f21a54095c5cf150902ee0088a6d05c60234048883f10ca17ac6c481530c760e3c30988231a7e20e202cc12b00b202ea0a5c71d18f1016602c8a71069629f40a58a9d233a05560088a6d0df214220a5c33714e20d2c53e801114da0b8c434834c80b30164050ca7d069629c202cc0a100b22a02050c0a1025729d419e8a70814301d4544801114da028453480411d4502ee53480a186a229c203ac5c5150901763808dc680b71754542401180d601b4025806f009201340088d430e0245741a78a70802329c4542834f1dde2a740088e6f150100464028a911eda3ee45348a8900223b6479140598ba62a1202acf4f059500a602d80d900562bec01481e9125e1b3c5af8a1300ba3db465a8ac519c6334c79d82e3041640ea014cafb0176036401591f500522db49248afb00b62d7c6478b1321ee27cc40c8ec7170500a602c805516522bec002895500b6036401591f50b2e01d405086f70d9e11942048df500522d3a050c597233a44447e28db314b63c9c5a74075a3ea04cc09586090c762d7c90380b080b300ac06c8a1300aa2bec02d91f524d613a402c903b00ea1ffc85582d703da01a409980a10256182432c8b6d02962b141b1844900521a646e78b4e82970d446b7405981b2015493584e900b607b457d80d9005647d40348133025608ac5628059103243dc52d80b08257031405dcb5f1eda2b12050c1bb036e2e0c7848ac480bb424c6f987fe80b72b8402e8b950e0e016a03ad1670cbe182202ecae101b20154594803f213e1e143a38afb0fa209b443486f70aad016e1368afa80b32d7c09e85cf0ba617545c18b4f1f822b1202ac0d900aa440c7fd903d07c613bc3ff405580aa016481d405580ba016c89980c900aa43fc5f8405d875e2f4a02dc4f123ea45048994059805648dc96480550ffe13a41f1908080ab)))) (q (q (ReplayFast.packedGroup 6 0x355a1d6c003075914ce00680030a6516ae0068003127916a60068ea48b4300347f44599801a000c7504589800600347464573801a000c78b45478006003473a453580063c42286c00d1af9142e0068d228a1300340018e628a0b003443e4009801a0022280c00d10ed13e6006887a897f00344394467801a000c5dc4455801a000c44e44218006003444c43fd801a000c44043dd801a000c4494077801a000c03b43d5800622521e0c00311210ea60018bd6873b000c4464393801a39b21bcc003001a223a1bacb33192e2cba1a6c54d0d010c8e001800d140a2bb45698b2f16d60ecc58243218bca4cfa183d16f17150b3e39084c282b71c640ad40ed837a178c0768fe685031c1c3808b8680bf21947a5805e84fb3cf45b442298a0a156a113cb6b19522d720e2c1c515a63bbc5b441c59f724574568870716b503b62b788b901da02863308665007901ce0de8e3880bf217c01e400d948a00342338a288067199476c400d806628b4522800d14aa017c52e8d63148200bc5248fb906ea28f4861845480bf00cc5168a4500be29042e9881906f2003452a845500e31c5c1038ee30f9e3e9c76c405f801a29540198a2d0e2e2914017804114923ee41ba8a3d05c628c46608306806700cc5148a450baa0ea440c403380661c2c520870714ba0ea40068a55148a33ac7dc8a48806b3b64851403387524572018c4931e461c443d086f300be4b7a017c7190926178c3ec401390b2215c8558676801b00fc050800d149200cc01a828114ca07143d883c114520d34205839d14b21adc1c983bd146a00bc516836305c6004c48489810dd21b943b686f70dfe3ffc3f28e211482159479480fc805f00fc0398033005e01c401887010a6a2614471890b0452089c13e82cf11de2464191832105e60f721dec35f07d63a3a1c9c393075228b21c9c00d1492028422a80e3084217aa1a6ca3d06ea0e4c1a68a50872728f41e08a29038a0034524828114ca028433184d3011e28d451c83bd07250f061e083d514a20034524828114ca071483b84bf147a02841408a65038a0f0407a8093149a003452483bb09f228d41fe83f507f628e433b803d14c23c6c5288567002206fa27cc4bf01ea0c4c27c8a510bb2425a27cc0a1050229940e283c1097e00345248663011e28e41c9ca61006200fc01983231a3e24944828c33147a30ec6dc83930c1e16fc481841c897f02841408a65038a0034524803f097e13e47a58f2889f30034524808f147202841ce8a590d6e00cc01a8e870eda2984374897d000a28c225fc3c114a20f562ec8818873b1e1c1ce41c594ba1be40e28a2922ba0f061a88a30838b071451683a91265071652e83c114821be40068a490bc60a0453280a122ba0cdc1ea8a3501c6134c2db81c5084329fc33b43c194ba0a0453280a1001a292469c8a5109a60f0451a439d9f063ca442c4281873a28d41408a5d07830f045d6428188420a02233cf6d146110861ce8a35084229441e0834d869a2062210c39d146a00fc0508033006200d421083d50dee1c04516845508ce0c8c4848d1f1302273c4db8a590eba1f748858a6088cf0eec1e38eed147911561e08a3488430e742b78a410dfe28d41ead15d07830cf451843a9869e28c21cec39d14821bfc1d4919c873b0ea40068a490502038c2f183d513c60e7460f8a2d119e06cc1e0803c87b70d8464e43d58502003452485e3175e123c1ea8a2d06c20d246dd81c487ab0ea4140800d1492307c19b83551d1e36ec51e43a987520d3452843a985020ea42df800d1492038c4f183d51dba00f21eac2810b7e0ea41ce83c1a2ba1bdc37c870114ba4d2c51643a99482174c522439d866e003452480e30142278c1ce81b30cca046c35984b70b750e760068a4901c6028401e839d117623fc1588daa873b36ec1bc4281945228c466885d51489028651880a114ca0a0437c8a5d10c621945288a3d26b60d362e78a4485030a0451e828386964572140c0a114ca219452e886714a226e452240a1801a2924140915d233a0cdc1a58351067a16fc51e8a29146a3a3c74f80a1175d0a061408985121620fc01f800d14921bdc37c86ff0e0229745208a2d148a3db41a68a2910d2177c51e834b1d9e363a140c83f007e0034524803313ae00d44db828114b229741ce8c3311f60a0c37b86ff0e0229045168a61148a001451c83c1147a21bc1d183a91f4a1ba4526876d0cb2244a1e0ca5d107e21a41a6428380060e7447d8c33182a0a0452e8035006626dc01f89d70a6a1fc43fb8a61148a14c41d48a3d10d229442e7862310f220e42c682831fc50ea600187f10a620d2c7c58bc5075245ea1cec28114ba0034524839d22ba46741a58351067a0d3c2df8a3d145228d4516871d1416346c8f3439d920a0a0452e8035006626dc52c883f007e003452486f70dfe1c045208a2d0eba29147b68a290bc60d3443490ef0ade28f424782a3069600f476e8d8e869b3db45148a5110de201468d8307867a28d2140c03f006600d437c91c08027363c518400d802629342bf880d001a0a047a4400d869a1be452e880d002629341ce8a6514c20c1c006875d14b21adc1e08a30860f208c01a886310ca294451e85c90c7a1eb4518400d94c20d343808a2d0dfe290437c8a5d073a29940098a4d060e20340068a448783004c5268a611046) (q (ReplayFast.packedGroup 6 0xe44176892512462f9c488830b06e643ec153817d013a0524094414d87220bb41a589cf139a27545f3891111123394185915d06e643ec20e8f730836088c0a6829b02e2027462642d996ea0d2c211890116de218c331866916c220648ae85cb0dee2d0c481856f05b209ec56a84d38e022dc2211cb75084606741a588190b7e24045b788630d6615bc5a185d316a5108e1c8834b22ba1bdc2ac8b77000a248c21182c512062d845a98f6d100a2ae45b7886309a515665838ce90ab2248a481c34b194620645b785bf0b9617344318b43157215bc65687e50f2a19a4829803c92030d2c471c80516a515660028b7684171784504881922ba174c37b8b43008200bc5b886f916ea15bc8778569091e15645bc88e3007a4d2c58388ff1662082c0a948ff8bf62f9c68f81d50b0e18a2471c5e10cca03840d988e30d5915662b788630cc636a42ac81b30079239679c8b4290eb0d2c5774851a1123cec03f838a90630d8c06281128ed31c443b4883110ea06546f183ef10a2239247acf6d155923a6893881890a31c44418887507de062c0ca88510ed2024c0178041173e23a437a48eba6b62cb2474c711243e17942b488e3822a05a431b4831873e421c1f7818b032a1c44376848d21b208046348769012623a45cf883108ea280c259887d018a18dc35686f49063436438886ed073e421c0ca818b07de31a447183f921da23a45cf803f0082064424681f111d602cc418822d0022046a476caed1f722baa418c3f9205e0fbc36780f90e9e20c418580fb11f22f3c69848eb840202c2474c3ef11cb449c84b48e38e221e5c0ad90d90dda0fe41008d9691c33b6484348d99db2236246bd2f304dd23560f487132081142e3c287e08313065c0c445078dfe34ea1d6d08d0cd101663c68058829f207c4bb89c1139e053c34688351072142c28383ac82732c4409c8ac2919f3d2c6c6803d0cee4a3a462c9c90079050e108878502851a1619f83c70d16323434288188d17275444488190d16107245dc79f0ced109643182db0f962f0a1c1c3ed07de00f42128057070522e61f683ef007a218c3c98c56916f0bac662461789aa185c2fb48ad86c62fd2455c2e322751f5e22087d70889228e4b3892b129a25d44d4489d90d21c7417192d11ffd203e56c8c3715b5189e3138d548e93203c3a4489984d637b42148e32900f3034681419f833e0f2c67e461f8746207c4e089cf1f1620dc403861f10bd2256581922511270f1c1384807900e1b2421b84208f732bd405e8abe847b4b7411e431f8f72022a04dc09b063d22460d980df0235170601e85670cc248f200cc0192491135e26b8676894f170475b8c3f094e40aa447c85b209231da42ac641182624a442382ad190217e40bd8698825304a44608466909719846174555939e15544e94845826e0e1a407c4ef00791ef662d842121151dc61fa84c085970b2c5bf470382ba2c9202cc2e30e2e0164376469f87de1382344ce691c562ca2343c11502b202c22f8c24b051a09322adc34f15dd15564a68957101d14ae404855484e3202c13844dd93b640d2242c089010a19ea0fcc45511ba07e21d0c92b12a907ce0f983a08827066481c43fd81d23f0a18cc3f11e4902661fa809918e10b2e34f8b68854b45148fc427996821c0c5b24229a492045210fc3fb1095073e3808ace8397326476c903f0079055e8e48afa80031be40e586b70ee6201c0ab81cf1a0e00044c7898d12fe267c7bd41cf8df2273c4e8897f13463dea0e5c6b7104e1dcc403852b1086273c4e6897f131a1b842978a5682af209c37c8773100e072c1658d07000210fc4c689c3133e467441a87bd0d0e08a2000c6f9054a104c0c1845511ba0ff44a08467104e1dcc52b92d7000227044e1897f1346299c6e387bf0632073c10f81f88003386441a815704f213fc2f883a900021372165c6f9139a2744619898d1346467441a8a570f7a13fc344855a8397104c37c82a5104e1dcc4038943128e072c21088f5108645746b487710796273410f8c33131a0b2c70c827925ad104e37c82a50d6e209c3b98807108a4b0c68e8bad137e273c4e689d109fe14bc4bf8c33131a268c533919d1c324b5c3df87bd0d1209e4209821f095636520e5c6b7100e24d421081830caa34740e58484854b1adc4138773100e223c4e88fb51e9e0a9442a9196911f1dcc4d189810f7e0a745334881910200f2446cabd0b9a2d92440c3f3252521fe57a833d161921f608b811504720d9243dc13b070e3d8c27491d9085601a243bd171103121ce064860a90bf1d543a9839c90ab477c4cf483187de46147c74825a49216da407c9791b351d6e2a0875a874313e422a41a587420692406caed0afe2bba3ffc3390b76347c31447cf897e0e723d6ca0516d6195c576400da112110a001c00d0006408a2fdc00d000617ea3cec00d1fb9001e0068003000d1b9600680031f610f36006800307991b06001800d17b114e6001800d0a711a660068003123509c6006800304e10ece0068003076500de00680368aab000c2aa4657801a000c4d74649801a000c4d5413f801a000c09f444d800611320b1c00302c518c60068e668c5f000c0068fa08c530034001880e820b003408245f5800618c22f5c003001a195a2ecc003001a266a090c00d000604822ddc003001a3c822d8c00d0006) (ReplayFast.packedGroup 6 0xaf4111834d0d021ad415a434d80922cc403e83f70415088e03e80330446198c4298b6100922cc41fd8b07067e0acc1a6889b16850d362b7871b0fc9088e0248b31041601245988b790c7601f41aa8b7707e22c1c01f83bb20b2211c4e789d511122f9c1118b430dfe0d32111c03f07762de40248b310c7601f41aa9059108e27346198b770dee0acc019856f04461f821aac04916620ad615a8dff160d0ad60248b3107e2082e58e817115dd01f605080490ab22cc2019c54d0f9200cc5bc86690f2a1e8c5ba8b710df2108a019c07d15aa0124598835522ba1c1c3808b7516e200cc2ac407d809201f45838bdd04162ddc31d876d00922cc442489d51112273c5f3878b0699082e105807d160e18ec3b6804916622f7442489cf13aa22244e68c3317ce153415a8b770da20d3619f8a0915de09c61d1827105d6444a15ac049166220fc5b887a50f5e0ad46ff804916621bfc5a18f5116ee088e3a78d9315dd01f641f854d16ee0c0c8ae86f7103216fc11187cb00fa2dc460187af0dfe0d345a18c5d1e8a15bc2d980e908e2130a03ec20700fa3b62111c78b04462dc23c5c30300922cc45d68b750f1602842ac47cb8f4a484c51b901284171f2c5bb83031032213c5bc8dc700922cc42ac80a10f222dc43808ad516a6175455c820b15dd1f2e427886d00932bbc0248b7516ee0c0c8ae870715aa2d4c7b68fb91572082c5b047c98582066401e46b596ea1c1c38286f915aa2d0c6058b7089c73ee45b0422b86be4082024c04916ed063616081990a9a00f2024c303009206343e487cb10d220642df822b0d6a171c35980571d76111c160803c845706340dd8c7c831b21a40248aef09c62d0c7ad8ad5069e1f8c3808b711db206d40c68fb3045620620c6cb7709c62d0c7ad8ad50fc61c045b886f70fa6183c2b788691dee06323f1caef09c62d0c7ad8ad5069e15bc6e3881b16f216fc4b48b530baa2ae23e9c4e3168615bc4348fe515722bbc7b68b5289c721a4024876d15de108c37b870b0dfe2b545b882e30f1a3b643f38b7916ee06d43e98303163a00144e688191b0a176c1dd8c431571108e2118b7682970b8c0a5442386064572136c2eb0dbd023637f915c8093108c0468b750092227456a8b7710d2138c1368b710e021f8c5a1855b8ade1c6c3ee426d884602345ba8049113a2b544348aef0e1e1f742b7826c89c7108c0468b750092227456a84e30e161c045a18b711dce156c5b044e396ee108c0468b7510d2012463e81bb088e10945bc83031b8d01265bb808d16ea108c024856f1686138c3f1c3031036371c2e58b791d0e2d82271caef011a2dd4024856f1686108c3858ad51dda2ae42ed8cd080932ddc181808d16ea21a4271805718fa06ec02444e3811a2dd45bb830310d2108c3ee87e30dee0b6c5e18dc716f102364678b7680ff09a4131808d007a138c7ea807e919f233c2118b7910ce2162467c303119d240e5b8820515a9108e211890186062dda211c3bb15de1a0c01f842d16f22ddc830842312022dd42b3856f1b76020c5a18b07163a361c0028905139a0f6436f88190b961b92480c42d16f2233e3d888ce8847240c2168b7908462402481c42d16f221a4480442388461f94217c6f722b9020e1f08082885b219c62b4423885e315c5bc8423085a24065ba88cf95de2eb45b8890126322c1c6e3870516863c8c5b0932b16a510b657782e30ade2b54136cb430e1609b2211c42d056610bc21186691205108e4678b75085a0acc21783bb15de2de48308901175a2dc498c8b071212273c68f91571032108c06685bf014216da484c03f108e18ec481c0110d6524065ba8eef15a9170e00285c2919f233c15980a116c20b8c2ad48cf85c62b54216842f15de1acc2df8e94917b219c7558d4918ae1e8401e48759ada482a181c30315dd18e63828fc486070d4455c833d160e0d3c56a834b16622d4c18180e314fe18e440bc0a11a6d18e65b785cf1a5a1bdc73b8b7117921bfc5ba8d1b16850c0e5a9833d160e0d3c56a834b16622d842e2863916de0c0c5b88fcd163a00144e6919d0dee336463991ff16f118e65b085c506a22ae419e8b07069e2b541a58b31066e18e45ba8bc921862dc231cc63905c621a46dd82730dee4012181c8bd16c22d4c19e8b07069e2b541a58b3116de286c1818b7318a21adc45789c1139e354c41c925716ea0e3c5bc82e310ca3622181cb610b8a0cf41a58725102e41845e48302902f2dbc5b085c506962cc401f88cf12ae22bc8ce8bc90daa2dd42d18875102e3892467c7250b8a0cf41a5803f1382273c41c830505fe2a4c4a4889f233a2f243698303199a2de2457c03f129a22841808a9290eb00fc3a7875d16e6314435b883520522704180894d1505156e56a855b0291156643a842382922d820c6cb6108461f9c3ee82b5031a19a43c68b6f17322dc48ce870115aa0b8c5988ca315dd063621187e70fba0ad42a6803d031a066431d876d007e2de46a2838f0ab22cc4344c3a315dd156622283370291108e37b871b1f8a2d0a16ccb7910c6233a14dc66910e1088e2a682070f363ebc19a417182e20d2c83c881922ba3bbc5b8870515aa2d0c5a985c51eda2d840178ab882e300fc16c8b7906da1a2420588af029a35841c8834b19f63124094841b054210740bb89010dca05267dc8b528253))) (q (ReplayFast.packedGroup 6 0x41847b8875d047633cc06183b1117a0af45ed80cb2632135c0e18e5315be2be48438707069e03660d18b4c819700548308033104608ec09680c3057a22f492e8b110cee2e648aa40c3802a4184019882304761d74679812d01b2032c37b87050e0e030c5a68adf0ed2018206cc0150066208c48640cb87ea028e7e9806190b20a6c430402b9f0a0a6c7024029802a00cc411812d20c21dc458884c107ca2cec19f8c01003609ac28a854307ee33843ae823b19e614b47778ade802b024c0518015027600a4064826b00561d346de8ce117d213bc0418259080d00ae00a8093014600a4064813b026a10ac3539119142601a401e8dd91be500a604980a3080a00560148015103e13c4015860a8053024c051802905720e1c1c58ebd04c62fc489980cb007a30e45cc8061021d032e0cc81950c1a445c05840618126028c014852317e100a604980a30196036404980a300c200a407f8bed103e04f440c40ff8a460182014c09300c2207c014919080c303fc59d932f00c203fe065809301460ebc84484e9180221cc1c4810e80c3032c04980a301fe01840b5818d0162059c52f929f06fa0fcc3a4418d8126028c065816b14b603a45618b6b0b9a043a0b5cc0123b213bc12c40ff96762be41c780cb0126028c3a08b1102d603fc06cc0d919c103fe07f87e9016203346788d1f124a107440c81031586492492840ff8126028c3fa87e922ba0c2c47c88fb179e248c18e91570836107440c81f1019a08840ce80ff0b7e2b7c5618117022a08fc91680b082d7059c52f929f06fa1d1a065c0930146137c27787430e7a0e341c590ab01063efc0c6803d03160fcc304816b0e7e1344910851d0162032c015881f123e0fea28ec0930146331c8f4851d0a47207c015451d973e2be45ae8f6d1586004443e44df8c1a024c05184df202221cc899818d071a0e1c1348f2b07f6207c014873e89bf098c1c582950e95005604980a309e2308c305810f071200548954389a2662e042e78b5c802b15341319141052a0e247c382c1002910ae04980a308561014064442b8c02024c051826b01b21d2a202c13b026a13c435392c522e601a426f803c821f024c40c810f23390fee928881921ce043e0518af906963a5419e8b3b01b62c447e6810f17121be45c9410f8fe2028c830810f0f120fec91b803c821f3c345c4803f010a0fcc09d922716ba0e1c8ec8f630c76197c0cb8f2b173221ec2158b6b196a393c034851d0a32043c7dc8eb7066e2564199898103e21d143b686e8821f18fc23c8523143e0b3c26380b1021e17a21fdc26907e24802195cac316760d5c6b78b6a845f1e5401e416580821c84049856f0bca19a435986ab099a059428e8636803f1bdc3808acd269601041dd85e50bc616fc4ef822f162a0fd459e856516660dd45978b2d0dee0cac23c86d9098e212423289cf129a007a195cb3d007e0fec6088033246e3fca117cae70dee4d2c2f28b33165a16fc1b684050b4220120d6c5e3165e2cb42bb85e516660dd437b83610bfe2cd4573803f010e06b41dd821f07e62cf458a882b18221b6436a9246835b0d84197411b80824d2c195860303fe16bc778811b023206b411745af81be16ba301c04104960ccc7d381e90b5f277c6e28a5a86574d2c020925513be3bc42b28a2b0656132c22e824b03d2296a2d0c34b173638dc3dd924101262ccc59d8ddd1736024c01986f706962ccc71b833717921bfc59c8b2b1af601049a58b2f0b420e3c8c283f518e2432c93a8193065e19ec7de853f1b96296a2d0c57f104620e44e0895706a61b5445788ea842b20642d0821515cd16861a58cd115611566447885b0ab20cb415f86768ab3215c930867688fb024c019436f8c8e11f2143c1db050d09e613c8ad2834b19048538e78818709a47c6869d2609026e5968aeb06720dbc0d2809b120e030c45480d6884747646f6815d0845138e2a685410d59136e3d68b2e89ab15fc46385a489a74a4c592806302ba4d42268c16b0771108e94f8898882f07741118e0c87f7201c045437796f647145ab43118042008c188435589b613543e7409f807e2fec3458a8e8137027c04d42758786168420b88c1075209d41bb434d891e00f2181c2f109f10b666d78b44857b0f9470242838a1a1a520c1c7451dca1f820b8c66d2491017e432805f09a219da02fc8651fde017a0a4c15d002d01260c993008067240401988e316dd00ce019804916620a0c5774033829205c401986f90e0a23945b8417f82fe060c545417196ee0c0c5a984e3009205c45838b5300662cc469b888b1571078e301885a837f15bc2ef81be82e32bbc5bb8049166205c458e833f16ea2d4c019803f14120af42e285d316c22d0c16c83c70bf623fc68f8b7103c633c215ec0491b722cc20a4cb61029217145a9414996ee0c0c40c407d8bca010438f84ca80672ddc0198b6106060522019c0a10cc62de45bb803316ea0c0c6e38eef175a240c35a403396ee0c0c3318b7920b2012459880330c76108c37b807d160e2f7464689cd13aa30cc4448689106e106c3a782c504171f7c34d87e080fb0124598820b0846028403e82bd18ba0cd456a820f09a50af621186f70cc2028403e80330b6616bc15a86f104ca2dc407486ff0e022d0c56a856f08e20b3a15ad01504471c0c1c6407d80922cc40cc807d0112) (q (ReplayFast.packedGroup 6 0x152c2de88e880930fd401c802900920364197404987ea0e3419a80930132025402480891df6084a04cc4e501ee2f92024c3f5065e0cd477e9071186a10d4173402987ea0e340ae838f00720cd40148093002a31f40248099021a03bc33b801b1b5e076404a87cd0d9e021c2de85b70966127a086c029007201240ae8c7d011e0fd419a8093011202149a682bf0562083c0a084dd021a1bdc38d849f246216e2086c7e10d9e145c0868571096216e2086c517097a15c204cc08f07ea0cd404c80ef057e121461a4099811e0fd41c6811f066a024c00d8daf03b20254043819309461f34367846517de0262077c2130f1a20043878c350a920a2483d404982ba31f4047811f071e0fd41978335002a436c103901b06c208b43678465009228ec04cc093006620fc7118beb107227044dd894d1252163472b85f8809319dc2db8c350b7a12cc3c98c8480730fd4049803904460e1201cc03907ea024c024808905760adc1578c351a9a34ac04c83871b3e03bc76b848501d216cc071842906d613dc38e846308e21b1c98a40ef81260fd401c80490576353415b8099070e367c6958337186a21c433180d906c223a206cc3370389026604983f50072012415d8c35055e0adc044919f164a019427b8099090a135c2d980e308c6285c36684710d8e1b0c2b880450fc2092437d40998072024c1fa8049056e34ac19b82bb186a023c331916503890126949826f00c62c9201cc3f5012601241328038809323f404a4039807219a425c8c3504be024c1fa84171a56026406f8109021a012401e40998072023c33484b9132230d40ed825f01260fd420b8d2b066e036404983f5082e34ac1b5801b21421e8407b82fd0e26026424e824909a212dc25d818881b320cc3d480ef0a9620642df85b48073024c1fa84171a560cdc01c80e30187285c40c40399732024c1fa8417090634aa014c3f5012600a401c8c350186025413281dd0cd219dc19a8d2b223e03bc1af8361263d030e1fa8111066a030c94982b70719030e1fa8111066a00e461a8b8f023e030c86d820f15be2e2438080d90cc6439a06cd0db15be0fd419a820f17121c040f8863b007e12140968479243a03644be412d87ea0cbc19b85b90b7e207206cc92b012600cc00a8b5d1436234a061c3f502220cbc01c8d4d186a00a401e86690a9214fc06c838502ba10d4030880118fa030a06cc039186a19a45c08029007a14fc2a483f502220cbc19b8d4d1c96030c37690870dee0362088c3f50126134c01c8c3507ea024c04482b5056e34ac19b8bcb0cc6032e5c080b1900a2d7201cc02907ea00e405880cb129e4a4a065c093164a018c0ae8da31ebd02c61fa8335065e3bf419b87930f4235da01cc02907ea024c04a81dd00720cd204ac38502920e3201cc02921422e2415d803d0f2600e2024c4e309a219e400b8c7080732e4c04983f5082e0ffc695402987ea024c04380850052065c0c780df01d630d492f8881070e105c6cf832a80530fd419a8029186a0a240c981dd071900a61fa832f066e0cd40148b4503fe36bc56f9083171100a61fa833500521e343758bab01ee2e4c56f870721cd00a6043801b0092497c1fa832f066a02143d482130f8e21943e68361045a0cac367845d1c11005600a8c510126426200ac015006641840968823005239cc3cf87970f0e0fe45c48cf30072006c0588af9012a0cd4197821306ba41e459d4095802a00cc4119061025a00a4739879707f208ec01c80b115f2006c0658ac306a22e240c780eb070e2dac04a899908e22d32065c0df00dd025600a80331046418409680291ce61e5c1fc823b007202c457c801b17121e1c04a86cf022227ec39183351a56032c06f908906d5044680d871f01be2d344018ac2812b0e3c00a80331046418409680291ce61e5c1fc823b007202c457c801b17121e1c67986f90eda1fd43f887e9052207bc09b883d022207c411686e3065e25f406f80eb182a23ec561809516d5044600a80331046418409680291ce602c46958111066e49446d041378462090469540cb8072005401490611ce600cc411879717121e1c67986f90eda1fcc3f884e70852118c6a4847909162dac88f88151a3102c600a803310462be483080290f2e2c445c48787146633ca01cc0150066208c83080290f2e04b473983f90f3e032c8ec8387026e00e4588813d1176216c0cd80b10876297a01ccf63070e0cd4197821306ba0ee452f8038827b0054019882320c200a43cb8b890f0e33cc37c8671044d04de00a812d20c200a473983f901964764019882320962b0c57c8f6d1079032e00a812d20c200a47398137002a418409680291ce60fe401988230f2e2e243c38cf30df2108c6a490e881870cbc19a82131f3a406c11987e110e100a606180150066208c09690610e8e1d1413480291676032c61a8b11067e04f45f2803d0a860044466413d802a00cc4118b6b00522cec830812d019630d4588833f1f7220f2087c0c50161032e00a9061025a030c3a382690cee19a4019882300522be4019882316d604b49948bda8053005409680c30e8e09a483080cb0cee00a2065c01520c204b41f28860805300540198823025a4184061874700521d1403f8af904d2032c588833d01ff19a437a40cb87ca0c4c61a8d4d11a2311c75c8c62818700540198823025a) (ReplayFast.packedGroup 6 0x7c71b8b9f040601e4049834b06a22ac46bd81851c6e2e7c049834b06a22ac419b8d7b173246740d6811a83130eec1f9820e803f024c1a58e37173e0d445588d7b06ea00fc19b81892696076c19983bb003e087c01e919107e600540c6820f8b862c5200fc337173e38dc049834b06a22ac40ed8333031201046bd8b99010e3bc400f919c83b706249a580410496037c7fe8565008207a452d84891b9506266bd8185973249fa049ce37173e0cdc5738af106ae2aac1078b9915da06240c281db15d2010410980932481084e38c8c9b03de4acc63541db841e076c576420f9c6e2e7c5738357155603e41a441db95e22b9c71b8b9f030a063c5798d3915ee070e76c9318831338dc5cf8207248231b471b8b9f040e490457383571556165c5cc8093812649ea0c2c18524820d2c636924106960d5c555809315ee26e45754185973e0d2c1ab8aab01be38dc19b8c9a82171834019409395ce063400e80132322024c2f285e303b5024e0c2801d00264644573803f173e042c572809302ae0f0c019863b011635cc5768d3715e1061600e801323222b9c0c68b9f1c6e1c849a581850311042e00e801323222b9c0c68e37173e042c0c4caf11af6070c576410b803a004c8c88b9f1c6e1c849a58041066e0564448856f21de042c5768f19052612242a481890776022c4f78032812700740498b9f1c6e1c849a58041007e0cdc10781570c763a7c05d8891246e3c62107c18d002a27340c28c3315e23ccc8d941ef840e32fc2f889f71b6d06160858b9f1c6e2b9c1ab8aab003a05645769241066e273c4e689d5129a30cc44489cb15d201042f288911e32061400981dd974e068e8028aea830b158c57383571556179471b8041173e00740ac8aed031a0cdc8c8871f1c061b7426584650912150c0c28c0114b604640598aeb0aee17142c84189973e0cdc2608a5b1ea604620c2cae715ca46148db83c3141e183c3a786ab0d5a21b40ce87e1058a107a085cb9f1c6e2b9c1ab8aab02b22bb4920833713962ba402085e50e3e22443ad8f18803b2b9c1ab8aab1c6e2e7c085801d02b334dc05082030311042e085803315ce06341ab8aab248238dc5cf8af1030a063c5748d7b15da28bc0ac4185821600cc0888af115ea2b9c0c683571556490471b803f173e06148c88e070c82076c4e98d451af625e420a8ae90bae1a3a0c2c03302222bc457a8015005202644aa81851af6064a0c2d1b3137624a45728af100661adc4f6803f15da203405d83531a6a16ac2fc848105f21d4c3aa812082b32bc46ce8029013225548ce86d906a500760858aed24822b9c1ab8aab1c6e2e7c00e8d9d1e9a0594636410b95ea063492080930216068c8c8401d95da2b9c0c683571556490471b8b9f0066203400e8afb005246140ac897d18663fe20acc3571556007457d802915ca2bd410c83130a0e2ba40ac81658e424d2c431816482b32bd435b8015007e2e9c57b933d126237043708fbb1b862fe44e089c70a520a74207841904ae22840fc919d06e219342cf8184803b2bd435b83cf0c96273c6da895712fe2ba402085e502b211e400e81a395ee24c400041598c9600fc71888130f4d042e573818d06ae2aac9208e37173e0cdc049919103462bb40ed8c6d02160104877856f0bca3d9c266865b0a86152c14991330c0e1ab40ac91da83b72bb457881c3881a2baa0d1cf971af62bc40c9cae9031f1bfc6e6418d95f20d2c59d418981c60d84198416b8df21b8a0a4c82b108d05063f087dd05b621ba09ec0151622483c41a410fa492043a09bc24906c60112096ca7f0fa1044657c861315e1043650b8d7b23cd03be24785e30b69036611e86ec813330cc0498033230a303c58f89dd15e10256390934880ff1c8402085e51ecd004e00988630f0e01fc936892680ff004c4318e4880df02cc08a40138f0e1d743a280950126004c5cc809919c201fc64180d901de21841c38545134210a481b880100de4992077cb9907ea499206cc7870eba02640098745002a2e642678093006620fc5f58a1b01b218ec2a2867b1ca617dc1c7896711ee25344e28839204d036661a9096813302640098b99012a09443c380930016218442b8a1b077603e443288eb224a2dac87c8b3a8133004c3c3875d0e8a02540498545090a117c53b86cf0dee1c6c07f40138f0e1d743a28095002603bc06c8ee501322e3489687e081ff479c8ce40998f0e1d7404a874501320364049867714ee218407f845f007a1b3c0ca870f247503fe3c388610eba02543a2809900be150c12180e30b7902665f28ce104d200f433b809881df017c50b821481b31c6c049805f0bc60364287853b206e117c5ea89db0d9d03662f187e1055e0a14172804109961334247845e813313b42a192490b7902563ae8bcc80931c0468a40398cd212e2014c0291ebe0fd401c8335056e383419783370092023c0778361018501260148f5f07ea00e419a8e0d056e09bc0318067050e392c638832f066e024c02484e52406050401e901b1f3a08e4367806108ee152c2a080110995012601483f500720cd47af82b7065e0cdc024803d1df61e8407f8c3480930fd401c8335040e00a4638832f066e02640e2402987ea00e419a802903ba0adc1c09292805300a41fa838d00720cbc19b83350092436c10383611f3a1394030803d0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e0138af106a7007c13dc80515d509360928013004e00745758805011e2bc20f1c1e31f2a19a2092c12515e2009c57b8ba715e60774576866315ce3b348ae8aab1a6e2e7a0f2c01f22b9049657980270d06007c02ccbad15ed009e0f28af11a1e0794578805915ee34e4574824d007e11f440c8bc9233a0cdc3ac8e2d15e61bdc02088d5005e2bb405d8aeb0c2209ec0928af5105a009a092c15b0f2e06c482586ed1c2211e41ad402783ca093402c8af115ee34e45748bc915e6467437b88190eb238b4020827b107e00bc5f58aeb01762bb419b8883047223541098ae3068a102c23e8af511ae009c0928ae484f711c41078ff1268104960208851168a11d4060c76f0079027635f86bd182a24ac6828d0904ca234c04e8024804f184401f827b0d7a1afc060812501a217e41d08026818318444f684bf0a02229c49b8353182a24ac682861501810d4e4aa897506a6154c22c427b85e6184401f895b113e1354450895512ea252406989670c2a121a02cc0590e3609340f2827b1c1e20643ac8e2d07060b8c3ca867e87071c6c432824d066e38b41718bbd195a388482d80fc84f7016438d886503ca1e3474b822315da2bac82d8fb9080e217202cc865049a07945788ae90bae063c40c8af300b238b2126c1e508122bdc1268b99233a206437b840703ca102460d8af6849b0794204805f15ed079645e81e5070609ec3318aed049a49f21c1c4b903c909ee10a81e590ce07941c183ef22ba09ec56381d715d21bfc579878d13fd09ee0f2838307de4574433870b0e022ba4579856f04f619a485c43ef8eb23bb4716438383ca219c1c18c55082d0e0e45e8ba683cb0fb41f7905b03ca1d648ae838315ee2e9c38287a1210e2ba21c1c6f707da416c1f788670f26159c3f282e3158e1c2c3808ae911c22bca0f2c3ed0cd2416c43381bd081e2ba40f285670d620e0c4558e2d158e1066385915c83cb416c1f68669081e2ba40de8af70e0a105c2f081e4882f068c57644158c722ba2207c5630bca419a126c8670b9a2aac0de824d0fde00e2204c40917321ec48ce88190dee1c1c5d38337081b17fc563440988122ba457887b100622e9c6968aea881334e45784407803e121419b8865080e1d6471682e30d3e2312203c3eb080e2684197440787d61f121ffc3512496001456143fb8af23ddc7d242d380f623620c6c2ed0df9046e573801f173e38dc1a88ab105a6007c5cf8e3702362cd45738351156206341fd803f066e165c1ff8b2b0e42010473085e50ade13347b3854b091233dc149846502ca2cf420484070b2e02bc5968bb31fd5101e2f28041080e1332204cab10ade17940208721099a192c203d1db080b06e419886ac87ff046c4e58b3487f711e446d8e6108fe2cba0c6cae706a22ac471b8b9f003e0634169c159165d063608d8b35031a2cac4ce8b38831b2b9c1a88ab1173e046c00f818d05a6205c59742d38b2e2cd459c86f923450b4631e82d280ab015416841438e1e050a1fbd191147d0fd601f915284cb20b413240018ea200021f3c06325890f362f78680877317bc31b40178bde005a1c5c5ef09ed0e262f784f28067182c01943818c0a00ca1bec609006503260648032826704cc019437589d600ca1b8c601006504be0978032826b04d4019413b827600ca1a3c66f00650cee32f80328673196c01943338cb200ca198c63500650cb63198032865713bc01943218cd600ca188c4f100650c2e274803285fb005472342f9802a20e2173c0151991006e00d849919e90b4e30884a68007008400142bd905e0f3215cc3110b11027e40f809e856f0f1c3ff42b5903e14aa136c33d04d9050e3ae814285670cec09842af90463d7214ec8231e8100ee38c803a853743b48d341a590460692139c86904e50a4601f91ee8513202c317410d821a2e62135c5030ab909962bc861684bf0d2c3e040758d5201d212cc3210985095e41486c8849b219c1a342498e42346a121c8091b4d090638f8408818f1c64063423f905226d2012c0250c6108f61f3904481df19d4077423984421da2115cdbb045508ce38c8dac8463202c6b241d5867207520ebc86503ad08b60428d00844f1c446c142238f1e376a110c7191bad0856432851e84271c7c79d420f8e221d82103c721269507be03382d283b7177c42541ad88e22f520c6cb9f1c6e2b9c1a88ab10406010419b832d0566062638f824c82372b9c1a88ab1003e38dc5cf83370126046c595409380821794448809282370cdc5cf8e3715ce0d44558811b01be326a08dc337173e38dc57383511562438459781c30c722ce2049c2070082084a00fce37173e0cdc049834b06a22ccc558801f166a046c59c81851a722caa0c2c0410e3207ba08dcb9f1c6e024c1a5801f166a081c1a88ab1007e3c3498c8e770f1a3b641ba91911fe63e9c0c4818c803f024c1a58b33003e063c59540798dfe467200fce370e3e38dc5cf809306960d445588d7b003e080c0ff807901be3ff452d8489173201046e4927e80f3024c1a58e37173e0d445588d7b173249fc03c8093069638dc5cf8351156235ec5978041165a0dd45cc8b33007e159400a818d0c46046c23284c708f23adc5ef8955060a30c208dc09306962ccc0c68623002a2cbc1ba8b9906a22ac401f8d5d233a3fac4a485a10db2304c421919080f3) (q (ReplayFast.packedGroup 6 0xcac0ecc3390701044e01d8ba11ac62c0a060c5e11d8901ee185838080b70e3c01f860f00ae2c447fb87de80771d6402d8e2d01822c2c0178c931bf22e6401d838f03b24d9c584807b21ee12945718351007e2e7c2058aa3002a2c44625893f1a8a35043ce92830eee1dd40bb850c818307649b3875900b601f4584403b83b24d9c3ac805b161238b401d802f161601f64dc8aa280772e7c3ac803b036e06c47168041066e084c38f824100d203040894019998e006201dc03b00fa1d647168041173e0cdc38f82410cba044c2f184031456149a089c1d926ce2c2c3ac805b257d00ee03e81d900f61d6402d8b091c5a01045cf83370e3200bc6fc821304822354034876f022621ac01d844480fb1d6402d8b09173e38b455185cf03b24d9c02083370e3e197410b8fcb0eb22e7c7168aa303b24d9c02d8b0900f643dc0208337005e23546fc8113041e031409b807d019a412c689803d10fe4304125c32b0e89085e3ac805b161238b455185cf03b24d9c02083370e9e2f2458588d50eb2016c5848b9f1c5a2a8c2e781d9008200fc0178df9192647dc089820f026e03342d28955186604f20ecc75900b638b40208ae3173e0cdc171872102a6093c0ec821718fa1b2c0db824b0fae22b485487d50556031a125c75900b638b45718337173e085c3a7813d1382255c63e81b71546049401f81671b9e38442f180cd1e5a37e464985a4842f084c0c4872102a60104171824f03b2049458487e10aa215942b58b111896031c03490a9036e11040b383b11b9e2bf42f18c931df106260a9872105c60afc33f878f018d04960928b08812f1c8417180890aca39c433f407b8eb238b45cf8337012e0b8c390815310ca1a7c6568efd1c4201ec07e8ffe812f1d6402d8b09012e04962e78b02812f1d645cf8097036e06c49b38e2d00820cdc109871f048201a48ce86f91616030644180c0812f11f402d807d161211f45888613002a02cc9b38ae31c5a2a8c65885790b9e163c4a689c11372353c41c8b0b15fa0e3c11c838680fb016c5848ae31c5a0cdc6e78e110b7e178c0668aa31bf218440928955002a2c4460a8c33012e341202dc07d0ac638b40208b9f0bca32ac19b821700b6038401e82d70311016e10b8e2d173e0cdc2f28041037a0474655805b0e3e06b412581e90155016e71680410bca0cdc5cf81bd201e37e4243936700fa12d41258aa3200a1be40f48b0b091a016a10bce2d173e0cdc03e85630082179465581bd08ba00f4070849d091219f410b449d9c5a01045cf85e5195601f42b18337037a117401e849d0e320804264847100b512767168041173e1794655807d0ac60cdc0de848708ba00f407085d126cd1176020849c80fb1d647168041173e179465581bd066e117403e849d810a07f48079249091606b203ec0410bca32ac0de807d032e0284807407d8bca01040de811d00fa31ec0b48489198e085a244c5e5037a01040178201091a016c807445d8bca01040de811d03120b7438f85690996092c266806903d2117406244878eb238b45cf83ef1f8239842098152890b04d40194113a6ce044c31c8ba082272a8c9b389b902261ce457941138d063fc42a88e2d0eb2010400f83370b9223542428483022512162e485970d0600fc0668485067a324c761895712ee312c34644858b2e03cc0668e591d86255c4bb902b0d1a183c0194483808211c409b82408227010446a871f11061a0c7f88551042615dc9a0813700d214642af803d090606c460a811312ea32c4815803282e70104441857701ea102c23284a51dfe3b0c75b80cd08f2131c2a8817312ee253424180870a82260a241c6831fe200f42ba81b10a32044c0598cb10b1e18440194173a6861a34349846d0c4a05cc3da447f869e036a23ac01518660ffc41a8af885cb46745d38cd105ca2af2230c351156d0b961a88bc915810a36064837c820b0224043878f0e1e421c40093190fc2125c14682e480cf40b4082406380ce018c1dc428d99720a3436741cb8e1e072a22fc12f033510d6196833100d110ae2b3854d0fb9052e434814a88530cb41988ccb10d226943f380830d49108e09d833b06f9107e2b383390d610e0e1c1803c850b0a1416a8f98882f48d401e440f8ade357a204c71d10d20b8c0da8c7917f9101e1dd8eec875b16fc7be85f281ef1184720402d805a03da1a3c10b06fa144c4d34287807a32f497982868037006c1a38cb68743209c609889f0e4e210a09bc1b710610206171813701010d0638e8ea70fbe0b046f8432785be2efa0fac1f5068105c674f85b7064e05c2143c0c9071901d6042828700e90e0e09d8386868f0c843c8903e86430d1c190803c843f321c56e870b169500b610f87a1005903de26b8efb10c23c3c07b803c849b08840138353049a2bda1a9c16515e2218c00e878d0e1e3d82110c01d02ca2bc41108af710c61e341cf892684430d4c1c18ae90e0a4574110919c870700740138ae715d60e0c7dc888b15da00bc555402ba60e00aa1c1c713066e17fc5cf435b875a216a1a9c027049b2b1c71b8eee844300740138ae7066e2e7c71b83571b6e2aac1108e7720d10596013868306a5049601f8ce6803b2bcc0138125002609341ad801d15d6009c57c918515ce004c57a86b708fa20b401f83fb22ba40bc38086ff158e2ba444581651555) (ReplayFast.packedGroup 6 0x8d41c7816715ca045c1e892cf017603743ec40f3836e088457d82d3032a06440cc8117016605a4686837c81cf2e7c716803b009a1d6419e822100fa3ba477a8afb17822be463e81b7028a031c3b3887f0efa1dec1a2840b01e600f40b7850d01f22e8455185d31c5a00ec19e8b9f05c61d6419b844107de0e3c57885e70c46039c31d8d4081e738b401d833d044201f457d8bc10eda0e7a03ecaa300760cf4716822115f61d64026874f173e0cdc03e875d0ec63dc49b381b715f2358c5d080410e3e047457685c501e60eec18d83d1047e2b94844865d070503ce576804104422bec01f92c3063e183c3118af10bca3c9c80780f3032e0df203ec03b067a27b4716822115f61d6401f874f173e0cdc43f8ef500fa070409193670ff21fec18b82f505ee0c547da89bf139e255c4bf816b1ac62bcc5d08ca7005e2bb42e285a680fb38b41178ba10e3e01f2117ce2d00760cf41108afb066e2e7c3ac83bb07a22b94117823598fa06dc1d887d6845f358c9b3407d80760cf4716822115f60f445728759009a2e7c19b823526ce08bc6fc811d005e06f4579807d15e108d602082e318fa031c33f81b707621972117cb9f1c5a1d64109804100760cf41108afb063621fc9b38d1315e217942b4876a824738b401d833d04423bd443f8afb0eb200fc026874f173e0cdc0e093671f6a273c4e8894d1a3e255c4d18d631742010438f81230fee1adc579802f11062354576803d0f5617140d8822f019a412c192848d03e234f2117c02f15da1c7c7938e1115e202ec05981730b21048e716936700760cf46b18ba10e3e1d64020897f007e0cdc45085771bf240245798ba702d637943df411d8bc6010409181a5023a00f400c81670cb907061108afb007e1d3c1718af91b0a4b0c4e6862318662bc441b838f0a9d069607081238bc6100a073c1b11aea038414a80e70335029e020871f19b5013601d804d014e048c9b381a51a722e820d2c1a5028a029c9b3803b068a0cf43ac812321ee14943a78b9f081638b455185cf002a2be43118879137627146098979233a0f5c6e98ba70a1a00bc72c868e834b029c9b3803b067a1d6409190f71c5a2e7c7b88af910fe000457987131a722e84020821304821dbc0344123866e2e7c716803b067a2bc43ac81bd014e4d9c551812310fe3dc40ae813c82fb0cac1c0415d80821c7c2b185e51b9e380c7174123954600ec19e8b9f15e22be43ac90f7014e4d9c01f8725201a048c0ae80692572158463d813c82bb1d647168b9f042604f66b18ba0824718ec19c86191c39044e389849b0fb1029e3a7803b1c5a1c7463e8767009a029c7168b9f05c600ec19b8759067a09cc57840a7802a38b438e8b9f05c6022401d8759067a2be40538c990cfe016e02d8ba0814f2e7c0db90f700760cdc57680a7139a30cc43c8aa2814f31bc64a83bb15ca4224220405b831e2bca026c33d049900ee5cf840b1c5a0cdc571875906a200ec5d08113161e0b8c38e804d162611f4009886510fe1a7c02d874f18fa1d9c07e814507760f941f68afd007a14943c987e50aa2029c1398b08814f2c442eb86131c1627146a38d2f12f20954091828280b721941718fff134a08ba026ce2d02262c3c38e8b9f05c600ec5d0803f13e22b8c588805b0d06175c053813d0eda1f842a88ee502fa2c2c0ae81a70ae202140b782350a3221fc400837908f227044e2895712f201346948321070105760538e2d02262c3c38e8b9f05c604f43b681a4827b029c01d8ba100b62c447168113161e1c745cf82e315c61d6419b813d02ba0eec6c289cd000a063c57e8b0b01060f8c76c81a58fc214f4831413d8eb22e7c0d8819d00762e8402d8113161e38b40d2813d034f2a5c01e41a5814e00ec5d0805b0bae1a0c5888e2d02262c3c38e8b9f05c605f4585878f19321f846fc8c930aa207020bec03b1742063c02d415d8d062c4438e82e3088205f4649815d193204f20bec38f0d0600fc9078d4482bb1a0c31d8c930c8204bc09ec18f161504be38e8a97007a03840cd85bd027604bc24c88cb00d211dc95340a780b62c447168113161e1c7401d8ba10eb200fc5cf874f18fa06dc09e89bb1826063c585817d1bf2326454b803d01c2029c6c281a507760c8422f40a782262c3c588803b1742016c5cf8759031e2c2c716871d02fa37e464c875d10fe31f40db81450e9e0054171833702ba11041dd8083014d05f65cf875902262c3c02d813d1376304c63e81b71622005471682e3066e3334637815d1ab104f63a786830279029e3be877b15c600fc8178afd034e0e6471a8d471a5e26ec967872f02fa227c23380a71e29057619b8b9f1c5a1d6401d8113161e1c7441f805b0d0631f43b3876d04be1d7443f877916161df43bd81b7028a1d3c5d085d7162200545718351007e102c1c7842702ce05741d8883715fa27044dd89c512ae304c4bc919d1c7e143422a88b3070e3264831839f01ba00f408b85ad03350e1e01d8ba100b6175c3418ae306a237e46498693095a3a0212fc2e301fa22b46b883b12241016e58880151c5a044c587871d173e0b8c5718759007e0cdc584825f037a21a42a7814b0776422402d902f15fa00144e681491b0a18ec3b686af177a17843a7875d23ee069c6a3887f13821cbc45042ab8e2617847fa90d904022092127c435042f))) (q (ReplayFast.packedGroup 6 0x2c7a038c3e900e2011222eca1704922e6217fc0150c460c0417f88871505111643481bd0fda205a101c0150b16161c7bb82e683230b8c693886906ba0f440c882031dfa028461743ab802a21a47ad874f02da40a4199860f1c4d02fe00a83ab0c5a02fc3bf4441875618b405f8f0a887b038c53f881688272bac209838882d704d4727816a8877161c32b44278666177c2b78e270d5a0df44348e54882708bc23f8fc11cc2054c2098eec80fb183c03e4403802a15dc68b8a6b1eb108ce19985b681270d84119809287df0ccc79c43af87620eba0e1c86905c60d741e881c287db04ec2118f6308690fa6171871719810f9e8018d2487cb0d7c07643d78fa22b921d4c3a915e90f460da83e908910ebe041844687071c5c4a48951179e30841188f6b03e20784040434d8bbe0e0a028cecb0d1a1a3c3de80510a1905460a8850c8247048c19583e683b320a40ec413d81c60ebc09e8a7f06990ebe2f18bae87530d4455f4389956a0d44575417d864205f41be813b00790e1e5ad85d316950e0e76e81db00790dee1ac80da862b40745e48819168e055417240ab86c602aa090c2ed0c9600fc60a88fb122224ac7358581062a3abc13286bf0b320ea409084d90e6215cc1bd437995d615dc57643718af239421abc5110711000e2bc8c150b1e16342be892b105a0d5c234800286af20b42bc8c15125615f42c784f906aa230c7c4434b90662f921a4c6211aa10d165ac85cf16f90cfe3808ad6867b32845024325965a173c599431fa3322c8457985d917f60a848f9431b91f64ab44ad4317840e205a18ac5790c363a4a186c337023638dc64d80df03850c2e3bd850886070ccc69b42f39f262e52153cc0916ad08a60208228852b0d241f88816850706140e2427395960564557425f8236056471b42559052193c29785f6849f0ccc2da424d8ac6132a125cebf18323e7a123c03f067e3642122cacf02b22c02120c2ef060505ae0b5813b0f11055e01f8aed0c96055a11fcae90bb62aaa08dc11b06ae48aa0c2c361030908be1a5811a844303340d9811483b30f3c421864116c5070634681b78c7a19045b641b186ea07620d6cc2d01162d8a0d4c5b7200216d20d2c2eb0619066631c8b16832b33e42da4191848a091c390804482e70c2c3a5416d8c32384a0b5c13502ce377c0644149800a0f444e6814882cf0c443a2411d8ad604720a3c00520990476390821300d206dc08e413d83620692091c2632282020c1b8921881f316a474c84f881e7178403640c783d2080412340bb8bc20284060882480b706f4026808300b60ebc8d6405b837a10d402d830b211200cc034405ba2e600f419d8380809b0cac1f3824e80773e34670874506560c441858083007a4224422403780760cf401b8ba101762bc402d804c812f1e64125404d9a724d9a01bc03b067a38b40798759173e0cdc01b80ab15e100de551803b067a1d6471680f3005e2bb42e48e59173e013404b871904422bec57c801513da00fc07a840b066e15dc3118037029e34244ab8172817738b407980c717421c6402d80ba815706f42f280aa818f016c091936680b703cc5cf803b0eb20cf4716805b071e0b8c0268717018e069c07c8d74818f1e3c72187e0812f031c043809681e738b401d833d01e64d9c5798aa31372358c5788ba10e3e02ea091cd63154503ce01d833d15e6016c1c7804d0eb238b45cf833705c603cc37b86ff174201040c482130cfe19743f081b70ad601a2079ce2d00760cf402d838f066e1d645cf82e30a9e383c8ce40e78e8a4bc4185806880db028421e405b80760cf457c806d154638b402d93671ac61c7c5d0406d80760cf40368af100b602ee3ac8b9f037a38b401d833d26ce2a8c19b8d631742179405d8aed200a02ac5d340bb837a00662f28dcf1e4e00640ae811c80db38b401d833d04422bec40f805b26ce2a8c01f8759173e0cdc34185cf0c4620e44e0894d12ae358c8ce8ba10dee2e9c0178aed017605cc6ae405b954638b401d833d04422bec01f804d0eb203d45cf840b066e0b8c036854f15e2173c00a8af90c4620e44dd89c5182625e48ce8ecb0dee039c57280f3088235d40ce86950aa21f840c48ed900b503ce716803b067a088457d8b9f05c600fc02687590776020c1f18a8f012e1db45d087e1031e14f43768af281cf20e44dd8c131ba627144bc890f07a20bcc6618a8706e61db415387e1084215444648695028e06a2036c03b067a2be4551803b067a03cc57885cf1c5a088457d8b9f05c600fc0268759066e207c3118839137627146098979233a1bdc09780bb01ce2e8467581890cfe01b4044843b0239039e716803b067a088457d919d0dee01343ac8b9f094a063c57980e70876109c64c8122825f210c685868c824718ec320812e81cf0b8c0738fff0776138476c40f380760cf45cf80f907dd039e4dd8c13233a361437b929a80fb186420f4033826a3af40b680c5062200ca026ce2d00760cf41108afb00fa039c3ae8eeb26ce2e7c3ac8f71009a0cdc55180f3027a1c4c02085e51106235428d803d041e412c09b40f39c5a2e7c3ac81b7066e03cc055c0411b9e100c46a80ab091a06b2079c13d26cd039e03e8e2d00760cf41108afb0eb200fc026874f173e0cdc7748bc105c61c7463e80c715f206dc5d08aa30ba6039c079844107de) (q (ReplayFast.packedGroup 6 0x273440c85bf224e02bc1e18cfb1ac2106c31d876d058a101485d42538d060b1c50e8af917122d748988b2724a20bb402790f1171e1adc8fe84d3129223e421f8ec110361c0456f8f5b0e9e31f425184870662094c039902709fe17d2027c8690e3615bc3ae81c9081e06d419d82e1009d0b1e07b83ad11d903de434856f139a20648938fc100e618ec1988435097631f43b68452809f10d435840118f62004402780f7058e2bac7568ae8858f1ec40448011009e03dc8c28333058e0c1c8ae84b3168e3ab45ab43079c3e0bea163c5970d06002c00289cd22ba20642f9815914c6118c1ec8306809f2be40278219245d03de04485df0ade0044199918501ee2bac5798ae715ca0f0c1638bc115ea46e422fccfd0c1e254a163c089058e0ebe9118ac6858f1d742ef871b0ade0a8c4458aab1cc2123c03640f78022461404483330b2e1a0c1d780f722ba11cc00284b3124627345c28ad9166a4664163845e81ef0ebc00891850112165c341915d001600144e6829b01ee0f6600289cd120a0bb453184631616135c28b83d90bd503de2ef8333062e109c12785b7065a0cc407b8c9f02150ebe008918501120ccc3d8872522ba0ebc2398005124627342598b3508d20c7a259c52b0e022b245688d37093b3db45544473962a2c849118aca875f00448ae8725230a02242cb86830f62002c0028905124627341d78a6308c62c2c59a83d9063d118e00289cd124614ac5d48aff08bf11a428943af8ade1c6c3ae82a306990046044834100222bac57983af15d10046044834100220e365c482c196ba0a465a681078dfe041a008c08906820e3443483330022292c8ae88190dee16fc2f98e1f21ca3a7c0de82ed000a0e643578905139a183c19884350a060b840598115019a0a440238c7d09f61f7a008c089058231f419881bb0022252a160c2e30e3a02244348fff1d4e0b04776845d8be620621a0c8690666389c1a0833118f910ee57983e995d20f8637f8dc6875f1bfc63a438d81121d741a08333071a1bdc6e343ad800a002a1c6c1c906af0eb440c434190d20ccc713840f05c210d213cc7010dfe2b3a12ed08900d2097480a41cfa2ba206413c91cd0b96073a195c2e3029621a4844834118fa06ec20f83ae83931d740e44089807e022214ec72d053909b613683d90b62108432784ba80771c3c3c282110eba00ec3a289db25ba1b3c5da835681130224134c8191732479c8048a16823b14442058313023a15e4320851d09660ab44b9869902ee1a3a0c4cb2d24462b42044c08903122dec8418ad6831302244028b570163420c56840ad86260db420580b1025e0a844b94089815a02240c48b7b15e220645998a0d17022d540868b09048310ec15b41898112027e40c85cf064a04345758b5d14022d5c1d18b03078e224c04f86db22b905065ae80051631022604486f4823b1d74058c3df02d6059c1c6876d0e86090425d4089816203c41b682e30e3a2014578915d10323db49b28a1701120fa41f0867e811303c41b682e30e3a17548f38a1707d20d8c33f8189046a022408e814082cf05ac8ec87470e8a039c0b3826906560ec424e427b82f609ec523908906ea1254239846284f70f7c7e4845e816302c45bd8af117022c7c8ae881926ca14ac22e8b08816309ec00580b1100a2d5c8ae88190a56479c22e8b02873b0bf4313839c8a5f2e247428c37171d14b62958b00873b35ac1ce4205840a1e6c1f082691f3514ae0028905028e1b6c118417b9f3a08f49584051925214cc0bd84b8802b00540284529802a317a090c01502410c7e00a831e8637005418d416d802a05b21b7c01506dd019e00a806681f3005407c412f802a04ba293c0151c89027600a809c87f700541fd426d802a09b2291c015115d04a600a81288a3f0054342451d802a215228dc0151361053600a814c8a3300546a04055802a015228bc0150dbd0f6600a83d88a2b00547ba4513802a1b92288c01519010b1e00a82c6861300541844243802a090a287c0150a6d0ab600a82ac8a1b00542c04503802a1dfa27bc015254113ce00a8c9089e300547ac44ef802a14c2275c0151b6113a600a8d1689cf005434844e5802a3112271c0152051138600a8ca481f7005407d4177802a05da26fc01514e5137600a8bc489b3005464544d7802a312226ac0151d950e4e00a839289a7005444b44d1802a2292267c0151141133600a87fc8993005444f44c3802a256a260c015110912f600a8c8c8977005442144b9802a17e225bc0150bed12d600a85fc896700544234373802a0dca258c0150e75129e00a88348947005439a4487802a1cca1fcc01510750b3632481031da10a8600a861310a9090631d810a83c70bb41758b271622078c01441fb890209020e4c8690f121f743ef8567090d01de0e481fb0e6e237c26c807682b71c640ad83f9005509d600a82ed184906066098015078e00fc6468bfb189206042ce850880a747ec595404f802a2cec50e803f164e45341768391029a358467d8c49025247cc234841d054214e447782cd009e014c7b98f1304e909c61e38270893f1e143a387150ade11dc3f08b8d208d101e5888ccf080e0c7224ec845007912361dd8e1a891306ec1d7448785b600f223bc56f0e2a1f72234c0151f01001e05e800688cf26cc3d4445f90ea435a1f4cabb1f92) (ReplayFast.packedGroup 6 0x254a008c011011201c400d807501b2039c8a8881881cf04ec19d808701ce15bc211832d066210d463e810b020a010c24f820f09e9041638782df03da142c5ff86ce81b301d43878ed902520364198843518fa04140f3803c81b304a476c80d900361c3c19c81aa82533b64073870f0ade04a421a8bbf05aa0b7c966822305a504a62b7818d0086083c094418d834e41fc19c81b104020a3203ac0e700361c3c0c6833b0276073c211810b06623d5c6718c7d0d9e488475a8074839f06cc09d833b010e1c3c2b785e5044e10143568c7d065a10d47b183f3039e142c27a810a831b1c3c76c818d020a00f406c8331086a31f40f3c2d50fbe1a8c3f040d99db21c3c01e801b0356079c06c848483cf1c3c63e92f504150416073801b0e1e159c19c81ab066210d463e8bbf020a073e1478284835703641c0418d8ade17941138129844604a20a6ce610922069a073c0e707c60fb2073c8690e1e3b6407381bb0299039e434870f1db2039c0a6cc7d0fba1f7c2b68cca81cf21a419883b1083e105a040c86902964224455401b8e1e0ccc64c8081003604a409d8423068e0cc43c2875d01cd04a638782d3050d02063878c9906660fbc54b803d0276108c0858331086a338c63e92a680e301c404080d391e22db2040c07100221c3c04483ef01022d3c0f38ac4812f18ac3a983f880e30044044807111da1c3c1f78081047e2062038c01101121ec403880d3012e2cec5b58b27229a0e440a68cfb1ac2090c17684d7025247cc20e8539119206346b78ac2831b2dac34180f503562d74928824a812f034c044801100e2461447482c701ea1c3c341856f0bca04fc3ae8097093e142c54b82df007a10d419d8de0827f3a740028923139a20640578d33078647cc20e8d610efa135c162813f0eda402c69740f79f722c6a069c089039e0042040c5e1031901c634181cf01ee28745b58b2716ba49440f78b4d01022b0c76d8adf00e22c4478f838317c6409c61e8397072a11ac2fa408181ee073c5ae81ef169a494489880811cde2b7a040cb4d164e0bb40b58b8f16d62874434870f043201c44558b111e3e0e3c40881f5120a25542038e7d08f607c4069808103c2360447c890f23fa1af435f82bc83eb0bb447d89110a1a146c6c083730a0a09dc81241ef90d21c3c2b78223173a00f40da833b0d620cc421a8c7d1e0903de0e783ad01ee0b1a0e7c70f10320fbc2df85f3031b393406e823282d721a438785570421013617581f480230044044804d17162d7c0b5828b167a2bec0448333020e20648ae8f6d24462d3c2df86f7158a2b842b78f07080a39840208c7d091e15a403482df03da1f841b382bf01e505ae5af8b8b07a20cac570870102d632a45b6416b96be0d040838b4e809b01345758f35009a2be45798aeb00220224199818d15ce05ac5e08af51b8e041c40c888b24461bdc57485bf15562b1c2b78f07080a398402080a70e1231f4247856917fe0c1c034810b071e07b409d82a50079063657980890682041c574404d8112073c026818d03d707bc5ab418d83d6206413385bf224e063409541eb965a2d4440c92230b7e449c5689109031b15bc38d807f1cc2010419c854b0ad210141938068809b073c044804d16ae06347568b46831b2cd45c48a11066620647b68abd1e0e479458585bb0cae2f9c2c582711f6e0b9a026c04d039e07ac5ae90f1031a3ab45a6418d96760224199856f0e36177c7b6922315862b7c783840500821d04588856905d601a40c684f283d70224199804d039e00440f582bb020e20645958b490be60e8c35b8d3723c62c044e682eb06350aee0448011039e01340f583330b2e1a0c2b7871b0bbe371c40c8f6d0e020f841d183d9084e2afc554860f066210d43bc83071a8a31f416f81ed07760f1c1e483cb0bd61f843678aad0a4a300c77e87af057611c419a84a101d10f661d185df0e3615bc1998f07080a09043bc8307078e0f645644241942a090458643e18bbe1c6c2b7833315622b3420283d99cc20104053848f091615a45ff8069021607b409d91d7019107ae5968caf16b20e8c02783330ade177c18383c716063c1c76e824f0466109c0ed848b086a03a40f591d2860f117c547404d839e0044044816b009a2d9459a8263a1f22d5a026c0890022073c0b582c7009a0c1c1318266860f2cb45a888192446449c884807f15a1099e6e38fb90e022b4a131c04d11d201fe2b7807e82d71d74026816b06660df40858331086a0c4407382630f1223f413341ef9f722d920e7c08900220f441958307039e022400881ef060e23a20f7c8691f8206f40398339067610d40f7803c80bb017456843d18eba013404181670f12108c196812308690c1e008808906820c1c22e432b82961c741959089066231f42144307866621a40de923d0bc21abc2b68567086a422404188e6809f0f8459f4011811200445c58b5f172e2bec59480e5000a24140838b4f0ade1c6c0278d21167a3ee491185e516da2b841998f0700821014589856900d236440c6c1ed05be07c49a7404f96be2e5c0838b4f0e360e641a0804f16da2fac5c885c50d6e206c264818d0e0223e405e8ae1180e2b1417181e119a5094e434871d05c60f440e440118022094c16342e1800a3a72163c12b1031094e00880890ade1c6c1298bcb11da461474e80051246)))) (q (q (ReplayFast.packedGroup 6 0x1765b68b8b00ba26645a7405d96da15fc5cb88690e3607245af8b910c321adc02e8ac5250e34544a4870109922b84175814b05c62c4c84483df17e501765af8b6d010205a45704053808e2e2c04480110036014c0834047808e0b1c023801b0022022402e83e300de1172003cc15000e3a2a037c665036a21a42f080e1247a1abc0cd856d02be0ee202ec0470036022422e8869037a170416d8def085e31e2023c089003600440238b8900a6494402e875d1eb601ba02ec05316d6192c9288b8900ba01be60f8ade80bb21a40a58f5b01020b8c8448c7d0376112c223835d07762132029c0d900a5011e044801b0022011c06c81eb01120364204826700b9011e02981eb00a6011c30c826710d2052c7ad82e31a4e42243a78c7d0eda123496140538e3621a4038805300ea010c076806f211210cc8c1407580e2177c38d856f10d2132c2b4848f077200f416d848880df21a47e081bd246a0282029c0710bbe21a40a582e31a4e0ee40dd85c70911011e078805c8037006c0088089008e014c5c58b9715f6039459e918522ba206491186ff0b7e2b845a78b5f1a42034c30c81b301c20104037850280a7014c5c482c100a62be40238b89003602245ae8f6d24e62b0c33285df036603848ae870115be34dc0208401022a32c40cd405380ea011c0088089230a014c5798ae707d20f0c2b7871b15d618647d291b9138e1db45e088890eba27ac20d405380ea011c00d816f0022022440c80050b7e27346e3808d01223b748e680530dfe0f0c0458b40812300144918a630122284459a8b0b0b762f9c13840918122371a046c005139a20648c286830f62129407c80a9011a165c3258cfb015d02a600289cd12460bb48c28b57166a466418f861907f635843978c7e811b00144e6881905da2ea421b83dd12c2177430c8fa50a0627044e28021015101d6023801101120414572810b00ea3a72023c01b002202240238b8b172e2bec59480e50732041c5cb8b8b010e15bc06c8b5f16da18642e284c510362b1438085e5012a2b82023c01b0112011c5798aeb1f722bb404680d9836a21a42b78128808f006c044801101ee045c5c48b5d0522045c5ae8b89036a21a42b7871b02522dac06c860f008e1d747ad8adf02d31c0465440d990d206d42b7812901b1045e40c81170be606c409541178b7e0e6417681b510d215bc8ac81290d66183c893863b032e140c0a480b304b60d7c08b40f7836a21a40828b190ade03dc094c6650bbe1aca00dc01b071a006c0d5801b031a006c163801b039d039e59086ff162d024637f852c8037039c00d8bca808f2c9c1768b9716d6192c9288b5d171223a45c785e50d6e100a00dc0e711da039c06980e701121c6c2b7801b0c1e0044341804710323a7407c81a6808f1c6c43481c911d23f0440c863b079a34cc215854d0e9e349c62789bb182630dc048880f008e2c82073c0890022039c5c58b9715f62ca40728b5f07320fec35b81db1721039e04485df0e36006c008812915f22e245938b5d05da15e40f38b3b229a0e44073841d08363db40ce82c5158645743808adf1cc20104247848b0ad200f41dc8169045207f40f4934e83cf2d742bc82ed17121c6c0e490f1171e289c4e6915d1eda2f1c38081ed158504a6044801b0c1e00440948af315ca2bac2bc81e715ce46dc8ae91b913821c0436984cf158e222c81783171555079e57585790e3621a40e48af50d6e371c3808ac702960b8c7ad83ab0772015c81781bb1af104a62cb84a50d06079c1768819000a0e646a78bb70a0627348ae89c1137627140f08023121e07bc0ed829b0ca203e432780a916ae2e1459a919907f646e43978274815300144e68ba90152115207cc0f50baa04a2054c95f11660e641768f030bba02a41fd86bb01f1076e38d856f0eba1e242ad87e103b62e3401e41ef800a27340f782a71f820f9431d916e83df177c380852b03da07bc0c8849d15a107be47a8b0283db0f9407683631591079e0f380750215079e58c8b211b8e3db43808aaf15960d8c076401b80360b1c00d81e708762bea0f3c01b031a006c1c6801b039f022408288190be606c690a8dc70dfe1c04295824483572bcc046c08d15d106365c58107969e041c5af410596422c640838b168037006c476818d0036022400880d311d2179407a871b0ade1a0c0d38105164d069e40c82e11d3a46140578923027e0f0c780875d0f1227aa0c6c01b0112036603988e8803702242b780110bbe01c406c8afb15f22b945758ae7230a18641e190310036145206cc08900e2177c00880d91a42042c1768105230a0a9c6e38819025218642ea83fb15621b4c8dc4129800a248c1768b2d14022ad41e182cc82172c6455785d505f503660448071002203645c58b97165203945af9185000a0fec8ae89050dae1c045d28ae1062e2c4a06cc08900e2177c008807501b20416176871b0ade2e2459d914d16ba0e442bc80e723e61074162819d0d5a18ec70a8b8f0eba1e2410540e7924a24842678c1322ba1b4c6b040d981120044038807505da461400289cd1b8e036431d8cfb09762cd459686d307f5036603885df0ade1ab40ce8e9f000a248c531841d166a14ac57f4075964e2c844fa8b19162a15e48ae82b70e022bf418b8aca80e3177c2b788691fce1aac0dd80a118fa0b6c207401b8c76) (q (ReplayFast.packedGroup 6 0xe30c8c330a360d0c001400986e21c3c368808b143a2be45b5925116ba2c4456f8b8f001239bc5a640098c960bac252856f0bca01cc307840300d61af435f809d0012255449d8d0308b211e412a825912ce119482b408b903206f443483710b7e04ac12d8d331fce3f04307863b011a17145028aed05d6022c05f8905139a12ec136885f055e1cb40b6408d86e22bac5a882eb011627341e7876d08ee1d3c157872d09c5022e619892b0986313c043c729096d021601a8047002223a407a808514c6034c5e5902f010e206432586510c9e02bc12d8a0516362bb45a884db0b76051c05c8d1f0a110216044801b02d600d48178011008e0dc4387808501162e5c57d8b6d16be2b845948b910732171430c80051daa11044aa80b91cde2d3c2b78fc10c7638c423c825908ca3424278894912a21af44948c2104ca0ae2045c2c70ade3f042f280730c76183c8178371010e287457c8b2716d649445ae8adf1e3e2c445c7812100d6100c4828955139a1af435f8231116a14a40f940879032096c04385c516360524576408795d6052458c40858112006c023807581560b1a01ac04711d2021403a801b008e1c3c0448087006a04ac98f40358e1e021c2b785e50286089c01a80df07e60b62043cc7317560d846d28db6810b011c4748047058e03d4023807501a6006c00880890ade024c0a18085008e006c387801101121a0c0ab8bcb230a04fa042c9cd186601fc0429251263d021630c91b680ff050457540758112006c02e804711d101760e18869037a0d7c3f6805d010e08aa02ec70f1db200f437788010ace083424b87dd14b631f4062872a808f022400d804700ea01743328f3908b901d63878c991db200f40e592df197a3c8c54b92f514960d9403a8fd90be621da03ac70f1fea178406e81190b6e031463e820a808f022400d804701b219941ab405d810a1c3c64c80f2808f21a43878c991db200f40e592df25d632f47918ff50dde2e7416d8a970ce615b45258c7d01fa3f441b485e101ba1a1a00dc01b058e006c0238011011223b402e8b3d16da43e45af405d9796010c02e806384c62d9202ec04300ba099c0c4405d86e20174764935b1382449c2e28d1f009e28143148b0480bb0dc450082b7160623a4027c71b0ade179403f8e6100820d842a58569052601a40dc815c808702bc40c401b80220224021801b1716041c2b7871b16be45740988701158a0174570401b80c610ec031804700362cd490a935a8037018c023801b002202240278b4d1d5a2d72027c04f00e9018e02180470112018c579808d00e1018e044871b0ade010c023801100c62be49178b5d00ba0dfa031c0890086011c031808d1fb1018e0448043008e006c008809100c602341b5808b01d60fcc197408d8cca0232031c5df0e3615bc02e8edd1b8e018c2bc813113ca0adc556406387462ad45008b0311260f1c36d8c051b0901762ef86650366038402086ad00c60172048c665165a04c4558808d81c2316202ec569222a0452021c04700862e2c0838b9715f62cf4008808916be3b24098915d26b62704562870117ce2b840ed831717222c4c1fb86b705d6080a021c0430876010c02e808d168e106456c408d80ba010c0238279245101d613c8dc680bb010c02e92151031017602180470036004404482c1009f117414a804f0af220642e989fd16560adc5804043808e010c5798ae7075e02240218aeb008e2b9c57981db1b3a2bd402e806f91162aaa02ec6b700220224575857915f2186457389ed0ade0c5c73080a715c61c2423c846519da46d454783a72586273c17b82f5074a113427c835508b5010e04485df0e3615bc023801b00220174038806f06d6010c265848f091600f403a922f0117022c0988dc70e022aa2045cb2d1402225203ac31907f901c65ab8b35157a17549ad406f80de2cec5ae888b158501be0ed82190bbe01c430c857902622ac455f89e507463b243bc82b7138226ec5478be712fe304c1e483cb00dd01c60ed8b2d156a2d641d1807116060f1c6028cec80e3177c596881907462ad40ed8b59033e280410c836d0f620c4c1a682990c3e2f9c4bf80b500de27344ea8c331256222429382e709ba35ac30e885f0d820f5445f842111e6049c327829f096a040c659406f886e30dc22a863b11ba16d423c81d1136d017604485df0e36011c00d801100ba01bc5088b8916ae2cd456c86190af23b241d989bb161624a407189e3007a0fc42dc83351d3e122c15f8209056218ec10584b918fa047c087406f81120044023805d245e0224008804700ba177c00d81890af2371c3808acd13d23b2415b89bb1592304c07189e3007a0fc419a8e9f057e18ec7e9880e80bb03d438d856f094a165c3418219062e398423c848f007a0a6402e806f170a28445c48b57166a47945858619074616ec17586570a2a2a3c68f80b902ea0c2a037c06f16ba1d045888b8f0af22a7c17586b7099e273a037c81900de1864038802113e213dc4fc40718af201c47648241056e27044dd86b712fe133c60989b705de10dc12b81f880e315e459b8aff0d6e0bac05f84cf099a05b44e7890b04da217a037cb2d14022c0c2ee82b7112625742c2858303ee12fa02ec75d0545014e5968a010bf62c0a023c01b002202240238b8b15f6014c5b6805d08122b843808ca916bd) (ReplayFast.packedGroup 6 0x154424184c6808b2db45cb81ff14f62ca402280051e3a46740db89550daa3ada005c75d08fe1c741718cd30082054c1098b99007e002c50e8e8516d62e045c48b5d2262014c1b680510c2204744e783930ff2148a029cb5d143a07fc1718a7b164e01141768611233a0e4c1e7812f0da639ac4ba400b8eba1c94252847f0e3a0b8c1a78b99007e1ec40058a1116f62d945ab8e7f05fe188c80b83930e1a333409782ad130e25cc4cb850f0f05002e23f840b17320c4c3d8800b06da03c40288619000e25544e6811d086e07640d68b630f0205fc34c4007982a0cf4003405187be1d740b3804d9b321e22005c75d08fe054c0ff871d05c6334c0208213173229ec8ce800b05da00144ba89cd008a076402481ad0da61b645b18b55108213a2024c1b70c2604ba022c17324d601a41888a5b026d005e01f90df173246749b280e7000a25544ba89cd1c7e00545b28b471cfe2e1466682ad0ef6115445980a5095a3f3c0a88692802b1bfc5a09257169100460088003006e0cdc009844506f6005c5798015047e01e4574401780060cdc0088013006e11141bd8351157a005455985f300f100562b785df1eb6006c0c886cb059d004e12f8036802300fc00180370626007c20580170022004c4f68afb15f22bc45798aab249a0444320814f031e25341c488a30af23a2c25b858d020202dc27e8451004a1a3c23686bb12e624b403382a080270044001801f002e102c01f87b106a22b1455d8ac3157a27943208613142e0e24003818f12ea273434782ad002900460018337006e005c1bd801f05c6013438e803f002201142f692b3064216d42db80eb21e900460018037003e0dec024833705c6013400d801301d603a40088375047a00f2026c1ff1359004e00983210b7901261ef827a8037122c2478dbb148d005e001801f006e00fc7e4801715e22bcc1eb82490325005e001803f006e007c7e480e3002603d419b847f0492479c00b801b00874d948ce401b80362e5c5c48b4d0dfe375200dd1e70006007c205803f0f62184c00d8b8b16424c8c5ab8c271c6a19046a282ed0af20fec4dd805107420a7200dc613003600144e6818f169e2ea43af8035800a27344ba8bbb002b05dc00a401b831e2c5a00bc3db05c61c7407183210b7a3a3c6dd854b092a14f43f08c7d0266043a009c01f006e29fc096847f15c9000e01f80170026000c431878d0e1e32241ad4013806a2f2c01a88e9006a0b1c0018017011e005c2f2856f009200d4001886300360d4c009847d008602543339262809300d400b801b00060d4c009847d0052010c02782c680874614021847305da206469991d10d6e488c1fd8ad0807730cc7d2807e806b000c00b88630cc6006c01a88190be615bc0df8129031641da01ac003002e218c33185e10351005e37a80170036000c74b835300ae013200bc6f50186006c00b922f002e00d400d800306a6004c23e803b008e013417583a300a61adc1fd80b0802f032c00d800306a6005c5bd8b3526b6173c5ab4017806a165c00d800306a6004c01d86b7008e0124026801700af479c9ad404d864a206200bc0410bc6000c1a982eb0e3a006c009847d07460fec5008b550c260b9c2818309138202cc0f084cf01de3dbc02b8c7d13b23dfc02686cf01c204247b18471002e08a202bc5830b0a02cc2f180f500ca05141c592170022229c25f81c70d0e467c087404d98fa37dc0344049808e0bac23e91850132397c1fd8905124645dc5968b550342184c04d8502808f2bfc092935a80770d1440c4035803600d4023915c806b043440c401b803600ec001835300d600d45b58b11009a01245c4404d88fa15fc43281e300262e3c513890513322d340eb808115be0134561403580d6000c01a80498f1a10b201ac06b003600ec0018353002611f402f8057224e00d45b28b5716162af456c861905d602f40678d1507ce08741128178806b449c1b880730d6e021402482eb183e00d42688ad1017a307430c8a9280932c0c55680491591021660f8ad280e72d6455f804915b5015e04288b916ae2b6402b8e6f168d015e0de88650ade1794039896900ae10942234085810204ac13c881a810306f4432856f0bca01cc7e0896900ae199c3348f292419017e035801b0076000c1a9801308fa075c047812b010a017c0408d7f0209021645c8eec810340bc040857f1682200c55b4081a2a2289c482895510361bfc5a08b0105922aca035c01b0de9011e0298047067d017e5ac8abf0baa2c8c5ac87b91cf5014e5ab880516f5011e40280b08077000c00d82150de900d655e8c1f1551006e02f80028023122c72d4003807e011c01a800300222cf45b68b5f0fd62c4a008c003006a011c00d801101122f2c47486d10012186440c85bf015e04ac12d85c5078e1eb45768323098202cc0a68041044100261b88aeb16a22cb45008b0300a60bac325889305120f1c5f384bd03a63a0c10d4003806a002457d8b5f1626000c1598ac48007002457d8011008e0dc401a8b1316be2db4042836d00361c3c3688089010200ec5708b91000618ec7e0852080072b845cb82eb0b8a110430c8a210006255471d8e311cde034423c8b4f0ade09642328d0909e2252435f8929194e12da001c61905d624ac26180870005002602388e9010a00d4008804700360224040803b0011))) (q (q (ReplayFast.packedGroup 6 0x2d046b18b5080671b9c370802983a607e200dc47f006e001c00183331a6e0b942df824f003617ca012c029086a0cb44b781228047009418a40218042008c0d289f080530ccc1be813502fa01ec10b825c80230044130800c804b47340aa888c8023003400880159dde2eb456c4011801a001c5d6915d24120044153400d80062e1c57b800d002a000c57b8007004a00dc1a88ac102aa4d72012c015103100664688028802f0d8c0de805b0eca3dc421a83b1006500461b181bd002100560018b8715ee0034003800304fa000c70b8363037a0e1c008c71f0031001e003800300222bcc926927a8023000c003801106a22b041df8abc802300440038bad05850046003800316fe3c24560400d88fe24ca003c007001a38b400880151dde2b6200ace2d000624ca008ce2d000624cc5c3400d800e0034013847f077a1bd2006c007007e000c3e8800d08fe2bcc57b8ae51f924afa006c00d000640ec0038f93175a0fd2003c007006e000c00880371032000c2e7843880232dec5d68b7e801f000c02c8af2800f0d8c003883f08fa009c1f58cdf095e003c01492a917a2366452d8e73007a2184276863b0e8a1d3c0788beb0ec6262408f823b0c32129c4dd89290971003e5cc800312e22e64001936d0c2600fc0018beb233a2e8c9b080051a9e3c744aa8975138225341688b690df22d92003c003000e2bc45798af7257e000c57b813d15d2175c5e440078022000c0078fc917324db4008800f1f92001c001903b06262e641b68003007e102c078862305fe467400a8a11170e2d9473f8393127e13ac27282ad15261a6418281770a3100563118b99000600fc5e48a1905962da41c98ccd0db21b4c2744011800600445a6813d173225c2008c003172634e45c0400f800640ec18980f500222e649b68b99007e46745d193610c4600146f5895512ea27344e084d51c7e13ac4a683d30afa058c1bb800f26dd004609e800326b203fa006cfc90de9002e0018d76800f000c003935922b9001e09e86f48007000c0058037061a001a005c00b000e000c01b81c301b60d640018037000e0174005c003003e001c0018037218611fc57881650006001c01b90c308fe0dec01f83370fa22b94115908517a21e3c1068a5b092e2002003c003000e0d4c117800b000e000c10a80368017000c00f8007000600dc19b886507d61562003c0070022000c01b8337002a2bec5798aed00160dec08d82e310d2094c0a5871d075236740068017153e0eec224844301fa06ec1db8f5b0861005e0018337006e046c1bd82e310d2052c006825307522be44e789cd12fe141c5748f5b08261d3c63e80fd08ea06ec03e8dba801700540088aed15e6001c0018037001638dc0278c6c801700540088aed15e6001c001800b01b61c040d14015800e0044001835108fe08bc0058abd158a000c1a8847f045e002c55b886905c600dc19b825302960ea43bc800d07fe25f44e68507153e2acc1dd80fd1eb500361ef800c801721a41718003006e3bb445581bd061d001e0038af115e6064c001803f0022001c579800b15f60dec38e8aed15e2396457c89ed003e102c5cc83790bd20e24311919d029e15544ab8ccd0db2168a005caed18da2bec5788003003e102c5cc84a515da396457c89ed00060cdc3d8837915d61364311919d029e1c044a68957158e357454985a50b463bfc13580b3019a1b6448b84e6800f00445cc8003003e00fc1a88007156e2aec5628abd0016272c559400b8c86000c1a889e51586002c1d49257139e27344ab8c3305fa35ac31383c1002a15dc1c440159c2a07ec2d1400b894a190c001835113ca2b0c23f871d05c6102c01b87b10eba0e242bb82ff0c460e4c15680ad006a492a003c00300222e6400f80370f62002c0128007171601e45a7400788fe0d442058313002e0f7c0788015000e3a1420840159732010a003cb99007e0bfc311800714222d945a38e7f170a405c15a83930952333434b872709d1001e00389cd002a4672003c623182a30cc4c6800700a20cf417c8251060a2a4c2c7859516ce2d046f387f70af611ac1ce84b10dfe0dbc1da40258eba002c0018037003e11fc38e82e3009a060a005c003006e004400f8b99007e002c0128b9717162e0c5af82e917d62e4417f86b7099e13244e0894905f20c142c74025800600dc008801f001611fc0a981f1094a2e6401f80451d0a2dac5c08b8916ba14bc8788b8f2262273c4e986b71c2a25344bf89790dd20bbc18082f1069212040128590808b000c23f8037040e007c0a981ff04260044005826f03e20104252871d05c62e6401f83370f6201141ef80f1046a014c0038975139a012477081d880a70e149499089027611bc06440519866251417c404580060d4400f840b00222e6401f87b1008a28445bd8b6516ae39fc590917505fe0e4c1568034808b000c1a8801f08162e643d8804512fa27340288a0d16c62c7c5be8c1716aa13641cc86b7153e47f44dd84ef1ad6025c2a34051973214440288ba91c7e115449c80530c86495c8ea803480a72d9c5a886b7136e30dc22b8f1c80a32c6c92b8b22808b01fc0028b1f23262c8c6f482ff1c29002e23f815303fe1c741718cd30082084c5cc803f0f621d740058b9717162e0c5af82e916da2fac0228051000e06dc4aa89751d863adc0e080cd08f2) (ReplayFast.packedGroup 6 0x4117915d0e0a1c1c002802d001d007600a8001045e0014001883f000e1c1c382800f002e087c5688ed302622aa200bd3191756369451b401580160004117800500062d6c098935b15823b4c1c34013800208bc00b400f800208bc01f800f002a004c5704015800a39dc6ad85931031004e0018c64801f0014001912f1ab62cfa005c001045e2cb414b8001000a000c59c80070e0a2cac5968707159a00bc7b68ab0800f0004117915c800b001400e80030016001c0058001001e2e7c002801d08fa000c1d18013170e2d5c58580711d92186417589c122ba13dc9ad83091a3e1bdc90480b30b7e173c0f080150652461c020866302e2009c590822d003e0d2c01e848f0499007e002801d05d6003c01f8001173e48b40f8831d18ce0eec066801f23b204540c38e72804f00040078b9f000a00740098b0b05d6002c1d1847d16ae1864184803f07f6073476489c71112270468f8be7237e086c1234013800a007400590790016004c2cb8005003a0e8c007803f00022e7c23e800314322d6c5878ec90c3204c417589c122ba13dc1fd8d1f01721ae435d86d70a020c7463388b1078a035a00fc0010006028a007c00b000a007400780630027000c002801d20f2004613e935a801f001400e8001045e0044009807122ba4824007801480270044002801d20f2002a008c005003a00041178003170e2d6c098915d15824d64499800f9af6198c69b400b8002001400e822f00062cd45d68b38800b000c0008011000a004c00f8013000a00045cf800b001e00fc83c8a1116ae2c2c8f282eb004717ec32b8f6d17ce347c05c827119e220640c08920803f00043504013800a00045cf800b001e00fc0018b8714322ce45ad8b0f056e195c2c3881880232bec5c58b9520f22cf2003cb8920f22e4a002c005000600040038013045e07745764007800619140038015000e0014001800122ba2eb45d18b3502b2222c55e4007800a000c5c388191c2e05644994005800600048c380032076000400f809f00060014140800103c900160018ad915ba2b5c4dc8ad08003001c00288bd0001001e000800715f2004401380368023001c5e58007000200140018b930032012c5a64007804600dc008800300522bdc576800701b61c1c0d14029804600dc0008027a18611fa011c0230022000c0e24023804600444744025882a2bb2011c011000201d400240178006077a008c0050002004401b801721a60dea00bc1610001004600b80110002001400c915d0e0a2acc0988b3e80333ce424986650fb5005e00880012012005c0258ae8802f000480480250022005c00c804b169d00660018001000a402400c85e1007e00bc38981130182009c0148033010603c48ae8705006a26ec6098039073e008c3b692491856138201cc5e1022603ca01ac619005e3e946a9838f169237b410280ba8067012c58b4029828e05243b6863b0555009e0178b01035e2c0a012c0050bc2000400183ef049e08cc24c849b249201b400c802386c61c4c16b80c68023000c00880030002006e40c9009070d005e000800521a6005c0b0801b02623bbc568401b82c23bbc5544019843e457200bc00102c2000c1798fc900232b040988b5a801b25b409c4005801a001401b80c2801b001401b800d23ce2062002c001000a009c1f5801119ae11fa008c001000a00b437a400d8002003401b90090de9003600280270006000466c847f1da60712003d0c300010016001800d15ee001c01b8337000a2e64000919d0dee1c1c206400d800e00dc000847f000a2e648ce86f71b59001e37a8005807e00143e88007006e11fc87e837a800f030c000800500064574804821e800b0004002833717ee00da002c2690003000c0008b9317122be40028ac306a22eb2002c00300022e4c57c800508fe0052002c001001a2dac0018b931712001c00281550c722d32006c007000600045c98b89087a001601b8bac8003001c0018011066e00dc0008af308fe0d4455e81bd000a2e2c43388d107d6262c00c80d50fde0b743348bc308ce0eda002c001000e004401b8af308fe0d4455e843d001a000c0114001800200340028aed0df2068a002c001001a001c37c8011006e4674002837b1d46038c52589e31b763a42002c159089d00060088037000211fc00686f9000e0014362815502564672002c011006e0f7c003817b148e198424a9232800300441a8847f001a1be401b80070002001400b8ac516da05547e28b4e802f2a6c01c400588fe10f41a88f9115890006000801106a20d3c23f800d0df200dc1898007007e102c3b98017000a25f44cf89cd233a13845d884370ca2118458d815517522d0421088ef003612ac019401b84fe01543e1400588fe00141ff8155046d005e3b986f9062600fc139800512fa27348ce84e1175210dc2df863b0ca216d423c8032800300441a8847f006e001c23e801b00022b1414a8155221d0006008803700360d4423f800d0df2001c0008025002e4014078401788c2005c5b3402587be3f240128abe803711f40088351001a1be401b800700362b14181839a803700441a7800d0df200dc1898007007e1dcc00d803500861954329919d0b3601144be89cd0dce1b846c282a90051011623f8037000a0ffc0aa819880871dcc01f8bc90976171403f89cc806b11fc01b846102aa)) (q (ReplayFast.packedGroup 4 0x3cd400380050006000457b915d0e0a2ba45758707158e2b9c017806e800f0004117800916ba49cc007800300122e4c00280070e0e1c1456f8b4d005e00640064009800208bc01f80050da2000c00583a3002a005c0048beb0022001c37b87070e0a034c23e8013120a20640e285bf224e096c0958b9926be08e402082eb005634cc3a88e2901f627044e180b317ce133c21f8d4b0d7e01843b687a1007a05bc0d98115019a319c45b8076802711f41d1800500060004619803b10423b245ac8ad102b62cfa004c017002a002c000822f0026001c0048923139a206412d83c71b0a1edc7804009800e005c00980150016000411780050da230cc47d82e709ba137c3ab87b3003a006c30c8008803b00041178818803700841d1825b078e075428f83a70b1614d200bc00b000208bc0028003002e006c00e80070e0a087c5a78b3f26be04c4559935b0072479a00ec005000208bc3888493103216fc0ca401b802e00540058001045e00fc00286d10036001c3828b3f160227f417583c70045006e00280150016000411787111e46124c3b686f303e2006c00c804680370bac1e384f2802f000411780050006006c5274015801e000411780050006206447482830255003e000822f000a000c00a801d22ba1c1c0078017043e00c4570400f802a) (ReplayFast.packedGroup 0 0x280030002001c57b8009006e38dc08d81851cee0092004c00715d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h60 h64 h114 h122 h188
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u60 (R u57 Z3001 57) 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R Z3917 u106 106),Z928,Z928⟩,Z1582,Z2311⟩,⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z3991,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2434⟩,⟨⟨Z539,Z3570,Z539,Z539⟩,⟨Z1272,Z4065,Z1272,Z1272⟩,(R u6 Z1915 6),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1462,(R Z4145 u126 126),Z1462,Z1462⟩,(R u57 Z2078 57),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z3937,Z958,Z958⟩,(R Z1612 u64 64),Z2340⟩,⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),(R Z4011 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1797,Z2474⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,⟨Z1346,Z4084,Z1346,Z1346⟩,(R u70 Z1951 70),Z2692⟩,⟨⟨Z749,Z3828,Z749,Z749⟩,Z1493,Z2181,Z2849⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z992,Z3955,Z992,Z992⟩,Z1634,Z2385⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,⟨(R u71 Z1156 71),Z4028,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,(R u122 (R u114 Z2578 114) 122)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1383,Z4103,Z1383,Z1383⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨Z787,Z3876,Z787,Z787⟩,Z1537,Z2224,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3263 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,(R Z3975 u126 126),Z1037,Z1037⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨Z507,Z3510,Z507,Z507⟩,⟨Z1204,Z4047,Z1204,Z1204⟩,Z1880,Z2615⟩,⟨⟨(R u70 Z670 70),Z3729,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,Z4123,Z1409,Z1409⟩,Z2039,Z2783⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,Z1562,Z2256,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3011 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3921,Z935,Z935⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z3995,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,Z2446⟩,⟨⟨Z559,Z3577,Z559,Z559⟩,⟨(R Z1291 u58 58),Z4069,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨(R u71 Z717 71),Z3795,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1478 u125 125),(R Z4156 u126 126),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2124,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3943,Z976,Z976⟩,Z1619,Z2345⟩,⟨⟨Z391,Z3413,Z391,Z391⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1802,Z2480⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1354,Z4089,Z1354,Z1354⟩,(R u7 Z1965 7),Z2706⟩,⟨⟨Z760,Z3835,Z760,Z760⟩,Z1499,Z2195,Z2855⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3235 u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z3959,Z1000,Z1000⟩,Z1638,Z2392⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3469,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨Z1181,Z4033,Z1181,Z1181⟩,Z1849,(R u122 (R u114 Z2585 114) 122)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4108,Z1387,Z1387⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3880,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,(R u60 Z2229 60),Z2888⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3979,Z1045,Z1045⟩,Z1698,Z2418⟩,⟨⟨Z516,Z3521,Z516,Z516⟩,⟨Z1213,(R Z4051 u90 90),Z1213,Z1213⟩,Z1886,Z2620⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1425 u90 90) u124 124),Z4128,(R (R Z1425 u90 90) u124 124),(R (R Z1425 u90 90) u124 124)⟩,Z2048,(R u114 Z2792 114)⟩,⟨⟨(R u114 Z875 114),Z3905,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1566,(R (R Z2272 u106 106) u124 124),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3015 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z3927,Z945,Z945⟩,Z1593,Z2330⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,(R Z2459 u64 64)⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,⟨(R Z1295 u58 58),(R Z4075 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),(R u114 Z2676 114)⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1482,Z4161,Z1482,Z1482⟩,(R Z2141 u58 58),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,(R Z3947 u90 90),Z981,Z981⟩,Z1623,Z2353⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1142 71),Z4019,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,Z2485⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,⟨(R (R Z1372 u89 89) u123 123),Z4093,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2719⟩,⟨⟨Z771,Z3841,Z771,Z771⟩,Z1510,Z2205,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3246,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z490,Z3488,Z490,Z490⟩,⟨Z1189,(R Z4037 u106 106),Z1189,Z1189⟩,Z1854,Z2594⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u60 Z1391 60),(R Z4113 u106 106),(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2011,Z2755⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1547,Z2236,Z2894⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3316 u124 124) u126 126),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1054 u69 69),(R Z3983 u90 90),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 Z1722 114),Z2422⟩,⟨⟨Z525,Z3546,Z525,Z525⟩,⟨(R u57 Z1226 57),(R Z4055 u90 90),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1445,Z4134,Z1445,Z1445⟩,Z2059,Z2808⟩,⟨⟨Z898,Z3909,Z898,Z898⟩,Z1571,Z2278,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3931,Z951,Z951⟩,Z1604,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,Z1786,Z2467⟩,⟨⟨Z577,Z3606,Z577,Z577⟩,⟨Z1327,(R Z4079 u106 106),Z1327,Z1327⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2172,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z3951,Z985,Z985⟩,Z1628,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,(R u57 Z2502 57)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨Z1376,Z4098,Z1376,Z1376⟩,(R u7 Z1978 7),Z2724⟩,⟨⟨Z778,Z3868,Z778,Z778⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2220 u105 105) u123 123),Z2871⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3259 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3969,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨Z501,Z3498,Z501,Z501⟩,⟨Z1196,Z4042,Z1196,Z1196⟩,Z1866,Z2600⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u60 Z1395 60),(R Z4118 u106 106),(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z2028,Z2768⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,(R u60 Z2242 60),Z2901⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2429⟩,⟨⟨Z530,Z3563,Z530,Z530⟩,⟨(R u57 Z1234 57),(R (R Z4061 u90 90) u126 126),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1453,Z4139,Z1453,Z1453⟩,(R u57 Z2070 57),Z2817⟩,⟨⟨Z919,Z3913,Z919,Z919⟩,Z1576,Z2299,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u60 (R u57 Z3002 57) 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,(R Z3918 u106 106),Z929,Z929⟩,Z1583,Z2317⟩,⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z3992,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2435⟩,⟨⟨Z540,Z3572,Z540,Z540⟩,⟨Z1275,(R Z4066 u106 106),Z1275,Z1275⟩,(R u6 Z1918 6),Z2657⟩,⟨⟨(R u7 Z706 7),Z3791,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4146,Z1468,Z1468⟩,(R u57 Z2081 57),Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z964,Z3938,Z964,Z964⟩,(R Z1613 u64 64),Z2341⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),(R Z4012 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,Z2475⟩,⟨⟨Z596,Z3615,Z596,Z596⟩,⟨Z1347,Z4085,Z1347,Z1347⟩,Z1952,(R Z2698 u124 124)⟩,⟨⟨Z751,Z3829,Z751,Z751⟩,Z1494,Z2191,Z2850⟩⟩,⟨⟨⟨Z188,(R Z3232 u64 64),Z188,Z188⟩,⟨Z995,Z3956,Z995,Z995⟩,Z1635,Z2388⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨Z1158,(R Z4030 u126 126),Z1158,Z1158⟩,Z1846,(R u122 (R u114 Z2581 114) 122)⟩,⟨⟨(R Z630 u69 69),Z3689,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u60 Z1384 60),Z4104,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨Z789,Z3877,Z789,Z789⟩,Z1538,Z2225,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3298,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,(R Z3976 u126 126),Z1039,Z1039⟩,(R (R Z1687 u105 105) u113 113),Z2414⟩,⟨⟨Z510,Z3515,Z510,Z510⟩,⟨Z1207,(R Z4048 u90 90),Z1207,Z1207⟩,Z1881,Z2616⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4124,Z1418,Z1418⟩,Z2042,(R u114 Z2785 114)⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,Z1563,Z2258,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3012 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3922,Z937,Z937⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z3996,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,Z2448⟩,⟨⟨Z561,Z3579,Z561,Z561⟩,⟨(R Z1292 u58 58),Z4071,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4157,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2130,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3944,Z978,Z978⟩,Z1620,Z2346⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4016 u90 90),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1804,Z2482⟩,⟨⟨Z607,Z3625,Z607,Z607⟩,⟨Z1365,Z4090,Z1365,Z1365⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨Z761,Z3837,Z761,Z761⟩,Z1500,Z2196,Z2856⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3236 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z3960,Z1001,Z1001⟩,Z1639,Z2394⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3470,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨Z1184,Z4034,Z1184,Z1184⟩,Z1850,(R u114 Z2586 114)⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u60 Z1388 60),Z4109,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,(R u60 Z2231 60),Z2889⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3311 u124 124) u126 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z3980,Z1048,Z1048⟩,Z1704,Z2419⟩,⟨⟨Z519,Z3522,Z519,Z519⟩,⟨(R u57 Z1220 57),(R (R Z4052 u90 90) u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2639⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1427 u90 90) u124 124),(R Z4130 u126 126),(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩,Z2049,(R Z2803 u126 126)⟩,⟨⟨(R u114 Z878 114),Z3906,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1567,(R (R Z2273 u106 106) u124 124),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3072 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3928,Z947,Z947⟩,Z1598,Z2332⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,(R Z2460 u64 64)⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨Z1322,Z4076,Z1322,Z1322⟩,(R u70 Z1940 70),(R u114 Z2677 114)⟩,⟨⟨(R u71 Z727 71),Z3816,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1485,(R Z4163 u126 126),Z1485,Z1485⟩,(R Z2142 u58 58),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3178,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z3948 u90 90),Z982,Z982⟩,Z1624,Z2357⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4020,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,Z2486⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4094,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),Z2721⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,(R (R Z1529 u90 90) u126 126),Z2214,Z2860⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3247,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z3964,Z1013,Z1013⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨Z493,Z3489,Z493,Z493⟩,⟨Z1191,Z4038,Z1191,Z1191⟩,Z1857,Z2595⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,(R Z4114 u106 106),Z1392,Z1392⟩,Z2019,Z2761⟩,⟨⟨(R u1 Z808 1),Z3885,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,(R u60 Z2237 60),Z2895⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3317,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1057,(R Z3984 u90 90),Z1057,Z1057⟩,(R u114 Z1725 114),Z2424⟩,⟨⟨Z526,Z3550,Z526,Z526⟩,⟨(R u57 Z1229 57),(R Z4057 u90 90),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1450,Z4135,Z1450,Z1450⟩,Z2060,Z2811⟩,⟨⟨Z903,Z3910,Z903,Z903⟩,Z1572,Z2280,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u60 (R Z3076 u58 58) 60) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3932,Z952,Z952⟩,(R Z1609 u64 64),Z2336⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1789,Z2469⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,⟨Z1328,Z4080,Z1328,Z1328⟩,(R u70 Z1947 70),(R u114 Z2685 114)⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1490,Z2175,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z3952,Z986,Z986⟩,Z1629,Z2382⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4024,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,⟨Z1378,(R Z4100 u126 126),Z1378,Z1378⟩,(R u71 Z1988 71),Z2726⟩,⟨⟨Z781,Z3873,Z781,Z781⟩,Z1534,(R Z2221 u123 123),Z2872⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3260 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3970,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,Z2410⟩,⟨⟨Z503,Z3500,Z503,Z503⟩,⟨Z1198,Z4043,Z1198,Z1198⟩,Z1869,Z2601⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1396,(R Z4119 u106 106),Z1396,Z1396⟩,Z2033,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1555,(R u60 Z2243 60),Z2905⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,Z2430⟩,⟨⟨Z531,Z3564,Z531,Z531⟩,⟨(R u57 Z1235 57),(R Z4062 u90 90),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2653⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1454,Z4141,Z1454,Z1454⟩,(R u57 Z2072 57),Z2820⟩,⟨⟨Z921,Z3914,Z921,Z921⟩,Z1578,Z2301,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 (R u57 Z3003 57) 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z3919,Z931,Z931⟩,Z1584,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),(R Z3993 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2436⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,⟨Z1281,Z4067,Z1281,Z1281⟩,(R u6 Z1920 6),(R u60 Z2664 60)⟩,⟨⟨Z709,Z3792,Z709,Z709⟩,⟨(R (R Z1476 u89 89) u125 125),Z4153,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2083 57),Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z967,Z3939,Z967,Z967⟩,Z1615,Z2342⟩,⟨⟨(R u1 Z383 1),Z3408,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4013,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,Z2476⟩,⟨⟨Z599,Z3616,Z599,Z599⟩,⟨Z1348,Z4086,Z1348,Z1348⟩,Z1958,Z2700⟩,⟨⟨Z755,Z3830,Z755,Z755⟩,Z1496,Z2193,Z2853⟩⟩,⟨⟨⟨Z189,(R Z3233 u64 64),Z189,Z189⟩,⟨Z998,(R Z3957 u106 106),Z998,Z998⟩,Z1636,Z2389⟩,⟨⟨Z448,Z3446,Z448,Z448⟩,⟨Z1163,Z4031,Z1163,Z1163⟩,Z1847,(R u122 (R u114 Z2582 114) 122)⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨(R u60 Z1385 60),Z4105,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z790,Z3878,Z790,Z790⟩,Z1540,(R u60 Z2226 60),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3299,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,Z1693,Z2415⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨Z1210,(R Z4049 u90 90),Z1210,Z1210⟩,Z1883,Z2618⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1423 u90 90) u124 124),Z4126,(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩,Z2043,(R u114 Z2786 114)⟩,⟨⟨Z856,Z3903,Z856,Z856⟩,Z1564,Z2267,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3013 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z3923,Z939,Z939⟩,Z1588,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3997,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,(R Z2456 u64 64)⟩,⟨⟨Z563,Z3581,Z563,Z563⟩,⟨(R Z1293 u58 58),Z4072,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),(R Z2670 u50 50)⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4158,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2138 u58 58),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z3945,Z979,Z979⟩,Z1621,Z2348⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4017,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1805,Z2483⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4091 u106 106),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨Z766,Z3839,Z766,Z766⟩,Z1502,Z2201,Z2857⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3237,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z3961,Z1002,Z1002⟩,Z1640,Z2395⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨Z1186,Z4035,Z1186,Z1186⟩,Z1851,(R u122 (R u114 Z2587 114) 122)⟩,⟨⟨(R u6 Z644 6),Z3710,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,(R Z4111 u126 126),Z1389,Z1389⟩,(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,(R u60 Z2233 60),Z2890⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3312 u124 124) u126 126),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1716 u50 50),Z2420⟩,⟨⟨Z521,Z3524,Z521,Z521⟩,⟨(R u57 Z1223 57),(R Z4053 u90 90),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,Z2051,Z2806⟩,⟨⟨(R u114 Z884 114),(R Z3907 u90 90),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1569,(R (R Z2275 u106 106) u124 124),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z3929,Z949,Z949⟩,Z1599,Z2333⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,(R Z2461 u64 64)⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,⟨Z1324,Z4077,Z1324,Z1324⟩,(R u70 Z1941 70),Z2679⟩,⟨⟨(R u71 Z729 71),Z3817,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1486,Z4164,Z1486,Z1486⟩,(R Z2143 u58 58),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z3949,Z983,Z983⟩,Z1626,Z2359⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,⟨(R u71 Z1146 71),(R Z4021 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2487⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨(R (R Z1374 u89 89) u123 123),Z4096,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2722⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,(R (R Z1530 u90 90) u126 126),(R (R Z2217 u105 105) u123 123),Z2865⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3257,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z3967,Z1019,Z1019⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨Z495,Z3491,Z495,Z495⟩,⟨Z1193,Z4039,Z1193,Z1193⟩,Z1860,Z2597⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1393 60),(R Z4115 u106 106),(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2022,Z2762⟩,⟨⟨(R u1 Z809 1),Z3886,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1550,(R u60 Z2239 60),Z2899⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3985,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u114 Z1731 114),Z2425⟩,⟨⟨Z527,Z3551,Z527,Z527⟩,⟨(R u57 Z1231 57),(R Z4058 u90 90),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1451,Z4136,Z1451,Z1451⟩,Z2061,Z2814⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,Z1573,Z2283,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z955,(R Z3935 u126 126),Z955,Z955⟩,(R Z1610 u64 64),Z2337⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,Z2471⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,⟨Z1344,Z4081,Z1344,Z1344⟩,(R u70 Z1949 70),(R u114 Z2686 114)⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,Z1491,Z2177,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z988,Z3953,Z988,Z988⟩,Z1632,Z2383⟩,⟨⟨Z437,Z3439,Z437,Z437⟩,⟨(R u71 Z1153 71),Z4026,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,⟨(R u60 Z1379 60),Z4101,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1991 71),Z2729⟩,⟨⟨Z784,Z3874,Z784,Z784⟩,Z1535,(R (R Z2222 u105 105) u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3261 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z3971,Z1032,Z1032⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨Z1200,Z4044,Z1200,Z1200⟩,(R Z1874 u5 5),Z2604⟩,⟨⟨(R u70 Z667 70),Z3725,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,(R (R Z4121 u106 106) u126 126),Z1406,Z1406⟩,Z2034,(R u114 Z2780 114)⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1558,Z2245,Z2906⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3325,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2431⟩,⟨⟨Z533,Z3566,Z533,Z533⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,(R u57 Z2074 57),Z2821⟩,⟨⟨Z925,Z3915,Z925,Z925⟩,Z1579,Z2302,(R (R u57 Z2929 57) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3010 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z3920,Z933,Z933⟩,Z1585,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),(R Z3994 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2440⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,⟨Z1283,Z4068,Z1283,Z1283⟩,(R u6 Z1921 6),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z714 71),Z3793,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4154,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2121,Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3940,Z975,Z975⟩,Z1617,Z2343⟩,⟨⟨(R u1 Z386 1),Z3412,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4014,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,Z2477⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,(R Z4088 u126 126),Z1353,Z1353⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨Z758,Z3833,Z758,Z758⟩,Z1497,Z2194,Z2854⟩⟩,⟨⟨⟨Z190,(R Z3234 u64 64),Z190,Z190⟩,⟨Z999,(R Z3958 u106 106),Z999,Z999⟩,Z1637,Z2390⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3467,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨Z1168,(R Z4032 u90 90),Z1168,Z1168⟩,Z1848,(R u122 (R u114 Z2584 114) 122)⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4107,Z1386,Z1386⟩,(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3879,Z792,Z792⟩,Z1541,Z2227,Z2887⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3300,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1695,Z2416⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨Z1212,(R Z4050 u90 90),Z1212,Z1212⟩,Z1884,Z2619⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1424 u90 90) u124 124),Z4127,(R (R Z1424 u90 90) u124 124),(R (R Z1424 u90 90) u124 124)⟩,Z2045,(R u114 Z2791 114)⟩,⟨⟨(R Z868 u50 50),Z3904,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1565,(R (R Z2270 u106 106) u124 124),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3014 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z3924,Z942,Z942⟩,Z1592,Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3998,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,(R Z2458 u64 64)⟩,⟨⟨Z568,Z3589,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4073,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z723 71),Z3805,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1481,(R Z4160 u126 126),Z1481,Z1481⟩,(R Z2140 u58 58),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3946,Z980,Z980⟩,Z1622,Z2351⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4018,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1815,Z2484⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,⟨(R (R Z1371 u89 89) u123 123),Z4092,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2713⟩,⟨⟨Z769,Z3840,Z769,Z769⟩,Z1509,Z2203,Z2858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3245,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z3962,Z1003,Z1003⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z484,Z3475,Z484,Z484⟩,⟨Z1187,Z4036,Z1187,Z1187⟩,Z1852,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u60 Z1390 60),Z4112,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2005,Z2753⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1546,(R u60 Z2235 60),Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3313 u124 124) u126 126),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2421⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨(R u57 Z1225 57),(R Z4054 u90 90),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,⟨Z1433,Z4132,Z1433,Z1433⟩,Z2054,Z2807⟩,⟨⟨(R Z892 u90 90),(R Z3908 u90 90),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1570,Z2276,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z3930,Z950,Z950⟩,Z1601,Z2334⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,Z1784,Z2462⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,⟨Z1325,Z4078,Z1325,Z1325⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨(R u71 Z730 71),Z3818,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1487,(R Z4167 u126 126),Z1487,Z1487⟩,Z2170,Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3180 u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z3950,Z984,Z984⟩,Z1627,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z425,Z3428,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4022,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,(R u57 Z2499 57)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨Z1375,Z4097,Z1375,Z1375⟩,(R u7 Z1977 7),Z2723⟩,⟨⟨Z777,Z3866,Z777,Z777⟩,(R (R Z1532 u90 90) u126 126),(R (R Z2219 u105 105) u123 123),Z2866⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3258 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z3968,Z1022,Z1022⟩,(R u1 Z1655 1),Z2404⟩,⟨⟨Z496,Z3495,Z496,Z496⟩,⟨Z1194,Z4040,Z1194,Z1194⟩,Z1863,Z2598⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u60 Z1394 60),(R Z4117 u106 106),(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2025,Z2767⟩,⟨⟨(R u1 Z811 1),Z3895,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,(R u60 Z2240 60),Z2900⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z3986,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u106 106),Z2427⟩,⟨⟨Z528,Z3560,Z528,Z528⟩,⟨(R u57 Z1232 57),(R Z4059 u90 90),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2647⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1452,(R Z4138 u126 126),Z1452,Z1452⟩,(R u57 Z2067 57),Z2815⟩,⟨⟨Z913,Z3912,Z913,Z913⟩,Z1575,Z2297,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3106 57),Z35,Z35⟩,⟨Z956,(R Z3936 u126 126),Z956,Z956⟩,(R Z1611 u64 64),Z2339⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1795,Z2473⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,⟨Z1345,Z4082,Z1345,Z1345⟩,(R u70 Z1950 70),(R u114 Z2689 114)⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,Z1492,Z2179,Z2847⟩⟩,⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨Z991,Z3954,Z991,Z991⟩,Z1633,Z2384⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u71 Z1155 71),Z4027,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1838,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u60 Z1382 60),(R Z4102 u106 106),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z1993 71),Z2730⟩,⟨⟨Z786,Z3875,Z786,Z786⟩,Z1536,Z2223,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3262 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,⟨Z1202,(R Z4046 u126 126),Z1202,Z1202⟩,Z1879,Z2607⟩,⟨⟨(R u70 Z668 70),Z3727,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,(R Z4122 u106 106),Z1407,Z1407⟩,Z2038,Z2782⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3900,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1561,Z2254,Z2907⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z3990,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2433⟩,⟨⟨Z534,Z3569,Z534,Z534⟩,⟨Z1270,Z4064,Z1270,Z1270⟩,(R u6 Z1914 6),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1457,Z4143,Z1457,Z1457⟩,(R u57 Z2076 57),Z2823⟩,⟨⟨Z926,Z3916,Z926,Z926⟩,Z1581,Z2304,(R u60 (R u57 Z3000 57) 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312359 ok2312359)
